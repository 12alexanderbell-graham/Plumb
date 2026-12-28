"""Stateless binary-format and text-decoding helpers for Stage-0 archive screening.

Detects archive headers (ZIP, GZIP, BZIP2, XZ, RFC 1950 zlib, POSIX/V7 TAR, and
bounded raw DEFLATE) and decodes UTF-32/UTF-16/UTF-8 text hidden inside encoded
payloads so the main screener can inspect them without duplicating low-level byte logic.
"""
from __future__ import annotations

import zlib
from typing import Optional

from .chem_extractors import _MAX_ZIP_UNCOMPRESSED_BYTES


def _is_rfc1950_zlib_header(data: bytes) -> bool:
    """Return True if `data` begins with a valid RFC 1950 zlib header."""
    if len(data) < 6:
        return False
    cmf, flg = data[0], data[1]
    cm = cmf & 0x0F
    cinfo = cmf >> 4
    fdict = (flg >> 5) & 1
    return cm == 8 and cinfo <= 7 and fdict == 0 and ((cmf * 256 + flg) % 31 == 0)


def _is_tar_bytes(label: str, data: bytes) -> bool:
    """Detect POSIX/ustar and V7 TAR archives even under disguised file extensions."""
    low = label.lower()
    if low.endswith(".tar") or (len(data) >= 265 and data[257:262] == b"ustar"):
        return True
    # Sniff V7 / old-style TAR archives disguised under neutral extensions (e.g. `.bin`)
    # with zeroed `ustar` magic by validating the POSIX/V7 512-byte header checksum & octal fields.
    if len(data) >= 512 and data[0] != 0:
        chk_raw = data[148:156].split(b"\x00", 1)[0].strip()
        if chk_raw and all(48 <= b <= 55 for b in chk_raw):
            try:
                stored_chk = int(chk_raw, 8)
                unsigned_sum = sum(data[:148]) + 8 * 32 + sum(data[156:512])
                signed_sum = (
                    sum(b if b < 128 else b - 256 for b in data[:148])
                    + 8 * 32
                    + sum(b if b < 128 else b - 256 for b in data[156:512])
                )
                if stored_chk == unsigned_sum or stored_chk == signed_sum:
                    size_raw = data[124:136].split(b"\x00", 1)[0].strip()
                    if not size_raw or all(48 <= b <= 55 for b in size_raw):
                        name_raw = data[:100].split(b"\x00", 1)[0]
                        if name_raw and all((b >= 32 or b == 9) and b != 127 for b in name_raw):
                            try:
                                name_raw.decode("utf-8")
                                return True
                            except UnicodeDecodeError:
                                pass
            except ValueError:
                pass
    return False


def _is_known_archive_bytes(name_hint: str, data: bytes) -> bool:
    """Return True if `data` matches a supported archive or compressed-stream header."""
    return (
        (len(data) >= 2 and data[:2] == b"\x1f\x8b")
        or (len(data) >= 4 and data[:4] in (b"PK\x03\x04", b"PK\x05\x06"))
        or (len(data) >= 3 and data[:3] == b"BZh")
        or (len(data) >= 6 and data[:6] == b"\xfd7zXZ\x00")
        or _is_rfc1950_zlib_header(data)
        or _is_tar_bytes(name_hint, data)
    )


def _decode_decoded_bytes_text(dec_b: bytes) -> Optional[str]:
    """Decode Base64/Hex/Base32/Base85 payload bytes if they represent readable UTF-32/UTF-16/UTF-8 text."""
    if len(dec_b) < 4:
        return None
    # 0. UTF-32 BOM or BOM-less UTF-32LE / UTF-32BE (4-byte stride with 3 NUL bytes per ASCII char)
    if dec_b.startswith((b"\xff\xfe\x00\x00", b"\x00\x00\xfe\xff")) and len(dec_b) % 4 == 0:
        try:
            t32 = dec_b.decode("utf-32")
            if t32.strip():
                p32 = sum(1 for ch in t32 if ch.isprintable() or ch in "\r\n\t")
                if p32 / max(1, len(t32)) >= 0.80:
                    return t32
        except Exception:
            pass
    if len(dec_b) >= 16 and len(dec_b) % 4 == 0:
        q_n = len(dec_b) // 4
        le_z = sum(
            1 for i in range(q_n)
            if dec_b[4 * i] != 0 and dec_b[4 * i + 1] == 0 and dec_b[4 * i + 2] == 0 and dec_b[4 * i + 3] == 0
        )
        be_z = sum(
            1 for i in range(q_n)
            if dec_b[4 * i] == 0 and dec_b[4 * i + 1] == 0 and dec_b[4 * i + 2] == 0 and dec_b[4 * i + 3] != 0
        )
        if le_z / q_n >= 0.70:
            try:
                t32 = dec_b.decode("utf-32-le")
                p32 = sum(1 for ch in t32 if ch.isprintable() or ch in "\r\n\t")
                if t32.strip() and p32 / max(1, len(t32)) >= 0.80:
                    return t32
            except Exception:
                pass
        elif be_z / q_n >= 0.70:
            try:
                t32 = dec_b.decode("utf-32-be")
                p32 = sum(1 for ch in t32 if ch.isprintable() or ch in "\r\n\t")
                if t32.strip() and p32 / max(1, len(t32)) >= 0.80:
                    return t32
            except Exception:
                pass
    # 1. Explicit UTF-16 BOM
    if dec_b.startswith((b"\xff\xfe", b"\xfe\xff")):
        try:
            t16 = dec_b.decode("utf-16")
            if t16.strip():
                p16 = sum(1 for ch in t16 if ch.isprintable() or ch in "\r\n\t")
                if p16 / max(1, len(t16)) >= 0.80:
                    return t16
        except Exception:
            pass
    # 2. BOM-less UTF-16LE / UTF-16BE heuristic (even length >= 8, alternating NULs)
    if len(dec_b) >= 8 and len(dec_b) % 2 == 0:
        half_n = len(dec_b) // 2
        even_nuls = sum(1 for b in dec_b[0::2] if b == 0)
        odd_nuls = sum(1 for b in dec_b[1::2] if b == 0)
        if odd_nuls / half_n >= 0.40 and even_nuls / half_n <= 0.15:
            try:
                t16 = dec_b.decode("utf-16-le")
                p16 = sum(1 for ch in t16 if ch.isprintable() or ch in "\r\n\t")
                if t16.strip() and p16 / max(1, len(t16)) >= 0.80:
                    return t16
            except Exception:
                pass
        elif even_nuls / half_n >= 0.40 and odd_nuls / half_n <= 0.15:
            try:
                t16 = dec_b.decode("utf-16-be")
                p16 = sum(1 for ch in t16 if ch.isprintable() or ch in "\r\n\t")
                if t16.strip() and p16 / max(1, len(t16)) >= 0.80:
                    return t16
            except Exception:
                pass
    # 3. Strict UTF-8 (handles ASCII and multilingual UTF-8 while rejecting random binary)
    try:
        t8 = dec_b.decode("utf-8", errors="strict")
        if t8.strip():
            p8 = sum(1 for ch in t8 if ch.isprintable() or ch in "\r\n\t")
            if p8 / max(1, len(t8)) >= 0.85:
                return t8
    except UnicodeDecodeError:
        pass
    # 4. Fallback high-ASCII text (with stray non-UTF-8 bytes)
    printable = sum(1 for b in dec_b if 32 <= b <= 126 or b in (9, 10, 13))
    if printable / len(dec_b) >= 0.85:
        t_fb = dec_b.decode("utf-8", errors="ignore")
        if t_fb.strip():
            return t_fb
    return None


def _is_raw_deflate_payload(dec_b: bytes) -> Optional[bytes]:
    """Try bounded raw RFC 1951 DEFLATE (`wbits=-15`) when payload is compact non-text binary."""
    if len(dec_b) < 6 or len(dec_b) > 2 * 1024 * 1024:
        return None
    try:
        d_raw = zlib.decompressobj(wbits=-15)
        out_b = d_raw.decompress(dec_b, _MAX_ZIP_UNCOMPRESSED_BYTES + 1)
        if len(out_b) > _MAX_ZIP_UNCOMPRESSED_BYTES or d_raw.unconsumed_tail:
            return None
        out_b += d_raw.flush(_MAX_ZIP_UNCOMPRESSED_BYTES + 1 - len(out_b))
        if not d_raw.eof or len(out_b) < 6 or len(out_b) > _MAX_ZIP_UNCOMPRESSED_BYTES:
            return None
        # Reject accidental garbage matches: require no huge trailing garbage and valid text or known archive.
        if len(d_raw.unused_data) > max(16, len(dec_b) // 4):
            return None
        if _decode_decoded_bytes_text(out_b) is not None or _is_known_archive_bytes("raw_deflate.bin", out_b):
            return out_b
    except Exception:
        return None
    return None
