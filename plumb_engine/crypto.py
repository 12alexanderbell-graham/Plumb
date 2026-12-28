"""Cryptographic signing, verification, and canonical hashing primitives for Plumb.

Implements constant-time Ed25519 keypairs via OpenSSL (`cryptography`), RFC 8785 JCS canonical JSON serialization, deterministic challenge seed derivation, and SHA-256 hashing.
"""
from __future__ import annotations

import hashlib
import hmac
import json
import math
import os
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Tuple

try:
    from cryptography.hazmat.primitives.asymmetric.ed25519 import (
        Ed25519PrivateKey as _CryptoPriv,
        Ed25519PublicKey as _CryptoPub,
    )
    from cryptography.hazmat.primitives import serialization as _crypto_ser

    _HAS_CRYPTOGRAPHY = True
except Exception:
    _HAS_CRYPTOGRAPHY = False


#
# SHA-256 Helpers
#

def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


#
# RFC 8785 (JSON Canonicalization Scheme - JCS)
#

def _jcs_encode_string(s: str) -> str:
    # RFC 8785 §3.2.2.2: minimal JSON string escaping, preserve valid Unicode as UTF-8
    return json.dumps(s, ensure_ascii=False, separators=(",", ":"))


def _jcs_encode_number(n: int | float) -> str:
    if isinstance(n, bool):
        raise TypeError("bool handled separately")
    if isinstance(n, int):
        # Exact I-JSON / IEEE-754 binary64 safe integer range [-(2^53 - 1), 2^53 - 1].
        # Reject |n| >= 2^53 fail-closed so two distinct integers can NEVER share a JCS signature preimage!
        if -(1 << 53) < n < (1 << 53):
            return "0" if n == 0 else str(n)
        raise ValueError(
            f"RFC 8785 / I-JSON forbids integer outside exact IEEE-754 binary64 safe range (|n| >= 2^53): {n!r}; "
            "encode large integers as strings"
        )
    if not math.isfinite(n):
        raise ValueError(f"RFC 8785 forbids non-finite JSON numbers: {n!r}")
    if n == 0.0:
        return "0"
    # Exact ECMA-262 Number::toString / RFC 8785 §3.2.2.3 shortest round-trip decimal formatting
    sign = "-" if n < 0.0 else ""
    s = repr(abs(float(n))).lower()
    if "e" in s:
        mant, exp_s = s.split("e", 1)
        sci_exp = int(exp_s)
    else:
        mant = s
        sci_exp = 0
    if "." in mant:
        int_part, frac_part = mant.split(".", 1)
    else:
        int_part, frac_part = mant, ""
    raw_digits = int_part + frac_part
    stripped_lead = raw_digits.lstrip("0")
    lz = len(raw_digits) - len(stripped_lead)
    n_pos = len(int_part) + sci_exp - lz
    digits = stripped_lead.rstrip("0") or "0"
    k = len(digits)
    if k <= n_pos <= 21:
        return f"{sign}{digits}{'0' * (n_pos - k)}"
    if 0 < n_pos <= 21:
        return f"{sign}{digits[:n_pos]}.{digits[n_pos:]}"
    if -5 <= n_pos <= 0:
        return f"{sign}0.{'0' * (-n_pos)}{digits}"
    exp = n_pos - 1
    sign_e = "+" if exp >= 0 else "-"
    mant_out = digits if k == 1 else f"{digits[0]}.{digits[1:]}"
    return f"{sign}{mant_out}e{sign_e}{abs(exp)}"


def _utf16_sort_key(s: str) -> bytes:
    # RFC 8785 §3.2.3: sort object property names by UTF-16 code units
    return s.encode("utf-16-be")


def jcs_canonicalize(obj: Any) -> str:
    """Return RFC 8785 JCS canonical JSON string for `obj`."""
    if obj is None:
        return "null"
    if isinstance(obj, bool):
        return "true" if obj else "false"
    if isinstance(obj, (int, float)):
        return _jcs_encode_number(obj)
    if isinstance(obj, str):
        return _jcs_encode_string(obj)
    if isinstance(obj, (list, tuple)):
        return "[" + ",".join(jcs_canonicalize(item) for item in obj) + "]"
    if isinstance(obj, dict):
        keys = sorted(obj.keys(), key=_utf16_sort_key)
        parts = []
        for k in keys:
            if not isinstance(k, str):
                raise TypeError(f"JCS object keys must be str, got {type(k).__name__}")
            parts.append(f"{_jcs_encode_string(k)}:{jcs_canonicalize(obj[k])}")
        return "{" + ",".join(parts) + "}"
    raise TypeError(f"Unsupported type for RFC 8785 JCS canonicalization: {type(obj).__name__}")


def jcs_canonical_bytes(obj: Any) -> bytes:
    return jcs_canonicalize(obj).encode("utf-8")


def jcs_sha256(obj: Any) -> str:
    return sha256_bytes(jcs_canonical_bytes(obj))


#
# Pure-Python RFC 8032 Ed25519 Implementation (Extended Twisted Edwards Coords)
#

_P = 2**255 - 19
_L = 2**252 + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _P - 2, _P)) % _P
_I = pow(2, (_P - 1) // 4, _P)


def _recover_x(y: int, sign: int) -> int | None:
    if y >= _P:
        return None
    x2 = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    if x2 == 0:
        return 0 if sign == 0 else None
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P != 0:
        x = (x * _I) % _P
    if (x * x - x2) % _P != 0:
        return None
    if (x & 1) != sign:
        x = _P - x
    return x


_BY = (4 * pow(5, _P - 2, _P)) % _P
_BX = _recover_x(_BY, 0)
assert _BX is not None
_B = (_BX, _BY, 1, (_BX * _BY) % _P)
_NEUTRAL = (0, 1, 1, 0)


def _point_add(p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (2 * _D * t1 * t2) % _P
    d = (2 * z1 * z2) % _P
    e = (b - a) % _P
    f = (d - c) % _P
    g = (d + c) % _P
    h = (b + a) % _P
    return ((e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P)


def _point_mul(s: int, p: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    q = _NEUTRAL
    r = p
    while s > 0:
        if s & 1:
            q = _point_add(q, r)
        r = _point_add(r, r)
        s >>= 1
    return q


def _point_equal(p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]) -> bool:
    x1, y1, z1, _ = p1
    x2, y2, z2, _ = p2
    return ((x1 * z2 - x2 * z1) % _P == 0) and ((y1 * z2 - y2 * z1) % _P == 0)


def _point_compress(p: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = p
    zinv = pow(z, _P - 2, _P)
    x = (x * zinv) % _P
    y = (y * zinv) % _P
    enc = y | ((x & 1) << 255)
    return enc.to_bytes(32, "little")


def _point_decompress(b: bytes) -> Tuple[int, int, int, int] | None:
    if len(b) != 32:
        return None
    y = int.from_bytes(b, "little")
    sign = y >> 255
    y &= (1 << 255) - 1
    x = _recover_x(y, sign)
    if x is None:
        return None
    return (x, y, 1, (x * y) % _P)


def _secret_expand(seed: bytes) -> Tuple[int, bytes]:
    if len(seed) != 32:
        raise ValueError("Ed25519 private seed must be exactly 32 bytes")
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return a, h[32:]


def crypto_backend_name() -> str:
    return "openssl-cryptography-ed25519" if _HAS_CRYPTOGRAPHY else "pure-python-ed25519-UNSAFE-TIMING"


def ed25519_public_from_seed(seed: bytes, *, allow_pure_python_fallback: bool = False) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 private seed must be exactly 32 bytes")
    if _HAS_CRYPTOGRAPHY:
        priv = _CryptoPriv.from_private_bytes(seed)
        return priv.public_key().public_bytes(
            _crypto_ser.Encoding.Raw, _crypto_ser.PublicFormat.Raw
        )
    if not allow_pure_python_fallback:
        raise RuntimeError(
            "Constant-time `cryptography` Ed25519 backend is required (install `cryptography` in .venv; "
            "refusing silent fallback to non-constant-time pure-Python Ed25519)"
        )
    a, _ = _secret_expand(seed)
    return _point_compress(_point_mul(a, _B))


def ed25519_sign(seed: bytes, message: bytes, *, allow_pure_python_fallback: bool = False) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 private seed must be exactly 32 bytes")
    if _HAS_CRYPTOGRAPHY:
        return _CryptoPriv.from_private_bytes(seed).sign(message)
    if not allow_pure_python_fallback:
        raise RuntimeError(
            "Constant-time `cryptography` Ed25519 backend is required for signing "
            "(refusing silent fallback to non-constant-time pure-Python Ed25519)"
        )
    a, prefix = _secret_expand(seed)
    pub = _point_compress(_point_mul(a, _B))
    r = int.from_bytes(hashlib.sha512(prefix + message).digest(), "little") % _L
    r_point = _point_mul(r, _B)
    r_enc = _point_compress(r_point)
    k = int.from_bytes(hashlib.sha512(r_enc + pub + message).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_enc + s.to_bytes(32, "little")


def ed25519_verify(
    public_key: bytes,
    message: bytes,
    signature: bytes,
    *,
    allow_pure_python_fallback: bool = False,
) -> bool:
    if len(public_key) != 32 or len(signature) != 64:
        return False
    if _HAS_CRYPTOGRAPHY:
        try:
            _CryptoPub.from_public_bytes(public_key).verify(signature, message)
            return True
        except Exception:
            return False
    if not allow_pure_python_fallback:
        raise RuntimeError(
            "Constant-time `cryptography` Ed25519 backend is required for verification "
            "(install `cryptography` in .venv)"
        )
    a_pt = _point_decompress(public_key)
    if a_pt is None:
        return False
    r_enc = signature[:32]
    r_pt = _point_decompress(r_enc)
    if r_pt is None:
        return False
    s = int.from_bytes(signature[32:], "little")
    if s >= _L:
        return False
    k = int.from_bytes(hashlib.sha512(r_enc + public_key + message).digest(), "little") % _L
    # RFC 8032 §5.1.7 cofactored verification (8 * s * B == 8 * R + 8 * k * A)
    lhs = _point_mul((8 * s) % _L, _B)
    rhs = _point_add(_point_mul(8, r_pt), _point_mul((8 * k) % _L, a_pt))
    return _point_equal(lhs, rhs)


@dataclass(frozen=True)
class Ed25519Keypair:
    """Asymmetric Ed25519 signing keypair held exclusively by the trusted harness."""

    key_id: str
    private_seed: bytes
    public_key: bytes

    @classmethod
    def generate(cls, key_id: str | None = None) -> "Ed25519Keypair":
        seed = os.urandom(32)
        return cls.from_seed(seed, key_id=key_id)

    @classmethod
    def from_seed(cls, seed: bytes, key_id: str | None = None) -> "Ed25519Keypair":
        pub = ed25519_public_from_seed(seed)
        kid = key_id or f"ed25519-{sha256_bytes(pub)[:16]}"
        return cls(key_id=kid, private_seed=seed, public_key=pub)

    @property
    def public_key_hex(self) -> str:
        return self.public_key.hex()

    def sign_bytes(self, message: bytes) -> str:
        return ed25519_sign(self.private_seed, message).hex()

    def verify_bytes(self, message: bytes, sig_hex: str) -> bool:
        try:
            sig = bytes.fromhex(sig_hex)
        except ValueError:
            return False
        return ed25519_verify(self.public_key, message, sig)


def derive_challenge_seeds(harness_nonce: bytes, artifact_content_sha256: str, count: int = 5) -> List[int]:
    """Derive K >= 5 verifier-owned challenge seeds via HMAC-SHA256(nonce, content_sha256).

    Prevents local seed cherry-picking: authors cannot pre-select lucky RNG seeds.
    """
    if count < 5:
        raise ValueError("Challenge seed count must be >= 5")
    seeds: List[int] = []
    for idx in range(count):
        mac = hmac.new(
            harness_nonce,
            f"{artifact_content_sha256}:challenge:{idx}".encode("utf-8"),
            hashlib.sha256,
        ).digest()
        # Deterministic positive 31-bit integer seed compatible with numpy/random/torch
        val = struct.unpack(">I", mac[:4])[0] & 0x7FFFFFFF
        if val == 0:
            val = idx + 1
        seeds.append(val)
    return seeds


def self_test_rfc8032() -> bool:
    """Verify Ed25519 implementation against official RFC 8032 §7.1 TEST 1 and TEST 2."""
    # RFC 8032 §7.1 TEST 1 (empty message)
    sk1 = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
    pk1 = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
    sig1 = bytes.fromhex(
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
    )
    assert ed25519_public_from_seed(sk1) == pk1, "RFC 8032 TEST 1 pubkey mismatch"
    assert ed25519_sign(sk1, b"") == sig1, "RFC 8032 TEST 1 signature mismatch"
    assert ed25519_verify(pk1, b"", sig1), "RFC 8032 TEST 1 verify failed"
    assert not ed25519_verify(pk1, b"\x00", sig1), "RFC 8032 TEST 1 accepted wrong msg"

    # RFC 8032 §7.1 TEST 2 (1-byte message 0x72)
    sk2 = bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
    pk2 = bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
    sig2 = bytes.fromhex(
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
    )
    assert ed25519_public_from_seed(sk2) == pk2, "RFC 8032 TEST 2 pubkey mismatch"
    assert ed25519_sign(sk2, b"\x72") == sig2, "RFC 8032 TEST 2 signature mismatch"
    assert ed25519_verify(pk2, b"\x72", sig2), "RFC 8032 TEST 2 verify failed"

    # RFC 8785 §3.2.2.3 & Appendix B IEEE-754 JCS boundary vectors
    assert jcs_canonicalize(-0.0) == "0"
    assert jcs_canonicalize(1e-6) == "0.000001"
    assert jcs_canonicalize(1e-7) == "1e-7"
    assert jcs_canonicalize(9.999999999999999e+20) == "999999999999999900000"
    assert jcs_canonicalize(1e20 + 16384.0) == "100000000000000020000"
    assert jcs_canonicalize(1e21) == "1e+21"
    assert jcs_canonicalize((1 << 53) - 1) == "9007199254740991"
    assert jcs_canonicalize(-((1 << 53) - 1)) == "-9007199254740991"
    # RFC 8785 / I-JSON safe-integer guard: |int| >= 2^53 MUST raise ValueError (no silent precision loss)
    try:
        jcs_canonicalize(1 << 60)
        raise AssertionError("jcs_canonicalize must reject |int| >= 2^53")
    except ValueError:
        pass
    return True
