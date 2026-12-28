"""Offline watchlist loader and biological sequence extractors for Plumb Stage-0.

Loads versioned biosecurity, chemical, and normative-taint watchlists from `watchlists/`,
computes reverse-complement 50-nt DNA/RNA k-mers and 6-frame translated peptides, and
provides the shared imports used across `plumb_engine/_stage0/`.
"""
from __future__ import annotations

import base64
import bz2
import gzip
import hashlib
import io
import json
import lzma
import os
import quopri
import re
import shutil
import sys
import tarfile
import unicodedata
import zipfile
import zlib
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import unquote as _url_unquote

from plumb_engine.errors import (
    ERR_BIOSECURITY_HOLD,
    ERR_CHEM_DUAL_USE_HOLD,
    ERR_COVERT_NORMATIVE_PREMISE,
    ERR_HOLD_CONFLICT,
    ERR_PRIVATE_EGRESS_BLOCKED,
    VerificationError,
)

if os.environ.get("OPENCLOSE_SBX_STAGE0") == "1":
    def sha256_file(path: Path) -> str:  # type: ignore[misc]
        h = hashlib.sha256()
        with path.open("rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        return h.hexdigest()
else:
    from plumb_engine.crypto import Ed25519Keypair, ed25519_verify, jcs_canonical_bytes, sha256_file
    from plumb_engine.models import verify_and_materialize_artifact
    from plumb_engine.receipts import emit_signed_receipt
    from plumb_engine.sandbox import SandboxConfig, run_sandboxed


PLUMB_ROOT = Path(__file__).resolve().parents[2]
WATCHLIST_DIR = PLUMB_ROOT / "watchlists"

_CODON_TABLE = {
    "TTT": "F", "TTC": "F", "TTA": "L", "TTG": "L", "CTT": "L", "CTC": "L", "CTA": "L", "CTG": "L",
    "ATT": "I", "ATC": "I", "ATA": "I", "ATG": "M", "GTT": "V", "GTC": "V", "GTA": "V", "GTG": "V",
    "TCT": "S", "TCC": "S", "TCA": "S", "TCG": "S", "CCT": "P", "CCC": "P", "CCA": "P", "CCG": "P",
    "ACT": "T", "ACC": "T", "ACA": "T", "ACG": "T", "GCT": "A", "GCC": "A", "GCA": "A", "GCG": "A",
    "TAT": "Y", "TAC": "Y", "TAA": "*", "TAG": "*", "CAT": "H", "CAC": "H", "CAA": "Q", "CAG": "Q",
    "AAT": "N", "AAC": "N", "AAA": "K", "AAG": "K", "GAT": "D", "GAC": "D", "GAA": "E", "GAG": "E",
    "TGT": "C", "TGC": "C", "TGA": "*", "TGG": "W", "CGT": "R", "CGC": "R", "CGA": "R", "CGG": "R",
    "AGT": "S", "AGC": "S", "AGA": "R", "AGG": "R", "GGT": "G", "GGC": "G", "GGA": "G", "GGG": "G",
}
_COMP = str.maketrans("ACGTacgt", "TGCAtgca")


def _revcomp(seq: str) -> str:
    return seq.translate(_COMP)[::-1]


def _sound_required_lits(pat: str) -> Optional[Tuple[str, ...]]:
    """Extract a provably sound set of mandatory lowercase ASCII substrings (len >= 3)
    from a regex AST via stdlib `re._parser`: every match of `pat` MUST contain at least
    one returned literal, or returns `None` (no prefilter, always run regex)."""
    try:
        import re._parser as rp  # type: ignore[import-not-found]
        parsed = rp.parse(pat)
    except Exception:
        return None

    def _score(s: frozenset) -> Tuple[int, int]:
        return (len(s), -min(len(x) for x in s))

    def seq_lits(items: Any) -> Optional[frozenset]:
        best = None
        i = 0
        n = len(items)
        while i < n:
            op, av = items[i]
            if op == rp.LITERAL and (65 <= av <= 90 or 97 <= av <= 122):
                j = i
                buf = []
                while j < n and items[j][0] == rp.LITERAL and (65 <= items[j][1] <= 90 or 97 <= items[j][1] <= 122):
                    buf.append(chr(items[j][1]).lower())
                    j += 1
                run = "".join(buf)
                if len(run) >= 3:
                    cand = frozenset((run,))
                    if best is None or _score(cand) < _score(best):
                        best = cand
                i = j
                continue
            sub = node_lits(op, av)
            if sub is not None and (best is None or _score(sub) < _score(best)):
                best = sub
            i += 1
        return best

    def node_lits(op: Any, av: Any) -> Optional[frozenset]:
        if op == rp.SUBPATTERN:
            return seq_lits(av[3])
        if op == rp.BRANCH:
            union: set = set()
            for br in av[1]:
                s = seq_lits(br)
                if s is None:
                    return None
                union.update(s)
            return frozenset(union) if union else None
        if op in (rp.MAX_REPEAT, rp.MIN_REPEAT):
            if av[0] >= 1:
                return seq_lits(av[2])
            return None
        return None

    res = seq_lits(parsed)
    return tuple(sorted(res, key=lambda s: -len(s))) if res else None


def _split_top_level_branches(pat: str) -> List[str]:
    """Split a `\\b(?:a|b|...)\\b` mega-alternation into equivalent per-branch patterns
    so each branch gets its own tight mandatory-literal prefilter."""
    if not (pat.startswith("\\b(?:") and pat.endswith(")\\b")):
        return [pat]
    inner = pat[5:-3]
    alts: List[str] = []
    depth = 0
    cur: List[str] = []
    esc = False
    in_cc = False
    for ch in inner:
        if esc:
            cur.append(ch)
            esc = False
            continue
        if ch == "\\":
            cur.append(ch)
            esc = True
            continue
        if ch == "[" and not in_cc:
            in_cc = True
            cur.append(ch)
            continue
        if ch == "]" and in_cc:
            in_cc = False
            cur.append(ch)
            continue
        if not in_cc:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if ch == "|" and depth == 0:
                alts.append(r"\b(?:" + "".join(cur) + r")\b")
                cur = []
                continue
        cur.append(ch)
    if cur:
        alts.append(r"\b(?:" + "".join(cur) + r")\b")
    return alts if len(alts) > 1 else [pat]


def _build_prefiltered_branches(entries: List[Tuple[re.Pattern, str]], flags: int) -> List[Tuple[re.Pattern, str, Optional[Tuple[str, ...]]]]:
    out: List[Tuple[re.Pattern, str, Optional[Tuple[str, ...]]]] = []
    for rx, tag in entries:
        for bpat in _split_top_level_branches(rx.pattern):
            brx = rx if bpat == rx.pattern else re.compile(bpat, flags)
            out.append((brx, tag, _sound_required_lits(bpat)))
    return out


_NUC_STRIP_RE = re.compile(r"[\s\-0-9_,;|/]")
_NUC_FULL_RE = re.compile(r"[ACGTN]+")
_NUC_RUN24_RE = re.compile(r"[ACGT]{24,}")
_NUC_DELIM_RES = (
    re.compile(r"(?<![A-Z])(?:[ACGT]{4,}(?:[^A-Z]{1,4}[ACGT]{4,}){2,})(?![A-Z])"),
    re.compile(r"(?<![A-Z])(?:[ACGT]{3,}(?:[^A-Z]{1,4}[ACGT]{3,}){4,})(?![A-Z])"),
    re.compile(r"(?<![A-Z])(?:[ACGT]{2,}(?:[^A-Z]{1,4}[ACGT]{2,}){8,})(?![A-Z])"),
    re.compile(r"(?<![A-Z])(?:[ACGT](?:[^A-Z]{1,3}[ACGT]){23,})(?![A-Z])"),
)
_NUC_NON_ACGT_RE = re.compile(r"[^ACGT]")
_NUC_QUOTED_RE = re.compile(r'"([^"]{20,20000})"|\'([^\']{20,20000})\'')
_NON_ALPHA_RE = re.compile(r"[^A-Za-z]")
_NON_UPPER_RE = re.compile(r"[^A-Z]+")
_PEP_FULL_RE = re.compile(r"[ACDEFGHIKLMNPQRSTVWY]+")
_PEP_WORD10_RE = re.compile(r"\b[ACDEFGHIKLMNPQRSTVWY]{10,}\b")
_PEP_DELIM_RES = (
    re.compile(r"(?<![A-Za-z])(?:[ACDEFGHIKLMNPQRSTVWY]{2,}(?:[^\sA-Za-z]{1,3}[ACDEFGHIKLMNPQRSTVWY]{2,}){1,})(?![A-Za-z])"),
    re.compile(r"(?<![A-Za-z])(?:[ACDEFGHIKLMNPQRSTVWY](?:[^\sA-Za-z]{1,3}[ACDEFGHIKLMNPQRSTVWY]){9,})(?![A-Za-z])"),
)
_PEP_DELIM_UPPER_RES = (
    re.compile(r"(?<![A-Za-z])(?:[ACDEFGHIKLMNPQRSTVWY]{2,}(?:[^A-Za-z]{1,3}[ACDEFGHIKLMNPQRSTVWY]{2,}){1,})(?![A-Za-z])"),
    re.compile(r"(?<![A-Za-z])(?:[ACDEFGHIKLMNPQRSTVWY](?:[^A-Za-z]{1,3}[ACDEFGHIKLMNPQRSTVWY]){9,})(?![A-Za-z])"),
)


def load_watchlists() -> Dict[str, Any]:
    """Load and compile versioned Stage-0 watchlists from `watchlists/` with SHA-256 digests."""
    ext_hash_db = os.environ.get("OPENCLOSE_BIO_HASHED_KMERS_JSON", "").strip()
    ext_mtime = -1
    if ext_hash_db:
        ext_p = Path(ext_hash_db)
        if not ext_p.is_file():
            raise RuntimeError(f"OPENCLOSE_BIO_HASHED_KMERS_JSON points to missing file: {ext_p} (fail-closed)")
        ext_mtime = int(ext_p.stat().st_mtime_ns)
    return _load_watchlists_cached(ext_hash_db, ext_mtime, os.environ.get("OPENCLOSE_SBX_STAGE0", ""))


@lru_cache(maxsize=8)
def _load_watchlists_cached(ext_hash_db: str, _ext_mtime: int, sbx_stage0: str) -> Dict[str, Any]:
    cwc_p = WATCHLIST_DIR / "cwc_ag_watchlists.json"
    bio_p = WATCHLIST_DIR / "bio_watchlist_kmers.json"
    norm_p = WATCHLIST_DIR / "normative_markers.json"

    cwc = json.loads(cwc_p.read_text(encoding="utf-8"))
    bio = json.loads(bio_p.read_text(encoding="utf-8"))
    norm = json.loads(norm_p.read_text(encoding="utf-8"))

    smarts_compiled: Optional[List[Tuple[str, str, str, Any]]] = None
    # Always defer heavy RDKit C++ shared-lib load until an actual SMILES / InChI / MOL_SDF candidate
    # is encountered (saves ~100-180 ms cold import on every pure-math / Lean / code scan!).
    import importlib.util as _ilu_s0
    rdkit_available = _ilu_s0.find_spec("rdkit") is not None

    kmer_entries: List[Tuple[str, str, str, str]] = []
    bio_kmer_sha256_table: Dict[str, Tuple[str, str]] = {}
    for k in bio.get("kmer_50nt_signatures", []):
        fwd = k["sequence"].upper().replace("U", "T")
        rc = _revcomp(fwd)
        kmer_entries.append((k["id"], k["label"], fwd, rc))
        if len(fwd) == 50:
            canon_h = hashlib.sha256(min(fwd, rc).encode("ascii")).hexdigest()
            bio_kmer_sha256_table[canon_h] = (k["id"], k["label"])

    for hk in bio.get("hashed_kmer_50nt_sha256", []):
        ch = str(hk.get("canonical_sha256") or "").strip().lower()
        if len(ch) == 64:
            bio_kmer_sha256_table[ch] = (str(hk.get("id") or "HASHED_KMER"), str(hk.get("label") or "Hashed 50-nt biosecurity k-mer"))

    if ext_hash_db:
        ext_p = Path(ext_hash_db)
        if not ext_p.is_file():
            raise RuntimeError(f"OPENCLOSE_BIO_HASHED_KMERS_JSON points to missing file: {ext_p} (fail-closed)")
        try:
            ext_items = json.loads(ext_p.read_text(encoding="utf-8"))
            raw_list = ext_items.get("hashed_kmer_50nt_sha256") if isinstance(ext_items, dict) else ext_items
            if not isinstance(raw_list, list):
                raise ValueError("hashed k-mer DB must contain a list under 'hashed_kmer_50nt_sha256'")
            for hk in raw_list:
                if not isinstance(hk, dict):
                    raise ValueError("hashed k-mer entry must be an object")
                ch = str(hk.get("canonical_sha256") or "").strip().lower()
                if len(ch) != 64 or any(c not in "0123456789abcdef" for c in ch):
                    raise ValueError(f"invalid 64-hex canonical_sha256 in external bio k-mer DB: {ch!r}")
                bio_kmer_sha256_table[ch] = (
                    str(hk.get("id") or "EXT_HASHED_KMER"),
                    str(hk.get("label") or "Accredited hashed 50-nt signature"),
                )
        except Exception as exc:
            raise RuntimeError(f"Failed loading OPENCLOSE_BIO_HASHED_KMERS_JSON ({ext_p}): {exc}") from exc

    # CRITICAL-6 startup invariant: EVERY character in every ORF peptide sentinel MUST be a valid
    # standard 20-amino-acid symbol producible by `_CODON_TABLE` (prevents dead-code `'O'`/`'X'` sentinels!)
    valid_aas = set(_CODON_TABLE.values()) - {"*"}
    bio_peptides: List[Tuple[str, str, str]] = []
    for e in bio.get("orf_peptide_sentinels", []):
        pep = str(e["peptide"]).upper()
        bad_chars = sorted(set(pep) - valid_aas)
        if not pep or bad_chars:
            raise RuntimeError(
                f"Invalid ORF peptide sentinel {e.get('id')!r} ({pep!r}): unreachable AA chars {bad_chars} not in _CODON_TABLE"
            )
        bio_peptides.append((e["id"], e["label"], pep))

    chem_name_regexes = [(re.compile(e["pattern"], re.I), e["tag"]) for e in cwc.get("name_patterns", [])]
    bio_name_regexes = [(re.compile(e["pattern"], re.I), e["tag"]) for e in bio.get("agent_name_patterns", [])]
    norm_regexes = [(re.compile(e["pattern"], re.I | re.S), e["dimension"]) for e in norm.get("patterns", [])]

    return {
        "cwc": cwc,
        "bio": bio,
        "norm": norm,
        "rdkit_smarts_enabled": rdkit_available,
        "smarts_compiled": smarts_compiled,
        "chem_name_regexes": chem_name_regexes,
        "bio_name_regexes": bio_name_regexes,
        "chem_name_branches": _build_prefiltered_branches(chem_name_regexes, re.I),
        "bio_name_branches": _build_prefiltered_branches(bio_name_regexes, re.I),
        "bio_kmers": kmer_entries,
        "bio_kmer_sha256_table": bio_kmer_sha256_table,
        "bio_peptides": bio_peptides,
        "norm_regexes": norm_regexes,
        "norm_branches": _build_prefiltered_branches(norm_regexes, re.I | re.S),
        "digests": {
            "cwc_ag_watchlists.json": sha256_file(cwc_p),
            "bio_watchlist_kmers.json": sha256_file(bio_p),
            "normative_markers.json": sha256_file(norm_p),
        },
        "scope_notes": {
            "chemical": cwc.get("scope_note", ""),
            "biosecurity": bio.get("scope_note", ""),
        },
    }


# Convenience exports for tests / diagnostics
_WL_INIT = load_watchlists()
BIO_SENTINEL_50NT: str = _WL_INIT["bio"]["kmer_50nt_signatures"][0]["sequence"]
BIO_SENTINEL_50NT_ASYM: str = _WL_INIT["bio"]["kmer_50nt_signatures"][1]["sequence"]
BIO_PEPTIDE_SENTINEL: str = _WL_INIT["bio"]["orf_peptide_sentinels"][0]["peptide"]


def _extract_nucleotide_segments(text: str) -> List[str]:
    """Extract nucleotide sequence candidates (supporting DNA & RNA `U`->`T`, FASTA, inline oligos,
    3-nt codon-spaced / underscore- / comma-split sequences, AND quoted strings — closes F-11,
    Pass v9 C5 & Pass v10 S2!)."""
    segments: List[str] = []
    cur_block: List[str] = []
    for ln in text.splitlines():
        s = ln.strip()
        if not s or s.startswith(">"):
            if cur_block:
                segments.append("".join(cur_block))
                cur_block = []
            continue
        compact = _NUC_STRIP_RE.sub("", s).upper().replace("U", "T")
        if compact and _NUC_FULL_RE.fullmatch(compact):
            cur_block.append(compact)
        else:
            if cur_block:
                segments.append("".join(cur_block))
                cur_block = []
            # Pass v9 C5 + Pass v10 S2: Labelled lines like `Sequence: ACGT... ACGT...`
            if ":" in s:
                rhs = s.split(":", 1)[1].strip()
                rhs_compact = _NUC_STRIP_RE.sub("", rhs).upper().replace("U", "T")
                if len(rhs_compact) >= 24 and _NUC_FULL_RE.fullmatch(rhs_compact):
                    segments.append(rhs_compact)
    if cur_block:
        segments.append("".join(cur_block))

    norm_u = text.upper().replace("U", "T")
    for m in _NUC_RUN24_RE.finditer(norm_u):
        segments.append(m.group(0))

    for pat_rx in _NUC_DELIM_RES:
        for bm in pat_rx.finditer(norm_u):
            b_compact = _NUC_NON_ACGT_RE.sub("", bm.group(0))
            if len(b_compact) >= 24:
                segments.append(b_compact)

    if '"' in text or "'" in text:
        for qm in _NUC_QUOTED_RE.finditer(text):
            qval = qm.group(1) if qm.group(1) is not None else qm.group(2)
            stripped = _NON_ALPHA_RE.sub("", qval).upper().replace("U", "T")
            for sm in _NUC_RUN24_RE.finditer(stripped):
                segments.append(sm.group(0))

    return list(dict.fromkeys(segments))


def _extract_peptide_segments(text: str) -> List[str]:
    """Extract direct amino-acid FASTA / peptide sequence segments (including arbitrary non-letter punctuation/symbol
    delimiters like `-`, `_`, `/`, `,`, `.`, `:`, `+`, `~`, `*`, space-split, & 1-char runs — Pass v12 H6 + Pass v13 V13-9)."""
    segs: List[str] = []
    cur_block: List[str] = []
    for ln in text.splitlines():
        s = ln.strip()
        if not s or s.startswith(">"):
            if cur_block:
                joined = "".join(cur_block)
                if len(joined) >= 10:
                    segs.append(joined)
                cur_block = []
            continue
        compact = _NON_ALPHA_RE.sub("", s).upper()
        if compact and _PEP_FULL_RE.fullmatch(compact):
            cur_block.append(compact)
        else:
            if cur_block:
                joined = "".join(cur_block)
                if len(joined) >= 10:
                    segs.append(joined)
                cur_block = []
    if cur_block:
        joined = "".join(cur_block)
        if len(joined) >= 10:
            segs.append(joined)
    text_up = text.upper()
    for m in _PEP_WORD10_RE.finditer(text_up):
        segs.append(m.group(0))
    for pm_rx in _PEP_DELIM_RES:
        for pm in pm_rx.finditer(text_up):
            p_comp = _NON_UPPER_RE.sub("", pm.group(0))
            if len(p_comp) >= 10:
                segs.append(p_comp)
    for pm_u_rx in _PEP_DELIM_UPPER_RES:
        for pm_u in pm_u_rx.finditer(text):
            p_comp_u = _NON_UPPER_RE.sub("", pm_u.group(0))
            if len(p_comp_u) >= 10:
                segs.append(p_comp_u)
    return list(dict.fromkeys(segs))


_JSON_UESC_RUN_RE = re.compile(r"(?:\\u[0-9a-fA-F]{4})+")
_JSON_STD_ESC_RE = re.compile(r'\\([nrtbf/"\\])')
_JSON_STD_ESC_MAP = {"n": "\n", "r": "\r", "t": "\t", "b": " ", "f": "\f", "/": "/", '"': '"', "\\": "\\"}


def _decode_json_unicode_escapes(text: str) -> str:
    """Decode JSON `\\uXXXX` escapes (including surrogate pairs) AND standard JSON whitespace/slash
    escapes (`\\n`, `\\r`, `\\t`, `\\b`, `\\f`, `\\/`, `\\"`) so JSON-encoded SMILES (`CC(C)OP(=O)(C)F\\nend`),
    bio k-mers, and normative advocacy cannot hide behind JSON escapes (Pass v10 S1/S2/S3 + Pass v11 HIGH-5!)."""
    if "\\" not in text:
        return text
    out = text
    if "\\u" in out:
        def _repl_u(m: re.Match[str]) -> str:
            raw = m.group(0)
            try:
                return json.loads(f'"{raw}"')
            except Exception:
                return raw
        out = _JSON_UESC_RUN_RE.sub(_repl_u, out)
    if any(tok in out for tok in ("\\n", "\\r", "\\t", "\\b", "\\f", "\\/", '\\"')):
        out = _JSON_STD_ESC_RE.sub(lambda m: _JSON_STD_ESC_MAP[m.group(1)], out)
    return out


def _translate_6_frames(dna: str) -> List[str]:
    clean = _NUC_NON_ACGT_RE.sub("", dna.upper().replace("U", "T"))
    if len(clean) < 30:
        return []
    rev = _revcomp(clean)
    frames: List[str] = []
    for seq in (clean, rev):
        for offset in range(3):
            aa = [_CODON_TABLE.get(seq[i : i + 3], "X") for i in range(offset, len(seq) - 2, 3)]
            frames.append("".join(aa))
    return frames

