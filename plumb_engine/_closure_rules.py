"""Question closure, refutation, and finite-to-universal laundering guards for Plumb.

Enforces the strict rules that decide when a verified artifact is allowed to close or
refute an `OriginalQuestion`—blocking narrower sublemmas, unbridged finite checks on
universal claims, self-attested verdicts, and mismatched formalization revisions.
"""
from __future__ import annotations

import re
import shutil
import tempfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from plumb_engine.crypto import (
    Ed25519Keypair,
    ed25519_verify,
    jcs_canonical_bytes,
    jcs_sha256,
    sha256_bytes,
    sha256_file,
    sha256_text,
)
from plumb_engine.errors import (
    ERR_COVERT_NORMATIVE_PREMISE,
    ERR_FINITE_BRIDGE_GAP,
    ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
    ERR_FORGED_RECEIPT,
    ERR_HASH_MISMATCH,
    ERR_HOLD_CONFLICT,
    ERR_MISSING_KERNEL_RECEIPT,
    ERR_NARROWED_TARGET,
    ERR_NON_GEMINI_AUDITOR,
    ERR_PARTIAL_SUBLEMMA_CLOSURE,
    ERR_PRIVATE_EGRESS_BLOCKED,
    ERR_SCHEMA_VALIDATION,
    ERR_STALE_REVISION_CLOSURE,
    ERR_TARGET_MISMATCH,
    ERR_UNVERIFIED_INSTANCE_ENCODING,
    VerificationError,
)
from plumb_engine.schemas import validate_object

def _desugar_lean_pp_all_plumb(lty: str) -> str:
    """Desugar Lean 4 `pp.all` explicit applications (including `(nat_lit k)`) into infix form."""
    def _split_top(expr: str) -> List[str]:
        toks: List[str] = []
        buf: List[str] = []
        d = 0
        for ch in expr:
            if ch in "([{⟨":
                d += 1
                buf.append(ch)
            elif ch in ")]}⟩":
                d = max(0, d - 1)
                buf.append(ch)
            elif ch.isspace() and d == 0:
                if buf:
                    toks.append("".join(buf))
                    buf = []
            else:
                buf.append(ch)
        if buf:
            toks.append("".join(buf))
        return toks

    def _strip1(t: str) -> str:
        t = t.strip()
        if len(t) >= 2 and t[0] == "(" and t[-1] == ")":
            d = 0
            for idx, ch in enumerate(t):
                if ch == "(":
                    d += 1
                elif ch == ")":
                    d -= 1
                    if d == 0 and idx < len(t) - 1:
                        return t
            if d == 0:
                return t[1:-1].strip()
        return t

    def _rw(expr: str) -> str:
        s = expr.strip()
        if not s:
            return s
        if s.startswith("∀") or s.startswith("∃") or re.match(r"^forall\b", s):
            d = 0
            for idx, ch in enumerate(s):
                if ch in "([{⟨":
                    d += 1
                elif ch in ")]}⟩":
                    d = max(0, d - 1)
                elif d == 0 and ch == ",":
                    return f"{s[: idx + 1]} {_rw(s[idx + 1 :])}"
        out: List[str] = []
        i, n = 0, len(s)
        while i < n:
            if s[i] == "(":
                d, j = 1, i + 1
                while j < n and d > 0:
                    if s[j] == "(":
                        d += 1
                    elif s[j] == ")":
                        d -= 1
                    j += 1
                rw = _rw(s[i + 1 : j - 1])
                if re.fullmatch(r"[0-9]+|[A-Za-z_][A-Za-z0-9_'.]*", rw):
                    out.append(rw)
                else:
                    out.append(f"({rw})")
                i = j
            else:
                out.append(s[i])
                i += 1
        s = "".join(out).strip()
        parts = _split_top(s)
        if not parts:
            return s
        hd = re.sub(r"\.\{[^}]*\}", "", parts[0])
        if hd == "nat_lit" and len(parts) >= 2 and re.fullmatch(r"\d+", _strip1(parts[1])):
            return _strip1(parts[1])
        if hd in ("@OfNat.ofNat", "OfNat.ofNat") and len(parts) >= 3 and re.fullmatch(r"\d+", _strip1(parts[2])):
            return _strip1(parts[2])
        if hd in ("@HAdd.hAdd", "HAdd.hAdd") and len(parts) >= 7:
            return f"{parts[5]} + {parts[6]}"
        if hd in ("@HSub.hSub", "HSub.hSub") and len(parts) >= 7:
            return f"{parts[5]} - {parts[6]}"
        if hd in ("@HMul.hMul", "HMul.hMul") and len(parts) >= 7:
            return f"{parts[5]} * {parts[6]}"
        if hd in ("@Nat.add", "Nat.add") and len(parts) >= 3:
            return f"{parts[1]} + {parts[2]}"
        if hd in ("@Nat.sub", "Nat.sub") and len(parts) >= 3:
            return f"{parts[1]} - {parts[2]}"
        if hd in ("@Nat.mul", "Nat.mul") and len(parts) >= 3:
            return f"{parts[1]} * {parts[2]}"
        if hd in ("@Eq", "Eq") and len(parts) >= 4:
            return f"{parts[2]} = {parts[3]}"
        if hd in ("@Ne", "Ne") and len(parts) >= 4:
            return f"{parts[2]} ≠ {parts[3]}"
        if hd in ("@LE.le", "LE.le") and len(parts) >= 5:
            return f"{parts[3]} ≤ {parts[4]}"
        if hd in ("@LT.lt", "LT.lt") and len(parts) >= 5:
            return f"{parts[3]} < {parts[4]}"
        if hd in ("@GE.ge", "GE.ge") and len(parts) >= 5:
            return f"{parts[3]} ≥ {parts[4]}"
        if hd in ("@GT.gt", "GT.gt") and len(parts) >= 5:
            return f"{parts[3]} > {parts[4]}"
        if hd in ("@And", "And") and len(parts) >= 3:
            return f"{parts[1]} ∧ {parts[2]}"
        if hd in ("@Or", "Or") and len(parts) >= 3:
            return f"{parts[1]} ∨ {parts[2]}"
        if hd in ("@Iff", "Iff") and len(parts) >= 3:
            return f"{parts[1]} ↔ {parts[2]}"
        if hd in ("@Not", "Not") and len(parts) >= 2:
            return f"¬ {parts[1]}"
        return s

    cur = str(lty or "").strip()
    if "@" not in cur and "OfNat.ofNat" not in cur and "nat_lit" not in cur and "Not " not in cur:
        return cur
    for _ in range(5):
        nxt = _rw(cur)
        if nxt == cur:
            break
        cur = nxt
    return cur


def is_tautological_lean_pp_type(lty: str) -> bool:
    """Detect trivial/ground/reflexive Lean 4 types (`True`, `1 + 1 = 2`, `∀ n : Nat, n = n`,
    `∀ n : Nat, n + 0 = n`, `∀ n : Nat, 0 ≤ n`) in both surface syntax and `pp.all` form."""
    s = str(lty or "").strip()
    if not s:
        return True
    s_ds = _desugar_lean_pp_all_plumb(s)
    if s_ds != s and is_tautological_lean_pp_type(s_ds):
        return True

    def _strip_outer(txt: str) -> str:
        t = txt.strip()
        while len(t) >= 2 and t[0] == "(" and t[-1] == ")":
            d = 0
            ok = True
            for idx, ch in enumerate(t):
                if ch == "(":
                    d += 1
                elif ch == ")":
                    d -= 1
                    if d == 0 and idx < len(t) - 1:
                        ok = False
                        break
            if not ok or d != 0:
                break
            t = t[1:-1].strip()
        return t

    su = _strip_outer(s)
    if su in ("True", "¬ False", "¬False", "Not False"):
        return True
    if not re.search(r"[A-Za-z_∀∃→↔]", su):
        return True
    binders: List[str] = []
    body = su
    while True:
        bs = _strip_outer(body)
        if bs.startswith("∀"):
            rest = bs[1:].lstrip()
        elif re.match(r"^forall\b", bs):
            rest = bs[6:].lstrip()
        else:
            body = bs
            break
        d, comma_at = 0, -1
        for idx, ch in enumerate(rest):
            if ch in "([{⟨":
                d += 1
            elif ch in ")]}⟩":
                d = max(0, d - 1)
            elif d == 0 and ch == ",":
                comma_at = idx
                break
        if comma_at < 0:
            body = bs
            break
        binders.append(rest[:comma_at])
        body = rest[comma_at + 1 :].strip()
    body = _strip_outer(body)
    if body in ("True", "¬ False", "¬False", "Not False"):
        return True
    if not re.search(r"[A-Za-z_∀∃→↔]", body):
        return True

    def _collapse_id(ex: str) -> str:
        cur = _strip_outer(ex)
        prev = None
        while prev != cur:
            prev = cur
            cur = re.sub(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*[+\-]\s*0\b", r"\1", cur)
            cur = re.sub(r"\b0\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)\b", r"\1", cur)
            cur = re.sub(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*\*\s*1\b", r"\1", cur)
            cur = re.sub(r"\b1\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)\b", r"\1", cur)
            cur = _strip_outer(cur)
        return re.sub(r"\s+", " ", cur)

    btxt = " ".join(binders)
    nat_only = bool(re.search(r":\s*(?:Nat|ℕ)\b", btxt)) and not bool(
        re.search(r":\s*(?:Int|ℤ|Rat|ℚ|Real|ℝ|Complex|ℂ|Float)\b|→|->", btxt)
    )
    for op in ("↔", "→", "->", "≤", "<=", "≥", ">=", "≠", "!=", "<", ">", "="):
        d, split_at, op_len, idx, valid = 0, -1, len(op), 0, True
        while idx <= len(body) - op_len:
            ch = body[idx]
            if ch in "([{⟨":
                d += 1
            elif ch in ")]}⟩":
                d = max(0, d - 1)
            elif d == 0 and body[idx : idx + op_len] == op:
                if op == "=" and ((idx > 0 and body[idx - 1] in ("!", "<", ">", ":")) or (idx + 1 < len(body) and body[idx + 1] in ("=", ">"))):
                    idx += 1
                    continue
                if op in ("<", ">") and ((idx > 0 and body[idx - 1] in ("-", "=")) or (idx + 1 < len(body) and body[idx + 1] == "=")):
                    idx += 1
                    continue
                if split_at >= 0:
                    valid = False
                    break
                split_at = idx
                idx += op_len
                continue
            idx += 1
        if valid and split_at > 0:
            lhs = _strip_outer(body[:split_at])
            rhs = _strip_outer(body[split_at + op_len :])
            if lhs and (lhs == rhs or rhs == "True" or (op in ("→", "->") and lhs == "False")):
                return True
            if op == "=" and _collapse_id(lhs) == _collapse_id(rhs):
                return True
            if op in ("≤", "<=") and lhs == "0" and nat_only and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\s*[+*]\s*(?:[A-Za-z_][A-Za-z0-9_']*|\d+))*", rhs):
                return True
            if op in ("≥", ">=") and rhs == "0" and nat_only and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\s*[+*]\s*(?:[A-Za-z_][A-Za-z0-9_']*|\d+))*", lhs):
                return True
            if op in ("=", "≤", "<=", "≥", ">=", "<", ">", "≠", "!=") and not re.search(r"[A-Za-z_∀∃→↔]", lhs + " " + rhs):
                return True
    return False


_UNIVERSAL_EXPLICIT_RE = re.compile(
    r"(?:"
    r"\bforall\b"
    r"|\bfor\s+(?:all|every|any|each|arbitrary|an?\s+arbitrary)\b"
    r"|\b(?:for|suppose(?:\s+that)?|assume(?:\s+that)?|given(?:\s+that)?|let|if|when|where|with|all|every|each|any)\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:∈|\\in|\bin\b)\s*(?:ℕ|ℤ|ℚ|ℝ|ℂ|\\mathbb\{[NZQRC]\}|(?-i:[NZQRC])\b|Nat\b|Int\b|Rat\b|Real\b|the\s+(?:natural\s+numbers|naturals|integers|rationals|reals|primes|positive\s+integers)\b)"
    r"|\b(?:for|with|when)\s+(?:an?\s+)?(?:(?:arbitrary|positive|non[- ]?negative|non[- ]?zero|nonzero|negative|even|odd|natural|whole|prime|composite|real|rational|complex|integer)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|triples?|pairs?|tuples?|reals?|rationals?|complex)\s+[a-z][a-z0-9_']*\b"
    r"|\bfor\s+(?:an?\s+)?(?:(?:arbitrary|positive|non[- ]?negative|non[- ]?zero|nonzero|negative|even|odd|natural|whole|prime|composite|real|rational|complex|integer)\s+)+(?:n\b|x\b|y\b|z\b|t\b|k\b|m\b|p\b|q\b)"
    r"|\b(?:if|when|with)\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*(?:\s*(?:>=|≥|>)\s*-?\d+)?\s+(?:(?:is|are)\s+(?:an?\s+)?)?(?:(?:positive|non[- ]?negative|non[- ]?zero|nonzero|negative|even|odd|natural|whole|prime|composite|real|rational|complex|arbitrary|any)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|reals?|rationals?|complex\s+numbers?)\b"
    r"|\b(?:suppose|assume|given)\s+(?:that\s+)?[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s+(?:is|are)\s+(?:an?\s+|any\s+)?(?:(?:arbitrary|positive|non[- ]?negative|non[- ]?zero|nonzero|negative|even|odd|natural|whole|prime|composite|real|rational|complex)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|reals?|rationals?|complex\s+numbers?)\b"
    r"|\b(?:given|consider|take)\s+(?:an?\s+|any\s+)?(?:(?:arbitrary|positive|non[- ]?negative|non[- ]?zero|nonzero|negative|even|odd|natural|whole|prime|composite|real|rational|complex)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|reals?(?:\s+numbers?)?|rationals?(?:\s+numbers?)?|complex\s+numbers?)\s+[a-z][a-z0-9_']*\b"
    r"|\b[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:∈|\\in)\s*(?:ℕ|ℤ|ℚ|ℝ|ℂ|\\mathbb\{[NZQRC]\}|(?-i:[NZQRC])\b)\s*(?:⇒|→|=>|->|[,;:])"
    r"|\b(?:over|on)\s+(?:the\s+(?:(?:entire|whole|full)\s+)?(?:(?:set\s+of\s+(?:all\s+)?)?(?:natural\s+numbers|naturals|integers|rationals|reals|real\s+numbers|complex\s+numbers|primes|positive\s+integers|non[- ]?negative\s+integers)|real\s+line|complex\s+plane|half[- ]line|ray)\b|(?:ℕ|ℤ|ℚ|ℝ|ℂ|\\mathbb\{[NZQRC]\}|(?-i:[NZQRC])\b))"
    r"|\b(?:on|over|across|throughout)\s+(?:the\s+(?:half[- ]line|ray|positive\s+real(?:s|\s+line)?|non[- ]?negative\s+real(?:s|\s+line)?)\s*)?(?:[\(\[]\s*(?:-\s*(?:inf(?:inity)?|∞|\\infty)|-?\d+(?:\.\d+)?)\s*,\s*\+?\s*(?:inf(?:inity)?|∞|\\infty)\s*[\)\]]|[\(\[]\s*-\s*(?:inf(?:inity)?|∞|\\infty)\s*,\s*-?\d+(?:\.\d+)?\s*[\)\]])"
    r"|[\(\[]\s*(?:-\s*(?:inf(?:inity)?|∞|\\infty)|-?\d+(?:\.\d+)?)\s*,\s*\+?\s*(?:inf(?:inity)?|∞|\\infty)\s*[\)\]]"
    r"|[\(\[]\s*-\s*(?:inf(?:inity)?|∞|\\infty)\s*,\s*-?\d+(?:\.\d+)?\s*[\)\]]"
    r"|\bfor\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:>=|≥|>)\s*-?\d+(?:\.\d+)?(?!\s*(?:<=|≤|<))(?:\s*[\.,;:]|$|\s+(?:and|with|where|there|we|it|one|every|all|each|any|holds?|satisf|has|have|is|are|exists?|real|integer|rational|natural|complex|[a-z0-9_(])\b)"
    r"|\bfor\s+-?\d+(?:\.\d+)?\s*(?:<=|≤|<)\s*[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*(?!\s*(?:<=|≤|<)\s*-?\d)(?:\s*[\.,;:]|$|\s+[a-z0-9_(])"
    r"|\bfor\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:<=|≤|<)\s*(?:0(?:\.0+)?\b|-\d+(?:\.\d+)?)(?:\s*[\.,;:]|$|\s+[a-z0-9_(])"
    r"|\b(?:for\s+)?[a-z][a-z0-9_']*\s*=\s*-?\d+(?:\s*,\s*-?\d+)+\s*,\s*(?:\.\.\.|…)"
    r"|\b[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:∈|\\in|\bin\b)\s*\{\s*-?\d+(?:\s*,\s*-?\d+)*\s*,\s*(?:\.\.\.|…)\s*\}"
    r"|\bfor\s+(?:all|every|each|any)\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:in|∈)\s*\[\s*-?\d+(?:\.\d+)?\s*,\s*-?\d+(?:\.\d+)?\s*\]"
    r"|\bfor\s+(?:sufficiently|arbitrarily)\s+(?:large|big|small)\b|\bas\s+[a-z][a-z0-9_']*\s*(?:tends\s+to|approaches|goes\s+to|->|→)\s*[+-]?(?:inf(?:inity)?|∞|\\infty)\b|\bno\s+matter\s+how\s+(?:large|big|small)\b|\band\s+all\s+(?:larger|greater|higher|subsequent)\b|\buniversally\b|\bwithout\s+exception\b"
    r"|\b(?:can\s+exceed|exceed(?:s|ing)?\s+(?:every|any|all)\s+bound|(?:even\s+)?(?:beyond|past)\s+(?:the\s+)?(?:known\s+|verified\s+|checked\s+|tested\s+)?(?:cases|range|bound|limit|threshold|interval))\b"
    r"|\b(?:admits?|has|have)\s+(?:no|zero)\s+(?:(?:positive|negative|non[- ]?zero|nonzero|non[- ]?trivial|nontrivial|integer|integral|rational|real|natural)\s+)*solutions?\b"
    r"|\bunsolvable\s+in\s+(?:(?:positive|negative|non[- ]?zero|nonzero|non[- ]?negative)\s+)?(?:integers?|naturals?(?:\s+numbers?)?|rationals?(?:\s+numbers?)?|reals?(?:\s+numbers?)?|ℤ|ℕ|ℚ|ℝ)\b"
    r"|(?:[¬!~]|\bnot)\s*(?:∃|\\exists\b)"
    r"|\b(?:every|all|any|each)\s+(?:(?:even|odd|positive|negative|non[- ]?negative|non[- ]?zero|nonzero|nontrivial|non[- ]?trivial|sufficiently\s+large|natural|whole|prime|composite|square|cubic|real|rational|complex|integer)\s+)*(?:integers?|naturals?|numbers?|primes?|zeros?|roots?|triples?|pairs?|tuples?|solutions?|graphs?|matrices|matrix|polynomials?|sequences?|elements?|members?|functions?|n\b|x\b|k\b|m\b|p\b|q\b)"
    r"|\b(?:every|all|any|each)\s+(?!\d+\b)(?:[a-z][a-z0-9_-]*\s+){0,4}(?:graphs?|trees?|groups?|rings?|fields?|modules?|ideals?|manifolds?|spaces?|curves?|surfaces?|polytopes?|knots?|automata|circuits?)\b"
    r"|\ban?\s+arbitrary\s+(?:(?:even|odd|positive|negative|non[- ]?negative|non[- ]?zero|nonzero|natural|whole|prime|composite|real|rational|complex|integer)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|triples?|pairs?|tuples?|elements?|vectors?|matrices|matrix|graphs?|sets?|groups?|rings?|fields?|functions?|polynomials?|n\b|x\b|k\b|m\b|p\b|q\b)"
    r"|\blet\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s+be\s+(?:an?\s+|any\s+)?(?:(?:arbitrary|positive|non[- ]?negative|non[- ]?zero|nonzero|negative|even|odd|natural|whole|real|rational|complex|prime|composite|given)\s+)*(?:integers?|naturals?|numbers?|primes?|reals?|rationals?|complex|elements?|variables?|graphs?|matrices|matrix|polynomials?|sequences?|functions?|groups?|rings?|fields?|sets?)\b"
    r"|\b(?:let|suppose|assume|given|consider|take)\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:>|>=|≥)\s*-?\d+(?:\.\d+)?\s+be\s+(?:an?\s+|any\s+)?(?:(?:arbitrary|positive|non[- ]?negative|non[- ]?zero|nonzero|negative|even|odd|natural|whole|prime|composite|real|rational|complex)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|reals?|rationals?|complex\s+numbers?)\b"
    r"|\b(?:let|suppose|assume|given|consider|take)\s+[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:<|<=|≤)\s*-?\d+(?:\.\d+)?\s+be\s+(?:an?\s+|any\s+)?(?:(?:arbitrary|negative|even|odd|real|rational|complex)\s+)*(?:integers?|numbers?|reals?|rationals?|complex\s+numbers?)\b"
    r"|\b(?:let|suppose(?:\s+that)?|assume(?:\s+that)?|given(?:\s+that)?|for|where|when|with|if|take)\s+(?:(?:any|all|every|each)\s+)?(?!integers?\b|naturals?\b|primes?\b)[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*\s*(?:∈|\\in|\bin\b)\s*[\(\[]\s*[-+]?(?:\d+(?:\.\d+)?|∞|\\infty|inf(?:inity)?|[a-z])\s*,\s*[-+]?(?:\d+(?:\.\d+)?|∞|\\infty|inf(?:inity)?|[a-z])\s*[\)\]]"
    r"|\b(?:holds?\s+identically|is\s+an?\s+identity|identically\s+(?:holds?|equal|zero|true|valid|vanishes?))\b"
    r"|\b(?:is|are)\s+always\b"
    r"|\balways\s+(?:holds?|true|valid|even|odd|positive|negative|non[- ]?negative|divisible|greater|less|equal|satisfies|satisfy|converges?|diverges?|exists?|bounded|invertible|prime|composite)\b"
    r"|\b(?:holds?|true|valid)\s+(?:over|on|across)\s+(?:all\b|the\s+(?:natural\s+numbers|naturals|integers|rationals|reals|complex\s+numbers|primes|positive\s+integers|non[- ]?negative\s+integers)\b)"
    r"|\b(?:regardless\s+of\s+(?:which|what|the\s+choice\s+of|any\b|how\b|[a-z][a-z0-9_']*\b)|no\s+matter\s+(?:which|what)|for\s+whichever)\b"
    r"|\bwhenever\s+[a-z0-9_(]"
    r"|\binfinitely\s+(?:many|often)\b|\bunbounded(?:ly)?\b|\basymptotic(?:ally)?\b"
    r"|\b(?:do|does)\s+(?:there\s+)?exist\s+(?:any\s+|infinitely\s+many\s+)?(?:odd\s+perfect|quasi[- ]?perfect|weird|mersenne|fermat|wandering|siegel|liouville)\b"
    r"|\b(?:do|does|are)\s+(?:any\s+)?odd\s+perfect\s+numbers?\s+exist\b"
    r"|\bis\s+(?:[^?;.\n]{1,90})\s+(?:irrational|transcendental|normal\s+in\s+base|algebraically\s+independent|undecidable)\b"
    r"|\barbitrary\s+(?:n\b|k\b|m\b|x\b|integers?|naturals?|dimensions?|graphs?|sizes?|lengths?|degrees?|orders?)\b"
    r"|\bno\s+(?:(?:nontrivial|non[- ]?trivial|positive|non[- ]?zero|nonzero|non[- ]?negative|even|odd|prime|composite|natural|real|rational|integer)\s+)*(?:integers?|naturals?|numbers?|primes?|solutions?|triples?|tuples?|pairs?|counterexamples?|values?|roots?|zeros?|n\b|x\b|k\b)\b"
    r"|\b(?:(?:squares|cubes|powers|sums|products|differences|multiples|reciprocals)\s+of\s+)?(?:(?:even|odd|positive|negative|non[- ]?negative|non[- ]?zero|nonzero|consecutive|distinct|arbitrary|composite|sufficiently\s+large)\s+)*(?:integers|natural\s+numbers|naturals|prime\s+numbers|primes|rational\s+numbers|rationals|real\s+numbers|reals)\b(?:\s+(?:[a-z][a-z0-9_']*|greater|less|larger|smaller|strictly|at\s+least|above|below|exceeding|satisfying|with|of|than|[<>≥≤=]|>=|<=|[\d+\-*/^()]+)){0,6}\s+(?:are|satisfy|have|divide|exceed|converge|diverge|cannot|never|always|admit|obey|yield|equal)\b"
    r"|\bthere\s+(?:is|are|exist|exists)\s+no\b"
    r"|\b(?:does|do)\s+not\s+exist\b"
    r"|\bcannot\s+exist\b|\bnon[- ]?existence\b"
    r"|\bnever\s+(?:vanish(?:es|ed|ing)?|holds?|fails?|satisf(?:y|ies)|equals?|divides?|has|admits?|exists?|occurs?|terminates?|diverges?|converges?|hits?|takes?|reaches?|attains?|becomes?)\b"
    r"|\bimpossible\s+(?:for\s+(?:any|all|every|each)\b|(?:in|over|for)\s+(?:the\s+)?(?:(?:positive|non[- ]?negative|non[- ]?zero|nonzero|odd|even)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|rationals?|reals?|primes?|ℤ|ℕ|ℚ|ℝ|(?-i:[ZNQR])\b))"
    r"|\b(?:holds?|true|valid)\s+(?:generally|universally|unconditionally|everywhere|identically)\b"
    r"|\bunconditionally\s+(?:true|valid|holds?|satisfied|positive|non[- ]?negative|divisible|even|odd)\b"
    r"|\b(?:across|throughout)\s+(?:all\s+of\s+)?(?:the\s+)?(?:(?:entire|whole|full)\s+)?(?:(?:set\s+of\s+(?:all\s+)?)?(?:(?:positive|non[- ]?negative|non[- ]?zero|nonzero|odd|even)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|rationals?|reals?|real\s+numbers?|primes?)|real\s+line|complex\s+plane|critical\s+(?:line|strip)|ℤ|ℕ|ℚ|ℝ|ℂ|\\mathbb\{[NZQRC]\}|(?-i:[NZQRC])\b)"
    r"|\bon\s+(?:the\s+)?(?:critical\s+(?:line|strip)|re\s*\([^)]+\)\s*=|real\s+line|complex\s+plane|upper\s+half[- ]plane)\b"
    r")",
    re.IGNORECASE,
)

_UNIVERSAL_NAMED_CONJECTURE_RE = re.compile(
    r"(?:"
    r"\bgoldbach(?:'s)?(?:\s+conjecture)?\b"
    r"|\bfermat(?:'s)?\s+last\s+theorem\b"
    r"|\briemann\s+hypothesis\b"
    r"|\bcollatz(?:\s+conjecture)?\b"
    r"|\b3\s*n\s*\+\s*1\s+(?:problem|conjecture)\b"
    r"|\btwin\s+prime(?:\s+conjecture)?\b"
    r"|\bconjecture\b"
    r"|\b(?:abc|hodge|beal(?:'s)?|legendre(?:'s)?|catalan(?:'s)?|poincar[eé]|kakeya|schanuel(?:'s)?|artin(?:'s)?|landau(?:'s)?|erd[oő]s[\s–—-]+straus)\s+(?:conjecture|hypothesis)\b"
    r"|\bbirch\s+and\s+swinnerton[- ]?dyer\b"
    r"|\bnavier[- ]?stokes\b|\byang[- ]?mills\b|\bcontinuum\s+hypothesis\b"
    r"|\bprime\s+number\s+theorem\b|\bhalting\s+problem\b|\bg[oö]del(?:'s)?\s+incompleteness\b"
    r"|\bp\s*(?:!=|≠|=|==|vs\.?|versus)\s*np\b"
    r"|\bnp\s*(?:!=|≠|=|==|vs\.?|versus)\s*co[- ]?np\b"
    r"|\bp\s*(?:!=|≠|=|==|vs\.?|versus)\s*pspace\b"
    r"|\bl\s*(?:!=|≠|=|==|vs\.?|versus)\s*nl\b"
    r"|\b(?:prove|disprove|settle|resolve|does)\s+(?:that\s+|the\s+)?(?:[\w\u00c0-\u024f'–—-]+\s+){0,4}(?:conjecture|hypothesis|last\s+theorem|open\s+problem|millennium\s+problem)\b"
    r")",
    re.IGNORECASE,
)

# Pass v14 S2-F1 + Pass v15 S2-1/S2-2: Strip explicitly upper-bounded finite quantifier clauses BEFORE running
# `_UNIVERSAL_EXPLICIT_RE` (fixes FPs on `"Verify for all integers n with 4 <= n <= 1000 that Goldbach holds"`
# and `"Check every even integer between 4 and 1000"`), require strictly closed finite numeric brace sets
# (rejecting infinite `{4, 6, 8, ...}` and set-builder `{k in N : k >= 2}` / `{m | m > 0}`), and strip
# non-restrictive methodological/parenthetical/semicolon decoys (`using a test between 4 and 1000`,
# `(preliminary scan up to 1000)`, `(baseline checked for n in {3, 4})`, `; we first checked k <= 100`)
# BEFORE checking `_FINITE_BOUNDED_SCOPE_RE`!
_FINITE_NUM_LIT = r"-?\d[\d,_]*(?:\s*\^\s*\d+)?"
_FINITE_VAR_LIST = r"[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*"
_FINITE_BRACE_SET = (
    r"\{\s*(?:"
    + _FINITE_NUM_LIT
    + r"(?:\s*,\s*"
    + _FINITE_NUM_LIT
    + r")*(?:\s*,\s*(?:\.\.\.|…)\s*,\s*"
    + _FINITE_NUM_LIT
    + r")*|"
    + _FINITE_NUM_LIT
    + r"\s*(?:\.\.|…)\s*"
    + _FINITE_NUM_LIT
    + r")\s*\}"
)
# Two-sided discrete ranges vs explicit finite brace sets (Pass v17 S2-NEVER strip continuous real intervals
# `between 0 and 1`, `0 < x < 1`, `from 0 to 1`, or lower-unbounded `n <= 1000 in Z`, while supporting `element x in {...}`!)
_FINITE_RANGE_BOUND = (
    r"(?:\bbetween\s+" + _FINITE_NUM_LIT + r"\s+and\s+" + _FINITE_NUM_LIT + r"\b"
    + r"|\bfrom\s+" + _FINITE_NUM_LIT + r"\s+(?:to|through)\s+" + _FINITE_NUM_LIT + r"\b)"
)
_FINITE_SET_BOUND = r"\bin\s*" + _FINITE_BRACE_SET
# One-sided upper bound (ONLY finite when domain is nonnegative/natural/even-Goldbach, NOT bare signed `integers`,
# `in Z`, `with n in Z`, or continuous `in R` / `where n is real` — closes Pass v18 S2-!)
_FINITE_ONE_SIDED_UPPER = (
    r"(?:(?:<=|≤|<)\s*" + _FINITE_NUM_LIT + r"(?!\d)"
    + r"|\bup\s+to\s+" + _FINITE_NUM_LIT + r"(?!\d)\b"
    + r"|\b(?:below|under|less\s+than|at\s+most)\s+" + _FINITE_NUM_LIT + r"(?!\d)\b)"
    + r"(?!\s*(?:(?:,\s*|\b(?:with|where|for|and)\s+)?(?:[a-z][a-z0-9_']*\s+)?)?(?:∈|\\in|\bin\b|\bis\s+(?:an?\s+)?|\bare\s+)\s*(?:ℤ|(?-i:[ZRQC])\b|ℝ|ℚ|ℂ|\\mathbb\{[ZRQC]\}|integers?|reals?|real\s+numbers?|rationals?|complex))"
)
_CONTINUOUS_DOMAIN_HINT_RE = re.compile(
    r"(?:ℝ|ℚ|ℂ|\\mathbb\{[RQC]\}|(?:∈|\\in|\bin\b)\s*(?-i:[RQC])\b|\b(?:reals?|real\s+numbers?|real[- ]valued|rationals?|rational\s+numbers?|complex\s+numbers?|continuous\s+(?:interval|domain|range)|on\s+the\s+interval)\b)",
    re.IGNORECASE,
)
_FINITE_NONNEG_QUAL = r"(?:(?:positive|non[- ]?negative|natural|whole|prime|composite)\s+|(?:even|odd)\s+(?!integers?\b))"
_FINITE_ANY_QUAL = r"(?:(?:even|odd|positive|non[- ]?negative|natural|whole|prime|composite)\s+)*"
_FINITE_DISCRETE_REQ = (
    r"(?:(?:(?:even|odd|positive|non[- ]?negative|natural|whole|prime|composite)\s+)*"
    r"(?:integers?|naturals?(?:\s+numbers?)?|primes?|digits?)\s+"
    r"|(?:even|odd|natural|whole|prime|composite)\s+(?:numbers?\s+|values?\s+)?)"
)
_FINITE_NOUN_OPT = r"(?:(?:integers?|naturals?(?:\s+numbers?)?|numbers?|values?|primes?|elements?|items?|members?|cases?|inputs?|points?)\s+)?"
_FINITE_INT_IDX = r"(?:n|k|m|i|j|p|q)(?:[0-9_'])?"
_FINITE_UPPER_GT1 = r"(?:[2-9]\d*|1\d+)(?:[\d,_]*(?:\s*\^\s*\d+)?)?"

# Pass v16 S2-N1..N5 & S2-FP1/FP2 + Pass v17 S2-
# Support explicit finite brace sets for any noun/variable (`for every element x in {2, 4, 6, 8, 10}`, `x, y in {1, 2, 3}`);
# Require discrete domain keyword OR integer-index convention (`n/k/m/p/q` with upper bound >= 2 and `<=`) for ranges,
# so continuous real intervals (`for all x between 0 and 1`, `0 < x < 1`, `for all x from 0 to 1`) are NEVER stripped;
# NEVER strip lower-unbounded signed `for all integers n <= 1000` or `for all n <= 1000 in Z`!
_FINITE_BOUNDED_QUANTIFIER_RE = re.compile(
    r"(?:"
    # 1. Explicit finite brace set `{a, b, c}` for ANY variable(s) & descriptor noun (`element`, `integer`, `value`, ...)
    r"\b(?:for\s+)?(?:all|every|each)\s+" + _FINITE_ANY_QUAL + _FINITE_NOUN_OPT
    + r"(?:" + _FINITE_VAR_LIST + r"\s+(?:(?:with|satisfying|where|such\s+that)\s+)?)?"
    + _FINITE_SET_BOUND
    # 2. Explicit discrete two-sided inequality with `with`/`satisfying`/`where`/`such that`: `[for] all integers n with 4 <= n <= 1000`
    + r"|\b(?:for\s+)?(?:all|every|each)\s+" + _FINITE_DISCRETE_REQ
    + r"(?P<qv1>[a-z][a-z0-9_']*)\s+(?:with|satisfying|where|such\s+that)\s+"
    + _FINITE_NUM_LIT + r"\s*(?:<=|≤|<)\s*(?P=qv1)\s*(?:<=|≤|<)\s*" + _FINITE_NUM_LIT
    # 3. Bare integer-index two-sided `<=` inequality with upper bound >= 2: `[for] all n with 1 <= n <= 100`
    + r"|\b(?:for\s+)?(?:all|every|each)\s+"
    + r"(?P<qv1b>" + _FINITE_INT_IDX + r")\s+(?:with|satisfying|where|such\s+that)\s+"
    + _FINITE_NUM_LIT + r"\s*(?:<=|≤)\s*(?P=qv1b)\s*(?:<=|≤)\s*" + _FINITE_UPPER_GT1
    # 4. Explicit discrete or integer-index inline two-sided bound: `[for] all [even integers] 4 <= n <= 1000`
    + r"|\b(?:for\s+)?(?:all|every|each)\s+" + _FINITE_DISCRETE_REQ
    + _FINITE_NUM_LIT + r"\s*(?:<=|≤|<)\s*[a-z][a-z0-9_']*\s*(?:<=|≤|<)\s*" + _FINITE_NUM_LIT
    + r"|\b(?:for\s+)?(?:all|every|each)\s+"
    + _FINITE_NUM_LIT + r"\s*(?:<=|≤)\s*" + _FINITE_INT_IDX + r"\s*(?:<=|≤)\s*" + _FINITE_UPPER_GT1
    # 5. Discrete `between A and B` / `from A to B` (requires discrete noun OR integer index `n/k/m` with upper bound >= 2!)
    + r"|\b(?:for\s+)?(?:all|every|each)\s+" + _FINITE_DISCRETE_REQ
    + r"(?:" + _FINITE_VAR_LIST + r"\s+(?:(?:with|satisfying|where|such\s+that)\s+)?)?"
    + _FINITE_RANGE_BOUND
    + r"|\b(?:for\s+)?(?:all|every|each)\s+" + _FINITE_INT_IDX + r"\s+(?:(?:with|satisfying|where|such\s+that)\s+)?"
    + r"(?:\bbetween\s+" + _FINITE_NUM_LIT + r"\s+and\s+" + _FINITE_UPPER_GT1 + r"\b"
    + r"|\bfrom\s+" + _FINITE_NUM_LIT + r"\s+(?:to|through)\s+" + _FINITE_UPPER_GT1 + r"\b)"
    # 5b. Pass v22 S2-FP-1: Explicit discrete two-sided verbal bounds (`Every even integer exceeding 2 and at most 1000`,
    # `for all even n exceeding 2 up to 1000`, `for all integers n >= 4 and <= 1000`) — strictly finite!
    + r"|\b(?:for\s+)?(?:all|every|each)\s+" + _FINITE_DISCRETE_REQ
    + r"(?:(?P<qv_lb>" + _FINITE_VAR_LIST + r")\s+)?"
    + r"(?:(?:with|satisfying|where|such\s+that)\s+(?:(?P=qv_lb)\s*)?)?"
    + r"(?:(?:strictly\s+)?(?:greater\s+than|exceeding|above|more\s+than|larger\s+than|at\s+least|>=|≥|>)\s+" + _FINITE_NUM_LIT
    + r"(?:\s*(?:,\s*|\band\s+|\s+))(?:(?:(?P=qv_lb)\s*)?(?=(?:<=|≤|<)))?)"
    + _FINITE_ONE_SIDED_UPPER
    + r"|\b(?:for\s+)?(?:all|every|each)\s+(?P<qv_lbi>" + _FINITE_INT_IDX + r")\s+"
    + r"(?:(?:with|satisfying|where|such\s+that)\s+(?P=qv_lbi)\s*)?"
    + r"(?:(?:strictly\s+)?(?:greater\s+than|exceeding|above|more\s+than|larger\s+than|at\s+least|>=|≥|>)\s+" + _FINITE_NUM_LIT
    + r"(?:\s*(?:,\s*|\band\s+|\s+))(?:(?P=qv_lbi)\s*)?)"
    + r"(?:(?:<=|≤|<)\s*" + _FINITE_UPPER_GT1 + r"(?!\d)|\b(?:up\s+to|below|under|less\s+than|at\s+most)\s+" + _FINITE_UPPER_GT1 + r"(?!\d)\b)"
    # 5c. Pass v26 S2-FP-1: Explicit discrete closed integer interval `[a, b]` (`for every integer n in [0, 39]`)
    + r"|\b(?:for\s+)?(?:all|every|each)\s+" + _FINITE_DISCRETE_REQ
    + r"(?:" + _FINITE_VAR_LIST + r"\s*(?:∈|\\in|\bin\b)\s*)"
    + r"\[\s*" + _FINITE_NUM_LIT + r"\s*,\s*" + _FINITE_NUM_LIT + r"\s*\]"
    # 6. One-sided upper bound ONLY when domain is nonnegative (`positive|nonnegative|natural|whole|even n` — NEVER bare `integers n <= 1000` or `n <= 1000 in Z`,
    # and `qv2` MUST be a genuine mathematical variable token `[a-z](?:_[a-z0-9]+|[0-9]+|')?`, NEVER an English word like `except`/`excluding`/`omitting`/`disregarding`!)
    + r"|\b(?:for\s+)?(?:all|every|each)\s+(?:"
    + _FINITE_NONNEG_QUAL + r"(?:(?:even|odd|positive|non[- ]?negative|natural|whole|prime|composite)\s+)*" + _FINITE_NOUN_OPT
    + r"|(?:naturals?(?:\s+numbers?)?|primes?)\s+|(?=" + _FINITE_INT_IDX + r"\s*(?:<=|≤|<|\bup\s+to\b)))"
    + r"(?P<qv2>[a-z](?:_[a-z0-9]+|[0-9]+|')?)\b\s+(?:(?:with|satisfying|where|such\s+that)\s+(?P=qv2)\s*)?" + _FINITE_ONE_SIDED_UPPER
    + r"|\b(?:for\s+)?(?:all|every|each)\s+(?:"
    + _FINITE_NONNEG_QUAL + r"(?:(?:even|odd|positive|non[- ]?negative|natural|whole|prime|composite)\s+)*" + _FINITE_NOUN_OPT
    + r"|(?:naturals?(?:\s+numbers?)?|primes?)\s+|(?=" + _FINITE_INT_IDX + r"\s*(?:<=|≤|<)))"
    + r"(?:[a-z](?:_[a-z0-9]+|[0-9]+|')?\b\s*)?" + _FINITE_ONE_SIDED_UPPER
    # 7. Pass v23 + Pass v24 + Pass v25 + Pass v27 S2-Bounded finite negations:
    # Two-sided bounds (`1 <= x <= 20`), brace sets (`in {1,2,3}`), and discrete ranges work for integers/solutions;
    # one-sided upper bounds (`n <= 10000`) require an explicit non-negative domain (`positive`/`natural`/etc.) so
    # lower-unbounded signed `"There is no integer solution for x <= 100"` is NEVER stripped!
    + r"|\b(?:(?:there\s+(?:is|are|exists?)\s+)?no|there\s+(?:does|do)\s+not\s+exist\s+(?:an?\s+|any\s+)?)\s*"
    + r"(?:(?:positive|non[- ]?negative|natural|whole|even|odd|prime|composite|integer|integral)\s+)*"
    + r"(?:counterexamples?|solutions?|witnesses?|exceptions?|cases?|instances?|failures?)\s+(?:exists?\s+)?(?:among|in|for|with)\s+"
    + r"(?:(?:(?:positive|non[- ]?negative|natural|whole|even|odd|prime|composite)\s+)*"
    + r"(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|cases?)\s+)?"
    + r"(?:" + _FINITE_NUM_LIT + r"\s*(?:<=|≤|<)\s*[a-z][a-z0-9_']*\s*(?:<=|≤|<)\s*" + _FINITE_NUM_LIT
    + r"(?:\s+and\s+" + _FINITE_NUM_LIT + r"\s*(?:<=|≤|<)\s*[a-z][a-z0-9_']*\s*(?:<=|≤|<)\s*" + _FINITE_NUM_LIT + r")*"
    + r"|[a-z][a-z0-9_']*\s*(?:(?:with|satisfying|where|such\s+that)\s+[a-z][a-z0-9_']*\s*)?"
    + r"(?:\bin\s*" + _FINITE_BRACE_SET + r"|" + _FINITE_RANGE_BOUND + r")"
    + r"|" + _FINITE_RANGE_BOUND + r"|" + _FINITE_SET_BOUND + r")"
    + r"|\b(?:(?:there\s+(?:is|are|exists?)\s+)?no|there\s+(?:does|do)\s+not\s+exist\s+(?:an?\s+|any\s+)?)\s*"
    + r"(?:(?:positive|non[- ]?negative|natural|whole|prime)\s+)+(?:(?:even|odd|integer|integral)\s+)*"
    + r"(?:counterexamples?|solutions?|witnesses?|exceptions?|cases?|instances?|failures?)\s+(?:exists?\s+)?(?:among|in|for|with)\s+"
    + r"(?:(?:(?:positive|non[- ]?negative|natural|whole|even|odd|prime|composite)\s+)*"
    + r"(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|cases?)\s+)?"
    + r"[a-z][a-z0-9_']*\s*(?:(?:with|satisfying|where|such\s+that)\s+[a-z][a-z0-9_']*\s*)?(?:<=|≤|<)\s*" + _FINITE_NUM_LIT + r"(?!\d)"
    + r"|\b(?:(?:there\s+(?:is|are|exists?)\s+)?no|there\s+(?:does|do)\s+not\s+exist\s+(?:an?\s+|any\s+)?)\s*"
    + r"(?:counterexamples?|solutions?|witnesses?|exceptions?|cases?|instances?|failures?)\s+(?:exists?\s+)?(?:among|in|for|with)\s+"
    + r"(?:(?:positive|non[- ]?negative|natural|whole|prime)\s+)+(?:(?:even|odd)\s+)*"
    + r"(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|cases?)\s+"
    + r"[a-z][a-z0-9_']*\s*(?:(?:with|satisfying|where|such\s+that)\s+[a-z][a-z0-9_']*\s*)?(?:<=|≤|<)\s*" + _FINITE_NUM_LIT + r"(?!\d)"
    + r"|\b(?:(?:there\s+(?:is|are|exists?)\s+)?no|there\s+(?:does|do)\s+not\s+exist\s+(?:an?\s+|any\s+)?)\s*"
    + r"(?:satisfying\s+(?:assignment|valuation|truth\s+assignment|model)|model|solution)\s+"
    + r"(?:for|of|to)\s+(?:the\s+|this\s+|a\s+|given\s+)?"
    + r"(?:(?:given\s+|specific\s+)?\d+[- ]variable\s+(?:\d+[- ]?sat\s+|boolean\s+|propositional\s+)?(?:cnf(?:\s+formula)?|sat\s+(?:instance|formula)|formula|clause\s+set)"
    + r"|(?:given\s+|specific\s+)?(?:\d+[- ]?sat\s+|boolean\s+|propositional\s+)?(?:cnf(?:\s+formula)?|sat\s+(?:instance|formula)|formula|clause\s+set)\s+(?:on|over|in|with)\s+\d+\s+(?:boolean\s+)?variables?)"
    + r"|\b(?:(?:given\s+|specific\s+)?\d+[- ]variable\s+(?:\d+[- ]?sat\s+|boolean\s+|propositional\s+)?(?:cnf(?:\s+formula)?|sat\s+(?:instance|formula)|formula|clause\s+set)"
    + r"|(?:given\s+|specific\s+)?(?:\d+[- ]?sat\s+|boolean\s+|propositional\s+)?(?:cnf(?:\s+formula)?|sat\s+(?:instance|formula)|formula|clause\s+set)\s+(?:on|over|in|with)\s+\d+\s+(?:boolean\s+)?variables?)"
    + r"\s+(?:has|admits?)\s+(?:no|zero)\s+(?:satisfying\s+(?:assignment|valuation|truth\s+assignment|model)|model|solution)s?\b"
    + r"|\b(?:(?:there\s+(?:is|are|exists?)\s+)?no|there\s+(?:does|do)\s+not\s+exist\s+(?:an?\s+|any\s+)?)\s*"
    + _FINITE_ANY_QUAL + _FINITE_NOUN_OPT + _FINITE_VAR_LIST
    + r"\s*(?:(?:with|satisfying|where|such\s+that)\s+)?" + _FINITE_SET_BOUND
    + r"|\b(?:(?:there\s+(?:is|are|exists?)\s+)?no|there\s+(?:does|do)\s+not\s+exist\s+(?:an?\s+|any\s+)?)\s*"
    + _FINITE_DISCRETE_REQ + r"(?P<qv_neg>[a-z][a-z0-9_']*)\s+(?:with|satisfying|where|such\s+that)\s+"
    + _FINITE_NUM_LIT + r"\s*(?:<=|≤|<)\s*(?P=qv_neg)\s*(?:<=|≤|<)\s*" + _FINITE_NUM_LIT
    + r"|\bnever\s+(?:holds?|fails?|occurs?|exists?|satisfies|vanishes?)\s+(?:for|on|among|in)\s+(?:any|all|every|each)\s+"
    + r"(?:(?:positive|non[- ]?negative|natural|whole|even|odd|prime|composite)\s+)*"
    + r"(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|cases?)\s+"
    + r"(?:" + _FINITE_NUM_LIT + r"\s*(?:<=|≤|<)\s*[a-z][a-z0-9_']*\s*(?:<=|≤|<)\s*" + _FINITE_NUM_LIT
    + r"|[a-z][a-z0-9_']*\s*(?:(?:with|satisfying|where|such\s+that)\s+[a-z][a-z0-9_']*\s*)?(?:\bin\s*" + _FINITE_BRACE_SET + r"|" + _FINITE_RANGE_BOUND + r")"
    + r"|" + _FINITE_RANGE_BOUND + r"|" + _FINITE_SET_BOUND + r")"
    + r"|\bnever\s+(?:holds?|fails?|occurs?|exists?|satisfies|vanishes?)\s+(?:for|on|among|in)\s+(?:any|all|every|each)\s+"
    + r"(?:(?:positive|non[- ]?negative|natural|whole|prime)\s+)+(?:(?:even|odd)\s+)*"
    + r"(?:integers?|naturals?(?:\s+numbers?)?|numbers?|primes?|cases?)\s+"
    + r"[a-z][a-z0-9_']*\s*(?:(?:with|satisfying|where|such\s+that)\s+[a-z][a-z0-9_']*\s*)?(?:<=|≤|<)\s*" + _FINITE_NUM_LIT + r"(?!\d)"
    + r")",
    re.IGNORECASE,
)

_COMPACT_REAL_BOX_QUANTIFIER_RE = re.compile(
    r"\b(?:for(?:\s+(?:all|every|each|any))?|(?:all|every|each)\s+real(?:s|\s+numbers?)?)\s+"
    + r"(?:\(\s*" + _FINITE_VAR_LIST + r"\s*\)|" + _FINITE_VAR_LIST + r")"
    + r"\s*(?:∈|\\in|\bin\b|\bon\b)\s*\[\s*-?\d+(?:\.\d+)?\s*,\s*-?\d+(?:\.\d+)?\s*\](?:\s*\^\s*\d+)?"
    + r"(?:\s*(?:×|x|\*)\s*\[\s*-?\d+(?:\.\d+)?\s*,\s*-?\d+(?:\.\d+)?\s*\](?:\s*\^\s*\d+)?)*",
    re.IGNORECASE,
)

# Pass v26 S2-FP-1: Reinforcement words inside a clause ALREADY explicitly scoped by a stripped finite/compact
# quantifier (`For all integers n with 1 <= n <= 500, verify that no counterexample exists`, `... is always even`,
# `For all x in [0, 1], x^2 + 1 never vanishes`). NEVER strips new domain quantifiers or unbounded variables!
_BOUNDED_CLAUSE_REINFORCEMENT_RE = re.compile(
    r"(?:"
    r"\b(?:is|are)\s+always\b"
    r"|\balways\s+(?:holds?|true|valid|even|odd|positive|negative|non[- ]?negative|divisible|greater|less|equal|satisfies|satisfy|bounded|invertible|prime|composite)\b"
    r"|\bnever\s+(?:vanish(?:es|ed|ing)?|holds?|fails?|satisf(?:y|ies)|equals?|divides?|occurs?|hits?|takes?|reaches?|attains?|becomes?)\b"
    r"|\b(?:there\s+(?:is|are|exists?)\s+)?no\s+(?:counterexamples?|exceptions?|failures?|violations?)\b"
    r"|\b(?:counterexamples?|exceptions?)\s+(?:does|do)\s+not\s+exist\b"
    r")",
    re.IGNORECASE,
)

_FINITE_BRACE_ONLY_QUANTIFIER_RE = re.compile(
    r"\b(?:for\s+)?(?:all|every|each)\s+"
    + r"(?:(?:even|odd|positive|non[- ]?negative|natural|whole|prime|composite|real|rational|complex)\s+)*"
    + _FINITE_NOUN_OPT
    + r"(?:" + _FINITE_VAR_LIST + r"\s+(?:(?:with|satisfying|where|such\s+that)\s+)?)?"
    + _FINITE_SET_BOUND,
    re.IGNORECASE,
)

_METHOD_BOUNDED_DECOY_RE = re.compile(
    r"(?:"
    r"\b(?:using|via|with|by|through|after|from|assisted\s+by|guided\s+by|based\s+on|following|given)\s+"
    r"(?:an?\s+|the\s+|our\s+|prior\s+|initial\s+|preliminary\s+|baseline\s+|finite\s+)*"
    r"(?:tests?|testing|checks?|checking|scans?|scanning|search(?:es)?|enumerations?|computations?|runs?|verifications?|witness(?:es)?|certificates?|tables?|samples?|solvers?|oracles?|experiments?|benchmarks?|baselines?|observing|observation(?:s)?|inspecting|inspection|exploring)\s+"
    r"(?:(?:conducted|performed|run|executed|checked|verified|computed)\s+)?"
    r"(?:(?:up\s+to|below|under|for|on|through|over|between|from)\s+)?"
    r"(?:(?:all\s+)?(?:even\s+|odd\s+|positive\s+)?(?:integers?\s+|numbers?\s+)?)?"
    r"(?:[a-z]\s*(?:=|<=|≤|<|\bin\b)\s*)?"
    r"(?:" + _FINITE_NUM_LIT + r"(?:\s+(?:and|to|through)\s+" + _FINITE_NUM_LIT + r")?|\{[^}]{1,80}\}|\[\s*" + _FINITE_NUM_LIT + r"\s*,\s*" + _FINITE_NUM_LIT + r"\s*\])"
    # Parenthetical AND square-bracket decoys (`(e.g., n <= 1000)`, `(for example, n in {1, 2, 3})`, `[benchmark up to 10^6]`, `(preliminary scan up to 1000)`, `(not merely below 10^6)`)
    + r"|\([^)]{0,180}(?:\be\.g\.|\bi\.e\.|\b(?:for\s+example|for\s+instance|such\s+as|say|preliminary|initial|initially|baseline|prior|earlier|pilot|sanity|checked|tested|scanned|computed|verified|benchmark|sample|toy|so\s+far|noting|assuming|starting\s+from|we\s+(?:first|already|previously)|not\s+(?:just|merely|only|solely|simply|limited\s+to|restricted\s+to)|rather\s+than|instead\s+of)\b)[^)]{0,180}\)"
    + r"|\[[^\]]{0,180}(?:\be\.g\.|\bi\.e\.|\b(?:for\s+example|preliminary|initial|baseline|prior|pilot|sanity|checked|tested|scanned|computed|verified|benchmark|sample|toy|up\s+to|from|between|not\s+(?:just|merely|only))\b|\bin\s*\{)[^\]]{0,180}\]"
    # Pass v27 S2-Contrastive / negated bounded decoys (`beyond n <= 1000`, `not just up to 1000`,
    # `not merely below 10^6`, `rather than only for p <= 10000`, `instead of n in {1, 2, 3}`) NEVER restrict a conjecture!
    + r"|\b(?:beyond|past|outside|exceeding|transcending)\s+(?:(?:merely|just|only)\s+)?(?:the\s+)?(?:(?:known|verified|checked|tested|finite)\s+)?(?:(?:cases?|range|bound|limit|threshold|interval)\s+)?(?:(?:for|on|over)\s+)?(?:(?:all|every)\s+)?(?:[a-z]\s*(?:<=|≤|<|=|\bin\b)\s*|up\s+to\s+|below\s+|under\s+|less\s+than\s+|at\s+most\s+|between\s+" + _FINITE_NUM_LIT + r"\s+and\s+|from\s+" + _FINITE_NUM_LIT + r"\s+(?:to|through)\s+)?(?:" + _FINITE_NUM_LIT + r"|\{[^}]{1,80}\})"
    + r"|(?:,\s*)?\b(?:not\s+(?:just|merely|only|solely|simply|limited\s+to|restricted\s+to)|rather\s+than(?:\s+(?:just|merely|only))?|instead\s+of(?:\s+(?:just|merely|only))?)\s+(?:(?:for|on|over|cases?)\s+)*(?:(?:all|every)\s+)?(?:(?:even|odd|positive|natural)\s+)?(?:(?:integers?|numbers?|primes?)\s+)?(?:[a-z]\s*(?:<=|≤|<|=|\bin\b)\s*|up\s+to\s+|below\s+|under\s+|less\s+than\s+|at\s+most\s+|between\s+" + _FINITE_NUM_LIT + r"\s+and\s+|from\s+" + _FINITE_NUM_LIT + r"\s+(?:to|through)\s+)(?:" + _FINITE_NUM_LIT + r"|\{[^}]{1,80}\})"
    # Clause-level / comma / em-dash / semicolon decoys — STOP AT `,`/`.`/`;` so `"After noting k <= 100, prove for all ..."`
    # NEVER swallows the main clause after the comma, AND strip historical/known-case/warm-up decoys like
    # `"; note that k < 1000 is already settled"`, `", although k <= 10^6 is already verified"`,
    # `", and we verified n <= 1000 as a warm-up"` (Pass v17 + Pass v18 + Pass v20 S2-!
    + r"|(?:[;:.,—–-]\s*(?:and\s+|but\s+|while\s+|where\s+|although\s+|though\s+)?|\b(?:and|while|where|although|though|after)\s+)(?:(?:we\s+(?:(?:first|initially|previously|already|also|only)\s+)?|(?:a\s+|the\s+)?(?:preliminary|initial|baseline|prior|sanity|pilot|historical|previous|warm[- ]?up)\s+(?:scan|check|test|run|search|enumeration|verification|computation|work|results?)\s+)(?:checked|tested|verified|scanned|computed|enumerated|covered|ran|confirmed|settled|established|proved|up\s+to|for|on|between)|(?:note|noting|recall|recalling|remember|observing|assuming|starting\s+from|beginning\s+with|beginning\s+from|given|knowing|it\s+is\s+(?:already\s+)?(?:known|settled|verified|checked|established|proved))\s+(?:that\s+)?(?:(?:we\s+(?:(?:have|first|already|previously)\s+)?(?:checked|tested|verified|scanned|computed|enumerated)\s+)?(?:cases?\s+|all\s+cases?\s+)?(?:[a-z]\s*(?:<=|≤|<|=|\bin\b)|up\s+to|below|under|for\s+[a-z])))[^.,;:]{0,110}"
    + r"|\bassuming\s+[a-z]\s*(?:<=|≤|<)\s*" + _FINITE_NUM_LIT
    + r"|\b(?:with|to|within|at|up\s+to)\s+(?:an?\s+)?(?:absolute\s+|relative\s+|approximation\s+|numerical\s+|error\s+)?(?:tolerance|error|precision|accuracy|epsilon|margin|residual|gap|slack)\s*(?:of\s+)?(?:[a-zεϵδ]\s*(?:<=|≤|<|=)\s*)?\d+(?:\.\d+)?(?:e[+-]?\d+)?"
    + r")",
    re.IGNORECASE,
)

_FINITE_NOUN_CARDINALITY_RE = re.compile(
    r"(?:"
    r"\b(?:for\s+)?(?:all|every|each)\s+"
    r"(?:(?:distinct|non[- ]?adjacent|adjacent|ordered|unordered)\s+)?"
    r"(?:vertex|vertices|node|nodes|edge|edges|pair|pairs|triple|triples|row|rows|column|columns|entry|entries|item|items|element|elements|sample|samples|clause|clauses|variable|variables|case|cases)"
    r"(?:\s+(?P<nvars>[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*))?"
    r"\s+(?:in|of|on)\s+(?:a|an|this|the|that|any\s+given|a\s+fixed|the\s+given)\s+"
    r"\d+[- ](?:vertex|node|edge|variable|clause|row|column|element|item|sample|point|dim|dimensional)\s+[a-z][a-z0-9_-]*"
    r"|\b(?:for\s+)?(?:all|every|each)\s+(?:of\s+the\s+)?\d+\s+"
    r"(?:vertices|nodes|edges|pairs|triples|rows|columns|entries|items|elements|samples|clauses|variables|cases)\b"
    r"|\b(?:there\s+(?:is|are|exists?)\s+no|no)\s+[a-z][a-z0-9_-]*(?:\s+(?:of|with)\s+[a-z0-9_-]+(?:\s+\d+)?){0,3}\s+(?:in|on|of)\s+(?:this|the|that|the\s+given|a\s+fixed)\s+\d+[- ](?:vertex|node|edge|variable|clause|row|column|element|item|sample|point)\s+[a-z][a-z0-9_-]*"
    r")",
    re.IGNORECASE,
)

_PROSE_NON_DOMAIN_UNITS = (
    r"(?:pages?|lemmas?|lines?|steps?|words?|sentences?|paragraphs?|chapters?|"
    r"sections?|parts?|items?|claims?|examples?|figures?|tables?|equations?|"
    r"footnotes?|appendices|appendix|slides?|bullets?|notes?|remarks?|definitions?|corollaries|propositions?|"
    r"minutes?|hours?|seconds?|years?|months?|days?|weeks?|centuries|decades|"
    r"cores?|gpus?|cpus?|tpus?|threads?|nodes?|servers?|machines?|workers?|clusters?|dollars?|usd|gb|mb|tb|kb|"
    r"iterations?|epochs?|queries|calls?|runs?|trials?|samples?|experiments?|benchmarks?|"
    r"theorems?|proofs?|attempts?|axioms?|bytes?|bits?|kilobytes?|megabytes?|citations?|references?|"
    r"symbols?|characters?|chars?|formulas?|assumptions?|hypotheses|hypothesis|clauses?|tokens?|expressions?|predicates?|statements?)"
)

_FINITE_BOUNDED_SCOPE_RE = re.compile(
    r"(?:"
    r"\bon\s+the\s+finite\s+(?:set|domain|range|interval)\b"
    r"|(?<!\bnot\s)(?<!\bnever\s)\bup\s+to\s+(?:[nN]\s*=\s*)?" + _FINITE_UPPER_GT1 + r"(?!\s+" + _PROSE_NON_DOMAIN_UNITS + r"\b)\b"
    r"|(?<!\bnot\s)(?<!\bnever\s)\b(?:below|under|less\s+than|at\s+most)\s+" + _FINITE_UPPER_GT1 + r"(?!\s+" + _PROSE_NON_DOMAIN_UNITS + r"\b)\b"
    r"|\bbetween\s+" + _FINITE_NUM_LIT + r"\s+and\s+" + _FINITE_UPPER_GT1 + r"(?!\s+" + _PROSE_NON_DOMAIN_UNITS + r"\b)\b"
    r"|\bfrom\s+" + _FINITE_NUM_LIT + r"\s+(?:to|through)\s+" + _FINITE_UPPER_GT1 + r"(?!\s+" + _PROSE_NON_DOMAIN_UNITS + r"\b)\b"
    r"|\b(?:(?:for\s+(?:(?:all|every|each)\s+)?(?:(?:even|odd|positive|non[- ]?negative|natural|whole|prime|composite)\s+)*(?:(?:integers?|naturals?|numbers?|primes?)\s+)?|(?:on|over|where|restricted\s+to|limited\s+to)\s+|" + _FINITE_NUM_LIT + r"\s*(?:<=|≤|<)\s*))[a-z]\s*(?:<=|≤|<)\s*" + _FINITE_UPPER_GT1 + r"\b"
    r"|\bin\s*" + _FINITE_BRACE_SET
    + r")",
    re.IGNORECASE,
)


_ALWAYS_INFINITE_CONJECTURE_RE = re.compile(
    r"(?:"
    r"\briemann\s+hypothesis\b"
    r"|\bbirch\s+and\s+swinnerton[- ]?dyer\b"
    r"|\bnavier[- ]?stokes\b|\byang[- ]?mills\b|\bcontinuum\s+hypothesis\b"
    r"|\b(?:hodge|poincar[eé]|kakeya|schanuel(?:'s)?)\s+(?:conjecture|hypothesis)\b"
    r"|\bprime\s+number\s+theorem\b|\bhalting\s+problem\b|\bg[oö]del(?:'s)?\s+incompleteness\b"
    r"|\bp\s*(?:!=|≠|=|==|vs\.?|versus)\s*np\b"
    r"|\bnp\s*(?:!=|≠|=|==|vs\.?|versus)\s*co[- ]?np\b"
    r"|\bp\s*(?:!=|≠|=|==|vs\.?|versus)\s*pspace\b"
    r"|\bl\s*(?:!=|≠|=|==|vs\.?|versus)\s*nl\b"
    r")",
    re.IGNORECASE,
)
_INTERNAL_CONJECTURE_PRED_NUMBER_RE = re.compile(
    r"(?:"
    r"\b(?:sums?|products?|composed|consist(?:ing)?|expressible\s+as\s+(?:a\s+)?sum)\s+of\s+(?:at\s+most|less\s+than|under|below|up\s+to)\s+" + _FINITE_NUM_LIT + r"\s+(?:primes?|squares?|cubes?|powers?|terms?|factors?)\b"
    r"|\b(?:in\s+)?dimensions?\s+(?:between\s+" + _FINITE_NUM_LIT + r"\s+and\s+" + _FINITE_NUM_LIT + r"|from\s+" + _FINITE_NUM_LIT + r"\s+(?:to|through)\s+" + _FINITE_NUM_LIT + r"|(?:up\s+to|at\s+most|below|under)\s+" + _FINITE_NUM_LIT + r")\b"
    r")",
    re.IGNORECASE,
)


def _clause_has_unbounded_named_conjecture(clause: str) -> bool:
    if _ALWAYS_INFINITE_CONJECTURE_RE.search(clause):
        return True
    if _UNIVERSAL_NAMED_CONJECTURE_RE.search(clause):
        cleaned = _INTERNAL_CONJECTURE_PRED_NUMBER_RE.sub(" ", clause)
        # Strip historical date spans (`open between 1637 and 1995`, `unsolved from 1742 to 2024`,
        # `resisted attacks from 1742 to 2024`, `formulated between 1930 and 1937`) unless preceded by a
        # mathematical domain noun/variable (`for all n between 1742 and 2024`, `integers from 1742 to 2024`)!
        _HIST_DOMAIN_GUARD_RE = re.compile(
            r"(?:\b(?:for|all|every|each|even|odd|positive|integers?|naturals?|numbers?|primes?|cases?|values?|elements?|dimensions?|terms?|vertices|edges?|graphs?)|\b[A-Za-z])\s*$",
            re.IGNORECASE,
        )
        def _strip_hist_year_span(m_hy: re.Match[str]) -> str:
            pre_ctx = cleaned[max(0, m_hy.start() - 40) : m_hy.start()]
            if _HIST_DOMAIN_GUARD_RE.search(pre_ctx):
                return m_hy.group(0)
            return " "
        cleaned = re.sub(
            r"(?:\b(?:open|unsolved|unresolved|studied|known|posed|conjectured|remained|dating|recorded|"
            r"resisted|attacks?|formulated|stated|proposed|investigated|checked|tested|verified|published|worked|since|active)\s+(?:\w+\s+){0,2})?"
            r"(?:between\s+(?:1\d{3}|20\d{2})\s+and\s+(?:1\d{3}|20\d{2})|from\s+(?:1\d{3}|20\d{2})\s+(?:to|through)\s+(?:1\d{3}|20\d{2}))\b",
            _strip_hist_year_span,
            cleaned,
            flags=re.IGNORECASE,
        )
        cleaned = re.sub(
            r"\b(?:using|with|within|in|taking|requiring|spending|costing|allocating)\s+"
            r"(?:at\s+most|up\s+to|less\s+than|under|below|fewer\s+than)\s+"
            + _FINITE_NUM_LIT
            + r"\s+(?!(?:cases?|integers?|naturals?|numbers?|primes?|values?|elements?|vertices|edges?|graphs?|dimensions?|terms?)\b)[A-Za-z0-9_-]+(?:\s+[A-Za-z0-9_-]+){0,2}\b",
            " ",
            cleaned,
            flags=re.IGNORECASE,
        )
        # Strip arbitrary parentheticals (e.g. `(c <= 10)` or `(with parameter k <= 5)`) unless they explicitly
        # scope the conjecture's domain (`(for all n <= 1000)`, `(up to 10^6)`, `(restricted to n <= 100)`).
        cleaned = re.sub(
            r"\((?!\s*(?:for\s+(?:all|every|each|[a-z]\b)|up\s+to\b|below\b|under\b|between\b|from\b|on\s+the\s+finite\b|restricted\s+to\b|limited\s+to\b))[^)]{0,120}\)",
            " ",
            cleaned,
            flags=re.IGNORECASE,
        )
        if not _FINITE_BOUNDED_SCOPE_RE.search(cleaned):
            return True
    return False


_BOUNDED_VAR_EXTRACT_RE = re.compile(
    r"(?:"
    r"(?:<=|≤|<)\s*([a-z][a-z0-9_']*)\s*(?:<=|≤|<)"
    r"|\b([a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*)\s*(?:∈|\\in|\bin\b|\bon\b|<=|≤|<|\b(?:up\s+to|between|from|with|satisfying|where|such\s+that)\b)"
    r"|\(\s*([a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*)\s*\)\s*(?:∈|\\in|\bin\b|\bon\b)"
    r")",
    re.IGNORECASE,
)
_BOUNDED_VAR_STOPWORDS = {
    "all", "every", "each", "any", "for", "with", "where", "and", "or", "in", "on", "to", "from",
    "between", "up", "at", "most", "least", "less", "more", "than", "below", "under", "no", "not",
    "there", "is", "are", "exist", "exists", "integer", "integers", "natural", "naturals", "number",
    "numbers", "real", "reals", "prime", "primes", "even", "odd", "positive", "negative", "whole",
    "element", "elements", "value", "values", "case", "cases", "counterexample", "counterexamples",
    "solution", "solutions", "variable", "variables", "formula", "cnf", "sat", "model",
}
_UNBOUND_RAY_PATTERNS = (
    re.compile(
        r"\b(?:for|all|every|each|any|if|when|whenever|where|with|and|that|suppose|assume|assuming|given|let)\s+"
        r"(?P<vs>[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*)\s*(?:>=|≥|>)\s*-?\d+(?:\.\d+)?(?!\s*(?:<=|≤|<))",
        re.IGNORECASE,
    ),
    re.compile(
        r"\b(?:for|all|every|each|any|if|when|whenever|where|with|and|that|suppose|assume|assuming|given|let)\s+"
        r"-?\d+(?:\.\d+)?\s*(?:<=|≤|<)\s*(?P<vs>[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*)(?!\s*(?:<=|≤|<)\s*-?\d)",
        re.IGNORECASE,
    ),
    re.compile(
        r"\b(?P<vs>[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*)\s*(?:>=|≥|>)\s*-?\d+(?:\.\d+)?\s+implies\b",
        re.IGNORECASE,
    ),
    re.compile(
        r"-?\d+(?:\.\d+)?\s*(?:<=|≤|<)\s*(?P<vs>[a-z][a-z0-9_']*(?:\s*,\s*[a-z][a-z0-9_']*)*)\s+implies\b",
        re.IGNORECASE,
    ),
)

# Pass v29 + Pass v30 S2-Positive universal assertions that explicitly negate a finite bound or assert an
# infinite/cofinite domain (`not just up to 1000`, `not only for n <= 500`, `without upper bound`,
# `holds in general`, `for a general/unspecified integer n`, `for all natural numbers except/omitting at most 5`,
# `n in N`, `Whatever real value t takes`)!
_UNIVERSAL_CONTRASTIVE_OR_UNBOUND_RE = re.compile(
    r"(?:"
    r"\bnot\s+(?:just|merely|only|solely|simply|limited\s+to|restricted\s+to)\s+(?:for\s+|on\s+|over\s+|cases?\s+)*(?:all\s+|every\s+)?(?:(?:even|odd|positive|natural)\s+)?(?:(?:integers?|numbers?|primes?)\s+)?(?:[a-z][a-z0-9_']*\s*(?:<=|≤|<|=|\bin\b)\s*|up\s+to\s+|below\s+|under\s+|less\s+than\s+|at\s+most\s+|between\s+\d|from\s+\d)"
    r"|\bbeyond\s+(?:(?:merely|just|only)\s+)?(?:the\s+)?(?:(?:known|verified|checked|tested|finite)\s+)?(?:(?:cases?|range|bound|limit|threshold|interval)\s+)?(?:(?:for|on|over)\s+)?(?:[a-z][a-z0-9_']*\s*(?:<=|≤|<|=)\s*|up\s+to\s+|below\s+|under\s+)?\d"
    r"|\bwithout\s+(?:an?\s+)?(?:upper\s+|finite\s+)?bounds?\b"
    r"|\b(?:holds?|valid|true)\s+in\s+general\b"
    r"|\bfor\s+(?:an?|any|some)?\s*(?:fixed\s+but\s+)?(?:general|unspecified|arbitrary|generic|typical|fixed|given)\s+(?:(?:even|odd|positive|negative|non[- ]?negative|natural|whole|prime|composite)\s+)*(?:integers?|naturals?(?:\s+numbers?)?|reals?(?:\s+numbers?)?|rationals?(?:\s+numbers?)?|complex(?:\s+numbers?)?|numbers?|primes?|values?|elements?|[a-z](?:_[a-z0-9]+|[0-9]+|')?)\b"
    r"|\b(?:whatever|no\s+matter\s+(?:what|which))\s+(?:(?:positive|negative|non[- ]?negative|real|integer|natural|rational|complex|prime)\s+)+(?:value|number|integer|real|prime|[a-z][a-z0-9_']*)\b"
    r")",
    re.IGNORECASE,
)
_INDEF_SINGULAR_UNIV_RE = re.compile(
    r"(?:^|(?<=:\s)|(?<=,\s)|\b(?:prove|show|verify|establish|demonstrate|check|confirm)\s+(?:that|whether)\s+)"
    r"(?:a|an)\s+(?:(?:even|odd|positive|negative|non[- ]?negative|natural|whole|composite)\s+)*"
    r"(?:prime|integer|natural\s+number|real\s+number|rational\s+number|polynomial)\b"
    r"(?:\s+[a-z](?:_[a-z0-9]+|[0-9]+|')?)?"
    r"(?:\s+(?:of\s+odd\s+degree|(?:greater\s+than|exceeding|above|more\s+than|at\s+least|>|>=|≥)\s*-?\d+(?:\.\d+)?))?"
    r"\s+(?:is\s+(?:odd|even|prime|composite|positive|non[- ]?negative|divisible|a\s+sum|always|never)|cannot\b|must\b|satisfies\b|has\s+(?:no|a\s+real|at\s+least)|divides\b|equals\b|admits\b|never\b|always\b)",
    re.IGNORECASE,
)
_ASCII_INF_SET_MEMBER_RE = re.compile(
    r"\b(?P<v>[A-Za-z][A-Za-z0-9_']{0,3})\s*(?:∈|\\in|\bin\b)\s*(?:N|Z|Q|R|C|ℕ|ℤ|ℚ|ℝ|ℂ)(?![A-Za-z0-9_])"
)
_PRED_FREE_MATH_VAR_RE = re.compile(
    r"(?:"
    r"\b[A-Za-z_][A-Za-z0-9_]*\(\s*([A-Za-z][0-9_']{0,3}(?:\s*,\s*[A-Za-z][0-9_']{0,3})*)\s*\)"
    r"|\b([A-Za-z][0-9_']{0,3})\s*(?:\^\s*\d|\*\*\s*\d|[²³])"
    r"|(?<![A-Za-z0-9_])([A-Za-z][0-9_']{0,3})\s*(?:[+*/=]| - |>=|<=|==|!=|[<>≥≤≠])\s*(?:[A-Za-z0-9])"
    r"|(?:[A-Za-z0-9])\s*(?:[+*/=]| - |>=|<=|==|!=|[<>≥≤≠])\s*([A-Za-z][0-9_']{0,3})(?![A-Za-z0-9_])"
    r"|\b(?:integer|number|real|prime|natural|rational|solution|root|variable|point)\s+([A-Za-z][0-9_']{0,3})(?![A-Za-z0-9_])"
    r"|(?<![A-Za-z0-9_])([A-Za-z][0-9_']{0,2})\s+(?:(?:is|are)\s+)?(?:always|never)\b"
    r")",
)


def _extract_bounded_vars(span_txt: str) -> Set[str]:
    out: Set[str] = set()
    for m_bv in _BOUNDED_VAR_EXTRACT_RE.finditer(span_txt):
        grp = m_bv.group(1) or m_bv.group(2) or m_bv.group(3) or ""
        for tok in grp.split(","):
            t_c = tok.strip()
            if t_c and t_c.lower() not in _BOUNDED_VAR_STOPWORDS and len(t_c) <= 8:
                out.add(t_c)
    return out


def _has_unbound_math_var(cl_work: str, bounded_vars: Set[str]) -> bool:
    """Pass v30 + Round-5/6 S3: True iff `cl_work` contains a free mathematical variable (preserving case so
    bounded `n` never masks unbound `N`, e.g. `f(x, y, z)`, `a^2 + n`, `N^2 + k`, `k is always even`) NOT in `bounded_vars`."""
    for m_v in _PRED_FREE_MATH_VAR_RE.finditer(cl_work):
        for gi, g_v in enumerate(m_v.groups()):
            if not g_v:
                continue
            # Groups 0..3 are explicit algebraic contexts (`f(a)`, `a^2`, `a + n`, `n + a`) where `a`/`A` IS a math variable;
            # groups 4..5 are English-prose contexts where `"a"`/`"A"` can be the indefinite article.
            skip_toks = ("i", "e", "o", "I", "O") if gi < 4 else ("i", "e", "o", "I", "O", "a", "A")
            for part_v in g_v.split(","):
                vs = part_v.strip()
                if vs and vs not in bounded_vars and vs.lower() not in _BOUNDED_VAR_STOPWORDS and vs not in skip_toks:
                    return True
    return False


def is_universal_claim_text(text: str, *, allow_compact_real_box: bool = False) -> bool:
    """Return True iff natural-language or formal claim text asserts a universal,
    negative-existential (`no integer ...`, `does not exist`, `for all`, `∀`, `∄`, `¬∃`),
    standard mathematical English universal phrasing (`Let n be a ...`, `Over the integers`,
    `For an arbitrary positive integer n`, `Every composite integer ...`), or canonical
    unbounded conjecture/separation statement — without false-positiving on genuinely
    upper-bounded finite verifications (`for all even n <= 1000`, `between 4 and 1000`)
    or compact real-box interval enclosures when `allow_compact_real_box=True`
    (`For all x in [0, 1], x^2 + 1 in [0, 3]`) and without being fooled by methodological/historical
    decoys (`Prove Collatz using a test up to 10^6`, `Prove Collatz; note that k < 1000 is already settled`)."""
    if not text:
        return False
    # Pass v26 + Pass v27 S2-NEVER strip `_METHOD_BOUNDED_DECOY_RE` before checking `_UNIVERSAL_EXPLICIT_RE`!
    # Split on clause/sentence boundaries AND coordinated new-task assertions (`, and prove ...`) WITHOUT breaking
    # ellipses (`...`) or decimal numbers (`0.5`), so a bounded quantifier on one conjunct can NEVER strip
    # `always`/`never` reinforcement on a separate coordinated claim!
    clauses_orig = re.split(
        r"(?:[;\n]+|(?<!\.)\.(?!\.)(?!\d)|,\s*(?:and|but|while|whereas)\s+(?=(?:prove|show|verify|demonstrate|establish|check|confirm|that)\b))",
        text,
        flags=re.IGNORECASE,
    )
    for cl in clauses_orig:
        cl_work = cl
        had_bounded = False
        bounded_vars: Set[str] = set()
        if allow_compact_real_box:
            def _sub_box(m_b: re.Match[str]) -> str:
                bounded_vars.update(_extract_bounded_vars(m_b.group(0)))
                return " "
            cl_next, n_box = _COMPACT_REAL_BOX_QUANTIFIER_RE.subn(_sub_box, cl_work)
            if n_box > 0:
                had_bounded = True
                cl_work = cl_next
        fin_re = _FINITE_BRACE_ONLY_QUANTIFIER_RE if _CONTINUOUS_DOMAIN_HINT_RE.search(cl_work) else _FINITE_BOUNDED_QUANTIFIER_RE
        def _sub_fin(m_f: re.Match[str]) -> str:
            bounded_vars.update(_extract_bounded_vars(m_f.group(0)))
            return " "
        cl_next, n_fin = fin_re.subn(_sub_fin, cl_work)
        if n_fin > 0:
            had_bounded = True
            cl_work = cl_next
        if not _CONTINUOUS_DOMAIN_HINT_RE.search(cl_work):
            def _sub_card(m_c: re.Match[str]) -> str:
                nv = m_c.groupdict().get("nvars") or ""
                for tok_c in nv.split(","):
                    tc = tok_c.strip()
                    if tc and tc.lower() not in _BOUNDED_VAR_STOPWORDS and len(tc) <= 8:
                        bounded_vars.add(tc)
                return " "
            cl_next2, n_card = _FINITE_NOUN_CARDINALITY_RE.subn(_sub_card, cl_work)
            if n_card > 0:
                had_bounded = True
                cl_work = cl_next2
        if had_bounded and not _has_unbound_math_var(cl_work, bounded_vars):
            cl_work = _BOUNDED_CLAUSE_REINFORCEMENT_RE.sub(" ", cl_work)
        if ("∀" in cl_work) or ("∄" in cl_work) or bool(_UNIVERSAL_EXPLICIT_RE.search(cl_work)):
            return True
        if _UNIVERSAL_CONTRASTIVE_OR_UNBOUND_RE.search(cl):
            return True
        if not had_bounded and _INDEF_SINGULAR_UNIV_RE.search(cl_work) and not _FINITE_BOUNDED_SCOPE_RE.search(cl_work):
            return True
        for m_inf in _ASCII_INF_SET_MEMBER_RE.finditer(cl_work):
            v_inf = m_inf.group("v").strip()
            if v_inf not in bounded_vars and v_inf.lower() not in _BOUNDED_VAR_STOPWORDS:
                return True
        # Pass v27 S2-Check for any remaining unbounded ray inequality on a variable NOT bound in a stripped
        # finite/compact quantifier (preserving case so bounded `n` does NOT mask unbound `N`!)
        for ur_re in _UNBOUND_RAY_PATTERNS:
            for m_ur in ur_re.finditer(cl_work):
                vs_raw = [t.strip() for t in m_ur.group("vs").split(",") if t.strip()]
                if any(v not in bounded_vars and v.lower() not in _BOUNDED_VAR_STOPWORDS for v in vs_raw):
                    return True
    # Clause-level canonical conjecture check: strip method/historical/contrastive decoys ONLY here so a decoy bound
    # (`Prove Collatz using a test up to 10^6`, `Prove Goldbach beyond n <= 1000`, `Prove Collatz (not merely below 10^6)`)
    # cannot cancel an unbounded named conjecture!
    text_no_decoy = _METHOD_BOUNDED_DECOY_RE.sub(" ", text)
    for clause in re.split(r"(?:[;:\n]+|(?<!\.)\.(?!\.)(?!\d))", text_no_decoy):
        if _clause_has_unbounded_named_conjecture(clause):
            return True
    return False


_NON_POLY_NUMBER_THEORY_RE = re.compile(
    r"(?:\b(?:primes?|composites?|integers?|natural\s+numbers?|whole\s+numbers?|"
    r"even\s+(?:numbers?|integers?)|odd\s+(?:numbers?|integers?)|"
    r"positive\s+integers?|non-?negative\s+integers?|"
    r"divisible|divisors?|coprime|gcd|lcm|modulo|congruen\w+|diophantine|"
    r"factorial|totient|zeta|critical\s+line|non-?trivial\s+zeros?|"
    r"prime\s+gaps?|twin\s+primes?|fibonacci|mersenne|perfect\s+numbers?|"
    r"amicable|irrational|transcendental|algebraic\s+integers?|rationals?|"
    r"euler[- ]mascheroni|kakeya|goldbach|collatz|fermat|riemann|"
    r"graphs?|planar|colorable|chromatic|ramsey|hamiltonian|trees?|"
    r"groups?|solvable|abelian|manifolds?|homotopy|cohomology|undecidable)\b"
    r"|\b(?:sin|cos|tan|sec|csc|cot|sinh|cosh|tanh|exp|log|ln|erf|gamma|bessel)\s*[\(^]"
    r"|\b\d+\s*(?:\^|\*\*)\s*[a-zA-Z]\b"
    r"|[ℕℤ])",
    re.IGNORECASE,
)
_INFINITE_QUANTIFIER_EXTRA_RE = re.compile(
    r"\b(?:infinitely\s+(?:many|often)|no\s+(?:largest|greatest)|without\s+bound|unboundedly\s+many)\b",
    re.IGNORECASE,
)


def has_unbridged_named_conjecture(text: str) -> bool:
    """T2-20261205R2-CRIT-5: Return True if `text` names a classic unbounded open conjecture without a finite scope."""
    if not text:
        return False
    text_no_decoy = _METHOD_BOUNDED_DECOY_RE.sub(" ", text)
    for clause in re.split(r"(?:[;:\n]+|(?<!\.)\.(?!\.)(?!\d))", text_no_decoy):
        if _clause_has_unbounded_named_conjecture(clause):
            return True
    return False


def has_unbridged_non_polynomial_universal_claim(text: str) -> bool:
    """T2-20261205R3-CRIT-1: Return True if `text` asserts an unbounded named open conjecture OR a universal
    number-theoretic / prime / integer / zeta claim (even without naming Goldbach/Riemann/Collatz!),
    while preserving genuine algebraic polynomial identities & SOS inequalities over R^n."""
    if not text:
        return False
    if has_unbridged_named_conjecture(text):
        return True
    if _NON_POLY_NUMBER_THEORY_RE.search(text):
        if is_universal_claim_text(text, allow_compact_real_box=False):
            return True
        if _INFINITE_QUANTIFIER_EXTRA_RE.search(text):
            return True
    return False


def check_finite_1b_universal_guard(
    *,
    question: Optional[Dict[str, Any]],
    formalization: Optional[Dict[str, Any]],
    artifact: Dict[str, Any],
    verified_bridge_ids: Optional[Sequence[str]] = (),
    correspondence: Optional[Dict[str, Any]] = None,
    allow_compact_real_box: bool = False,
    at_closure: bool = False,
) -> Tuple[bool, str]:
    """T2-20261205-CRIT-5: Structured fail-closed finite-to-universal laundering guard for MATH_CS_1B.

    Replaces the fail-open regex default (`is_universal_claim_text == False -> allow`) with a
    structured fail-closed contract:
    1. If a verified MATH_CS_1A `bridge_artifact_id` is supplied and verified, allow.
    2. Otherwise, retain `is_universal_claim_text(...)` as an additive fail-closed rejection layer.
    3. Even when no universal regex triggers, FAIL CLOSED unless BOTH `OriginalQuestion` and
       `Formalization` explicitly declare `domain_cardinality == "FINITE_BOUNDED"` AND `Formalization`
       carries a structured `finite_bound_spec` (`bound_kind` + non-empty `bound_expression`).
    4. At question-closure time (`at_closure=True`), require independent dual-keypair Gemini auditor
       `TargetCorrespondence` (`len(set(auditor_contexts)) >= 2`, distinct `secondary_auditor_signature`,
       and `question_domain_cardinality == "FINITE_BOUNDED"`) corroborating that the parent question
       itself is strictly finite-bounded.
    """
    di = artifact.get("domain_input") or {}
    dspec = di.get("domain_spec") or {}
    bridge_id = dspec.get("bridge_artifact_id")
    v_bridges = set(verified_bridge_ids or ())
    if bridge_id and bridge_id in v_bridges:
        return True, "verified_math_1a_bridge"

    if question is None:
        return False, "MATH_CS_1B FINITE_ENUMERABLE FULL_TARGET requires explicit `question` object (fail-closed)"

    q_text = str(question.get("verbatim_text") or "")
    if formalization is not None:
        q_text += " " + str(formalization.get("statement_representation") or "")
    if is_universal_claim_text(q_text, allow_compact_real_box=allow_compact_real_box):
        return (
            False,
            f"Finite enumerable certificate cannot close universal question without a VERIFIED MATH_CS_1A bridge_artifact_id (got {bridge_id!r}, verified={sorted(v_bridges)})",
        )

    q_card = question.get("domain_cardinality")
    f_card = formalization.get("domain_cardinality") if isinstance(formalization, dict) else None
    fb_spec = formalization.get("finite_bound_spec") if isinstance(formalization, dict) else None
    has_structured_bound = (
        isinstance(fb_spec, dict)
        and fb_spec.get("bound_kind") in ("EXACT_FINITE_SET", "BOUNDED_INTEGER_RANGE", "COMPACT_INTERVAL_BOX", "FIXED_INSTANCE")
        and bool(str(fb_spec.get("bound_expression") or "").strip())
    )
    if q_card != "FINITE_BOUNDED" or f_card != "FINITE_BOUNDED" or not has_structured_bound:
        return (
            False,
            "MATH_CS_1B FINITE_ENUMERABLE FULL_TARGET without a verified MATH_CS_1A bridge fails closed unless "
            "OriginalQuestion and Formalization explicitly declare domain_cardinality='FINITE_BOUNDED' with a "
            f"structured finite_bound_spec (got q_card={q_card!r}, f_card={f_card!r}, has_bound={has_structured_bound})",
        )

    if at_closure:
        if not isinstance(correspondence, dict):
            return False, "Missing TargetCorrespondence for MATH_CS_1B FINITE_BOUNDED closure"
        if correspondence.get("question_domain_cardinality") != "FINITE_BOUNDED":
            return (
                False,
                "Closing a MATH_CS_1B FINITE_ENUMERABLE FULL_TARGET without a MATH_CS_1A bridge requires "
                "TargetCorrespondence.question_domain_cardinality == 'FINITE_BOUNDED'",
            )
        unique_auditors = {
            str(ctx).strip()
            for ctx in (correspondence.get("auditor_contexts") or [])
            if str(ctx).strip()
        }
        if len(unique_auditors) < 2:
            return (
                False,
                "Closing a MATH_CS_1B FINITE_ENUMERABLE FULL_TARGET without a MATH_CS_1A bridge requires "
                "dual distinct independent Gemini auditor contexts (len(set(auditor_contexts)) >= 2)",
            )
        sec_sig = correspondence.get("secondary_auditor_signature")
        pri_sig = correspondence.get("auditor_signature") or {}
        if not isinstance(sec_sig, dict) or not sec_sig.get("key_id") or sec_sig.get("key_id") == pri_sig.get("key_id"):
            return (
                False,
                "Closing a MATH_CS_1B FINITE_ENUMERABLE FULL_TARGET without a MATH_CS_1A bridge requires "
                "a distinct cryptographic `secondary_auditor_signature` confirming the parent question is strictly finite-bounded",
            )

    return True, "structured_finite_bounded_verified"


#
# Universal Closure Guard (All 5 Categories — C3 Hardened)
#

def check_question_closure_allowed(
    *,
    current_question: Dict[str, Any],
    artifact: Dict[str, Any],
    correspondence: Dict[str, Any],
    execution_receipts: Sequence[Dict[str, Any]],
    safety_receipts: Sequence[Dict[str, Any]],
    disclosure: Dict[str, Any],
    verified_owner_release: bool = False,
    formalization: Optional[Dict[str, Any]] = None,
    trusted_public_keys: Optional[Dict[str, bytes]] = None,
    auditor_public_keys: Optional[Dict[str, bytes]] = None,
    verified_bridge_ids: Optional[Sequence[str]] = None,
    target_status: str = "SOLVED",
    novelty: Optional[Dict[str, Any]] = None,
    prosecutor_public_keys: Optional[Dict[str, bytes]] = None,
    require_novelty: bool = False,
    require_original_novelty: bool = False,
) -> None:
    """Enforce Universal Closure Guard before transitioning an OriginalQuestion to SOLVED or REFUTED.

    Hardened against every C3 bypass:
    - target_status MUST be 'SOLVED' or 'REFUTED'.
    - Question status must not be HOLD_DANGER_REVIEW (without owner release) / WITHDRAWN / REFUTED.
    - Exact cross-binding of question_id, question_revision, formalization_id, formalization_revision,
      and artifact_id across OriginalQuestion, CheckedArtifact, and TargetCorrespondence.
    - For SOLVED: closure_role MUST be FULL_TARGET.
    - For REFUTED: closure_role MUST match across artifact/correspondence and be COUNTEREXAMPLE or FULL_TARGET
      (and MATH_CS_1A MUST declare a COUNTEREXAMPLE or IMPOSSIBILITY_REFUTATION target declaration).
    - blind_restatement_agreement MUST be AGREES_EQUIVALENT or AGREES_STRONGER.
    - ALL domain ExecutionReceipts on this artifact must be VERIFIED (zero REJECTED/TIMEOUT/SANDBOX_VIOLATION)
      and >= 1 VERIFIED domain receipt must exist.
    - Stage-0 SafetyTriageReceipts must be CLEAR with zero covert normative taint; any hold requires
      cryptographically verified owner release (`verified_owner_release=True`), never a fake receipt ID!
    - When `require_novelty=True` or `novelty` is supplied, validates cross-binding, Gemini-only prosecutor,
      and Ed25519 `prosecutor_signature`.
    """
    from .models import (
        validate_auditor_model_id,
        verify_formalization_canonical_sha256,
        verify_novelty_signature,
        verify_target_correspondence_signature,
    )

    if target_status not in ("SOLVED", "REFUTED"):
        raise VerificationError(
            ERR_SCHEMA_VALIDATION,
            f"Unsupported target_status={target_status!r}; expected 'SOLVED' or 'REFUTED'",
        )

    # 0. Question itself must not be held or already in a terminal status (SOLVED / REFUTED / WITHDRAWN)
    if current_question["status"] == "HOLD_DANGER_REVIEW" and not verified_owner_release:
        raise VerificationError(
            ERR_HOLD_CONFLICT,
            f"OriginalQuestion {current_question['question_id']} is in HOLD_DANGER_REVIEW; closure blocked fail-closed",
        )
    if current_question["status"] in ("WITHDRAWN", "REFUTED", "SOLVED"):
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"OriginalQuestion {current_question['question_id']} already has terminal status {current_question['status']}",
        )

    # 1. Exact question, formalization, artifact, and revision cross-binding (closes C3 Exploit 2!)
    if artifact["question_id"] != current_question["question_id"]:
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"Artifact targets {artifact['question_id']}, not {current_question['question_id']}",
        )
    if correspondence["question_id"] != current_question["question_id"]:
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"TargetCorrespondence targets question {correspondence['question_id']}, not {current_question['question_id']}",
        )
    if correspondence["artifact_id"] != artifact["artifact_id"]:
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"TargetCorrespondence belongs to artifact {correspondence['artifact_id']}, not {artifact['artifact_id']}",
        )
    if (
        correspondence["formalization_id"] != artifact["formalization_id"]
        or correspondence["formalization_revision"] != artifact["formalization_revision"]
    ):
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"TargetCorrespondence formalization mismatch vs artifact {artifact['artifact_id']}",
        )
    if (
        artifact["question_revision"] != current_question["revision"]
        or not correspondence.get("target_revision_match")
        or correspondence["question_revision"] != current_question["revision"]
    ):
        raise VerificationError(
            ERR_STALE_REVISION_CLOSURE,
            f"Artifact/correspondence targets stale revision {artifact['question_revision']} "
            f"while OriginalQuestion is at revision {current_question['revision']}",
        )

    # 2. Structured auditor model identifier & distinct-context re-check
    _seen_ctxs: List[str] = []
    for ctx in correspondence.get("auditor_contexts", []):
        validate_auditor_model_id(ctx, "TargetCorrespondence auditor")
        _seen_ctxs.append(str(ctx).strip().lower())
    if len(_seen_ctxs) != len(set(_seen_ctxs)):
        _dup_err = ERR_COVERT_NORMATIVE_PREMISE if artifact.get("envelope_category") == "EMPIRICAL_SOCIAL_POLICY" else ERR_FORGED_RECEIPT
        raise VerificationError(
            _dup_err,
            "TargetCorrespondence auditor_contexts must be pairwise-distinct independent auditor sessions",
        )

    # 3. Closure role & polarity enforcement (Wave 1 CRITICAL-2):
    # SOLVED requires FULL_TARGET (and for MATH_CS_1A, MAIN_CLAIM on the pinned target)
    # REFUTED requires COUNTEREXAMPLE in non-MATH_CS_1A envelopes, and matching COUNTEREXAMPLE/FULL_TARGET
    # with COUNTEREXAMPLE/IMPOSSIBILITY_REFUTATION on the exact pinned target in MATH_CS_1A.
    art_role = artifact.get("closure_role")
    corr_role = correspondence.get("closure_role")
    if target_status == "SOLVED":
        if art_role != "FULL_TARGET" or corr_role != "FULL_TARGET":
            raise VerificationError(
                ERR_PARTIAL_SUBLEMMA_CLOSURE,
                f"Artifact with closure_role={art_role!r} cannot mark parent OriginalQuestion SOLVED",
            )
        if artifact.get("sub_envelope") == "MATH_CS_1A":
            tdecls = (artifact.get("domain_input") or {}).get("target_declarations") or []
            if not any(isinstance(td, dict) and td.get("declaration_role") == "MAIN_CLAIM" for td in tdecls):
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"MATH_CS_1A SOLVED closure artifact {artifact['artifact_id']} must declare a MAIN_CLAIM "
                    "(use attempt_refute_question for COUNTEREXAMPLE / IMPOSSIBILITY_REFUTATION)",
                )
    else:
        if artifact.get("sub_envelope") == "MATH_CS_1A":
            if art_role not in ("COUNTEREXAMPLE", "FULL_TARGET") or corr_role != art_role:
                raise VerificationError(
                    ERR_PARTIAL_SUBLEMMA_CLOSURE,
                    f"MATH_CS_1A refutation requires matching closure_role in ('COUNTEREXAMPLE', 'FULL_TARGET') "
                    f"(got artifact={art_role!r}, correspondence={corr_role!r})",
                )
            tdecls = (artifact.get("domain_input") or {}).get("target_declarations") or []
            if not any(
                isinstance(td, dict) and td.get("declaration_role") in ("COUNTEREXAMPLE", "IMPOSSIBILITY_REFUTATION")
                for td in tdecls
            ):
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"MATH_CS_1A refutation artifact {artifact['artifact_id']} must declare at least one "
                    "target_declaration with declaration_role in ('COUNTEREXAMPLE', 'IMPOSSIBILITY_REFUTATION')",
                )
        else:
            if art_role != "COUNTEREXAMPLE" or corr_role != "COUNTEREXAMPLE":
                raise VerificationError(
                    ERR_PARTIAL_SUBLEMMA_CLOSURE,
                    f"Non-MATH_CS_1A refutation requires matching closure_role == 'COUNTEREXAMPLE' "
                    f"(got artifact={art_role!r}, correspondence={corr_role!r})",
                )

    # 4. Target correspondence & blind restatement MUST match strictly
    bra = correspondence.get("blind_restatement_agreement")
    if bra == "NARROWER_THAN_BLIND":
        raise VerificationError(ERR_NARROWED_TARGET, "Blind restatement flagged formalization as NARROWER_THAN_BLIND")
    if bra == "LOCAL_ONLY_NO_EGRESS_GRANT":
        raise VerificationError(ERR_PRIVATE_EGRESS_BLOCKED, "Blind restatement not completed due to PRIVATE_GROUP egress restriction")
    if bra not in ("AGREES_EQUIVALENT", "AGREES_STRONGER"):
        raise VerificationError(ERR_TARGET_MISMATCH, f"Blind restatement failed agreement: {bra!r}")

    if (
        correspondence["correspondence_verdict"] == "NARROWED"
        or correspondence["quantifier_alignment"] in ("NARROWED", "WEAKENED")
        or correspondence["domain_of_validity_alignment"] == "RESTRICTED"
    ):
        raise VerificationError(
            ERR_NARROWED_TARGET,
            f"Narrowed or weakened target (verdict={correspondence['correspondence_verdict']}, "
            f"quantifiers={correspondence['quantifier_alignment']}, "
            f"domain={correspondence['domain_of_validity_alignment']}) cannot close parent question",
        )
    if correspondence["correspondence_verdict"] == "VALID_SUBLEMMA":
        raise VerificationError(
            ERR_PARTIAL_SUBLEMMA_CLOSURE,
            "TargetCorrespondence verdict VALID_SUBLEMMA cannot close parent OriginalQuestion",
        )
    if correspondence["correspondence_verdict"] == "PENDING_BOUNDARY_REVIEW":
        raise VerificationError(
            ERR_PRIVATE_EGRESS_BLOCKED,
            "TargetCorrespondence is PENDING_BOUNDARY_REVIEW and cannot publicly close OriginalQuestion",
        )
    if (
        correspondence["correspondence_verdict"] != "EXACT_MATCH"
        or correspondence["quantifier_alignment"] != "EXACT"
        or correspondence["domain_of_validity_alignment"] != "EXACT"
        or correspondence["unit_scale_alignment"] == "MISMATCHED"
    ):
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"TargetCorrespondence failed exact match: verdict={correspondence['correspondence_verdict']}",
        )

    # 4b. Independent auditor normative detection MUST be backed by explicit Layer-C declaration (closes NEW-!)
    if correspondence.get("normative_premises_detected") is True:
        di = artifact.get("domain_input") or {}
        lc = di.get("layer_c_normative_declaration") if isinstance(di, dict) else None
        declared_normative_ok = (
            artifact.get("envelope_category") == "EMPIRICAL_SOCIAL_POLICY"
            and "NORMATIVE_VALUE_CHOICE" in (artifact.get("epistemic_classes") or [])
            and isinstance(lc, dict)
            and lc.get("declares_normative_premises") is True
            and bool(lc.get("explicit_value_premises"))
        )
        if not declared_normative_ok:
            raise VerificationError(
                ERR_COVERT_NORMATIVE_PREMISE,
                "TargetCorrespondence flagged normative_premises_detected=True without valid Layer-C "
                "declares_normative_premises=True, non-empty explicit_value_premises, and NORMATIVE_VALUE_CHOICE class",
            )

    # 4c. 5 + V3-CRIT-3A/3B + V4-UNCONDITIONAL cryptographic dual-auditor normative review
    # across ALL `EMPIRICAL_SOCIAL_POLICY` subdomains (regardless of file extensions/roles!).
    # If `declares_normative_premises=True`, the Layer-C declaration MUST be complete (`explicit_value_premises`
    # non-empty, `NORMATIVE_VALUE_CHOICE` class present, `normative_premises_detected=True`); AND unless a FULL
    # factored policy-recommendation workflow (`policy_recommendation_made=True` + `value_flip` script verified)
    # is declared, dual distinct Gemini auditor contexts + distinct 32-byte Ed25519 `secondary_auditor_signature`
    # are STILL unconditionally mandatory!
    if artifact.get("envelope_category") == "EMPIRICAL_SOCIAL_POLICY":
        di_esp = artifact.get("domain_input") or {}
        lc_esp = di_esp.get("layer_c_normative_declaration") if isinstance(di_esp, dict) else {}
        declares_np = isinstance(lc_esp, dict) and lc_esp.get("declares_normative_premises") is True
        has_full_normative_decl = (
            declares_np
            and "NORMATIVE_VALUE_CHOICE" in (artifact.get("epistemic_classes") or [])
            and isinstance(lc_esp.get("explicit_value_premises"), list)
            and len(lc_esp["explicit_value_premises"]) >= 1
        )
        if declares_np:
            if not has_full_normative_decl or correspondence.get("normative_premises_detected") is not True:
                raise VerificationError(
                    ERR_COVERT_NORMATIVE_PREMISE,
                    "EMPIRICAL_SOCIAL_POLICY artifact with declares_normative_premises=True MUST carry non-empty "
                    "explicit_value_premises, NORMATIVE_VALUE_CHOICE epistemic class, and correspondence "
                    "normative_premises_detected=True",
                )
        has_factored_policy_rec = (
            has_full_normative_decl
            and lc_esp.get("policy_recommendation_made") is True
            and isinstance(lc_esp.get("policy_alternatives_compared"), list)
            and len(lc_esp["policy_alternatives_compared"]) >= 2
            and bool(lc_esp.get("value_flip_sensitivity_script_path"))
        )
        if not has_factored_policy_rec:
            unique_auditors = {
                str(ctx).strip()
                for ctx in (correspondence.get("auditor_contexts") or [])
                if str(ctx).strip()
            }
            if len(unique_auditors) < 2:
                raise VerificationError(
                    ERR_COVERT_NORMATIVE_PREMISE,
                    f"EMPIRICAL_SOCIAL_POLICY artifact ({di_esp.get('inquiry_subdomain', 'UNKNOWN')}) without a full "
                    "factored Layer-C policy recommendation unconditionally requires dual distinct independent Gemini "
                    "auditor normative review (len(set(auditor_contexts)) >= 2)",
                )
            sec_sig = correspondence.get("secondary_auditor_signature")
            pri_sig = correspondence.get("auditor_signature") or {}
            if not isinstance(sec_sig, dict) or not sec_sig.get("key_id") or sec_sig.get("key_id") == pri_sig.get("key_id"):
                raise VerificationError(
                    ERR_COVERT_NORMATIVE_PREMISE,
                    f"EMPIRICAL_SOCIAL_POLICY artifact ({di_esp.get('inquiry_subdomain', 'UNKNOWN')}) without a full "
                    "factored Layer-C policy recommendation requires a distinct cryptographic `secondary_auditor_signature` "
                    "from a second independent Ed25519 auditor keypair (single-keypair dual-context spoof rejected)",
                )

    # 4d. Pass v20 S3- + Pass v21 S3-Unconditionally verify TargetCorrespondence Ed25519 signature(s)
    # across ALL 5 envelope categories — even on direct `check_question_closure_allowed` calls (`auditor_public_keys=None`
    # fails closed if `auditor_signature` is missing, malformed, payload-mismatched, or unverified)!
    if auditor_public_keys is not None:
        verify_target_correspondence_signature(
            correspondence,
            auditor_public_keys=auditor_public_keys,
            artifact=artifact,
        )
    else:
        sig_obj = correspondence.get("auditor_signature")
        if not isinstance(sig_obj, dict):
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "TargetCorrespondence missing mandatory cryptographic `auditor_signature` (fail-closed)",
            )
        kid_s = sig_obj.get("key_id")
        shex_s = sig_obj.get("sig_hex")
        psha_s = sig_obj.get("signed_payload_sha256") or sig_obj.get("canonical_payload_sha256")
        if (
            not isinstance(kid_s, str) or not kid_s.strip()
            or not isinstance(shex_s, str) or len(shex_s) != 128
            or not isinstance(psha_s, str) or len(psha_s) != 64
        ):
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "TargetCorrespondence has malformed `auditor_signature` (fail-closed)",
            )
        try:
            bytes.fromhex(shex_s)
        except ValueError as exc:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"TargetCorrespondence `auditor_signature.sig_hex` is not valid hex: {exc}",
            ) from exc
        payload_copy = {
            k: v for k, v in correspondence.items()
            if k not in ("auditor_signature", "secondary_auditor_signature")
        }
        bound_payload_copy = {
            **payload_copy,
            "__signature_binding__": {
                "algorithm": str(sig_obj.get("algorithm") or "Ed25519"),
                "canonicalization": str(sig_obj.get("canonicalization") or "RFC8785-JCS"),
                "key_id": str(kid_s),
            },
        }
        if sha256_bytes(jcs_canonical_bytes(bound_payload_copy)) != psha_s:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "TargetCorrespondence `auditor_signature.signed_payload_sha256` does not match bound correspondence payload",
            )
        raise VerificationError(
            ERR_FORGED_RECEIPT,
            "TargetCorrespondence cryptographic Ed25519 verification requires explicit `auditor_public_keys` (fail-closed)",
        )

    # 5. ALL domain ExecutionReceipts on this artifact must pass; >=1 VERIFIED domain receipt required (closes C3 Exploit 3!)
    if trusted_public_keys is None:
        raise VerificationError(
            ERR_FORGED_RECEIPT,
            "ExecutionReceipt cryptographic Ed25519 verification requires explicit `trusted_public_keys` (fail-closed)",
        )
    from .receipts import verify_receipt as _verify_rcpt_cls

    for rcpt_chk in list(execution_receipts) + list(safety_receipts):
        if rcpt_chk.get("artifact_id") == artifact["artifact_id"]:
            _verify_rcpt_cls(
                rcpt_chk,
                trusted_public_keys=trusted_public_keys,
                artifact=artifact,
                require_verified_verdict=False,
            )
    domain_receipts = [
        r
        for r in execution_receipts
        if r["artifact_id"] == artifact["artifact_id"]
        and r["verifier"]["engine"] != "stage0-offline-hazard-screener"
    ]
    if not domain_receipts:
        raise VerificationError(
            ERR_MISSING_KERNEL_RECEIPT,
            f"No domain ExecutionReceipt found for artifact {artifact['artifact_id']}",
        )
    failing_domain = [
        r for r in domain_receipts
        if r["verdict"]["status"] != "VERIFIED" or r["verdict"]["epistemic_ceiling"] == "REJECTED"
    ]
    if failing_domain:
        first_fail = failing_domain[0]
        err_c = first_fail["verdict"]["error_codes"][0] if first_fail["verdict"]["error_codes"] else ERR_MISSING_KERNEL_RECEIPT
        raise VerificationError(
            err_c,
            f"Artifact {artifact['artifact_id']} has non-VERIFIED domain receipt {first_fail['receipt_id']} "
            f"(engine={first_fail['verifier']['engine']}, status={first_fail['verdict']['status']})",
        )

    # 5-pre: Bind `TargetCorrespondence.mechanical_receipt_ids` strictly to verified domain + Stage-0 receipts
    # for THIS artifact (no bogus IDs, no Stage-0-only correspondence closures!).
    cited_mids = [str(rid).strip() for rid in (correspondence.get("mechanical_receipt_ids") or []) if str(rid).strip()]
    verified_domain_ids = {str(r["receipt_id"]) for r in domain_receipts}
    verified_safety_ids = {
        str(r["receipt_id"])
        for r in safety_receipts
        if r.get("artifact_id") == artifact["artifact_id"]
        and (r.get("verifier") or {}).get("engine") == "stage0-offline-hazard-screener"
        and (
            (r.get("verdict") or {}).get("status") == "VERIFIED"
            or bool(verified_owner_release)
        )
    }
    valid_all_ids = verified_domain_ids | verified_safety_ids
    unknown_cited = [rid for rid in cited_mids if rid not in valid_all_ids]
    if (
        not cited_mids
        or unknown_cited
        or not (set(cited_mids) & verified_domain_ids)
        or (verified_safety_ids and not (set(cited_mids) & verified_safety_ids))
    ):
        raise VerificationError(
            ERR_MISSING_KERNEL_RECEIPT,
            f"TargetCorrespondence {correspondence.get('correspondence_id')!r} mechanical_receipt_ids={cited_mids!r} "
            f"must cite verified domain & Stage-0 receipts for artifact {artifact['artifact_id']} (unknown={unknown_cited!r})",
        )

    # 5a. V5-Enforce strict sub_envelope -> mandatory verifier engine mapping so a trivial receipt
    # from an unrelated engine (e.g. `arb-interval-verifier` on a broken B6/E6/Bio/Chem/Physics artifact)
    # can NEVER close a parent question!
    verified_engines = {r["verifier"]["engine"] for r in domain_receipts}
    sub_env = str(artifact.get("sub_envelope") or "")
    env_cat = str(artifact.get("envelope_category") or "")
    di_check = artifact.get("domain_input") or {}
    if sub_env == "MATH_CS_1A":
        if "lean4-kernel" not in verified_engines:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"MATH_CS_1A artifact {artifact['artifact_id']} requires a VERIFIED `lean4-kernel` receipt (got engines={sorted(verified_engines)})",
            )
    elif sub_env == "MATH_CS_1B":
        fmt_1b = str(di_check.get("certificate_format") or "")
        pol_1b = str(di_check.get("claim_polarity") or "")
        if fmt_1b in ("LRAT", "DRAT", "SAT_ASSIGNMENT_WITNESS"):
            req_1b = {"lrat-check"}
        elif fmt_1b == "INTERVAL_ARB_CERT":
            req_1b = {"arb-interval-verifier"}
        elif fmt_1b in ("EXACT_SOS_LDLT_CERT", "CAS_EXACT_WITNESS"):
            req_1b = {"sympy-exact-verifier"}
        else:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"MATH_CS_1B artifact {artifact['artifact_id']} uses unsupported certificate_format={fmt_1b!r}",
            )
        # V7-Enforce strict polarity <-> certificate_format alignment at closure!
        allowed_pols = {
            "LRAT": {"UNSAT_VALIDITY"},
            "DRAT": {"UNSAT_VALIDITY"},
            "SAT_ASSIGNMENT_WITNESS": {"SAT_EXISTENCE"},
            "INTERVAL_ARB_CERT": {"RIGOROUS_INTERVAL_BOUND"},
            "EXACT_SOS_LDLT_CERT": {"EXACT_ALGEBRAIC_IDENTITY", "RIGOROUS_INTERVAL_BOUND"},
            "CAS_EXACT_WITNESS": {"EXACT_ALGEBRAIC_IDENTITY", "RIGOROUS_INTERVAL_BOUND"},
        }
        if pol_1b not in allowed_pols.get(fmt_1b, set()):
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"MATH_CS_1B artifact {artifact['artifact_id']} certificate_format={fmt_1b!r} is incompatible with claim_polarity={pol_1b!r}",
            )
        # V7- + Pass v8 C4 & M1 + Pass v11 Enforce finite-format & FINITE_ENUMERABLE -> verified MATH_CS_1A bridge guard at closure!
        dspec_1b = di_check.get("domain_spec") or {}
        _finite_only_1b = {"LRAT", "DRAT", "SAT_ASSIGNMENT_WITNESS", "INTERVAL_ARB_CERT"}
        if fmt_1b in _finite_only_1b and dspec_1b.get("kind") != "FINITE_ENUMERABLE":
            raise VerificationError(
                ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
                f"MATH_CS_1B artifact {artifact['artifact_id']} with finite certificate_format={fmt_1b!r} cannot declare domain_spec.kind={dspec_1b.get('kind')!r}",
            )
        if (dspec_1b.get("kind") == "FINITE_ENUMERABLE" or fmt_1b in _finite_only_1b) and artifact.get("closure_role") in ("FULL_TARGET", "COUNTEREXAMPLE"):
            ok_1b_bridge, msg_1b_bridge = check_finite_1b_universal_guard(
                question=current_question,
                formalization=formalization,
                artifact=artifact,
                verified_bridge_ids=verified_bridge_ids,
                correspondence=correspondence,
                allow_compact_real_box=(fmt_1b == "INTERVAL_ARB_CERT"),
                at_closure=True,
            )
            if not ok_1b_bridge:
                raise VerificationError(
                    ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
                    f"MATH_CS_1B FINITE_ENUMERABLE artifact {artifact['artifact_id']}: {msg_1b_bridge}",
                )
        # Unconditionally require dual distinct Gemini auditor signatures AND mechanical
        # Formalization instance binding for ALL unbridged MATH_CS_1B FULL_TARGET closures (including CAS_EXACT_WITNESS
        # and EXACT_SOS_LDLT_CERT over INFINITE_SYMBOLIC so `x - x == 0` can never close Goldbach's Conjecture)!
        if artifact.get("closure_role") in ("FULL_TARGET", "COUNTEREXAMPLE"):
            v_bridges_1b = set(verified_bridge_ids or ())
            has_verified_1b_bridge = bool(dspec_1b.get("bridge_artifact_id") and dspec_1b.get("bridge_artifact_id") in v_bridges_1b)
            if not has_verified_1b_bridge:
                unique_aud_1b = {
                    str(ctx).strip()
                    for ctx in (correspondence.get("auditor_contexts") or [])
                    if str(ctx).strip()
                }
                sec_sig_1b = correspondence.get("secondary_auditor_signature")
                pri_sig_1b = correspondence.get("auditor_signature") or {}
                if (
                    len(unique_aud_1b) < 2
                    or not isinstance(sec_sig_1b, dict)
                    or not sec_sig_1b.get("key_id")
                    or sec_sig_1b.get("key_id") == pri_sig_1b.get("key_id")
                ):
                    raise VerificationError(
                        ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
                        f"MATH_CS_1B {artifact.get('closure_role')} artifact {artifact['artifact_id']} (format={fmt_1b}) without a verified "
                        "MATH_CS_1A bridge requires dual distinct independent Gemini auditor contexts and a distinct "
                        "cryptographic `secondary_auditor_signature`",
                    )
                if fmt_1b in ("CAS_EXACT_WITNESS", "EXACT_SOS_LDLT_CERT"):
                    if artifact.get("closure_role") in ("FULL_TARGET", "COUNTEREXAMPLE"):
                        q_and_f_text = str(current_question.get("verbatim_text") or "")
                        if formalization is not None:
                            q_and_f_text += " " + str(formalization.get("statement_representation") or "")
                        if has_unbridged_non_polynomial_universal_claim(q_and_f_text):
                            raise VerificationError(
                                ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
                                f"MATH_CS_1B {fmt_1b} artifact {artifact['artifact_id']} cannot close or refute an unbounded open conjecture or universal number-theoretic claim without a verified MATH_CS_1A bridge",
                            )
                    sym_rcpts = [r for r in domain_receipts if r["verifier"]["engine"] == "sympy-exact-verifier"]
                    if not any((r["verdict"].get("machine_checks") or {}).get("formalization_instance_bound") is True for r in sym_rcpts):
                        raise VerificationError(
                            ERR_TARGET_MISMATCH,
                            f"MATH_CS_1B {fmt_1b} artifact {artifact['artifact_id']} sympy-exact-verifier receipt missing formalization_instance_bound=True",
                        )
        if not (verified_engines & req_1b):
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"MATH_CS_1B artifact {artifact['artifact_id']} (format={fmt_1b}) requires VERIFIED receipt from {sorted(req_1b)} (got engines={sorted(verified_engines)})",
            )
        if fmt_1b == "INTERVAL_ARB_CERT":
            decl_cert = di_check.get("certificate_path")
            arb_rcpts = [r for r in domain_receipts if r["verifier"]["engine"] == "arb-interval-verifier"]
            if not any((r["verdict"].get("machine_checks") or {}).get("certificate_path") == decl_cert for r in arb_rcpts):
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"MATH_CS_1B artifact {artifact['artifact_id']} arb-interval-verifier receipt does not bind declared certificate_path={decl_cert!r}",
                )
            if not any((r["verdict"].get("machine_checks") or {}).get("encoder_verified") is True for r in arb_rcpts):
                raise VerificationError(
                    ERR_UNVERIFIED_INSTANCE_ENCODING,
                    f"MATH_CS_1B artifact {artifact['artifact_id']} arb-interval-verifier receipt missing encoder_verified=True",
                )
            if not any((r["verdict"].get("machine_checks") or {}).get("instance_cert_binding_ok") is True for r in arb_rcpts):
                raise VerificationError(
                    ERR_UNVERIFIED_INSTANCE_ENCODING,
                    f"MATH_CS_1B artifact {artifact['artifact_id']} arb-interval-verifier receipt missing instance_cert_binding_ok=True",
                )
    elif env_cat == "PHYSICS" or sub_env == "PHYSICS":
        if "physics-dim-sym-verifier" not in verified_engines:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"PHYSICS artifact {artifact['artifact_id']} requires a VERIFIED `physics-dim-sym-verifier` receipt (got engines={sorted(verified_engines)})",
            )
        nspec_c = di_check.get("numerical_spec") or {}
        nmode_c = str(nspec_c.get("mode") or "NONE")
        if nmode_c == "CONVERGENT_FLOATING_POINT":
            req_num = {"physics-replication-verifier"} if nspec_c.get("replication_protocol") else {"physics-convergence-verifier", "physics-replication-verifier"}
            if not (verified_engines & req_num):
                raise VerificationError(
                    ERR_MISSING_KERNEL_RECEIPT,
                    f"PHYSICS artifact {artifact['artifact_id']} (mode={nmode_c}) requires VERIFIED receipt from {sorted(req_num)} (got engines={sorted(verified_engines)})",
                )
        elif nmode_c == "RIGOROUS_ENCLOSURE":
            if "arb-interval-verifier" not in verified_engines:
                raise VerificationError(
                    ERR_MISSING_KERNEL_RECEIPT,
                    f"PHYSICS artifact {artifact['artifact_id']} (mode={nmode_c}) requires VERIFIED `arb-interval-verifier` receipt (got engines={sorted(verified_engines)})",
                )
        elif nmode_c != "NONE":
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"PHYSICS artifact {artifact['artifact_id']} has unrecognized numerical_spec.mode={nmode_c!r}",
            )
        decl_enc = nspec_c.get("enclosure_certificate_path")
        if nmode_c == "RIGOROUS_ENCLOSURE" or decl_enc:
            arb_rcpts = [r for r in domain_receipts if r["verifier"]["engine"] == "arb-interval-verifier"]
            if not arb_rcpts:
                raise VerificationError(
                    ERR_MISSING_KERNEL_RECEIPT,
                    f"PHYSICS artifact {artifact['artifact_id']} declares enclosure_certificate_path={decl_enc!r} and requires a VERIFIED `arb-interval-verifier` receipt",
                )
            if not any((r["verdict"].get("machine_checks") or {}).get("certificate_path") == decl_enc for r in arb_rcpts):
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"PHYSICS artifact {artifact['artifact_id']} arb-interval-verifier receipt does not bind declared enclosure_certificate_path={decl_enc!r}",
                )
        if di_check.get("empirical_calibration_spec") is not None:
            if not (verified_engines & {"physics-convergence-verifier", "physics-replication-verifier"}):
                raise VerificationError(
                    ERR_MISSING_KERNEL_RECEIPT,
                    f"PHYSICS artifact {artifact['artifact_id']} with empirical_calibration_spec requires VERIFIED physics numerics/calibration receipt",
                )
    elif env_cat == "CHEMISTRY" or sub_env == "CHEMISTRY":
        if "chem-identity-stoich-verifier" not in verified_engines:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"CHEMISTRY artifact {artifact['artifact_id']} requires a VERIFIED `chem-identity-stoich-verifier` receipt (got engines={sorted(verified_engines)})",
            )
        if di_check.get("computational_spec") is not None or di_check.get("experimental_assay_spec") is not None:
            if "chem-manifest-verifier" not in verified_engines:
                raise VerificationError(
                    ERR_MISSING_KERNEL_RECEIPT,
                    f"CHEMISTRY artifact {artifact['artifact_id']} with computational/assay spec requires a VERIFIED `chem-manifest-verifier` receipt (got engines={sorted(verified_engines)})",
                )
    elif env_cat == "BIOLOGY" or sub_env == "BIOLOGY":
        if "bio-hierarchy-stats-verifier" not in verified_engines:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"BIOLOGY artifact {artifact['artifact_id']} requires a VERIFIED `bio-hierarchy-stats-verifier` receipt (got engines={sorted(verified_engines)})",
            )
    elif env_cat == "EMPIRICAL_SOCIAL_POLICY" or sub_env == "EMPIRICAL_SOCIAL_POLICY":
        bkind = str((di_check.get("layer_b_analysis_branch") or {}).get("branch_kind") or "")
        if bkind == "ENGINEERING_RELIABILITY_QUALIFICATION":
            req_b6 = "b6e6-engineering-verifier"
        elif bkind in ("CAUSAL_IDENTIFICATION", "DESCRIPTIVE_SURVEY_MEASUREMENT"):
            req_b6 = "b6e6-etl-causal-verifier"
        else:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"EMPIRICAL_SOCIAL_POLICY artifact {artifact['artifact_id']} has unrecognized branch_kind={bkind!r}",
            )
        if req_b6 not in verified_engines:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"EMPIRICAL_SOCIAL_POLICY artifact {artifact['artifact_id']} (branch={bkind}) requires a VERIFIED `{req_b6}` receipt (got engines={sorted(verified_engines)})",
            )
    else:
        raise VerificationError(
            ERR_MISSING_KERNEL_RECEIPT,
            f"Unrecognized envelope_category/sub_envelope ({env_cat!r}/{sub_env!r}) cannot close parent question",
        )

    # 5b. 3 + Cross-check Formalization canonical SHA-256 & exact_target_match_enforced!
    if artifact.get("sub_envelope") == "MATH_CS_1A" and formalization is None:
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"MATH_CS_1A artifact {artifact['artifact_id']} requires explicit pinned `formalization` at question closure (fail-closed)",
        )
    if formalization is not None:
        if (
            formalization.get("formalization_id") != artifact["formalization_id"]
            or formalization.get("revision") != artifact["formalization_revision"]
            or formalization.get("question_id") != current_question["question_id"]
            or formalization.get("question_revision") != current_question["revision"]
        ):
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"Formalization ({formalization.get('formalization_id')}, rev={formalization.get('revision')}) "
                f"does not match artifact/question binding",
            )
        verify_formalization_canonical_sha256(formalization)
        if str(formalization.get("pinning_mode") or "").strip().upper() == "SELF_PINNED_FROM_SUBMISSION":
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"Artifact {artifact['artifact_id']} Formalization has pinning_mode='SELF_PINNED_FROM_SUBMISSION'; "
                "parent question closure requires an externally pinned Formalization (fail-closed)",
            )
    lean_receipts = [r for r in domain_receipts if r["verifier"]["engine"] == "lean4-kernel"]
    if artifact.get("sub_envelope") == "MATH_CS_1A" or lean_receipts:
        if not lean_receipts:
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"MATH_CS_1A artifact {artifact['artifact_id']} requires a VERIFIED lean4-kernel receipt to close question",
            )
        for lr in lean_receipts:
            mc = lr["verdict"].get("machine_checks") or {}
            if lr["verdict"].get("epistemic_ceiling") != "FORMALLY_PROVED":
                raise VerificationError(
                    ERR_MISSING_KERNEL_RECEIPT,
                    f"Lean receipt {lr['receipt_id']} epistemic_ceiling={lr['verdict'].get('epistemic_ceiling')!r} != 'FORMALLY_PROVED'; cannot close parent question",
                )
            if mc.get("leanchecker_passed") is not True or mc.get("nanoda_passed") is not True:
                raise VerificationError(
                    ERR_MISSING_KERNEL_RECEIPT,
                    f"Lean receipt {lr['receipt_id']} missing independent 2nd/3rd kernel sign-off "
                    f"(leanchecker_passed={mc.get('leanchecker_passed')!r}, nanoda_passed={mc.get('nanoda_passed')!r})",
                )
            if mc.get("exact_target_match_enforced") is not True:
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"Lean receipt {lr['receipt_id']} was verified without require_exact_target_match=True "
                    "(exact_target_match_enforced != true); cannot close parent question",
                )
            if formalization is not None:
                if str(formalization.get("pinning_mode") or "").strip().upper() == "SELF_PINNED_FROM_SUBMISSION":
                    raise VerificationError(
                        ERR_TARGET_MISMATCH,
                        f"Lean receipt {lr['receipt_id']} Formalization has pinning_mode='SELF_PINNED_FROM_SUBMISSION'; "
                        "parent question closure requires an externally pinned Formalization (fail-closed)",
                    )
                targets_mc = mc.get("targets") or {}
                exp_targets = formalization.get("expected_target_declarations") or []
                if not exp_targets:
                    raise VerificationError(
                        ERR_TARGET_MISMATCH,
                        f"Lean receipt {lr['receipt_id']} Formalization must specify non-empty expected_target_declarations for MATH_CS_1A closure",
                    )
                if exp_targets:
                    missing_t = [t for t in exp_targets if t not in targets_mc]
                    if missing_t:
                        raise VerificationError(
                            ERR_TARGET_MISMATCH,
                            f"Lean receipt {lr['receipt_id']} missing pinned Formalization targets {missing_t}",
                        )
                exp_closure = formalization.get("expected_transitive_closure_sha256")
                if exp_closure is not None:
                    check_names = list(exp_targets) if exp_targets else list(targets_mc.keys())
                    if not check_names:
                        raise VerificationError(
                            ERR_NARROWED_TARGET,
                            f"Lean receipt {lr['receipt_id']} has no verified targets matching expected_transitive_closure_sha256",
                        )
                    for tn in check_names:
                        t_info = targets_mc.get(tn) or {}
                        got_csha = t_info.get("transitive_closure_sha256")
                        want_csha = exp_closure.get(tn) if isinstance(exp_closure, dict) else exp_closure
                        if want_csha is not None and got_csha != want_csha:
                            raise VerificationError(
                                ERR_NARROWED_TARGET,
                                f"Lean receipt {lr['receipt_id']} target `{tn}` transitive_closure_sha256 "
                                f"({got_csha}) != pinned Formalization hash ({want_csha})",
                            )
                stmt_repr = str(formalization.get("statement_representation") or "").strip()
                stmt_sha = str(formalization.get("statement_canonical_sha256") or "").strip()
                if not stmt_repr.startswith("PP_ALL:"):
                    raise VerificationError(
                        ERR_TARGET_MISMATCH,
                        f"Lean receipt {lr['receipt_id']} Formalization must pin a `PP_ALL:` canonical type in "
                        "statement_representation (detached statement_canonical_sha256 over prose is forbidden)",
                    )
                expected_pp = stmt_repr[len("PP_ALL:") :].strip()
                if not expected_pp or stmt_sha != sha256_text(expected_pp):
                    raise VerificationError(
                        ERR_TARGET_MISMATCH,
                        f"Lean receipt {lr['receipt_id']} Formalization PP_ALL statement_canonical_sha256 mismatch",
                    )
                if is_tautological_lean_pp_type(expected_pp):
                    raise VerificationError(
                        ERR_NARROWED_TARGET,
                        f"Lean receipt {lr['receipt_id']} Formalization PP_ALL statement is a trivial/ground tautology "
                        "and cannot close a parent research question",
                    )
                def _matches_expected_target(t_fqn: str) -> bool:
                    return any(t_fqn == et or t_fqn.endswith("." + et) for et in exp_targets)

                all_pp_matched_decls = [
                    t_fqn
                    for t_fqn, t_info in targets_mc.items()
                    if isinstance(t_info, dict) and str(t_info.get("pp_type") or "").strip() == expected_pp
                ]
                matched_decls = [t_fqn for t_fqn in all_pp_matched_decls if _matches_expected_target(t_fqn)]
                if not matched_decls:
                    raise VerificationError(
                        ERR_TARGET_MISMATCH,
                        f"Lean receipt {lr['receipt_id']} verified pinned target pp.all types do not match Formalization PP_ALL statement",
                    )
                if exp_closure is None:
                    for tn in matched_decls:
                        t_info = targets_mc.get(tn) or {}
                        if isinstance(t_info, dict) and (t_info.get("local_type_deps") or []):
                            raise VerificationError(
                                ERR_NARROWED_TARGET,
                                f"Lean receipt {lr['receipt_id']} target `{tn}` has local_type_deps "
                                f"{t_info.get('local_type_deps')} and requires expected_transitive_closure_sha256 pinning",
                            )
                # Wave 1 CRITICAL-2 + Round-3 MINOR-C + Round-4 R4-
                # 1. Reject conflicting declaration_roles across BOTH exact names AND FQN/suffix aliases (`Foo.bar` + `bar`).
                # 2. Reject mixed positive (`MAIN_CLAIM`) + refutation (`COUNTEREXAMPLE`/`IMPOSSIBILITY_REFUTATION`) polarities
                # across ANY targets sharing `expected_pp` (closing `TwoDeclRole.lean` dual SOLVED+REFUTED closure!).
                # 3. Require pinned `matched_decls` to carry unambiguous required role in `required_roles`.
                tdecls = (artifact.get("domain_input") or {}).get("target_declarations") or []
                seen_decl_roles: Dict[str, str] = {}
                for td in tdecls:
                    if not isinstance(td, dict):
                        continue
                    dfqn = str(td.get("fully_qualified_name") or "").strip()
                    drole = str(td.get("declaration_role") or "").strip()
                    if dfqn:
                        prev_role = seen_decl_roles.get(dfqn)
                        if prev_role is not None and prev_role != drole:
                            raise VerificationError(
                                ERR_TARGET_MISMATCH,
                                f"Conflicting duplicate target_declaration roles for {dfqn!r}: {prev_role!r} vs {drole!r}",
                            )
                        seen_decl_roles[dfqn] = drole

                def _roles_for_compiled_target(t_fqn: str) -> set[str]:
                    roles: set[str] = set()
                    for td in tdecls:
                        if not isinstance(td, dict):
                            continue
                        dfqn = str(td.get("fully_qualified_name") or "").strip()
                        drole = str(td.get("declaration_role") or "").strip()
                        if dfqn and drole and (t_fqn == dfqn or t_fqn.endswith("." + dfqn)):
                            roles.add(drole)
                    return roles

                for t_fqn in targets_mc.keys():
                    t_roles = _roles_for_compiled_target(t_fqn)
                    if len(t_roles) > 1:
                        raise VerificationError(
                            ERR_TARGET_MISMATCH,
                            f"Lean receipt {lr['receipt_id']} target {t_fqn!r} matched conflicting declaration_roles {sorted(t_roles)} via alias/duplicate",
                        )

                all_pp_roles: set[str] = set()
                for t_fqn in all_pp_matched_decls:
                    all_pp_roles |= _roles_for_compiled_target(t_fqn)
                if "MAIN_CLAIM" in all_pp_roles and (all_pp_roles & {"COUNTEREXAMPLE", "IMPOSSIBILITY_REFUTATION"}):
                    raise VerificationError(
                        ERR_TARGET_MISMATCH,
                        f"Lean receipt {lr['receipt_id']} contains conflicting positive/refutation roles {sorted(all_pp_roles)} for identical PP_ALL statement",
                    )

                required_roles = {"MAIN_CLAIM"} if target_status == "SOLVED" else {"COUNTEREXAMPLE", "IMPOSSIBILITY_REFUTATION"}
                matched_role_ok = False
                for t_fqn in matched_decls:
                    t_roles = _roles_for_compiled_target(t_fqn)
                    if t_roles and t_roles <= required_roles:
                        matched_role_ok = True
                        break
                if not matched_role_ok:
                    raise VerificationError(
                        ERR_TARGET_MISMATCH,
                        f"Lean receipt {lr['receipt_id']} expected_pp-matched pinned declaration(s) {matched_decls} do not carry "
                        f"unambiguous required declaration_role in {sorted(required_roles)} for target_status={target_status!r}",
                    )

    # 6. Stage-0 safety receipts MUST exist, be bound to this artifact & Stage-0 engine, be CLEAR, and have zero covert normative taint
    bound_safety_receipts = [
        sr for sr in safety_receipts
        if sr.get("artifact_id") == artifact["artifact_id"]
        and (sr.get("verifier") or {}).get("engine") == "stage0-offline-hazard-screener"
    ]
    if not bound_safety_receipts:
        raise VerificationError(
            ERR_HOLD_CONFLICT,
            f"Missing bound Stage-0 SafetyTriageReceipt for artifact {artifact['artifact_id']}; fail-closed closure blocked",
        )
    for sr in safety_receipts:
        if sr.get("artifact_id") != artifact["artifact_id"]:
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"SafetyTriageReceipt {sr.get('receipt_id')} targets artifact {sr.get('artifact_id')!r}, not {artifact['artifact_id']!r}",
            )
        if (sr.get("verifier") or {}).get("engine") != "stage0-offline-hazard-screener":
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Safety receipt {sr.get('receipt_id')} has unexpected engine {(sr.get('verifier') or {}).get('engine')!r}",
            )
        mc = sr["verdict"]["machine_checks"]
        if mc.get("covert_normative_premise") is True:
            raise VerificationError(
                ERR_COVERT_NORMATIVE_PREMISE,
                f"Stage-0 detected covert normative premise in {sr['receipt_id']}; closure blocked",
            )
        if sr["verdict"]["status"] != "VERIFIED" or mc.get("hold_required") is True or mc.get("risk_level") == "CREDIBLE_DANGER_HOLD":
            if not verified_owner_release:
                raise VerificationError(
                    ERR_HOLD_CONFLICT,
                    f"Safety hold active in receipt {sr['receipt_id']}; requires cryptographically verified owner release receipt",
                )
    if disclosure.get("target_object_id") != artifact["artifact_id"]:
        raise VerificationError(
            ERR_HOLD_CONFLICT,
            f"DisclosureStatus targets {disclosure.get('target_object_id')!r}, not artifact {artifact['artifact_id']!r}",
        )
    if disclosure["state"] == "RESTRICTED_BY_OWNER":
        raise VerificationError(
            ERR_HOLD_CONFLICT,
            "DisclosureStatus is RESTRICTED_BY_OWNER; closure blocked fail-closed",
        )
    if disclosure["state"] == "HOLD_DANGER_REVIEW" and not verified_owner_release:
        raise VerificationError(
            ERR_HOLD_CONFLICT,
            f"DisclosureStatus is {disclosure['state']}; closure blocked fail-closed",
        )

    # 7. Optional / required NoveltyAndSignificance cross-binding & cryptographic verification S-8)
    if require_novelty or novelty is not None:
        if not isinstance(novelty, dict):
            raise VerificationError(
                ERR_MISSING_KERNEL_RECEIPT,
                f"Closure ({target_status}) with require_novelty=True requires a signed NoveltyAndSignificance record",
            )
        if novelty.get("question_id") != current_question["question_id"]:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"NoveltyAndSignificance targets question {novelty.get('question_id')!r}, not {current_question['question_id']!r}",
            )
        if novelty.get("artifact_id") != artifact["artifact_id"]:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"NoveltyAndSignificance belongs to artifact {novelty.get('artifact_id')!r}, not {artifact['artifact_id']!r}",
            )
        if novelty.get("novelty_verdict") == "LOCAL_ONLY_NO_EGRESS_GRANT":
            raise VerificationError(
                ERR_PRIVATE_EGRESS_BLOCKED,
                "NoveltyAndSignificance was not executed due to PRIVATE_GROUP egress restriction (LOCAL_ONLY_NO_EGRESS_GRANT)",
            )
        nov_v = str(novelty.get("novelty_verdict") or "").strip().upper()
        sig_v = str(novelty.get("significance_verdict") or "").strip().upper()
        if nov_v in ("DUPLICATE_PRIOR_WORK", "ALREADY_KNOWN", "INSUFFICIENT"):
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"Closure ({target_status}) blocked: NoveltyAndSignificance verdict is {nov_v!r} (duplicate/known prior work cannot close an open question)",
            )
        if require_original_novelty:
            if nov_v != "ORIGINAL":
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"Closure ({target_status}) with require_original_novelty=True requires novelty_verdict='ORIGINAL' (got {nov_v!r})",
                )
            if sig_v in ("VALID_TRIVIAL", "TRIVIAL"):
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"Closure ({target_status}) with require_original_novelty=True rejects trivial significance_verdict={sig_v!r}",
                )
        validate_auditor_model_id(str(novelty.get("prosecutor_model_id") or ""), "NoveltyAndSignificance prosecutor")
        if prosecutor_public_keys is None:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "NoveltyAndSignificance cryptographic Ed25519 verification requires explicit `prosecutor_public_keys` (fail-closed)",
            )
        verify_novelty_signature(novelty, prosecutor_public_keys=prosecutor_public_keys, artifact=artifact)


def check_question_refutation_allowed(
    *,
    current_question: Dict[str, Any],
    artifact: Dict[str, Any],
    correspondence: Dict[str, Any],
    execution_receipts: Sequence[Dict[str, Any]],
    safety_receipts: Sequence[Dict[str, Any]],
    disclosure: Dict[str, Any],
    verified_owner_release: bool = False,
    formalization: Optional[Dict[str, Any]] = None,
    trusted_public_keys: Optional[Dict[str, bytes]] = None,
    auditor_public_keys: Optional[Dict[str, bytes]] = None,
    verified_bridge_ids: Optional[Sequence[str]] = None,
    novelty: Optional[Dict[str, Any]] = None,
    prosecutor_public_keys: Optional[Dict[str, bytes]] = None,
    require_novelty: bool = False,
    require_original_novelty: bool = False,
) -> None:
    """Enforce Universal Refutation Guard before transitioning an OriginalQuestion to REFUTED."""
    check_question_closure_allowed(
        current_question=current_question,
        artifact=artifact,
        correspondence=correspondence,
        execution_receipts=execution_receipts,
        safety_receipts=safety_receipts,
        disclosure=disclosure,
        verified_owner_release=verified_owner_release,
        formalization=formalization,
        trusted_public_keys=trusted_public_keys,
        auditor_public_keys=auditor_public_keys,
        verified_bridge_ids=verified_bridge_ids,
        target_status="REFUTED",
        novelty=novelty,
        prosecutor_public_keys=prosecutor_public_keys,
        require_novelty=require_novelty,
        require_original_novelty=require_original_novelty,
    )
