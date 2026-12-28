"""Lean 4.35 source lexer for comments, strings, raw strings, and interpolations.

Strips comments and literal strings accurately before static import, axiom, or meta-code scans so commented text cannot cause false positives and string tricks cannot hide escapes.
"""
from __future__ import annotations

_INIT_INTERP_PREFIX_TOKENS = frozenset({
    "s!",
    "f!",
    "println!",
    "dbg_trace",
})

_LEAN_META_INTERP_PREFIX_TOKENS = frozenset({
    "m!",
    "eprintln!",
    "throwError",
    "reportIssue!",
    "reportDbgIssue!",
    "reportEMatchIssue!",
})

_NON_INIT_TRIGGER_SUBSTRINGS = (
    "m!",
    "eprintln!",
    "throwError",
    "throwErrorAt",
    "reportIssue!",
    "reportDbgIssue!",
    "reportEMatchIssue!",
    "trace[",
    "trace_goal[",
)

_TRACE_BRACKET_HEADS = frozenset({"trace", "trace_goal"})


def _is_letter_like(ch: str) -> bool:
    cp = ord(ch)
    return (
        (0x03B1 <= cp <= 0x03C9 and cp != 0x03BB)
        or (0x0391 <= cp <= 0x03A9 and cp != 0x03A0 and cp != 0x03A3)
        or (0x2100 <= cp <= 0x214F)
    )


def _is_subscript_alnum(ch: str) -> bool:
    cp = ord(ch)
    return (
        (0x2070 <= cp <= 0x209C)
        or (0x1D62 <= cp <= 0x1D6A)
        or cp in (0x00B2, 0x00B3, 0x00B9, 0x2C7C)
    )


def _is_id_first(ch: str) -> bool:
    return ch.isalpha() or ch == "_" or _is_letter_like(ch)


def _is_id_rest(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?" or _is_letter_like(ch) or _is_subscript_alnum(ch)


def _scan_raw_string(src: str, start: int) -> tuple[int, int] | None:
    """If `src[start:]` begins a Lean 4.35 raw string `r#*"..."#*` (0 or more `#`),
    return `(end_index, newline_count)`; otherwise return `None`.
    Closes T2-CRIT-2: rejects `.`-prefixed qualified identifiers like `Foo.r"..."`!"""
    n = len(src)
    if src[start] != "r":
        return None
    if start > 0 and (_is_id_rest(src[start - 1]) or src[start - 1] == "."):
        return None
    j = start + 1
    while j < n and src[j] == "#":
        j += 1
    if j >= n or src[j] != '"':
        return None
    hashes = j - (start + 1)
    end_marker = '"' + ("#" * hashes)
    k = src.find(end_marker, j + 1)
    if k == -1:
        return n, src[j:n].count("\n")
    end_idx = k + len(end_marker)
    return end_idx, src[j:end_idx].count("\n")


def _scan_char_literal(src: str, start: int) -> int | None:
    """If `src[start:]` begins a Lean 4 char literal `'c'` / `'\\...'`, return `end_index`."""
    n = len(src)
    if src[start] != "'":
        return None
    if start > 0 and _is_id_rest(src[start - 1]):
        return None
    j = start + 1
    if j < n and src[j] == "\\":
        j += 2
        while j < n and src[j] not in ("'", "\n"):
            j += 1
    elif j < n and src[j] != "\n":
        j += 1
    if j < n and src[j] == "'":
        return j + 1
    return None


def _scan_interp_brace(
    src: str,
    start: int,
    *,
    include_init_interp: bool = True,
    include_lean_meta_interp: bool = False,
) -> int:
    """Scan a `{ ... }` expression inside an interpolated string starting right after `{`,
    tracking comments, guillemets, raw strings, atomic Lean identifiers, char literals,
    and nested Lean 4.35 interpolated strings. Returns index right after `}`."""
    n = len(src)
    k = start
    bdepth = 1
    cdepth = 0
    if not include_init_interp:
        interp_tokens: frozenset[str] = frozenset()
    elif include_lean_meta_interp:
        interp_tokens = _INIT_INTERP_PREFIX_TOKENS | _LEAN_META_INTERP_PREFIX_TOKENS
    else:
        interp_tokens = _INIT_INTERP_PREFIX_TOKENS
    prev2_tok = ""
    prev1_tok = ""
    in_trace_bracket = False
    after_throw_error_at = False
    while k < n and bdepth > 0:
        c2 = src[k]
        if cdepth > 0:
            if src[k : k + 2] == "/-":
                cdepth += 1
                k += 2
            elif src[k : k + 2] == "-/":
                cdepth -= 1
                k += 2
            else:
                k += 1
            continue
        if src[k : k + 2] == "--":
            while k < n and src[k] != "\n":
                k += 1
            continue
        if src[k : k + 2] == "/-":
            cdepth += 1
            k += 2
            continue
        if c2 == "«":
            g = k + 1
            while g < n and src[g] != "»":
                g += 1
            k = g + 1 if g < n else n
            prev2_tok, prev1_tok = prev1_tok, "_guil_"
            in_trace_bracket = False
            continue
        raw_res = _scan_raw_string(src, k)
        if raw_res is not None:
            k = raw_res[0]
            prev2_tok, prev1_tok = prev1_tok, '""'
            in_trace_bracket = False
            continue
        if _is_id_first(c2):
            ek = k + 1
            while ek < n and _is_id_rest(src[ek]):
                ek += 1
            tok = src[k:ek]
            is_qualified = (prev1_tok == ".") or (k > 0 and src[k - 1] == ".")
            is_macro_trace = include_init_interp and (tok == "trace" and prev1_tok == "." and prev2_tok == "Macro" and ek < n and src[ek] == "[")
            is_meta_trace = include_init_interp and include_lean_meta_interp and (not is_qualified) and tok in _TRACE_BRACKET_HEADS and ek < n and src[ek] == "["
            if is_macro_trace or is_meta_trace:
                in_trace_bracket = True
            elif not in_trace_bracket:
                in_trace_bracket = False
            if include_init_interp and include_lean_meta_interp and (not is_qualified) and tok == "throwErrorAt":
                after_throw_error_at = True
            # 2: Qualified identifiers (`Foo.s!`, `Foo.m!`) NEVER trigger string interpolation!
            prev2_tok, prev1_tok = prev1_tok, ("_qual_ident_" if is_qualified else tok)
            k = ek
            continue
        ch_end = _scan_char_literal(src, k)
        if ch_end is not None:
            k = ch_end
            prev2_tok, prev1_tok = prev1_tok, "''"
            in_trace_bracket = False
            continue
        if c2 == '"':
            nested_interp = include_init_interp and ((prev1_tok in interp_tokens) or (include_lean_meta_interp and after_throw_error_at))
            after_throw_error_at = False
            sk = k + 1
            while sk < n:
                if src[sk] == "\\" and sk + 1 < n:
                    sk += 2
                    continue
                if nested_interp and src[sk] == "{":
                    sk = _scan_interp_brace(
                        src,
                        sk + 1,
                        include_init_interp=include_init_interp,
                        include_lean_meta_interp=include_lean_meta_interp,
                    )
                    continue
                if src[sk] == '"':
                    sk += 1
                    break
                sk += 1
            k = sk
            prev2_tok, prev1_tok = prev1_tok, '""'
            in_trace_bracket = False
            continue
        if c2 == "\n":
            after_throw_error_at = False
        if c2 == "{":
            bdepth += 1
            prev2_tok, prev1_tok = prev1_tok, "{"
            in_trace_bracket = False
        elif c2 == "}":
            bdepth -= 1
            prev2_tok, prev1_tok = prev1_tok, "}"
            in_trace_bracket = False
        elif c2 == "]" and in_trace_bracket:
            prev2_tok, prev1_tok = prev1_tok, "s!"
            in_trace_bracket = False
        elif not c2.isspace():
            if not in_trace_bracket:
                prev2_tok, prev1_tok = prev1_tok, c2
        k += 1
    return k


def strip_lean_comments_and_strings(
    src: str,
    *,
    include_init_interp: bool = True,
    include_lean_meta_interp: bool = False,
) -> str:
    """Nesting-safe Lean 4.35 comment, string, raw-string (`r"..."`/`r#"..."#`), char-literal,
    guillemet, atomic-identifier, and `interpolatedStr` stripper (T2-CRIT-2 hardened against
    `Foo.s! "{"` and `Foo.r"\\"` phase-inversion attacks)."""
    out: list[str] = []
    i, n = 0, len(src)
    depth = 0
    if not include_init_interp:
        interp_tokens: frozenset[str] = frozenset()
    elif include_lean_meta_interp:
        interp_tokens = _INIT_INTERP_PREFIX_TOKENS | _LEAN_META_INTERP_PREFIX_TOKENS
    else:
        interp_tokens = _INIT_INTERP_PREFIX_TOKENS
    prev2_tok = ""
    prev1_tok = ""
    in_trace_bracket = False
    after_throw_error_at = False
    while i < n:
        ch = src[i]
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                if depth == 0:
                    out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "«":
            j = i + 1
            while j < n and src[j] != "»":
                if src[j] == "\n":
                    out.append("\n")
                j += 1
            inner_g = src[i + 1 : j]
            # CRITICAL-2 + NEW- defense-in-depth: preserve plain identifier guillemets in `out`
            # (`«implemented_by»` -> `implemented_by`) while NEVER setting `prev1_tok` to an interpolation/raw-string
            # trigger (`«s!» "{"` is an ordinary identifier call in Lean 4, NOT `s!"..."`!).
            if inner_g and all(_is_id_rest(c) or c == "." for c in inner_g):
                out.append(" " + inner_g + " ")
                prev2_tok, prev1_tok = prev1_tok, "_guil_ident_"
            else:
                out.append(" _guil_ ")
                prev2_tok, prev1_tok = prev1_tok, "_guil_"
            i = j + 1 if j < n else n
            in_trace_bracket = False
            continue

        if src[i : i + 2] == "--":
            out.append(" ")
            while i < n and src[i] != "\n":
                i += 1
            continue

        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue

        raw_res = _scan_raw_string(src, i)
        if raw_res is not None:
            end_idx, nl_count = raw_res
            out.append('""' + ("\n" * nl_count))
            i = end_idx
            prev2_tok, prev1_tok = prev1_tok, '""'
            in_trace_bracket = False
            continue

        if _is_id_first(ch):
            ei = i + 1
            while ei < n and _is_id_rest(src[ei]):
                ei += 1
            tok = src[i:ei]
            out.append(tok)
            is_qualified = (prev1_tok == ".") or (i > 0 and src[i - 1] == ".")
            is_macro_trace = include_init_interp and (tok == "trace" and prev1_tok == "." and prev2_tok == "Macro" and ei < n and src[ei] == "[")
            is_meta_trace = include_init_interp and include_lean_meta_interp and (not is_qualified) and tok in _TRACE_BRACKET_HEADS and ei < n and src[ei] == "["
            if is_macro_trace or is_meta_trace:
                in_trace_bracket = True
            elif not in_trace_bracket:
                in_trace_bracket = False
            if include_init_interp and include_lean_meta_interp and (not is_qualified) and tok == "throwErrorAt":
                after_throw_error_at = True
            # 2: Qualified identifiers (`Foo.s!`, `Foo.m!`) NEVER trigger string interpolation!
            prev2_tok, prev1_tok = prev1_tok, ("_qual_ident_" if is_qualified else tok)
            i = ei
            continue

        ch_end = _scan_char_literal(src, i)
        if ch_end is not None:
            out.append("' '")
            i = ch_end
            prev2_tok, prev1_tok = prev1_tok, "''"
            in_trace_bracket = False
            continue

        if ch == '"':
            is_interp = include_init_interp and ((prev1_tok in interp_tokens) or (include_lean_meta_interp and after_throw_error_at))
            after_throw_error_at = False
            j = i + 1
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if is_interp and src[j] == "{":
                    k_end = _scan_interp_brace(
                        src,
                        j + 1,
                        include_init_interp=include_init_interp,
                        include_lean_meta_interp=include_lean_meta_interp,
                    )
                    closed = k_end > j + 1 and k_end <= n and src[k_end - 1] == "}"
                    inner_expr = src[j + 1 : k_end - 1] if closed else src[j + 1 : k_end]
                    out.append(
                        " "
                        + strip_lean_comments_and_strings(
                            inner_expr,
                            include_init_interp=include_init_interp,
                            include_lean_meta_interp=include_lean_meta_interp,
                        )
                        + " "
                    )
                    j = k_end
                    continue
                if src[j] == '"':
                    j += 1
                    break
                if src[j] == "\n":
                    out.append("\n")
                j += 1
            out.append('""')
            i = j
            prev2_tok, prev1_tok = prev1_tok, '""'
            in_trace_bracket = False
            continue

        if ch == "\n":
            after_throw_error_at = False
        out.append(ch)
        if ch == "]" and in_trace_bracket:
            prev2_tok, prev1_tok = prev1_tok, "s!"
            in_trace_bracket = False
        elif not ch.isspace():
            if not in_trace_bracket:
                prev2_tok, prev1_tok = prev1_tok, ch
        i += 1
    return "".join(out)


def strip_lean_comments_and_strings_variants(src: str) -> list[str]:
    """Return all statically plausible Lean 4.35 stripped source variants:
    1. Zero-interpolation variant (`include_init_interp=False`, defeating ANY `X.s! "{"` phase-inversion trick!)
    2. `Init`-interpolation variant (`include_init_interp=True, include_lean_meta_interp=False`)
    3. `Lean`-meta interpolation variant whenever any non-`Init` meta token appears (closes F6-H1 & T2-CRIT-2!)."""
    out: list[str] = []
    no_interp = strip_lean_comments_and_strings(src, include_init_interp=False, include_lean_meta_interp=False)
    out.append(no_interp)
    base = strip_lean_comments_and_strings(src, include_init_interp=True, include_lean_meta_interp=False)
    if base != no_interp:
        out.append(base)
    if any(tok in src for tok in _NON_INIT_TRIGGER_SUBSTRINGS):
        meta_var = strip_lean_comments_and_strings(src, include_init_interp=True, include_lean_meta_interp=True)
        if meta_var not in out:
            out.append(meta_var)
    return out
