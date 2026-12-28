#!/usr/bin/env python3
"""Coverage of a blind reading by closures (external test; Phase 2B repaired).

  python3 scripts/external/coverage.py <reading.lean> <closure.lean> [<closure.lean> ...]

Verifies that EVERY unproved claim in `<reading.lean>` is closed by a non-vacuous,
non-tautological bridge theorem in `<closure.lean>` (handling both `P → R`, `P ↔ R`, and
binder-premise forms `(H : P) : R` used with `open OAI.*` across Plumb's real `runs/`),
while strictly rejecting:
- Comments, strings, char literals `'"'`, raw strings `r#"..."#`, and guillemets `«...»`
- Vacuous premises (`False`, `True`, `Empty`, `0 = 1`, equations/inequalities/negations)
- Vacuous/disjunctive conclusions (`→ True`, `→ (A ∨ R)`)
- Self-tautologies (`R ↔ R`, `R → R`)
"""
import re
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))
from plumb_engine.lean_lexer import (
    strip_lean_comments_and_strings as strip_lean_comments,
    strip_lean_comments_and_strings_variants as strip_lean_comments_variants,
)


def _strip_outer_parens(s: str) -> str:
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        depth = 0
        wraps = True
        for idx, ch in enumerate(s):
            if ch == '(':
                depth += 1
            elif ch == ')':
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level(expr: str, seps: tuple[str, ...]) -> list[str]:
    parts = []
    cur = []
    depth = 0
    i, n = 0, len(expr)
    while i < n:
        ch = expr[i]
        if ch in '([{⦃':
            depth += 1
            cur.append(ch); i += 1; continue
        if ch in ')]}⦄':
            depth = max(0, depth - 1)
            cur.append(ch); i += 1; continue
        if depth == 0:
            matched = None
            for sep in seps:
                if expr.startswith(sep, i):
                    matched = sep
                    break
            if matched is not None:
                parts.append(''.join(cur).strip())
                cur = []
                i += len(matched)
                continue
        cur.append(ch); i += 1
    parts.append(''.join(cur).strip())
    return parts


def reading_info(path: str) -> tuple[list[str], set[str]]:
    src = strip_lean_comments(open(path, encoding='utf-8').read())
    out, ns = [], []
    root_ns = set()
    thm_rx = re.compile(
        r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z_][\w.\']*)'
    )
    prop_def_rx = re.compile(
        r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*def\s+([A-Za-z_][\w.\']*)[^:]*:\s*Prop\b'
    )
    for line in src.splitlines():
        m = re.match(r'\s*namespace\s+([\w.]+)', line)
        if m:
            ns.append(m.group(1))
            root_ns.add(m.group(1).split('.')[0])
            continue
        m = re.match(r'\s*end\s+([\w.]+)\s*$', line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop(); continue
        mt = thm_rx.match(line)
        md = prop_def_rx.match(line) if not mt else None
        if mt or md:
            name = (mt or md).group(1)
            full = '.'.join(ns + [name])
            root_ns.add(full.split('.')[0])
            out.append([full, bool(mt), line + '\n'])
        elif out:
            out[-1][2] += line + '\n'
    names = [n for n, is_thm, body in out if not is_thm or re.search(r'\b(?:sorry|admit)\b', body)]
    return names, root_ns


def theorems(path: str) -> list[str]:
    return reading_info(path)[0]


_EXT_REF_RE = re.compile(
    r'^(?:type_of%\s*@?|@)?([A-Za-z_][\w.\']*)(?:\.\{[^}]*\})?(?:\s+[\w.()@\'\{\}\[\]]+)*$'
)
_EXT_BARE_REF_RE = re.compile(
    r'^(?:type_of%\s*@?|@)?([A-Za-z_][\w.\']*)(?:\.\{[^}]*\})?$'
)
_BANNED_PREMISE_ATOMS = {'False', 'True', 'Empty', 'PEmpty', 'Not', 'Or', 'Eq', 'Ne', 'Iff', 'HEq'}
_BANNED_PREMISE_ROOTS = {
    '_root_', 'Init', 'Std', 'Lean', 'Mathlib', 'Nat', 'Int', 'Bool', 'Fin', 'List', 'Prod',
    'Unit', 'PUnit', 'Empty', 'PEmpty', 'Eq', 'HEq', 'And', 'Or', 'Not', 'Iff', 'True', 'False',
    'LT', 'LE', 'GT', 'GE', 'Option', 'Sum', 'Subtype', 'PLift', 'ULift', 'Nonempty', 'Inhabited',
    'Exists', 'Acc', 'WellFounded', 'Char', 'String', 'Array', 'BitVec', 'UInt8', 'UInt16',
    'UInt32', 'UInt64', 'USize', 'Float', 'Function', 'Membership', 'Quot', 'Quotient', 'Sigma',
    'PSigma', 'PProd', 'Decidable', 'Classical', 'Set', 'SimpleGraph', 'Filter', 'MeasureTheory',
    'Real', 'Complex', 'ENNReal', 'NNReal', 'Matrix', 'Finset', 'Polynomial', 'Topology', 'Metric',
}
_FROZEN_EXTERNAL_PREFIXES = ('OAI', 'Frozen', 'Checked', 'ComparatorChallenges', 'Problem', 'Target', 'Challenge', 'External', 'Source', 'Manuscript')


def _collect_local_decls(src: str) -> set[str]:
    """Collect every declaration name defined inside a closure file token-by-token (defeating
    single-line `namespace Fake def contra : Prop := 0 = 1 end Fake` — closes H-04 & NEW-H2!)."""
    local_names: set[str] = set()
    ns: list[str] = []
    cmd_rx = re.compile(
        r'\b(namespace|end|def|abbrev|theorem|lemma|axiom|structure|inductive|opaque|class|instance)\s+([A-Za-z_][\w.\']*)'
    )
    for m in cmd_rx.finditer(src):
        kw, raw = m.group(1), m.group(2)
        if kw == 'namespace':
            ns.append(raw)
        elif kw == 'end':
            if ns and ns[-1] == raw:
                ns.pop()
        else:
            local_names.add(raw)
            if ns:
                full = '.'.join(ns + [raw])
                local_names.add(full)
                parts = full.split('.')
                for k in range(len(parts)):
                    local_names.add('.'.join(parts[k:]))
    return local_names


def _is_valid_external_premise(
    raw_prem: str,
    reading_roots: set[str],
    reading_names: set[str],
    has_external_open: bool,
    local_decls: set[str] | None = None,
    external_imports: set[str] | None = None,
) -> bool:
    """Confirm a premise is a legitimate external frozen claim (rejecting core/Prelude/Mathlib
    roots like `LT.lt 0 0`, `_root_.Empty`, `Nat.le`, local closure decls, and reading claims — closes F-08, H-04, NEW-H2!)."""
    l_decls = local_decls or set()
    ext_imps = external_imports or set()
    prem = _strip_outer_parens(raw_prem)
    if not prem:
        return False
    conjuncts = _split_top_level(prem, ('∧', '/\\'))
    if len(conjuncts) > 1:
        return all(_is_valid_external_premise(c, reading_roots, reading_names, has_external_open, l_decls, ext_imps) for c in conjuncts)
    if ':' in prem and not prem.startswith('type_of%'):
        colon_parts = _split_top_level(prem, (':',))
        if len(colon_parts) == 2 and re.match(r'^[A-Za-z_][\w\s\']*$', colon_parts[0]):
            return _is_valid_external_premise(colon_parts[1], reading_roots, reading_names, has_external_open, l_decls, ext_imps)
        return False
    if any(op in prem for op in ('=', '≠', '<', '>', '≤', '≥', '∨', '\\/', '¬', '→', '->')):
        return False
    is_typeof = 'type_of%' in prem
    m = (_EXT_REF_RE if is_typeof else _EXT_BARE_REF_RE).match(prem)
    if not m:
        return False
    ident = m.group(1)
    parts = ident.split('.')
    root = parts[0]
    leaf = parts[-1]
    if ident in _BANNED_PREMISE_ATOMS or leaf in _BANNED_PREMISE_ATOMS or root in _BANNED_PREMISE_ROOTS:
        return False
    if ident in reading_names or ident in l_decls:
        return False
    if root in reading_roots:
        return False
    if is_typeof:
        return True
    # Non-`type_of%` premise MUST be a bare constant from a recognized frozen/external namespace (never `LT.lt 0 0`!)
    if '.' in ident:
        if any(root == pfx or root.startswith(pfx) for pfx in _FROZEN_EXTERNAL_PREFIXES) or root in ext_imps:
            return True
        return False
    return has_external_open


_SUSPICIOUS_BINDER_RE = re.compile(
    r'[=≠<>≤≥¬]|\bFin\s+0\b|\b(?:False|Empty|PEmpty|Fact|Not|Eq|HEq|LT|LE|GT|GE|Prop|Nonempty|IsEmpty)\b'
)


def _is_atomic_reading_ref(expr: str, reading_roots: set[str], reading_names: set[str]) -> bool:
    """Confirm `expr` is strictly an atomic reading claim (or conjunction thereof): matches
    `^(?:type_of%\\s*@?|@)?<reading_ident>(?:\\.\\{[^}]*\\})?$` — rejecting `(R = R)`, `Iff R R`,
    `(fun _ => 0 = 0) R`, `¬ R`, `(R ↔ R)`, `(R → R)`, disjunctions, `True`, and `False` (closes F4-H3!)."""
    s = _strip_outer_parens(expr)
    if not s:
        return False
    conjuncts = _split_top_level(s, ('∧', '/\\'))
    if len(conjuncts) > 1:
        return all(_is_atomic_reading_ref(c, reading_roots, reading_names) for c in conjuncts)
    m = _EXT_BARE_REF_RE.match(s)
    if not m:
        return False
    ident = m.group(1)
    return (ident in reading_names) or (ident.split('.')[0] in reading_roots)


def _extract_refs(expr: str) -> set[str]:
    refs = {m.rstrip('.') for m in re.findall(r'type_of%\s*@?([A-Za-z_][\w.\']*)', expr)}
    refs |= set(re.findall(r'[A-Za-z_][\w\']*\.[\w.\']+', expr))
    return refs


def _extract_inductive_ctor_args(chunk: str) -> list[list[str]]:
    """Return list of constructors, each represented as list of argument type strings."""
    body = chunk.split('where', 1)[1] if 'where' in chunk else chunk
    if '|' not in body:
        ctor_lines = [ln.strip() for ln in body.splitlines() if ':' in ln and not ln.strip().startswith(':')]
    else:
        ctor_lines = [seg.strip() for seg in body.split('|')[1:] if seg.strip()]
    ctors: list[list[str]] = []
    for cl in ctor_lines:
        if ':' not in cl:
            ctors.append([])  # Nullary base constructor
        else:
            ctor_ty = cl.split(':', 1)[1].strip()
            parts = _split_top_level(ctor_ty, ('→', '->'))
            ctors.append(parts[:-1])
    return ctors


def _collect_local_prop_decls(src: str) -> set[str]:
    """Collect local declaration names whose signature declares `: Prop`, whose body mentions
    suspicious Props/empty types, OR which fail a multi-type fixpoint inhabitation check
    (defeating single & mutual empty inductives `Bad1`/`Bad2`, `abbrev BadAlias := Bad`,
    `structure WrapBad where b : Bad`, `Fin 0`, `{h : Contra}`, and `variable (h : Contra)` — closes NEW-CRIT-2/4!)."""
    prop_names: set[str] = set()
    ns: list[str] = []
    cmd_rx = re.compile(
        r'\b(namespace|end|section|def|abbrev|theorem|lemma|axiom|structure|inductive|opaque|class|instance|example|variable|open)\b(?:\s+([A-Za-z_][\w.\']*))?'
    )
    matches = list(cmd_rx.finditer(src))
    local_decls: list[tuple[str, str, str, str, str]] = []  # (kw, raw, full, chunk, rhs_body)

    def _add_variants(raw_n: str, full_n: str, target: set[str]) -> None:
        target.add(raw_n)
        target.add(full_n)
        parts = full_n.split('.')
        for k in range(len(parts)):
            target.add('.'.join(parts[k:]))

    for idx_m, m in enumerate(matches):
        kw, raw = m.group(1), m.group(2)
        if kw == 'namespace' and raw:
            ns.append(raw)
        elif kw == 'end':
            if raw and ns and ns[-1] == raw:
                ns.pop()
        elif kw in ('def', 'abbrev', 'axiom', 'structure', 'inductive', 'opaque', 'class') and raw:
            nxt = matches[idx_m + 1].start() if idx_m + 1 < len(matches) else len(src)
            chunk = src[m.end():nxt]
            hdr = chunk.split(':=', 1)[0].split('where', 1)[0]
            rhs_body = chunk.split(':=', 1)[1] if ':=' in chunk else (chunk.split('where', 1)[1] if 'where' in chunk else '')
            full = '.'.join(ns + [raw]) if ns else raw
            local_decls.append((kw, raw, full, chunk, rhs_body))
            if (
                kw in ('axiom', 'opaque')
                or bool(re.search(r':\s*Prop\b', hdr))
                or bool(rhs_body and _SUSPICIOUS_BINDER_RE.search(rhs_body))
            ):
                _add_variants(raw, full, prop_names)

    # Multi-type least-fixpoint inhabitation solver over all local inductives/structures/abbrevs/defs!
    # An inductive is inhabited iff at least one constructor has ALL arg types inhabited;
    # a structure is inhabited iff ALL fields are inhabited; an abbrev/def alias is inhabited iff its RHS is not uninhabited.
    local_type_names = {raw.split('.')[-1] for kw, raw, _, _, _ in local_decls if kw in ('inductive', 'structure', 'abbrev', 'def', 'class')}
    inhabited: set[str] = set()
    changed = True
    while changed:
        changed = False
        for kw, raw, full, chunk, rhs_body in local_decls:
            leaf = raw.split('.')[-1]
            if leaf in inhabited or raw in prop_names or full in prop_names:
                continue
            if kw == 'inductive':
                ctors = _extract_inductive_ctor_args(chunk)
                for args in ctors:
                    ok = True
                    for ap in args:
                        if _SUSPICIOUS_BINDER_RE.search(ap):
                            ok = False; break
                        refs = set(re.findall(r'\b[A-Za-z_][\w\']*\b', ap)) & local_type_names
                        if any(r not in inhabited for r in refs):
                            ok = False; break
                    if ok:
                        inhabited.add(leaf); changed = True; break
            elif kw in ('structure', 'class'):
                field_lines = [ln.strip() for ln in rhs_body.splitlines() if ':' in ln and not ln.strip().startswith(':')]
                ok = True
                for fl in field_lines:
                    ft = fl.split(':', 1)[1]
                    if _SUSPICIOUS_BINDER_RE.search(ft):
                        ok = False; break
                    refs = set(re.findall(r'\b[A-Za-z_][\w\']*\b', ft)) & local_type_names
                    if any(r not in inhabited for r in refs):
                        ok = False; break
                if ok:
                    inhabited.add(leaf); changed = True
            elif kw in ('abbrev', 'def'):
                refs = set(re.findall(r'\b[A-Za-z_][\w\']*\b', rhs_body)) & local_type_names
                if not any(r not in inhabited for r in refs):
                    inhabited.add(leaf); changed = True

    for kw, raw, full, _, _ in local_decls:
        leaf = raw.split('.')[-1]
        if kw in ('inductive', 'structure', 'abbrev', 'def', 'class') and leaf not in inhabited:
            _add_variants(raw, full, prop_names)
    return prop_names


def _extract_explicit_binder_types(binder_str: str, local_prop_decls: set[str] | None = None) -> tuple[list[str], bool]:
    """Parse explicit `(h : Ty)` binder groups AND inspect `{...}`, `⦃...⦄` (strict implicit), and `[...]`
    binders for hidden contradictory or local-Prop hypotheses (`{h : 0 = 1}`, `⦃h : 0 = 1⦄`, `{h : Contra}`,
    `[h : Fact (0 = 1)]` — closes F4-H3 & F5-M2!).
    Returns `(explicit_types, has_suspicious_implicit_or_instance_binder)`."""
    l_props = local_prop_decls or set()
    types: list[str] = []
    suspicious_imp = False
    i, n = 0, len(binder_str)
    while i < n:
        ch = binder_str[i]
        if ch in '{[⦃':
            close = '}' if ch == '{' else (']' if ch == '[' else '⦄')
            start = i + 1
            depth = 1; i += 1
            while i < n and depth > 0:
                if binder_str[i] == ch: depth += 1
                elif binder_str[i] == close: depth -= 1
                i += 1
            inner_imp = binder_str[start:i - 1].strip()
            if _SUSPICIOUS_BINDER_RE.search(inner_imp):
                suspicious_imp = True
            elif l_props and any(tok in l_props for tok in re.findall(r'[A-Za-z_][\w.\']*', inner_imp)):
                suspicious_imp = True
            continue
        if ch == '(':
            start = i + 1
            depth = 1; i += 1
            while i < n and depth > 0:
                if binder_str[i] == '(': depth += 1
                elif binder_str[i] == ')': depth -= 1
                i += 1
            inner = binder_str[start:i - 1].strip()
            parts = _split_top_level(inner, (':',))
            if len(parts) == 2:
                types.append(parts[1].strip())
            continue
        i += 1
    return types, suspicious_imp


def _find_top_level_decl_colon(sig: str) -> tuple[str, str] | None:
    """Split `<binders> : <type>` at the FIRST top-level `:` (depth 0, including `⦃...⦄`)."""
    depth = 0
    for i, ch in enumerate(sig):
        if ch in '([{⦃':
            depth += 1
        elif ch in ')]}⦄':
            depth = max(0, depth - 1)
        elif ch == ':' and depth == 0:
            # Skip `:=`
            if i + 1 < len(sig) and sig[i + 1] == '=':
                return None
            return sig[:i].strip(), sig[i + 1:].strip()
    return None


def _closure_mentions_src(
    src: str,
    r_roots: set[str],
    r_names: set[str],
    extra_local_decls: set[str],
) -> set[str]:
    """Single-variant closure mention extractor (called across all lexer variants by `closure_mentions`)."""
    # Reject ALL syntax/meta-programming/prelude commands in closures (closes NEW-H2, F4-H3, F6-H2!)
    if re.search(
        r'\b(?:macro|macro_rules|syntax|notation|elab|elab_rules|infix|infixl|infixr|prefix|postfix|run_cmd|run_elab|run_meta|run_tac|declare_syntax_cat|include_str)\b|^\s*prelude\b',
        src,
        flags=re.M,
    ):
        return set()
    local_decls = _collect_local_decls(src) | extra_local_decls
    local_prop_decls = _collect_local_prop_decls(src)
    # Reject `variable` declarations smuggling Prop/contradiction/local-Prop hypotheses (closes F4-H3 & F5-M2!)
    for vm in re.finditer(r'(?:^|[\s;])variable\s+([^\n]+)', src, flags=re.M):
        vtxt = vm.group(1)
        if _SUSPICIOUS_BINDER_RE.search(vtxt):
            return set()
        if local_prop_decls and any(tok in local_prop_decls for tok in re.findall(r'[A-Za-z_][\w.\']*', vtxt)):
            return set()
    local_namespaces = {m.group(1).split('.')[0] for m in re.finditer(r'\bnamespace\s+([\w.]+)', src)}
    external_imports: set[str] = set()
    for im in re.finditer(r'\bimport\s+([A-Za-z_][\w.]*)', src):
        iroot = im.group(1).split('.')[0]
        if iroot not in _BANNED_PREMISE_ROOTS and iroot not in r_roots and iroot not in ('Readings', 'Closure'):
            external_imports.add(iroot)
    # Only set `has_external_open = True` when the closure actually imports an external challenge module
    # AND opens a namespace NOT declared locally (`namespace OAI end OAI; open OAI` defeated — closes F4-H3!).
    has_external_open = False
    if external_imports:
        for om in re.finditer(r'\bopen\s+([^\n;]+)', src):
            toks = [t for t in om.group(1).split() if t and t not in ('scoped', 'in')]
            if any(
                (t.split('.')[0] not in r_roots)
                and (t.split('.')[0] not in _BANNED_PREMISE_ROOTS)
                and (t.split('.')[0] not in local_namespaces)
                and (
                    any(t.split('.')[0] == pfx or t.split('.')[0].startswith(pfx) for pfx in _FROZEN_EXTERNAL_PREFIXES)
                    or t.split('.')[0] in external_imports
                )
                for t in toks
            ):
                has_external_open = True

    # Pass v11 MED-2: Fail closed if ANY declaration in the closure file (including helper theorems!)
    # uses `sorry`/`admit`/`sorryAx` OR declares a local `axiom` / `unsafe` / `opaque` (after comment/string stripping)!
    if re.search(r'\b(?:sorry|admit|sorryAx)\b', src):
        return set()
    if re.search(
        r'(?:^|[\s;])(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*axiom\b',
        src,
        flags=re.M,
    ):
        return set()
    if re.search(
        r'(?:^|[\s;])(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:unsafe|opaque)\b',
        src,
        flags=re.M,
    ):
        return set()

    used: set[str] = set()
    # Split into declaration chunks starting with theorem/lemma (unanchored — defeats `open Nat theorem ...`!)
    decl_starts = list(
        re.finditer(
            r'(?:^|[\s;])(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z_][\w.\']*)',
            src,
            flags=re.M,
        )
    )
    for idx, dm in enumerate(decl_starts):
        start = dm.end()
        end = decl_starts[idx + 1].start() if idx + 1 < len(decl_starts) else len(src)
        chunk = src[start:end]
        # Find top-level `:=` ending the signature (or `where`)
        sig_end = None
        depth = 0
        for ci in range(len(chunk)):
            ch = chunk[ci]
            if ch in '([{⦃': depth += 1
            elif ch in ')]}⦄': depth = max(0, depth - 1)
            elif depth == 0 and chunk.startswith(':=', ci):
                sig_end = ci
                break
        if sig_end is None:
            continue
        # Pass v10 T2: Reject closure theorems whose proof body invokes `sorry`, `admit`, or `sorryAx`!
        body_raw = chunk[sig_end + 2:]
        next_decl_m = re.search(
            r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*'
            r'(?:theorem|lemma|def|abbrev|inductive|structure|class|instance|axiom|opaque|end|namespace|section)\b',
            body_raw,
            flags=re.M,
        )
        body_cur = body_raw[: next_decl_m.start()] if next_decl_m else body_raw
        if re.search(r'\b(?:sorry|admit|sorryAx)\b', body_cur):
            continue
        sig = re.sub(r'\s+', ' ', chunk[:sig_end]).strip()
        split = _find_top_level_decl_colon(sig)
        if split is None:
            continue
        binder_part, ret_type = split
        st_clean = ret_type.strip()

        if re.search(r'\bFalse\b', sig):
            continue
        if re.search(r'(?:→|->)\s*\(*\s*True\b', st_clean):
            continue
        if re.search(r'\bTrue\s*(?:∨|\\/)', st_clean) or re.search(r'(?:∨|\\/)\s*True\b', st_clean):
            continue

        binder_types, suspicious_imp = _extract_explicit_binder_types(binder_part, local_prop_decls)
        if suspicious_imp:
            continue

        # Case 1: Equivalence `P ↔ R` — require one side external frozen claim AND the other an atomic reading claim (closes H-04!)
        iff_sides = _split_top_level(st_clean, ('↔', '<->'))
        if len(iff_sides) == 2:
            lhs = _strip_outer_parens(iff_sides[0])
            rhs = _strip_outer_parens(iff_sides[1])
            if lhs == rhs:
                continue
            lhs_ext = _is_valid_external_premise(lhs, r_roots, r_names, has_external_open, local_decls, external_imports)
            rhs_ext = _is_valid_external_premise(rhs, r_roots, r_names, has_external_open, local_decls, external_imports)
            lhs_rd = _is_atomic_reading_ref(lhs, r_roots, r_names)
            rhs_rd = _is_atomic_reading_ref(rhs, r_roots, r_names)
            if not ((lhs_ext and rhs_rd) or (rhs_ext and lhs_rd)):
                continue
            if binder_types and not all(_is_valid_external_premise(bt, r_roots, r_names, has_external_open, local_decls, external_imports) for bt in binder_types):
                continue
            used |= _extract_refs(rhs if lhs_ext else lhs)
            continue

        # Case 2: Arrow chain `P₁ → ... → R` OR binder-premise `(H : P) : R`
        arrow_parts = _split_top_level(st_clean, ('→', '->'))
        if len(arrow_parts) >= 2:
            premises = binder_types + arrow_parts[:-1]
            rhs = _strip_outer_parens(arrow_parts[-1])
        else:
            premises = binder_types
            rhs = _strip_outer_parens(st_clean)

        if not premises:
            continue
        if rhs in [_strip_outer_parens(p) for p in premises]:
            continue  # reject tautological `R → R`
        # Require `rhs` to be an atomic reading claim (rejects `Frozen.a → (R ↔ R)` & disjunctive padding — closes NEW-H2!)
        if not _is_atomic_reading_ref(rhs, r_roots, r_names):
            continue
        if not all(_is_valid_external_premise(p, r_roots, r_names, has_external_open, local_decls, external_imports) for p in premises):
            continue
        used |= _extract_refs(rhs)
    return used


def _has_forbidden_trust_escape(src: str) -> bool:
    """Return True iff comment/string-stripped Lean source contains `sorry`/`admit`/`sorryAx`,
    a local `axiom`, `unsafe`, or `opaque` declaration (Pass v11 MED-2 + Pass v12 M3)."""
    if re.search(r'\b(?:sorry|admit|sorryAx)\b', src):
        return True
    if re.search(
        r'(?:^|[\s;])(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*axiom\b',
        src,
        flags=re.M,
    ):
        return True
    if re.search(
        r'(?:^|[\s;])(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:unsafe|opaque)\b',
        src,
        flags=re.M,
    ):
        return True
    return False


_STD_IMPORT_ROOTS = frozenset({
    'Init', 'Std', 'Lean', 'Lake', 'Mathlib', 'Batteries', 'Aesop', 'Qq', 'ProofWidgets', 'Plausible', 'Checked',
})


def _imported_local_files_have_escape(
    closure_path: str,
    *,
    reading_path: str | None = None,
) -> bool:
    """Pass v12 M3: Recursively resolve local `import <Mod>` helper `.lean` files imported by a closure
    file and fail closed if ANY imported local helper contains `sorry`/`admit`/`sorryAx`, `axiom`, `unsafe`, or `opaque`!"""
    clos_p = Path(closure_path).resolve()
    read_p = Path(reading_path).resolve() if reading_path else None
    search_roots: list[Path] = []
    for cand in (clos_p.parent, read_p.parent if read_p else None, Path.cwd().resolve()):
        if cand is not None and cand not in search_roots:
            search_roots.append(cand)
    visited: set[Path] = {clos_p}
    if read_p is not None:
        visited.add(read_p)
    queue: list[Path] = [clos_p]
    scanned = 0
    while queue and scanned < 128:
        cur = queue.pop(0)
        scanned += 1
        try:
            raw = cur.read_text(encoding='utf-8')
        except OSError:
            continue
        variants = strip_lean_comments_variants(raw)
        if cur != clos_p:
            if any(_has_forbidden_trust_escape(vs) for vs in variants):
                return True
        mods_found: set[str] = set()
        for vs in variants:
            for ln in vs.splitlines():
                m = re.match(r'^\s*(?:public\s+|meta\s+)*import\s+([A-Za-z_][\w.]*)', ln)
                if m:
                    mods_found.add(m.group(1))
        for mod in mods_found:
            root_mod = mod.split('.', 1)[0]
            if root_mod in _STD_IMPORT_ROOTS:
                continue
            rel_lean = Path(*mod.split('.')).with_suffix('.lean')
            for sr in search_roots:
                cand_f = (sr / rel_lean).resolve()
                if cand_f.is_file() and cand_f not in visited:
                    visited.add(cand_f)
                    queue.append(cand_f)
                    break
    return False


def closure_mentions(
    path: str,
    reading_roots: set[str] | None = None,
    reading_names: set[str] | None = None,
    extra_local_decls: set[str] | None = None,
    reading_path: str | None = None,
) -> set[str]:
    """Return reading claim names validly closed across ALL lexer variants (intersection — closes F6-H1 & Pass v12 M3!)."""
    r_roots = reading_roots or set()
    r_names = reading_names or set()
    extra = extra_local_decls or set()
    if _imported_local_files_have_escape(path, reading_path=reading_path):
        return set()
    raw_src = open(path, encoding='utf-8').read()
    variants = strip_lean_comments_variants(raw_src)
    res: set[str] | None = None
    for v_src in variants:
        v_used = _closure_mentions_src(v_src, r_roots, r_names, extra)
        res = v_used if res is None else (res & v_used)
    return res or set()


def _run_kernel_coverage(reading_mod: str, closure_mods: list[str], trusted_pkg_roots: list[str] | None = None) -> int:
    """Invoke Lean 4.35 kernel verifier `ExternalKernelCheck.lean` (trustLevel := 0) directly!"""
    import hashlib
    import os
    import shutil
    import subprocess
    checker = Path(__file__).resolve().parent / 'ExternalKernelCheck.lean'
    repo_root = Path(__file__).resolve().parents[2]
    native_bin = repo_root / '.tools' / 'external_kernel_check'
    sha_file = repo_root / '.tools' / 'external_kernel_check.src.sha256'
    use_native = (
        native_bin.exists()
        and os.access(native_bin, os.X_OK)
        and sha_file.exists()
        and sha_file.read_text(encoding='utf-8').strip() == hashlib.sha256(checker.read_bytes()).hexdigest()
    )
    extra_p: list[str] = []
    for tpr in (trusted_pkg_roots or []):
        extra_p.extend(['--trusted-pkg-root', tpr])
    if use_native:
        cmd = [str(native_bin)] + extra_p + ['--reading', reading_mod, '--closure'] + closure_mods
    else:
        lean_bin = str(Path.home() / '.elan/bin/lean')
        if not Path(lean_bin).exists():
            lean_bin = shutil.which('lean') or 'lean'
        cmd = [lean_bin, '--run', str(checker)] + extra_p + ['--reading', reading_mod, '--closure'] + closure_mods
    env_k = dict(os.environ)
    elan_bin = str(Path.home() / '.elan' / 'bin')
    if elan_bin not in env_k.get('PATH', '').split(':'):
        env_k['PATH'] = f"{elan_bin}:{env_k.get('PATH', '')}" if env_k.get('PATH') else elan_bin
    tc_file = repo_root / 'lean-toolchain'
    if tc_file.exists() and not env_k.get('ELAN_TOOLCHAIN'):
        env_k['ELAN_TOOLCHAIN'] = tc_file.read_text(encoding='utf-8').strip()
    r = subprocess.run(cmd, env=env_k, capture_output=True, text=True)
    if r.stdout.strip():
        print(r.stdout.strip())
    if r.stderr.strip():
        print(r.stderr.strip(), file=sys.stderr)
    return int(r.returncode)


def main():
    if len(sys.argv) >= 4 and sys.argv[1] == '--kernel':
        rest_k = list(sys.argv[2:])
        tprs: list[str] = []
        pos_k: list[str] = []
        ik = 0
        while ik < len(rest_k):
            if rest_k[ik] == '--trusted-pkg-root' and ik + 1 < len(rest_k):
                tprs.append(rest_k[ik + 1])
                ik += 2
            else:
                pos_k.append(rest_k[ik])
                ik += 1
        sys.exit(_run_kernel_coverage(pos_k[0], pos_k[1:], trusted_pkg_roots=tprs))
    reading, closures = sys.argv[1], sys.argv[2:]
    names, r_roots = reading_info(reading)
    r_names = set(names)
    all_local_decls: set[str] = set()
    for c in closures:
        raw_c = open(c, encoding='utf-8').read()
        for v_c in strip_lean_comments_variants(raw_c):
            all_local_decls |= _collect_local_decls(v_c)
    used = set()
    for c in closures:
        used |= closure_mentions(
            c,
            reading_roots=r_roots,
            reading_names=r_names,
            extra_local_decls=all_local_decls,
            reading_path=reading,
        )
    unc = 0
    for n in names:
        hit = any(u == n or u.endswith('.' + n) for u in used) if '.' not in n else (n in used or any(u.endswith('.' + n) for u in used))
        print(f"{'closed   ' if hit else 'UNCOVERED'}  {n}")
        unc += not hit
    print(f'# {len(names) - unc}/{len(names)} reading theorems closed')
    sys.exit(1 if unc else 0)


if __name__ == '__main__':
    main()
