#!/usr/bin/env python3
"""Check `#print axioms` output against the standard three axioms (Phase 2B repaired).

- Fails immediately if `declaration uses 'sorry'` or `sorryAx`, `Lean.ofReduceBool`,
  `Lean.ofReduceNat`, or `Lean.trustCompiler` appears anywhere in the log OR if `sorry`/`admit`
  appears in non-comment Lean source when `--lean-file` is passed.
- When `--lean-file` is passed:
  - Scans `theorem`, `lemma`, `def`, `abbrev`, `instance` after nesting-safe comment/string/
    char-literal/raw-string/guillemet stripping.
  - If the file contains closure bridge theorems (referencing `type_of%`), requires `#print axioms`
    on EVERY closure bridge theorem (helper lemmas/defs are checked transitively by Lean's kernel
    via `#print axioms` on the bridge theorems, avoiding false failures on real Plumb `runs/` closures!).
  - Otherwise (non-closure standalone Lean proof files), requires `#print axioms` on EVERY
    non-private `theorem`/`lemma` (or every declaration if `--require-all-decls` is passed).
"""
import argparse
import os
import re
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))
from plumb_engine.lean_lexer import (
    strip_lean_comments_and_strings as _strip_comments,
    strip_lean_comments_and_strings_variants as _strip_comments_variants,
)

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN_LOG_MARKERS = ('sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat', 'Lean.trustCompiler')


def _scan_lean_src(src: str, require_all_decls: bool = False) -> tuple[list[str], bool]:
    """Scan a single stripped source variant and return `(required_audited_names, has_forbidden)`."""
    has_sorry = bool(re.search(
        r'\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat|trustCompiler)\b'
        r'|(?:@\[|\battribute\s+\[)[^\]]*\b(?:implemented_by|csimp|extern|init|builtin_init|app_unexpander|delab)\b'
        r'|\b(?:unsafe|partial|opaque)\b',
        src,
    ))
    # Unanchored custom-axiom detection defeats `open Nat axiom evil : False` and Greek `axiom α : False` (closes NEW-H3!)
    has_custom_axiom = bool(re.search(r'\baxiom\s+([^\s:({\[\]]+)', src))

    # Token-wise unanchored scanner tracking `namespace`/`end`, `#print axioms`, and all declarations
    # (including unnamed `instance : ...` — closes NEW-H3 & Pass v30 V29-S9-HIGH-1!)
    cmd_rx = re.compile(
        r'(#print\s+axioms\s+[A-Za-z_][\w.\']*)'
        r'|\b(namespace)\s+([\w.]+)'
        r'|\b(end)\s+([\w.]+)'
        r'|((?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*)(theorem|lemma|def|abbrev|instance)\s+(?:([A-Za-z_][\w.\']*)|(?=\[|\(|\{|⦃|:|where\b))'
    )
    matches = list(cmd_rx.finditer(src))
    decls: list[dict] = []
    ns: list[str] = []
    explicit_prints: list[str] = []
    for idx_m, m in enumerate(matches):
        next_start = matches[idx_m + 1].start() if idx_m + 1 < len(matches) else len(src)
        if m.group(1):
            nm = m.group(1).split()[-1]
            explicit_prints.append('.'.join(ns + [nm]) if (ns and '.' not in nm) else nm)
            continue
        if m.group(2):
            ns.append(m.group(3))
            continue
        if m.group(4):
            if ns and ns[-1] == m.group(5):
                ns.pop()
            continue
        mods, kind, name = m.group(6) or '', m.group(7), m.group(8)
        if not name:
            if kind != 'instance':
                continue
            name = f'__unnamed_instance_{m.start()}'
        cur_ns = '.'.join(ns)
        full = '.'.join(ns + [name]) if '.' not in name else name
        decls.append({
            'name': full,
            'ns': cur_ns,
            'short': name,
            'kind': kind,
            'is_private': 'private' in mods.split(),
            'body': src[m.start():next_start],
        })

    if require_all_decls:
        return [d['name'] for d in decls], (has_sorry or has_custom_axiom)

    def _split_sig(body: str) -> tuple[str, str, str]:
        body_flat = re.sub(r'\s+', ' ', body)
        sig = body_flat.split(':=', 1)[0]
        rhs = body_flat.split(':=', 1)[1].strip() if ':=' in body_flat else ''
        depth = 0
        colon_pos = -1
        for ci, ch in enumerate(sig):
            if ch in '([{':
                depth += 1
            elif ch in ')]}':
                depth = max(0, depth - 1)
            elif ch == ':' and depth == 0:
                colon_pos = ci
                break
        if colon_pos < 0:
            return '', '', rhs
        return sig[:colon_pos], sig[colon_pos + 1:].strip(), rhs

    # 1. Identify explicit `type_of%` closure bridges (ALWAYS required in `#print axioms`)
    typeof_bridges: list[str] = []
    for d in decls:
        if d['kind'] not in ('theorem', 'lemma'):
            continue
        binders, ret, _ = _split_sig(d['body'])
        if not ret:
            continue
        has_premise = ('→' in ret or '->' in ret or '↔' in ret or '<->' in ret or '(' in binders)
        targets_reading = bool(re.search(r'\bReader[A-Za-z0-9_]*\.|\breading_[A-Za-z0-9_]+', ret))
        if has_premise and 'type_of%' in ret and (ret.count('type_of%') >= 2 or targets_reading):
            typeof_bridges.append(d['name'])

    # 2. Propagate helper reachability ONLY from audited closure bridges, strictly within compatible
    #    namespaces (preventing `Evil.h` binder-name collisions! — closes NEW-H3) and never through
    #    dead-branch tactics (`first |`, `<|>`, `try`, `orelse`).
    by_name = {d['name']: d for d in decls}
    by_short: dict[str, list[str]] = {}
    for d in decls:
        by_short.setdefault(d['short'], []).append(d['name'])
    ep_set = set(explicit_prints)
    audited_roots = {n for n in typeof_bridges if n in ep_set}
    for n in ep_set:
        d = by_name.get(n)
        if d is None or d['kind'] not in ('theorem', 'lemma'):
            continue
        binders, ret, _ = _split_sig(d['body'])
        if not ret:
            continue
        has_premise = ('→' in ret or '->' in ret or '↔' in ret or '<->' in ret or '(' in binders)
        targets_reading = bool(re.search(r'\bReader[A-Za-z0-9_]*\.|\breading_[A-Za-z0-9_]+', ret))
        if has_premise and targets_reading:
            audited_roots.add(n)

    def _ns_visible(cur_ns: str, cand_ns: str) -> bool:
        """True iff `cand_ns` is visible unqualified from `cur_ns` (same or enclosing prefix namespace)."""
        if cand_ns == cur_ns:
            return True
        if not cand_ns:
            return True
        return cur_ns.startswith(cand_ns + '.')

    def _local_binders(binders_str: str, raw_rhs: str) -> set[str]:
        bnds: set[str] = set()
        # Extract typed binder names from BOTH signature binders AND proof body (`fun (h : T) => ...` — closes F5-M3!)
        for src_part in (binders_str, raw_rhs):
            for bm in re.finditer(r'[\(\{\[⦃]\s*([A-Za-z_][\w\s\']*?)\s*:', src_part):
                bnds.update(bm.group(1).split())
        # Extract ALL multi-identifier binders from line-preserved raw_rhs (never across newlines! — closes F4-H4 & F5-M3)
        for bm in re.finditer(r'\b(?:intro|rintro)\s+([^\n;|:=>,]+)', raw_rhs):
            for tok in re.findall(r'[A-Za-z_][\w\']*', bm.group(1)):
                bnds.add(tok)
        for bm in re.finditer(r'\bfun\s+([^\n;]+?)\s*=>', raw_rhs):
            hdr = bm.group(1)
            # Strip type annotations inside `(...)`/`{...}`/`[...]`/`⦃...⦄` so untyped params alongside typed params are captured
            for pm in re.finditer(r'[\(\{\[⦃]\s*([A-Za-z_][\w\s\']*?)\s*:', hdr):
                bnds.update(pm.group(1).split())
            untyped = re.sub(r'[\(\{\[⦃][^)\}\]⦄]*[\)\}\]⦄]', ' ', hdr)
            for tok in re.findall(r'[A-Za-z_][\w\']*', untyped):
                bnds.add(tok)
        for bm in re.finditer(r'\b(?:let|have)\s+([A-Za-z_][\w\']*)', raw_rhs):
            bnds.add(bm.group(1))
        for bm in re.finditer(r'\bobtain\s+⟨([^⟩\n]+)⟩', raw_rhs):
            for tok in re.findall(r'[A-Za-z_][\w\']*', bm.group(1)):
                bnds.add(tok)
        return bnds

    reached: set[str] = set(audited_roots)
    queue = list(audited_roots)
    while queue:
        cur = queue.pop()
        cur_d = by_name[cur]
        cur_binders, cur_ret, rhs = _split_sig(cur_d['body'])
        raw_rhs = cur_d['body'].split(':=', 1)[1] if ':=' in cur_d['body'] else ''
        if re.search(r'\bfirst\s*\||<\|>|\btry\s+|\borelse\b', rhs):
            continue
        bound_names = _local_binders(cur_binders, raw_rhs)
        scan_refs_txt = f"{cur_binders} {cur_ret} {rhs}" if (cur_binders or cur_ret) else rhs
        for tok in set(re.findall(r'[A-Za-z_][\w.\']*', scan_refs_txt)):
            cands: list[str] = []
            # Resolve dot-projection suffixes (`two_le_encard.mp`, `integrable_gdens.2`) cleanly alongside full names
            tok_parts = tok.split('.')
            tok_prefixes = ['.'.join(tok_parts[:k]) for k in range(len(tok_parts), 0, -1)]
            for tp in tok_prefixes:
                if tp in by_name and tp not in bound_names:
                    cands.append(tp)
                if '.' not in tp and tp not in bound_names:
                    for c in by_short.get(tp, []):
                        if _ns_visible(cur_d['ns'], by_name[c]['ns']):
                            cands.append(c)
            for cand in cands:
                if cand not in reached:
                    reached.add(cand)
                    queue.append(cand)

    # 3. Require `#print axioms` on ANY unreached reading-targeting theorem/lemma (INCLUDING `private`! — closes F4-H4),
    #    excluding only definitional `:= rfl` / `Iff.rfl` helpers, pure thin instantiations of audited bridges
    #    whose arguments are strictly the bridge's own `type_of%` frozen premise symbols (no tactics, no unaudited
    #    local decls, no arbitrary `ImportedMod.evil_ax`), and pure non-reading def equalities.
    all_local_decl_names = set(by_name.keys())
    # Collect all frozen `type_of% @<name>` identifiers referenced in audited bridges or local abbrevs they use
    frozen_premise_refs: set[str] = set()
    for rname in reached:
        bd = by_name.get(rname)
        if bd is None:
            continue
        for tm in re.finditer(r'type_of%\s*@?([A-Za-z_][\w.\']*)', bd['body']):
            ref = tm.group(1).rstrip('.')
            if not re.match(r'^Reader[A-Za-z0-9_]*\.|^reading_', ref):
                frozen_premise_refs.add(ref)
                frozen_premise_refs.add(ref.rsplit('.', 1)[-1])
    any_reading_decl = bool(typeof_bridges) or any(
        bool(re.search(r'\bReader[A-Za-z0-9_]*\.|\breading_[A-Za-z0-9_]+', _split_sig(d['body'])[1] or ''))
        for d in decls
    )
    def _strip_parens_top(s_p: str) -> str:
        s_p = s_p.strip()
        while s_p.startswith('(') and s_p.endswith(')'):
            d_p = 0
            wraps = True
            for i_p, ch_p in enumerate(s_p):
                if ch_p == '(':
                    d_p += 1
                elif ch_p == ')':
                    d_p -= 1
                    if d_p == 0 and i_p < len(s_p) - 1:
                        wraps = False
                        break
            if wraps and d_p == 0:
                s_p = s_p[1:-1].strip()
            else:
                break
        return s_p

    def _final_codomain(ret_s: str) -> str:
        """Strip outer parens, leading `∀`/`forall` quantifiers, and top-level arrows `→`/`->` to obtain the true codomain."""
        cur_r = _strip_parens_top(ret_s)
        for _ in range(16):
            cur_r = _strip_parens_top(cur_r)
            # Strip leading `∀ ... ,` / `forall ... ,` at top level
            if re.match(r'^(?:∀|forall)\b', cur_r):
                d_q = 0
                c_idx = -1
                for i_q, ch_q in enumerate(cur_r):
                    if ch_q in '([{⦃':
                        d_q += 1
                    elif ch_q in ')]}⦄':
                        d_q = max(0, d_q - 1)
                    elif ch_q == ',' and d_q == 0:
                        c_idx = i_q
                        break
                if c_idx >= 0:
                    cur_r = cur_r[c_idx + 1:].strip()
                    continue
            # Split at top-level `→` or `->` and take the RHS
            d_a = 0
            arr_pos = -1
            arr_len = 0
            i_a = 0
            while i_a < len(cur_r):
                ch_a = cur_r[i_a]
                if ch_a in '([{⦃':
                    d_a += 1
                elif ch_a in ')]}⦄':
                    d_a = max(0, d_a - 1)
                elif d_a == 0:
                    if cur_r.startswith('→', i_a):
                        arr_pos, arr_len = i_a, 1
                        break
                    if cur_r.startswith('->', i_a):
                        arr_pos, arr_len = i_a, 2
                        break
                i_a += 1
            if arr_pos >= 0:
                cur_r = cur_r[arr_pos + arr_len:].strip()
                continue
            break
        return _strip_parens_top(cur_r)

    def _codomain_is_unsound_prop(cod: str) -> bool:
        if cod in ('False', 'Empty', 'PEmpty') or re.fullmatch(r'¬\s*True|Not\s+True', cod):
            return True
        if re.search(r'\b(?:False|Empty|PEmpty)\b', cod):
            return True
        m_eq_lit = re.fullmatch(r'(\d+)\s*=\s*(\d+)', cod)
        if m_eq_lit and int(m_eq_lit.group(1)) != int(m_eq_lit.group(2)):
            return True
        # Catch simple arithmetic absurdities (`2 + 2 = 5`, `0 < 0`, `1 ≤ 0`)
        m_arith_eq = re.fullmatch(r'(\d+)\s*\+\s*(\d+)\s*=\s*(\d+)', cod)
        if m_arith_eq and int(m_arith_eq.group(1)) + int(m_arith_eq.group(2)) != int(m_arith_eq.group(3)):
            return True
        m_lt_lit = re.fullmatch(r'(\d+)\s*<\s*(\d+)', cod)
        if m_lt_lit and int(m_lt_lit.group(1)) >= int(m_lt_lit.group(2)):
            return True
        m_le_lit = re.fullmatch(r'(\d+)\s*(?:<=|≤)\s*(\d+)', cod)
        if m_le_lit and int(m_le_lit.group(1)) > int(m_le_lit.group(2)):
            return True
        return False

    extra_bridges: list[str] = []
    _PROP_RET_RE = re.compile(
        r'\b(?:False|True|Empty|PEmpty|And|Or|Not|Iff|Exists|Nonempty|Prop|Reader[A-Za-z0-9_]*\.|reading_[A-Za-z0-9_]+)\b|[=≠<>≤≥→↔∀∃¬]'
    )
    _PLAIN_DATA_HEAD_RE = re.compile(
        r'^(?:Nat|Int|Bool|String|Float|List|Array|Option|Unit|PUnit|Char|Fin|BitVec|UInt\d+|Int\d+|Real|Rat|Complex|ℝ|ℚ|ℤ|ℕ|ℂ|Set|Finset|Multiset|Matrix|Measure|Prop|Type|Sort)\b'
    )
    for d in decls:
        is_thm_kind = d['kind'] in ('theorem', 'lemma')
        is_def_kind = d['kind'] in ('def', 'abbrev', 'instance')
        if not (is_thm_kind or is_def_kind):
            continue
        if d['name'] in typeof_bridges or d['name'] in reached:
            continue
        binders, ret, rhs = _split_sig(d['body'])
        if not ret:
            # Pass v30 V29-S9-HIGH-1: Unannotated `def evil := ext_bad` (no `: Type`) must be audited if RHS is not a plain literal/rfl!
            if is_def_kind and rhs and rhs not in ('rfl', 'Iff.rfl') and not re.fullmatch(r'-?\d+(?:\.\d+)?|true|false|\(\)|\[\]', rhs):
                extra_bridges.append(d['name'])
            continue
        cod = _final_codomain(ret)
        targets_reading = bool(re.search(r'\bReader[A-Za-z0-9_]*\.|\breading_[A-Za-z0-9_]+', ret))
        cod_targets_reading = bool(re.search(r'\bReader[A-Za-z0-9_]*\.|\breading_[A-Za-z0-9_]+', cod))
        # Pass v27 S9-HIGH-3 + Pass v29 S9-HIGH-2 + Pass v30 V29-S9-HIGH-1:
        # Check the ACTUAL codomain (so `∀ (_ : Type), Reader.thm`, `∀ (_ : Nat), False`, `True → False`,
        # `(False)`, `0 = 1`, `2 + 2 = 5`, `0 < 0`, `∀ P : Prop, P`, AND unnamed `instance : Reader.thm := ...` are ALL required!).
        if is_def_kind:
            if rhs in ('rfl', 'Iff.rfl'):
                continue
            cod_is_sort = bool(re.match(r'^(?:Prop|Type|Sort)\b', cod))
            if (cod_targets_reading or targets_reading) and not cod_is_sort:
                extra_bridges.append(d['name'])
                continue
            if _codomain_is_unsound_prop(cod):
                extra_bridges.append(d['name'])
                continue
            # Also catch universal polymorphic Prop proofs like `def evil_all : ∀ P : Prop, P := ...`
            if re.search(r'(?:∀|forall)\s*\(?\s*([A-Za-z_]\w*)\s*:\s*Prop\s*\)?', ret) and cod == re.search(r'(?:∀|forall)\s*\(?\s*([A-Za-z_]\w*)\s*:\s*Prop\s*\)?', ret).group(1):
                extra_bridges.append(d['name'])
                continue
            if not any_reading_decl and _PROP_RET_RE.search(cod) and not _PLAIN_DATA_HEAD_RE.match(cod):
                extra_bridges.append(d['name'])
            continue
        if not targets_reading:
            if any_reading_decl:
                if _codomain_is_unsound_prop(cod):
                    extra_bridges.append(d['name'])
                continue
            elif rhs not in ('rfl', 'Iff.rfl'):
                extra_bridges.append(d['name'])
            continue
        if rhs in ('rfl', 'Iff.rfl'):
            continue
        has_premise = ('→' in ret or '->' in ret or '↔' in ret or '<->' in ret or '(' in binders)
        head_tok = re.match(r'^([A-Za-z_][\w.\']*)', rhs)
        if not has_premise and head_tok and not d['is_private']:
            ht = head_tok.group(1)
            ht_audited = ht in audited_roots or any(
                c in audited_roots and _ns_visible(d['ns'], by_name[c]['ns'])
                for c in by_short.get(ht, [])
            )
            if ht_audited:
                # Reject thin wrapper if RHS has tactics/parens OR any arg outside `reached ∪ frozen_premise_refs` (closes F4-H4!)
                rhs_rest = rhs[head_tok.end():].strip()
                has_tactic_or_complex = bool(re.search(r'\b(?:by|native_decide|sorry|admit|exact|apply|fun)\b|[()]', rhs_rest))
                if not has_tactic_or_complex:
                    # Strip universe level annotations `.{u, v}` before checking argument tokens
                    rhs_clean = re.sub(r'\.\{[^}]*\}', '', rhs_rest)
                    arg_toks = [t for t in re.findall(r'@?[A-Za-z_][\w.\']*', rhs_clean)]
                    args_clean = bool(arg_toks)
                    for raw_at in arg_toks:
                        at = raw_at.lstrip('@')
                        if at in all_local_decl_names and at not in reached:
                            args_clean = False; break
                        if any(c not in reached and _ns_visible(d['ns'], by_name[c]['ns']) for c in by_short.get(at, [])):
                            args_clean = False; break
                        if at not in reached and at not in frozen_premise_refs:
                            args_clean = False; break
                    if args_clean:
                        continue
        if '=' in ret and '→' not in ret and '->' not in ret and '↔' not in ret and '<->' not in ret and not re.search(r'\breading', ret, re.I):
            continue
        extra_bridges.append(d['name'])

    bridges = list(dict.fromkeys(typeof_bridges + extra_bridges))
    if explicit_prints or bridges:
        req = list(dict.fromkeys(explicit_prints + bridges))
        return req, (has_sorry or has_custom_axiom)

    # General theorem files (no `#print axioms` in source & no closure bridges): require EVERY non-private theorem/lemma
    thms = [d['name'] for d in decls if d['kind'] in ('theorem', 'lemma') and not d['is_private']]
    return thms, (has_sorry or has_custom_axiom)


def _lean_tool_env(repo_root: Path) -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(Path.home() / '.elan' / 'bin')
    path_parts = [p for p in env.get('PATH', '').split(':') if p]
    if elan_bin not in path_parts:
        env['PATH'] = f"{elan_bin}:{env.get('PATH', '')}" if env.get('PATH') else elan_bin
    tc_file = repo_root / 'lean-toolchain'
    if tc_file.exists() and not env.get('ELAN_TOOLCHAIN'):
        env['ELAN_TOOLCHAIN'] = tc_file.read_text(encoding='utf-8').strip()
    return env


def _scan_lean_cst(lean_path: str) -> tuple[list[str], bool]:
    """Parse `lean_path` with real Lean 4.35 CST (`PlumbCstGate`) in read-only `--check-axioms-mode`
    so lexer phase-inversion tricks like `Foo.s! "{"` can NEVER hide `axiom`, `sorry`, or `by_elab` (closes T2-CRIT-2, T2-MIN-4 & R2-CRIT-2!)."""
    import json
    import shutil
    import subprocess
    repo_root = Path(__file__).resolve().parents[2]
    cst_bin = repo_root / '.tools' / 'plumb_cst_gate'
    cst_src = repo_root / 'lean_v2' / 'PlumbCstGate.lean'
    if cst_bin.exists() and os.access(cst_bin, os.X_OK):
        cmd = [str(cst_bin), '--check-axioms-mode', str(Path(lean_path).resolve())]
    elif cst_src.exists():
        lean_bin = str(Path.home() / '.elan/bin/lean')
        if not Path(lean_bin).exists():
            lean_bin = shutil.which('lean') or 'lean'
        cmd = [lean_bin, '--run', str(cst_src), '--check-axioms-mode', str(Path(lean_path).resolve())]
    else:
        return [], True
    try:
        r = subprocess.run(cmd, cwd=str(repo_root), env=_lean_tool_env(repo_root), capture_output=True, text=True, timeout=60)
        lines = [ln for ln in r.stdout.splitlines() if ln.strip()]
        if r.returncode != 0 or not lines:
            return [], True
        data = json.loads(lines[-1])
        f0 = (data.get('files') or [{}])[0]
        req = list(dict.fromkeys((f0.get('explicit_print_axioms') or []) + (f0.get('declared_theorems') or [])))
        hard_parse_err = any(
            any(k in str(pe).lower() for k in ('unterminated', 'end of input', 'unexpected end', 'unclosed'))
            for pe in (f0.get('parse_errors') or [])
        )
        forb = bool(
            f0.get('has_sorry')
            or f0.get('has_custom_axiom')
            or f0.get('sorry_violations')
            or f0.get('meta_violations')
            or hard_parse_err
        )
        return req, forb
    except Exception:
        return [], True


def _scan_lean_file(lean_path: str, require_all_decls: bool = False) -> tuple[list[str], bool]:
    """Scan BOTH real Lean 4.35 CST (`PlumbCstGate`) AND all hardened lexer variants (`no_interp` + `Init` + `Lean`-meta),
    taking the fail-closed union of required theorems & forbidden flags (closes F6-H1, T2-CRIT-2 & T2-MIN-4!)."""
    raw_src = open(lean_path, encoding='utf-8').read()
    req_all: list[str] = []
    any_forbidden = False
    for v_src in _strip_comments_variants(raw_src):
        r_v, f_v = _scan_lean_src(v_src, require_all_decls=require_all_decls)
        req_all.extend(r_v)
        any_forbidden = any_forbidden or f_v
    cst_req, cst_forb = _scan_lean_cst(lean_path)
    if cst_forb:
        any_forbidden = True
    is_closure_bridge_file = bool(re.search(r'type_of%|\bReader[A-Za-z0-9_]*\.|\breading_[A-Za-z0-9_]+', raw_src))
    if cst_req and (not req_all or not is_closure_bridge_file):
        req_all.extend(cst_req)
    return list(dict.fromkeys(req_all)), any_forbidden


def _run_kernel_axioms(
    modules: list[str],
    reading_modules: list[str] | None = None,
    trusted_pkg_roots: list[str] | None = None,
) -> int:
    """Invoke Lean 4.35 kernel verifier `ExternalKernelCheck.lean --axioms-only` directly (closes CRITICAL-5 & V3-HIGH-4!)."""
    import hashlib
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
    extra_r: list[str] = []
    for rm in (reading_modules or []):
        extra_r.extend(['--reading-module', rm])
    for tpr in (trusted_pkg_roots or []):
        extra_r.extend(['--trusted-pkg-root', tpr])
    if use_native:
        cmd = [str(native_bin), '--axioms-only'] + extra_r + modules
    else:
        lean_bin = str(Path.home() / '.elan/bin/lean')
        if not Path(lean_bin).exists():
            lean_bin = shutil.which('lean') or 'lean'
        cmd = [lean_bin, '--run', str(checker), '--axioms-only'] + extra_r + modules
    r = subprocess.run(cmd, env=_lean_tool_env(repo_root), capture_output=True, text=True)
    if r.stdout.strip():
        print(r.stdout.strip())
    if r.stderr.strip():
        print(r.stderr.strip(), file=sys.stderr)
    return int(r.returncode)


def main():
    ap = argparse.ArgumentParser(description='Verify Lean axioms via kernel `ExternalKernelCheck.lean` or #print axioms log.')
    ap.add_argument('log', nargs='?', help='Path to Lean output log containing #print axioms lines')
    ap.add_argument('--kernel-module', action='append', default=[], help='Verify compiled module(s) directly in Lean 4.35 kernel (trustLevel := 0)')
    ap.add_argument('--reading-module', action='append', default=[], help='Optional blind reading module(s) whose own stub sorryAx is exempted when auditing a closure')
    ap.add_argument('--trusted-pkg-root', action='append', default=[], help='Optional explicit trusted Lake `.lake/packages` root (e.g. $WORK/.lake/packages in replay.sh)')
    ap.add_argument('--lean-file', help='Optional Lean source file whose headline theorems must ALL be audited')
    ap.add_argument('--require-all-decls', action='store_true', help='Require #print axioms on every def/abbrev/instance too')
    ap.add_argument('--expected', action='append', default=[], help='Explicit theorem name required in #print axioms')
    args = ap.parse_args()

    if args.kernel_module:
        sys.exit(_run_kernel_axioms(args.kernel_module, reading_modules=args.reading_module, trusted_pkg_roots=args.trusted_pkg_root))
    if not args.log:
        ap.error('either `log` or `--kernel-module` is required')

    txt = open(args.log, encoding='utf-8').read()
    bad = []
    if "declaration uses 'sorry'" in txt:
        bad.append("log reports `declaration uses 'sorry'`")
    for mk in FORBIDDEN_LOG_MARKERS:
        if mk in txt:
            bad.append(f'log contains forbidden axiom/compiler marker `{mk}`')

    seen = {}
    for m in re.finditer(r"^'(.+)' depends on axioms: \[([^\]]*)\]", txt, re.M):
        axs = [a.strip() for a in m.group(2).split(',') if a.strip()]
        seen[m.group(1)] = axs
        extra = [a for a in axs if a not in ALLOWED]
        if extra:
            bad.append(f"{m.group(1)}: non-standard axioms {extra}")
    for m in re.finditer(r"^'(.+)' does not depend on any axioms", txt, re.M):
        seen[m.group(1)] = []

    if not seen:
        bad.append('no `#print axioms` lines found in log')

    required = list(args.expected)
    if args.lean_file:
        req_from_file, has_sorry = _scan_lean_file(args.lean_file, require_all_decls=args.require_all_decls)
        if has_sorry:
            bad.append(f'source file `{args.lean_file}` contains non-comment `sorry`/`sorryAx`')
        required.extend(req_from_file)

    for req in required:
        # Exact match required — prevents `namespace Dummy; theorem bridge` shadowing top-level `bridge` (closes H-04!)
        if req not in seen:
            bad.append(f'required theorem `{req}` missing from `#print axioms` output')

    if bad:
        print('FAIL: axiom audit failed:', file=sys.stderr)
        for b in bad:
            print('  -', b, file=sys.stderr)
        sys.exit(1)

    print(f'OK: {len(seen)} audited theorem(s) depend only on {sorted(ALLOWED)}')
    sys.exit(0)


if __name__ == '__main__':
    main()
