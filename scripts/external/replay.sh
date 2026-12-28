#!/usr/bin/env bash
# External replay of one outside Lean result (standing instruction 11; run 2026-11-26T1529Z).
# General: works on any Lake project whose solution closure needs only Mathlib (and Lean core).
#
# Why: outside libraries are often far too large to build whole (OpenAI's math release: 34 top-level
# areas, ~25M lines, 40+ git dependencies, its own README warns against building it at once). A
# result needs only the import closure of its headline module. This script extracts that closure into
# a minimal Lake project pinned to the outside project's own toolchain and Mathlib revision (Mathlib
# from the prebuilt cache), builds it, and runs the program's judges on it:
#   1. Compare (scripts/external/compare_decls.lean): every declaration of the challenge module must exist
#      in the solution environment with the same kind, universes, type and (for definitions) value;
#      the target theorems' statements are thereby identical; read from the challenge .olean, so only
#      one environment is loaded. Same question as leanprover/comparator, without its sandbox.
#      (Until run 2026-11-26T1529Z this step copied the challenge into `namespace Chal` and proved it by
#      the solution theorem: unsound for `structure`s, which become new types — T1 replay failure,
#      diagnosed in a chat session.)
#   2. Axioms of each target theorem in the solution environment: only propext, Classical.choice,
#      Quot.sound accepted (checked by compare_decls).
#   3. leanchecker: the toolchain kernel replays every declaration of every copied module.
#   4. nanoda (independent type checker, Rust): checks the export of the target theorems and all their
#      dependencies (Mathlib included) when NANODA=1 and the tools are present.
#   5. scan_escapes.py over the closure (advisory).
#
# Usage:
#   scripts/external/replay.sh <outside lean root> <work dir> <solution module> <challenge module> <theorem> [<theorem>...]
# Environment: NANODA=1 to run step 4 (needs cargo); L4E_DIR / NANODA_DIR to reuse built tools.
#   EXTRA="Lib.Mod=path/to/file.lean ..." adds the program's own files (blind readings, closures,
#   definition pins) as modules of the replay project; they are built, their `#print axioms` lines
#   checked and their libraries replayed by leanchecker too. A closure imports the challenge module and
#   the reading by these module names.
# Exit status non-zero on any failed judge. A closure that needs packages other than Mathlib stops at
# step 0 with the list of packages: that is a blocker to record, not a pass.
set -euo pipefail
OLDPWD_SRC=$(pwd); SRC=$(cd "$1" && pwd); WORK=$2; SOL=$3; CHAL=$4; shift 4; THMS=("$@")
# EXTRA tokens of the form @Module name further modules of the OUTSIDE project to copy and build with the
# closure (e.g. a family's second comparator challenge, so one closure can combine two frozen statements:
# target O family O4, run 2026-11-27T0628Z). They are frozen statements, never compared on this line.
OUTSIDE_MODS=""; _EX=""
for e in ${EXTRA:-}; do case "$e" in @*) OUTSIDE_MODS="$OUTSIDE_MODS ${e#@}" ;; *) _EX="$_EX $e" ;; esac; done
EXTRA="${_EX# }"
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
REPLAY_PY="${OPENCLOSE_PYTHON:-python3}"
if [ -x "$HERE/../../.venv/bin/python" ]; then
  REPLAY_PY="$HERE/../../.venv/bin/python"
fi
mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd)
TOOLCHAIN=$("$REPLAY_PY" - "$SRC" "$SRC/lean-toolchain" <<'PYTC'
import os, re, sys
src_real = os.path.realpath(sys.argv[1])
tc_real = os.path.realpath(sys.argv[2])
if not (tc_real == src_real or tc_real.startswith(src_real + os.sep)):
    raise SystemExit(f"SECURITY FAIL: lean-toolchain symlink escapes SRC: {sys.argv[2]!r}")
raw = open(tc_real, encoding="utf-8").readline().rstrip("\r\n")
if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_./:-]{0,127}", raw) or ".." in raw or "--" in raw:
    raise SystemExit(f"SECURITY FAIL: untrusted lean-toolchain rejected: {raw!r}")
print(raw)
PYTC
)
MATHLIB_REV=$("$REPLAY_PY" - "$SRC" "$SRC/lake-manifest.json" <<'PYREV'
import json, os, re, sys
src_real = os.path.realpath(sys.argv[1])
mf_real = os.path.realpath(sys.argv[2])
if not (mf_real == src_real or mf_real.startswith(src_real + os.sep)):
    raise SystemExit(f"SECURITY FAIL: lake-manifest.json symlink escapes SRC: {sys.argv[2]!r}")
m = json.load(open(mf_real, encoding="utf-8"))
hits = [p["rev"] for p in m.get("packages", []) if p.get("name") == "mathlib" and isinstance(p.get("rev"), str)]
if not hits:
    raise SystemExit("SECURITY FAIL: mathlib package rev missing in lake-manifest.json")
rev = hits[0]
if not (re.fullmatch(r"[0-9a-fA-F]{7,64}", rev) or re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/\-]{0,79}", rev)) or ".." in rev:
    raise SystemExit(f"SECURITY FAIL: untrusted mathlib rev rejected: {rev!r}")
print(rev)
PYREV
)
echo "== external replay: $SOL / $CHAL; toolchain $TOOLCHAIN; mathlib $MATHLIB_REV"

# 0. closure and its outside packages
# shellcheck disable=SC2086
"$REPLAY_PY" - "$SRC" "$WORK" "$SOL" "$CHAL" $OUTSIDE_MODS <<'PY'
import os, re, shutil, sys
src, dst, *mods = sys.argv[1:]
src_real = os.path.realpath(src)
dst_real = os.path.realpath(dst)
MOD_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
seen, ext, where = set(), set(), {}
# Modules resolve under the project root and under its lakefile's top-level `srcDir` (strictly confined inside `src`!)
roots = [src_real]
lt = os.path.join(src_real, 'lakefile.toml')
if os.path.exists(lt) or os.path.islink(lt):
    lt_real = os.path.realpath(lt)
    if not (lt_real == src_real or lt_real.startswith(src_real + os.sep)):
        raise SystemExit(f"SECURITY FAIL: lakefile.toml symlink escapes SRC: {lt!r}")
    if os.path.exists(lt_real):
        head = re.split(r'^\[', open(lt_real, encoding='utf-8').read(), maxsplit=1, flags=re.M)[0]
        sd = re.search(r'^srcDir\s*=\s*"([^"]+)"', head, flags=re.M)
        if sd:
            sd_raw = sd.group(1).strip()
            if not sd_raw or os.path.isabs(sd_raw) or '..' in sd_raw.replace('\\', '/').split('/'):
                raise SystemExit(f"SECURITY FAIL: unconfined lakefile.toml srcDir rejected: {sd_raw!r}")
            sd_real = os.path.realpath(os.path.join(src_real, sd_raw))
            if not (sd_real == src_real or sd_real.startswith(src_real + os.sep)):
                raise SystemExit(f"SECURITY FAIL: lakefile.toml srcDir escapes SRC: {sd_raw!r}")
            roots.append(sd_real)
def go(m):
    if m in seen: return
    if not MOD_NAME_RE.fullmatch(m):
        raise SystemExit(f"SECURITY FAIL: invalid/unconfined Lean module name rejected: {m!r}")
    cands = []
    for r in roots:
        cand = os.path.join(r, m.replace('.', '/') + '.lean')
        if os.path.exists(cand):
            cand_real = os.path.realpath(cand)
            if not (cand_real == src_real or cand_real.startswith(src_real + os.sep)):
                raise SystemExit(f"SECURITY FAIL: module path escapes SRC: {m!r}")
            cands.append(cand_real)
    if not cands:
        ext.add(m.split('.')[0]); return
    p = where[m] = cands[0]
    seen.add(m)
    for line in open(p, encoding='utf-8'):
        mm = re.match(r'\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.*)', line)
        if mm:
            body = mm.group(1).split('--', 1)[0]
            for x in body.split():
                if x not in ('all', 'public', 'private', 'meta'):
                    go(x.strip('«»'))
for m in mods: go(m)
bad = sorted(ext - {'Mathlib', 'Lean', 'Init', 'Std', 'Lake', 'Batteries', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'ImportGraph'})  # Mathlib and its own dependencies
# Outside packages other than Mathlib (run 2026-11-27T0628Z, target O: OpenAI's quasi-RH closure imports
# PrimeNumberTheoremAnd and RellichKondrachov): each module root is matched to a package of the outside
# project's own lake-manifest.json (name compared without case, '-', '_', '«»'), and required at the
# manifest's pinned revision, so Lake builds exactly the imported modules from that source. Unmatched
# roots stay a BLOCKER.
import json
norm = lambda x: re.sub(r'[-_«»]', '', x).lower()
PKG_NAME_RE = re.compile(r'^[A-Za-z][A-Za-z0-9_-]{0,127}$')
GIT_URL_RE = re.compile(r'^https://[A-Za-z0-9._~:/?#\[\]@!$&()*+,;=%\-]{1,512}$')
REV_RE = re.compile(r'^(?:[0-9a-fA-F]{7,64}|[A-Za-z0-9][A-Za-z0-9._/\-]{0,79})$')
SUBDIR_RE = re.compile(r'^[A-Za-z0-9._/\-]{1,128}$')
reqs, unmatched = [], []
try:
    pk = json.load(open(os.path.join(src, 'lake-manifest.json'), encoding='utf-8'))['packages']
except Exception:
    pk = []
for root in bad:
    hit = [p for p in pk if norm(p['name']) == norm(root) and p.get('url')]
    if hit:
        p = hit[0]
        p_name = str(p.get('name', '')).strip('«»')
        p_url = str(p.get('url', ''))
        p_rev = str(p.get('rev', ''))
        p_sub = str(p.get('subDir') or '')
        if not PKG_NAME_RE.fullmatch(p_name):
            raise SystemExit(f"SECURITY FAIL: untrusted manifest package name rejected: {p_name!r}")
        if not GIT_URL_RE.fullmatch(p_url) or any(ch in p_url for ch in ('"', "'", "\\", "\n", "\r", "\t")):
            raise SystemExit(f"SECURITY FAIL: untrusted manifest git url rejected for {p_name!r}: {p_url!r}")
        if not REV_RE.fullmatch(p_rev) or '..' in p_rev:
            raise SystemExit(f"SECURITY FAIL: untrusted manifest rev rejected for {p_name!r}: {p_rev!r}")
        if p_sub and (not SUBDIR_RE.fullmatch(p_sub) or p_sub.startswith('/') or '..' in p_sub.split('/')):
            raise SystemExit(f"SECURITY FAIL: untrusted manifest subDir rejected for {p_name!r}: {p_sub!r}")
        reqs.append((p_name, p_url, p_rev, p_sub))
    else:
        unmatched.append(root)
if unmatched:
    print('BLOCKER: closure needs packages not found in the outside manifest:', unmatched); sys.exit(3)
with open(os.path.join(dst, 'extra_requires.json'), 'w', encoding='utf-8') as fh:
    json.dump([{"name": n, "git": u, "rev": r, "subDir": d} for (n, u, r, d) in reqs], fh)
with open(os.path.join(dst, 'extra_requires.txt'), 'w', encoding='utf-8') as fh:
    for r in reqs:
        fh.write('\t'.join(r) + '\n')
if reqs:
    print('outside packages required at their manifest revisions:', [r[0] for r in reqs])
for m in seen:
    rel = m.replace('.', '/') + '.lean'
    dst_file = os.path.realpath(os.path.join(dst_real, rel))
    if not dst_file.startswith(dst_real + os.sep):
        raise SystemExit(f"SECURITY FAIL: destination path escapes WORK: {rel!r}")
    os.makedirs(os.path.dirname(dst_file), exist_ok=True)
    shutil.copy(where[m], dst_file)
libs = sorted({m.split('.')[0] for m in seen})
open(os.path.join(dst, 'closure_modules.txt'), 'w', encoding='utf-8').write('\n'.join(sorted(seen)) + '\n')
open(os.path.join(dst, 'closure_libs.txt'), 'w', encoding='utf-8').write(' '.join(libs) + '\n')
print(f'closure: {len(seen)} modules, libraries {libs}')
PY
cd "$WORK"
echo "$TOOLCHAIN" > lean-toolchain
# Generate the ENTIRE lakefile.toml safely via Python with strict validation, json.dumps string escaping,
# and full-document TOML round-trip verification (zero shell interpolation of untrusted manifest/lakefile strings).
"$REPLAY_PY" - "$SRC" "$WORK" "$MATHLIB_REV" "${EXTRA:-}" > lakefile.toml <<'PY2'
import json, os, re, sys
src, work, mathlib_rev, extra_raw = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
src_real = os.path.realpath(src)
t, l = os.path.join(src_real, 'lakefile.toml'), os.path.join(src_real, 'lakefile.lean')
for _lf_p in (t, l):
    if os.path.exists(_lf_p) or os.path.islink(_lf_p):
        _lf_r = os.path.realpath(_lf_p)
        if not (_lf_r == src_real or _lf_r.startswith(src_real + os.sep)):
            raise SystemExit(f"SECURITY FAIL: lakefile symlink escapes SRC: {_lf_p!r}")
ALLOWED_LEAN_OPT_PREFIXES = (
    "autoImplicit", "relaxedAutoImplicit", "pp.", "maxHeartbeats", "maxRecDepth",
    "synthInstance.", "tactic.", "eqn_compiler.", "backward.", "experimental.module",
)
FORBIDDEN_LEAN_OPT_SUBSTRS = ("debug", "trust", "unsafe", "sorry", "skipkerneltc", "linter")
KEY_RE = re.compile(r'^[A-Za-z][A-Za-z0-9_.]*$')
SAFE_STR_VAL_RE = re.compile(r'^"[^"\r\n\\]*"$')
PKG_NAME_RE = re.compile(r'^[A-Za-z][A-Za-z0-9_-]{0,127}$')
GIT_URL_RE = re.compile(r'^https://[A-Za-z0-9._~:/?#\[\]@!$&()*+,;=%\-]{1,512}$')
REV_RE = re.compile(r'^(?:[0-9a-fA-F]{7,64}|[A-Za-z0-9][A-Za-z0-9._/\-]{0,79})$')
SUBDIR_RE = re.compile(r'^[A-Za-z0-9._/\-]{1,128}$')
LIB_NAME_RE = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')

if not REV_RE.fullmatch(mathlib_rev) or '..' in mathlib_rev:
    raise SystemExit(f"SECURITY FAIL: untrusted mathlib rev rejected: {mathlib_rev!r}")

def _strip_lean_comments(text: str) -> str:
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth:
            if text[i:i+2] == '/-':
                depth += 1; i += 2
            elif text[i:i+2] == '-/':
                depth -= 1; i += 2
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
        elif text[i:i+2] == '/-':
            depth = 1; i += 2
        elif text[i:i+2] == '--':
            j = text.find('\n', i + 2)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == '\\' and j + 1 < n:
                    j += 2; continue
                if text[j] == '"':
                    j += 1; break
                j += 1
            out.append(text[i:j]); i = j
        elif text[i] == '«':
            j = text.find('»', i + 1)
            j = n if j < 0 else j + 1
            out.append(text[i:j]); i = j
        else:
            out.append(text[i]); i += 1
    return ''.join(out)

def _validate_and_format_opt(k_raw: str, v_raw: str) -> str:
    k_clean = k_raw.strip()
    if (k_clean.startswith('"') and k_clean.endswith('"')) or (k_clean.startswith("'") and k_clean.endswith("'")):
        k_clean = k_clean[1:-1]
    if not KEY_RE.fullmatch(k_clean):
        raise SystemExit(f"SECURITY FAIL: invalid leanOption key rejected: {k_raw!r}")
    k_low = k_clean.lower()
    if any(b in k_low for b in FORBIDDEN_LEAN_OPT_SUBSTRS):
        raise SystemExit(f"SECURITY FAIL: forbidden leanOption rejected: {k_clean!r}")
    if not any(k_clean == p or k_clean.startswith(p) for p in ALLOWED_LEAN_OPT_PREFIXES):
        raise SystemExit(f"SECURITY FAIL: unallowlisted leanOption rejected: {k_clean!r}")
    v = v_raw.strip()
    if '\n' in v or '\r' in v:
        raise SystemExit(f"SECURITY FAIL: multiline leanOption value rejected for {k_clean!r}: {v!r}")
    if v in ('true', 'false') or re.fullmatch(r'\d+', v):
        v_ser = v
    elif SAFE_STR_VAL_RE.fullmatch(v):
        v_ser = json.dumps(v[1:-1])
    elif re.fullmatch(r'[A-Za-z0-9_.\-/]+', v):
        v_ser = json.dumps(v)
    else:
        raise SystemExit(f"SECURITY FAIL: unsafe leanOption value rejected for {k_clean!r}: {v!r}")
    return f'{json.dumps(k_clean)} = {v_ser}'

raw_opts = []
emitted_lines = ['name = "externalreplay"', 'defaultTargets = []']
if os.path.exists(t):
    txt = open(t, encoding='utf-8').read()
    m = re.search(r'^\[leanOptions\]\s*\n(.*?)(?=^\[|\Z)', txt, flags=re.M | re.S)
    if m:
        for ln in m.group(1).splitlines():
            s = ln.strip()
            if not s or s.startswith('#'):
                continue
            if '=' not in s:
                raise SystemExit(f"SECURITY FAIL: malformed leanOptions line rejected: {ln!r}")
            k_part, v_part = s.split('=', 1)
            if '#' in v_part and not v_part.strip().startswith('"'):
                v_part = v_part.split('#', 1)[0]
            raw_opts.append((k_part, v_part))
    head = re.split(r'^\[', txt, maxsplit=1, flags=re.M)[0]
    mla = re.search(r'^moreLeanArgs\s*=\s*\[(.*?)\]', head, flags=re.M | re.S)
    if mla:
        body = re.sub(r'#[^\n]*', '', mla.group(1))
        tokens = [tok.strip() for tok in body.split(',') if tok.strip()]
        safe_items = []
        for tok in tokens:
            if not (tok.startswith('"') and tok.endswith('"')) or '\n' in tok or '\r' in tok:
                raise SystemExit(f"SECURITY FAIL: untrusted moreLeanArgs token rejected: {tok!r}")
            arg = tok[1:-1]
            if not re.fullmatch(r'--tstack=\d{4,7}', arg):
                raise SystemExit(f"SECURITY FAIL: untrusted moreLeanArgs rejected: {arg!r}")
            safe_items.append(arg)
        if safe_items:
            emitted_lines.append('moreLeanArgs = [' + ', '.join(json.dumps(a) for a in safe_items) + ']')
elif os.path.exists(l):
    txt = _strip_lean_comments(open(l, encoding='utf-8').read())
    for name, val in re.findall(r'⟨`([\w.]+)\s*,\s*([^⟩]+)⟩', txt):
        raw_opts.append((name, val))

safe_opts = [_validate_and_format_opt(k, v) for k, v in raw_opts]
emitted_lines.append('[leanOptions]')
emitted_lines.extend(safe_opts)

extra_reqs = []
extra_req_json = os.path.join(work, 'extra_requires.json')
if os.path.exists(extra_req_json):
    extra_reqs = json.load(open(extra_req_json, encoding='utf-8'))
for req in extra_reqs:
    n = str(req.get('name', ''))
    u = str(req.get('git', ''))
    r = str(req.get('rev', ''))
    d = str(req.get('subDir') or '')
    if not PKG_NAME_RE.fullmatch(n) or not GIT_URL_RE.fullmatch(u) or not REV_RE.fullmatch(r) or '..' in r:
        raise SystemExit(f"SECURITY FAIL: invalid extra require rejected: {req!r}")
    if d and (not SUBDIR_RE.fullmatch(d) or d.startswith('/') or '..' in d.split('/')):
        raise SystemExit(f"SECURITY FAIL: invalid extra require subDir rejected: {d!r}")
    emitted_lines.append('[[require]]')
    emitted_lines.append(f'name = {json.dumps(n)}')
    emitted_lines.append(f'git = {json.dumps(u)}')
    emitted_lines.append(f'rev = {json.dumps(r)}')
    if d:
        emitted_lines.append(f'subDir = {json.dumps(d)}')

emitted_lines.extend([
    '[[require]]',
    'name = "mathlib"',
    'git = "https://github.com/leanprover-community/mathlib4.git"',
    f'rev = {json.dumps(mathlib_rev)}',
])

libs_seen = []
cl_path = os.path.join(work, 'closure_libs.txt')
if os.path.exists(cl_path):
    for tok in open(cl_path, encoding='utf-8').read().split():
        if tok not in libs_seen:
            libs_seen.append(tok)
for e in extra_raw.split():
    lib = e.split('=', 1)[0].split('.', 1)[0]
    if lib and lib not in libs_seen:
        libs_seen.append(lib)
for lib in libs_seen:
    if not LIB_NAME_RE.fullmatch(lib):
        raise SystemExit(f"SECURITY FAIL: invalid lean_lib name rejected: {lib!r}")
    emitted_lines.append('[[lean_lib]]')
    emitted_lines.append(f'name = {json.dumps(lib)}')

full_toml = '\n'.join(emitted_lines) + '\n'

# Defense-in-depth FULL-DOCUMENT TOML round-trip verification (tomllib/tomli + strict line-level fallback)
for ln in full_toml.splitlines():
    s = ln.strip()
    if s.startswith('[') and s not in ('[leanOptions]', '[[require]]', '[[lean_lib]]'):
        raise SystemExit(f"SECURITY FAIL: unexpected TOML section header detected: {s!r}")

_toml_mod = None
for _mod_name in ('tomllib', 'tomli'):
    try:
        _toml_mod = __import__(_mod_name)
        break
    except ImportError:
        pass
if _toml_mod is not None:
    parsed = _toml_mod.loads(full_toml)
    if set(parsed.keys()) - {'name', 'defaultTargets', 'moreLeanArgs', 'leanOptions', 'require', 'lean_lib'}:
        raise SystemExit(f"SECURITY FAIL: injected top-level TOML keys detected: {sorted(parsed.keys())}")
    for k, v in parsed.get('leanOptions', {}).items():
        if not KEY_RE.fullmatch(k) or any(b in k.lower() for b in FORBIDDEN_LEAN_OPT_SUBSTRS) or not any(k == p or k.startswith(p) for p in ALLOWED_LEAN_OPT_PREFIXES) or isinstance(v, (dict, list)):
            raise SystemExit(f"SECURITY FAIL: invalid parsed leanOption: {k!r}={v!r}")
    for a in parsed.get('moreLeanArgs', []):
        if not isinstance(a, str) or not re.fullmatch(r'--tstack=\d{4,7}', a):
            raise SystemExit(f"SECURITY FAIL: invalid parsed moreLeanArgs: {a!r}")
    parsed_reqs = parsed.get('require', [])
    if len(parsed_reqs) != len(extra_reqs) + 1:
        raise SystemExit(f"SECURITY FAIL: unexpected require count {len(parsed_reqs)} != {len(extra_reqs) + 1}")
    for rq in parsed_reqs:
        if set(rq.keys()) - {'name', 'git', 'rev', 'subDir'} or 'path' in rq:
            raise SystemExit(f"SECURITY FAIL: injected require keys detected: {rq!r}")
        if not GIT_URL_RE.fullmatch(str(rq.get('git', ''))) or not REV_RE.fullmatch(str(rq.get('rev', ''))):
            raise SystemExit(f"SECURITY FAIL: invalid parsed require entry: {rq!r}")
    for lb in parsed.get('lean_lib', []):
        if set(lb.keys()) != {'name'} or not LIB_NAME_RE.fullmatch(str(lb.get('name', ''))):
            raise SystemExit(f"SECURITY FAIL: invalid parsed lean_lib entry: {lb!r}")
sys.stdout.write(full_toml)
PY2
# A failing `lake update` used to end the job with no message (set -e; O-qrh run 45959143968, after the
# outside packages were added): print its log and name the step.
[ -d .lake/packages/mathlib ] || lake update > lake_update.log 2>&1 || {
  tail -60 lake_update.log; echo "FAIL: lake update (outside packages: $(cut -f1 extra_requires.txt 2>/dev/null | tr '\n' ' '))"; exit 1; }
# Outside projects may patch their dependencies after resolution (OpenAI's release: lakefile `post_update`
# applies patches/<package>-lean4341.patch to each git dependency; without them three rellich-kondrachov
# modules fail to elaborate, O-qrh run 45966290931). Apply the same patches, recorded by hash. A patch changes
# only proof sources of a dependency: headline statements are compared with the challenge and axioms printed.
# OpenClose CRITICAL-5 repair: execute ALL untrusted external patch/build/lean/leanchecker steps
# inside the OS zero-network sandbox (`scripts/external/sandbox_exec.py` -> macOS Seatbelt / Linux bwrap).
SANDBOX_PY="${OPENCLOSE_PYTHON:-python3}"
if [ -x "$HERE/../../.venv/bin/python" ]; then
  SANDBOX_PY="$HERE/../../.venv/bin/python"
fi
run_sandboxed_step() {
  "$SANDBOX_PY" "$HERE/sandbox_exec.py" --workdir "$WORK" --ro-dir "$SRC" -- "$@"
}
export -f run_sandboxed_step
export SANDBOX_PY HERE WORK SRC

if [ -s extra_requires.txt ] && [ -d "$SRC/patches" ]; then
  while IFS=$'\t' read -r n _u _r _d; do
    for pf in "$SRC"/patches/"$n"-*.patch; do
      [ -f "$pf" ] || continue
      dir=".lake/packages/$n"
      if run_sandboxed_step git -C "$dir" apply --check --reverse "$pf" 2>/dev/null; then
        echo "outside patch already applied: $(basename "$pf")"
      else
        run_sandboxed_step git -C "$dir" apply "$pf" || { echo "FAIL: outside patch $(basename "$pf") does not apply to $n"; exit 1; }
        echo "outside patch applied: $(basename "$pf") sha256 $(sha256sum "$pf" | cut -c1-16)"
      fi
    done
  done < extra_requires.txt
fi
lake exe cache get > cache.log 2>&1 || true

# leanchecker (step 4), as a function so that it can also run alone on a slice of the closure:
# Each leanchecker invocation re-imports the environment of every module it is given, so batching saves
# little; time is per module (S-egyptian on GitHub: ≈41 s/module; T1 Navier–Stokes ≈6.5 s/module). So
# batches (LC_BATCH, default 2) run LC_JOBS at a time (default: number of cores).
# Memory history: one process over a whole closure was OOM-killed at 4.5 GB in the session sandbox
# (58 modules); a T1 job in batches of 20 lost its runner (run 45890308119, no log). Two guards: every
# leanchecker process raises its own oom_score_adj to 1000, so under memory pressure the kernel kills it
# and not the runner; a batch that fails is replayed again one module per process, one at a time, and only
# a failure there fails the judge (a kernel error fails both ways; a memory kill only the batch).
run_leanchecker() {
  LC_BATCH=${LC_BATCH:-2}
  LC_JOBS=${LC_JOBS:-$(nproc)}
  ALL_MODS="$*"
  LC_TOTAL=$(printf '%s\n' $ALL_MODS | wc -l)
  mkdir -p lc_logs; : > lc_failed_batches.txt; : > lc_done.txt
  lc_batch() {
    local log="lc_logs/$1.log"
    if run_sandboxed_step bash -c 'echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec lake env leanchecker "$@"' _ "$@" > "$log" 2>&1; then :
    else echo "exit $? on batch: $*" >> "$log"; echo "$*" >> lc_failed_batches.txt; fi
    echo "$*" >> lc_done.txt
    echo "leanchecker: $(wc -w < lc_done.txt)/$LC_TOTAL modules; $(free -m 2>/dev/null | awk '/^Mem:/{print "mem used " $3 " MB of " $2}')"
  }
  export -f lc_batch; export LC_TOTAL
  printf '%s\n' $ALL_MODS | xargs -n "$LC_BATCH" -P "$LC_JOBS" bash -c 'lc_batch "$@"' _
  LC_FAIL=0; LC_RETRIED=0
  for m in $(cat lc_failed_batches.txt); do
    LC_RETRIED=$((LC_RETRIED + 1))
    run_sandboxed_step bash -c 'echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec lake env leanchecker "$@"' _ "$m" > "lc_logs/retry_$m.log" 2>&1 || {
      echo "FAIL module: $m (exit $?)"; tail -5 "lc_logs/retry_$m.log"; LC_FAIL=$((LC_FAIL + 1)); }
  done
  cat lc_logs/*.log > leanchecker.log
  [ "$(wc -w < lc_done.txt)" = "$LC_TOTAL" ] || { echo "FAIL: leanchecker ran $(wc -w < lc_done.txt) of $LC_TOTAL modules"; exit 1; }
  [ "$LC_FAIL" = 0 ] || { echo "FAIL: leanchecker ($LC_FAIL modules)"; exit 1; }
  echo "leanchecker: replayed $LC_TOTAL modules, batches of $LC_BATCH, $LC_JOBS at a time ($LC_RETRIED re-run singly after a batch failure): OK"
}

# Shard mode (LC_SHARD=k/n, Alexander 2026-11-26: "shard leanchecker over several GitHub jobs"): rebuild
# (a no-op on the build directory restored from the replay job), then leanchecker on modules number
# k, k+n, k+2n, ... of the closure (plus the program's extra modules), and stop. Compare, axioms and nanoda
# are the replay job's; a shard only adds the second kernel's replay of its slice.
if [ -n "${LC_SHARD:-}" ]; then
  k=${LC_SHARD%/*}; n=${LC_SHARD#*/}
  for e in ${EXTRA:-}; do
    mod=${e%%=*}; file=${e#*=}; rel=${mod//.//}.lean
    mkdir -p "$(dirname "$rel")"; cp "$OLDPWD_SRC/$file" "$rel" 2>/dev/null || cp "$file" "$rel"
  done
  ALL=$(cat closure_modules.txt; for e in ${EXTRA:-}; do echo "${e%%=*}"; done)
  # shellcheck disable=SC2086
  run_sandboxed_step lake build $ALL > build.log 2>&1 || { grep -n -B3 -A15 "error" build.log | grep -v "^.*✔" | head -200; tail -20 build.log; echo "FAIL: build"; exit 1; }
  echo "shard build: $(grep -c 'Built ' build.log || true) modules (re)built, the rest from the restored build"
  SLICE=$(printf '%s\n' $ALL | awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1')
  echo "leanchecker shard $k/$n: $(printf '%s\n' $SLICE | wc -l) of $(printf '%s\n' $ALL | wc -l) modules"
  # shellcheck disable=SC2086
  [ -z "$SLICE" ] || run_leanchecker $SLICE
  echo "== leanchecker shard $k/$n PASSED"
  exit 0
fi

# 1-2. compare challenge declarations with the solution's; axioms & kernel extension audit of `$SOL` (ALL sandboxed zero-network!)
run_sandboxed_step lake build "$SOL" "$CHAL" > build.log 2>&1 || { grep -n -B3 -A15 "error" build.log | grep -v "^.*✔" | head -200; tail -20 build.log; echo "FAIL: build"; exit 1; }
run_sandboxed_step lake env lean --run "$HERE/compare_decls.lean" --trusted-pkg-root "$WORK/.lake/packages" "$CHAL" "$SOL" "${THMS[@]}" > compare.log 2>&1 || {
  grep -v '^  •' compare.log | tail -40; echo "FAIL: compare"; exit 1; }
grep -v '^  •' compare.log
# T2-20261205R2-CRIT-4: Also audit `$SOL` directly via ExternalKernelCheck (`check_axioms.py --kernel-module "$SOL"`), not just `$EXTRA`!
run_sandboxed_step lake env "$SANDBOX_PY" "$HERE/check_axioms.py" --trusted-pkg-root "$WORK/.lake/packages" --kernel-module "$SOL" || {
  echo "FAIL: $SOL kernel axiom/extension audit"; exit 1; }
echo "${THMS[*]}" > target_names.txt
# 2b. the program's own files (readings, closures, pins) — compiled & kernel-verified inside sandbox!
EXTRA_LIBS=""
READING_MOD_ARGS=()
for e in ${EXTRA:-}; do
  mod=${e%%=*}; file=${e#*=}; rel=${mod//.//}.lean
  mkdir -p "$(dirname "$rel")"; cp "$OLDPWD_SRC/$file" "$rel" 2>/dev/null || cp "$file" "$rel"
  EXTRA_LIBS="$EXTRA_LIBS $(echo "$mod" | cut -d. -f1)"
  case "$mod" in
    Readings.*) READING_MOD_ARGS+=(--reading-module "$mod") ;;
  esac
done
for e in ${EXTRA:-}; do
  mod=${e%%=*}
  run_sandboxed_step lake build "$mod" > "build_$mod.log" 2>&1 || { tail -30 "build_$mod.log"; echo "FAIL: build $mod"; exit 1; }
  if ! run_sandboxed_step lake env lean "${mod//.//}.lean" > "check_$mod.log" 2>&1; then
    cat "check_$mod.log"; echo "FAIL: $mod failed Lean check (non-zero exit)"; exit 1
  fi
  if grep -q "error" "check_$mod.log"; then cat "check_$mod.log"; echo "FAIL: $mod has errors"; exit 1; fi
  # blind readings are statements with `sorry` by design: no axiom check; every other extra module
  # (closures, pins) is verified DIRECTLY in Lean's kernel via ExternalKernelCheck.lean + check_axioms.py!
  case "$mod" in
    Readings.*) ;;
    *)
      run_sandboxed_step lake env "$SANDBOX_PY" "$HERE/check_axioms.py" --trusted-pkg-root "$WORK/.lake/packages" --kernel-module "$mod" "${READING_MOD_ARGS[@]}" || { echo "FAIL: $mod kernel axiom/extension audit"; exit 1; }
      "$SANDBOX_PY" "$HERE/check_axioms.py" --lean-file "${mod//.//}.lean" "check_$mod.log" || { echo "FAIL: $mod axioms"; exit 1; }
      ;;
  esac
  grep "depends on axioms" "check_$mod.log" || true
done
EXTRA_LIBS=$(echo "$EXTRA_LIBS" | tr ' ' '\n' | sort -u | tr '\n' ' ')
# 3. nanoda (optional) - runs BEFORE leanchecker so a leanchecker crash (memory, time) can never stop the
#    independent check from reporting (Alexander, 2026-11-26: T1 verdict by morning whatever leanchecker does)
if [ "${NANODA:-0}" = 1 ]; then
  L4E=${L4E_DIR:-$WORK/_lean4export}; NAN=${NANODA_DIR:-$WORK/_nanoda_lib}
  if [ ! -x "$L4E/.lake/build/bin/lean4export" ]; then
    git clone -q https://github.com/leanprover/lean4export.git "$L4E"
    tag=$(echo "$TOOLCHAIN" | sed -E 's/.*:(v[0-9]+\.[0-9]+)\..*/\1.0/')
    (cd "$L4E" && git checkout -q "$tag" && echo "$TOOLCHAIN" > lean-toolchain && lake build > /dev/null)
  fi
  if [ ! -x "$NAN/target/release/nanoda_bin" ]; then
    git clone -q https://github.com/ammkrn/nanoda_lib.git "$NAN"
    (cd "$NAN" && git checkout -q 8de7e0c4ed3052745a7f8725164efd9e76d84c56 && cargo build --release -q)
  fi
  # shellcheck disable=SC2046
  run_sandboxed_step lake env "$L4E/.lake/build/bin/lean4export" "$SOL" -- $(cat target_names.txt) > export.ndjson
  # stack: nanoda's worker threads default to 32 MiB and overflowed on OpenAI's SquareDifference closure
  # (run 2026-11-27T0628Z, job of run 45963613011: "thread 'thread_0' has overflowed its stack"); 1 GiB is
  # address space reserved, not memory used. NANODA_STACK overrides it.
  cat > nanoda.json <<CFG
{ "export_file_path": "export.ndjson", "use_stdin": false, "stack_size_bytes": ${NANODA_STACK:-1073741824},
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "print_success_message": true }
CFG
  run_sandboxed_step "$NAN/target/release/nanoda_bin" nanoda.json > nanoda.log 2>&1 || { tail -20 nanoda.log; echo "FAIL: nanoda"; exit 1; }
  tail -3 nanoda.log; echo "nanoda: OK ($(wc -l < export.ndjson) export lines)"; echo "== RESULT so far: match, axioms and nanoda PASSED (leanchecker follows)"
fi
# 4. leanchecker on every copied module and the program's extra modules (run_leanchecker, defined above)
if [ "${LC_SKIP:-0}" = 1 ]; then
  echo "leanchecker: not run in this job (LC_SKIP=1); the workflow runs it in LC_SHARD jobs over the same build"
else
  run_leanchecker $(cat closure_modules.txt; for e in ${EXTRA:-}; do echo "${e%%=*}"; done)
fi
# 4b. BLOCKING kernel + static coverage of blind readings by closures (CRITICAL-5: exits 1 if ANY reading is uncovered!)
READ_MODS=""; CLOS_MODS=""
READ_FILES=""; CLOS_FILES=""
for e in ${EXTRA:-}; do
  mod=${e%%=*}; rel=${mod//.//}.lean
  case "$mod" in
    Readings.*) READ_FILES="$READ_FILES $rel"; READ_MODS="$READ_MODS $mod" ;;
    Closure.*)  CLOS_FILES="$CLOS_FILES $rel"; CLOS_MODS="$CLOS_MODS $mod" ;;
  esac
done
COV="COMPLETE"
[ -n "$READ_FILES" ] || COV="NONE (no blind reading supplied)"
for rm in $READ_MODS; do
  # shellcheck disable=SC2086
  run_sandboxed_step lake env "$SANDBOX_PY" "$HERE/coverage.py" --kernel --trusted-pkg-root "$WORK/.lake/packages" "$rm" $CLOS_MODS || { echo "FAIL: kernel coverage of $rm by Closure.* is INCOMPLETE"; exit 1; }
done
for r in $READ_FILES; do
  # shellcheck disable=SC2086
  "$SANDBOX_PY" "$HERE/coverage.py" "$r" $CLOS_FILES || { echo "FAIL: coverage of $r has UNCOVERED theorems (see above)"; exit 1; }
done
# 5. advisory scan
"$SANDBOX_PY" "$HERE/scan_escapes.py" "$WORK" "$SOL" | tail -2
echo "== external replay PASSED: $SOL proves $CHAL (${THMS[*]})"
echo "== coverage of the blind readings by Closure.* modules: $COV (blocking kernel + static check passed)"
