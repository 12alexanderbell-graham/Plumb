"""Shared sandbox runners, AST normalizer, and helper utilities for Plumb Engine 3.

Provides the isolated subprocess execution helpers (`_run_internal_sandboxed`,
`_run_untrusted_python`, batch challenge runners), the dead-code-immune Python AST
fingerprinter (`_semantic_python_ast_sha256`), and shared imports used by all five
domain verifiers under `engines/_empirical/`.
"""
from __future__ import annotations

import ast
import concurrent.futures as _cf_eiv
import csv
import hashlib
import json
import math
import os
import random
import re
import shutil
import sys
import tempfile
import zipfile
from dataclasses import replace as _dc_replace
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

if os.environ.get("OPENCLOSE_SBX_INTERNAL") == "1":
    class _LazyNumpy:
        _mod: Any = None
        def __getattr__(self, name: str) -> Any:
            if self._mod is None:
                import numpy as _real_np
                self._mod = _real_np
            return getattr(self._mod, name)
    np: Any = _LazyNumpy()
else:
    import numpy as np

from plumb_engine.errors import (
    ERR_COVERT_NORMATIVE_PREMISE,
    ERR_DATA_LEAKAGE,
    ERR_ETL_GAP,
    ERR_FINITE_BRIDGE_GAP,
    ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
    ERR_FLOAT_AS_EXACT,
    ERR_HASH_MISMATCH,
    ERR_IDEOLOGY_AS_THEOREM,
    ERR_INDETERMINATE_ENCLOSURE,
    ERR_MISSING_ETHICS_APPROVAL,
    ERR_MODALITY_CONFLATION,
    ERR_MODEL_REALITY_CONFLATION,
    ERR_OVERFIT_OR_UNBLINDED_CALIBRATION,
    ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY,
    ERR_PREREG_DEVIATION_DOWNGRADE,
    ERR_PSEUDOREPLICATION,
    ERR_SANDBOX_VIOLATION,
    ERR_SEED_INSTABILITY,
    ERR_SIMULATION_AS_FIELD_ENGINEERING,
    ERR_TARGET_MISMATCH,
    ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS,
    ERR_UNDECLARED_CAUSAL_ASSUMPTION,
    ERR_UNPINNED_CHEMISTRY_MANIFEST,
    ERR_UNPROVENANCED_SPECTRUM,
    ERR_UNREPLICATED_NUMERICS,
    ERR_UNVERIFIED_INSTANCE_ENCODING,
    ERR_WEAK_DESIGN_DIAGNOSTIC,
    VerificationError,
    unique_error_codes,
)

if os.environ.get("OPENCLOSE_SBX_INTERNAL") == "1":
    def sha256_file(path: Path) -> str:  # type: ignore[misc]
        h = hashlib.sha256()
        with path.open("rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        return h.hexdigest()

    def sha256_text(text: str) -> str:  # type: ignore[misc]
        return hashlib.sha256(text.encode("utf-8")).hexdigest()

    ENGINE_SHA = ""
else:
    from plumb_engine.crypto import (
        Ed25519Keypair,
        derive_challenge_seeds,
        ed25519_sign,
        ed25519_verify,
        jcs_canonical_bytes,
        sha256_file,
        sha256_text,
    )
    from plumb_engine.models import verify_and_materialize_artifact
    from plumb_engine.receipts import emit_signed_receipt
    from plumb_engine.sandbox import (
        SandboxConfig,
        SandboxResult,
        make_static_reject_sandbox_result,
        oci_runtime_status,
        run_in_oci_container,
        run_sandboxed,
    )
    from plumb_engine.stage0 import screen_artifact_offline

    ENGINE_SHA = sha256_file(Path(__file__).resolve())

PLUMB_ROOT = Path(__file__).resolve().parents[2]

_VALID_ELEMENTS: Set[str] = {
    "H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne", "Na", "Mg", "Al", "Si", "P", "S", "Cl", "Ar",
    "K", "Ca", "Sc", "Ti", "V", "Cr", "Mn", "Fe", "Co", "Ni", "Cu", "Zn", "Ga", "Ge", "As", "Se", "Br", "Kr",
    "Rb", "Sr", "Y", "Zr", "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "Cd", "In", "Sn", "Sb", "Te", "I", "Xe",
    "Cs", "Ba", "La", "Ce", "Pr", "Nd", "Pm", "Sm", "Eu", "Gd", "Tb", "Dy", "Ho", "Er", "Tm", "Yb", "Lu",
    "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt", "Au", "Hg", "Tl", "Pb", "Bi", "Po", "At", "Rn",
    "Fr", "Ra", "Ac", "Th", "Pa", "U", "Np", "Pu", "Am", "Cm", "Bk", "Cf", "Es", "Fm", "Md", "No", "Lr",
    "D", "T",
}


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _wasserstein_1d(u: np.ndarray, v: np.ndarray) -> float:
    u_s = np.sort(np.asarray(u, dtype=float).ravel())
    v_s = np.sort(np.asarray(v, dtype=float).ravel())
    all_vals = np.concatenate((u_s, v_s))
    all_vals.sort(kind="mergesort")
    deltas = np.diff(all_vals)
    u_cdf = np.searchsorted(u_s, all_vals[:-1], side="right") / float(u_s.size)
    v_cdf = np.searchsorted(v_s, all_vals[:-1], side="right") / float(v_s.size)
    return float(np.sum(np.abs(u_cdf - v_cdf) * deltas))


def _is_pure_dead_rhs(node: ast.AST) -> bool:
    """True iff RHS has zero side effects (constants, pure literals/containers, basic ops on pure nodes)."""
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, ast.Name):
        return True
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        return all(_is_pure_dead_rhs(e) for e in node.elts)
    if isinstance(node, ast.Dict):
        return all((k is None or _is_pure_dead_rhs(k)) and _is_pure_dead_rhs(v) for k, v in zip(node.keys, node.values))
    if isinstance(node, ast.UnaryOp):
        return _is_pure_dead_rhs(node.operand)
    if isinstance(node, ast.BinOp):
        return _is_pure_dead_rhs(node.left) and _is_pure_dead_rhs(node.right)
    return False


def _collect_loaded_names(stmts: Sequence[ast.stmt]) -> Set[str]:
    loaded: Set[str] = set()
    for st in stmts:
        for n in ast.walk(st):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load):
                loaded.add(n.id)
    return loaded


def _prune_dead_block(stmts: List[ast.stmt]) -> List[ast.stmt]:
    """Iteratively strip docstrings, bare literal exprs, `pass`, `if False`, unused `import`s, and unused pure assignments (`_ = 0`)."""
    cur = list(stmts)
    for _ in range(6):
        loaded = _collect_loaded_names(cur)
        nxt: List[ast.stmt] = []
        changed = False
        for st in cur:
            if isinstance(st, ast.Pass):
                changed = True
                continue
            if isinstance(st, ast.Expr) and _is_pure_dead_rhs(st.value):
                changed = True
                continue
            if isinstance(st, ast.Import):
                kept = [a for a in st.names if (a.asname or a.name.split(".")[0]) in loaded]
                if len(kept) != len(st.names):
                    changed = True
                if not kept:
                    continue
                st.names = kept
            if isinstance(st, ast.ImportFrom):
                kept = [a for a in st.names if a.name == "*" or (a.asname or a.name) in loaded]
                if len(kept) != len(st.names):
                    changed = True
                if not kept:
                    continue
                st.names = kept
            if isinstance(st, ast.If) and isinstance(st.test, ast.Constant) and isinstance(st.test.value, bool):
                branch = st.body if st.test.value else st.orelse
                nxt.extend(_prune_dead_block(branch))
                changed = True
                continue
            if isinstance(st, ast.Assign) and _is_pure_dead_rhs(st.value):
                if all(isinstance(t, ast.Name) and (t.id == "_" or t.id not in loaded) for t in st.targets):
                    changed = True
                    continue
            if isinstance(st, ast.AnnAssign) and (st.value is None or _is_pure_dead_rhs(st.value)):
                if isinstance(st.target, ast.Name) and (st.target.id == "_" or st.target.id not in loaded):
                    changed = True
                    continue
            # Recursively clean nested compound blocks
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                st.body = _prune_dead_block(st.body) or [ast.Pass()]
            elif isinstance(st, (ast.If, ast.For, ast.AsyncFor, ast.While)):
                st.body = _prune_dead_block(st.body) or [ast.Pass()]
                if st.orelse:
                    st.orelse = _prune_dead_block(st.orelse)
            elif isinstance(st, ast.With):
                st.body = _prune_dead_block(st.body) or [ast.Pass()]
            nxt.append(st)
        cur = nxt
        if not changed:
            break
    return cur


def _is_num_const(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and not isinstance(node.value, bool) and isinstance(node.value, (int, float))


class _ConstIdentityFolder(ast.NodeTransformer):
    """Fold constant arithmetic (`500 + 0 -> 500`, `2 * 250 -> 500`) and algebraic identities (`x + 0 -> x`, `x * 1 -> x`)."""

    def visit_UnaryOp(self, node: ast.UnaryOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.UAdd):
            return node.operand
        if isinstance(node.op, ast.USub) and _is_num_const(node.operand):
            return ast.Constant(value=-node.operand.value)  # type: ignore[attr-defined]
        return node

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)
        l, r = node.left, node.right
        if _is_num_const(l) and _is_num_const(r):
            lv, rv = l.value, r.value  # type: ignore[attr-defined]
            try:
                if isinstance(node.op, ast.Add):
                    return ast.Constant(value=lv + rv)
                if isinstance(node.op, ast.Sub):
                    return ast.Constant(value=lv - rv)
                if isinstance(node.op, ast.Mult):
                    return ast.Constant(value=lv * rv)
                if isinstance(node.op, ast.FloorDiv) and rv != 0:
                    return ast.Constant(value=lv // rv)
                if isinstance(node.op, ast.Div) and rv != 0:
                    val = lv / rv
                    return ast.Constant(value=int(val) if isinstance(lv, int) and isinstance(rv, int) and lv % rv == 0 else val)
                if isinstance(node.op, ast.Pow) and isinstance(rv, int) and 0 <= rv <= 10:
                    return ast.Constant(value=lv ** rv)
            except Exception:
                pass
        if isinstance(node.op, ast.Add):
            if _is_num_const(r) and r.value == 0:  # type: ignore[attr-defined]
                return l
            if _is_num_const(l) and l.value == 0:  # type: ignore[attr-defined]
                return r
        if isinstance(node.op, ast.Sub) and _is_num_const(r) and r.value == 0:  # type: ignore[attr-defined]
            return l
        if isinstance(node.op, ast.Mult):
            if _is_num_const(r) and r.value == 1:  # type: ignore[attr-defined]
                return l
            if _is_num_const(l) and l.value == 1:  # type: ignore[attr-defined]
                return r
        if isinstance(node.op, ast.Pow) and _is_num_const(r) and r.value == 1:  # type: ignore[attr-defined]
            return l
        if isinstance(node.op, ast.FloorDiv) and _is_num_const(r) and r.value == 1:  # type: ignore[attr-defined]
            return l
        return node


def _alpha_normalize_ast(tree: ast.Module) -> ast.Module:
    """Alpha-normalize locally-bound variable/parameter/function/class names to `_v0`, `_v1`, ...
    while preserving imports, builtins, module attributes, dict keys, and external keyword args (closes F-12 & F-15!)."""
    imported: Set[str] = set()
    local_defs: Set[str] = set()
    local_func_params: Dict[str, Set[str]] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imported.add(a.asname or a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            for a in node.names:
                imported.add(a.asname or a.name)

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if not (node.name.startswith("__") and node.name.endswith("__")):
                local_defs.add(node.name)
            pnames: Set[str] = set()
            all_a = list(node.args.posonlyargs) + list(node.args.args) + list(node.args.kwonlyargs)
            if node.args.vararg:
                all_a.append(node.args.vararg)
            if node.args.kwarg:
                all_a.append(node.args.kwarg)
            for a in all_a:
                if not (a.arg.startswith("__") and a.arg.endswith("__")):
                    local_defs.add(a.arg)
                    pnames.add(a.arg)
            local_func_params[node.name] = pnames
        elif isinstance(node, ast.ClassDef):
            if not (node.name.startswith("__") and node.name.endswith("__")):
                local_defs.add(node.name)
        elif isinstance(node, ast.ExceptHandler) and node.name:
            local_defs.add(node.name)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            if not (node.id.startswith("__") and node.id.endswith("__")):
                local_defs.add(node.id)

    local_defs -= imported
    mapping: Dict[str, str] = {}

    def _canon(name: str) -> str:
        if name not in local_defs:
            return name
        if name not in mapping:
            mapping[name] = f"_v{len(mapping)}"
        return mapping[name]

    class _Renamer(ast.NodeTransformer):
        def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
            node.name = _canon(node.name)
            for a in list(node.args.posonlyargs) + list(node.args.args) + list(node.args.kwonlyargs):
                a.arg = _canon(a.arg)
            if node.args.vararg:
                node.args.vararg.arg = _canon(node.args.vararg.arg)
            if node.args.kwarg:
                node.args.kwarg.arg = _canon(node.args.kwarg.arg)
            self.generic_visit(node)
            return node

        def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
            node.name = _canon(node.name)
            for a in list(node.args.posonlyargs) + list(node.args.args) + list(node.args.kwonlyargs):
                a.arg = _canon(a.arg)
            if node.args.vararg:
                node.args.vararg.arg = _canon(node.args.vararg.arg)
            if node.args.kwarg:
                node.args.kwarg.arg = _canon(node.args.kwarg.arg)
            self.generic_visit(node)
            return node

        def visit_ClassDef(self, node: ast.ClassDef) -> ast.AST:
            node.name = _canon(node.name)
            self.generic_visit(node)
            return node

        def visit_ExceptHandler(self, node: ast.ExceptHandler) -> ast.AST:
            if node.name:
                node.name = _canon(node.name)
            self.generic_visit(node)
            return node

        def visit_Call(self, node: ast.Call) -> ast.AST:
            orig_fn = node.func.id if isinstance(node.func, ast.Name) else None
            self.generic_visit(node)
            if orig_fn and orig_fn in local_func_params:
                p_set = local_func_params[orig_fn]
                for kw in node.keywords:
                    if kw.arg and kw.arg in p_set:
                        kw.arg = _canon(kw.arg)
            return node

        def visit_Name(self, node: ast.Name) -> ast.AST:
            node.id = _canon(node.id)
            return node

    return _Renamer().visit(tree)


def _semantic_python_ast_sha256(src: str) -> str:
    """Dead-code-immune, constant-folded, unused-import-stripped, alpha-normalized AST fingerprint
    (defeats `# 2`, docstrings, `pass`, `if False`, `_ = 0`, `import sys`, `500 + 0`, and `x -> y` renaming!)."""
    try:
        tree = ast.parse(src)
        tree = _ConstIdentityFolder().visit(tree)
        tree.body = _prune_dead_block(tree.body)
        tree = _alpha_normalize_ast(tree)
        return sha256_text(ast.dump(tree, include_attributes=False))
    except SyntaxError:
        return sha256_text(src)


# Backward-compatible alias
_normalized_python_ast_sha256 = _semantic_python_ast_sha256


def _run_internal_sandboxed(
    fn_name: str,
    payload: Dict[str, Any],
    *,
    cwd: Path,
    cfg: SandboxConfig,
) -> Tuple[SandboxResult, Optional[Dict[str, Any]]]:
    code = (
        "import json, os, sys; "
        "os.environ['OPENCLOSE_SBX_INTERNAL'] = '1'; "
        "sys.path.insert(0, sys.argv[1]); "
        "import engines.empirical_interval_verifier as m; "
        "payload = json.loads(sys.stdin.read()); "
        "out = getattr(m, sys.argv[2])(payload); "
        "print(json.dumps(out, sort_keys=True))"
    )
    sbx = run_sandboxed(
        [sys.executable, "-c", code, str(PLUMB_ROOT), fn_name],
        cwd=cwd,
        config=_dc_replace(cfg, allow_uname_hostname=True),
        allowed_ro_dirs=[PLUMB_ROOT, cwd],
        stdin_text=json.dumps(payload),
    )
    if sbx.exit_code != 0 or sbx.escape_violations_detected:
        return sbx, None
    try:
        lines = [ln for ln in sbx.stdout.splitlines() if ln.strip().startswith("{")]
        return sbx, json.loads(lines[-1])
    except Exception:
        return sbx, None


def _run_untrusted_python(
    rel_script: str,
    script_args: Sequence[str],
    *,
    staged: Path,
    cfg: SandboxConfig,
    extra_env: Optional[Dict[str, str]] = None,
    use_oci: bool = True,
) -> SandboxResult:
    """Run an untrusted Python script inside OCI container when available, else strict (deny default) Seatbelt."""
    if use_oci and oci_runtime_status(cfg.oci_image)[0]:
        return run_in_oci_container(
            ["python3", f"/work/{rel_script}", *script_args],
            ro_work_dir=staged,
            config=cfg,
            extra_env=extra_env,
        )
    sp_path = (staged / rel_script).resolve()
    return run_sandboxed(
        [sys.executable, str(sp_path), *script_args],
        cwd=staged,
        config=cfg,
        extra_env=extra_env,
    )


def _copy_staged_for_challenge(staged: Path, chal_dir: Path, target_rel: str, challenge_bytes: Optional[bytes]) -> Path:
    """Populate `chal_dir` from `staged` using fast hardlinks for unmodified RO files, never mutating `staged`."""
    staged_res = staged.resolve()
    target_src = (staged_res / target_rel).resolve()
    def _fast_copy(src: str, dst: str) -> str:
        try:
            if Path(src).resolve() != target_src:
                os.link(src, dst)
                return dst
        except OSError:
            pass
        return shutil.copy2(src, dst)

    shutil.copytree(staged_res, chal_dir, dirs_exist_ok=True, copy_function=_fast_copy)
    target_p = (chal_dir / target_rel).resolve()
    if target_p.exists() or target_p.is_symlink():
        target_p.unlink()
    if challenge_bytes is not None:
        target_p.parent.mkdir(parents=True, exist_ok=True)
        target_p.write_bytes(challenge_bytes)
    return target_p


def _run_challenge_with_same_basename(
    *,
    staged: Path,
    script_rel: str,
    target_rel: str,
    challenge_bytes: Optional[bytes],
    build_args: Any,
    cfg: SandboxConfig,
    build_env: Optional[Any] = None,
    use_oci: bool = True,
) -> SandboxResult:
    """Run an untrusted Python script on a verifier challenge file inside a fresh isolated staging
    directory using the EXACT SAME prefix (`plumb_stage_`), layout, relative path, and basename
    `target_rel` as the base run (or with `target_rel` deleted when `challenge_bytes is None`).
    Completely prevents filename-sniffing AND Seatbelt `os.getcwd()` prefix-sniffing spoofs
    (closes V5-HIGH-3 & V6-MIN-1!)."""
    chal_dir = Path(tempfile.mkdtemp(prefix="plumb_stage_"))
    try:
        target_p = _copy_staged_for_challenge(staged, chal_dir, target_rel, challenge_bytes)
        eff_oci = use_oci and oci_runtime_status(cfg.oci_image)[0]
        target_arg = f"/work/{target_rel}" if eff_oci else str(target_p)
        args = list(build_args(target_arg))
        env = dict(build_env(target_arg)) if build_env is not None else None
        return _run_untrusted_python(
            script_rel,
            args,
            staged=chal_dir,
            cfg=cfg,
            extra_env=env,
            use_oci=use_oci,
        )
    finally:
        shutil.rmtree(chal_dir, ignore_errors=True)


def _run_challenges_batch_with_same_basename(
    *,
    staged: Path,
    target_rel: str,
    specs: Sequence[Tuple[str, Optional[bytes]]],
    build_args: Any,
    cfg: SandboxConfig,
    build_env: Optional[Any] = None,
    use_oci: bool = True,
    max_workers: int = 2,
) -> List[SandboxResult]:
    """Execute a batch of `(script_rel, challenge_bytes)` runs with STRICT per-challenge OS sandbox isolation.

    T2-20261205R3-CRIT-3: NEVER share a Seatbelt/bwrap/OCI sandbox, `$TMPDIR`, `$HOME`, or `allowed_ro_dirs`
    across distinct challenges! Every single challenge runs inside its own independent `run_sandboxed` /
    `run_in_oci_container` invocation with its own ephemeral `plumb_stage_<nonce>` directory and its own
    isolated `$TMPDIR`/`$HOME` (zero cross-challenge covert channels, zero sibling directory visibility).
    """
    if not specs:
        return []
    if len(specs) == 1:
        sp0 = specs[0]
        return [
            _run_challenge_with_same_basename(
                staged=staged,
                script_rel=sp0[0],
                target_rel=target_rel,
                challenge_bytes=sp0[1],
                build_args=build_args,
                cfg=cfg,
                build_env=build_env,
                use_oci=use_oci,
            )
        ]
    with _cf_eiv.ThreadPoolExecutor(max_workers=min(max_workers, len(specs))) as _fb_pool:
        return list(
            _fb_pool.map(
                lambda sp_item: _run_challenge_with_same_basename(
                    staged=staged,
                    script_rel=sp_item[0],
                    target_rel=target_rel,
                    challenge_bytes=sp_item[1],
                    build_args=build_args,
                    cfg=cfg,
                    build_env=build_env,
                    use_oci=use_oci,
                ),
                specs,
            )
        )


def _run_scripts_batch(
    *,
    staged: Path,
    script_specs: Sequence[Tuple[str, Sequence[str], Optional[Dict[str, str]]]],
    cfg: SandboxConfig,
    use_oci: bool = True,
    max_workers: int = 2,
) -> List[SandboxResult]:
    """Run untrusted Python scripts on read-only `staged`, each in its OWN independent OS/OCI sandbox
    (T2-20261205R3-CRIT-3: zero shared `$TMPDIR`/`$HOME` or cross-run state)."""
    if not script_specs:
        return []
    if len(script_specs) == 1:
        sp0 = script_specs[0]
        return [
            _run_untrusted_python(
                sp0[0],
                sp0[1],
                staged=staged,
                cfg=cfg,
                extra_env=sp0[2],
                use_oci=use_oci,
            )
        ]
    with _cf_eiv.ThreadPoolExecutor(max_workers=min(max_workers, len(script_specs))) as _sp_pool:
        return list(
            _sp_pool.map(
                lambda sp_item: _run_untrusted_python(
                    sp_item[0],
                    sp_item[1],
                    staged=staged,
                    cfg=cfg,
                    extra_env=sp_item[2],
                    use_oci=use_oci,
                ),
                script_specs,
            )
        )


# ===========================================================================
# 1. Real FLINT/Arb Rigorous Ball-Arithmetic Enclosure Verifier (`arb-interval-verifier`)
# ===========================================================================

