"""Shared imports and sandbox runner helpers for Plumb Engine 2.

Provides the isolated subprocess bridge (`_run_internal_sandboxed`), integer helper, and
shared cryptographic/schema imports used across `engines/_symbolic/`.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import re
import secrets
import shutil
import sys
import tempfile
from dataclasses import replace as _dc_replace
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from plumb_engine.errors import (
    ERR_CHEMICAL_IDENTITY_MISMATCH,
    ERR_CONSERVATION_OR_SYMMETRY_VIOLATION,
    ERR_DIMENSIONAL_INCONSISTENCY,
    ERR_FINITE_BRIDGE_GAP,
    ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
    ERR_FLOAT_AS_EXACT,
    ERR_HASH_MISMATCH,
    ERR_INVALID_PROOF_CERTIFICATE,
    ERR_SANDBOX_VIOLATION,
    ERR_STOICHIOMETRY_IMBALANCE,
    ERR_TARGET_MISMATCH,
    ERR_TENSOR_OR_UNIT_DROP,
    ERR_UNCHECKED_SOLVER_VERDICT,
    ERR_UNSOUND_CAS_SIMPLIFICATION,
    ERR_UNVERIFIED_INSTANCE_ENCODING,
    VerificationError,
    unique_error_codes,
)

PLUMB_ROOT = Path(__file__).resolve().parents[2]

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
    from plumb_engine.crypto import Ed25519Keypair, sha256_file, sha256_text
    from plumb_engine.models import verify_and_materialize_artifact
    from plumb_engine.provenance import find_pinned_tool_binary, find_tool_binary
    from plumb_engine.receipts import emit_signed_receipt
    from plumb_engine.sandbox import (
        SandboxConfig,
        SandboxResult,
        make_static_reject_sandbox_result,
        oci_runtime_status,
        run_in_oci_container,
        run_sandboxed,
    )

    ENGINE_SHA = sha256_file(Path(__file__).resolve())


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _run_internal_sandboxed(
    fn_name: str,
    payload: Dict[str, Any],
    *,
    cwd: Path,
    cfg: SandboxConfig,
) -> Tuple[SandboxResult, Optional[Dict[str, Any]]]:
    """Run an Engine-2 pure deterministic parser/verifier function INSIDE the OS sandbox (zero `/usr/bin/true` theater)."""
    code = (
        "import json, os, sys; "
        "os.environ['OPENCLOSE_SBX_INTERNAL'] = '1'; "
        "sys.path.insert(0, sys.argv[1]); "
        "import engines.exact_symbolic_verifier as m; "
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
    """Run an untrusted Python script inside OCI container when available, else strict Seatbelt."""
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


