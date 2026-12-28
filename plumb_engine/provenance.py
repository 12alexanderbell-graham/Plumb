"""Real toolchain and environment provenance recorder.

Captures exact host versions and SHA-256 digests of installed verification binaries (Lean, Python, native checkers) so every signed receipt is bound to real tool versions.
"""
from __future__ import annotations

import os
import platform
import shutil
import sys
import threading
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from plumb_engine.crypto import jcs_sha256, sha256_file, sha256_text
from plumb_engine.errors import ERR_TOOLCHAIN_MISMATCH, VerificationError

PLUMB_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = PLUMB_ROOT / ".tools"

_STAT_SHA_CACHE_LOCK = threading.Lock()
_STAT_SHA_CACHE: Dict[Tuple[str, int, int, int, int], str] = {}


def sha256_file_stat_cached(path: Path | str) -> str:
    """Compute SHA-256 of a file, caching by `(resolved_path, dev, ino, size, mtime_ns)`."""
    resolved = Path(path).resolve()
    st = resolved.stat()
    key = (str(resolved), int(st.st_dev), int(st.st_ino), int(st.st_size), int(st.st_mtime_ns))
    with _STAT_SHA_CACHE_LOCK:
        hit = _STAT_SHA_CACHE.get(key)
        if hit is not None:
            return hit
    digest = sha256_file(resolved)
    with _STAT_SHA_CACHE_LOCK:
        if len(_STAT_SHA_CACHE) > 2048:
            _STAT_SHA_CACHE.clear()
        _STAT_SHA_CACHE[key] = digest
    return digest

_TOOL_ALIASES: Dict[str, Tuple[str, ...]] = {
    "drat-trim": ("drat-trim-bin", "drat-trim"),
    "drat-trim-bin": ("drat-trim-bin", "drat-trim"),
}


def verify_pinned_binary_sha256(bin_path: Path, *, require_sidecar: bool = True) -> str:
    """Verify `<bin_path>.bin.sha256` against the live binary on disk; fail closed on mismatch."""
    resolved = bin_path.resolve()
    if not resolved.exists() or not resolved.is_file():
        raise VerificationError(ERR_TOOLCHAIN_MISMATCH, f"Pinned verifier binary missing: {bin_path}")
    actual_sha = sha256_file_stat_cached(resolved)
    sidecar = bin_path.parent / f"{bin_path.name}.bin.sha256"
    if not sidecar.exists():
        sidecar = resolved.parent / f"{resolved.name}.bin.sha256"
    if sidecar.exists():
        expected_sha = sidecar.read_text(encoding="utf-8").strip().split()[0].lower()
        if actual_sha.lower() != expected_sha:
            raise VerificationError(
                ERR_TOOLCHAIN_MISMATCH,
                f"Verifier binary SHA-256 mismatch for {bin_path.name}: actual={actual_sha[:16]} != pinned={expected_sha[:16]}",
            )
    elif require_sidecar:
        raise VerificationError(
            ERR_TOOLCHAIN_MISMATCH,
            f"Missing mandatory binary SHA-256 sidecar `{bin_path.name}.bin.sha256` under {bin_path.parent}",
        )
    return actual_sha


def find_pinned_tool_binary(name: str) -> Path:
    """Locate a verifier binary strictly inside `.tools/` and verify its `.bin.sha256` sidecar."""
    for cand_name in _TOOL_ALIASES.get(name, (name,)):
        local = TOOLS_DIR / cand_name
        if local.exists() and local.is_file():
            verify_pinned_binary_sha256(local, require_sidecar=True)
            return local.resolve()
    raise VerificationError(
        ERR_TOOLCHAIN_MISMATCH,
        f"Mandatory pinned verifier binary `{name}` not found in {TOOLS_DIR}",
    )


def find_tool_binary(name: str) -> Optional[Path]:
    """Locate a real verification binary under `.tools/`, `~/.elan/bin`, `~/.cargo/bin`, or PATH.

    Whenever a binary is resolved from `.tools/`, its `.bin.sha256` sidecar is verified fail-closed.
    """
    for cand_name in _TOOL_ALIASES.get(name, (name,)):
        local = TOOLS_DIR / cand_name
        if local.exists() and local.is_file():
            verify_pinned_binary_sha256(local, require_sidecar=True)
            return local.resolve()
    for d in (
        Path.home() / ".elan" / "bin",
        Path.home() / ".cargo" / "bin",
        Path("/opt/homebrew/bin"),
        Path("/usr/local/bin"),
    ):
        for cand_name in _TOOL_ALIASES.get(name, (name,)):
            cand = d / cand_name
            if cand.exists() and cand.is_file():
                return cand.resolve()
    for cand_name in _TOOL_ALIASES.get(name, (name,)):
        found = shutil.which(cand_name)
        if found:
            return Path(found).resolve()
    return None


def compute_dependency_lock_sha256(kind: str = "python") -> str:
    """Compute real SHA-256 of the actual lockfile (`requirements.lock` or `lake-manifest.json` + `lean-toolchain`)."""
    if kind == "lean":
        parts: Dict[str, str] = {}
        for fname in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            p = PLUMB_ROOT / fname
            if p.exists():
                parts[fname] = sha256_file(p)
        if not parts:
            raise FileNotFoundError(f"No Lean lockfiles found under {PLUMB_ROOT}")
        return jcs_sha256(parts)
    if kind == "python":
        lock_p = PLUMB_ROOT / "requirements.lock"
        if lock_p.exists():
            return sha256_file(lock_p)
        pyproj = PLUMB_ROOT / "pyproject.toml"
        if pyproj.exists():
            return sha256_file(pyproj)
        raise FileNotFoundError(f"Neither requirements.lock nor pyproject.toml exists under {PLUMB_ROOT}")
    if kind == "combined":
        return jcs_sha256(
            {
                "lean": compute_dependency_lock_sha256("lean"),
                "python": compute_dependency_lock_sha256("python"),
            }
        )
    raise ValueError(f"Unknown lock kind: {kind!r}")


def compute_environment_digest(extra_binaries: Optional[List[str]] = None) -> str:
    """Compute a deterministic real `sha256:<hex>` digest over host kernel/arch, Python executable,
    and active verifier tool binaries."""
    info: Dict[str, str] = {
        "os": platform.system(),
        "release": platform.release(),
        "machine": platform.machine(),
        "python_version": sys.version.split()[0],
        "python_exe_sha256": sha256_file_stat_cached(Path(sys.executable).resolve()),
    }
    tc_p = PLUMB_ROOT / "lean-toolchain"
    if tc_p.exists():
        info["lean_toolchain"] = tc_p.read_text(encoding="utf-8").strip()
    for tool in extra_binaries or ["lean", "leanchecker", "z3", "nanoda_bin", "lrat-check"]:
        b = find_tool_binary(tool)
        if b is not None and b.exists():
            try:
                info[f"bin_{tool}_sha256"] = sha256_file_stat_cached(b)
            except OSError:
                info[f"bin_{tool}_path"] = str(b)
    return "sha256:" + jcs_sha256(info)


def make_real_toolchain_lock(engine_name: str, engine_version: str, lock_kind: str = "python") -> Dict[str, str]:
    """Build a schema-valid `toolchain_locks[]` entry bound to a real lockfile SHA-256."""
    return {
        "engine_name": engine_name,
        "engine_version": engine_version,
        "dependency_lock_sha256": compute_dependency_lock_sha256(lock_kind),
    }
