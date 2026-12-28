#!/usr/bin/env python3
"""OS zero-network sandbox wrapper for `scripts/external/replay.sh` (closes CRITICAL-5!).

Executes untrusted external build/patch/lean/leanchecker commands inside `plumb_engine.sandbox.run_sandboxed`
(strict deny-default macOS Seatbelt on macOS, bubblewrap `--unshare-all` on Linux, POSIX rlimits, secret env
scrubbing, zero network access).

Usage:
  python3 scripts/external/sandbox_exec.py --workdir <dir> [--ro-dir <dir> ...] [--timeout 600] -- <cmd...>
"""
from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from plumb_engine.sandbox import SandboxConfig, run_sandboxed


def main() -> int:
    ap = argparse.ArgumentParser(description="Execute an external replay command inside the OS zero-network sandbox.")
    ap.add_argument("--workdir", required=True, help="Writable working directory (mounted inside sandbox)")
    ap.add_argument("--ro-dir", action="append", default=[], help="Additional read-only directory")
    ap.add_argument("--timeout", type=int, default=600, help="Wall-clock timeout in seconds")
    ap.add_argument("--cpu-limit", type=int, default=600, help="CPU limit in seconds")
    ap.add_argument("--mem-mb", type=int, default=4096, help="Memory limit in MiB")
    ap.add_argument("cmd", nargs=argparse.REMAINDER, help="Command after `--`")
    args = ap.parse_args()

    cmd = list(args.cmd)
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd:
        sys.stderr.write("sandbox_exec.py: missing command after `--`\n")
        return 2

    workdir = Path(args.workdir).resolve()
    ro_dirs = [Path(d).resolve() for d in args.ro_dir] + [workdir, _REPO_ROOT / "scripts"]
    cfg = SandboxConfig(
        cpu_limit_sec=args.cpu_limit,
        wall_timeout_sec=args.timeout,
        memory_limit_mb=args.mem_mb,
        allow_lean_toolchain=True,
    )
    extra_env = {}
    for k in ("LEAN_PATH", "ELAN_HOME", "LAKE_NO_CACHE"):
        if k in os.environ:
            extra_env[k] = os.environ[k]
    # Note: workdir is passed as `cwd` and `writable_dir` so `lake build` can write `.lake/build` inside workdir ONLY
    res = run_sandboxed(
        cmd,
        cwd=workdir,
        config=cfg,
        extra_env=extra_env,
        allowed_ro_dirs=ro_dirs,
        writable_dir=workdir,
    )
    if res.stdout:
        sys.stdout.write(res.stdout)
    if res.stderr:
        sys.stderr.write(res.stderr)
    if res.escape_violations_detected:
        sys.stderr.write(f"SANDBOX_VIOLATION: {res.escape_violations_detected}\n")
        return 125
    return int(res.exit_code)


if __name__ == "__main__":
    raise SystemExit(main())
