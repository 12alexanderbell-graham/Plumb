"""Read-only macOS Seatbelt sitecustomize shim for scientific Python packages.

Under Plumb's `(deny default)` macOS Seatbelt profile, host-identifying sysctls
(`kern.hostname`, `kern.osrelease`, etc.) are blocked by design so untrusted code
cannot fingerprint the host machine. Python's `platform.uname()` / `os.uname()`
is invoked at import time by `numpy`, `scipy`, `pandas`, `sympy`, `ctypes`, and
`cvxpy`; when `os.uname()` raises `PermissionError`, those packages crash on
import even though they never need the real hostname.

This shim intercepts ONLY `os.uname()` on `PermissionError` inside
`OPENCLOSE_SANDBOX=1` on Darwin and returns a generic synthetic `uname_result`
with zero host-identifying information. `socket.gethostname()` and direct
`sysctl` calls remain strictly blocked by Seatbelt.
"""
from __future__ import annotations

import os
import sys

if os.environ.get("OPENCLOSE_SANDBOX") == "1" and sys.platform == "darwin":
    _orig_uname = getattr(os, "uname", None)
    if callable(_orig_uname):
        def _sandbox_safe_uname() -> os.uname_result:
            try:
                return _orig_uname()
            except PermissionError:
                _mach = os.environ.get("OPENCLOSE_SBX_MACHINE") or "arm64"
                return os.uname_result((
                    "Darwin",
                    "sandbox",
                    "24.0.0",
                    "Darwin Kernel Version 24.0.0",
                    _mach,
                ))

        os.uname = _sandbox_safe_uname  # type: ignore[assignment]
