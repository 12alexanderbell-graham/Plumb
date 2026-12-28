"""Warm Seatbelt-sandboxed persistent worker pool for `plumb_cst_gate --server`.

Eliminates repeated ~7s cold Mathlib `.olean` reloads during CST pre-elaboration
gating while preserving identical `(deny default)` macOS Seatbelt confinement
(zero network, zero writes outside a private empty tmpdir, read-only access
strictly to Lean sysroot, Mathlib/Lake libs, pinned `.tools`, and staged temp files).

Each worker is keyed by the immutable `(bin_sig, import_signature, lean_path)`
so Lean 4.35's `importModules (loadExts := true)` never re-runs conflicting
module initializers across different import graphs.
"""
from __future__ import annotations

import atexit
import datetime as _dt
import hashlib
import json
import os
import select
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from collections import OrderedDict
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from plumb_engine.sandbox import SandboxConfig, SandboxResult, build_macos_seatbelt_profile


def _utc_now() -> str:
    return _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8", errors="replace")).hexdigest()


def _is_under_allowed_tmp(paths: Sequence[Path]) -> bool:
    tmp_roots: List[Path] = []
    for raw in (tempfile.gettempdir(), "/private/tmp", "/tmp"):
        try:
            rp = Path(raw).resolve()
            if rp not in tmp_roots:
                tmp_roots.append(rp)
        except OSError:
            pass
    for p in paths:
        try:
            rp = Path(p).resolve()
        except OSError:
            return False
        if not any(rp == tr or tr in rp.parents for tr in tmp_roots):
            return False
    return True


def extract_trusted_import_signature(files: Sequence[Path], local_mods: Sequence[str]) -> Tuple[str, ...]:
    """Extract sorted trusted external import names from `.lean` headers for worker-pool keying."""
    import re

    local_set = {str(m).strip() for m in local_mods if str(m).strip()}
    mods: set[str] = set()
    for fp in files:
        try:
            txt = Path(fp).read_text(encoding="utf-8", errors="replace")[:8192]
        except OSError:
            continue
        for m in re.finditer(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", txt, flags=re.M):
            mod = m.group(1).strip()
            if mod and mod not in local_set:
                mods.add(mod)
    return tuple(sorted(mods)) if mods else ("Init",)


class _WarmCstWorker:
    def __init__(
        self,
        cmd: List[str],
        env: Dict[str, str],
        ro_dirs: Sequence[Path],
        config: SandboxConfig,
    ) -> None:
        self._lock = threading.Lock()
        self._proc: Optional[subprocess.Popen[bytes]] = None
        self._rx_buf = bytearray()
        self._cmd = list(cmd)
        self._env = dict(env)
        self._ro_dirs = [Path(d).resolve() for d in ro_dirs]
        self._config = config
        self._requests = 0
        self._ephem_tmp: Optional[Path] = None

    def _start(self) -> None:
        if self._proc is not None and self._proc.poll() is None:
            return
        self._ephem_tmp = Path(tempfile.mkdtemp(prefix="plumb_warm_cst_")).resolve()
        tmp_base = Path(tempfile.gettempdir()).resolve()
        ro_list = list(self._ro_dirs)
        for extra_tmp in (tmp_base, Path("/private/tmp").resolve()):
            if extra_tmp.exists() and extra_tmp not in ro_list:
                ro_list.append(extra_tmp)
        sbpl = build_macos_seatbelt_profile(
            self._ephem_tmp,
            allowed_ro_dirs=ro_list,
            writable_dirs=(),
            allow_lean_toolchain=True,
            allow_uname_hostname=False,
        )
        full_cmd = ["/usr/bin/sandbox-exec", "-p", sbpl, *self._cmd, "--server"]
        self._rx_buf.clear()
        self._requests = 0
        self._proc = subprocess.Popen(
            full_cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
            env=self._env,
            cwd=str(self._ephem_tmp),
            start_new_session=True,
        )
        pong = self._rpc({"cmd": "ping"}, timeout_s=15.0)
        if not pong.get("ok"):
            self.close()
            raise RuntimeError(f"Warm PlumbCstGate worker failed ping: {pong}")

    def _read_line(self, timeout_s: float) -> str:
        assert self._proc is not None and self._proc.stdout is not None
        fd = self._proc.stdout.fileno()
        deadline = time.monotonic() + max(1.0, float(timeout_s))
        while True:
            nl = self._rx_buf.find(b"\n")
            if nl != -1:
                line = bytes(self._rx_buf[:nl]).decode("utf-8", errors="replace")
                del self._rx_buf[: nl + 1]
                return line
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise TimeoutError(f"PlumbCstGate warm worker timed out after {timeout_s:.1f}s")
            rlist, _, _ = select.select([fd], [], [], min(0.25, rem))
            if not rlist:
                if self._proc.poll() is not None:
                    raise EOFError("PlumbCstGate warm worker exited unexpectedly")
                continue
            chunk = os.read(fd, 65536)
            if not chunk:
                raise EOFError("PlumbCstGate warm worker closed stdout")
            self._rx_buf.extend(chunk)

    def _rpc(self, req: Dict[str, Any], timeout_s: float) -> Dict[str, Any]:
        assert self._proc is not None and self._proc.stdin is not None
        payload = (json.dumps(req, separators=(",", ":")) + "\n").encode("utf-8")
        self._proc.stdin.write(payload)
        self._proc.stdin.flush()
        raw = self._read_line(timeout_s)
        obj = json.loads(raw)
        if not isinstance(obj, dict):
            raise ValueError("PlumbCstGate warm worker returned non-object JSON")
        return obj

    def scan(self, req: Dict[str, Any], timeout_s: float) -> Tuple[Optional[Dict[str, Any]], float, bool]:
        """Returns `(json_obj, elapsed_sec, timed_out)`. Raises on unexpected worker crash."""
        with self._lock:
            t0 = time.monotonic()
            if self._requests >= 150:
                self.close()
            self._start()
            try:
                res = self._rpc(req, timeout_s=timeout_s)
                self._requests += 1
                return res, time.monotonic() - t0, False
            except TimeoutError:
                self.close()
                return None, time.monotonic() - t0, True
            except Exception:
                self.close()
                raise

    def close(self) -> None:
        proc = self._proc
        self._proc = None
        self._rx_buf.clear()
        self._requests = 0
        if proc is not None:
            try:
                if proc.poll() is None and proc.stdin is not None:
                    proc.stdin.write(b'{"cmd":"quit"}\n')
                    proc.stdin.flush()
                    proc.wait(timeout=1.0)
            except Exception:
                pass
            try:
                if proc.poll() is None:
                    os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                    proc.wait(timeout=1.5)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
            for pipe in (proc.stdin, proc.stdout, proc.stderr):
                if pipe is not None:
                    try:
                        pipe.close()
                    except Exception:
                        pass
        if self._ephem_tmp is not None:
            shutil.rmtree(self._ephem_tmp, ignore_errors=True)
            self._ephem_tmp = None


_POOL_LOCK = threading.Lock()
_WORKERS: "OrderedDict[Tuple[Any, ...], _WarmCstWorker]" = OrderedDict()
_MAX_WORKERS = 4


def close_warm_cst_pool() -> None:
    with _POOL_LOCK:
        for w in list(_WORKERS.values()):
            try:
                w.close()
            except Exception:
                pass
        _WORKERS.clear()


atexit.register(close_warm_cst_pool)


def run_warm_cst_gate(
    *,
    cst_base_cmd: Sequence[str],
    files: Sequence[Path],
    permitted_axioms: Sequence[str],
    local_mods: Sequence[str],
    check_axioms_mode: bool,
    full_mathlib_mode: bool,
    ro_dirs: Sequence[Path],
    lean_path: Optional[str],
    lean_bin: str,
    config: SandboxConfig,
) -> Optional[Tuple[SandboxResult, Optional[Dict[str, Any]]]]:
    """Run CST gate through a warm Seatbelt-confined `plumb_cst_gate --server` worker.

    Returns `(SandboxResult, parsed_json)` on warm execution, or `None` to fall back
    transparently to one-shot `run_sandboxed(...)`.
    """
    if os.environ.get("OPENCLOSE_DISABLE_WARM_CST") == "1":
        return None
    if os.uname().sysname != "Darwin" or not Path("/usr/bin/sandbox-exec").exists():
        return None
    if len(cst_base_cmd) != 1 or not str(cst_base_cmd[0]).endswith("plumb_cst_gate"):
        return None
    if not _is_under_allowed_tmp(files):
        return None

    bin_p = Path(cst_base_cmd[0]).resolve()
    try:
        st = bin_p.stat()
        bin_sig = (str(bin_p), int(st.st_mtime_ns), int(st.st_size))
    except OSError:
        return None

    import_sig = extract_trusted_import_signature(files, local_mods)
    lean_dir = str(Path(lean_bin).resolve().parent)
    tc_sysroot = str(Path(lean_bin).resolve().parents[1])
    clean_env: Dict[str, str] = {
        "PATH": f"{lean_dir}:/usr/bin:/bin",
        "LEAN_SYSROOT": tc_sysroot,
        "HOME": "/var/empty",
        "LANG": "en_US.UTF-8",
        "LC_ALL": "en_US.UTF-8",
    }
    if lean_path:
        clean_env["LEAN_PATH"] = lean_path

    key = (bin_sig, import_sig, str(lean_path or ""))
    with _POOL_LOCK:
        worker = _WORKERS.get(key)
        if worker is not None:
            _WORKERS.move_to_end(key)
        else:
            while len(_WORKERS) >= _MAX_WORKERS:
                _, oldest = _WORKERS.popitem(last=False)
                oldest.close()
            worker = _WarmCstWorker(list(cst_base_cmd), clean_env, ro_dirs, config)
            _WORKERS[key] = worker

    req = {
        "cmd": "scan",
        "files": [str(Path(f).resolve()) for f in files],
        "permitted_axioms": list(permitted_axioms),
        "local_mods": list(local_mods),
        "check_axioms_mode": bool(check_axioms_mode),
        "full_mathlib_mode": bool(full_mathlib_mode),
    }
    timeout_s = max(10.0, float(getattr(config, "wall_timeout_sec", 60) or 60))
    started = _utc_now()
    try:
        parsed, dt, timed_out = worker.scan(req, timeout_s=timeout_s)
    except Exception:
        with _POOL_LOCK:
            if _WORKERS.get(key) is worker:
                _WORKERS.pop(key, None)
        return None
    finished = _utc_now()

    stdout_str = json.dumps(parsed) if parsed is not None else ""
    sbx = SandboxResult(
        isolation_mechanism="macos-sandbox-exec-rlimit",
        started_at_utc=started,
        finished_at_utc=finished,
        duration_sec=round(dt, 4),
        exit_code=124 if timed_out else (0 if (parsed and parsed.get("ok")) else 1),
        stdout=stdout_str,
        stderr="",
        stdout_sha256=_sha256_str(stdout_str),
        stderr_sha256=_sha256_str(""),
        peak_rss_mb=0,
        enforced_limits={
            "cpu": False,
            "fsize": False,
            "nofile": False,
            "memory": False,
            "pids": False,
            "network": True,
            "mount_namespace": False,
            "default_deny_fs": True,
        },
        timed_out=timed_out,
        cpu_rlimit_exceeded=False,
        escape_violations_detected=[],
        config=config,
    )
    return sbx, parsed
