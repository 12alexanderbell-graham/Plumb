"""Zero-network execution sandbox supporting OCI Docker, macOS Seatbelt, and Linux `bwrap`.

Runs untrusted verification workloads with read-only inputs, ephemeral output directories, blocked network egress, and honest reporting of which OS resource limits were enforced.
"""
from __future__ import annotations

import os
import platform
import re
import resource
import secrets
import selectors
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Tuple

from plumb_engine.crypto import sha256_bytes, sha256_text

PLUMB_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OCI_IMAGE = "openclose-plumb-sandbox:v1"

# Explicit per-engine allowlist for `extra_env` (replaces substring denylist!).
ALLOWED_EXTRA_ENV_KEYS: FrozenSet[str] = frozenset({
    "LEAN_PATH",
    "ELAN_HOME",
    "ELAN_TOOLCHAIN",
    "LAKE_NO_CACHE",
    "PLUMB_TRUSTED_PKG_ROOT",
    "OPENCLOSE_ANALYSIS_TABLE",
    "OPENCLOSE_BIO_HASHED_KMERS_JSON",
    "OPENCLOSE_CHALLENGE_SEED",
    "OPENCLOSE_DATASET_PATH",
    "OPENCLOSE_DT",
    "OPENCLOSE_GRIDS",
    "OPENCLOSE_IC_SCALE",
    "OPENCLOSE_LEAN_THREADS",
})


def _default_prefer_oci() -> bool:
    raw = os.environ.get("OPENCLOSE_PREFER_OCI", "1").strip().lower()
    return raw not in ("0", "false", "no", "off")


@dataclass(frozen=True)
class SandboxConfig:
    cpu_limit_sec: int = 30
    memory_limit_mb: int = 1024
    wall_timeout_sec: int = 45
    pids_limit: int = 64
    disk_quota_mb: int = 128
    allow_lean_toolchain: bool = False
    lean_toolchain: str = "leanprover/lean4:v4.35.0"
    extra_readonly_paths: Tuple[str, ...] = ()
    oci_image: str = DEFAULT_OCI_IMAGE
    prefer_oci: bool = field(default_factory=_default_prefer_oci)
    require_oci: bool = False
    allow_uname_hostname: bool = False


@dataclass
class SandboxResult:
    isolation_mechanism: str
    started_at_utc: str
    finished_at_utc: str
    duration_sec: float
    exit_code: int
    stdout: str
    stderr: str
    stdout_sha256: str
    stderr_sha256: str
    peak_rss_mb: int
    enforced_limits: Dict[str, bool] = field(default_factory=dict)
    timed_out: bool = False
    cpu_rlimit_exceeded: bool = False
    escape_violations_detected: List[str] = field(default_factory=list)
    config: SandboxConfig = field(default_factory=SandboxConfig)

    def to_sandbox_metadata(self) -> Dict[str, object]:
        if self.enforced_limits:
            limits = dict(self.enforced_limits)
        elif self.isolation_mechanism == "macos-sandbox-exec-rlimit":
            limits = {
                "cpu": True,
                "fsize": True,
                "nofile": True,
                "memory": False,
                "pids": False,
                "network": True,
                "mount_namespace": False,
                "default_deny_fs": True,
            }
        elif self.isolation_mechanism in ("rootless-oci-seccomp", "oci-docker-seccomp-cgroups", "oci-docker-cgroups-rlimit", "nsjail", "bubblewrap-seccomp", "bubblewrap-namespaces-rlimit"):
            limits = {
                "cpu": True,
                "fsize": True,
                "nofile": True,
                "memory": True,
                "pids": True,
                "network": True,
                "mount_namespace": True,
                "default_deny_fs": True,
            }
        else:
            limits = {
                "cpu": False,
                "fsize": False,
                "nofile": False,
                "memory": False,
                "pids": False,
                "network": False,
                "mount_namespace": False,
                "default_deny_fs": False,
            }
        net_ok = bool(limits.get("network"))
        fs_ok = bool(limits.get("default_deny_fs"))
        return {
            "isolation_mechanism": self.isolation_mechanism,
            "network_egress": "BLOCKED" if net_ok else "UNENFORCED",
            "dns_and_ipc": "BLOCKED" if net_ok else "UNENFORCED",
            "filesystem_mode": "READONLY_ROOT_EPHEMERAL_TMP" if fs_ok else "UNENFORCED",
            "env_and_secrets_isolated": bool(net_ok and fs_ok),
            "cpu_limit_sec": self.config.cpu_limit_sec,
            "memory_limit_mb": self.config.memory_limit_mb,
            "wall_timeout_sec": self.config.wall_timeout_sec,
            "pids_limit": self.config.pids_limit,
            "disk_quota_mb": self.config.disk_quota_mb,
            "enforced_limits": limits,
            "external_api_calls": [],
            "escape_violations_detected": list(self.escape_violations_detected),
        }

    def to_execution_metadata(self) -> Dict[str, object]:
        return {
            "started_at_utc": self.started_at_utc,
            "finished_at_utc": self.finished_at_utc,
            "exit_code": self.exit_code,
            "stdout_sha256": self.stdout_sha256,
            "stderr_sha256": self.stderr_sha256,
            "peak_rss_mb": self.peak_rss_mb,
        }


def make_static_reject_sandbox_result(
    config: Optional[SandboxConfig] = None,
    *,
    reason: str = "Rejected prior to untrusted execution (static/manifest gate)",
) -> SandboxResult:
    """Honest non-execution record for pre-execution static/manifest rejections (zero `/usr/bin/true` theater!)."""
    cfg = config or SandboxConfig()
    now = datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
    return SandboxResult(
        isolation_mechanism="none-static-precheck",
        started_at_utc=now,
        finished_at_utc=now,
        duration_sec=0.0,
        exit_code=1,
        stdout="",
        stderr=reason,
        stdout_sha256=sha256_text(""),
        stderr_sha256=sha256_text(reason),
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
        timed_out=False,
        escape_violations_detected=[],
        config=cfg,
    )


def _escape_sbpl_str(p: str) -> str:
    return p.replace("\\", "\\\\").replace('"', '\\"')


def _ancestor_metadata_rules(paths: Sequence[str]) -> List[str]:
    """Allow stat/lstat metadata traversal (`file-read-metadata`) ONLY on ancestor path components
    so `realpath()` / `dyld` can resolve allowlisted subdirectories without listing sibling directories!"""
    ancestors = {"/", "/private", "/private/var", "/var", "/Users", "/Library", "/System", "/usr", "/opt"}
    for raw in paths:
        p = Path(raw)
        for anc in p.parents:
            ancestors.add(str(anc))
    return [f'(allow file-read-metadata (literal "{_escape_sbpl_str(a)}"))' for a in sorted(ancestors)]


def build_macos_seatbelt_profile(
    ephemeral_tmp: Path,
    *,
    allowed_ro_dirs: Sequence[Path] = (),
    writable_dirs: Sequence[Path] = (),
    allow_lean_toolchain: bool = False,
    allow_uname_hostname: bool = False,
) -> str:
    """Build STRICT `(deny default)` macOS Seatbelt (SBPL) profile.

    Unlike `(allow default)`, EVERY filesystem path, socket, IPC, host-id sysctl, and Mach service is
    DENIED unless explicitly allowlisted below:
    - `/etc/passwd`, `/etc/master.passwd`, `/tmp`, `/private/tmp`, sibling `/var/folders/.../plumb_stage_*`,
      `~/Desktop`, `~/.ssh`, `~/.aws`, etc. are ALL DENIED by default!
    - Writes are allowed ONLY inside `ephemeral_tmp`, explicit `writable_dirs`, plus `/dev/null` and `/dev/zero`.
    """
    tmp_real = str(ephemeral_tmp.resolve())
    tmp_raw = str(ephemeral_tmp)

    ro_subpaths = {
        "/usr/bin",
        "/bin",
        "/private/etc/ssl",
        "/etc/ssl",
        "/Library/Frameworks/Python.framework",
        "/opt/homebrew/bin",
        "/opt/homebrew/lib",
        "/opt/homebrew/Cellar",
        "/opt/homebrew/opt",
        "/opt/homebrew/share",
        "/opt/homebrew/Frameworks",
        "/opt/homebrew/include",
        tmp_real,
        tmp_raw,
    }
    # Allow the project's pinned .venv, active Python virtualenv + base installation (e.g. uv/pyenv/conda
    # under ~/.local/share/uv/python, including intermediate version-alias symlinks), read-only
    # `_sbx_site` (synthetic `os.uname` fallback for numpy/scipy/sympy without leaking hostname), and .tools
    # (never the whole repo or Desktop!)
    local_ro_candidates = [PLUMB_ROOT / ".venv", PLUMB_ROOT / ".tools", PLUMB_ROOT / "plumb_engine" / "_sbx_site"]
    try:
        home_real = Path.home().resolve()
        for py_root_raw in (sys.prefix, sys.base_prefix):
            py_root = Path(py_root_raw)
            py_real = py_root.resolve()
            if (
                py_real not in (Path("/"), Path("/Users"), home_real)
                and (py_real / "lib").is_dir()
            ):
                local_ro_candidates.append(py_root)
        # Follow symlink hops of sys.executable so intermediate alias dirs (e.g. uv's cpython-3.12 -> cpython-3.12.16)
        # can be traversed under strict `(deny default)` macOS Seatbelt.
        hop = Path(sys.executable)
        for _ in range(8):
            if not hop.is_symlink():
                break
            target_raw = os.readlink(hop)
            nxt = (hop.parent / target_raw) if not os.path.isabs(target_raw) else Path(target_raw)
            hop_root = nxt.parent.parent if nxt.parent.name == "bin" else nxt.parent
            if hop_root not in (Path("/"), Path("/Users"), home_real):
                ro_subpaths.add(str(hop_root))
            hop = nxt
    except Exception:
        pass
    for local_ro in local_ro_candidates:
        if local_ro.exists():
            ro_subpaths.add(str(local_ro.resolve()))
            ro_subpaths.add(str(local_ro))

    for d in allowed_ro_dirs:
        p = Path(d)
        ro_subpaths.add(str(p.resolve()))
        ro_subpaths.add(str(p))

    write_path_set = {tmp_real, tmp_raw}
    for wd in writable_dirs:
        p = Path(wd)
        ro_subpaths.add(str(p.resolve()))
        ro_subpaths.add(str(p))
        write_path_set.add(str(p.resolve()))
        write_path_set.add(str(p))

    if allow_lean_toolchain:
        elan_dir = Path.home() / ".elan"
        if elan_dir.exists():
            ro_subpaths.add(str(elan_dir.resolve()))
            ro_subpaths.add(str(elan_dir))

    write_paths = sorted(write_path_set)
    all_allowed = sorted(ro_subpaths | write_path_set)
    ancestor_meta_rules = "\n".join(_ancestor_metadata_rules(all_allowed))
    ro_sub_rules = "\n".join(
        f'(allow file-read* (subpath "{_escape_sbpl_str(p)}"))' for p in sorted(ro_subpaths)
    )
    rw_rules = "\n".join(
        f'(allow file-write* (subpath "{_escape_sbpl_str(p)}"))' for p in write_paths
    )

    deny_sysctls = [
        '(sysctl-name "kern.hostuuid")',
        '(sysctl-name "kern.bootsessionuuid")',
        '(sysctl-name "hw.uuid")',
    ]
    if not allow_uname_hostname:
        deny_sysctls.insert(0, '(sysctl-name "kern.hostname")')
    sysctl_deny_block = "\n    ".join(deny_sysctls)

    profile = f"""(version 1)
(deny default)
(import "system.sb")
(deny network*)
(deny ipc-posix-shm*)
(deny ipc-sysv-shm)
(deny sysctl-read
    {sysctl_deny_block})
(deny mach-lookup
    (global-name "com.apple.system.opendirectoryd.libinfo")
    (global-name "com.apple.system.opendirectoryd.membership")
    (global-name "com.apple.system.DirectoryService.libinfo_v1")
    (global-name-prefix "com.apple.pasteboard")
    (global-name-prefix "com.apple.coreservices.launchservicesd")
    (global-name-prefix "com.apple.SecurityServer")
    (global-name-prefix "com.apple.securityd")
    (global-name-prefix "com.apple.distributed_notifications")
    (global-name-prefix "com.apple.lsd"))
(allow process-exec*)
(allow process-fork)
(allow signal (target self))
(allow process-info* (target self))
{ancestor_meta_rules}
{ro_sub_rules}
(allow file-write-data (literal "/dev/null") (literal "/dev/zero"))
{rw_rules}
; SBPL is last-rule-wins: place sensitive-path denies AFTER all allow rules!
(deny file-write* (subpath "/cores"))
(deny file-write-create (prefix "/cores/"))
(deny file-write-data (prefix "/cores/"))
(deny file-read*
    (subpath "/opt/homebrew/var")
    (subpath "/opt/homebrew/etc")
    (subpath "/private/var/db/DarwinDirectory")
    (literal "/etc/passwd")
    (literal "/private/etc/passwd")
    (literal "/etc/master.passwd")
    (literal "/private/etc/master.passwd")
    (literal "/etc/shadow")
    (literal "/private/etc/shadow"))
"""
    return profile


def detect_escape_violations(
    exit_code: int,
    stdout: str,
    stderr: str,
    *,
    oom_killed: bool = False,
    mount_namespaced: bool = False,
) -> List[str]:
    """Detect sandbox confinement triggers and attempted escapes from kernel signals, exit codes & output.

    Note: Actual isolation is enforced by the OS kernel (OCI namespaces/seccomp/cgroups, macOS Seatbelt `(deny default)`,
    or Linux `bwrap` user/net/mount namespaces + `setrlimit`). Text diagnostics only classify non-zero child exits
    so benign `exit_code == 0` scientific output containing English words like 'permission denied' never false-positives.
    """
    combined = f"{stdout}\n{stderr}"
    low = combined.lower()
    violations: List[str] = []

    net_keywords = (
        "socket", "connect", "urllib", "http", "https", "dns", "getaddrinfo",
        "gaierror", "network", "af_inet", "af_inet6", "tcp", "udp", "1.1.1.1", "8.8.8.8",
    )
    fs_keywords = (
        ".ssh", ".aws", ".gnupg", "desktop", "documents", "passwd", "shadow",
        "keychain", "secret", "open", "write", "unlink", "rename", "listdir",
        "operation not permitted: '", 'operation not permitted: "', "/tmp", "/cores", "plumb_stage",
    )

    if oom_killed or exit_code == 137:
        violations.append("MEMORY_CGROUP_OOM_KILLED")
    if exit_code == -signal.SIGXFSZ or exit_code == 128 + signal.SIGXFSZ:
        violations.append("DISK_QUOTA_RLIMIT_EXCEEDED")
    if exit_code == -signal.SIGSYS or exit_code == 128 + signal.SIGSYS:
        violations.append("SECCOMP_SYSCALL_VIOLATION")

    if exit_code != 0:
        if "operation not permitted" in low:
            if any(k in low for k in net_keywords):
                violations.append("NETWORK_EGRESS_BLOCKED_BY_SANDBOX")
            elif any(k in low for k in ("sysctl", "kern.hostname", "kern.hostuuid", "hw.uuid", "gethostname", "uname")):
                violations.append("HOST_METADATA_READ_BLOCKED_BY_SANDBOX")
            elif any(k in low for k in fs_keywords):
                violations.append("FILESYSTEM_WRITE_OR_SECRET_READ_BLOCKED_BY_SANDBOX")
            else:
                violations.append("OS_SANDBOX_OPERATION_NOT_PERMITTED")
        if (
            ("network is unreachable" in low)
            or ("temporary failure in name resolution" in low)
            or ("cannot assign requested address" in low)
            or ("nodename nor servname provided" in low)
            or ("name or service not known" in low)
            or ("gaierror" in low)
        ):
            violations.append("NETWORK_EGRESS_BLOCKED_BY_SANDBOX")
        if "permission denied" in low and any(
            k in low for k in (".ssh", ".aws", "desktop", "documents", "/etc/", "outside", "escape", "read-only", "secret", "zsh_history", "/tmp")
        ):
            violations.append("FILESYSTEM_OR_SECRET_ACCESS_DENIED")
        if "read-only file system" in low:
            violations.append("READONLY_ROOT_WRITE_BLOCKED")
        if mount_namespaced and "no such file or directory" in low and any(
            k in low for k in ("/users/", "/private/var/folders/", "/var/folders/", "/cores/", "/.ssh", "/.aws", "/.gnupg")
        ):
            violations.append("MOUNT_NAMESPACE_HOST_PATH_BLOCKED")
        if "resource temporarily unavailable" in low or "cannot fork" in low or "can't start new thread" in low:
            violations.append("PIDS_LIMIT_EXCEEDED")
        if "sandbox_violation" in low:
            violations.append("EXPLICIT_SANDBOX_VIOLATION_SIGNAL")
        if "file too large" in low or "errno 27" in low or "efbig" in low:
            violations.append("DISK_QUOTA_RLIMIT_EXCEEDED")

    seen = set()
    out: List[str] = []
    for v in violations:
        if v not in seen:
            seen.add(v)
            out.append(v)
    return out


_OCI_CACHE: Optional[Tuple[bool, str]] = None
_POPEN_FORK_LOCK = threading.Lock()


def oci_runtime_status(image: str = DEFAULT_OCI_IMAGE) -> Tuple[bool, str]:
    """Check whether local Docker/Colima daemon is live with `image` present and inspect seccomp status."""
    global _OCI_CACHE
    if _OCI_CACHE is not None and image == DEFAULT_OCI_IMAGE:
        return _OCI_CACHE
    docker_bin = shutil.which("docker") or ("/opt/homebrew/bin/docker" if Path("/opt/homebrew/bin/docker").exists() else None)
    if not docker_bin:
        return False, ""
    try:
        r_info = subprocess.run([docker_bin, "info", "--format", "{{.SecurityOptions}}"], capture_output=True, text=True, timeout=5)
        if r_info.returncode != 0:
            return False, ""
        r_img = subprocess.run([docker_bin, "image", "inspect", image], capture_output=True, text=True, timeout=5)
        if r_img.returncode != 0:
            return False, ""
        sec = r_info.stdout.lower()
        mech = "oci-docker-seccomp-cgroups" if "seccomp" in sec else "oci-docker-cgroups-rlimit"
        if image == DEFAULT_OCI_IMAGE:
            _OCI_CACHE = (True, mech)
        return True, mech
    except Exception:
        return False, ""


def run_in_oci_container(
    argv: Sequence[str],
    *,
    ro_work_dir: Path,
    rw_out_dir: Optional[Path] = None,
    config: Optional[SandboxConfig] = None,
    extra_env: Optional[Dict[str, str]] = None,
    stdin_text: Optional[str] = None,
    workdir_is_rw: bool = False,
) -> SandboxResult:
    """Execute `argv` inside a real zero-network, read-only, cap-dropped, cgroup-limited OCI container.

    - `ro_work_dir` is mounted at `/work:ro` (the ONLY host directory visible; host `/etc/passwd`,
      host `/tmp`, and sibling temp directories literally do not exist inside the container!).
    - Optional `rw_out_dir` is mounted at `/out:rw` for strictly scoped output (e.g., Layer-A ETL).
    - Real kernel cgroups enforce `--memory`/`--memory-swap` and `--pids-limit`.
    """
    cfg = config or SandboxConfig()
    docker_bin = shutil.which("docker") or "/opt/homebrew/bin/docker"
    ok, mechanism = oci_runtime_status(cfg.oci_image)
    if not ok:
        raise RuntimeError(f"OCI sandbox image {cfg.oci_image!r} or Docker/Colima daemon unavailable")

    fsize_bytes = cfg.disk_quota_mb * 1024 * 1024
    cname = f"plumb_oci_{os.getpid()}_{int(time.time() * 1000000)}"

    # Always wrap `rw_out_dir` inside a `0o700` parent staging root (both macOS & Linux — closes !)
    # so the container's `0o777` `/out` mount point is NEVER world-accessible on the host filesystem.
    home_res = Path.home().resolve()
    oci_ephemeral_root: Optional[Path] = None
    # Validate `ro_work_dir` BEFORE mounting or staging with `followlinks=False` + `lstat`
    # so host symlinks, FIFOs, sockets, and device nodes inside `ro_work_dir` can NEVER be dereferenced into `/work`!
    ro_raw = Path(ro_work_dir)
    started_pre = datetime.now(timezone.utc)
    try:
        st_root = os.lstat(ro_raw)
        ro_invalid_reason: Optional[str] = None
        if stat.S_ISLNK(st_root.st_mode) or not stat.S_ISDIR(st_root.st_mode):
            ro_invalid_reason = "OCI_RO_WORK_SYMLINK_REJECTED"
    except OSError:
        ro_invalid_reason = "OCI_RO_WORK_SYMLINK_REJECTED"

    mount_ro = ro_raw.resolve() if ro_invalid_reason is None else ro_raw
    mount_rw: Optional[Path] = rw_out_dir.resolve() if rw_out_dir is not None else None
    # Always stage `ro_work_dir` into an immutable snapshot before container launch on ALL platforms
    # to eliminate host-directory TOCTOU races between verification staging and OCI bind-mounting.
    need_stage_ro = True
    need_stage_rw = mount_rw is not None

    def _reject_ro_work(reason: str) -> SandboxResult:
        if oci_ephemeral_root is not None:
            shutil.rmtree(oci_ephemeral_root, ignore_errors=True)
        now_dt = datetime.now(timezone.utc)
        msg_s = f"Blocked unsafe entry inside OCI ro_work_dir: {reason}"
        msg_b = msg_s.encode("utf-8")
        return SandboxResult(
            isolation_mechanism=mechanism,
            started_at_utc=started_pre.isoformat().replace("+00:00", "Z"),
            finished_at_utc=now_dt.isoformat().replace("+00:00", "Z"),
            duration_sec=0.0,
            exit_code=126,
            stdout="",
            stderr=msg_s,
            stdout_sha256=sha256_bytes(b""),
            stderr_sha256=sha256_bytes(msg_b),
            peak_rss_mb=0,
            enforced_limits={
                "cpu": True, "fsize": True, "nofile": True, "memory": True,
                "pids": True, "network": True, "mount_namespace": True, "default_deny_fs": True,
            },
            timed_out=False,
            escape_violations_detected=[reason],
            config=cfg,
        )

    if ro_invalid_reason is not None:
        return _reject_ro_work(ro_invalid_reason)

    # Walk `mount_ro` with `followlinks=False` + `lstat` on ALL platforms (rejects symlinks & special files fail-closed!)
    walk_ro_err = False
    def _on_ro_walk_err(_exc: OSError) -> None:
        nonlocal walk_ro_err
        walk_ro_err = True

    for walk_root, dirnames, filenames in os.walk(str(mount_ro), topdown=True, followlinks=False, onerror=_on_ro_walk_err):
        if walk_ro_err:
            return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
        for entry_name in list(dirnames) + list(filenames):
            ep = Path(walk_root) / entry_name
            try:
                st_e = os.lstat(ep)
            except OSError:
                return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
            if stat.S_ISLNK(st_e.st_mode):
                return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
            if not (stat.S_ISREG(st_e.st_mode) or stat.S_ISDIR(st_e.st_mode)):
                return _reject_ro_work("OCI_RO_WORK_SPECIAL_FILE_REJECTED")
    if walk_ro_err:
        return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")

    if need_stage_ro or need_stage_rw:
        if platform.system() == "Darwin":
            stage_base = home_res / ".cache" / "openclose_oci_stage"
            stage_base.mkdir(parents=True, exist_ok=True)
            os.chmod(stage_base, 0o700)
            oci_ephemeral_root = Path(tempfile.mkdtemp(prefix="oci_", dir=stage_base))
        else:
            oci_ephemeral_root = Path(tempfile.mkdtemp(prefix="plumb_oci_stage_"))
        os.chmod(oci_ephemeral_root, 0o700)
        if need_stage_ro:
            staged_ro = oci_ephemeral_root / "work"
            staged_ro.mkdir(parents=True, exist_ok=True)
            o_nofollow = getattr(os, "O_NOFOLLOW", 0)
            o_dir = getattr(os, "O_DIRECTORY", 0)
            o_nonblock = getattr(os, "O_NONBLOCK", 0)

            def _open_rel_ro_fd(root_p: Path, rel_parts: Tuple[str, ...]) -> int:
                cur_fd = os.open(str(root_p), os.O_RDONLY | o_dir | o_nofollow)
                try:
                    for comp in rel_parts[:-1]:
                        nxt_fd = os.open(comp, os.O_RDONLY | o_dir | o_nofollow, dir_fd=cur_fd)
                        os.close(cur_fd)
                        cur_fd = nxt_fd
                    leaf_fd = os.open(rel_parts[-1], os.O_RDONLY | o_nofollow | o_nonblock, dir_fd=cur_fd)
                finally:
                    os.close(cur_fd)
                return leaf_fd

            try:
                st_root_ro = os.lstat(mount_ro)
                if stat.S_ISLNK(st_root_ro.st_mode) or not stat.S_ISDIR(st_root_ro.st_mode):
                    return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
                for walk_root, dirnames, filenames in os.walk(str(mount_ro), topdown=True, followlinks=False, onerror=_on_ro_walk_err):
                    if walk_ro_err:
                        return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
                    st_wr = os.lstat(walk_root)
                    if stat.S_ISLNK(st_wr.st_mode) or not stat.S_ISDIR(st_wr.st_mode):
                        return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
                    rel_dir = Path(walk_root).relative_to(mount_ro)
                    dst_dir = staged_ro / rel_dir
                    dst_dir.mkdir(parents=True, exist_ok=True)
                    for dname in dirnames:
                        sp_d = Path(walk_root) / dname
                        st_d = os.lstat(sp_d)
                        if stat.S_ISLNK(st_d.st_mode) or not stat.S_ISDIR(st_d.st_mode):
                            return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
                        (dst_dir / dname).mkdir(parents=True, exist_ok=True)
                    for fname in filenames:
                        rel_f = (rel_dir / fname) if str(rel_dir) != "." else Path(fname)
                        fd_r = _open_rel_ro_fd(mount_ro, rel_f.parts)
                        try:
                            st_fd = os.fstat(fd_r)
                            if not stat.S_ISREG(st_fd.st_mode):
                                return _reject_ro_work("OCI_RO_WORK_TOCTOU_SWAP_REJECTED")
                            with open(dst_dir / fname, "wb") as fh_w:
                                while True:
                                    buf = os.read(fd_r, 1024 * 1024)
                                    if not buf:
                                        break
                                    fh_w.write(buf)
                            os.chmod(dst_dir / fname, 0o444)
                        finally:
                            os.close(fd_r)
                for walk_root_ro, dirnames_ro, _ in os.walk(str(staged_ro), topdown=False, followlinks=False):
                    for dname_ro in dirnames_ro:
                        os.chmod(Path(walk_root_ro) / dname_ro, 0o555)
                os.chmod(staged_ro, 0o555)
            except OSError:
                return _reject_ro_work("OCI_RO_WORK_SYMLINK_REJECTED")
            mount_ro = staged_ro
        if need_stage_rw:
            staged_rw = oci_ephemeral_root / "out"
            staged_rw.mkdir(parents=True, exist_ok=True)
            if workdir_is_rw:
                shutil.copytree(mount_ro, staged_rw, dirs_exist_ok=True)
                for _wr_rw, _dn_rw, _fn_rw in os.walk(str(staged_rw), followlinks=False):
                    for _d_rw in _dn_rw:
                        os.chmod(Path(_wr_rw) / _d_rw, 0o777)
                    for _f_rw in _fn_rw:
                        os.chmod(Path(_wr_rw) / _f_rw, 0o666)
            elif rw_out_dir is not None and rw_out_dir.is_dir():
                # Mirror empty parent subdirectories (e.g., `Sub/` for `lean -o /out/Sub/Mod.olean`) cleanly into `staged_rw`
                for _wr_o, _dn_o, _ in os.walk(str(rw_out_dir), followlinks=False):
                    _rel_o = Path(_wr_o).relative_to(rw_out_dir)
                    for _d_o in _dn_o:
                        _dst_sub = staged_rw / _rel_o / _d_o
                        _dst_sub.mkdir(parents=True, exist_ok=True)
                        os.chmod(_dst_sub, 0o777)
            mount_rw = staged_rw

    oci_peak_rss_mb = 0
    _handed_to_async_cleanup = False
    try:
        eff_oci_wdir = "/out" if (workdir_is_rw and mount_rw is not None) else "/work"
        create_cmd: List[str] = [
            docker_bin, "run", "-d",
            "--name", cname,
            "--network", "none",
            "--read-only",
            "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges:true",
            "--memory", f"{cfg.memory_limit_mb}m",
            "--memory-swap", f"{cfg.memory_limit_mb}m",
            "--pids-limit", str(cfg.pids_limit + 1),
            "--cpus", "2",
            "--ulimit", f"cpu={cfg.cpu_limit_sec}:{cfg.cpu_limit_sec + 1}",
            "--ulimit", f"fsize={fsize_bytes}:{fsize_bytes}",
            "--ulimit", "nofile=512:512",
            "--tmpfs", f"/tmp:rw,noexec,nosuid,nodev,mode=1733,size={cfg.disk_quota_mb}m",
            "-v", f"{str(mount_ro)}:/work:ro",
            "-w", eff_oci_wdir,
            "-e", "HOME=/tmp",
            "-e", "TMPDIR=/tmp",
            "-e", "OPENCLOSE_SANDBOX=1",
            "-e", "OPENCLOSE_OCI=1",
            "-e", "OPENBLAS_NUM_THREADS=1",
            "-e", "OMP_NUM_THREADS=1",
            "-e", "MKL_NUM_THREADS=1",
            "-e", "NUMEXPR_NUM_THREADS=1",
        ]
        if mount_rw is not None:
            mount_rw.mkdir(parents=True, exist_ok=True)
            os.chmod(mount_rw, 0o777)
            create_cmd.extend(["-v", f"{str(mount_rw)}:/out:rw"])
        if extra_env:
            for k, v in extra_env.items():
                if k not in ALLOWED_EXTRA_ENV_KEYS:
                    continue
                create_cmd.extend(["-e", f"{k}={v}"])
        # Run an idle unprivileged `sleep infinity` PID 1 holding the cgroup open,
        # execute untrusted `argv` directly via `docker exec` (ZERO wrapper / ZERO secret tag in argv/stderr!),
        # then read kernel-owned `/sys/fs/cgroup/memory.peak` & `memory.events` out-of-band via a second `docker exec`!
        create_cmd.extend([cfg.oci_image, "sleep", "infinity"])

        started_dt = datetime.now(timezone.utc)
        t0 = time.monotonic()
        timed_out = False
        stdout_b = b""
        stderr_b = b""
        oci_stdout_sha: Optional[str] = None
        oci_stderr_sha: Optional[str] = None
        exit_code = -1
        oom_killed = False
        container_created = False

        try:
            r_create = subprocess.run(create_cmd, capture_output=True, timeout=15)
            out_quota_exceeded = False
            if r_create.returncode != 0:
                stderr_b = r_create.stderr
                exit_code = int(r_create.returncode)
                subprocess.run([docker_bin, "rm", "-f", cname], capture_output=True, timeout=5)
            else:
                container_created = True
                if True:
                    exec_cmd = [docker_bin, "exec"]
                    if stdin_text is not None:
                        exec_cmd.append("-i")
                    exec_cmd.append(cname)
                    exec_cmd.extend(argv)
                    proc = subprocess.Popen(
                        exec_cmd,
                        stdin=subprocess.PIPE if stdin_text is not None else subprocess.DEVNULL,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                    )
                    import hashlib as _hl_sbx
                    _MAX_OCI_CAPTURE = 16 * 1024 * 1024
                    out_buf: List[bytes] = []
                    err_buf: List[bytes] = []
                    out_hasher = _hl_sbx.sha256()
                    err_hasher = _hl_sbx.sha256()
                    oci_capture_exceeded = [False]

                    def _drain_pipe(pipe: Any, sink: List[bytes], hasher: Any) -> None:
                        total = 0
                        try:
                            while True:
                                chunk = pipe.read(65536)
                                if not chunk:
                                    break
                                hasher.update(chunk)
                                if total < _MAX_OCI_CAPTURE:
                                    keep = chunk[: _MAX_OCI_CAPTURE - total]
                                    sink.append(keep)
                                    total += len(keep)
                                    if len(keep) < len(chunk):
                                        oci_capture_exceeded[0] = True
                                else:
                                    oci_capture_exceeded[0] = True
                        except Exception:
                            pass
                        finally:
                            try:
                                pipe.close()
                            except Exception:
                                pass

                    t_out = threading.Thread(target=_drain_pipe, args=(proc.stdout, out_buf, out_hasher), daemon=True)
                    t_err = threading.Thread(target=_drain_pipe, args=(proc.stderr, err_buf, err_hasher), daemon=True)
                    t_out.start()
                    t_err.start()
                    if stdin_text is not None and proc.stdin is not None:
                        try:
                            proc.stdin.write(stdin_text.encode("utf-8"))
                        except Exception:
                            pass
                        finally:
                            try:
                                proc.stdin.close()
                            except Exception:
                                pass
                    try:
                        exit_code = int(proc.wait(timeout=cfg.wall_timeout_sec))
                    except subprocess.TimeoutExpired:
                        timed_out = True
                        subprocess.run([docker_bin, "kill", cname], capture_output=True, timeout=5)
                        try:
                            proc.kill()
                        except Exception:
                            pass
                        proc.wait(timeout=5)
                        exit_code = -signal.SIGKILL
                    t_out.join(timeout=3.0)
                    t_err.join(timeout=3.0)
                    stdout_b = b"".join(out_buf)
                    stderr_b = b"".join(err_buf)
                    oci_stdout_sha = out_hasher.hexdigest()
                    oci_stderr_sha = err_hasher.hexdigest()
                    if oci_capture_exceeded[0]:
                        out_quota_exceeded = True

                    # Out-of-band host-side kernel cgroup telemetry read BEFORE container removal!
                    cgroup_oom_checked = False
                    if not timed_out:
                        try:
                            r_cg = subprocess.run(
                                [docker_bin, "exec", cname, "/bin/cat", "/sys/fs/cgroup/memory.peak", "/sys/fs/cgroup/memory.events"],
                                capture_output=True,
                                text=True,
                                timeout=5,
                            )
                            if r_cg.returncode == 0:
                                cg_lines = r_cg.stdout.strip().splitlines()
                                if cg_lines and cg_lines[0].strip().isdigit():
                                    mem_bytes = int(cg_lines[0].strip())
                                    if mem_bytes > 0:
                                        oci_peak_rss_mb = max(1, int(round(mem_bytes / (1024 * 1024))))
                                for cg_ln in cg_lines[1:]:
                                    if cg_ln.startswith("oom_kill "):
                                        cgroup_oom_checked = True
                                        try:
                                            if int(cg_ln.split()[1]) > 0:
                                                oom_killed = True
                                        except (IndexError, ValueError):
                                            pass
                            else:
                                # Fallback for cgroup v1 hosts
                                r_v1 = subprocess.run(
                                    [docker_bin, "exec", cname, "/bin/cat", "/sys/fs/cgroup/memory/memory.max_usage_in_bytes"],
                                    capture_output=True,
                                    text=True,
                                    timeout=5,
                                )
                                if r_v1.returncode == 0 and r_v1.stdout.strip().isdigit():
                                    mem_bytes = int(r_v1.stdout.strip())
                                    if mem_bytes > 0:
                                        oci_peak_rss_mb = max(1, int(round(mem_bytes / (1024 * 1024))))
                        except Exception:
                            pass
                    if timed_out or not cgroup_oom_checked or exit_code in (125, 126, 127, 137, -9):
                        try:
                            r_insp = subprocess.run(
                                [docker_bin, "inspect", "--format", "{{.State.OOMKilled}}|{{.State.Error}}|{{.State.ExitCode}}", cname],
                                capture_output=True,
                                text=True,
                                timeout=5,
                            )
                            if r_insp.returncode == 0:
                                parts = r_insp.stdout.strip().split("|", 2)
                                if parts and parts[0].strip().lower() == "true":
                                    oom_killed = True
                                if len(parts) >= 2 and parts[1].strip():
                                    stderr_b = stderr_b + f"\n[oci-state-error] {parts[1].strip()}".encode("utf-8")
                        except Exception:
                            pass
                    if exit_code == 137 and not timed_out and not cgroup_oom_checked:
                        oom_killed = True
        finally:
            # Always terminate and remove the container BEFORE auditing/copying `mount_rw` on the host
            # so no background container process can race/swap intermediate directories during host copy-out.
            if container_created:
                subprocess.run([docker_bin, "rm", "-f", cname], capture_output=True, timeout=15)
                container_created = False

        # Inspect mount_rw root and every descendant without following symlinks, enforcing
        # fail-closed error handling, permissions, total-byte/file-count quotas, and O_NOFOLLOW before copy.
        symlink_escape_found = False
        max_out_bytes = cfg.disk_quota_mb * 1024 * 1024
        max_out_files = 256
        if mount_rw is not None and mount_rw.exists():
            import stat as _stat

            def _on_walk_err(_exc: OSError) -> None:
                nonlocal symlink_escape_found
                symlink_escape_found = True

            try:
                root_st = os.lstat(mount_rw)
                if _stat.S_ISLNK(root_st.st_mode) or not _stat.S_ISDIR(root_st.st_mode) or (root_st.st_mode & 0o500) != 0o500:
                    symlink_escape_found = True
            except OSError:
                symlink_escape_found = True

            total_out_bytes = 0
            total_out_files = 0
            if not symlink_escape_found:
                for walk_root, dirnames, filenames in os.walk(str(mount_rw), followlinks=False, onerror=_on_walk_err):
                    for entry_name in list(dirnames) + list(filenames):
                        ep = Path(walk_root) / entry_name
                        try:
                            st_l = os.lstat(ep)
                        except OSError:
                            symlink_escape_found = True
                            break
                        if _stat.S_ISLNK(st_l.st_mode) or not (_stat.S_ISREG(st_l.st_mode) or _stat.S_ISDIR(st_l.st_mode)):
                            symlink_escape_found = True
                            break
                        if _stat.S_ISDIR(st_l.st_mode):
                            if (st_l.st_mode & 0o500) != 0o500:
                                symlink_escape_found = True
                                break
                            total_out_files += 1
                            if total_out_files > max_out_files:
                                out_quota_exceeded = True
                                break
                        elif _stat.S_ISREG(st_l.st_mode):
                            if (st_l.st_mode & 0o400) != 0o400:
                                symlink_escape_found = True
                                break
                            total_out_files += 1
                            total_out_bytes += max(0, int(st_l.st_size))
                            if total_out_files > max_out_files or total_out_bytes > max_out_bytes:
                                out_quota_exceeded = True
                                break
                    if symlink_escape_found or out_quota_exceeded:
                        break

            def _restore_and_purge_rw() -> None:
                if not mount_rw.is_symlink():
                    try:
                        os.chmod(mount_rw, 0o700)
                    except OSError:
                        pass
                for walk_root, dirnames, filenames in os.walk(str(mount_rw), followlinks=False):
                    for dname in dirnames:
                        dp = Path(walk_root) / dname
                        if not dp.is_symlink():
                            try:
                                os.chmod(dp, 0o700)
                            except OSError:
                                pass
                    for fname in filenames:
                        fp = Path(walk_root) / fname
                        if not fp.is_symlink():
                            try:
                                os.chmod(fp, 0o600)
                            except OSError:
                                pass
                try:
                    for child in list(mount_rw.iterdir()):
                        if child.is_symlink() or child.is_file():
                            child.unlink(missing_ok=True)
                        elif child.is_dir():
                            shutil.rmtree(child, ignore_errors=True)
                except OSError:
                    pass

            if symlink_escape_found or out_quota_exceeded:
                _restore_and_purge_rw()
            elif need_stage_rw and rw_out_dir is not None:
                rw_out_dir.mkdir(parents=True, exist_ok=True)
                o_nofollow = getattr(os, "O_NOFOLLOW", 0)
                o_dir = getattr(os, "O_DIRECTORY", 0)
                o_nonblock = getattr(os, "O_NONBLOCK", 0)
                copied_bytes = 0
                try:
                    for walk_root, dirnames, filenames in os.walk(str(mount_rw), followlinks=False, onerror=_on_walk_err):
                        if symlink_escape_found or out_quota_exceeded:
                            break
                        rel_dir = Path(walk_root).relative_to(mount_rw)
                        target_dir = rw_out_dir / rel_dir
                        target_dir.mkdir(parents=True, exist_ok=True)
                        for fname in filenames:
                            rel_f = (rel_dir / fname) if str(rel_dir) != "." else Path(fname)
                            dst_p = target_dir / fname
                            cur_fd = os.open(str(mount_rw), os.O_RDONLY | o_dir | o_nofollow)
                            try:
                                for comp in rel_f.parts[:-1]:
                                    nxt_fd = os.open(comp, os.O_RDONLY | o_dir | o_nofollow, dir_fd=cur_fd)
                                    os.close(cur_fd)
                                    cur_fd = nxt_fd
                                fd = os.open(rel_f.parts[-1], os.O_RDONLY | o_nofollow | o_nonblock, dir_fd=cur_fd)
                            finally:
                                os.close(cur_fd)
                            try:
                                st_rw_fd = os.fstat(fd)
                                if not _stat.S_ISREG(st_rw_fd.st_mode):
                                    symlink_escape_found = True
                                    break
                                with open(dst_p, "wb") as out_fh:
                                    while True:
                                        chunk = os.read(fd, 1024 * 1024)
                                        if not chunk:
                                            break
                                        copied_bytes += len(chunk)
                                        if copied_bytes > max_out_bytes:
                                            out_quota_exceeded = True
                                            break
                                        out_fh.write(chunk)
                            finally:
                                os.close(fd)
                            if out_quota_exceeded:
                                dst_p.unlink(missing_ok=True)
                                break
                    if symlink_escape_found or out_quota_exceeded:
                        _restore_and_purge_rw()
                except OSError:
                    symlink_escape_found = True
                    _restore_and_purge_rw()
    finally:
        if container_created or oci_ephemeral_root is not None:
            _schedule_oci_teardown(docker_bin, cname, container_created, oci_ephemeral_root, mount_rw)

    dur = time.monotonic() - t0
    finished_dt = datetime.now(timezone.utc)
    stdout_s = stdout_b.decode("utf-8", errors="replace")
    stderr_s = stderr_b.decode("utf-8", errors="replace")
    cpu_rlimit_exceeded = (exit_code == -signal.SIGXCPU or exit_code == 128 + signal.SIGXCPU)
    if cpu_rlimit_exceeded:
        timed_out = True
    violations = detect_escape_violations(
        exit_code,
        stdout_s,
        stderr_s,
        oom_killed=oom_killed,
        mount_namespaced=True,
    )
    if symlink_escape_found:
        if "OCI_SYMLINK_ESCAPE_BLOCKED" not in violations:
            violations.append("OCI_SYMLINK_ESCAPE_BLOCKED")
        if exit_code == 0:
            exit_code = 1
    if out_quota_exceeded:
        if "DISK_QUOTA_RLIMIT_EXCEEDED" not in violations:
            violations.append("DISK_QUOTA_RLIMIT_EXCEEDED")
        if exit_code == 0:
            exit_code = 1

    return SandboxResult(
        isolation_mechanism=mechanism,
        started_at_utc=started_dt.isoformat().replace("+00:00", "Z"),
        finished_at_utc=finished_dt.isoformat().replace("+00:00", "Z"),
        duration_sec=dur,
        exit_code=exit_code,
        stdout=stdout_s,
        stderr=stderr_s,
        stdout_sha256=oci_stdout_sha or sha256_bytes(stdout_b),
        stderr_sha256=oci_stderr_sha or sha256_bytes(stderr_b),
        peak_rss_mb=oci_peak_rss_mb,
        enforced_limits={
            "cpu": True,
            "fsize": True,
            "nofile": True,
            "memory": True,
            "pids": True,
            "network": True,
            "mount_namespace": True,
            "default_deny_fs": True,
        },
        timed_out=timed_out,
        cpu_rlimit_exceeded=cpu_rlimit_exceeded,
        escape_violations_detected=violations,
        config=cfg,
    )


_OCI_TEARDOWN_POOL: Optional[Any] = None
_OCI_TEARDOWN_LOCK = threading.Lock()


def _cleanup_oci_resources(
    docker_bin: str,
    cname: str,
    has_container: bool,
    ephem_root: Optional[Path],
    rw_dir: Optional[Path],
) -> None:
    if has_container:
        try:
            subprocess.run([docker_bin, "rm", "-f", cname], capture_output=True, timeout=15)
        except Exception:
            pass
    if ephem_root is not None:
        if not ephem_root.is_symlink():
            try:
                os.chmod(ephem_root, 0o700)
            except OSError:
                pass
        if rw_dir is not None and rw_dir.exists() and not rw_dir.is_symlink():
            try:
                os.chmod(rw_dir, 0o700)
            except OSError:
                pass
        for walk_root, dirnames, filenames_clean in os.walk(str(ephem_root), followlinks=False):
            for dname in dirnames:
                dp = Path(walk_root) / dname
                if not dp.is_symlink():
                    try:
                        os.chmod(dp, 0o700)
                    except OSError:
                        pass
            for fname_c in filenames_clean:
                fp_c = Path(walk_root) / fname_c
                if not fp_c.is_symlink():
                    try:
                        os.chmod(fp_c, 0o600)
                    except OSError:
                        pass
        shutil.rmtree(ephem_root, ignore_errors=True)


def _schedule_oci_teardown(
    docker_bin: str,
    cname: str,
    has_container: bool,
    ephem_root: Optional[Path],
    rw_dir: Optional[Path],
) -> None:
    global _OCI_TEARDOWN_POOL
    if not has_container and ephem_root is None:
        return
    try:
        with _OCI_TEARDOWN_LOCK:
            if _OCI_TEARDOWN_POOL is None:
                import atexit
                import concurrent.futures as _cf_oci_td

                pool = _cf_oci_td.ThreadPoolExecutor(max_workers=4, thread_name_prefix="plumb_oci_rm")
                atexit.register(pool.shutdown, True)
                _OCI_TEARDOWN_POOL = pool
            _OCI_TEARDOWN_POOL.submit(_cleanup_oci_resources, docker_bin, cname, has_container, ephem_root, rw_dir)
    except Exception:
        _cleanup_oci_resources(docker_bin, cname, has_container, ephem_root, rw_dir)


def _build_clean_env(ephemeral_tmp: Path, config: SandboxConfig) -> Dict[str, str]:
    """Construct a secret-free environment dictionary for host OS sandboxed execution."""
    elan_bin = Path.home() / ".elan" / "bin"
    venv_bin = PLUMB_ROOT / ".venv" / "bin"
    tools_bin = PLUMB_ROOT / ".tools"
    path_parts = [
        str(venv_bin),
        str(tools_bin),
        "/Library/Frameworks/Python.framework/Versions/3.10/bin",
        "/opt/homebrew/bin",
        "/usr/local/bin",
        "/usr/bin",
        "/bin",
    ]
    if config.allow_lean_toolchain and elan_bin.exists():
        path_parts.insert(0, str(elan_bin))
    if config.allow_lean_toolchain and config.lean_toolchain:
        tc_dir = config.lean_toolchain.replace("/", "--").replace(":", "---")
        tc_bin = Path.home() / ".elan" / "toolchains" / tc_dir / "bin"
        if tc_bin.exists():
            path_parts.insert(0, str(tc_bin))

    env: Dict[str, str] = {
        "PATH": ":".join(path_parts),
        "HOME": str(ephemeral_tmp),
        "TMPDIR": str(ephemeral_tmp),
        "TEMP": str(ephemeral_tmp),
        "TMP": str(ephemeral_tmp),
        "LANG": "en_US.UTF-8",
        "LC_ALL": "en_US.UTF-8",
        "PYTHONDONTWRITEBYTECODE": "1",
        "OPENCLOSE_SANDBOX": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "OMP_NUM_THREADS": "1",
        "VECLIB_MAXIMUM_THREADS": "1",
        "MKL_NUM_THREADS": "1",
        "NUMEXPR_NUM_THREADS": "1",
        "NO_PROXY": "*",
        "HTTP_PROXY": "http://127.0.0.1:0",
        "HTTPS_PROXY": "http://127.0.0.1:0",
    }
    if config.allow_lean_toolchain:
        elan_home = Path.home() / ".elan"
        if elan_home.exists():
            env["ELAN_HOME"] = str(elan_home)
            if config.lean_toolchain:
                tc_dir = config.lean_toolchain.replace("/", "--").replace(":", "---")
                tc_root = elan_home / "toolchains" / tc_dir
                if tc_root.exists():
                    env["LEAN_SYSROOT"] = str(tc_root)
        env["ELAN_TOOLCHAIN"] = config.lean_toolchain
    return env


_RLIMIT_EXEC_CACHE: Optional[Optional[str]] = None


def _resolve_rlimit_exec_bin() -> Optional[str]:
    """Return path to SHA-verified native `.tools/plumb_rlimit_exec` helper (re-verifying stat-cached binary & source SHA-256 on every call)."""
    from plumb_engine.provenance import sha256_file_stat_cached

    bin_p = PLUMB_ROOT / ".tools" / "plumb_rlimit_exec"
    src_p = PLUMB_ROOT / "scripts" / "sandbox" / "plumb_rlimit_exec.c"
    sha_p = PLUMB_ROOT / ".tools" / "plumb_rlimit_exec.src.sha256"
    bin_sha_p = PLUMB_ROOT / ".tools" / "plumb_rlimit_exec.bin.sha256"
    try:
        if (
            bin_p.is_file()
            and not bin_p.is_symlink()
            and os.access(bin_p, os.X_OK)
            and src_p.is_file()
            and sha_p.is_file()
            and bin_sha_p.is_file()
            and sha_p.read_text(encoding="utf-8").strip() == sha256_file_stat_cached(src_p)
            and bin_sha_p.read_text(encoding="utf-8").strip() == sha256_file_stat_cached(bin_p)
        ):
            return str(bin_p.resolve())
    except Exception:
        pass
    return None


def _make_rlimit_preexec(config: SandboxConfig):
    def _preexec() -> None:
        os.setsid()
        resource.setrlimit(resource.RLIMIT_CPU, (config.cpu_limit_sec, config.cpu_limit_sec))
        fsize_bytes = config.disk_quota_mb * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_FSIZE, (fsize_bytes, fsize_bytes))
        try:
            _soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
            target = min(512, hard) if hard != resource.RLIM_INFINITY else 512
            resource.setrlimit(resource.RLIMIT_NOFILE, (target, target))
        except Exception:
            pass
        if platform.system() == "Linux":
            mem_bytes = config.memory_limit_mb * 1024 * 1024
            if hasattr(resource, "RLIMIT_AS"):
                _s_as, h_as = resource.getrlimit(resource.RLIMIT_AS)
                t_as = min(mem_bytes, h_as) if h_as != resource.RLIM_INFINITY else mem_bytes
                resource.setrlimit(resource.RLIMIT_AS, (t_as, t_as))
            if hasattr(resource, "RLIMIT_NPROC"):
                _s_np, h_np = resource.getrlimit(resource.RLIMIT_NPROC)
                t_np = min(config.pids_limit, h_np) if h_np != resource.RLIM_INFINITY else config.pids_limit
                resource.setrlimit(resource.RLIMIT_NPROC, (t_np, t_np))
    return _preexec


def _linux_rlimit_enforceable(rlim_const: Optional[int]) -> bool:
    if rlim_const is None or platform.system() != "Linux":
        return False
    try:
        _soft, hard = resource.getrlimit(rlim_const)
        return hard == resource.RLIM_INFINITY or int(hard) > 0
    except Exception:
        return False


def run_sandboxed(
    argv: Sequence[str],
    *,
    cwd: Path,
    config: Optional[SandboxConfig] = None,
    ephemeral_tmp: Optional[Path] = None,
    extra_env: Optional[Dict[str, str]] = None,
    stdin_text: Optional[str] = None,
    allowed_ro_dirs: Sequence[Path] = (),
    writable_dir: Optional[Path] = None,
) -> SandboxResult:
    """Execute `argv` inside zero-network OCI container (when `prefer_oci=True` and compatible/live) or strict Seatbelt/bwrap."""
    cfg = config or SandboxConfig()
    cwd_res = Path(cwd).resolve()
    wdir_res = Path(writable_dir).resolve() if writable_dir is not None else None

    def _fail_closed_oci(reason_code: str, detail: str) -> SandboxResult:
        now_s = datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
        err_b = detail.encode("utf-8", errors="replace")
        # Untrusted code NEVER executed (`none-static-precheck`), so network & FS stayed 100% isolated
        # and `to_sandbox_metadata()` conforms cleanly to `execution-receipt-v1.json`!
        return SandboxResult(
            isolation_mechanism="none-static-precheck",
            started_at_utc=now_s,
            finished_at_utc=now_s,
            duration_sec=0.0,
            exit_code=126,
            stdout="",
            stderr=detail,
            stdout_sha256=sha256_bytes(b""),
            stderr_sha256=sha256_bytes(err_b),
            peak_rss_mb=0,
            enforced_limits={
                "cpu": False, "fsize": False, "nofile": False, "memory": False,
                "pids": False, "network": True, "mount_namespace": False, "default_deny_fs": True,
            },
            timed_out=False,
            escape_violations_detected=[reason_code],
            config=cfg,
        )

    eff_require_oci = bool(
        cfg.require_oci
        or os.environ.get("OPENCLOSE_REQUIRE_OCI", "").strip().lower() in ("1", "true", "yes")
    )
    if (cfg.prefer_oci or eff_require_oci) and not cfg.allow_lean_toolchain:
        has_host_only_ro = bool(allowed_ro_dirs or cfg.extra_readonly_paths)
        ephem_res = Path(ephemeral_tmp).resolve() if ephemeral_tmp is not None else None
        eff_wdir_oci = wdir_res if wdir_res is not None else ephem_res
        wdir_is_cwd_oci = bool(eff_wdir_oci is not None and eff_wdir_oci == cwd_res)
        cwd_mount_prefix = "/out" if wdir_is_cwd_oci else "/work"
        oci_argv: List[str] = []
        host_path_unmapped = False
        for idx_tok, tok in enumerate(argv):
            s = str(tok)
            base_name = os.path.basename(s)
            if idx_tok == 0:
                if base_name in ("python", "python3", "python3.10", "python3.11", "python3.12"):
                    oci_argv.append("python3")
                    continue
                if base_name == "lrat-check":
                    oci_argv.append("/usr/local/bin/lrat-check")
                    continue
                if base_name in ("drat-trim", "drat-trim-bin"):
                    oci_argv.append("/usr/local/bin/drat-trim")
                    continue
                if base_name == "z3":
                    oci_argv.append("z3")
                    continue
                if base_name in ("lean", "leanchecker", "nanoda_bin", "exportshard", "plumb_cst_gate", "plumb_kernel_tcb", "plumb_inspect"):
                    oci_argv.append(base_name)
                    continue
                if s.startswith("/") and base_name not in ("sh", "bash"):
                    host_path_unmapped = True
                    oci_argv.append(s)
                    continue
            if s.startswith(str(cwd_res) + os.sep):
                oci_argv.append(f"{cwd_mount_prefix}/" + s[len(str(cwd_res)) + 1 :])
            elif s == str(cwd_res):
                oci_argv.append(cwd_mount_prefix)
            elif eff_wdir_oci is not None and s.startswith(str(eff_wdir_oci) + os.sep):
                oci_argv.append("/out/" + s[len(str(eff_wdir_oci)) + 1 :])
            elif eff_wdir_oci is not None and s == str(eff_wdir_oci):
                oci_argv.append("/out")
            elif s.startswith("/") and not s.startswith(("/usr/", "/bin/", "/lib/", "/tmp/", "/work", "/out", "/dev/")):
                host_path_unmapped = True
                oci_argv.append(s)
            else:
                oci_argv.append(s)

        oci_ok, oci_msg = oci_runtime_status(cfg.oci_image)
        if eff_require_oci and (not oci_ok or has_host_only_ro or host_path_unmapped):
            return _fail_closed_oci(
                "OCI_REQUIRED_UNAVAILABLE",
                f"require_oci=True refused fallback: oci_ok={oci_ok} ({oci_msg}), host_only_ro={has_host_only_ro}, unmapped_host_arg={host_path_unmapped}",
            )
        if oci_ok and not has_host_only_ro and not host_path_unmapped:
            return run_in_oci_container(
                oci_argv,
                ro_work_dir=cwd_res,
                rw_out_dir=eff_wdir_oci,
                config=cfg,
                extra_env=extra_env,
                stdin_text=stdin_text,
                workdir_is_rw=wdir_is_cwd_oci,
            )
    elif eff_require_oci and cfg.allow_lean_toolchain:
        return _fail_closed_oci("OCI_REQUIRED_UNAVAILABLE", "require_oci=True cannot run host Lean toolchain outside container")
    owns_tmp = ephemeral_tmp is None
    tmp_dir = Path(tempfile.mkdtemp(prefix="plumb_sbx_")) if owns_tmp else Path(ephemeral_tmp)
    tmp_dir.mkdir(parents=True, exist_ok=True)

    ro_dirs: List[Path] = [Path(cwd)] + [Path(p) for p in allowed_ro_dirs] + [Path(p) for p in cfg.extra_readonly_paths]
    writable_dirs: List[Path] = [Path(writable_dir)] if writable_dir is not None else []

    sys_name = platform.system()
    sandbox_exec_bin = shutil.which("sandbox-exec") or ("/usr/bin/sandbox-exec" if Path("/usr/bin/sandbox-exec").exists() else None)
    bwrap_bin = shutil.which("bwrap")

    final_argv: List[str]
    mechanism: str
    enforced_limits: Dict[str, bool]
    env_tmp_dir: Path = tmp_dir

    use_posix_spawn_rlimit = False
    if sys_name == "Darwin" and sandbox_exec_bin:
        mechanism = "macos-sandbox-exec-rlimit"
        profile = build_macos_seatbelt_profile(
            tmp_dir,
            allowed_ro_dirs=ro_dirs,
            writable_dirs=writable_dirs,
            allow_lean_toolchain=cfg.allow_lean_toolchain,
            allow_uname_hostname=cfg.allow_uname_hostname,
        )
        rlim_bin = _resolve_rlimit_exec_bin()
        if rlim_bin is None:
            if owns_tmp:
                shutil.rmtree(tmp_dir, ignore_errors=True)
            return _fail_closed_oci(
                "RLIMIT_HELPER_INTEGRITY_FAILED",
                "Native `.tools/plumb_rlimit_exec` missing or failed SHA-256 sidecar verification (fail-closed; no silent fallback)",
            )
        fsize_bytes = max(1, int(cfg.disk_quota_mb)) * 1024 * 1024
        final_argv = [
            sandbox_exec_bin,
            "-p",
            profile,
            rlim_bin,
            str(max(1, int(cfg.cpu_limit_sec))),
            str(fsize_bytes),
            "512",
            *argv,
        ]
        use_posix_spawn_rlimit = True
        # Truthful platform attestation: macOS Seatbelt enforces strict default-deny FS, network, CPU, FSIZE, NOFILE,
        # but macOS does NOT enforce per-child RLIMIT_AS or per-process RLIMIT_NPROC (use OCI container for those!).
        enforced_limits = {
            "cpu": True,
            "fsize": True,
            "nofile": True,
            "memory": False,
            "pids": False,
            "network": True,
            "mount_namespace": False,
            "default_deny_fs": True,
        }
    elif sys_name == "Linux" and bwrap_bin:
        mechanism = "bubblewrap-namespaces-rlimit"
        tmp_resolved = str(tmp_dir.resolve())
        writable_resolved = str(writable_dir.resolve()) if writable_dir is not None else None
        # Genuine read-only minimal default-deny rootfs:
        # `--new-session`, bounded `--size` on `--tmpfs /` & `--tmpfs /tmp`, explicit runtime `--ro-bind`s only,
        # and `--remount-ro /` after constructing mountpoints so `/` and `/etc` are strictly EROFS!
        tmp_quota_bytes = max(1, int(cfg.disk_quota_mb)) * 1024 * 1024
        bwrap_args = [
            bwrap_bin,
            "--unshare-all",
            "--die-with-parent",
            "--new-session",
            "--size", "1048576",
            "--tmpfs", "/",
            "--dev", "/dev",
            "--proc", "/proc",
            "--size", str(tmp_quota_bytes),
            "--tmpfs", "/tmp",
        ]
        sys_roots = ("/usr", "/bin", "/lib", "/lib64", "/sbin")
        for sys_ro in (
            *sys_roots,
            "/etc/alternatives",
            "/etc/ld.so.cache",
            "/etc/ld.so.conf",
            "/etc/ld.so.conf.d",
            "/etc/ssl",
            "/etc/ca-certificates",
        ):
            if os.path.lexists(sys_ro):
                if os.path.islink(sys_ro):
                    bwrap_args.extend(["--symlink", os.readlink(sys_ro), sys_ro])
                else:
                    bwrap_args.extend(["--ro-bind", sys_ro, sys_ro])
        runtime_ro: List[Path] = [Path(sys.prefix)]
        for local_ro in (PLUMB_ROOT / ".venv", PLUMB_ROOT / ".tools"):
            if local_ro.exists():
                runtime_ro.append(local_ro)
        if cfg.allow_lean_toolchain:
            elan_dir = Path.home() / ".elan"
            if elan_dir.exists():
                runtime_ro.append(elan_dir)
        seen_ro: set[str] = set(sys_roots)
        for rd in [*runtime_ro, *ro_dirs]:
            rp = str(rd.resolve())
            if rp == "/" or rp == tmp_resolved or rp.startswith(tmp_resolved + os.sep):
                continue
            if writable_resolved and (rp == writable_resolved or rp.startswith(writable_resolved + os.sep)):
                continue
            if rp in seen_ro or any(rp.startswith(sr + os.sep) for sr in sys_roots):
                continue
            seen_ro.add(rp)
            if os.path.exists(rp):
                bwrap_args.extend(["--ro-bind", rp, rp])
        if owns_tmp:
            # Do NOT `--bind` a host directory over bounded `--size <quota> --tmpfs /tmp`!
            # Point HOME/TMPDIR/TEMP/TMP directly to quota-enforced `/tmp` so BOTH `/tmp` and `$TMPDIR` enforce ENOSPC(28).
            env_tmp_dir = Path("/tmp")
        else:
            bwrap_args.extend(["--bind", tmp_resolved, tmp_resolved])
        if writable_resolved and (owns_tmp or writable_resolved != tmp_resolved):
            bwrap_args.extend(["--bind", writable_resolved, writable_resolved])
        bwrap_args.extend(["--remount-ro", "/", "--chdir", str(cwd.resolve())])
        final_argv = [*bwrap_args, *argv]
        has_as = _linux_rlimit_enforceable(getattr(resource, "RLIMIT_AS", None))
        has_nproc = _linux_rlimit_enforceable(getattr(resource, "RLIMIT_NPROC", None))
        enforced_limits = {
            "cpu": True,
            "fsize": True,
            "nofile": True,
            "memory": bool(has_as and not use_posix_spawn_rlimit),
            "pids": bool(has_nproc and not use_posix_spawn_rlimit),
            "network": True,
            "mount_namespace": True,
            "default_deny_fs": True,
        }
    else:
        if owns_tmp:
            shutil.rmtree(tmp_dir, ignore_errors=True)
        raise RuntimeError(
            f"No supported OS sandbox mechanism available on {sys_name} "
            "(need OCI Docker/Colima, macOS sandbox-exec, or Linux bwrap/nsjail)"
        )

    env = _build_clean_env(env_tmp_dir, cfg)
    if mechanism == "macos-sandbox-exec-rlimit" and not cfg.allow_uname_hostname:
        _sbx_site_dir = (PLUMB_ROOT / "plumb_engine" / "_sbx_site").resolve()
        if _sbx_site_dir.is_dir():
            env["PYTHONPATH"] = str(_sbx_site_dir)
            env["OPENCLOSE_SBX_MACHINE"] = platform.machine() or "arm64"
    if extra_env:
        for k, v in extra_env.items():
            if k not in ALLOWED_EXTRA_ENV_KEYS:
                continue
            env[k] = v

    started_dt = datetime.now(timezone.utc)
    t0 = time.monotonic()
    timed_out = False
    stdout_b = b""
    stderr_b = b""
    exit_code = -1
    child_ru_maxrss = 0

    try:
        if use_posix_spawn_rlimit:
            proc = subprocess.Popen(
                final_argv,
                cwd=str(cwd),
                env=env,
                stdin=subprocess.PIPE if stdin_text is not None else subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                start_new_session=True,
            )
        else:
            with _POPEN_FORK_LOCK:
                proc = subprocess.Popen(
                    final_argv,
                    cwd=str(cwd),
                    env=env,
                    stdin=subprocess.PIPE if stdin_text is not None else subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    preexec_fn=_make_rlimit_preexec(cfg),
                )
        # Zero-thread non-blocking `selectors` I/O + per-child `os.wait4(proc.pid, ...)`
        # (prevents fork-vs-thread deadlocks under ThreadPoolExecutor AND never bleeds cumulative RUSAGE_CHILDREN!).
        import hashlib as _hl_host_sbx
        sel = selectors.DefaultSelector()
        _MAX_CAPTURE_BYTES = (128 * 1024 * 1024) if cfg.allow_lean_toolchain else (16 * 1024 * 1024)
        out_chunks: List[bytes] = []
        err_chunks: List[bytes] = []
        out_hasher_h = _hl_host_sbx.sha256()
        err_hasher_h = _hl_host_sbx.sha256()
        capture_quota_exceeded = False
        disk_quota_exceeded_host = False
        out_bytes = 0
        err_bytes = 0
        stdin_view = memoryview(stdin_text.encode("utf-8")) if stdin_text is not None else memoryview(b"")
        stdin_off = 0
        if proc.stdin is not None:
            if len(stdin_view) == 0:
                try:
                    proc.stdin.close()
                except OSError:
                    pass
            else:
                os.set_blocking(proc.stdin.fileno(), False)
                sel.register(proc.stdin, selectors.EVENT_WRITE, "stdin")
        if proc.stdout is not None:
            os.set_blocking(proc.stdout.fileno(), False)
            sel.register(proc.stdout, selectors.EVENT_READ, "stdout")
        if proc.stderr is not None:
            os.set_blocking(proc.stderr.fileno(), False)
            sel.register(proc.stderr, selectors.EVENT_READ, "stderr")

        deadline = t0 + float(cfg.wall_timeout_sec)
        reaped = False
        pgid_reaped_after_exit = False
        wstatus = 0
        rusage = None
        child_exit_at: Optional[float] = None
        try:
            while sel.get_map() or not reaped:
                now = time.monotonic()
                if not reaped:
                    try:
                        wpid, wst, wru = os.wait4(proc.pid, os.WNOHANG)
                        if wpid == proc.pid:
                            reaped = True
                            wstatus = wst
                            rusage = wru
                            child_exit_at = now
                    except ChildProcessError:
                        reaped = True
                        child_exit_at = now
                if now >= deadline:
                    if not reaped:
                        timed_out = True
                        try:
                            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        try:
                            wpid, wst, wru = os.wait4(proc.pid, 0)
                            if wpid == proc.pid:
                                reaped = True
                                wstatus = wst
                                rusage = wru
                        except ChildProcessError:
                            reaped = True
                    break
                if reaped and child_exit_at is not None and (now - child_exit_at) > 0.25 and sel.get_map():
                    if not pgid_reaped_after_exit:
                        # Kill orphan grandchildren holding pipes open so remaining kernel pipe bytes hit EOF cleanly!
                        pgid_reaped_after_exit = True
                        try:
                            pgid_k = os.getpgid(proc.pid)
                            if pgid_k > 1 and pgid_k != os.getpgid(0):
                                os.killpg(pgid_k, signal.SIGKILL)
                        except (ProcessLookupError, PermissionError, OSError):
                            pass
                    elif (now - child_exit_at) > 0.75:
                        break
                if not sel.get_map():
                    time.sleep(min(0.001, max(0.0, deadline - now)))
                    continue
                wait_slice = min(0.05, max(0.001, deadline - now))
                for key, _ev in sel.select(timeout=wait_slice):
                    tag = key.data
                    fobj = key.fileobj
                    if tag == "stdin":
                        try:
                            written = os.write(fobj.fileno(), stdin_view[stdin_off : stdin_off + 65536])
                            stdin_off += written
                            if stdin_off >= len(stdin_view):
                                sel.unregister(fobj)
                                fobj.close()
                        except (BlockingIOError, InterruptedError):
                            pass
                        except OSError:
                            try:
                                sel.unregister(fobj)
                            except Exception:
                                pass
                            try:
                                fobj.close()
                            except OSError:
                                pass
                    else:
                        try:
                            chunk = os.read(fobj.fileno(), 65536)
                        except (BlockingIOError, InterruptedError):
                            continue
                        except OSError:
                            chunk = b""
                        if not chunk:
                            try:
                                sel.unregister(fobj)
                            except Exception:
                                pass
                            try:
                                fobj.close()
                            except OSError:
                                pass
                        elif tag == "stdout":
                            out_hasher_h.update(chunk)
                            if out_bytes < _MAX_CAPTURE_BYTES:
                                take = chunk[: _MAX_CAPTURE_BYTES - out_bytes]
                                out_chunks.append(take)
                                out_bytes += len(take)
                                if len(take) < len(chunk):
                                    capture_quota_exceeded = True
                            else:
                                capture_quota_exceeded = True
                        else:
                            err_hasher_h.update(chunk)
                            if err_bytes < _MAX_CAPTURE_BYTES:
                                take = chunk[: _MAX_CAPTURE_BYTES - err_bytes]
                                err_chunks.append(take)
                                err_bytes += len(take)
                                if len(take) < len(chunk):
                                    capture_quota_exceeded = True
                            else:
                                capture_quota_exceeded = True
        finally:
            # Always reap the entire child process group even after clean exit 0 (kills surviving grandchildren!)
            try:
                pgid = os.getpgid(proc.pid)
                if pgid > 1 and pgid != os.getpgid(0):
                    os.killpg(pgid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError, OSError):
                pass
            for key in list(sel.get_map().values()):
                try:
                    sel.unregister(key.fileobj)
                except Exception:
                    pass
                try:
                    key.fileobj.close()
                except OSError:
                    pass
            sel.close()
        if timed_out:
            exit_code = -signal.SIGKILL
        elif reaped:
            if os.WIFEXITED(wstatus):
                exit_code = int(os.WEXITSTATUS(wstatus))
            elif os.WIFSIGNALED(wstatus):
                exit_code = -int(os.WTERMSIG(wstatus))
            else:
                exit_code = -1
        if rusage is not None:
            child_ru_maxrss = int(rusage.ru_maxrss)
        proc.returncode = exit_code
        stdout_b = b"".join(out_chunks)
        stderr_b = b"".join(err_chunks)
        host_stdout_sha = out_hasher_h.hexdigest()
        host_stderr_sha = err_hasher_h.hexdigest()

        # Enforce aggregate multi-file disk quota across `tmp_dir` and `writable_dir` (fail-closed on chmod 0o000 / OSError!)
        max_agg_bytes = max(1, int(cfg.disk_quota_mb)) * 1024 * 1024
        agg_bytes = 0
        agg_files = 0
        def _on_walk_err_h(_exc: OSError) -> None:
            nonlocal disk_quota_exceeded_host
            disk_quota_exceeded_host = True

        for q_dir in ([tmp_dir] + ([wdir_res] if wdir_res is not None else [])):
            if q_dir is None or not q_dir.exists():
                continue
            for w_r, d_ns, f_ns in os.walk(str(q_dir), followlinks=False, onerror=_on_walk_err_h):
                for nm_q in list(d_ns) + list(f_ns):
                    p_q = Path(w_r) / nm_q
                    try:
                        st_q = os.lstat(p_q)
                        agg_files += 1
                        if stat.S_ISDIR(st_q.st_mode) and (st_q.st_mode & 0o500) != 0o500:
                            disk_quota_exceeded_host = True
                            break
                        if stat.S_ISREG(st_q.st_mode):
                            agg_bytes += max(0, int(st_q.st_size))
                    except OSError:
                        disk_quota_exceeded_host = True
                        break
                    if agg_bytes > max_agg_bytes or agg_files > 4096:
                        disk_quota_exceeded_host = True
                        break
                if disk_quota_exceeded_host:
                    break
    finally:
        if owns_tmp:
            # Restore owner permissions on non-symlink dirs/files first so chmod 0o000 children cannot leak temp dirs!
            try:
                os.chmod(tmp_dir, 0o700)
            except OSError:
                pass
            for _cr, _cds, _cfs in os.walk(str(tmp_dir), topdown=True, followlinks=False):
                for _dn in _cds:
                    _dp = Path(_cr) / _dn
                    try:
                        if not _dp.is_symlink():
                            os.chmod(_dp, 0o700)
                    except OSError:
                        pass
                for _fn in _cfs:
                    _fp = Path(_cr) / _fn
                    try:
                        if not _fp.is_symlink():
                            os.chmod(_fp, 0o600)
                    except OSError:
                        pass
            shutil.rmtree(tmp_dir, ignore_errors=True)

    dur = time.monotonic() - t0
    finished_dt = datetime.now(timezone.utc)
    if child_ru_maxrss > 0:
        peak_rss_mb = max(1, int(round(child_ru_maxrss / (1024 * 1024)))) if sys_name == "Darwin" else max(1, int(round(child_ru_maxrss / 1024)))
    else:
        peak_rss_mb = 0

    stdout_s = stdout_b.decode("utf-8", errors="replace")
    stderr_s = stderr_b.decode("utf-8", errors="replace")
    cpu_rlimit_exceeded = (exit_code == -signal.SIGXCPU or exit_code == 128 + signal.SIGXCPU)
    if cpu_rlimit_exceeded:
        timed_out = True
    violations = detect_escape_violations(
        exit_code,
        stdout_s,
        stderr_s,
        mount_namespaced=bool(enforced_limits.get("mount_namespace")),
    )
    if disk_quota_exceeded_host or capture_quota_exceeded:
        if "DISK_QUOTA_RLIMIT_EXCEEDED" not in violations:
            violations.append("DISK_QUOTA_RLIMIT_EXCEEDED")
        if exit_code == 0:
            exit_code = 1

    return SandboxResult(
        isolation_mechanism=mechanism,
        started_at_utc=started_dt.isoformat().replace("+00:00", "Z"),
        finished_at_utc=finished_dt.isoformat().replace("+00:00", "Z"),
        duration_sec=dur,
        exit_code=exit_code,
        stdout=stdout_s,
        stderr=stderr_s,
        stdout_sha256=host_stdout_sha,
        stderr_sha256=host_stderr_sha,
        peak_rss_mb=max(0, peak_rss_mb),
        enforced_limits=enforced_limits,
        timed_out=timed_out,
        cpu_rlimit_exceeded=cpu_rlimit_exceeded,
        escape_violations_detected=violations,
        config=cfg,
    )


# ---------------------------------------------------------------------------
# Workstream B2: Container-First SandboxBackend Registry & MicroVM Hook (v2)
# ---------------------------------------------------------------------------

def is_oci_runtime_available(image: str = DEFAULT_OCI_IMAGE) -> Tuple[bool, str]:
    """Probe whether Docker/Colima daemon is live and has `image` pulled locally."""
    docker_bin = shutil.which("docker")
    if not docker_bin:
        return False, "docker binary not found"
    try:
        r = subprocess.run([docker_bin, "image", "inspect", image], capture_output=True, text=True, timeout=5)
        if r.returncode == 0:
            return True, f"oci:{image}"
        return False, f"OCI image {image!r} not present locally"
    except Exception as exc:
        return False, f"docker probe failed: {exc}"


def make_container_first_sandbox_config(
    *,
    cpu_limit_sec: int = 30,
    memory_limit_mb: int = 1024,
    wall_timeout_sec: int = 45,
    pids_limit: int = 64,
    oci_image: str = DEFAULT_OCI_IMAGE,
    allow_lean_toolchain: bool = False,
) -> SandboxConfig:
    """Create a container-first `SandboxConfig` defaulting `prefer_oci=True` whenever Docker/OCI is live."""
    oci_ok, _ = is_oci_runtime_available(oci_image)
    return SandboxConfig(
        cpu_limit_sec=cpu_limit_sec,
        memory_limit_mb=memory_limit_mb,
        wall_timeout_sec=wall_timeout_sec,
        pids_limit=pids_limit,
        oci_image=oci_image,
        prefer_oci=bool(oci_ok and not allow_lean_toolchain),
        allow_lean_toolchain=allow_lean_toolchain,
    )


class FirecrackerMicroVmBackend:
    """Clean pluggable MicroVM isolation hook for Linux KVM 100/100 deployments."""

    backend_name: str = "firecracker_microvm_kvm"

    def __init__(self, *, kernel_image: str = "", rootfs_image: str = "", firecracker_bin: str = "firecracker") -> None:
        self.kernel_image = kernel_image
        self.rootfs_image = rootfs_image
        self.firecracker_bin = firecracker_bin

    def is_available(self) -> bool:
        return (
            platform.system() == "Linux"
            and Path("/dev/kvm").exists()
            and bool(shutil.which(self.firecracker_bin))
            and bool(self.kernel_image and Path(self.kernel_image).is_file())
            and bool(self.rootfs_image and Path(self.rootfs_image).is_file())
        )

    def run(self, argv: Sequence[str], *, cwd: Path, config: SandboxConfig) -> SandboxResult:
        if not self.is_available():
            raise RuntimeError("FirecrackerMicroVmBackend requires Linux /dev/kvm + firecracker binary + kernel/rootfs images")
        raise NotImplementedError("Attach Firecracker jailer socket launcher for KVM host deployment.")
