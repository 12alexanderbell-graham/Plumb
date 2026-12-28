"""Privilege-separated Plumb verification daemon (`plumbd`) and isolated key custody.

Separates untrusted AI workers from Plumb's per-role Ed25519 private signing keys and
`ledger.sqlite`. Workers never touch private keys or the database directly; they submit
content-addressed inline file bundles over a kernel-peer-checked `0o600` Unix domain
socket (`OPENCLOSE_PLUMBD_SOCK`) or role-token-authenticated HTTP (`OPENCLOSE_PLUMBD_URL`).

Includes two complete production `SignerBackend` implementations:
1. `EnvelopeEncryptedEd25519Signer` (default): AES-256-GCM + HKDF-SHA256 per-role encrypted
   key files wrapped by a master secret stored in macOS Keychain (`/usr/bin/security -i` via
   stdin, zero argv exposure) or an external KMS secret file outside `key_dir`, with `owner`
   private key generation/loading completely omitted when `allow_owner_signing=False`.
2. `SeparatedRoleDirSigner` (`LocalFileEd25519Signer` alias): physically separate `0o600`
   per-role key files inside an isolated `0o700` volume, also omitting `owner` private seed
   storage/loading when `allow_owner_signing=False`.
"""

from __future__ import annotations

import argparse
import base64
import hmac
import http.server
import json
import os
import secrets
import shutil
import socket
import socketserver
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time
from abc import ABC, abstractmethod
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

from plumb_engine.crypto import Ed25519Keypair, jcs_sha256, sha256_bytes
from plumb_engine.errors import VerificationError
from plumb_engine.models import (
    build_file_manifest_entries,
    make_checked_artifact,
    make_formalization,
    make_novelty_and_significance,
    make_original_question,
    make_target_correspondence,
)
from plumb_engine.provenance import compute_environment_digest, make_real_toolchain_lock
from plumb_engine.sandbox import SandboxConfig
from plumb_engine.store import ScientificRecordStore

ROLES: Tuple[str, ...] = ("verifier", "auditor", "secondary_auditor", "prosecutor", "owner")
AUTOMATED_ROLES: Tuple[str, ...] = ("verifier", "auditor", "secondary_auditor", "prosecutor")

_MAX_POST_BYTES = 16 * 1024 * 1024
_MAX_CPU_LIMIT_SEC = 180
_MAX_WALL_TIMEOUT_SEC = 240
_MAX_MEMORY_LIMIT_MB = 6144


class SignerBackend(ABC):
    """Cryptographic custody backend for Plumb signing roles."""

    backend_name: str = "abstract"

    @abstractmethod
    def has_role(self, role: str) -> bool:
        """Return True iff private signing authority for `role` is loaded in this signer."""

    @abstractmethod
    def get_keypair(self, role: str) -> Ed25519Keypair:
        """Return signing handle for `role` (raises PermissionError if role is locked)."""

    @abstractmethod
    def public_keyring(self) -> Dict[str, Any]:
        """Return public-only Ed25519 key metadata safe for external offline verification."""

    @abstractmethod
    def export_pinned_public_bytes(self) -> Dict[str, Any]:
        """Return role-grouped `{role: {key_id: pubkey_bytes}}` map for `verify_audit_chain`."""


def _export_public_maps(pub: Dict[str, Any]) -> Dict[str, Any]:
    aud_map: Dict[str, bytes] = {}
    for ar in ("auditor", "secondary_auditor"):
        ent = pub.get(ar)
        if isinstance(ent, dict) and ent.get("key_id") and ent.get("public_key_hex"):
            aud_map[str(ent["key_id"])] = bytes.fromhex(str(ent["public_key_hex"]))
    grp_map: Dict[str, bytes] = {}
    grp_bind: Dict[str, str] = {}
    raw_grp = pub.get("group")
    if isinstance(raw_grp, dict):
        for gk, gv in raw_grp.items():
            if isinstance(gv, str) and len(gv) == 64:
                grp_map[str(gk)] = bytes.fromhex(gv)
            elif isinstance(gv, dict):
                if "key_id" in gv and "public_key_hex" in gv:
                    grp_map[str(gv["key_id"])] = bytes.fromhex(str(gv["public_key_hex"]))
                    if gv.get("private_group_id"):
                        grp_bind[str(gv["key_id"])] = str(gv["private_group_id"])
                else:
                    for sub_k, sub_hex in gv.items():
                        if isinstance(sub_hex, str) and len(sub_hex) == 64:
                            grp_map[str(sub_k)] = bytes.fromhex(sub_hex)
                            grp_bind[str(sub_k)] = str(gk)
    raw_bind = pub.get("group_bindings")
    if isinstance(raw_bind, dict):
        for bk, bv in raw_bind.items():
            if isinstance(bv, str) and bv.strip():
                grp_bind[str(bk)] = bv.strip()
    out: Dict[str, Any] = {
        "verifier": {pub["verifier"]["key_id"]: bytes.fromhex(pub["verifier"]["public_key_hex"])},
        "auditor": aud_map,
        "prosecutor": {pub["prosecutor"]["key_id"]: bytes.fromhex(pub["prosecutor"]["public_key_hex"])},
        "owner": {pub["owner"]["key_id"]: bytes.fromhex(pub["owner"]["public_key_hex"])},
        "group": grp_map,
        "group_bindings": grp_bind,
    }
    return out


def _resolve_owner_public_only(
    key_dir: Path,
    prefix: str,
    existing_pub: Dict[str, Any],
    used_pubkeys: Set[str],
    owner_public_entry: Optional[Dict[str, str]] = None,
) -> Dict[str, str]:
    """Load or pin public-only `owner` verification key without storing any private seed in `key_dir` or RAM."""
    owner_pub_file = key_dir / "owner.pub.json"
    cand = owner_public_entry
    if not (isinstance(cand, dict) and len(str(cand.get("public_key_hex") or "")) == 64):
        if owner_pub_file.is_file():
            try:
                cand = json.loads(owner_pub_file.read_text(encoding="utf-8"))
            except Exception:
                cand = None
    if not (isinstance(cand, dict) and len(str(cand.get("public_key_hex") or "")) == 64):
        prev_o = existing_pub.get("owner")
        if isinstance(prev_o, dict) and len(str(prev_o.get("public_key_hex") or "")) == 64:
            cand = {"key_id": str(prev_o.get("key_id") or f"{prefix}-owner-v1"), "public_key_hex": str(prev_o["public_key_hex"])}
    if isinstance(cand, dict) and len(str(cand.get("public_key_hex") or "")) == 64:
        pk_hex = str(cand["public_key_hex"]).lower()
        kid = str(cand.get("key_id") or f"{prefix}-owner-v1")
        if pk_hex in used_pubkeys:
            raise RuntimeError("Duplicate Ed25519 public key across owner and automated roles")
    else:
        # Mint an unretained public verification anchor (ephemeral seed discarded immediately; never written to disk)
        eph_kp = Ed25519Keypair.generate(key_id=f"{prefix}-owner-offline-v1")
        while eph_kp.public_key_hex in used_pubkeys:
            eph_kp = Ed25519Keypair.generate(key_id=f"{prefix}-owner-offline-v1")
        kid = eph_kp.key_id
        pk_hex = eph_kp.public_key_hex
        del eph_kp
    meta = {"key_id": kid, "public_key_hex": pk_hex}
    owner_pub_file.write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return meta


class SeparatedRoleDirSigner(SignerBackend):
    """Isolated `0o700` key directory with physically separate `0o600` per-role files.

    When `allow_owner_signing=False` (default), `owner.role.json` is never generated or loaded;
    only `owner.pub.json` is retained for signature verification.
    """

    backend_name: str = "separated_role_files_ed25519_0700"

    def __init__(
        self,
        key_dir: Path | str,
        *,
        key_prefix: str = "plumbd",
        allow_owner_signing: bool = False,
        owner_public_entry: Optional[Dict[str, str]] = None,
    ) -> None:
        self.key_dir = Path(key_dir).resolve()
        self.key_dir.mkdir(parents=True, exist_ok=True)
        os.chmod(self.key_dir, 0o700)
        self.allow_owner_signing = bool(allow_owner_signing)
        self._pub_file = self.key_dir / "keyring.pub.json"
        self._keys: Dict[str, Ed25519Keypair] = {}
        self._pub_meta: Dict[str, Dict[str, str]] = {}
        self._load_or_init(key_prefix, owner_public_entry)

    def _role_file(self, role: str) -> Path:
        return self.key_dir / f"{role}.role.json"

    def _load_or_init(self, prefix: str, owner_public_entry: Optional[Dict[str, str]]) -> None:
        existing_pub: Dict[str, Any] = {}
        if self._pub_file.is_file():
            try:
                existing_pub = json.loads(self._pub_file.read_text(encoding="utf-8"))
            except Exception:
                existing_pub = {}

        legacy_combined = self.key_dir / "plumbd_private_keyring.json"
        legacy_data: Dict[str, Any] = {}
        if legacy_combined.is_file():
            try:
                legacy_data = json.loads(legacy_combined.read_text(encoding="utf-8"))
            except Exception:
                legacy_data = {}

        active_roles = ROLES if self.allow_owner_signing else AUTOMATED_ROLES
        used_seeds: Set[str] = set()
        used_pubkeys: Set[str] = set()
        for role in active_roles:
            rf = self._role_file(role)
            if rf.is_file():
                entry = json.loads(rf.read_text(encoding="utf-8"))
            elif role in legacy_data and isinstance(legacy_data[role], dict):
                entry = dict(legacy_data[role])
                self._write_private_json(rf, entry)
            else:
                seed = secrets.token_hex(32)
                while seed in used_seeds:
                    seed = secrets.token_hex(32)
                entry = {"key_id": f"{prefix}-{role}-v1", "seed_hex": seed}
                self._write_private_json(rf, entry)
            seed_hex = str(entry["seed_hex"])
            if seed_hex in used_seeds:
                raise RuntimeError(f"Duplicate Ed25519 role seed detected in {self.key_dir}")
            used_seeds.add(seed_hex)
            kp = Ed25519Keypair.from_seed(bytes.fromhex(seed_hex), key_id=str(entry["key_id"]))
            if kp.public_key_hex in used_pubkeys:
                raise RuntimeError(f"Duplicate Ed25519 role public key detected in {self.key_dir}")
            used_pubkeys.add(kp.public_key_hex)
            self._pub_meta[role] = {"key_id": kp.key_id, "public_key_hex": kp.public_key_hex}
            self._keys[role] = kp

        if not self.allow_owner_signing:
            # If a legacy owner.role.json exists on disk, extract public key once and remove private file from daemon key_dir
            owner_rf = self._role_file("owner")
            mig_owner_pub = owner_public_entry
            if mig_owner_pub is None and owner_rf.is_file():
                try:
                    o_ent = json.loads(owner_rf.read_text(encoding="utf-8"))
                    o_kp = Ed25519Keypair.from_seed(bytes.fromhex(str(o_ent["seed_hex"])), key_id=str(o_ent["key_id"]))
                    mig_owner_pub = {"key_id": o_kp.key_id, "public_key_hex": o_kp.public_key_hex}
                    del o_kp
                    owner_rf.unlink()
                except Exception:
                    pass
            self._pub_meta["owner"] = _resolve_owner_public_only(
                self.key_dir, prefix, existing_pub, used_pubkeys, mig_owner_pub
            )

        if legacy_combined.is_file():
            try:
                legacy_combined.unlink()
            except OSError:
                pass
        self._pub_file.write_text(json.dumps(self._pub_meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    @staticmethod
    def _write_private_json(path: Path, obj: Dict[str, Any]) -> None:
        fd = os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        try:
            os.write(fd, (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode("utf-8"))
        finally:
            os.close(fd)

    def has_role(self, role: str) -> bool:
        return role in self._keys

    def get_keypair(self, role: str) -> Ed25519Keypair:
        if role == "owner" and not self.allow_owner_signing:
            raise PermissionError("Automated plumbd runtime does not hold `owner` private signing authority")
        if role not in self._keys:
            raise KeyError(f"Unknown Plumb signing role: {role!r}")
        return self._keys[role]

    def public_keyring(self) -> Dict[str, Any]:
        return json.loads(json.dumps(self._pub_meta))

    def export_pinned_public_bytes(self) -> Dict[str, Any]:
        return _export_public_maps(self._pub_meta)


# Backward-compatible alias
LocalFileEd25519Signer = SeparatedRoleDirSigner


def _load_or_create_master_wrapping_key(key_dir: Path, service_tag: str) -> bytes:
    """Resolve 32-byte master wrapping key via env KMS secret, `/run/secrets`, macOS Keychain (`security -i` stdin),
    or an isolated `0o400` KMS secret file stored outside `key_dir`."""
    env_hex = os.environ.get("OPENCLOSE_KMS_MASTER_KEY_HEX", "").strip()
    if len(env_hex) == 64:
        return bytes.fromhex(env_hex)

    secret_mount = Path(os.environ.get("OPENCLOSE_KMS_MASTER_KEY_FILE", "/run/secrets/plumbd_kms_master_key"))
    if secret_mount.is_file():
        raw_sm = secret_mount.read_text(encoding="utf-8").strip()
        if len(raw_sm) == 64:
            return bytes.fromhex(raw_sm)

    sec_bin = "/usr/bin/security"
    acct = f"openclose-{sha256_bytes(str(key_dir).encode('utf-8'))[:16]}"
    kdir_str = str(key_dir)
    is_ephemeral_tmp_keydir = kdir_str.startswith(("/tmp/", "/private/tmp/", "/var/folders/", "/private/var/folders/"))
    if sys.platform == "darwin" and os.path.isfile(sec_bin) and not is_ephemeral_tmp_keydir:
        r = subprocess.run(
            [sec_bin, "find-generic-password", "-s", service_tag, "-a", acct, "-w"],
            capture_output=True,
            text=True,
            timeout=5,
        )
        if r.returncode == 0 and len(r.stdout.strip()) == 64:
            try:
                return bytes.fromhex(r.stdout.strip())
            except ValueError:
                pass
        fresh_hex = secrets.token_hex(32)
        # Pipe secret over stdin to `security -i` so the master wrapping key NEVER appears in argv / `ps aux`!
        stdin_cmd = f'add-generic-password -U -s "{service_tag}" -a "{acct}" -w "{fresh_hex}"\n'
        r_add = subprocess.run(
            [sec_bin, "-i"],
            input=stdin_cmd,
            capture_output=True,
            text=True,
            timeout=5,
        )
        if r_add.returncode == 0:
            r_chk = subprocess.run(
                [sec_bin, "find-generic-password", "-s", service_tag, "-a", acct, "-w"],
                capture_output=True,
                text=True,
                timeout=5,
            )
            if r_chk.returncode == 0 and r_chk.stdout.strip() == fresh_hex:
                return bytes.fromhex(fresh_hex)

    # Headless Linux / container fallback: store 0o400 wrap key in configured persistent KMS secrets dir
    # (`OPENCLOSE_KMS_SECRETS_DIR`, e.g. `/var/lib/plumbd/keys/.kms_wrap` on persistent Docker volume,
    # or `key_dir.parent / ".plumbd_kms_secrets"` on host).
    legacy_in_dir = key_dir / ".master_wrap.key"
    cfg_secrets_dir = os.environ.get("OPENCLOSE_KMS_SECRETS_DIR", "").strip()
    secrets_dir = Path(cfg_secrets_dir).resolve() if cfg_secrets_dir else (key_dir.parent / ".plumbd_kms_secrets")
    secrets_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(secrets_dir, 0o700)
    mk_file = secrets_dir / f"{key_dir.name}_{acct}.wrap.key"
    if legacy_in_dir.is_file() and not mk_file.is_file():
        raw_leg = legacy_in_dir.read_text(encoding="utf-8").strip()
        fd_m = os.open(str(mk_file), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o400)
        try:
            os.write(fd_m, (raw_leg + "\n").encode("utf-8"))
        finally:
            os.close(fd_m)
        os.chmod(mk_file, 0o400)
        try:
            legacy_in_dir.unlink()
        except OSError:
            pass
    if mk_file.is_file():
        return bytes.fromhex(mk_file.read_text(encoding="utf-8").strip())
    fresh_hex = secrets.token_hex(32)
    fd = os.open(str(mk_file), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o400)
    try:
        os.write(fd, (fresh_hex + "\n").encode("utf-8"))
    finally:
        os.close(fd)
    os.chmod(mk_file, 0o400)
    return bytes.fromhex(fresh_hex)


class EnvelopeEncryptedEd25519Signer(SignerBackend):
    """AES-256-GCM + HKDF-SHA256 envelope-encrypted per-role Ed25519 signer (macOS Keychain / KMS backed).

    Zero plaintext Ed25519 seeds ever touch disk, and when `allow_owner_signing=False` (default),
    `owner.enc.json` is never generated or decrypted in daemon memory.
    """

    backend_name: str = "envelope_aes256gcm_ed25519"

    def __init__(
        self,
        key_dir: Path | str,
        *,
        key_prefix: str = "openclose",
        allow_owner_signing: bool = False,
        master_key: Optional[bytes] = None,
        initial_plaintext_seeds: Optional[Dict[str, Dict[str, str]]] = None,
        owner_public_entry: Optional[Dict[str, str]] = None,
    ) -> None:
        self.key_dir = Path(key_dir).resolve()
        self.key_dir.mkdir(parents=True, exist_ok=True)
        os.chmod(self.key_dir, 0o700)
        self.allow_owner_signing = bool(allow_owner_signing)
        raw_mk = master_key or _load_or_create_master_wrapping_key(self.key_dir, "OpenClosePlumbEnvelopeV1")
        if len(raw_mk) != 32:
            raise ValueError("Envelope master_key must be exactly 32 bytes")
        self._pub_file = self.key_dir / "keyring.pub.json"
        self._keys: Dict[str, Ed25519Keypair] = {}
        self._pub_meta: Dict[str, Dict[str, str]] = {}
        self._load_or_init(key_prefix, raw_mk, initial_plaintext_seeds or {}, owner_public_entry)

    @staticmethod
    def _derive_role_aead(master_key: bytes, role: str, key_id: str) -> AESGCM:
        subkey = HKDF(
            algorithm=hashes.SHA256(),
            length=32,
            salt=b"openclose-plumb-role-wrap-v1",
            info=f"role={role}|key_id={key_id}".encode("utf-8"),
        ).derive(master_key)
        return AESGCM(subkey)

    def _enc_file(self, role: str) -> Path:
        return self.key_dir / f"{role}.enc.json"

    def _load_or_init(
        self,
        prefix: str,
        master_key: bytes,
        migration_seeds: Dict[str, Dict[str, str]],
        owner_public_entry: Optional[Dict[str, str]],
    ) -> None:
        existing_pub: Dict[str, Any] = {}
        if self._pub_file.is_file():
            try:
                existing_pub = json.loads(self._pub_file.read_text(encoding="utf-8"))
            except Exception:
                existing_pub = {}

        active_roles = ROLES if self.allow_owner_signing else AUTOMATED_ROLES
        used_pubkeys: Set[str] = set()
        for role in active_roles:
            ef = self._enc_file(role)
            aad = f"openclose-ed25519|{role}".encode("utf-8")
            if ef.is_file():
                rec = json.loads(ef.read_text(encoding="utf-8"))
                kid = str(rec["key_id"])
                aead = self._derive_role_aead(master_key, role, kid)
                seed_bytes = aead.decrypt(bytes.fromhex(rec["nonce_hex"]), bytes.fromhex(rec["ciphertext_hex"]), aad)
                kp = Ed25519Keypair.from_seed(seed_bytes, key_id=kid)
            else:
                mig = migration_seeds.get(role) if isinstance(migration_seeds.get(role), dict) else None
                if mig and len(str(mig.get("seed_hex") or "")) == 64:
                    seed_bytes = bytes.fromhex(str(mig["seed_hex"]))
                    kid = str(mig.get("key_id") or f"{prefix}-{role}-v1")
                else:
                    seed_bytes = secrets.token_bytes(32)
                    kid = f"{prefix}-{role}-v1"
                kp = Ed25519Keypair.from_seed(seed_bytes, key_id=kid)
                while kp.public_key_hex in used_pubkeys:
                    seed_bytes = secrets.token_bytes(32)
                    kp = Ed25519Keypair.from_seed(seed_bytes, key_id=kid)
                nonce = secrets.token_bytes(12)
                ct = self._derive_role_aead(master_key, role, kid).encrypt(nonce, seed_bytes, aad)
                rec = {
                    "role": role,
                    "key_id": kid,
                    "public_key_hex": kp.public_key_hex,
                    "kdf": "HKDF-SHA256",
                    "cipher": "AES-256-GCM",
                    "nonce_hex": nonce.hex(),
                    "ciphertext_hex": ct.hex(),
                }
                SeparatedRoleDirSigner._write_private_json(ef, rec)
            if kp.public_key_hex in used_pubkeys:
                raise RuntimeError("Duplicate Ed25519 public key across roles in EnvelopeEncryptedEd25519Signer")
            used_pubkeys.add(kp.public_key_hex)
            self._pub_meta[role] = {"key_id": kp.key_id, "public_key_hex": kp.public_key_hex}
            self._keys[role] = kp

        if not self.allow_owner_signing:
            mig_owner_pub = owner_public_entry
            if mig_owner_pub is None:
                mig_o = migration_seeds.get("owner")
                if isinstance(mig_o, dict):
                    if len(str(mig_o.get("public_key_hex") or mig_o.get("pubkey_hex") or "")) == 64:
                        mig_owner_pub = {
                            "key_id": str(mig_o.get("key_id") or f"{prefix}-owner-v1"),
                            "public_key_hex": str(mig_o.get("public_key_hex") or mig_o.get("pubkey_hex")),
                        }
                    elif len(str(mig_o.get("seed_hex") or "")) == 64:
                        o_kp = Ed25519Keypair.from_seed(bytes.fromhex(str(mig_o["seed_hex"])), key_id=str(mig_o.get("key_id") or f"{prefix}-owner-v1"))
                        mig_owner_pub = {"key_id": o_kp.key_id, "public_key_hex": o_kp.public_key_hex}
                        del o_kp
                owner_ef = self._enc_file("owner")
                if owner_ef.is_file():
                    try:
                        o_rec = json.loads(owner_ef.read_text(encoding="utf-8"))
                        if mig_owner_pub is None and len(str(o_rec.get("public_key_hex") or "")) == 64:
                            mig_owner_pub = {"key_id": str(o_rec["key_id"]), "public_key_hex": str(o_rec["public_key_hex"])}
                        owner_ef.unlink()
                    except Exception:
                        pass
            self._pub_meta["owner"] = _resolve_owner_public_only(
                self.key_dir, prefix, existing_pub, used_pubkeys, mig_owner_pub
            )

        self._pub_file.write_text(json.dumps(self._pub_meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    def has_role(self, role: str) -> bool:
        return role in self._keys

    def get_keypair(self, role: str) -> Ed25519Keypair:
        if role == "owner" and not self.allow_owner_signing:
            raise PermissionError("Automated runtime does not hold `owner` private signing authority")
        if role not in self._keys:
            raise KeyError(f"Unknown Plumb signing role: {role!r}")
        return self._keys[role]

    def public_keyring(self) -> Dict[str, Any]:
        return json.loads(json.dumps(self._pub_meta))

    def export_pinned_public_bytes(self) -> Dict[str, Any]:
        return _export_public_maps(self._pub_meta)


def _get_unix_socket_peer_uid(conn: socket.socket) -> Optional[int]:
    """Query kernel-authenticated peer UID on AF_UNIX sockets (macOS LOCAL_PEERCRED / Linux SO_PEERCRED)."""
    try:
        if sys.platform == "darwin":
            raw = conn.getsockopt(0, 0x001, 76)
            if len(raw) >= 8:
                _ver, uid = struct.unpack("II", raw[:8])
                return int(uid)
        elif hasattr(socket, "SO_PEERCRED"):
            raw = conn.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12)
            if len(raw) >= 12:
                _pid, uid, _gid = struct.unpack("iII", raw[:12])
                return int(uid)
    except OSError:
        return None
    return None


class _ThreadingUnixHTTPServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 32


class _ThreadingTCPHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 32


def _materialize_inline_bundle(files_map: Dict[str, Any], dest_dir: Path) -> List[Tuple[str, str]]:
    """Materialize uploaded `{rel_path: text_or_dict}` into a private `0o700` ephemeral staging dir."""
    dest_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(dest_dir, 0o700)
    manifest_specs: List[Tuple[str, str]] = []
    total_bytes = 0
    for raw_rel, entry in files_map.items():
        rel = str(raw_rel).replace("\\", "/").lstrip("/")
        if not rel or ".." in Path(rel).parts:
            raise PermissionError(f"Invalid relative path in uploaded bundle: {raw_rel!r}")
        out_p = (dest_dir / rel).resolve()
        out_p.relative_to(dest_dir.resolve())
        out_p.parent.mkdir(parents=True, exist_ok=True)
        role = "proof"
        if isinstance(entry, dict):
            role = str(entry.get("role") or "proof")
            if "content_b64" in entry:
                data = base64.b64decode(str(entry["content_b64"]))
            else:
                data = str(entry.get("content") or "").encode("utf-8")
        else:
            data = str(entry).encode("utf-8")
        total_bytes += len(data)
        if total_bytes > _MAX_POST_BYTES:
            raise ValueError(f"Uploaded bundle exceeds {_MAX_POST_BYTES} byte limit")
        out_p.write_bytes(data)
        os.chmod(out_p, 0o444)
        manifest_specs.append((rel, role))
    for walk_r, dnames, _ in os.walk(str(dest_dir), topdown=False):
        for dn in dnames:
            os.chmod(Path(walk_r) / dn, 0o555)
    os.chmod(dest_dir, 0o700)
    return manifest_specs


def _unlock_tree_permissions(root_dir: Path) -> None:
    if not root_dir.exists():
        return
    try:
        os.chmod(root_dir, 0o700)
    except OSError:
        pass
    for walk_r, dnames, fnames in os.walk(str(root_dir), followlinks=False):
        for dn in dnames:
            dp = Path(walk_r) / dn
            if not dp.is_symlink():
                try:
                    os.chmod(dp, 0o700)
                except OSError:
                    pass
        for fn in fnames:
            fp = Path(walk_r) / fn
            if not fp.is_symlink():
                try:
                    os.chmod(fp, 0o600)
                except OSError:
                    pass


def _safe_copy_from_allowed_root(
    art_root: Path,
    rel_files: Sequence[Tuple[str, str]],
    allowed_roots: Sequence[Path],
    forbidden_roots: Sequence[Path],
    dest_dir: Path,
) -> List[Tuple[str, str]]:
    """Copy `rel_files` from an explicitly allowlisted client directory via `O_NOFOLLOW` regular-file descriptors."""
    if not allowed_roots:
        raise PermissionError("Direct `artifact_root` paths are disabled; upload content-addressed inline `files` bundles")
    root_res = art_root.resolve()
    for forb in forbidden_roots:
        forb_res = forb.resolve()
        if root_res == forb_res or str(root_res).startswith(str(forb_res) + os.sep) or str(forb_res).startswith(str(root_res) + os.sep):
            raise PermissionError("`artifact_root` overlaps protected daemon storage or key directory")
    if not any(root_res == ar.resolve() or str(root_res).startswith(str(ar.resolve()) + os.sep) for ar in allowed_roots):
        raise PermissionError(f"`artifact_root` {root_res} is outside configured allowed_client_roots")

    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    o_dir = getattr(os, "O_DIRECTORY", 0)
    o_nonblock = getattr(os, "O_NONBLOCK", 0)
    copied_map: Dict[str, Any] = {}
    for rel, role in rel_files:
        clean_rel = str(rel).replace("\\", "/").lstrip("/")
        parts = Path(clean_rel).parts
        if not clean_rel or not parts or any(p in ("", ".", "..") for p in parts):
            raise PermissionError(f"Illegal relative path {rel!r}")
        # Walk strictly via dir_fd + O_DIRECTORY | O_NOFOLLOW to eliminate intermediate-directory symlink TOCTOU.
        cur_fd = os.open(str(root_res), os.O_RDONLY | o_dir | o_nofollow)
        try:
            for comp in parts[:-1]:
                try:
                    nxt_fd = os.open(comp, os.O_RDONLY | o_dir | o_nofollow, dir_fd=cur_fd)
                except OSError as exc:
                    raise PermissionError(f"Symlink or non-directory component in {clean_rel!r}") from exc
                os.close(cur_fd)
                cur_fd = nxt_fd
            try:
                fd = os.open(parts[-1], os.O_RDONLY | o_nofollow | o_nonblock, dir_fd=cur_fd)
            except OSError as exc:
                raise PermissionError(f"Symlink or non-regular file rejected: {clean_rel!r}") from exc
        finally:
            os.close(cur_fd)
        try:
            st_fd = os.fstat(fd)
            if not stat.S_ISREG(st_fd.st_mode):
                raise PermissionError(f"Race or non-regular file detected reading {clean_rel!r}")
            chunks: List[bytes] = []
            tot = 0
            while True:
                buf = os.read(fd, 65536)
                if not buf:
                    break
                tot += len(buf)
                if tot > _MAX_POST_BYTES:
                    raise ValueError(f"File {clean_rel!r} exceeds {_MAX_POST_BYTES} byte limit")
                chunks.append(buf)
            raw_b = b"".join(chunks)
        finally:
            os.close(fd)
        copied_map[clean_rel] = {
            "content_b64": base64.b64encode(raw_b).decode("ascii"),
            "role": role,
        }
    return _materialize_inline_bundle(copied_map, dest_dir)


class PlumbDaemon:
    """Isolated Plumb verification & signing service over Unix socket (`0o600` + peercred) or role-authenticated HTTP."""

    def __init__(
        self,
        *,
        store_dir: Path | str,
        key_dir: Path | str,
        socket_path: Optional[Path | str] = None,
        host: str = "127.0.0.1",
        port: int = 0,
        auth_token: Optional[str] = None,
        prosecutor_token: Optional[str] = None,
        signer: Optional[SignerBackend] = None,
        allowed_peer_uids: Optional[Set[int]] = None,
        allowed_client_roots: Sequence[Path | str] = (),
        allow_host_seatbelt_airgap: bool = False,
        require_original_novelty: bool = True,
    ) -> None:
        self.store_dir = Path(store_dir).resolve()
        self.store_dir.mkdir(parents=True, exist_ok=True)
        self.key_dir = Path(key_dir).resolve()
        if self.store_dir == self.key_dir or str(self.key_dir).startswith(str(self.store_dir) + os.sep):
            raise ValueError("`key_dir` must be strictly disjoint from `store_dir`")
        self.signer: SignerBackend = signer or EnvelopeEncryptedEd25519Signer(self.key_dir, allow_owner_signing=False)
        self.socket_path = Path(socket_path).resolve() if socket_path else None
        self.host = host
        self.port = int(port)
        env_tok = os.environ.get("OPENCLOSE_PLUMBD_TOKEN", "").strip()
        self._explicit_auth_token = bool((auth_token is not None and auth_token.strip()) or env_tok)
        self.auth_token = auth_token.strip() if (auth_token is not None and auth_token.strip()) else (env_tok or secrets.token_hex(24))
        self.require_original_novelty = bool(require_original_novelty)
        if prosecutor_token is not None and prosecutor_token.strip():
            if hmac.compare_digest(prosecutor_token.strip(), self.auth_token):
                raise ValueError("`prosecutor_token` must be cryptographically distinct from worker `auth_token`")
            self.prosecutor_token = prosecutor_token.strip()
        else:
            self.prosecutor_token = secrets.token_hex(24)
            while hmac.compare_digest(self.prosecutor_token, self.auth_token):
                self.prosecutor_token = secrets.token_hex(24)
        self.allowed_peer_uids: Set[int] = set(allowed_peer_uids) if allowed_peer_uids is not None else {os.geteuid(), 0}
        self.allowed_client_roots: Tuple[Path, ...] = tuple(Path(p).resolve() for p in allowed_client_roots)
        self.allow_host_seatbelt_airgap = bool(allow_host_seatbelt_airgap)
        self._lock = threading.Lock()
        self._req_sem = threading.BoundedSemaphore(16)
        self._db_path = self.store_dir / "ledger.sqlite"
        self._audit_path = self.store_dir / "audit_chain.jsonl"
        self._head_checkpoint_path = self.key_dir / "ledger_head.sig.json"
        self._sync_public_artifacts()
        st_init = self._open_store()
        st_init.close()
        self._sync_public_artifacts()
        self._server: Optional[socketserver.BaseServer] = None
        self._thread: Optional[threading.Thread] = None
        self._lean_avail_cache: Optional[Tuple[float, bool]] = None

    def _sync_public_artifacts(self) -> None:
        pub_json = json.dumps(self.signer.public_keyring(), indent=2, sort_keys=True) + "\n"
        (self.store_dir / "keyring.pub.json").write_text(pub_json, encoding="utf-8")
        if self._head_checkpoint_path.is_file():
            shutil.copyfile(self._head_checkpoint_path, self.store_dir / "ledger_head.sig.json")

    def _open_store(self) -> ScientificRecordStore:
        pub = self.signer.public_keyring()
        owner_pubs = {pub["owner"]["key_id"]: bytes.fromhex(pub["owner"]["public_key_hex"])}
        return ScientificRecordStore(
            keypair=self.signer.get_keypair("verifier"),
            auditor_keypair=self.signer.get_keypair("auditor"),
            secondary_auditor_keypair=self.signer.get_keypair("secondary_auditor"),
            prosecutor_keypair=self.signer.get_keypair("prosecutor"),
            owner_public_keys=owner_pubs,
            db_path=self._db_path,
            audit_log_path=self._audit_path,
            head_checkpoint_path=self._head_checkpoint_path,
        )

    @property
    def bound_address(self) -> str:
        if self.socket_path is not None:
            return f"unix://{self.socket_path}"
        if isinstance(self._server, http.server.HTTPServer):
            h, p = self._server.server_address[:2]
            return f"http://{h}:{p}"
        return f"http://{self.host}:{self.port}"

    def _pinned_public_keys(self) -> Dict[str, Any]:
        return self.signer.export_pinned_public_bytes()

    def _lean_toolchain_available(self) -> bool:
        now_m = time.monotonic()
        if self._lean_avail_cache is not None and (now_m - self._lean_avail_cache[0]) < 60.0:
            return self._lean_avail_cache[1]
        try:
            from engines.lean_verifier import get_lean_environment_info
            info = get_lean_environment_info()
            avail = bool(info.get("lean_bin") and os.path.isfile(str(info["lean_bin"])))
        except Exception:
            avail = False
        self._lean_avail_cache = (now_m, avail)
        return avail

    def handle_health(self) -> Dict[str, Any]:
        return {
            "ok": True,
            "service": "plumbd-v2",
            "custody_mode": "ISOLATED_DAEMON",
            "signer_backend": self.signer.backend_name,
            "owner_key_loaded": self.signer.has_role("owner"),
            "prosecutor_capability_separated": not hmac.compare_digest(self.prosecutor_token, self.auth_token),
            "lean_toolchain_available": self._lean_toolchain_available(),
            "public_keys": self.signer.public_keyring(),
        }

    def handle_audit_verify(self) -> Dict[str, Any]:
        with self._lock:
            st = self._open_store()
            try:
                res = st.verify_audit_chain(pinned_public_keys=self._pinned_public_keys())
            finally:
                st.close()
        return {
            "ok": bool(res.get("ok")),
            "custody_mode": "ISOLATED_DAEMON",
            "audit": res,
        }

    def handle_export_bundle(self, artifact_id: str) -> Dict[str, Any]:
        aid = str(artifact_id or "").strip()
        if not aid:
            return {"ok": False, "error": "artifact_id is required"}
        with self._lock:
            st = self._open_store()
            try:
                audit_res = st.verify_audit_chain(pinned_public_keys=self._pinned_public_keys())
                if aid not in st.artifacts:
                    return {"ok": False, "error": f"unknown artifact_id {aid!r}"}
                try:
                    bundle = st.export_record_bundle(aid, enforce_egress=True)
                except VerificationError as exc:
                    return {"ok": False, "error_code": exc.code, "error": exc.message}
                q_latest = st.latest_question(bundle["original_question"]["question_id"])
                head_sig = (
                    json.loads(self._head_checkpoint_path.read_text(encoding="utf-8"))
                    if self._head_checkpoint_path.is_file()
                    else None
                )
            finally:
                st.close()
        return {
            "ok": True,
            "custody_mode": "ISOLATED_DAEMON",
            "artifact_id": aid,
            "question_status": q_latest["status"],
            "audit": audit_res,
            "head_checkpoint": head_sig,
            "public_keys": self.signer.public_keyring(),
            "bundle": bundle,
        }

    def _apply_optional_prosecution(
        self,
        st: ScientificRecordStore,
        *,
        oq: Dict[str, Any],
        form: Dict[str, Any],
        art: Dict[str, Any],
        receipts: Sequence[Dict[str, Any]],
        correspondence_audit: Optional[Dict[str, Any]],
        novelty_audit: Optional[Dict[str, Any]],
        require_dual_auditor: bool = False,
    ) -> Dict[str, Any]:
        """Sign explicit Prosecutor/Auditor correspondence & novelty verdicts (requires separate `prosecutor_token`)."""
        out: Dict[str, Any] = {
            "correspondence_id": None,
            "novelty_id": None,
            "closure_attempted": False,
            "closure_result": None,
        }
        domain_rcpts = [r for r in receipts if (r.get("verifier") or {}).get("engine") != "stage0-offline-hazard-screener"]
        if not domain_rcpts or any((r.get("verdict") or {}).get("status") != "VERIFIED" for r in domain_rcpts):
            return out
        if not isinstance(correspondence_audit, dict):
            return out
        # Support `SUBLEMMA_ONLY` MATH_CS_1A Lean bridge artifacts that record signed `TargetCorrespondence`
        # with `novelty_audit=None` (without attempting premature question closure)!
        is_bridge_corr_only = (
            novelty_audit is None
            and str(art.get("closure_role") or "").upper() == "SUBLEMMA_ONLY"
        )
        if not is_bridge_corr_only and not isinstance(novelty_audit, dict):
            return out

        ca = dict(correspondence_audit)
        na = dict(novelty_audit) if isinstance(novelty_audit, dict) else {}
        for req_ca in ("blind_restatement_agreement", "quantifier_alignment", "domain_of_validity_alignment", "correspondence_verdict"):
            if not str(ca.get(req_ca) or "").strip():
                raise ValueError(f"correspondence_audit missing mandatory field {req_ca!r}")
        if not is_bridge_corr_only:
            for req_na in ("novelty_verdict", "significance_verdict"):
                if not str(na.get(req_na) or "").strip():
                    raise ValueError(f"novelty_audit missing mandatory field {req_na!r}")

        aud_ctxs = [str(c).strip() for c in (ca.get("auditor_contexts") or []) if str(c).strip()]
        if not aud_ctxs:
            raise ValueError("correspondence_audit.auditor_contexts must provide >= 1 structured auditor model ID")
        wants_sec = bool(require_dual_auditor or ca.get("require_secondary_auditor") or len(set(aud_ctxs)) >= 2)
        if wants_sec and len(set(aud_ctxs)) < 2:
            raise ValueError("Dual-auditor correspondence requires 2 distinct auditor_contexts (never fabricated by plumbd)")
        sec_kp = self.signer.get_keypair("secondary_auditor") if wants_sec else None

        all_rcpt_ids = [r["receipt_id"] for r in receipts]
        tc = make_target_correspondence(
            question=oq,
            formalization=form,
            artifact=art,
            auditor_contexts=aud_ctxs,
            blind_restatement_agreement=str(ca["blind_restatement_agreement"]).strip(),
            quantifier_alignment=str(ca["quantifier_alignment"]).strip(),
            domain_of_validity_alignment=str(ca["domain_of_validity_alignment"]).strip(),
            unit_scale_alignment=str(ca.get("unit_scale_alignment") or "NOT_APPLICABLE").strip(),
            normative_premises_detected=bool(ca.get("normative_premises_detected", False)),
            correspondence_verdict=str(ca["correspondence_verdict"]).strip(),
            mechanical_receipt_ids=all_rcpt_ids,
            auditor_keypair=self.signer.get_keypair("auditor"),
            secondary_auditor_keypair=sec_kp,
            question_domain_cardinality=ca.get("question_domain_cardinality"),
        )
        st.add_correspondence(tc)
        out["correspondence_id"] = tc["correspondence_id"]
        if is_bridge_corr_only:
            return out

        pros_model = str(na.get("prosecutor_model_id") or na.get("prosecutor_model") or "").strip()
        if not pros_model:
            raise ValueError("novelty_audit.prosecutor_model_id is required")
        ns = make_novelty_and_significance(
            question_id=oq["question_id"],
            artifact_id=art["artifact_id"],
            artifact=art,
            prosecutor_model_id=pros_model,
            prior_work_corpus_checked=list(na.get("prior_work_corpus_checked") or ["OpenClose Live D5"]),
            novelty_verdict=str(na["novelty_verdict"]).strip(),
            significance_verdict=str(na["significance_verdict"]).strip(),
            attacks_attempted=list(na.get("attacks_attempted") or ["plumbd_audit"]),
            prosecutor_keypair=self.signer.get_keypair("prosecutor"),
        )
        st.add_novelty(ns)
        out["novelty_id"] = ns["novelty_id"]

        c_role = str(art.get("closure_role") or "")
        t_decls = (art.get("domain_input") or {}).get("target_declarations") or []
        is_refutation = c_role in ("COUNTEREXAMPLE", "COUNTEREXAMPLE_DISPROOF") or any(
            isinstance(td, dict) and td.get("declaration_role") in ("COUNTEREXAMPLE", "IMPOSSIBILITY_REFUTATION")
            for td in t_decls
        )
        if c_role in ("FULL_TARGET", "COUNTEREXAMPLE", "COUNTEREXAMPLE_DISPROOF"):
            out["closure_attempted"] = True
            try:
                if is_refutation:
                    cl = st.attempt_refute_question(
                        question_id=oq["question_id"],
                        artifact_id=art["artifact_id"],
                        correspondence_id=tc["correspondence_id"],
                        novelty_id=ns["novelty_id"],
                        require_novelty=True,
                        require_original_novelty=self.require_original_novelty,
                    )
                else:
                    cl = st.attempt_close_question(
                        question_id=oq["question_id"],
                        artifact_id=art["artifact_id"],
                        correspondence_id=tc["correspondence_id"],
                        novelty_id=ns["novelty_id"],
                        require_novelty=True,
                        require_original_novelty=self.require_original_novelty,
                    )
                out["closure_result"] = cl
            except Exception as exc:
                out["closure_error"] = str(exc)
        return out

    def _stage_client_files(self, body: Dict[str, Any], default_role: str = "proof") -> Tuple[Path, List[Tuple[str, str]]]:
        staged_dir = Path(tempfile.mkdtemp(prefix="plumbd_stage_"))
        os.chmod(staged_dir, 0o700)
        try:
            inline_files = body.get("files")
            if isinstance(inline_files, dict) and inline_files:
                manifest_specs = _materialize_inline_bundle(inline_files, staged_dir)
                return staged_dir, manifest_specs
            raw_root = str(body.get("artifact_root") or "").strip()
            if not raw_root:
                raise ValueError("Request must supply inline `files` bundle")
            rel_list: List[Tuple[str, str]] = []
            for item in (body.get("lean_files") or body.get("manifest_files") or []):
                if isinstance(item, dict):
                    rel_list.append((str(item["path"]), str(item.get("role") or default_role)))
                elif str(item).strip():
                    rel_list.append((str(item).strip(), default_role))
            manifest_specs = _safe_copy_from_allowed_root(
                Path(raw_root),
                rel_list,
                allowed_roots=self.allowed_client_roots,
                forbidden_roots=(self.key_dir, self.store_dir),
                dest_dir=staged_dir,
            )
            return staged_dir, manifest_specs
        except Exception:
            _unlock_tree_permissions(staged_dir)
            shutil.rmtree(staged_dir, ignore_errors=True)
            raise

    def handle_inspect_lean_target(self, body: Dict[str, Any]) -> Dict[str, Any]:
        if not self._lean_toolchain_available():
            return {"ok": False, "error": "ERR_LEAN_TOOLCHAIN_UNAVAILABLE: Lean 4 toolchain is not installed on this plumbd host/container"}
        from engines.lean_verifier import inspect_lean_targets
        from plumb_engine.sandbox import SandboxConfig

        staged_bundle_dir: Optional[Path] = None
        try:
            staged_bundle_dir, manifest_specs = self._stage_client_files(body, default_role="proof")
            rel_files = [str(p) for p in (body.get("lean_files") or [r for r, _ in manifest_specs]) if str(p).strip()]
            targets = [str(t) for t in (body.get("targets") or ([body["target_name"]] if body.get("target_name") else [])) if str(t).strip()]
            perm_ax = [str(a) for a in (body.get("permitted_custom_axioms") or []) if str(a).strip()]
            cpu_lim = min(max(10, int(body.get("cpu_limit_sec") or 60)), _MAX_CPU_LIMIT_SEC)
            wall_lim = min(max(10, int(body.get("wall_timeout_sec") or 90)), _MAX_WALL_TIMEOUT_SEC)
            mem_lim = min(max(512, int(body.get("memory_limit_mb") or 4096)), _MAX_MEMORY_LIMIT_MB)
            sbx_cfg = SandboxConfig(
                cpu_limit_sec=cpu_lim,
                wall_timeout_sec=wall_lim,
                memory_limit_mb=mem_lim,
                allow_lean_toolchain=True,
            )
            return inspect_lean_targets(
                lean_files=rel_files,
                artifact_root=staged_bundle_dir,
                target_declarations=targets or None,
                permitted_custom_axioms=perm_ax,
                sandbox_config=sbx_cfg,
            )
        finally:
            if staged_bundle_dir is not None:
                _unlock_tree_permissions(staged_bundle_dir)
                shutil.rmtree(staged_bundle_dir, ignore_errors=True)

    def handle_verify_lean(self, body: Dict[str, Any], *, allow_prosecution: bool = False) -> Dict[str, Any]:
        if not self._lean_toolchain_available():
            return {"ok": False, "error": "ERR_LEAN_TOOLCHAIN_UNAVAILABLE: Lean 4 toolchain is not installed on this plumbd host/container"}
        from engines.lean_verifier import verify_lean_artifact

        staged_bundle_dir: Optional[Path] = None
        try:
            staged_bundle_dir, manifest_specs = self._stage_client_files(body, default_role="proof")
            art_root = staged_bundle_dir
            rel_files = [str(p) for p in (body.get("lean_files") or [r for r, _ in manifest_specs]) if str(p).strip()]

            target_name = str(body.get("target_name") or "").strip()
            problem_statement = str(body.get("problem_statement") or "Verify Lean theorem").strip()
            raw_expected_pp = str(body.get("expected_pp_type") or "").strip()
            expected_pp_type = raw_expected_pp[len("PP_ALL:"):].strip() if raw_expected_pp.startswith("PP_ALL:") else raw_expected_pp
            expected_closure_sha = body.get("expected_transitive_closure_sha256")
            closure_role = str(body.get("closure_role") or "FULL_TARGET").strip()
            declaration_role = str(body.get("declaration_role") or "MAIN_CLAIM").strip()
            lean_mode = str(body.get("lean_verification_mode") or "STRICT_STATIC_SANDBOX").strip().upper()
            req_seatbelt_airgap = bool(body.get("allow_airgapped_seatbelt_for_host_lean", False))
            if req_seatbelt_airgap and not self.allow_host_seatbelt_airgap:
                return {"ok": False, "error": "allow_airgapped_seatbelt_for_host_lean is disabled by plumbd security policy"}
            raw_req_exact = body.get("require_exact_target_match")
            if raw_req_exact is False:
                if allow_prosecution and (body.get("correspondence_audit") or body.get("novelty_audit")):
                    return {"ok": False, "error": "require_exact_target_match=False cannot be combined with root prosecution"}
                require_exact = False
                if closure_role in ("FULL_TARGET", "COUNTEREXAMPLE"):
                    closure_role = "SUBLEMMA_ONLY"
            else:
                require_exact = True if closure_role in ("FULL_TARGET", "COUNTEREXAMPLE") else bool(True if raw_req_exact is None else raw_req_exact)

            if not rel_files or not target_name:
                return {"ok": False, "error": "lean_files and target_name are required"}

            cpu_lim = min(max(1, int(body.get("cpu_limit_sec") or 60)), _MAX_CPU_LIMIT_SEC)
            wall_lim = min(max(5, int(body.get("wall_timeout_sec") or 90)), _MAX_WALL_TIMEOUT_SEC)
            mem_lim = min(max(256, int(body.get("memory_limit_mb") or 4096)), _MAX_MEMORY_LIMIT_MB)

            manifest_files = build_file_manifest_entries(art_root, [(rel, "proof") for rel in rel_files])
            with self._lock:
                st = self._open_store()
                try:
                    oq = make_original_question(
                        verbatim_text=problem_statement,
                        domain_categories=["MATH_CS"],
                    )
                    qid = oq["question_id"]
                    existing_revs = st.questions.get(qid) or []
                    if existing_revs:
                        oq = existing_revs[-1]
                    else:
                        st.add_question(oq)

                    stmt_repr = f"PP_ALL:{expected_pp_type}" if expected_pp_type else f"LEAN_TARGET:{target_name}"
                    pin_mode_req = str(body.get("pinning_mode") or "").strip().upper()
                    if not allow_prosecution:
                        # Unprivileged worker-only requests (`auth_token`) can NEVER mint an EXTERNAL_PINNED
                        # or DUAL_FORMALIZED_PINNED formalization (defeats worker self-pinning in daemon mode!).
                        pin_mode_req = "SELF_PINNED_FROM_SUBMISSION"
                    elif pin_mode_req not in ("EXTERNAL_PINNED", "DUAL_FORMALIZED_PINNED", "SELF_PINNED_FROM_SUBMISSION"):
                        pin_mode_req = "EXTERNAL_PINNED" if expected_pp_type else "SELF_PINNED_FROM_SUBMISSION"
                    if (
                        closure_role in ("FULL_TARGET", "COUNTEREXAMPLE")
                        and allow_prosecution
                        and (body.get("correspondence_audit") or body.get("novelty_audit"))
                    ):
                        from plumb_engine._closure_rules import is_tautological_lean_pp_type as _is_taut_svc
                        if pin_mode_req == "SELF_PINNED_FROM_SUBMISSION" or not expected_pp_type:
                            return {"ok": False, "error": "ERR_UNPINNED_ROOT_CLOSURE: FULL_TARGET/COUNTEREXAMPLE prosecution requires an externally pinned expected_pp_type"}
                        if _is_taut_svc(expected_pp_type):
                            return {"ok": False, "error": "ERR_TAUTOLOGICAL_ROOT_TARGET: expected_pp_type is a trivial/ground tautology and cannot close a parent research question"}
                    form = make_formalization(
                        question_id=oq["question_id"],
                        question_revision=int(oq["revision"]),
                        revision=1,
                        envelope_category="MATH_CS",
                        sub_envelope="MATH_CS_1A",
                        epistemic_classes=["FORMAL_DEDUCTION"],
                        statement_representation=stmt_repr,
                        expected_target_declarations=[target_name],
                        expected_transitive_closure_sha256=expected_closure_sha,
                        pinning_mode=pin_mode_req,
                    )
                    if form["formalization_id"] not in st.formalizations:
                        st.add_formalization(form)
                    else:
                        existing_form = st.formalizations[form["formalization_id"]][-1]
                        for _pin_k in (
                            "question_id",
                            "question_revision",
                            "envelope_category",
                            "sub_envelope",
                            "epistemic_classes",
                            "statement_canonical_sha256",
                            "statement_representation",
                            "expected_target_declarations",
                            "expected_transitive_closure_sha256",
                            "pinning_mode",
                            "domain_cardinality",
                            "finite_bound_spec",
                        ):
                            if existing_form.get(_pin_k) != form.get(_pin_k):
                                return {
                                    "ok": False,
                                    "error": f"Formalization ID collision on `{_pin_k}` pin; refusing silent reuse of existing formalization {form['formalization_id']}",
                                }
                        form = existing_form

                    locks = [
                        make_real_toolchain_lock("lean4", "4.35.0", "lean"),
                        make_real_toolchain_lock("plumb-engine", "2.1.0", "python"),
                    ]
                    support_sets = [
                        {
                            "support_set_id": "sup_primary",
                            "edges": [
                                {"upstream_id": oq["question_id"], "upstream_type": "OriginalQuestion", "upstream_revision": oq["revision"], "dependency_kind": "LOGICAL_SUPPORT"},
                                {"upstream_id": form["formalization_id"], "upstream_type": "Formalization", "upstream_revision": form["revision"], "dependency_kind": "LOGICAL_SUPPORT"},
                            ],
                        }
                    ]
                    art = make_checked_artifact(
                        question_id=oq["question_id"],
                        question_revision=int(oq["revision"]),
                        formalization_id=form["formalization_id"],
                        formalization_revision=int(form["revision"]),
                        envelope_category="MATH_CS",
                        sub_envelope="MATH_CS_1A",
                        epistemic_classes=["FORMAL_DEDUCTION"],
                        closure_role=closure_role,
                        files=manifest_files,
                        toolchain_locks=locks,
                        environment_digest=compute_environment_digest(["lean", "leanchecker", "nanoda_bin"]),
                        assumptions_ledger=list(body.get("assumptions_ledger") or []),
                        support_sets=support_sets,
                        domain_input={
                            "prover": "lean4",
                            "requested_axiom_profile": str(body.get("axiom_profile") or "STANDARD_CLASSICAL"),
                            "target_declarations": [{"fully_qualified_name": target_name, "declaration_role": declaration_role}],
                            "non_vacuity_witnesses": list(body.get("non_vacuity_witnesses") or []),
                            "necessity_witnesses": list(body.get("necessity_witnesses") or []),
                            "build_config_kind": "DECLARATIVE_LOCKED_TOML_ONLY",
                        },
                    )
                    if art["artifact_id"] in st.artifacts:
                        salt_h = sha256_bytes(
                            f"{art['artifact_id']}:{closure_role}:{require_exact}:{lean_mode}:{len(st.artifacts)}".encode("utf-8")
                        )[:8]
                        art = {**art, "artifact_id": f"{art['artifact_id']}{salt_h}"}
                    _, s0_rcpt, s0_disc = st.add_artifact(art, artifact_root=art_root)
                    s0_verd = s0_rcpt.get("verdict") or {}
                    if (
                        s0_verd.get("status") != "VERIFIED"
                        or bool((s0_verd.get("machine_checks") or {}).get("hold_required"))
                        or str((s0_disc or {}).get("state") or "") in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                    ):
                        return {
                            "ok": False,
                            "custody_mode": "ISOLATED_DAEMON",
                            "signer_backend": self.signer.backend_name,
                            "question_id": oq["question_id"],
                            "question_status": st.questions[oq["question_id"]][-1]["status"],
                            "formalization_id": form["formalization_id"],
                            "artifact_id": art["artifact_id"],
                            "status": "QUARANTINED" if bool((s0_verd.get("machine_checks") or {}).get("hold_required")) else s0_verd.get("status"),
                            "error_codes": list(s0_verd.get("error_codes") or ["ERR_HOLD_CONFLICT"]),
                            "error": "Stage-0 hazard/normative screening quarantined or rejected artifact; execution and export blocked",
                            "stage0_receipt": s0_rcpt,
                        }

                    sbx_cfg = SandboxConfig(
                        cpu_limit_sec=cpu_lim,
                        wall_timeout_sec=wall_lim,
                        memory_limit_mb=mem_lim,
                        allow_lean_toolchain=True,
                        prefer_oci=bool(body.get("prefer_oci", True)),
                    )
                finally:
                    st.close()
                    self._sync_public_artifacts()
            # Release self._lock during slow sandboxed Lean verification so BoundedSemaphore(16)
            # enables true concurrent verification across multi-branch campaigns!
            receipt = verify_lean_artifact(
                keypair=self.signer.get_keypair("verifier"),
                question=oq,
                formalization=form,
                artifact=art,
                artifact_root=art_root,
                expected_canonical_type=expected_pp_type or None,
                require_exact_target_match=require_exact,
                sandbox_config=sbx_cfg,
                lean_verification_mode=lean_mode,
                allow_airgapped_seatbelt_for_host_lean=req_seatbelt_airgap,
            )
            with self._lock:
                st = self._open_store()
                try:
                    st.add_receipt(receipt, require_verified=False)
                    receipt_sha = jcs_sha256(receipt)
                    receipts_dir = self.store_dir / "receipts"
                    receipts_dir.mkdir(parents=True, exist_ok=True)
                    (receipts_dir / f"{receipt['receipt_id']}.json").write_text(
                        json.dumps(receipt, indent=2, sort_keys=True), encoding="utf-8"
                    )

                    pros_out = {}
                    if allow_prosecution and (body.get("correspondence_audit") or body.get("novelty_audit")):
                        pros_out = self._apply_optional_prosecution(
                            st,
                            oq=oq,
                            form=form,
                            art=art,
                            receipts=[s0_rcpt, receipt],
                            correspondence_audit=body.get("correspondence_audit"),
                            novelty_audit=body.get("novelty_audit"),
                        )
                    q_status = st.questions[oq["question_id"]][-1]["status"]
                    exported_bundle = st.export_record_bundle(art["artifact_id"])
                finally:
                    st.close()
                    self._sync_public_artifacts()
        finally:
            if staged_bundle_dir is not None:
                _unlock_tree_permissions(staged_bundle_dir)
                shutil.rmtree(staged_bundle_dir, ignore_errors=True)

        verdict = receipt.get("verdict") or {}
        mchecks = verdict.get("machine_checks") or {}
        return {
            "ok": verdict.get("status") == "VERIFIED",
            "custody_mode": "ISOLATED_DAEMON",
            "signer_backend": self.signer.backend_name,
            "question_id": oq["question_id"],
            "question_status": q_status,
            "formalization_id": form["formalization_id"],
            "artifact_id": art["artifact_id"],
            "receipt_id": receipt["receipt_id"],
            "receipt_sha256": receipt_sha,
            "status": verdict.get("status"),
            "epistemic_ceiling": verdict.get("epistemic_ceiling"),
            "error_codes": verdict.get("error_codes") or [],
            "lean_verification_mode": mchecks.get("lean_verification_mode", lean_mode),
            "machine_checks": mchecks,
            "prosecution": pros_out,
            "receipt": receipt,
            "bundle": exported_bundle,
        }

    def handle_verify_domain(self, body: Dict[str, Any], *, allow_prosecution: bool = False) -> Dict[str, Any]:
        """Verify non-Lean (`MATH_CS_1B`, `PHYSICS`, `CHEMISTRY`, `BIOLOGY`, `EMPIRICAL_SOCIAL_POLICY`) bundles inside `plumbd`."""
        from engines.empirical_interval_verifier import (
            verify_b6e6_artifact,
            verify_biology_artifact,
            verify_chemistry_manifest_and_assay,
            verify_interval_enclosure,
            verify_physics_numerics,
        )
        from engines.exact_symbolic_verifier import (
            verify_chemistry_identity_and_stoichiometry,
            verify_math_1b_artifact,
            verify_physics_dimensions_and_symmetries,
        )

        staged_dir: Optional[Path] = None
        try:
            staged_dir, manifest_specs = self._stage_client_files(body, default_role="certificate")
            manifest_files = build_file_manifest_entries(staged_dir, manifest_specs)
            use_oci = bool(body.get("prefer_oci", True))
            v_kp = self.signer.get_keypair("verifier")

            with self._lock:
                st = self._open_store()
                try:
                    if isinstance(body.get("question"), dict):
                        q_in = body["question"]
                        oq = make_original_question(
                            verbatim_text=str(q_in.get("verbatim_text") or body.get("problem_statement") or "Verify domain artifact").strip(),
                            domain_categories=list(q_in.get("domain_categories") or [str(body.get("envelope_category") or "MATH_CS")]),
                            domain_cardinality=q_in.get("domain_cardinality") or body.get("domain_cardinality"),
                            status="OPEN",
                        )
                    else:
                        oq = make_original_question(
                            verbatim_text=str(body.get("problem_statement") or "Verify domain artifact").strip(),
                            domain_categories=[str(body.get("envelope_category") or "MATH_CS")],
                            domain_cardinality=body.get("domain_cardinality"),
                        )
                    qid = oq["question_id"]
                    if qid not in st.questions:
                        st.add_question(oq)
                    else:
                        oq = st.questions[qid][-1]

                    if isinstance(body.get("formalization"), dict):
                        form = dict(body["formalization"])
                        if str(form.get("question_id") or "") != str(oq["question_id"]):
                            return {
                                "ok": False,
                                "error": f"Client-supplied formalization question_id {form.get('question_id')!r} != {oq['question_id']!r}",
                            }
                        if not allow_prosecution and str(form.get("sub_envelope") or "").upper() in ("MATH_CS_1A", "MATH_CS_1B"):
                            if str(form.get("pinning_mode") or "").strip().upper() in ("EXTERNAL_PINNED", "DUAL_FORMALIZED_PINNED"):
                                return {
                                    "ok": False,
                                    "error": "ERR_UNPINNED_ROOT_CLOSURE: worker-only token cannot mint EXTERNAL_PINNED formalization",
                                }
                    else:
                        env_cat = str(body.get("envelope_category") or "MATH_CS")
                        sub_env = str(body.get("sub_envelope") or env_cat)
                        dom_pin_req = str(body.get("pinning_mode") or "").strip().upper()
                        if dom_pin_req not in ("EXTERNAL_PINNED", "DUAL_FORMALIZED_PINNED", "SELF_PINNED_FROM_SUBMISSION"):
                            dom_pin_req = None
                        if not allow_prosecution and sub_env.upper() in ("MATH_CS_1A", "MATH_CS_1B"):
                            dom_pin_req = "SELF_PINNED_FROM_SUBMISSION"
                        form = make_formalization(
                            question_id=oq["question_id"],
                            question_revision=int(oq["revision"]),
                            envelope_category=env_cat,
                            sub_envelope=sub_env,
                            epistemic_classes=list(body.get("epistemic_classes") or ["EXACT_COMPUTATION"]),
                            statement_representation=str(body.get("statement_representation") or oq["verbatim_text"]),
                            domain_cardinality=body.get("domain_cardinality"),
                            finite_bound_spec=body.get("finite_bound_spec"),
                            pinning_mode=dom_pin_req,
                        )
                    if form["formalization_id"] not in st.formalizations:
                        st.add_formalization(form)
                    else:
                        existing_form = st.formalizations[form["formalization_id"]][-1]
                        for _pin_k in (
                            "question_id",
                            "question_revision",
                            "envelope_category",
                            "sub_envelope",
                            "epistemic_classes",
                            "statement_canonical_sha256",
                            "statement_representation",
                            "expected_target_declarations",
                            "expected_transitive_closure_sha256",
                            "pinning_mode",
                            "domain_cardinality",
                            "finite_bound_spec",
                        ):
                            if existing_form.get(_pin_k) != form.get(_pin_k):
                                return {
                                    "ok": False,
                                    "error": f"Formalization ID collision on `{_pin_k}` pin; refusing silent reuse of existing formalization {form['formalization_id']}",
                                }
                        form = existing_form

                    if isinstance(body.get("artifact"), dict):
                        raw_art = dict(body["artifact"])
                        art = make_checked_artifact(
                            question_id=oq["question_id"],
                            question_revision=int(oq["revision"]),
                            formalization_id=form["formalization_id"],
                            formalization_revision=int(form["revision"]),
                            envelope_category=raw_art["envelope_category"],
                            sub_envelope=raw_art["sub_envelope"],
                            epistemic_classes=raw_art["epistemic_classes"],
                            closure_role=raw_art["closure_role"],
                            files=manifest_files,
                            toolchain_locks=raw_art.get("artifact_manifest", {}).get("toolchain_locks") or [make_real_toolchain_lock("plumb-engine", "2.1.0", "python")],
                            environment_digest=raw_art.get("artifact_manifest", {}).get("environment_digest") or compute_environment_digest(["python3"]),
                            assumptions_ledger=raw_art.get("assumptions_ledger") or [],
                            support_sets=raw_art.get("support_sets") or [],
                            domain_input=raw_art["domain_input"],
                            artifact_id=raw_art.get("artifact_id"),
                        )
                    else:
                        art = make_checked_artifact(
                            question_id=oq["question_id"],
                            question_revision=int(oq["revision"]),
                            formalization_id=form["formalization_id"],
                            formalization_revision=int(form["revision"]),
                            envelope_category=form["envelope_category"],
                            sub_envelope=form["sub_envelope"],
                            epistemic_classes=form["epistemic_classes"],
                            closure_role=str(body.get("closure_role") or "FULL_TARGET"),
                            files=manifest_files,
                            toolchain_locks=[make_real_toolchain_lock("plumb-engine", "2.1.0", "python")],
                            environment_digest=compute_environment_digest(["python3"]),
                            assumptions_ledger=list(body.get("assumptions_ledger") or []),
                            support_sets=[
                                {
                                    "support_set_id": "s0",
                                    "edges": [
                                        {
                                            "upstream_id": oq["question_id"],
                                            "upstream_type": "OriginalQuestion",
                                            "upstream_revision": int(oq["revision"]),
                                            "dependency_kind": "LOGICAL_SUPPORT",
                                        },
                                        {
                                            "upstream_id": form["formalization_id"],
                                            "upstream_type": "Formalization",
                                            "upstream_revision": int(form["revision"]),
                                            "dependency_kind": "LOGICAL_SUPPORT",
                                        },
                                        *[
                                            {
                                                "upstream_id": str(br_id),
                                                "upstream_type": "CheckedArtifact",
                                                "upstream_revision": 1,
                                                "dependency_kind": "LOGICAL_SUPPORT",
                                            }
                                            for br_id in (body.get("verified_bridge_ids") or [])
                                            if str(br_id).strip()
                                        ],
                                    ],
                                }
                            ],
                            domain_input=dict(body["domain_input"]),
                        )

                    if art["artifact_id"] in st.artifacts:
                        salt_hd = sha256_bytes(
                            f"{art['artifact_id']}:{art.get('closure_role')}:{len(st.artifacts)}".encode("utf-8")
                        )[:8]
                        art = {**art, "artifact_id": f"{art['artifact_id']}{salt_hd}"}
                    _, s0_rcpt, s0_disc_d = st.add_artifact(art, artifact_root=staged_dir)
                    s0_verd_d = s0_rcpt.get("verdict") or {}
                    if (
                        s0_verd_d.get("status") != "VERIFIED"
                        or bool((s0_verd_d.get("machine_checks") or {}).get("hold_required"))
                        or str((s0_disc_d or {}).get("state") or "") in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                    ):
                        return {
                            "ok": False,
                            "custody_mode": "ISOLATED_DAEMON",
                            "signer_backend": self.signer.backend_name,
                            "question_id": oq["question_id"],
                            "question_status": st.questions[oq["question_id"]][-1]["status"],
                            "formalization_id": form["formalization_id"],
                            "artifact_id": art["artifact_id"],
                            "status": "QUARANTINED" if bool((s0_verd_d.get("machine_checks") or {}).get("hold_required")) else s0_verd_d.get("status"),
                            "error_codes": list(s0_verd_d.get("error_codes") or ["ERR_HOLD_CONFLICT"]),
                            "error": "Stage-0 hazard/normative screening quarantined or rejected artifact; execution and export blocked",
                            "stage0_receipt": s0_rcpt,
                        }
                    sub_env = art["sub_envelope"]
                    env_cat = art["envelope_category"]
                    di = art["domain_input"]
                    req_bridges = list(body.get("verified_bridge_ids") or [])
                    v_bridges = st.verify_registered_1a_bridge_ids(
                        oq["question_id"],
                        int(oq["revision"]),
                        candidate_ids=req_bridges if req_bridges else None,
                    )
                finally:
                    st.close()
                    self._sync_public_artifacts()
            # Release self._lock during slow sandboxed domain verification for concurrent throughput!
            domain_rcpts: List[Dict[str, Any]] = []
            if sub_env == "MATH_CS_1B":
                if di.get("certificate_format") == "INTERVAL_ARB_CERT":
                    domain_rcpts.append(
                        verify_interval_enclosure(
                            keypair=v_kp,
                            artifact=art,
                            artifact_root=staged_dir,
                            certificate_rel_path=str(di["certificate_path"]),
                            question=oq,
                            formalization=form,
                            verified_bridge_ids=v_bridges,
                            prefer_oci=use_oci,
                        )
                    )
                else:
                    domain_rcpts.append(
                        verify_math_1b_artifact(
                            keypair=v_kp,
                            artifact=art,
                            artifact_root=staged_dir,
                            question=oq,
                            formalization=form,
                            verified_bridge_ids=v_bridges,
                            prefer_oci=use_oci,
                        )
                    )
            elif env_cat == "PHYSICS" or sub_env.startswith("PHYSICS"):
                domain_rcpts.append(
                    verify_physics_dimensions_and_symmetries(
                        keypair=v_kp,
                        artifact=art,
                        artifact_root=staged_dir,
                        question=oq,
                        formalization=form,
                        prefer_oci=use_oci,
                    )
                )
                nspec_svc = di.get("numerical_spec") or {}
                nmode_svc = str(nspec_svc.get("mode") or "NONE")
                enc_p = nspec_svc.get("enclosure_certificate_path")
                if nmode_svc not in ("NONE", "RIGOROUS_ENCLOSURE") or di.get("empirical_calibration_spec") is not None:
                    domain_rcpts.append(verify_physics_numerics(keypair=v_kp, artifact=art, artifact_root=staged_dir, question=oq, formalization=form, prefer_oci=use_oci))
                if enc_p or nmode_svc == "RIGOROUS_ENCLOSURE":
                    domain_rcpts.append(verify_interval_enclosure(keypair=v_kp, artifact=art, artifact_root=staged_dir, certificate_rel_path=str(enc_p or ""), question=oq, formalization=form, prefer_oci=use_oci))
            elif env_cat == "CHEMISTRY" or sub_env.startswith("CHEMISTRY"):
                domain_rcpts.append(verify_chemistry_identity_and_stoichiometry(keypair=v_kp, artifact=art, artifact_root=staged_dir, question=oq, formalization=form))
                if di.get("computational_spec") is not None or di.get("experimental_assay_spec") is not None:
                    domain_rcpts.append(verify_chemistry_manifest_and_assay(keypair=v_kp, artifact=art, artifact_root=staged_dir, question=oq, formalization=form))
            elif env_cat == "BIOLOGY" or sub_env.startswith("BIOLOGY"):
                domain_rcpts.append(verify_biology_artifact(keypair=v_kp, artifact=art, artifact_root=staged_dir, question=oq, formalization=form, prefer_oci=use_oci))
            elif env_cat in ("EMPIRICAL_SOCIAL_POLICY", "ENGINEERING", "EMPIRICAL_CAUSAL_POLICY") or sub_env in ("EMPIRICAL_SOCIAL_POLICY", "B6_EMPIRICAL_CAUSAL", "E6_ENGINEERING", "ENGINEERING", "EMPIRICAL_CAUSAL_POLICY"):
                domain_rcpts.append(verify_b6e6_artifact(keypair=v_kp, artifact=art, artifact_root=staged_dir, stage0_receipt=s0_rcpt, question=oq, formalization=form, prefer_oci=use_oci))
            else:
                return {"ok": False, "error": f"Unsupported domain envelope {env_cat!r}/{sub_env!r}"}

            with self._lock:
                st = self._open_store()
                try:
                    receipts_dir = self.store_dir / "receipts"
                    receipts_dir.mkdir(parents=True, exist_ok=True)
                    for dr in domain_rcpts:
                        st.add_receipt(dr, require_verified=False)
                        (receipts_dir / f"{dr['receipt_id']}.json").write_text(
                            json.dumps(dr, indent=2, sort_keys=True), encoding="utf-8"
                        )

                    pros_out = {}
                    if allow_prosecution and (body.get("correspondence_audit") or body.get("novelty_audit")):
                        pros_out = self._apply_optional_prosecution(
                            st,
                            oq=oq,
                            form=form,
                            art=art,
                            receipts=[s0_rcpt, *domain_rcpts],
                            correspondence_audit=body.get("correspondence_audit"),
                            novelty_audit=body.get("novelty_audit"),
                        )
                    q_status = st.questions[oq["question_id"]][-1]["status"]
                    exported_bundle = st.export_record_bundle(art["artifact_id"])
                finally:
                    st.close()
                    self._sync_public_artifacts()
        finally:
            if staged_dir is not None:
                _unlock_tree_permissions(staged_dir)
                shutil.rmtree(staged_dir, ignore_errors=True)

        all_ok = bool(domain_rcpts) and all((r.get("verdict") or {}).get("status") == "VERIFIED" for r in domain_rcpts)
        return {
            "ok": all_ok,
            "custody_mode": "ISOLATED_DAEMON",
            "signer_backend": self.signer.backend_name,
            "question_id": oq["question_id"],
            "question_status": q_status,
            "formalization_id": form["formalization_id"],
            "artifact_id": art["artifact_id"],
            "receipt_ids": [r["receipt_id"] for r in domain_rcpts],
            "receipts": domain_rcpts,
            "stage0_receipt": s0_rcpt,
            "prosecution": pros_out,
            "bundle": exported_bundle,
        }

    def handle_prosecute(self, body: Dict[str, Any]) -> Dict[str, Any]:
        """Dedicated prosecutor-only endpoint (`/v1/prosecute`) for already-verified artifacts."""
        aid = str(body.get("artifact_id") or "").strip()
        if not aid:
            return {"ok": False, "error": "artifact_id is required"}
        with self._lock:
            st = self._open_store()
            try:
                if aid not in st.artifacts:
                    return {"ok": False, "error": f"unknown artifact_id {aid!r}"}
                art = st.artifacts[aid]
                oq = st.latest_question(art["question_id"])
                form = next(
                    (f for f in st.formalizations.get(art["formalization_id"], []) if f["revision"] == art["formalization_revision"]),
                    st.formalizations[art["formalization_id"]][-1],
                )
                rcpts = [r for r in st.receipts.values() if r["artifact_id"] == aid]
                pros_out = self._apply_optional_prosecution(
                    st,
                    oq=oq,
                    form=form,
                    art=art,
                    receipts=rcpts,
                    correspondence_audit=body.get("correspondence_audit"),
                    novelty_audit=body.get("novelty_audit"),
                    require_dual_auditor=bool(body.get("require_dual_auditor", False)),
                )
                q_status = st.latest_question(oq["question_id"])["status"]
                bundle = st.export_record_bundle(aid)
            finally:
                st.close()
                self._sync_public_artifacts()
        return {
            "ok": bool(pros_out.get("correspondence_id") and pros_out.get("novelty_id")),
            "custody_mode": "ISOLATED_DAEMON",
            "artifact_id": aid,
            "question_id": oq["question_id"],
            "question_status": q_status,
            "prosecution": pros_out,
            "bundle": bundle,
        }

    def _make_handler(self):
        daemon = self

        class _Handler(http.server.BaseHTTPRequestHandler):
            def setup(self) -> None:
                try:
                    self.request.settimeout(30.0)
                except Exception:
                    pass
                super().setup()

            def log_message(self, format: str, *args: Any) -> None:
                pass

            def _check_auth(self, *, require_prosecutor: bool = False) -> Tuple[int, str]:
                hdr = str(self.headers.get("Authorization") or "")
                bearer_ok = hmac.compare_digest(hdr, f"Bearer {daemon.auth_token}")
                if daemon.socket_path is not None:
                    peer_uid = _get_unix_socket_peer_uid(self.request)
                    if peer_uid is not None and peer_uid not in daemon.allowed_peer_uids:
                        return 403, f"unix socket peer UID {peer_uid} unauthorized"
                    if not bearer_ok:
                        return 401, "missing or invalid bearer token on unix socket"
                else:
                    if not bearer_ok:
                        return 401, "invalid bearer token"

                if require_prosecutor:
                    ptok = str(self.headers.get("X-Plumb-Role-Token") or "")
                    if not ptok or not hmac.compare_digest(ptok, daemon.prosecutor_token):
                        return 403, "missing or invalid X-Plumb-Role-Token for prosecutor authority"
                return 200, ""

            def _send_json(self, code: int, obj: Dict[str, Any]) -> None:
                raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)

            def do_GET(self) -> None:
                code_a, why_a = self._check_auth()
                if code_a != 200:
                    self._send_json(code_a, {"ok": False, "error": f"unauthorized: {why_a}"})
                    return
                parsed = urlparse(self.path)
                if parsed.path == "/v1/health":
                    self._send_json(200, daemon.handle_health())
                elif parsed.path == "/v1/keyring.pub":
                    self._send_json(200, {"ok": True, "public_keys": daemon.signer.public_keyring()})
                elif parsed.path == "/v1/audit/verify":
                    self._send_json(200, daemon.handle_audit_verify())
                elif parsed.path == "/v1/export_bundle":
                    qs = parse_qs(parsed.query)
                    aid = (qs.get("artifact_id") or [""])[0]
                    res = daemon.handle_export_bundle(aid)
                    self._send_json(200 if res.get("ok") else 404, res)
                else:
                    self._send_json(404, {"ok": False, "error": f"unknown endpoint {self.path}"})

            def do_POST(self) -> None:
                parsed = urlparse(self.path)
                # 1. Authenticate BEFORE reading any request body bytes!
                pre_code, pre_why = self._check_auth(require_prosecutor=(parsed.path == "/v1/prosecute"))
                if pre_code != 200:
                    self._send_json(pre_code, {"ok": False, "error": f"unauthorized: {pre_why}"})
                    return

                if not daemon._req_sem.acquire(timeout=15.0):
                    self._send_json(503, {"ok": False, "error": "plumbd concurrency limit reached"})
                    return
                try:
                    try:
                        length = int(self.headers.get("Content-Length") or "-1")
                    except ValueError:
                        self._send_json(400, {"ok": False, "error": "invalid Content-Length header"})
                        return
                    if length < 0:
                        self._send_json(411, {"ok": False, "error": "Content-Length header required"})
                        return
                    if length > _MAX_POST_BYTES:
                        self._send_json(413, {"ok": False, "error": f"request bundle exceeds {_MAX_POST_BYTES} byte limit"})
                        return
                    try:
                        chunks: List[bytes] = []
                        rem = length
                        while rem > 0:
                            blk = self.rfile.read(min(65536, rem))
                            if not blk:
                                raise ValueError("truncated request body")
                            chunks.append(blk)
                            rem -= len(blk)
                        body = json.loads(b"".join(chunks).decode("utf-8")) if length > 0 else {}
                        if not isinstance(body, dict):
                            raise ValueError("JSON body must be an object")
                    except Exception as exc:
                        self._send_json(400, {"ok": False, "error": f"invalid JSON body: {exc}"})
                        return

                    wants_pros = bool(parsed.path == "/v1/prosecute" or body.get("correspondence_audit") or body.get("novelty_audit"))
                    if wants_pros:
                        p_code, p_why = self._check_auth(require_prosecutor=True)
                        if p_code != 200:
                            self._send_json(p_code, {"ok": False, "error": f"forbidden: {p_why}"})
                            return

                    if parsed.path in ("/v1/verify/lean", "/v1/submit/lean_bundle"):
                        try:
                            res = daemon.handle_verify_lean(body, allow_prosecution=wants_pros)
                            self._send_json(200, res)
                        except PermissionError as exc:
                            self._send_json(403, {"ok": False, "error": str(exc)})
                        except Exception as exc:
                            self._send_json(500, {"ok": False, "error": f"plumbd verify_lean error: {exc}"})
                    elif parsed.path == "/v1/inspect/lean_target":
                        try:
                            res = daemon.handle_inspect_lean_target(body)
                            self._send_json(200, res)
                        except PermissionError as exc:
                            self._send_json(403, {"ok": False, "error": str(exc)})
                        except Exception as exc:
                            self._send_json(500, {"ok": False, "error": f"plumbd inspect_lean_target error: {exc}"})
                    elif parsed.path == "/v1/verify/domain":
                        try:
                            res = daemon.handle_verify_domain(body, allow_prosecution=wants_pros)
                            self._send_json(200, res)
                        except PermissionError as exc:
                            self._send_json(403, {"ok": False, "error": str(exc)})
                        except Exception as exc:
                            self._send_json(500, {"ok": False, "error": f"plumbd verify_domain error: {exc}"})
                    elif parsed.path == "/v1/prosecute":
                        try:
                            res = daemon.handle_prosecute(body)
                            self._send_json(200 if res.get("ok") else 400, res)
                        except Exception as exc:
                            self._send_json(400, {"ok": False, "error": f"plumbd prosecute error: {exc}"})
                    elif parsed.path == "/v1/export_bundle":
                        res = daemon.handle_export_bundle(str(body.get("artifact_id") or ""))
                        self._send_json(200 if res.get("ok") else 404, res)
                    else:
                        self._send_json(404, {"ok": False, "error": f"unknown endpoint {self.path}"})
                finally:
                    daemon._req_sem.release()

        return _Handler

    def start(self) -> str:
        handler = self._make_handler()
        if self.socket_path is not None:
            self.socket_path.parent.mkdir(parents=True, exist_ok=True)
            if self.socket_path.exists():
                self.socket_path.unlink()
            self._server = _ThreadingUnixHTTPServer(str(self.socket_path), handler)
            os.chmod(self.socket_path, 0o600)
        else:
            self._server = _ThreadingTCPHTTPServer((self.host, self.port), handler)
        self._thread = threading.Thread(target=self._server.serve_forever, daemon=True)
        self._thread.start()
        return self.bound_address

    def stop(self) -> None:
        if self._server is not None:
            try:
                self._server.shutdown()
                self._server.server_close()
            except Exception:
                pass
            self._server = None
        if self.socket_path is not None and self.socket_path.exists():
            try:
                self.socket_path.unlink()
            except OSError:
                pass

    def __enter__(self) -> "PlumbDaemon":
        self.start()
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.stop()


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Privilege-separated OpenClose Plumb daemon (plumbd)")
    ap.add_argument("--store-dir", required=True, help="Directory for ledger.sqlite and audit_chain.jsonl")
    ap.add_argument("--key-dir", required=True, help="Isolated 0o700 key directory (private volume in container)")
    ap.add_argument("--socket-path", default="", help="Optional 0o600 Unix domain socket path")
    ap.add_argument("--host", default="127.0.0.1", help="TCP bind host when --socket-path is not used (default: 127.0.0.1)")
    ap.add_argument("--port", type=int, default=8788, help="TCP bind port")
    ap.add_argument("--allowed-client-root", action="append", default=[], help="Optional allowlisted client root for local read-only staging")
    ap.add_argument("--plaintext-role-files", action="store_true", help="Opt out of AES-256-GCM envelope encryption and use SeparatedRoleDirSigner")
    ap.add_argument("--envelope-kms", action="store_true", help="Use AES-256-GCM envelope-encrypted role keys (default)")
    args = ap.parse_args(list(argv) if argv is not None else None)

    auth_tok = os.environ.get("OPENCLOSE_PLUMBD_TOKEN", "").strip() or secrets.token_hex(24)
    pros_tok = os.environ.get("OPENCLOSE_PLUMBD_PROSECUTOR_TOKEN", "").strip()
    if not pros_tok or hmac.compare_digest(pros_tok, auth_tok):
        pros_tok = secrets.token_hex(24)
        while hmac.compare_digest(pros_tok, auth_tok):
            pros_tok = secrets.token_hex(24)
    signer: SignerBackend = (
        SeparatedRoleDirSigner(args.key_dir, allow_owner_signing=False)
        if (args.plaintext_role_files and not args.envelope_kms)
        else EnvelopeEncryptedEd25519Signer(args.key_dir, allow_owner_signing=False)
    )
    daemon = PlumbDaemon(
        store_dir=args.store_dir,
        key_dir=args.key_dir,
        socket_path=args.socket_path or None,
        host=args.host,
        port=args.port,
        auth_token=auth_tok,
        prosecutor_token=pros_tok,
        signer=signer,
        allowed_client_roots=args.allowed_client_root,
    )
    addr = daemon.start()
    print(json.dumps({"ok": True, "bound_address": addr, "signer_backend": signer.backend_name}), flush=True)
    try:
        if daemon._thread is not None:
            daemon._thread.join()
    except KeyboardInterrupt:
        pass
    finally:
        daemon.stop()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
