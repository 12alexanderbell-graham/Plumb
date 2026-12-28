"""Append-only SQLite and JSONL 7-object scientific record store.

Persists questions, formalizations, artifacts, signed receipts, correspondence audits, and novelty checks behind SQLite immutability triggers and a tamper-evident SHA-256 chain.
"""
from __future__ import annotations

import json
import os
import secrets
import sqlite3
import threading
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

from plumb_engine.crypto import (
    Ed25519Keypair,
    ed25519_verify,
    jcs_canonical_bytes,
    jcs_sha256,
    sha256_bytes,
    sha256_text,
)
from plumb_engine.errors import (
    ERR_COVERT_NORMATIVE_PREMISE,
    ERR_FORGED_RECEIPT,
    ERR_HOLD_CONFLICT,
    ERR_PRIVATE_EGRESS_BLOCKED,
    ERR_SCHEMA_VALIDATION,
    ERR_STALE_REVISION_CLOSURE,
    ERR_TARGET_MISMATCH,
    VerificationError,
)
from plumb_engine._closure_rules import is_tautological_lean_pp_type
from plumb_engine.models import (
    check_question_closure_allowed,
    make_disclosure_status,
    utc_now_iso,
    validate_auditor_model_id,
    validate_checked_artifact,
    verify_formalization_canonical_sha256,
    verify_novelty_signature,
    verify_target_correspondence_signature,
)
from plumb_engine.propagator import DualLatticePropagator, PropagationEvent
from plumb_engine.receipts import verify_receipt
from plumb_engine.schemas import validate_object

_APPEND_ONLY_TABLES = (
    "questions",
    "formalizations",
    "artifacts",
    "receipts",
    "correspondences",
    "novelties",
    "disclosures",
    "owner_releases",
    "propagation_events",
    "trusted_keys",
    "audit_chain",
)

_GENESIS_HASH = "0" * 64


def _normalize_sql_ddl(sql: Optional[str]) -> str:
    if not sql:
        return ""
    norm = " ".join(str(sql).strip().rstrip(";").split())
    prefix = "CREATE TRIGGER IF NOT EXISTS "
    if norm.upper().startswith(prefix):
        norm = "CREATE TRIGGER " + norm[len(prefix):]
    return norm


def _expected_trigger_ddl(tbl: str, op: str) -> str:
    op_u = op.upper()
    return (
        f"CREATE TRIGGER no_{op_u.lower()}_{tbl} BEFORE {op_u} ON {tbl} "
        f"BEGIN SELECT RAISE(ABORT, 'OpenClose append-only violation: {op_u} forbidden on {tbl}'); END"
    )


def _find_invalid_triggers(
    conn: sqlite3.Connection,
    tables: Tuple[str, ...] = _APPEND_ONLY_TABLES,
    *,
    reject_extra_triggers: bool = True,
) -> List[str]:
    """Return sorted list of missing, tampered (e.g., NO-OP replaced), or unexpected extra SQLite triggers."""
    rows = conn.execute("SELECT name, tbl_name, sql FROM sqlite_master WHERE type='trigger'").fetchall()
    by_name: Dict[str, Tuple[str, str]] = {
        str(name): (str(tbl_name or ""), _normalize_sql_ddl(sql)) for name, tbl_name, sql in rows
    }
    bad: List[str] = []
    expected_names: Set[str] = set()
    for tbl in tables:
        for op in ("UPDATE", "DELETE"):
            tname = f"no_{op.lower()}_{tbl}"
            expected_names.add(tname)
            expected = _expected_trigger_ddl(tbl, op)
            got = by_name.get(tname)
            if got is None:
                bad.append(f"{tname}(missing)")
            elif got[0] != tbl or got[1] != expected:
                bad.append(f"{tname}(tampered_body)")
    if reject_extra_triggers:
        allowed_all = {f"no_{op}_{tbl}" for tbl in _APPEND_ONLY_TABLES for op in ("update", "delete")}
        for extra_name in sorted(set(by_name.keys()) - allowed_all):
            bad.append(f"{extra_name}(unexpected_trigger)")
    return sorted(bad)


def _compute_chain_hash(seq: int, event_type: str, object_id: str, payload_sha256: str, prev_chain_sha256: str) -> str:
    return jcs_sha256({
        "seq": seq,
        "event_type": event_type,
        "object_id": object_id,
        "payload_sha256": payload_sha256,
        "prev_chain_sha256": prev_chain_sha256,
    })


def _chain_signing_bytes(
    seq: int,
    event_type: str,
    object_id: str,
    payload_sha256: str,
    prev_chain_sha256: str,
    chain_sha256: str,
    signer_key_id: str,
) -> bytes:
    return jcs_canonical_bytes({
        "domain": "OPENCLOSE_PLUMB_AUDIT_CHAIN_V2",
        "seq": int(seq),
        "event_type": str(event_type),
        "object_id": str(object_id),
        "payload_sha256": str(payload_sha256),
        "prev_chain_sha256": str(prev_chain_sha256),
        "chain_sha256": str(chain_sha256),
        "signer_key_id": str(signer_key_id),
    })


class ScientificRecordStore:
    """Authoritative append-only 7-object verification ledger (in-memory or persistent SQLite + JSONL)."""

    def __init__(
        self,
        keypair: Optional[Ed25519Keypair] = None,
        owner_keypair: Optional[Ed25519Keypair] = None,
        owner_public_keys: Optional[Dict[str, bytes]] = None,
        group_public_keys: Optional[Dict[str, Any]] = None,
        group_key_bindings: Optional[Dict[str, str]] = None,
        auditor_keypair: Optional[Ed25519Keypair] = None,
        secondary_auditor_keypair: Optional[Ed25519Keypair] = None,
        auditor_public_keys: Optional[Dict[str, bytes]] = None,
        prosecutor_keypair: Optional[Ed25519Keypair] = None,
        prosecutor_public_keys: Optional[Dict[str, bytes]] = None,
        trusted_public_keys: Optional[Dict[str, bytes]] = None,
        pinned_public_keys: Optional[Dict[str, Any]] = None,
        db_path: Optional[Path] = None,
        audit_log_path: Optional[Path] = None,
        head_checkpoint_path: Optional[Path] = None,
        read_only: bool = False,
    ) -> None:
        self.read_only: bool = bool(read_only)
        self._explicit_pinned_public_keys: Optional[Dict[str, Any]] = (
            dict(pinned_public_keys) if pinned_public_keys is not None else None
        )
        self._explicit_keypair = keypair is not None
        self._explicit_auditor_keypair = auditor_keypair is not None
        self._explicit_secondary_auditor_keypair = secondary_auditor_keypair is not None
        self._explicit_prosecutor_keypair = prosecutor_keypair is not None

        self.keypair = keypair or Ed25519Keypair.generate(key_id="openclose-plumb-harness-v2")
        self.auditor_keypair = auditor_keypair or Ed25519Keypair.generate(key_id="gemini-independent-auditor-key-v1")
        self.secondary_auditor_keypair = secondary_auditor_keypair or Ed25519Keypair.generate(
            key_id="gemini-independent-auditor-secondary-key-v1"
        )
        self.prosecutor_keypair = prosecutor_keypair or Ed25519Keypair.generate(key_id="gemini-prosecutor-key-v1")

        self.trusted_public_keys: Dict[str, bytes] = dict(trusted_public_keys or {})
        self._explicit_auditor_public_keys: bool = bool(auditor_public_keys)
        self._explicit_prosecutor_public_keys: bool = bool(prosecutor_public_keys)
        self.auditor_public_keys: Dict[str, bytes] = dict(auditor_public_keys or {})
        self.prosecutor_public_keys: Dict[str, bytes] = dict(prosecutor_public_keys or {})
        self.owner_public_keys: Dict[str, bytes] = dict(owner_public_keys or {})
        if owner_keypair is not None:
            self.owner_public_keys[owner_keypair.key_id] = owner_keypair.public_key
        self.group_public_keys: Dict[str, bytes] = {}
        self.group_key_bindings: Dict[str, str] = dict(group_key_bindings or {})
        for gk, gv in (group_public_keys or {}).items():
            if isinstance(gv, dict):
                gid_s = str(gk).strip()
                for sub_kid, sub_pk in gv.items():
                    sub_kid_s = str(sub_kid)
                    sub_pk_b = bytes(sub_pk)
                    if gid_s:
                        self._validate_group_key_prefix(sub_kid_s, gid_s)
                    prev_pk = self.group_public_keys.get(sub_kid_s)
                    prev_gid = self.group_key_bindings.get(sub_kid_s)
                    if (prev_pk is not None and prev_pk != sub_pk_b) or (prev_gid is not None and prev_gid != gid_s):
                        raise VerificationError(
                            ERR_FORGED_RECEIPT,
                            f"Group key_id collision for {sub_kid_s!r} across groups ({prev_gid!r} vs {gid_s!r}); use distinct or group-prefixed key IDs",
                        )
                    self.group_public_keys[sub_kid_s] = sub_pk_b
                    self.group_key_bindings[sub_kid_s] = gid_s
            else:
                gk_s = str(gk)
                gk_pk_b = bytes(gv)
                prev_pk_f = self.group_public_keys.get(gk_s)
                if prev_pk_f is not None and prev_pk_f != gk_pk_b:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Group key_id collision for flat key {gk_s!r} overwriting an existing group public key",
                    )
                self.group_public_keys[gk_s] = gk_pk_b
                if gk_s in self.group_key_bindings and self.group_key_bindings[gk_s]:
                    self._validate_group_key_prefix(gk_s, str(self.group_key_bindings[gk_s]))
                elif gk_s not in self.group_key_bindings and "+" not in gk_s:
                    if gk_s.count(":") == 1 and "/" not in gk_s:
                        _cg = gk_s.split(":", 1)[0].strip()
                        if _cg:
                            self.group_key_bindings[gk_s] = _cg
                    elif gk_s.count("/") == 1 and ":" not in gk_s:
                        _cg = gk_s.split("/", 1)[0].strip()
                        if _cg:
                            self.group_key_bindings[gk_s] = _cg

        if not self.read_only:
            if self._explicit_keypair:
                self.trusted_public_keys[self.keypair.key_id] = self.keypair.public_key
            if self._explicit_auditor_keypair:
                self.auditor_public_keys[self.auditor_keypair.key_id] = self.auditor_keypair.public_key
            if self._explicit_secondary_auditor_keypair:
                self.auditor_public_keys[self.secondary_auditor_keypair.key_id] = self.secondary_auditor_keypair.public_key
            if self._explicit_prosecutor_keypair:
                self.prosecutor_public_keys[self.prosecutor_keypair.key_id] = self.prosecutor_keypair.public_key

        self.owner_release_receipts: Dict[str, Dict[str, Any]] = {}
        self._missing_triggers_on_open: List[str] = []

        self.questions: Dict[str, List[Dict[str, Any]]] = {}
        self.formalizations: Dict[str, List[Dict[str, Any]]] = {}
        self.artifacts: Dict[str, Dict[str, Any]] = {}
        self.receipts: Dict[str, Dict[str, Any]] = {}
        self.correspondences: Dict[str, Dict[str, Any]] = {}
        self.novelties: Dict[str, Dict[str, Any]] = {}
        self.disclosures: Dict[str, Dict[str, Any]] = {}
        self.propagator = DualLatticePropagator()

        self.audit_chain: List[Dict[str, Any]] = []
        self._last_chain_hash: str = _GENESIS_HASH
        self._verified_watermark: Optional[Dict[str, Any]] = None
        self._last_own_jsonl_stat: Optional[Tuple[int, int, int]] = None

        self.db_path: Optional[Path] = Path(db_path) if db_path is not None else None
        self.audit_log_path: Optional[Path] = Path(audit_log_path) if audit_log_path is not None else None
        self.head_checkpoint_path: Optional[Path] = Path(head_checkpoint_path) if head_checkpoint_path is not None else None
        self._conn: Optional[sqlite3.Connection] = None
        self._verifier_signing_disabled: bool = False

        if self.db_path is not None:
            self._init_sqlite(self.db_path)
            self._hydrate_from_sqlite()

        # In write mode, if this DB was reopened with previously persisted verifier keys and the caller
        # omitted `keypair=...`, DO NOT silently mint a conflicting random seed under the same `key_id`!
        # Lock local verifier signing (read-only signing mode) so external receipt verification & reads still work,
        # while any attempt to sign a new receipt without passing the original keypair fails closed cleanly.
        if not self.read_only:
            if (
                not self._explicit_keypair
                and bool(self.trusted_public_keys)
                and self.trusted_public_keys.get(self.keypair.key_id) != self.keypair.public_key
            ):
                self._verifier_signing_disabled = True
            if not self._verifier_signing_disabled:
                self.trusted_public_keys.setdefault(self.keypair.key_id, self.keypair.public_key)
            is_reopened_db = bool(self.db_path is not None and len(self.audit_chain) > 0)
            in_mem = self.db_path is None
            if self._explicit_auditor_keypair or in_mem or (not is_reopened_db and not self._explicit_auditor_public_keys):
                self.auditor_public_keys.setdefault(self.auditor_keypair.key_id, self.auditor_keypair.public_key)
            if self._explicit_secondary_auditor_keypair or in_mem or (not is_reopened_db and not self._explicit_auditor_public_keys):
                self.auditor_public_keys.setdefault(
                    self.secondary_auditor_keypair.key_id, self.secondary_auditor_keypair.public_key
                )
            if self._explicit_prosecutor_keypair or in_mem or (not is_reopened_db and not self._explicit_prosecutor_public_keys):
                self.prosecutor_public_keys.setdefault(self.prosecutor_keypair.key_id, self.prosecutor_keypair.public_key)
            if self.secondary_auditor_keypair.public_key == self.auditor_keypair.public_key:
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    "Primary and secondary auditor keypairs must have distinct 32-byte Ed25519 public keys",
                )

        # H-02 / Enforce pairwise public-key BYTE separation across ALL trust roles (including hydrated DB keys!)
        self._assert_key_byte_separation()

        if self.db_path is not None and not self.read_only and not self._verifier_signing_disabled:
            # Persist current session's public keys into trusted_keys + audit_chain if not already registered.
            # Pass v17 S3-Persist per-group Ed25519 bindings as `role=f"group:{gid}"` so SQLite reload
            # preserves exact group_key_bindings (eliminating cross-group escalation and reload DoS!).
            for role, kmap in (
                ("verifier", self.trusted_public_keys),
                ("auditor", self.auditor_public_keys),
                ("prosecutor", self.prosecutor_public_keys),
                ("owner", self.owner_public_keys),
            ):
                for kid, pk in kmap.items():
                    self._persist_key(role, kid, pk)
            for kid, pk in self.group_public_keys.items():
                bound_gid = str(self.group_key_bindings.get(kid) or "").strip()
                g_role = f"group:{bound_gid}" if bound_gid else "group"
                self._persist_key(g_role, kid, pk)

    def _assert_key_byte_separation(self) -> None:
        """Enforce strict cryptographic public-key BYTE separation across ALL 5 trust roles:
        verifier, auditor, prosecutor, owner, and group (H-02 / F-14 / Pass v13 V13-6)."""
        role_sets = (
            ("verifier", self.trusted_public_keys),
            ("auditor", self.auditor_public_keys),
            ("prosecutor", self.prosecutor_public_keys),
            ("owner", self.owner_public_keys),
            ("group", self.group_public_keys),
        )
        for i in range(len(role_sets)):
            r1, m1 = role_sets[i]
            b1 = set(m1.values())
            for j in range(i + 1, len(role_sets)):
                r2, m2 = role_sets[j]
                for kid, pk in m2.items():
                    if pk in b1:
                        raise VerificationError(
                            ERR_FORGED_RECEIPT,
                            f"Trust-domain key-byte collision: {r2} key {kid!r} shares public key bytes with a {r1} key (forbidden)",
                        )

    def __enter__(self) -> "ScientificRecordStore":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.close()

    def close(self) -> None:
        if self._conn is not None:
            self._conn.close()
            self._conn = None

    def _init_sqlite(self, db_path: Path) -> None:
        if self.read_only:
            conn = sqlite3.connect(f"file:{db_path.resolve()}?mode=ro", uri=True, timeout=30.0)
            conn.execute("PRAGMA busy_timeout=30000;")
            self._conn = conn
            self._missing_triggers_on_open = _find_invalid_triggers(conn, _APPEND_ONLY_TABLES)
            return

        db_path.parent.mkdir(parents=True, exist_ok=True)
        conn = sqlite3.connect(str(db_path), timeout=30.0, isolation_level=None)
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA busy_timeout=30000;")
        conn.execute("PRAGMA foreign_keys=ON;")
        self._conn = conn

        cur = conn.cursor()
        # On an existing database, detect if any append-only immutability trigger
        # was dropped or replaced with a no-op body offline before recreating it.
        existing_tables = {
            r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()
        }
        present_append_tables = tuple(tbl for tbl in _APPEND_ONLY_TABLES if tbl in existing_tables)
        if present_append_tables:
            self._missing_triggers_on_open = _find_invalid_triggers(conn, present_append_tables)
        cur.executescript(
            """
            CREATE TABLE IF NOT EXISTS questions (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                question_id TEXT NOT NULL,
                revision INTEGER NOT NULL,
                status TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS formalizations (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                formalization_id TEXT NOT NULL,
                question_id TEXT NOT NULL,
                revision INTEGER NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS artifacts (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                artifact_id TEXT NOT NULL UNIQUE,
                question_id TEXT NOT NULL,
                formalization_id TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS receipts (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                receipt_id TEXT NOT NULL UNIQUE,
                artifact_id TEXT NOT NULL,
                engine TEXT NOT NULL,
                status TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS correspondences (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                correspondence_id TEXT NOT NULL UNIQUE,
                artifact_id TEXT NOT NULL,
                question_id TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS novelties (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                novelty_id TEXT NOT NULL UNIQUE,
                artifact_id TEXT NOT NULL,
                question_id TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS disclosures (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                disclosure_id TEXT NOT NULL,
                target_object_id TEXT NOT NULL,
                state TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS owner_releases (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                receipt_id TEXT NOT NULL UNIQUE,
                target_object_id TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS propagation_events (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                event_kind TEXT NOT NULL,
                root_node_id TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS trusted_keys (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                role TEXT NOT NULL,
                key_id TEXT NOT NULL,
                public_key_hex TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL,
                UNIQUE(role, key_id)
            );
            CREATE TABLE IF NOT EXISTS audit_chain (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                event_type TEXT NOT NULL,
                object_id TEXT NOT NULL,
                payload_sha256 TEXT NOT NULL,
                prev_chain_sha256 TEXT NOT NULL,
                chain_sha256 TEXT NOT NULL,
                recorded_at_utc TEXT NOT NULL,
                signer_key_id TEXT NOT NULL DEFAULT '',
                chain_sig_hex TEXT NOT NULL DEFAULT ''
            );
            """
        )
        ac_cols = {str(r[1]) for r in cur.execute("PRAGMA table_info(audit_chain)").fetchall()}
        if "signer_key_id" not in ac_cols:
            cur.execute("ALTER TABLE audit_chain ADD COLUMN signer_key_id TEXT NOT NULL DEFAULT ''")
        if "chain_sig_hex" not in ac_cols:
            cur.execute("ALTER TABLE audit_chain ADD COLUMN chain_sig_hex TEXT NOT NULL DEFAULT ''")
        # Strict SQLite-level immutability enforcement: UPDATE & DELETE forbidden on EVERY append-only table!
        # NEVER silently recreate missing/tampered triggers on an existing DB, or offline tamper evidence would be erased!
        if not self._missing_triggers_on_open:
            for tbl in _APPEND_ONLY_TABLES:
                cur.execute(
                    f"CREATE TRIGGER IF NOT EXISTS no_update_{tbl} BEFORE UPDATE ON {tbl} "
                    f"BEGIN SELECT RAISE(ABORT, 'OpenClose append-only violation: UPDATE forbidden on {tbl}'); END;"
                )
                cur.execute(
                    f"CREATE TRIGGER IF NOT EXISTS no_delete_{tbl} BEFORE DELETE ON {tbl} "
                    f"BEGIN SELECT RAISE(ABORT, 'OpenClose append-only violation: DELETE forbidden on {tbl}'); END;"
                )
            conn.commit()

    def _commit_with_audit(
        self,
        event_type: str,
        object_id: str,
        payload_sha256: str,
        insert_fn: Optional[Callable[[sqlite3.Connection], None]] = None,
    ) -> Dict[str, Any]:
        """Atomically persist an object row and its `audit_chain` entry inside ONE `BEGIN IMMEDIATE ... COMMIT`.

        Computes `seq` and `prev_chain_sha256` from SQLite inside the write lock so concurrent
        writers never race on in-memory sequence numbers and a mid-write crash can never leave
        an object row committed without its matching `audit_chain` row.
        """
        if self.read_only:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "Cannot write to ScientificRecordStore opened in read_only mode",
            )
        if self._missing_triggers_on_open:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Refusing write to store with missing/tampered immutability triggers: {self._missing_triggers_on_open}",
            )
        if self._verifier_signing_disabled:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "Cannot append to signed audit_chain without original verifier private keypair",
            )
        ts = utc_now_iso()
        signer_kid = self.keypair.key_id
        if self._conn is not None:
            self._conn.execute("BEGIN IMMEDIATE")
            try:
                if insert_fn is not None:
                    insert_fn(self._conn)
                row = self._conn.execute(
                    "SELECT seq, chain_sha256 FROM audit_chain ORDER BY seq DESC LIMIT 1"
                ).fetchone()
                if row is None:
                    seq = 1
                    prev_h = _GENESIS_HASH
                else:
                    seq = int(row[0]) + 1
                    prev_h = str(row[1])
                ch = _compute_chain_hash(seq, event_type, object_id, payload_sha256, prev_h)
                sig_hex = self.keypair.sign_bytes(_chain_signing_bytes(seq, event_type, object_id, payload_sha256, prev_h, ch, signer_kid))
                self._conn.execute(
                    "INSERT INTO audit_chain (seq, event_type, object_id, payload_sha256, prev_chain_sha256, chain_sha256, recorded_at_utc, signer_key_id, chain_sig_hex) "
                    "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    (seq, event_type, object_id, payload_sha256, prev_h, ch, ts, signer_kid, sig_hex),
                )
                self._conn.execute("COMMIT")
            except Exception:
                try:
                    self._conn.execute("ROLLBACK")
                except sqlite3.Error:
                    pass
                raise
        else:
            seq = len(self.audit_chain) + 1
            prev_h = self._last_chain_hash
            ch = _compute_chain_hash(seq, event_type, object_id, payload_sha256, prev_h)
            sig_hex = self.keypair.sign_bytes(_chain_signing_bytes(seq, event_type, object_id, payload_sha256, prev_h, ch, signer_kid))

        entry = {
            "seq": seq,
            "event_type": event_type,
            "object_id": object_id,
            "payload_sha256": payload_sha256,
            "prev_chain_sha256": prev_h,
            "chain_sha256": ch,
            "recorded_at_utc": ts,
            "signer_key_id": signer_kid,
            "chain_sig_hex": sig_hex,
        }
        self.audit_chain.append(entry)
        self._last_chain_hash = ch

        if self.audit_log_path is not None:
            self.audit_log_path.parent.mkdir(parents=True, exist_ok=True)
            with self.audit_log_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(entry, sort_keys=True) + "\n")
                fh.flush()
            try:
                _st_jl = self.audit_log_path.stat()
                self._last_own_jsonl_stat = (int(_st_jl.st_ino), int(_st_jl.st_size), int(_st_jl.st_mtime_ns))
            except OSError:
                self._last_own_jsonl_stat = None
        if self.head_checkpoint_path is not None:
            self.head_checkpoint_path.parent.mkdir(parents=True, exist_ok=True)
            head_body = {
                "domain": "OPENCLOSE_PLUMB_HEAD_V1",
                "head_seq": int(seq),
                "head_chain_sha256": str(ch),
                "signer_key_id": str(signer_kid),
            }
            head_sig = self.keypair.sign_bytes(jcs_canonical_bytes(head_body))
            head_bytes = (json.dumps({**head_body, "sig_hex": head_sig}, indent=2, sort_keys=True) + "\n").encode("utf-8")
            tmp_hp = self.head_checkpoint_path.parent / (
                f".{self.head_checkpoint_path.name}.tmp.{os.getpid()}.{threading.get_ident()}.{os.urandom(4).hex()}"
            )
            fd_h = os.open(str(tmp_hp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0), 0o600)
            try:
                os.write(fd_h, head_bytes)
                os.fsync(fd_h)
            finally:
                os.close(fd_h)
            os.replace(tmp_hp, self.head_checkpoint_path)
        return entry

    @staticmethod
    def _validate_group_key_prefix(key_id: str, group_id: str) -> None:
        if ":" in key_id and key_id.split(":", 1)[0] != group_id:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Group key_id {key_id!r} carries prefix {key_id.split(':', 1)[0]!r} conflicting with bound group {group_id!r}",
            )
        if "/" in key_id and key_id.split("/", 1)[0] != group_id:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Group key_id {key_id!r} carries prefix {key_id.split('/', 1)[0]!r} conflicting with bound group {group_id!r}",
            )

    def _persist_key(self, role: str, key_id: str, public_key: bytes) -> None:
        if self._conn is None or self.read_only:
            return
        row = self._conn.execute(
            "SELECT public_key_hex FROM trusted_keys WHERE role = ? AND key_id = ?", (role, key_id)
        ).fetchone()
        if row is not None:
            if row[0] != public_key.hex():
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"Key conflict for ({role!r}, {key_id!r}): persisted public key does not match session key",
                )
            return
        pk_hex = public_key.hex()
        k_sha = jcs_sha256({"role": role, "key_id": key_id, "public_key_hex": pk_hex})
        ts_now = utc_now_iso()
        self._commit_with_audit(
            "REGISTER_TRUSTED_KEY",
            f"{role}:{key_id}",
            k_sha,
            lambda conn: conn.execute(
                "INSERT INTO trusted_keys (role, key_id, public_key_hex, recorded_at_utc) VALUES (?, ?, ?, ?)",
                (role, key_id, pk_hex, ts_now),
            ),
        )

    def _append_audit_event(self, event_type: str, object_id: str, payload_sha256: str) -> Dict[str, Any]:
        return self._commit_with_audit(event_type, object_id, payload_sha256, None)

    def _hydrate_from_sqlite(self) -> None:
        if self._conn is None:
            return
        cur = self._conn.cursor()

        # 1. Keys
        def _hydrate_role_key(role_map: Dict[str, bytes], rname_h: str, kid_h: str, pk_h: bytes) -> None:
            existing_pk = role_map.get(kid_h)
            if existing_pk is not None and existing_pk != pk_h:
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"Key conflict during hydration for ({rname_h!r}, {kid_h!r}): session key differs from SQLite key",
                )
            role_map[kid_h] = pk_h

        for role, kid, pk_hex in cur.execute("SELECT role, key_id, public_key_hex FROM trusted_keys ORDER BY seq"):
            pk = bytes.fromhex(pk_hex)
            if role == "verifier":
                _hydrate_role_key(self.trusted_public_keys, role, kid, pk)
            elif role == "auditor":
                _hydrate_role_key(self.auditor_public_keys, role, kid, pk)
            elif role == "prosecutor":
                _hydrate_role_key(self.prosecutor_public_keys, role, kid, pk)
            elif role == "owner":
                _hydrate_role_key(self.owner_public_keys, role, kid, pk)
            elif role == "group":
                _hydrate_role_key(self.group_public_keys, role, kid, pk)
            elif role.startswith("group:"):
                pgid_b = role.split(":", 1)[1].strip()
                _hydrate_role_key(self.group_public_keys, role, kid, pk)
                if pgid_b:
                    existing_b = self.group_key_bindings.get(kid)
                    if existing_b is not None and existing_b != pgid_b:
                        raise VerificationError(
                            ERR_FORGED_RECEIPT,
                            f"Group key binding conflict for {kid!r}: session bound to {existing_b!r}, SQLite bound to {pgid_b!r}",
                        )
                    self.group_key_bindings[kid] = pgid_b

        # 2. Questions
        for (p_json,) in cur.execute("SELECT payload_json FROM questions ORDER BY seq"):
            q = json.loads(p_json)
            qid = q["question_id"]
            revs = self.questions.setdefault(qid, [])
            same_rev = bool(revs and revs[-1]["revision"] == q["revision"])
            if same_rev:
                revs[-1] = q
            else:
                revs.append(q)
            d_state = "HOLD_DANGER_REVIEW" if q["status"] == "HOLD_DANGER_REVIEW" else "PUBLIC"
            if same_rev and qid in self.propagator.nodes:
                self.propagator.nodes[qid].disclosure_state = d_state
            else:
                self.propagator.add_node(
                    qid,
                    "OriginalQuestion",
                    revision=q["revision"],
                    disclosure_state=d_state,
                    allow_revision_update=True,
                )

        # 3. Formalizations
        for (p_json,) in cur.execute("SELECT payload_json FROM formalizations ORDER BY seq"):
            f = json.loads(p_json)
            fid = f["formalization_id"]
            revs = self.formalizations.setdefault(fid, [])
            same_rev = bool(revs and revs[-1]["revision"] == f["revision"])
            if same_rev:
                revs[-1] = f
            else:
                revs.append(f)
            if not (same_rev and fid in self.propagator.nodes):
                self.propagator.add_node(fid, "Formalization", revision=f["revision"], allow_revision_update=True)

        # 4. Artifacts
        for (p_json,) in cur.execute("SELECT payload_json FROM artifacts ORDER BY seq"):
            art = json.loads(p_json)
            aid = art["artifact_id"]
            self.artifacts[aid] = art
            raw_files = (art.get("artifact_manifest") or {}).get("files") or art.get("files") or []
            f_digests = [str(f["sha256"]) for f in raw_files if isinstance(f, dict) and f.get("sha256")]
            self.propagator.add_node(
                aid,
                "CheckedArtifact",
                revision=1,
                support_sets=art["support_sets"],
                disclosure_state="PUBLIC",
                content_digests=f_digests,
            )

        # 5. Receipts
        for (p_json,) in cur.execute("SELECT payload_json FROM receipts ORDER BY seq"):
            r = json.loads(p_json)
            self.receipts[r["receipt_id"]] = r

        # 6. Disclosures (apply latest append-only snapshot per target_object_id without phantom self-taint on derived nodes)
        first_disc_states: Dict[str, str] = {}
        for (p_json,) in cur.execute("SELECT payload_json FROM disclosures ORDER BY seq"):
            d = json.loads(p_json)
            tid_d = str(d["target_object_id"])
            if tid_d not in first_disc_states:
                first_disc_states[tid_d] = str(d["state"])
            self.disclosures[tid_d] = d
        stage0_hold_ids = {
            r["artifact_id"]
            for r in self.receipts.values()
            if (r.get("verifier") or {}).get("engine") == "stage0-offline-hazard-screener"
            and ((r.get("verdict") or {}).get("machine_checks") or {}).get("hold_required") is True
        }

        def _has_lattice2_parent(node_obj: Any) -> bool:
            for ss in (node_obj.support_sets or ()):
                for edge in ss.get("edges", []):
                    up = self.propagator.nodes.get(edge.get("upstream_id"))
                    if up is not None and self.propagator._edge_carries_lattice2_taint(node_obj, edge, up):
                        return True
            return False

        for tid, d in self.disclosures.items():
            pnode = self.propagator.nodes.get(tid)
            if pnode is None:
                continue
            pnode.disclosure_state = d["state"]
            has_l2_up = _has_lattice2_parent(pnode)
            if tid in stage0_hold_ids or (
                d["state"] in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") and not has_l2_up
            ):
                pnode.safety_taint_sources.add(tid)
            if d["state"] == "PRIVATE_GROUP" or (d.get("privacy_and_egress_policy") or {}).get("private_group_id") is not None:
                pnode.privacy_taint_sources.add(tid)

        # 7. Correspondences & Novelties & Owner Releases
        for (p_json,) in cur.execute("SELECT payload_json FROM correspondences ORDER BY seq"):
            c = json.loads(p_json)
            self.correspondences[c["correspondence_id"]] = c
        for (p_json,) in cur.execute("SELECT payload_json FROM novelties ORDER BY seq"):
            n = json.loads(p_json)
            self.novelties[n["novelty_id"]] = n
        for (p_json,) in cur.execute("SELECT payload_json FROM owner_releases ORDER BY seq"):
            or_rec = json.loads(p_json)
            self.owner_release_receipts[or_rec["receipt_id"]] = or_rec

        # 8. Replay propagation events
        direct_quarantined_roots: Set[str] = set()
        for (p_json,) in cur.execute("SELECT payload_json FROM propagation_events ORDER BY seq"):
            ev = json.loads(p_json)
            if ev["kind"] == "invalidate_epistemic":
                self.propagator.invalidate_epistemic(ev["root_node_id"], reason=ev["reason"], new_state=ev["new_state"])
            elif ev["kind"] == "quarantine_safety":
                direct_quarantined_roots.add(str(ev["root_node_id"]))
                self.propagator.quarantine_safety_or_privacy(ev["root_node_id"], hold_state=ev["hold_state"], reason=ev["reason"])

        # 0. Audit chain loaded early so owner-release staleness checks have full sequence history
        for seq, et, oid, psha, prev_h, ch, ts, skid, csig in cur.execute(
            "SELECT seq, event_type, object_id, payload_sha256, prev_chain_sha256, chain_sha256, recorded_at_utc, signer_key_id, chain_sig_hex "
            "FROM audit_chain ORDER BY seq"
        ):
            self.audit_chain.append({
                "seq": seq,
                "event_type": et,
                "object_id": oid,
                "payload_sha256": psha,
                "prev_chain_sha256": prev_h,
                "chain_sha256": ch,
                "recorded_at_utc": ts,
                "signer_key_id": str(skid or ""),
                "chain_sig_hex": str(csig or ""),
            })
            self._last_chain_hash = ch

        # 8b. Apply non-stale verified root owner releases BEFORE fixed-point propagation so released roots do not
        # re-taint children, while NEVER calling `.clear()` on derived nodes (preserving distinct/newer upstream taints!).
        valid_releases_by_target: Dict[str, List[Tuple[str, Dict[str, Any]]]] = {}
        released_roots: Set[str] = set()
        for or_id, or_rec in self.owner_release_receipts.items():
            or_pay = or_rec.get("payload") or {}
            tid_r = str(or_pay.get("target_object_id") or "")
            src_r = str(or_pay.get("released_source_id") or tid_r)
            if not tid_r or not self.verify_owner_release(tid_r, or_id):
                continue
            if self._is_release_stale_for_object(tid_r, or_pay) or self._is_release_stale_for_object(src_r, or_pay):
                continue
            signed_tgt_r = str(or_pay.get("target_state") or "PUBLIC")
            if signed_tgt_r in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                if tid_r in self.propagator.nodes:
                    self.propagator.nodes[tid_r].disclosure_state = signed_tgt_r
                    self.propagator.nodes[tid_r].safety_taint_sources.add(tid_r)
                continue
            valid_releases_by_target.setdefault(tid_r, []).append((src_r, or_pay))
            if tid_r == src_r and tid_r in self.propagator.nodes:
                released_roots.add(src_r)
                self.propagator.nodes[tid_r].safety_taint_sources.discard(src_r)
                d_cur = self.disclosures.get(tid_r) or {}
                if signed_tgt_r == "PRIVATE_GROUP":
                    self.propagator.nodes[tid_r].privacy_taint_sources.add(tid_r)
                    if not self.propagator.nodes[tid_r].safety_taint_sources and d_cur.get("state") not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                        self.propagator.nodes[tid_r].disclosure_state = "PRIVATE_GROUP"
                elif not self.propagator.nodes[tid_r].safety_taint_sources and d_cur.get("state") not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                    self.propagator.nodes[tid_r].disclosure_state = str(d_cur.get("state") or signed_tgt_r or "PUBLIC")
        if released_roots:
            for dn in self.propagator.nodes.values():
                if dn.node_id not in released_roots:
                    dn.safety_taint_sources -= released_roots
                    d_dn_cur = self.disclosures.get(dn.node_id) or {}
                    if not dn.safety_taint_sources and d_dn_cur.get("state") not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                        dn.disclosure_state = str(d_dn_cur.get("state") or ("PRIVATE_GROUP" if dn.privacy_taint_sources else "PUBLIC"))

        self.propagator.propagate_all_lattice2_taint()

        for tid, d in self.disclosures.items():
            pnode = self.propagator.nodes.get(tid)
            if pnode is None:
                continue
            has_l2_up = _has_lattice2_parent(pnode)
            is_direct_hold_root = (
                tid in stage0_hold_ids
                or tid in direct_quarantined_roots
                or not has_l2_up
                or (
                    first_disc_states.get(tid) in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                    and not any(
                        edge.get("upstream_id") in released_roots
                        for ss in (pnode.support_sets or ())
                        for edge in ss.get("edges", [])
                    )
                )
            ) and (tid not in released_roots)
            if d.get("state") in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") and not pnode.safety_taint_sources and is_direct_hold_root:
                pnode.safety_taint_sources.add(tid)
            released_srcs = valid_releases_by_target.get(tid) or []
            if released_srcs:
                for r_src, r_pay in released_srcs:
                    if r_src in pnode.safety_taint_sources:
                        pnode.safety_taint_sources.discard(r_src)
                    elif r_src == tid and len(pnode.safety_taint_sources) == 1:
                        only_src = next(iter(pnode.safety_taint_sources))
                        if not self._is_release_stale_for_object(only_src, r_pay):
                            pnode.safety_taint_sources.discard(only_src)
                if pnode.safety_taint_sources:
                    # Distinct or newer unreleased upstream safety taints remain active — keep fail-closed hold!
                    if pnode.disclosure_state != "RESTRICTED_BY_OWNER":
                        pnode.disclosure_state = "HOLD_DANGER_REVIEW"
                    d["state"] = pnode.disclosure_state
                    d["owner_release_receipt_id"] = None
                elif d.get("state") not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") and pnode.privacy_taint_sources:
                    grp_ok = False
                    if d.get("state") in ("PUBLIC", "PUBLIC_CONFIDENTIAL_EVIDENCE_WITH_LIMITS"):
                        try:
                            chk_d = dict(d)
                            chk_d["state"] = "PRIVATE_GROUP"
                            pol_chk = dict(chk_d.get("privacy_and_egress_policy") or {})
                            req_gids = self._collect_private_groups(
                                pnode.privacy_taint_sources,
                                extra_gid=pol_chk.get("private_group_id"),
                            )
                            pol_chk["private_group_id"] = "+".join(req_gids) if req_gids else self._inherit_private_group_id(pnode.privacy_taint_sources)
                            chk_d["privacy_and_egress_policy"] = pol_chk
                            from plumb_engine.stage0 import enforce_private_group_egress
                            enforce_private_group_egress(
                                chk_d,
                                transition_to_public=True,
                                verified_owner_release=True,
                                group_public_keys=self.group_public_keys,
                                group_key_bindings=self.group_key_bindings,
                                required_group_ids=req_gids or None,
                            )
                            grp_ok = True
                        except Exception:
                            grp_ok = False
                    if grp_ok:
                        pnode.privacy_taint_sources.clear()
                        pnode.disclosure_state = str(d["state"])
                    else:
                        pnode.disclosure_state = "PRIVATE_GROUP"
                else:
                    pnode.disclosure_state = d["state"]
        for tid, pnode in self.propagator.nodes.items():
            if tid not in self.disclosures:
                continue
            d = dict(self.disclosures[tid])
            changed_d = False
            if pnode.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") or pnode.safety_taint_sources:
                tgt = pnode.disclosure_state if pnode.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") else "HOLD_DANGER_REVIEW"
                if d.get("state") != "RESTRICTED_BY_OWNER" and d.get("state") != tgt:
                    d["state"] = tgt
                    changed_d = True
            elif pnode.disclosure_state == "PRIVATE_GROUP" or pnode.privacy_taint_sources:
                if d.get("state") not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER", "PRIVATE_GROUP"):
                    d["state"] = "PRIVATE_GROUP"
                    changed_d = True
            if pnode.privacy_taint_sources:
                pol = dict(d.get("privacy_and_egress_policy") or {})
                merged_gid = self._canonical_private_group_id(
                    pnode.privacy_taint_sources,
                    extra_gid=pol.get("private_group_id"),
                )
                if pol.get("private_group_id") != merged_gid:
                    pol["private_group_id"] = merged_gid
                    changed_d = True
                strict_eg = self._strictest_egress(
                    pnode.privacy_taint_sources - {tid},
                    pol.get("external_classifier_egress", "FORBIDDEN"),
                )
                if pol.get("external_classifier_egress") != strict_eg:
                    pol["external_classifier_egress"] = strict_eg
                    changed_d = True
                if changed_d:
                    d["privacy_and_egress_policy"] = pol
            if changed_d:
                self.disclosures[tid] = d

    def verify_audit_chain(
        self,
        *,
        pinned_public_keys: Optional[Dict[str, Dict[str, bytes]]] = None,
        expected_head: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Verify cryptographic integrity of the entire append-only hash chain, SQLite triggers,
        exact object-table <-> audit_chain binding, and Ed25519 signatures (F-07 hardened).

        When `pinned_public_keys` is supplied from an external out-of-band keyring, verifies that
        every registered trust-root key in the DB matches the pinned trust root (`trust_root="EXTERNAL_PINNED_KEYRING"`).
        Otherwise explicitly labels the verification `trust_root="DB_INTERNAL_UNPINNED"`.
        """
        from collections import Counter

        eff_pinned = pinned_public_keys if pinned_public_keys is not None else self._explicit_pinned_public_keys
        trust_root_mode = "EXTERNAL_PINNED_KEYRING" if eff_pinned is not None else "DB_INTERNAL_UNPINNED"

        def _fp_keys_dict(d: Optional[Dict[str, Any]]) -> str:
            if d is None:
                return "NONE"
            norm: Dict[str, Any] = {}
            for rk, rv in sorted(d.items()):
                if isinstance(rv, dict):
                    norm[str(rk)] = {
                        str(k): (v.hex() if isinstance(v, (bytes, bytearray)) else str(v))
                        for k, v in sorted(rv.items())
                    }
                else:
                    norm[str(rk)] = str(rv)
            return jcs_sha256(norm)

        cur_pinned_fp = _fp_keys_dict(eff_pinned)
        cur_mem_keys_fp = _fp_keys_dict({
            "verifier": self.trusted_public_keys,
            "auditor": self.auditor_public_keys,
            "prosecutor": self.prosecutor_public_keys,
            "owner": self.owner_public_keys,
            "group": self.group_public_keys,
            "group_bindings": self.group_key_bindings,
        })
        cur_data_version: Optional[int] = None
        if self._conn is not None:
            _dv_row = self._conn.execute("PRAGMA data_version").fetchone()
            cur_data_version = int(_dv_row[0]) if _dv_row is not None else None

        # Same-session O(1) incremental verification fast-path when PRAGMA data_version confirms
        # no external SQLite modification occurred since the last full verification on this connection,
        # in-memory key maps and pinned keyring are unchanged, and audit_chain.jsonl was not modified externally.
        wm = self._verified_watermark
        if (
            wm is not None
            and not self._missing_triggers_on_open
            and wm.get("data_version") == cur_data_version
            and wm.get("pinned_fp") == cur_pinned_fp
            and wm.get("mem_keys_fp") == cur_mem_keys_fp
            and len(self.audit_chain) >= int(wm.get("seq", 0))
            and (int(wm["seq"]) == 0 or str(self.audit_chain[int(wm["seq"]) - 1].get("chain_sha256")) == wm["head_sha"])
        ):
            jsonl_unmodified_externally = True
            cur_jsonl_stat: Optional[Tuple[int, int, int]] = None
            if self.audit_log_path is not None:
                if not self.audit_log_path.exists():
                    jsonl_unmodified_externally = not bool(self.audit_chain)
                else:
                    try:
                        _jst = self.audit_log_path.stat()
                        cur_jsonl_stat = (int(_jst.st_ino), int(_jst.st_size), int(_jst.st_mtime_ns))
                        jsonl_unmodified_externally = (
                            cur_jsonl_stat == wm.get("jsonl_stat")
                            or (self._last_own_jsonl_stat is not None and cur_jsonl_stat == self._last_own_jsonl_stat)
                        )
                    except OSError:
                        jsonl_unmodified_externally = False
            if jsonl_unmodified_externally:
                if self._conn is not None:
                    invalid_now = _find_invalid_triggers(self._conn, _APPEND_ONLY_TABLES)
                    if invalid_now:
                        raise VerificationError(
                            ERR_FORGED_RECEIPT,
                            f"SQLite immutability triggers currently missing or tampered: {invalid_now}",
                        )
                self._assert_key_byte_separation()
                verifier_keys_fast = (
                    dict(eff_pinned.get("verifier") or {})
                    if eff_pinned is not None
                    else dict(self.trusted_public_keys)
                )
                prev_f = str(wm["head_sha"])
                start_seq = int(wm["seq"]) + 1
                for idx_f in range(start_seq, len(self.audit_chain) + 1):
                    ent_f = self.audit_chain[idx_f - 1]
                    if int(ent_f["seq"]) != idx_f or ent_f["prev_chain_sha256"] != prev_f:
                        raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain delta mismatch at seq={idx_f}")
                    exp_f = _compute_chain_hash(idx_f, ent_f["event_type"], ent_f["object_id"], ent_f["payload_sha256"], prev_f)
                    if ent_f["chain_sha256"] != exp_f:
                        raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain tampered hash at seq={idx_f}")
                    skid_f = str(ent_f.get("signer_key_id") or "")
                    csig_f = str(ent_f.get("chain_sig_hex") or "")
                    if not skid_f or not csig_f or skid_f not in verifier_keys_fast:
                        raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain delta row seq={idx_f} invalid signer")
                    if not ed25519_verify(
                        verifier_keys_fast[skid_f],
                        _chain_signing_bytes(idx_f, ent_f["event_type"], ent_f["object_id"], ent_f["payload_sha256"], prev_f, exp_f, skid_f),
                        bytes.fromhex(csig_f),
                    ):
                        raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain delta Ed25519 verification failed at seq={idx_f}")
                    prev_f = exp_f

                # Always verify live external signed head checkpoint on every call (never stale!)
                eff_head_f = expected_head
                loaded_live_f = False
                if eff_head_f is None and self.head_checkpoint_path is not None:
                    if not self.head_checkpoint_path.is_file():
                        if self.audit_chain:
                            raise VerificationError(
                                ERR_FORGED_RECEIPT,
                                f"Missing expected signed ledger head checkpoint at {self.head_checkpoint_path} (possible tail-truncation / deletion attack)",
                            )
                    else:
                        eff_head_f = json.loads(self.head_checkpoint_path.read_text(encoding="utf-8"))
                        loaded_live_f = True
                if eff_head_f is not None:
                    if not isinstance(eff_head_f, dict):
                        raise VerificationError(ERR_FORGED_RECEIPT, "expected_head must be a dict")
                    h_kid_f = str(eff_head_f.get("signer_key_id") or "")
                    h_sig_f = bytes.fromhex(str(eff_head_f.get("sig_hex") or ""))
                    h_seq_f = int(eff_head_f.get("head_seq") or 0)
                    h_sha_f = str(eff_head_f.get("head_chain_sha256") or "")
                    if h_kid_f not in verifier_keys_fast:
                        raise VerificationError(ERR_FORGED_RECEIPT, f"Ledger head checkpoint signed by untrusted key_id={h_kid_f!r}")
                    hb_f = {"domain": "OPENCLOSE_PLUMB_HEAD_V1", "head_seq": h_seq_f, "head_chain_sha256": h_sha_f, "signer_key_id": h_kid_f}
                    if not ed25519_verify(verifier_keys_fast[h_kid_f], jcs_canonical_bytes(hb_f), h_sig_f):
                        raise VerificationError(ERR_FORGED_RECEIPT, "Ledger head checkpoint Ed25519 signature invalid")
                    if h_seq_f < 0 or len(self.audit_chain) < h_seq_f:
                        raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain tail truncation detected: store_seq={len(self.audit_chain)} < checkpoint_seq={h_seq_f}")
                    csha_f = _GENESIS_HASH if h_seq_f == 0 else str(self.audit_chain[h_seq_f - 1].get("chain_sha256") or "")
                    if csha_f != h_sha_f:
                        raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain fork detected at seq={h_seq_f}")

                # Verify only newly-added signed objects since watermark
                ver_r = wm["verified_receipt_ids"]
                ver_c = wm["verified_corr_ids"]
                ver_n = wm["verified_nov_ids"]
                ver_o = wm["verified_owner_ids"]
                if (
                    len(self.receipts) >= len(ver_r)
                    and len(self.correspondences) >= len(ver_c)
                    and len(self.novelties) >= len(ver_n)
                    and len(self.owner_release_receipts) >= len(ver_o)
                ):
                    for rid, rcpt in self.receipts.items():
                        if rid not in ver_r:
                            verify_receipt(rcpt, trusted_public_keys=self.trusted_public_keys, artifact=self.artifacts.get(rcpt.get("artifact_id", "")), require_verified_verdict=False)
                            ver_r.add(rid)
                    for cid, corr in self.correspondences.items():
                        if cid not in ver_c:
                            verify_target_correspondence_signature(corr, auditor_public_keys=self.auditor_public_keys, artifact=self.artifacts.get(corr.get("artifact_id", "")))
                            ver_c.add(cid)
                    for nid, nov in self.novelties.items():
                        if nid not in ver_n:
                            verify_novelty_signature(nov, prosecutor_public_keys=self.prosecutor_public_keys, artifact=self.artifacts.get(nov.get("artifact_id", "")))
                            ver_n.add(nid)
                    for orid, orel in self.owner_release_receipts.items():
                        if orid not in ver_o:
                            tid_f = str(orel.get("payload", {}).get("target_object_id", ""))
                            if not tid_f or orel.get("receipt_id") != orid or not self.verify_owner_release(tid_f, orid):
                                raise VerificationError(ERR_FORGED_RECEIPT, f"Owner release receipt {orid!r} failed Ed25519 signature verification during audit")
                            ver_o.add(orid)
                    delta_rows = max(0, len(self.audit_chain) - int(wm["seq"]))
                    wm["seq"] = len(self.audit_chain)
                    wm["head_sha"] = self._last_chain_hash
                    wm["jsonl_stat"] = cur_jsonl_stat
                    wm["table_rows_checked"] = int(wm.get("table_rows_checked", 0)) + delta_rows
                    return {
                        "ok": True,
                        "trust_root": trust_root_mode,
                        "chain_length": len(self.audit_chain),
                        "head_chain_sha256": self._last_chain_hash,
                        "sqlite_rows_verified": int(wm["table_rows_checked"]),
                        "jsonl_entries_verified": len(self.audit_chain) if self.audit_log_path is not None else 0,
                        "triggers_verified": self._conn is not None,
                        "incremental_delta_rows": delta_rows,
                    }

        prev = _GENESIS_HASH
        for idx, entry in enumerate(self.audit_chain, start=1):
            if int(entry["seq"]) != idx:
                raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain sequence gap at index {idx}: got {entry['seq']}")
            if entry["prev_chain_sha256"] != prev:
                raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain broken prev_hash at seq={idx}")
            expected = _compute_chain_hash(
                idx, entry["event_type"], entry["object_id"], entry["payload_sha256"], prev
            )
            if entry["chain_sha256"] != expected:
                raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain tampered hash at seq={idx}")
            prev = expected

        # F-07a + Pass v11 Verify SQLite immutability triggers were never dropped OR neutered to NO-OPs!
        table_rows_checked = 0
        if self._conn is not None:
            if self._missing_triggers_on_open:
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"SQLite immutability triggers were missing or tampered when DB opened (offline tampering): {self._missing_triggers_on_open}",
                )
            invalid_now = _find_invalid_triggers(self._conn, _APPEND_ONLY_TABLES)
            if invalid_now:
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"SQLite immutability triggers currently missing or tampered: {invalid_now}",
                )

            # F-07b + Pass v11 + Pass v12 H3: Cross-check EVERY persisted object-table row (payload_sha256,
            # EVERY indexed metadata column vs parsed payload_json) AND enforce EXACT ORDERED PER-TABLE SEQUENCE
            # equality against `audit_chain` (defeating offline SQLite `seq`-order swaps that pass multiset checks!).
            table_specs = (
                ("questions", "question_id", ("question_id", "revision", "status"), lambda p: (str(p.get("question_id")), int(p.get("revision")), str(p.get("status")))),
                ("formalizations", "formalization_id", ("formalization_id", "question_id", "revision"), lambda p: (str(p.get("formalization_id")), str(p.get("question_id")), int(p.get("revision")))),
                ("artifacts", "artifact_id", ("artifact_id", "question_id", "formalization_id"), lambda p: (str(p.get("artifact_id")), str(p.get("question_id")), str(p.get("formalization_id")))),
                ("receipts", "receipt_id", ("receipt_id", "artifact_id", "engine", "status"), lambda p: (str(p.get("receipt_id")), str(p.get("artifact_id")), str((p.get("verifier") or {}).get("engine")), str((p.get("verdict") or {}).get("status")))),
                ("correspondences", "correspondence_id", ("correspondence_id", "artifact_id", "question_id"), lambda p: (str(p.get("correspondence_id")), str(p.get("artifact_id")), str(p.get("question_id")))),
                ("novelties", "novelty_id", ("novelty_id", "artifact_id", "question_id"), lambda p: (str(p.get("novelty_id")), str(p.get("artifact_id")), str(p.get("question_id")))),
                ("disclosures", "target_object_id", ("disclosure_id", "target_object_id", "state"), lambda p: (str(p.get("disclosure_id")), str(p.get("target_object_id")), str(p.get("state")))),
                ("owner_releases", "receipt_id", ("receipt_id", "target_object_id"), lambda p: (str(p.get("receipt_id")), str((p.get("payload") or {}).get("target_object_id")))),
                ("propagation_events", "root_node_id", ("event_kind", "root_node_id"), lambda p: (str(p.get("kind")), str(p.get("root_node_id")))),
            )
            event_to_table = {
                "ADD_QUESTION": "questions",
                "QUESTION_HOLD_QUARANTINE": "questions",
                "QUESTION_HOLD_RELEASED": "questions",
                "QUESTION_SOLVED": "questions",
                "QUESTION_REFUTED": "questions",
                "ADD_FORMALIZATION": "formalizations",
                "ADD_ARTIFACT": "artifacts",
                "ADD_RECEIPT": "receipts",
                "ADD_CORRESPONDENCE": "correspondences",
                "ADD_NOVELTY": "novelties",
                "INIT_DISCLOSURE": "disclosures",
                "DISCLOSURE_RELEASED": "disclosures",
                "DISCLOSURE_QUARANTINED": "disclosures",
                "DISCLOSURE_PRIVACY_PROPAGATED": "disclosures",
                "OWNER_RELEASE": "owner_releases",
                "REGISTER_TRUSTED_KEY": "trusted_keys",
            }
            all_tracked_tables = [t[0] for t in table_specs] + ["trusted_keys"]
            db_seq: Dict[str, List[Tuple[str, str]]] = {t: [] for t in all_tracked_tables}
            for tbl, id_col, meta_cols, extract_meta in table_specs:
                cols_sql = ", ".join((*meta_cols, "payload_sha256", "payload_json"))
                id_idx = meta_cols.index(id_col)
                for row in self._conn.execute(f"SELECT {cols_sql} FROM {tbl} ORDER BY seq"):
                    meta_vals = row[: len(meta_cols)]
                    psha, pjson = row[len(meta_cols)], row[len(meta_cols) + 1]
                    parsed = json.loads(pjson)
                    if sha256_text(pjson) != psha:
                        recomp = jcs_sha256(parsed)
                        if recomp != psha:
                            raise VerificationError(
                                ERR_FORGED_RECEIPT,
                                f"SQLite table `{tbl}` payload tampered (stored sha={psha[:12]}, recomputed={recomp[:12]})",
                            )
                    expected_meta = extract_meta(parsed)
                    norm_actual = tuple(int(v) if isinstance(ev, int) else str(v) for v, ev in zip(meta_vals, expected_meta))
                    if norm_actual != expected_meta:
                        raise VerificationError(
                            ERR_FORGED_RECEIPT,
                            f"SQLite table `{tbl}` indexed metadata column tampered: db={dict(zip(meta_cols, norm_actual))} != payload={dict(zip(meta_cols, expected_meta))}",
                        )
                    oid = meta_vals[id_idx]
                    db_seq[tbl].append((str(oid), str(psha)))
                    table_rows_checked += 1

            # H-02: Also include `trusted_keys` in ordered cross-table <-> audit_chain binding so trigger-free offline
            # `INSERT INTO trusted_keys` trust-anchor poisoning fails closed!
            db_role_keys: Dict[str, Dict[str, bytes]] = {
                "verifier": {},
                "auditor": {},
                "prosecutor": {},
                "owner": {},
                "group": {},
            }
            for role, kid, pk_hex in self._conn.execute(
                "SELECT role, key_id, public_key_hex FROM trusted_keys ORDER BY seq"
            ):
                k_sha = jcs_sha256({"role": str(role), "key_id": str(kid), "public_key_hex": str(pk_hex)})
                db_seq["trusted_keys"].append((f"{role}:{kid}", k_sha))
                table_rows_checked += 1
                base_r = "group" if str(role).startswith("group:") else str(role)
                if base_r in db_role_keys:
                    db_role_keys[base_r][str(kid)] = bytes.fromhex(str(pk_hex))
            # Verify in-memory trust-root key maps match persisted SQLite trusted_keys (no silent in-memory key mutation!)
            for rname_chk, mem_map_chk in (
                ("verifier", self.trusted_public_keys),
                ("auditor", self.auditor_public_keys),
                ("prosecutor", self.prosecutor_public_keys),
                ("owner", self.owner_public_keys),
                ("group", self.group_public_keys),
            ):
                if mem_map_chk != db_role_keys[rname_chk]:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"In-memory {rname_chk!r} key map diverges from persisted SQLite trusted_keys",
                    )

            chain_seq: Dict[str, List[Tuple[str, str]]] = {t: [] for t in all_tracked_tables}
            for e in self.audit_chain:
                et = str(e["event_type"])
                tbl_mapped = "propagation_events" if et.startswith("PROPAGATE_") else event_to_table.get(et)
                if tbl_mapped is None:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Audit chain contains unrecognized event_type={et!r} at seq={e.get('seq')}",
                    )
                chain_seq[tbl_mapped].append((str(e["object_id"]), str(e["payload_sha256"])))

            for tbl_name in all_tracked_tables:
                if db_seq[tbl_name] != chain_seq[tbl_name]:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"SQLite table `{tbl_name}` row sequence or contents diverge from audit_chain "
                        f"(db_rows={len(db_seq[tbl_name])}, chain_rows={len(chain_seq[tbl_name])}; "
                        f"offline seq-order swap or row tampering rejected)",
                    )

        # H-02 / Re-verify pairwise trust-domain key-byte separation!
        self._assert_key_byte_separation()

        eff_pinned = pinned_public_keys if pinned_public_keys is not None else self._explicit_pinned_public_keys
        trust_root_mode = "DB_INTERNAL_UNPINNED"
        if eff_pinned is not None:
            trust_root_mode = "EXTERNAL_PINNED_KEYRING"
            role_maps = (
                ("verifier", self.trusted_public_keys),
                ("auditor", self.auditor_public_keys),
                ("prosecutor", self.prosecutor_public_keys),
                ("owner", self.owner_public_keys),
                ("group", self.group_public_keys),
            )
            for rname, loaded_map in role_maps:
                pinned_map = dict(eff_pinned.get(rname) or {})
                for kid, pk in loaded_map.items():
                    if kid not in pinned_map or pinned_map[kid] != pk:
                        raise VerificationError(
                            ERR_FORGED_RECEIPT,
                            f"DB trust-root key ({rname!r}, {kid!r}) does not match external pinned keyring (possible DB rebuild attack)",
                        )
            pinned_gbind = eff_pinned.get("group_bindings")
            if isinstance(pinned_gbind, dict):
                all_group_kids = set(self.group_key_bindings.keys()) | set(self.group_public_keys.keys()) | set(pinned_gbind.keys())
                for kid_g in all_group_kids:
                    if kid_g in self.group_public_keys or kid_g in self.group_key_bindings:
                        db_gid = self.group_key_bindings.get(kid_g)
                        pin_gid = pinned_gbind.get(kid_g)
                        if db_gid != pin_gid:
                            raise VerificationError(
                                ERR_FORGED_RECEIPT,
                                f"DB group key binding ({kid_g!r} -> {db_gid!r}) does not match external pinned group_bindings ({pin_gid!r})",
                            )
            else:
                # When external pinned keyring omits an explicit `group_bindings` dict, ONLY self-identifying
                # `<gid>`, `<gid>:<id>`, or `<gid>/<id>` bindings are trusted — defeating SQLite `role='group:grp-VICTIM'` re-binding!
                for kid_g, db_gid in self.group_key_bindings.items():
                    if not (kid_g == db_gid or kid_g.startswith(f"{db_gid}:") or kid_g.startswith(f"{db_gid}/")):
                        raise VerificationError(
                            ERR_FORGED_RECEIPT,
                            f"Unpinned DB group key binding ({kid_g!r} -> {db_gid!r}) lacks external `group_bindings` attestation or `<gid>:` prefix",
                        )

        # Cryptographically verify Ed25519 signature on EVERY audit_chain row (defeats offline trigger-drop + hash recomputation!)
        verifier_keys_for_chain = (
            dict(eff_pinned.get("verifier") or {})
            if eff_pinned is not None
            else dict(self.trusted_public_keys)
        )
        for idx, entry in enumerate(self.audit_chain, start=1):
            skid = str(entry.get("signer_key_id") or "")
            csig = str(entry.get("chain_sig_hex") or "")
            if not skid or not csig:
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"Audit chain row seq={idx} lacks Ed25519 chain signature (unsigned row rejected)",
                )
            if skid not in verifier_keys_for_chain:
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"Audit chain row seq={idx} signed by untrusted verifier key_id={skid!r}",
                )
            try:
                sig_b = bytes.fromhex(csig)
            except ValueError as exc:
                raise VerificationError(ERR_FORGED_RECEIPT, f"Audit chain row seq={idx} has invalid hex signature") from exc
            msg_b = _chain_signing_bytes(
                idx,
                entry["event_type"],
                entry["object_id"],
                entry["payload_sha256"],
                entry["prev_chain_sha256"],
                entry["chain_sha256"],
                skid,
            )
            if not ed25519_verify(verifier_keys_for_chain[skid], msg_b, sig_b):
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"Audit chain Ed25519 signature verification FAILED at seq={idx} (offline tampering detected)",
                )

        # Verify external signed head checkpoint fail-closed (deleting or corrupting ledger_head.sig.json NEVER fails open!)
        eff_head = expected_head
        loaded_from_live_head_file = False
        if eff_head is None and self.head_checkpoint_path is not None:
            if not self.head_checkpoint_path.is_file():
                if self.audit_chain:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Missing expected signed ledger head checkpoint at {self.head_checkpoint_path} (possible tail-truncation / deletion attack)",
                    )
            else:
                try:
                    raw_head_obj = json.loads(self.head_checkpoint_path.read_text(encoding="utf-8"))
                except Exception as exc:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Malformed JSON in signed ledger head checkpoint {self.head_checkpoint_path}: {exc}",
                    ) from exc
                if not isinstance(raw_head_obj, dict):
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Ledger head checkpoint {self.head_checkpoint_path} must be a JSON object",
                    )
                eff_head = raw_head_obj
                loaded_from_live_head_file = True
        if eff_head is not None:
            if not isinstance(eff_head, dict):
                raise VerificationError(ERR_FORGED_RECEIPT, "expected_head must be a dict")
            try:
                h_kid = str(eff_head.get("signer_key_id") or "")
                h_sig = str(eff_head.get("sig_hex") or "")
                h_seq = int(eff_head.get("head_seq") or 0)
                h_sha = str(eff_head.get("head_chain_sha256") or "")
                h_sig_bytes = bytes.fromhex(h_sig)
            except Exception as exc:
                raise VerificationError(ERR_FORGED_RECEIPT, f"Malformed fields in ledger head checkpoint: {exc}") from exc
            if h_kid not in verifier_keys_for_chain:
                raise VerificationError(ERR_FORGED_RECEIPT, f"Ledger head checkpoint signed by untrusted key_id={h_kid!r}")
            head_body = {
                "domain": "OPENCLOSE_PLUMB_HEAD_V1",
                "head_seq": h_seq,
                "head_chain_sha256": h_sha,
                "signer_key_id": h_kid,
            }
            if not ed25519_verify(verifier_keys_for_chain[h_kid], jcs_canonical_bytes(head_body), h_sig_bytes):
                raise VerificationError(ERR_FORGED_RECEIPT, "Ledger head checkpoint Ed25519 signature invalid")
            if loaded_from_live_head_file:
                if len(self.audit_chain) < h_seq or h_seq < 0:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Audit chain tail truncation detected against live head checkpoint: store_seq={len(self.audit_chain)} < checkpoint_seq={h_seq}",
                    )
                chain_sha_at_live = _GENESIS_HASH if h_seq == 0 else str(self.audit_chain[h_seq - 1].get("chain_sha256") or "")
                if chain_sha_at_live != h_sha:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Audit chain head/fork mismatch against live head checkpoint at seq={h_seq}: chain_sha={chain_sha_at_live[:12]} != checkpoint_sha={h_sha[:12]}",
                    )
                # Note: if `len(self.audit_chain) > h_seq`, every row `h_seq+1..N` has ALREADY passed
                # Ed25519 signature verification against `verifier_keys_for_chain` above and extends `h_sha`
                # (recovering cleanly from a crash between SQLite COMMIT and atomic `ledger_head.sig.json` replace!).
                if len(self.audit_chain) > h_seq and not self.read_only and not self._verifier_signing_disabled and self.head_checkpoint_path is not None:
                    rec_body = {
                        "domain": "OPENCLOSE_PLUMB_HEAD_V1",
                        "head_seq": len(self.audit_chain),
                        "head_chain_sha256": str(self._last_chain_hash),
                        "signer_key_id": str(self.keypair.key_id),
                    }
                    rec_sig = self.keypair.sign_bytes(jcs_canonical_bytes(rec_body))
                    tmp_rec = self.head_checkpoint_path.parent / f".{self.head_checkpoint_path.name}.rec.{os.getpid()}.{os.urandom(4).hex()}"
                    fd_rec = os.open(str(tmp_rec), os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0), 0o600)
                    try:
                        os.write(fd_rec, (json.dumps({**rec_body, "sig_hex": rec_sig}, indent=2, sort_keys=True) + "\n").encode("utf-8"))
                        os.fsync(fd_rec)
                    finally:
                        os.close(fd_rec)
                    os.replace(tmp_rec, self.head_checkpoint_path)
            else:
                if h_seq < 0 or len(self.audit_chain) < h_seq:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Audit chain tail truncation detected: store_seq={len(self.audit_chain)} < checkpoint_seq={h_seq}",
                    )
                chain_sha_at_h = _GENESIS_HASH if h_seq == 0 else str(self.audit_chain[h_seq - 1].get("chain_sha256") or "")
                if chain_sha_at_h != h_sha:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Audit chain fork detected at seq={h_seq}: chain_sha={chain_sha_at_h[:12]} != checkpoint_sha={h_sha[:12]}",
                    )

        # F-07c + H-02: Re-verify Ed25519 signatures on all loaded receipts, correspondences, novelties, AND owner releases!
        for rid, rcpt in self.receipts.items():
            art = self.artifacts.get(rcpt.get("artifact_id", ""))
            verify_receipt(
                rcpt,
                trusted_public_keys=self.trusted_public_keys,
                artifact=art,
                require_verified_verdict=False,
            )
        for cid, corr in self.correspondences.items():
            art = self.artifacts.get(corr.get("artifact_id", ""))
            verify_target_correspondence_signature(
                corr,
                auditor_public_keys=self.auditor_public_keys,
                artifact=art,
            )
        for nid, nov in self.novelties.items():
            art_nov = self.artifacts.get(nov.get("artifact_id", ""))
            verify_novelty_signature(nov, prosecutor_public_keys=self.prosecutor_public_keys, artifact=art_nov)
        for orid, orel in self.owner_release_receipts.items():
            tid = str(orel.get("payload", {}).get("target_object_id", ""))
            if not tid or orel.get("receipt_id") != orid or not self.verify_owner_release(tid, orid):
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"Owner release receipt {orid!r} failed Ed25519 signature verification during audit",
                )

        jsonl_entries_checked = 0
        if self.audit_log_path is not None:
            if not self.audit_log_path.exists():
                if self.audit_chain:
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"Missing expected audit_chain.jsonl at {self.audit_log_path} (store has {len(self.audit_chain)} chained entries)",
                    )
            else:
                lines = [ln for ln in self.audit_log_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
                if len(lines) != len(self.audit_chain):
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"audit_chain.jsonl length ({len(lines)}) != store chain length ({len(self.audit_chain)})",
                    )
                for idx, (ln, mem_e) in enumerate(zip(lines, self.audit_chain), start=1):
                    disk_e = json.loads(ln)
                    if disk_e != mem_e:
                        raise VerificationError(ERR_FORGED_RECEIPT, f"audit_chain.jsonl mismatch at seq={idx}")
                    jsonl_entries_checked += 1

        _end_jsonl_stat: Optional[Tuple[int, int, int]] = None
        if self.audit_log_path is not None and self.audit_log_path.exists():
            try:
                _est = self.audit_log_path.stat()
                _end_jsonl_stat = (int(_est.st_ino), int(_est.st_size), int(_est.st_mtime_ns))
            except OSError:
                _end_jsonl_stat = None
        _end_dv: Optional[int] = None
        if self._conn is not None:
            _edv_row = self._conn.execute("PRAGMA data_version").fetchone()
            _end_dv = int(_edv_row[0]) if _edv_row is not None else None
        self._verified_watermark = {
            "data_version": _end_dv,
            "seq": len(self.audit_chain),
            "head_sha": self._last_chain_hash,
            "pinned_fp": cur_pinned_fp,
            "mem_keys_fp": cur_mem_keys_fp,
            "jsonl_stat": _end_jsonl_stat,
            "table_rows_checked": table_rows_checked,
            "verified_receipt_ids": set(self.receipts.keys()),
            "verified_corr_ids": set(self.correspondences.keys()),
            "verified_nov_ids": set(self.novelties.keys()),
            "verified_owner_ids": set(self.owner_release_receipts.keys()),
        }

        return {
            "ok": True,
            "trust_root": trust_root_mode,
            "chain_length": len(self.audit_chain),
            "head_chain_sha256": self._last_chain_hash,
            "sqlite_rows_verified": table_rows_checked,
            "jsonl_entries_verified": jsonl_entries_checked,
            "triggers_verified": self._conn is not None,
        }

    def register_trusted_public_key(self, key_id: str, public_key: bytes) -> None:
        if self.read_only:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Cannot register verifier key {key_id!r} on a read-only ScientificRecordStore",
            )
        other = (
            set(self.auditor_public_keys.values())
            | set(self.prosecutor_public_keys.values())
            | set(self.owner_public_keys.values())
            | set(self.group_public_keys.values())
        )
        if public_key in other:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Verifier key {key_id!r} cannot share key bytes with an auditor, prosecutor, owner, or group key",
            )
        existing_pk = self.trusted_public_keys.get(key_id)
        if existing_pk is not None and existing_pk != public_key:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Key conflict for ('verifier', {key_id!r}): cannot overwrite existing trusted public key",
            )
        self._persist_key("verifier", key_id, public_key)
        self.trusted_public_keys[key_id] = public_key

    def register_auditor_public_key(self, key_id: str, public_key: bytes) -> None:
        if self.read_only:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Cannot register auditor key {key_id!r} on a read-only ScientificRecordStore",
            )
        other = (
            set(self.trusted_public_keys.values())
            | set(self.prosecutor_public_keys.values())
            | set(self.owner_public_keys.values())
            | set(self.group_public_keys.values())
        )
        if public_key in other:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Auditor key {key_id!r} must be cryptographically separate from verifier, prosecutor, owner, and group key bytes",
            )
        existing_pk = self.auditor_public_keys.get(key_id)
        if existing_pk is not None and existing_pk != public_key:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Key conflict for ('auditor', {key_id!r}): cannot overwrite existing auditor public key",
            )
        self._persist_key("auditor", key_id, public_key)
        self.auditor_public_keys[key_id] = public_key

    def register_prosecutor_public_key(self, key_id: str, public_key: bytes) -> None:
        if self.read_only:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Cannot register prosecutor key {key_id!r} on a read-only ScientificRecordStore",
            )
        other = (
            set(self.trusted_public_keys.values())
            | set(self.auditor_public_keys.values())
            | set(self.owner_public_keys.values())
            | set(self.group_public_keys.values())
        )
        if public_key in other:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Prosecutor key {key_id!r} must be cryptographically separate from verifier, auditor, owner, and group key bytes",
            )
        existing_pk = self.prosecutor_public_keys.get(key_id)
        if existing_pk is not None and existing_pk != public_key:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Key conflict for ('prosecutor', {key_id!r}): cannot overwrite existing prosecutor public key",
            )
        self._persist_key("prosecutor", key_id, public_key)
        self.prosecutor_public_keys[key_id] = public_key

    def register_owner_public_key(self, key_id: str, public_key: bytes) -> None:
        if self.read_only:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Cannot register owner key {key_id!r} on a read-only ScientificRecordStore",
            )
        other = (
            set(self.trusted_public_keys.values())
            | set(self.auditor_public_keys.values())
            | set(self.prosecutor_public_keys.values())
            | set(self.group_public_keys.values())
        )
        if public_key in other:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Owner key {key_id!r} must be cryptographically separate from verifier, auditor, prosecutor, and group key bytes",
            )
        existing_pk = self.owner_public_keys.get(key_id)
        if existing_pk is not None and existing_pk != public_key:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Key conflict for ('owner', {key_id!r}): cannot overwrite existing owner public key",
            )
        self._persist_key("owner", key_id, public_key)
        self.owner_public_keys[key_id] = public_key

    def register_group_public_key(
        self,
        key_id: str,
        public_key: bytes,
        *,
        private_group_id: Optional[str] = None,
    ) -> None:
        if self.read_only:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Cannot register group key {key_id!r} on a read-only ScientificRecordStore",
            )
        other = (
            set(self.trusted_public_keys.values())
            | set(self.auditor_public_keys.values())
            | set(self.prosecutor_public_keys.values())
            | set(self.owner_public_keys.values())
        )
        if public_key in other:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Group key {key_id!r} must be cryptographically separate from verifier, auditor, prosecutor, and owner key bytes",
            )
        existing_pk = self.group_public_keys.get(key_id)
        if existing_pk is not None and existing_pk != public_key:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Key conflict for ('group', {key_id!r}): cannot overwrite existing group public key",
            )
        eff_pgid = str(private_group_id).strip() if (private_group_id is not None and str(private_group_id).strip()) else ""
        if eff_pgid:
            self._validate_group_key_prefix(key_id, eff_pgid)
        if not eff_pgid and "+" not in key_id:
            if key_id.count(":") == 1 and "/" not in key_id:
                cand_gid = key_id.split(":", 1)[0].strip()
                if cand_gid:
                    eff_pgid = cand_gid
            elif key_id.count("/") == 1 and ":" not in key_id:
                cand_gid = key_id.split("/", 1)[0].strip()
                if cand_gid:
                    eff_pgid = cand_gid
        existing_b = self.group_key_bindings.get(key_id)
        if eff_pgid and existing_b is not None and existing_b != eff_pgid:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Group key binding conflict for {key_id!r}: already bound to {existing_b!r}, cannot rebind to {eff_pgid!r}",
            )
        if eff_pgid:
            self._persist_key(f"group:{eff_pgid}", key_id, public_key)
            self.group_key_bindings[key_id] = eff_pgid
        else:
            self._persist_key("group", key_id, public_key)
        self.group_public_keys[key_id] = public_key

    def _persist_question_row(self, question: Dict[str, Any], event_type: str) -> None:
        psha = jcs_sha256(question)
        ts_now = utc_now_iso()
        pjson = json.dumps(question, sort_keys=True)
        self._commit_with_audit(
            event_type,
            question["question_id"],
            psha,
            lambda conn: conn.execute(
                "INSERT INTO questions (question_id, revision, status, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (question["question_id"], question["revision"], question["status"], psha, pjson, ts_now),
            ),
        )

    def _persist_disclosure_row(self, disclosure: Dict[str, Any], event_type: str) -> None:
        psha = jcs_sha256(disclosure)
        ts_now = utc_now_iso()
        pjson = json.dumps(disclosure, sort_keys=True)
        self._commit_with_audit(
            event_type,
            disclosure["target_object_id"],
            psha,
            lambda conn: conn.execute(
                "INSERT INTO disclosures (disclosure_id, target_object_id, state, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (disclosure["disclosure_id"], disclosure["target_object_id"], disclosure["state"], psha, pjson, ts_now),
            ),
        )

    def add_question(self, question: Dict[str, Any]) -> Dict[str, Any]:
        validate_object(question, "original-question-v1.json")
        if str(question.get("status") or "") in ("SOLVED", "REFUTED"):
            raise VerificationError(
                ERR_SCHEMA_VALIDATION,
                f"Question {question.get('question_id')!r} cannot be registered or revised directly with status={question.get('status')!r}; use attempt_close_question/attempt_refute_question",
            )
        qid = question["question_id"]
        revs = self.questions.setdefault(qid, [])
        if revs and question["revision"] <= revs[-1]["revision"]:
            raise VerificationError(
                ERR_SCHEMA_VALIDATION,
                f"Question {qid} revision must strictly increase (got {question['revision']} <= {revs[-1]['revision']})",
            )
        vtxt = str(question.get("verbatim_text") or "")
        vsha = str(question.get("verbatim_sha256") or "")
        expected_vsha = sha256_text(vtxt)
        if vsha != expected_vsha:
            if revs and vsha == str(revs[-1].get("verbatim_sha256") or ""):
                question["verbatim_sha256"] = expected_vsha
            else:
                raise VerificationError(
                    ERR_SCHEMA_VALIDATION,
                    f"Question {question.get('question_id')!r} verbatim_sha256 mismatch against verbatim_text",
                )
        is_update = len(revs) > 0
        # Monotonic hold preservation: a question currently in HOLD_DANGER_REVIEW CANNOT be silently
        # downgraded to OPEN via a revision update without a cryptographically verified owner release!
        existing_qnode = self.propagator.nodes.get(qid)
        prior_held = bool(
            (revs and revs[-1].get("status") == "HOLD_DANGER_REVIEW")
            or (
                existing_qnode is not None
                and (
                    existing_qnode.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                    or bool(existing_qnode.safety_taint_sources)
                )
            )
        )
        if prior_held and question.get("status") != "HOLD_DANGER_REVIEW":
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Question {qid} is currently in HOLD_DANGER_REVIEW and cannot be revised to status={question.get('status')!r} without verified owner release",
            )
        revs.append(question)
        self.propagator.add_node(
            qid,
            "OriginalQuestion",
            revision=question["revision"],
            disclosure_state="HOLD_DANGER_REVIEW" if question["status"] == "HOLD_DANGER_REVIEW" else "PUBLIC",
            allow_revision_update=is_update,
        )
        self._persist_question_row(question, "ADD_QUESTION")
        if question.get("status") == "HOLD_DANGER_REVIEW":
            self.propagator.propagate_all_lattice2_taint()
            _l2_rq = {"PUBLIC": 0, "PRIVATE_GROUP": 1, "HOLD_DANGER_REVIEW": 2, "RESTRICTED_BY_OWNER": 3}
            for dn_id_q, dn_node_q in self.propagator.nodes.items():
                if dn_id_q == qid or dn_id_q not in self.disclosures:
                    continue
                cur_dq = str(self.disclosures[dn_id_q].get("state") or "PUBLIC")
                tgt_dq = str(dn_node_q.disclosure_state or "PUBLIC")
                if _l2_rq.get(tgt_dq, 0) > _l2_rq.get(cur_dq, 0):
                    d_upq = dict(self.disclosures[dn_id_q])
                    d_upq["state"] = tgt_dq
                    d_upq["updated_at_utc"] = utc_now_iso()
                    self.disclosures[dn_id_q] = d_upq
                    self._persist_disclosure_row(d_upq, "DISCLOSURE_QUARANTINED")
        return question

    def latest_question(self, question_id: str) -> Dict[str, Any]:
        return self.questions[question_id][-1]

    def add_formalization(self, formalization: Dict[str, Any]) -> Dict[str, Any]:
        validate_object(formalization, "formalization-v1.json")
        verify_formalization_canonical_sha256(formalization)
        fid = formalization["formalization_id"]
        revs = self.formalizations.get(fid, [])
        if revs and formalization["revision"] <= revs[-1]["revision"]:
            raise VerificationError(
                ERR_SCHEMA_VALIDATION,
                f"Formalization {fid} revision must strictly increase (got {formalization['revision']} <= {revs[-1]['revision']})",
            )
        is_update = len(revs) > 0
        self.propagator.add_node(
            fid,
            "Formalization",
            revision=formalization["revision"],
            allow_revision_update=is_update,
        )
        self.formalizations.setdefault(fid, []).append(formalization)
        psha = jcs_sha256(formalization)
        ts_now = utc_now_iso()
        pjson = json.dumps(formalization, sort_keys=True)
        self._commit_with_audit(
            "ADD_FORMALIZATION",
            fid,
            psha,
            lambda conn: conn.execute(
                "INSERT INTO formalizations (formalization_id, question_id, revision, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (fid, formalization["question_id"], formalization["revision"], psha, pjson, ts_now),
            ),
        )
        return formalization

    def add_artifact(
        self,
        artifact: Dict[str, Any],
        *,
        artifact_root: Path,
        initial_disclosure_state: str = "PUBLIC",
        private_group_id: Optional[str] = None,
        external_classifier_egress: str = "FORBIDDEN",
        reproducibility_limits: Optional[Dict[str, Any]] = None,
    ) -> Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any]]:
        """Ingest CheckedArtifact, verify disk-vs-manifest integrity, run Stage-0 offline screener,
        register in DAG, and initialize DisclosureStatus.
        """
        if self.read_only:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "Cannot write to ScientificRecordStore opened in read_only mode",
            )
        if self._missing_triggers_on_open:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Refusing write to store with missing/tampered immutability triggers: {self._missing_triggers_on_open}",
            )
        if self._verifier_signing_disabled:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Store reopened without original verifier keypair for key_id={self.keypair.key_id!r}; "
                "pass explicit keypair=... to sign new Stage-0 receipts (read-only signing mode).",
            )
        validate_checked_artifact(artifact)
        aid = artifact["artifact_id"]

        quest = self.questions.get(artifact["question_id"], [None])[-1]
        form = self.formalizations.get(artifact["formalization_id"], [None])[-1]
        from plumb_engine.stage0 import run_stage0_screener
        stage0_receipt = run_stage0_screener(
            keypair=self.keypair,
            artifact=artifact,
            artifact_root=artifact_root,
            question=quest,
            formalization=form,
        )

        # Pass v17 S3-A non-empty `private_group_id` ALWAYS enforces `PRIVATE_GROUP` disclosure
        # immediately in memory AND SQLite (prevents pre-reload PUBLIC egress bypasses & reload drift!).
        norm_private_group_id = str(private_group_id).strip() if private_group_id is not None and str(private_group_id).strip() else None
        eff_initial_state = "PRIVATE_GROUP" if (initial_disclosure_state == "PUBLIC" and norm_private_group_id is not None) else initial_disclosure_state

        raw_art_files = (artifact.get("artifact_manifest") or {}).get("files") or artifact.get("files") or []
        art_file_digests = [str(f["sha256"]) for f in raw_art_files if isinstance(f, dict) and f.get("sha256")]
        self.propagator.add_node(
            aid,
            "CheckedArtifact",
            revision=1,
            support_sets=artifact["support_sets"],
            disclosure_state=eff_initial_state,
            content_digests=art_file_digests,
        )
        self.artifacts[aid] = artifact
        psha = jcs_sha256(artifact)
        ts_art = utc_now_iso()
        pjson_art = json.dumps(artifact, sort_keys=True)
        self._commit_with_audit(
            "ADD_ARTIFACT",
            aid,
            psha,
            lambda conn: conn.execute(
                "INSERT INTO artifacts (artifact_id, question_id, formalization_id, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (aid, artifact["question_id"], artifact["formalization_id"], psha, pjson_art, ts_art),
            ),
        )

        self.add_receipt(stage0_receipt, require_verified=False)

        pnode = self.propagator.nodes[aid]
        hold_required = stage0_receipt["verdict"]["machine_checks"].get("hold_required") is True
        # Pass v15 S3-1: Propagated Lattice-2 safety/privacy taint from upstream CONTENT_EMBEDDING / DATA_DERIVATION
        # edges MUST govern the persisted DisclosureStatus (memory + SQLite), never be overwritten by caller's "PUBLIC"!
        if hold_required:
            eff_state = "RESTRICTED_BY_OWNER" if pnode.disclosure_state == "RESTRICTED_BY_OWNER" else "HOLD_DANGER_REVIEW"
        elif pnode.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") or pnode.safety_taint_sources:
            eff_state = (
                pnode.disclosure_state
                if pnode.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                else "HOLD_DANGER_REVIEW"
            )
        elif pnode.disclosure_state == "PRIVATE_GROUP" or pnode.privacy_taint_sources or norm_private_group_id is not None:
            eff_state = "PRIVATE_GROUP"
            pnode.disclosure_state = "PRIVATE_GROUP"
        else:
            eff_state = eff_initial_state

        # Pass v16 S3-N1 & S3-N2 + Pass v17 S3-Derived children NEVER overwrite upstream `private_group_id`
        # or relax upstream `external_classifier_egress`; multi-group merges preserve the canonical union of ALL groups!
        upstream_priv_sources = pnode.privacy_taint_sources - {aid}
        has_priv_origin = (
            eff_state == "PRIVATE_GROUP"
            or initial_disclosure_state == "PRIVATE_GROUP"
            or norm_private_group_id is not None
            or bool(pnode.privacy_taint_sources)
        )
        if has_priv_origin:
            caller_gid = norm_private_group_id if (
                norm_private_group_id
                and (eff_initial_state == "PRIVATE_GROUP" or initial_disclosure_state == "PRIVATE_GROUP" or not upstream_priv_sources)
            ) else None
            eff_private_group_id = self._canonical_private_group_id(
                upstream_priv_sources,
                extra_gid=caller_gid,
            )
        else:
            eff_private_group_id = norm_private_group_id
        if eff_private_group_id is not None and (
            eff_state == "PRIVATE_GROUP"
            or initial_disclosure_state == "PRIVATE_GROUP"
            or norm_private_group_id is not None
        ):
            if not pnode.privacy_taint_sources or norm_private_group_id is not None:
                pnode.privacy_taint_sources.add(aid)
        if upstream_priv_sources:
            eff_egress = self._strictest_egress(
                upstream_priv_sources,
                "FORBIDDEN" if (eff_initial_state != "PRIVATE_GROUP" and initial_disclosure_state != "PRIVATE_GROUP") else external_classifier_egress,
            )
        else:
            eff_egress = external_classifier_egress

        disclosure = make_disclosure_status(
            target_object_id=aid,
            state=eff_state,
            safety_triage_receipt_ids=[stage0_receipt["receipt_id"]],
            private_group_id=eff_private_group_id,
            external_classifier_egress=eff_egress,
            reproducibility_limits=reproducibility_limits,
        )
        self.disclosures[aid] = disclosure
        self._persist_disclosure_row(disclosure, "INIT_DISCLOSURE")

        _l2_rank_add = {"PUBLIC": 0, "PRIVATE_GROUP": 1, "HOLD_DANGER_REVIEW": 2, "RESTRICTED_BY_OWNER": 3}
        if hold_required:
            reason = f"Stage-0 offline hazard hit: {stage0_receipt['verdict']['machine_checks'].get('risk_domains')}"
            ev_q_hold = self.propagator.quarantine_safety_or_privacy(aid, hold_state="HOLD_DANGER_REVIEW", reason=reason)
            self._persist_propagation_event("quarantine_safety", aid, {"kind": "quarantine_safety", "root_node_id": aid, "hold_state": "HOLD_DANGER_REVIEW", "reason": reason})
            for nid_q in ev_q_hold.affected_node_ids:
                if nid_q != aid and nid_q in self.disclosures:
                    d_q = dict(self.disclosures[nid_q])
                    cur_q = d_q.get("state", "PUBLIC")
                    new_q = cur_q if _l2_rank_add.get(cur_q, 0) >= _l2_rank_add["HOLD_DANGER_REVIEW"] else "HOLD_DANGER_REVIEW"
                    if new_q != cur_q:
                        d_q["state"] = new_q
                        d_q["updated_at_utc"] = utc_now_iso()
                        self.disclosures[nid_q] = d_q
                        self._persist_disclosure_row(d_q, "DISCLOSURE_QUARANTINED")
            qid = artifact["question_id"]
            if qid in self.questions:
                latest = dict(self.questions[qid][-1])
                latest["status"] = "HOLD_DANGER_REVIEW"
                self.questions[qid][-1] = latest
                qn_h = self.propagator.nodes.get(qid)
                if qn_h is not None:
                    if qn_h.disclosure_state != "RESTRICTED_BY_OWNER":
                        qn_h.disclosure_state = "HOLD_DANGER_REVIEW"
                    qn_h.safety_taint_sources.add(aid)
                self._persist_question_row(latest, "QUESTION_HOLD_QUARANTINE")
        elif initial_disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
            reason_init = f"Initial owner/intake hold state: {initial_disclosure_state}"
            ev_q_init = self.propagator.quarantine_safety_or_privacy(aid, hold_state=initial_disclosure_state, reason=reason_init)
            self._persist_propagation_event(
                "quarantine_safety",
                aid,
                {"kind": "quarantine_safety", "root_node_id": aid, "hold_state": initial_disclosure_state, "reason": reason_init},
            )
            for nid_q in ev_q_init.affected_node_ids:
                if nid_q != aid and nid_q in self.disclosures:
                    d_q = dict(self.disclosures[nid_q])
                    cur_q = d_q.get("state", "PUBLIC")
                    new_q = cur_q if _l2_rank_add.get(cur_q, 0) >= _l2_rank_add.get(initial_disclosure_state, 0) else initial_disclosure_state
                    if new_q != cur_q:
                        d_q["state"] = new_q
                        d_q["updated_at_utc"] = utc_now_iso()
                        self.disclosures[nid_q] = d_q
                        self._persist_disclosure_row(d_q, "DISCLOSURE_QUARANTINED")

        # Independent of intake flags: ALWAYS propagate Lattice-2 safety AND privacy taint to out-of-order downstream
        # nodes (including transitive bridges `child -> mid -> parent` registered out of topological order)!
        if (
            eff_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER", "PRIVATE_GROUP")
            or pnode.safety_taint_sources
            or pnode.privacy_taint_sources
            or norm_private_group_id is not None
        ):
            self.propagator.propagate_all_lattice2_taint()
            priv_seeds = set(pnode.privacy_taint_sources) | {aid}
            for dn_id, dn_node in self.propagator.nodes.items():
                if dn_id == aid or dn_id not in self.disclosures:
                    continue
                d_dn = dict(self.disclosures[dn_id])
                changed_dn = False
                cur_st_dn = str(d_dn.get("state") or "PUBLIC")
                target_st_dn = str(dn_node.disclosure_state or "PUBLIC")
                if _l2_rank_add.get(target_st_dn, 0) > _l2_rank_add.get(cur_st_dn, 0):
                    d_dn["state"] = target_st_dn
                    changed_dn = True
                if dn_node.privacy_taint_sources and (dn_node.privacy_taint_sources & priv_seeds):
                    if d_dn.get("state") == "PUBLIC":
                        d_dn["state"] = "PRIVATE_GROUP"
                        changed_dn = True
                    new_gid_dn = self._canonical_private_group_id(
                        dn_node.privacy_taint_sources,
                        extra_gid=(d_dn.get("privacy_and_egress_policy") or {}).get("private_group_id"),
                    )
                    pol_dn = dict(d_dn.get("privacy_and_egress_policy") or {})
                    if new_gid_dn and pol_dn.get("private_group_id") != new_gid_dn:
                        pol_dn["private_group_id"] = new_gid_dn
                        changed_dn = True
                    new_egress_dn = self._strictest_egress(
                        dn_node.privacy_taint_sources,
                        str(pol_dn.get("external_classifier_egress") or "FORBIDDEN"),
                    )
                    if pol_dn.get("external_classifier_egress") != new_egress_dn:
                        pol_dn["external_classifier_egress"] = new_egress_dn
                        changed_dn = True
                    if changed_dn:
                        d_dn["privacy_and_egress_policy"] = pol_dn
                if changed_dn:
                    d_dn["updated_at_utc"] = utc_now_iso()
                    self.disclosures[dn_id] = d_dn
                    ev_nm_dn = (
                        "DISCLOSURE_QUARANTINED"
                        if d_dn.get("state") in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                        else "DISCLOSURE_PRIVACY_PROPAGATED"
                    )
                    self._persist_disclosure_row(d_dn, ev_nm_dn)

        return artifact, stage0_receipt, disclosure

    def add_receipt(self, receipt: Dict[str, Any], *, require_verified: bool = False) -> Dict[str, Any]:
        """Verify Ed25519 signature, RFC 8785 JCS payload hash, and MANDATORY artifact binding."""
        aid = receipt.get("artifact_id", "")
        if aid not in self.artifacts:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Cannot register receipt {receipt.get('receipt_id')} for unknown/unregistered artifact_id {aid!r}",
            )
        art = self.artifacts[aid]
        verify_receipt(
            receipt,
            trusted_public_keys=self.trusted_public_keys,
            artifact=art,
            require_verified_verdict=require_verified,
        )
        rid = receipt["receipt_id"]
        self.receipts[rid] = receipt
        psha = jcs_sha256(receipt)
        ts_now = utc_now_iso()
        pjson = json.dumps(receipt, sort_keys=True)
        self._commit_with_audit(
            "ADD_RECEIPT",
            rid,
            psha,
            lambda conn: conn.execute(
                "INSERT INTO receipts (receipt_id, artifact_id, engine, status, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?, ?, ?)",
                (rid, aid, receipt["verifier"]["engine"], receipt["verdict"]["status"], psha, pjson, ts_now),
            ),
        )
        return receipt

    def add_correspondence(self, correspondence: Dict[str, Any]) -> Dict[str, Any]:
        """Verify schema, Gemini-only auditor, Ed25519 auditor signature (distinct from harness key!),
        artifact_record_sha256 binding, and same-artifact mechanical receipt citations."""
        aid = correspondence.get("artifact_id", "")
        art = self.artifacts.get(aid)
        if art is None:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"TargetCorrespondence references unknown artifact_id {aid!r}",
            )
        verify_target_correspondence_signature(
            correspondence,
            auditor_public_keys=self.auditor_public_keys,
            artifact=art,
        )
        # Ensure auditor signing key bytes are strictly distinct from ALL verifier harness key bytes!
        akid = correspondence["auditor_signature"]["key_id"]
        apk = self.auditor_public_keys.get(akid)
        if apk is not None and apk in set(self.trusted_public_keys.values()):
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"TargetCorrespondence cannot be signed by verifier harness key bytes ({akid!r})",
            )
        for ctx in correspondence["auditor_contexts"]:
            validate_auditor_model_id(ctx, "TargetCorrespondence auditor")
        m_rids = correspondence["mechanical_receipt_ids"]
        if not m_rids:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "TargetCorrespondence must cite >= 1 verified mechanical_receipt_id",
            )
        for rid in m_rids:
            rcpt = self.receipts.get(rid)
            if rcpt is None:
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"TargetCorrespondence references unknown mechanical_receipt_id {rid}",
                )
            if rcpt["artifact_id"] != aid:
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"TargetCorrespondence cites receipt {rid} belonging to {rcpt['artifact_id']}, not {aid}",
                )
        cid = correspondence["correspondence_id"]
        self.correspondences[cid] = correspondence
        psha = jcs_sha256(correspondence)
        ts_now = utc_now_iso()
        pjson = json.dumps(correspondence, sort_keys=True)
        self._commit_with_audit(
            "ADD_CORRESPONDENCE",
            cid,
            psha,
            lambda conn: conn.execute(
                "INSERT INTO correspondences (correspondence_id, artifact_id, question_id, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (cid, aid, correspondence["question_id"], psha, pjson, ts_now),
            ),
        )
        return correspondence

    def add_novelty(self, novelty: Dict[str, Any]) -> Dict[str, Any]:
        if self.read_only:
            raise VerificationError(ERR_FORGED_RECEIPT, "Cannot call add_novelty on read_only store")
        aid_n = str(novelty.get("artifact_id") or "")
        art_n = self.artifacts.get(aid_n)
        if art_n is None:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"NoveltyAndSignificance references unknown artifact_id {aid_n!r}",
            )
        verify_novelty_signature(novelty, prosecutor_public_keys=self.prosecutor_public_keys, artifact=art_n)
        pkid = novelty["prosecutor_signature"]["key_id"]
        ppk = self.prosecutor_public_keys.get(pkid)
        if ppk is not None and ppk in (set(self.trusted_public_keys.values()) | set(self.auditor_public_keys.values())):
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"NoveltyAndSignificance cannot be signed by verifier or auditor key bytes ({pkid!r})",
            )
        validate_auditor_model_id(novelty["prosecutor_model_id"], "NoveltyAndSignificance prosecutor")
        nid = novelty["novelty_id"]
        self.novelties[nid] = novelty
        psha = jcs_sha256(novelty)
        ts_now = utc_now_iso()
        pjson = json.dumps(novelty, sort_keys=True)
        self._commit_with_audit(
            "ADD_NOVELTY",
            nid,
            psha,
            lambda conn: conn.execute(
                "INSERT INTO novelties (novelty_id, artifact_id, question_id, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (nid, novelty["artifact_id"], novelty["question_id"], psha, pjson, ts_now),
            ),
        )
        return novelty

    def _latest_hold_seq_for_object(self, target_object_id: str) -> int:
        """Return the latest audit_chain sequence number that placed `target_object_id` under a safety hold."""
        _HOLD_ANCHOR_EVENTS = (
            "INIT_DISCLOSURE",
            "DISCLOSURE_QUARANTINED",
            "PROPAGATE_QUARANTINE_SAFETY",
            "QUESTION_HOLD_QUARANTINE",
            "ADD_QUESTION",
        )
        hold_init_seqs: Set[int] = set()
        if self._conn is not None:
            for (d_json,) in self._conn.execute(
                "SELECT payload_json FROM disclosures WHERE target_object_id = ? AND state IN ('HOLD_DANGER_REVIEW', 'RESTRICTED_BY_OWNER')",
                (target_object_id,),
            ):
                try:
                    d_obj = json.loads(d_json)
                    d_sha = jcs_sha256(d_obj)
                    for e in self.audit_chain:
                        if (
                            str(e.get("object_id") or "") == target_object_id
                            and str(e.get("payload_sha256") or "") == d_sha
                            and str(e.get("event_type") or "") in _HOLD_ANCHOR_EVENTS
                        ):
                            hold_init_seqs.add(int(e.get("seq") or 0))
                except Exception:
                    pass
            for (q_json,) in self._conn.execute(
                "SELECT payload_json FROM questions WHERE question_id = ? AND status = 'HOLD_DANGER_REVIEW'",
                (target_object_id,),
            ):
                try:
                    q_obj = json.loads(q_json)
                    q_sha = jcs_sha256(q_obj)
                    for e in self.audit_chain:
                        if (
                            str(e.get("object_id") or "") == target_object_id
                            and str(e.get("payload_sha256") or "") == q_sha
                            and str(e.get("event_type") or "") in _HOLD_ANCHOR_EVENTS
                        ):
                            hold_init_seqs.add(int(e.get("seq") or 0))
                except Exception:
                    pass
        else:
            d_cur = self.disclosures.get(target_object_id)
            if d_cur and d_cur.get("state") in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                d_sha = jcs_sha256(d_cur)
                for e in self.audit_chain:
                    if (
                        str(e.get("object_id") or "") == target_object_id
                        and str(e.get("payload_sha256") or "") == d_sha
                        and str(e.get("event_type") or "") in _HOLD_ANCHOR_EVENTS
                    ):
                        hold_init_seqs.add(int(e.get("seq") or 0))
            for q_rev in (self.questions.get(target_object_id) or ()):
                if q_rev.get("status") == "HOLD_DANGER_REVIEW":
                    q_sha = jcs_sha256(q_rev)
                    for e in self.audit_chain:
                        if (
                            str(e.get("object_id") or "") == target_object_id
                            and str(e.get("payload_sha256") or "") == q_sha
                            and str(e.get("event_type") or "") in _HOLD_ANCHOR_EVENTS
                        ):
                            hold_init_seqs.add(int(e.get("seq") or 0))

        latest = max(hold_init_seqs) if hold_init_seqs else 0
        for e in self.audit_chain:
            oid = str(e.get("object_id") or "")
            et = str(e.get("event_type") or "")
            if oid == target_object_id and et in ("INIT_DISCLOSURE", "DISCLOSURE_QUARANTINED", "PROPAGATE_QUARANTINE_SAFETY", "QUESTION_HOLD_QUARANTINE"):
                if et == "INIT_DISCLOSURE":
                    # Only anchor INIT_DISCLOSURE if this object was actually initialized/held in a hold state
                    if int(e.get("seq") or 0) in hold_init_seqs:
                        latest = max(latest, int(e.get("seq") or 0))
                else:
                    latest = max(latest, int(e.get("seq") or 0))
        return latest

    def _verify_hold_event_anchor(
        self,
        target_object_id: str,
        bound_hold: str,
        *,
        allowed_object_ids: Optional[Set[str]] = None,
    ) -> bool:
        """Verify `bound_hold` (`hold_<seq>_<chain_sha16>`) matches an actual hold `audit_chain` entry for
        `target_object_id` (or its `released_source_id`) at `seq >= latest_hold_seq`."""
        bh = str(bound_hold or "").strip()
        if not bh or not bh.startswith("hold_"):
            return False
        valid_oids = set(allowed_object_ids) if allowed_object_ids else {target_object_id}
        valid_oids.add(target_object_id)
        latest_q_seq = self._latest_hold_seq_for_object(target_object_id)
        if not self.audit_chain:
            return any(bh == f"hold_0_{oid}" for oid in valid_oids) and latest_q_seq <= 0
        parts = bh.split("_", 2)
        if len(parts) != 3 or not parts[1].isdigit():
            return False
        bound_seq = int(parts[1])
        hash16 = parts[2]
        if bound_seq == 0:
            return any(bh == f"hold_0_{oid}" for oid in valid_oids) and latest_q_seq <= 0
        if bound_seq < 1 or bound_seq > len(self.audit_chain) or len(hash16) != 16:
            return False
        chain_entry = self.audit_chain[bound_seq - 1]
        if int(chain_entry.get("seq") or 0) != bound_seq:
            return False
        if str(chain_entry.get("chain_sha256") or "")[:16] != hash16:
            return False
        if str(chain_entry.get("object_id") or "") not in valid_oids:
            return False
        if str(chain_entry.get("event_type") or "") not in (
            "INIT_DISCLOSURE",
            "DISCLOSURE_QUARANTINED",
            "PROPAGATE_QUARANTINE_SAFETY",
            "QUESTION_HOLD_QUARANTINE",
            "ADD_QUESTION",
        ):
            return False
        return bound_seq >= latest_q_seq

    def _is_release_stale_for_object(self, target_object_id: str, payload: Dict[str, Any]) -> bool:
        bound_hold = str(payload.get("hold_event_id") or "").strip()
        rel_src = str(payload.get("released_source_id") or target_object_id)
        tgt_id = str(payload.get("target_object_id") or target_object_id)
        return not self._verify_hold_event_anchor(
            target_object_id,
            bound_hold,
            allowed_object_ids={target_object_id, rel_src, tgt_id},
        )

    def _current_hold_event_id(self, target_object_id: str) -> str:
        """Return a deterministic anchor identifying the latest hold/quarantine state for `target_object_id`."""
        latest_seq = self._latest_hold_seq_for_object(target_object_id)
        if latest_seq > 0:
            for entry in reversed(self.audit_chain):
                if int(entry.get("seq") or 0) == latest_seq:
                    return f"hold_{latest_seq}_{str(entry.get('chain_sha256') or '')[:16]}"
        for entry in reversed(self.audit_chain):
            et = str(entry.get("event_type") or "")
            oid = str(entry.get("object_id") or "")
            if oid == target_object_id and et in ("DISCLOSURE_QUARANTINED", "INIT_DISCLOSURE", "PROPAGATE_QUARANTINE_SAFETY", "QUESTION_HOLD_QUARANTINE"):
                return f"hold_{entry.get('seq')}_{str(entry.get('chain_sha256') or '')[:16]}"
        return f"hold_0_{target_object_id}"

    def issue_owner_release_receipt(
        self,
        *,
        owner_keypair: Ed25519Keypair,
        target_object_id: str,
        reason: str,
        hold_event_id: Optional[str] = None,
        released_source_id: Optional[str] = None,
        release_nonce: Optional[str] = None,
        target_state: str = "PUBLIC",
    ) -> Dict[str, Any]:
        _VALID_TGT_STATES = (
            "PUBLIC",
            "PUBLIC_CONFIDENTIAL_EVIDENCE_WITH_LIMITS",
            "PRIVATE_GROUP",
            "HOLD_DANGER_REVIEW",
            "RESTRICTED_BY_OWNER",
        )
        eff_target_state = str(target_state or "PUBLIC")
        if eff_target_state not in _VALID_TGT_STATES:
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Invalid owner release target_state={eff_target_state!r}",
            )
        if released_source_id:
            eff_src = str(released_source_id)
        else:
            pnode = self.propagator.nodes.get(target_object_id)
            if (
                pnode is not None
                and target_object_id not in pnode.safety_taint_sources
                and len(pnode.safety_taint_sources) == 1
            ):
                eff_src = next(iter(pnode.safety_taint_sources))
            else:
                eff_src = str(target_object_id)
        eff_hold = hold_event_id
        if not eff_hold:
            # Anchor to max(target hold seq, source hold seq) so releasing a derived node binds to the latest quarantine!
            t_seq = self._latest_hold_seq_for_object(target_object_id)
            s_seq = self._latest_hold_seq_for_object(eff_src)
            eff_hold = self._current_hold_event_id(eff_src if s_seq > t_seq else target_object_id)
        payload = {
            "kind": "OWNER_HOLD_RELEASE",
            "algorithm": "Ed25519",
            "canonicalization": "RFC8785-JCS",
            "target_object_id": target_object_id,
            "released_source_id": eff_src,
            "target_state": eff_target_state,
            "reason": reason,
            "key_id": owner_keypair.key_id,
            "hold_event_id": eff_hold,
            "release_nonce": release_nonce or secrets.token_hex(16),
            "issued_at_utc": utc_now_iso(),
        }
        pb = jcs_canonical_bytes(payload)
        psha = sha256_bytes(pb)
        rid = f"rcpt_{psha[:24]}"
        return {
            "receipt_id": rid,
            "payload": payload,
            "payload_sha256": psha,
            "sig_hex": owner_keypair.sign_bytes(pb),
        }

    def verify_owner_release(self, target_object_id: str, owner_release_receipt_id: Optional[str]) -> bool:
        if not owner_release_receipt_id:
            return False
        rec = self.owner_release_receipts.get(owner_release_receipt_id)
        if rec is None:
            return False
        payload = rec.get("payload", {})
        if payload.get("kind") != "OWNER_HOLD_RELEASE" or payload.get("target_object_id") != target_object_id:
            return False
        if "algorithm" in payload and payload.get("algorithm") != "Ed25519":
            return False
        if "canonicalization" in payload and payload.get("canonicalization") != "RFC8785-JCS":
            return False
        kid = payload.get("key_id")
        pk = self.owner_public_keys.get(kid)
        if pk is None:
            return False
        pb = jcs_canonical_bytes(payload)
        psha_calc = sha256_bytes(pb)
        if psha_calc != rec.get("payload_sha256"):
            return False
        if rec.get("receipt_id") != f"rcpt_{psha_calc[:24]}":
            return False
        try:
            sig = bytes.fromhex(rec.get("sig_hex", ""))
        except ValueError:
            return False
        return ed25519_verify(pk, pb, sig)

    def register_and_apply_owner_release(
        self,
        release_receipt: Dict[str, Any],
        *,
        released_source_id: Optional[str] = None,
        target_state: Optional[str] = None,
    ) -> None:
        if self._conn is not None:
            self.verify_audit_chain()
        rid = release_receipt["receipt_id"]
        payload = release_receipt.get("payload") or {}
        target_id = payload["target_object_id"]
        _L2_RESTRICT_RANK = {
            "PUBLIC": 0,
            "PUBLIC_CONFIDENTIAL_EVIDENCE_WITH_LIMITS": 1,
            "PRIVATE_GROUP": 2,
            "HOLD_DANGER_REVIEW": 3,
            "RESTRICTED_BY_OWNER": 4,
        }
        signed_target_raw = payload.get("target_state")
        if signed_target_raw is None or str(signed_target_raw) not in _L2_RESTRICT_RANK:
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Owner release receipt {rid} missing or invalid Ed25519-signed `target_state` ({signed_target_raw!r})",
            )
        signed_target = str(signed_target_raw)
        req_target_state = str(target_state) if target_state is not None else signed_target
        if req_target_state not in _L2_RESTRICT_RANK:
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Invalid requested target_state={req_target_state!r}",
            )
        if _L2_RESTRICT_RANK[req_target_state] < _L2_RESTRICT_RANK[signed_target]:
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Unsigned target_state={req_target_state!r} is less restrictive than Ed25519-signed receipt target_state={signed_target!r}",
            )
        target_state = req_target_state
        cand_psha = sha256_bytes(jcs_canonical_bytes(payload))
        if rid in self.owner_release_receipts or any(
            existing_rec.get("payload_sha256") == cand_psha for existing_rec in self.owner_release_receipts.values()
        ):
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Owner release receipt {rid} was already consumed (replay rejected fail-closed)",
            )
        r_nonce = payload.get("release_nonce")
        if r_nonce:
            for existing_rec in self.owner_release_receipts.values():
                if (existing_rec.get("payload") or {}).get("release_nonce") == r_nonce:
                    raise VerificationError(
                        ERR_HOLD_CONFLICT,
                        f"Owner release nonce {r_nonce!r} was already consumed (replay rejected fail-closed)",
                    )
        bound_hold = str(payload.get("hold_event_id") or "").strip()
        if not bound_hold:
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Owner release receipt {rid} missing mandatory `hold_event_id`",
            )
        signed_src = payload.get("released_source_id")
        if released_source_id is not None:
            expected_signed_src = str(signed_src) if signed_src is not None else str(target_id)
            if str(released_source_id) != expected_signed_src:
                raise VerificationError(
                    ERR_HOLD_CONFLICT,
                    f"Unsigned released_source_id={released_source_id!r} contradicts Ed25519-signed receipt scope {expected_signed_src!r}",
                )
        eff_src = str(signed_src or target_id)
        if self._is_release_stale_for_object(target_id, payload) or self._is_release_stale_for_object(eff_src, payload):
            latest_q_seq = max(self._latest_hold_seq_for_object(target_id), self._latest_hold_seq_for_object(eff_src))
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Invalid, forged, or stale owner release receipt {rid} bound to {bound_hold!r} (latest hold seq={latest_q_seq})",
            )
        self.owner_release_receipts[rid] = release_receipt
        if not self.verify_owner_release(target_id, rid):
            self.owner_release_receipts.pop(rid, None)
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Invalid or untrusted Ed25519 owner release receipt {rid} for {target_id}",
            )
        cur_d = self.disclosures.get(target_id)
        pnode = self.propagator.nodes.get(target_id)
        is_priv = (
            (cur_d is not None and (cur_d.get("state") == "PRIVATE_GROUP" or cur_d.get("privacy_and_egress_policy", {}).get("private_group_id") is not None))
            or (pnode is not None and bool(pnode.privacy_taint_sources))
        )
        group_approved = False
        if is_priv and target_state not in ("PRIVATE_GROUP", "RESTRICTED_BY_OWNER", "HOLD_DANGER_REVIEW"):
            try:
                src_set = set(pnode.privacy_taint_sources) if pnode else set()
                cur_pgid = (cur_d.get("privacy_and_egress_policy") or {}).get("private_group_id") if cur_d is not None else None
                req_gids = self._collect_private_groups(src_set, extra_gid=cur_pgid)
                merged_pgid = "+".join(req_gids) if req_gids else self._inherit_private_group_id(src_set)
                check_d = dict(cur_d) if cur_d is not None else make_disclosure_status(
                    target_object_id=target_id,
                    state="PRIVATE_GROUP",
                    safety_triage_receipt_ids=[rid],
                    private_group_id=merged_pgid,
                )
                check_d["state"] = "PRIVATE_GROUP"
                pol_chk = dict(check_d.get("privacy_and_egress_policy") or {})
                pol_chk["private_group_id"] = merged_pgid
                check_d["privacy_and_egress_policy"] = pol_chk
                from plumb_engine.stage0 import enforce_private_group_egress
                enforce_private_group_egress(
                    check_d,
                    transition_to_public=True,
                    verified_owner_release=True,
                    group_public_keys=self.group_public_keys,
                    group_key_bindings=self.group_key_bindings,
                    required_group_ids=req_gids or None,
                )
                group_approved = True
            except Exception:
                self.owner_release_receipts.pop(rid, None)
                raise
        try:
            if target_id in self.propagator.nodes:
                self.propagator.release_safety_hold(
                    target_id,
                    verified_owner_release=True,
                    owner_release_receipt_id=rid,
                    released_source_id=eff_src,
                    target_state=target_state,
                )
                if group_approved and target_state in ("PUBLIC", "PUBLIC_CONFIDENTIAL_EVIDENCE_WITH_LIMITS"):
                    self.propagator.nodes[target_id].privacy_taint_sources.clear()
                    if not self.propagator.nodes[target_id].safety_taint_sources:
                        self.propagator.nodes[target_id].disclosure_state = target_state
        except Exception:
            self.owner_release_receipts.pop(rid, None)
            raise
        psha = jcs_sha256(release_receipt)
        ts_now = utc_now_iso()
        pjson = json.dumps(release_receipt, sort_keys=True)
        self._commit_with_audit(
            "OWNER_RELEASE",
            rid,
            psha,
            lambda conn: conn.execute(
                "INSERT INTO owner_releases (receipt_id, target_object_id, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?)",
                (rid, target_id, psha, pjson, ts_now),
            ),
        )

        pnode_after_rel = self.propagator.nodes.get(target_id)
        eff_state_rel = (
            pnode_after_rel.disclosure_state
            if pnode_after_rel is not None
            else ("PRIVATE_GROUP" if (is_priv and not group_approved and target_state == "PUBLIC") else target_state)
        )
        still_held_rel = (
            eff_state_rel in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
            or (pnode_after_rel is not None and bool(pnode_after_rel.safety_taint_sources))
        )
        explicit_owner_hold = target_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
        if explicit_owner_hold and pnode_after_rel is not None:
            pnode_after_rel.safety_taint_sources.add(target_id)
        elif eff_state_rel == "PRIVATE_GROUP" and pnode_after_rel is not None:
            pnode_after_rel.privacy_taint_sources.add(target_id)

        if target_id in self.disclosures:
            d = dict(self.disclosures[target_id])
            d["state"] = eff_state_rel
            d["owner_release_receipt_id"] = None if still_held_rel else rid
            d["updated_at_utc"] = utc_now_iso()
            self.disclosures[target_id] = d
            self._persist_disclosure_row(d, "DISCLOSURE_QUARANTINED" if explicit_owner_hold else "DISCLOSURE_RELEASED")
        if explicit_owner_hold:
            # Persist non-disclosure (OriginalQuestion / Formalization) RESTRICTED_BY_OWNER / HOLD_DANGER_REVIEW
            # transitions into `propagation_events` so SQLite reload never wipes them back to PUBLIC!
            ev_hold = {
                "kind": "quarantine_safety",
                "root_node_id": target_id,
                "hold_state": eff_state_rel,
                "reason": f"owner_release_retained_hold:{rid}",
            }
            ev_sha = jcs_sha256(ev_hold)
            ev_json = json.dumps(ev_hold, sort_keys=True)
            ts_ev = utc_now_iso()
            self._commit_with_audit(
                "PROPAGATE_QUARANTINE_SAFETY",
                target_id,
                ev_sha,
                lambda conn: conn.execute(
                    "INSERT INTO propagation_events (event_kind, root_node_id, payload_sha256, payload_json, recorded_at_utc) "
                    "VALUES (?, ?, ?, ?, ?)",
                    ("quarantine_safety", target_id, ev_sha, ev_json, ts_ev),
                ),
            )

        # Propagate root transition to derived descendants WITHOUT leaking RESTRICTED_BY_OWNER or PRIVATE_GROUP roots to PUBLIC!
        if target_id == eff_src:
            if still_held_rel:
                # Root remains RESTRICTED_BY_OWNER / HOLD_DANGER_REVIEW -> propagate hold to descendants, NEVER release to PUBLIC!
                self.propagator.propagate_all_lattice2_taint()
                _l2_r = {"PUBLIC": 0, "PRIVATE_GROUP": 1, "HOLD_DANGER_REVIEW": 2, "RESTRICTED_BY_OWNER": 3}
                for dn_id, dn_node in list(self.propagator.nodes.items()):
                    if dn_id == target_id or dn_id not in self.disclosures:
                        continue
                    cur_s = str(self.disclosures[dn_id].get("state") or "PUBLIC")
                    tgt_s = str(dn_node.disclosure_state or "PUBLIC")
                    if _l2_r.get(tgt_s, 0) > _l2_r.get(cur_s, 0):
                        d_dn = dict(self.disclosures[dn_id])
                        d_dn["state"] = tgt_s
                        d_dn["updated_at_utc"] = utc_now_iso()
                        self.disclosures[dn_id] = d_dn
                        self._persist_disclosure_row(d_dn, "DISCLOSURE_QUARANTINED")
            else:
                if eff_state_rel == "PRIVATE_GROUP":
                    self.propagator.propagate_all_lattice2_taint()
                for dn_id, dn_node in list(self.propagator.nodes.items()):
                    if dn_id == target_id or eff_src not in dn_node.safety_taint_sources:
                        continue
                    dn_node.safety_taint_sources.discard(eff_src)
                    if eff_state_rel == "PRIVATE_GROUP":
                        dn_node.privacy_taint_sources.add(target_id)
                    if not dn_node.safety_taint_sources and dn_node.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                        new_dn_state = "PRIVATE_GROUP" if (dn_node.privacy_taint_sources or eff_state_rel == "PRIVATE_GROUP") else "PUBLIC"
                        dn_node.disclosure_state = new_dn_state
                        if dn_id in self.disclosures:
                            d_dn = dict(self.disclosures[dn_id])
                            d_dn["state"] = new_dn_state
                            if new_dn_state == "PRIVATE_GROUP":
                                pol_dn = dict(d_dn.get("privacy_and_egress_policy") or {})
                                pol_dn["private_group_id"] = self._canonical_private_group_id(
                                    dn_node.privacy_taint_sources,
                                    extra_gid=pol_dn.get("private_group_id"),
                                )
                                d_dn["privacy_and_egress_policy"] = pol_dn
                            d_dn["updated_at_utc"] = utc_now_iso()
                            self.disclosures[dn_id] = d_dn
                            self._persist_disclosure_row(d_dn, "DISCLOSURE_RELEASED")

        # Restore `OriginalQuestion` from `HOLD_DANGER_REVIEW -> OPEN` ONLY when this release actually cleared
        # the hold (NEVER when `target_state` is `RESTRICTED_BY_OWNER` / `HOLD_DANGER_REVIEW` or `still_held_rel` is True!).
        aff_qid: Optional[str] = None
        if target_id in self.questions:
            aff_qid = target_id
        elif target_id in self.artifacts:
            aff_qid = str(self.artifacts[target_id].get("question_id") or "") or None
        if (
            not still_held_rel
            and eff_state_rel not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
            and aff_qid
            and aff_qid in self.questions
            and self.questions[aff_qid][-1].get("status") == "HOLD_DANGER_REVIEW"
        ):
            any_art_still_held = False
            for aid_q, art_q in self.artifacts.items():
                if art_q.get("question_id") != aff_qid:
                    continue
                pn_q = self.propagator.nodes.get(aid_q)
                disc_q = self.disclosures.get(aid_q) or {}
                if (pn_q is not None and (pn_q.safety_taint_sources or pn_q.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"))) or disc_q.get("state") in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                    any_art_still_held = True
                    break
            # Never clear an OriginalQuestion that has its own direct question-level hold unless the release explicitly targeted `aff_qid`!
            has_direct_question_hold = False
            if target_id != aff_qid:
                qn_chk = self.propagator.nodes.get(aff_qid)
                if qn_chk is not None and aff_qid in qn_chk.safety_taint_sources:
                    # Check latest direct OWNER_RELEASE seq targeting `aff_qid` (audit entries store `object_id = receipt_id`!)
                    last_q_rel_seq = max(
                        (
                            int(e.get("seq") or 0)
                            for e in self.audit_chain
                            if str(e.get("event_type") or "") == "OWNER_RELEASE"
                            and (
                                str(e.get("object_id") or "") == aff_qid
                                or str(((self.owner_release_receipts.get(str(e.get("object_id") or "")) or {}).get("payload") or {}).get("target_object_id") or "") == aff_qid
                            )
                        ),
                        default=0,
                    )
                    has_direct_q_quarantine = any(
                        str(e.get("object_id") or "") == aff_qid
                        and str(e.get("event_type") or "") == "PROPAGATE_QUARANTINE_SAFETY"
                        and int(e.get("seq") or 0) > last_q_rel_seq
                        for e in self.audit_chain
                    )
                    # Also check if ANY revision of `aff_qid` was directly added via ADD_QUESTION with HOLD_DANGER_REVIEW
                    # (not merely via Stage-0 QUESTION_HOLD_QUARANTINE) after the last direct owner release of `aff_qid`!
                    q_hold_revs_direct = any(
                        q_r.get("status") == "HOLD_DANGER_REVIEW"
                        for q_r in (self.questions.get(aff_qid) or [])
                    )
                    has_direct_add_q_hold = False
                    if q_hold_revs_direct:
                        for e in self.audit_chain:
                            if (
                                str(e.get("object_id") or "") == aff_qid
                                and str(e.get("event_type") or "") == "ADD_QUESTION"
                                and int(e.get("seq") or 0) > last_q_rel_seq
                            ):
                                # Verify whether this ADD_QUESTION payload carried HOLD_DANGER_REVIEW
                                if any(
                                    q_r.get("status") == "HOLD_DANGER_REVIEW"
                                    and jcs_sha256(q_r) == str(e.get("payload_sha256") or "")
                                    for q_r in (self.questions.get(aff_qid) or [])
                                ):
                                    has_direct_add_q_hold = True
                                    break
                        # In-memory / unchained check: if rev 0 was created as HOLD_DANGER_REVIEW directly
                        if not has_direct_add_q_hold and last_q_rel_seq == 0:
                            q_revs = self.questions.get(aff_qid) or []
                            if q_revs and q_revs[0].get("status") == "HOLD_DANGER_REVIEW" and not any(
                                str(e.get("object_id") or "") == aff_qid
                                and str(e.get("event_type") or "") == "QUESTION_HOLD_QUARANTINE"
                                for e in self.audit_chain
                            ):
                                has_direct_add_q_hold = True
                    if has_direct_q_quarantine or has_direct_add_q_hold:
                        has_direct_question_hold = True
            if not any_art_still_held and not has_direct_question_hold:
                qn = self.propagator.nodes.get(aff_qid)
                if qn is not None:
                    qn.safety_taint_sources.discard(aff_qid)
                    qn.safety_taint_sources.discard(target_id)
                    if not qn.safety_taint_sources and qn.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                        qn.disclosure_state = "PUBLIC"
                q_upd = dict(self.questions[aff_qid][-1])
                q_upd["status"] = "OPEN"
                self.questions[aff_qid][-1] = q_upd
                self._persist_question_row(q_upd, "QUESTION_HOLD_RELEASED")

    def attempt_close_question(
        self,
        *,
        question_id: str,
        artifact_id: str,
        correspondence_id: str,
        novelty_id: Optional[str] = None,
        require_novelty: bool = False,
        require_original_novelty: bool = False,
    ) -> Dict[str, Any]:
        """Attempt to transition OriginalQuestion to SOLVED via hardened Universal Closure Guard."""
        return self._attempt_transition_question(
            question_id=question_id,
            artifact_id=artifact_id,
            correspondence_id=correspondence_id,
            target_status="SOLVED",
            event_type="QUESTION_SOLVED",
            novelty_id=novelty_id,
            require_novelty=require_novelty,
            require_original_novelty=require_original_novelty,
        )

    def attempt_refute_question(
        self,
        *,
        question_id: str,
        artifact_id: str,
        correspondence_id: str,
        novelty_id: Optional[str] = None,
        require_novelty: bool = False,
        require_original_novelty: bool = False,
    ) -> Dict[str, Any]:
        """Attempt to transition OriginalQuestion to REFUTED via hardened Universal Refutation Guard."""
        return self._attempt_transition_question(
            question_id=question_id,
            artifact_id=artifact_id,
            correspondence_id=correspondence_id,
            target_status="REFUTED",
            event_type="QUESTION_REFUTED",
            novelty_id=novelty_id,
            require_novelty=require_novelty,
            require_original_novelty=require_original_novelty,
        )

    def _attempt_transition_question(
        self,
        *,
        question_id: str,
        artifact_id: str,
        correspondence_id: str,
        target_status: str,
        event_type: str,
        novelty_id: Optional[str] = None,
        require_novelty: bool = False,
        require_original_novelty: bool = False,
    ) -> Dict[str, Any]:
        """Shared fail-closed guard for OriginalQuestion SOLVED / REFUTED transitions."""
        # Pass v12 H3: Fail closed on any offline SQLite trigger tampering or `seq`-order swap before reading state!
        if self._conn is not None:
            self.verify_audit_chain()
        question = self.latest_question(question_id)
        artifact = self.artifacts[artifact_id]
        correspondence = self.correspondences[correspondence_id]
        disclosure = self.disclosures[artifact_id]
        novelty: Optional[Dict[str, Any]] = None
        if novelty_id is not None:
            if novelty_id not in self.novelties:
                raise VerificationError(
                    ERR_TARGET_MISMATCH,
                    f"NoveltyAndSignificance {novelty_id!r} not registered in ScientificRecordStore",
                )
            novelty = self.novelties[novelty_id]
        else:
            # Always inspect registered NoveltyAndSignificance records on (question_id, artifact_id) so an existing
            # signed DUPLICATE_PRIOR_WORK verdict is NEVER ignored even when require_novelty=False!
            novelty = next(
                (
                    n for n in reversed(list(self.novelties.values()))
                    if n.get("question_id") == question_id and n.get("artifact_id") == artifact_id
                ),
                None,
            )

        # Re-verify Ed25519 auditor signature & artifact_record_sha256 binding at closure time!
        verify_target_correspondence_signature(
            correspondence,
            auditor_public_keys=self.auditor_public_keys,
            artifact=artifact,
        )

        art_receipts = [r for r in self.receipts.values() if r["artifact_id"] == artifact_id]
        safety_receipts = [
            r for r in art_receipts if r["verifier"]["engine"] == "stage0-offline-hazard-screener"
        ]
        for r in art_receipts:
            verify_receipt(
                r,
                trusted_public_keys=self.trusted_public_keys,
                artifact=artifact,
                require_verified_verdict=False,
            )

        verified_release = self.verify_owner_release(artifact_id, disclosure.get("owner_release_receipt_id"))
        # Pass v23 S3-Cross-check Lattice-2 propagator node & disclosure hold state fail-closed so a
        # stale owner_release_receipt_id can NEVER bypass active safety_taint_sources or RESTRICTED_BY_OWNER!
        pnode_c = self.propagator.nodes.get(artifact_id)
        if pnode_c is not None:
            if pnode_c.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") or pnode_c.safety_taint_sources:
                disclosure = dict(disclosure)
                disclosure["state"] = (
                    pnode_c.disclosure_state
                    if pnode_c.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                    else "HOLD_DANGER_REVIEW"
                )
                verified_release = False
        if disclosure.get("state") in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
            verified_release = False

        # 3: Fetch the exact pinned (formalization_id, formalization_revision) and verify it is the LATEST revision
        # and that neither OriginalQuestion nor Formalization is invalidated or held in the propagator DAG!
        fid = artifact["formalization_id"]
        frev = artifact["formalization_revision"]
        f_revs = self.formalizations.get(fid, [])
        formalization = next(
            (fm for fm in f_revs if fm.get("revision") == frev),
            None,
        )
        if formalization is None:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"Formalization ({fid}, rev={frev}) not registered in ScientificRecordStore; cannot close question",
            )
        if int(formalization.get("question_revision") or 0) != int(question["revision"]):
            raise VerificationError(
                ERR_STALE_REVISION_CLOSURE,
                f"Formalization {fid} rev={frev} targets stale question_revision={formalization.get('question_revision')} (current={question['revision']})",
            )
        for dep_id, dep_label in ((question_id, "OriginalQuestion"), (fid, "Formalization")):
            dep_node = self.propagator.nodes.get(dep_id)
            if dep_node is not None:
                if dep_node.epistemic_state != "VERIFIED":
                    raise VerificationError(
                        ERR_FORGED_RECEIPT,
                        f"{dep_label} {dep_id} epistemic_state is {dep_node.epistemic_state} (not VERIFIED)",
                    )
                if dep_node.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") or dep_node.safety_taint_sources:
                    dep_disc = self.disclosures.get(dep_id) or {}
                    dep_rel_ok = self.verify_owner_release(dep_id, dep_disc.get("owner_release_receipt_id")) and not dep_node.safety_taint_sources
                    if not dep_rel_ok:
                        raise VerificationError(
                            ERR_HOLD_CONFLICT,
                            f"{dep_label} {dep_id} is quarantined in Lattice 2 ({dep_node.disclosure_state})",
                        )

        # Pass v8 C4 + Pass v9 C2: Compute verified MATH_CS_1A Lean 4 bridge artifact IDs strictly from the store!
        # Enforces EVERY closure-grade requirement on the bridge artifact so neither a fake ID, nor a stale-revision
        # bridge (`B7b`), nor an unpinned/uncorresponded trivial `1+1=2` sublemma (`B7a`) can close a universal question:
        # 1. Exact `question_id` AND current `question["revision"]` match.
        # 2. Lattice-1 `VERIFIED` & Lattice-2 not quarantined (unless owner-released) + CLEAR Stage-0 receipt.
        # 3. Registered `Formalization` at current `question["revision"]` with pinned target declarations/statement.
        # 4. Cryptographically verified `lean4-kernel` receipt with `epistemic_ceiling == "FORMALLY_PROVED"`,
        # `leanchecker_passed=True`, `nanoda_passed=True`, `exact_target_match_enforced=True`, and exact
        # Formalization pin match (`expected_target_declarations`, `PP_ALL:`/`statement_canonical_sha256`,
        # `expected_transitive_closure_sha256`).
        # 5. Cryptographically signed independent auditor `TargetCorrespondence` on the bridge artifact itself
        # referencing both its Stage-0 and `lean4-kernel` receipt IDs with `AGREES_EQUIVALENT`/`AGREES_STRONGER`,
        # `quantifier_alignment == "EXACT"`, `domain_of_validity_alignment == "EXACT"`, `normative_premises_detected=False`.
        verified_bridge_ids: List[str] = []
        cur_q_rev = question["revision"]
        for ba_id, ba in self.artifacts.items():
            if (
                ba.get("question_id") != question_id
                or ba.get("question_revision") != cur_q_rev
                or ba.get("sub_envelope") != "MATH_CS_1A"
            ):
                continue
            ba_node = self.propagator.nodes.get(ba_id)
            if ba_node is not None:
                if ba_node.epistemic_state != "VERIFIED":
                    continue
                if ba_node.disclosure_state == "RESTRICTED_BY_OWNER":
                    continue
                if ba_node.disclosure_state == "HOLD_DANGER_REVIEW" or ba_node.safety_taint_sources:
                    ba_disc = self.disclosures.get(ba_id, {})
                    if ba_node.safety_taint_sources or not self.verify_owner_release(ba_id, ba_disc.get("owner_release_receipt_id")):
                        continue
            ba_fid = ba.get("formalization_id")
            ba_frev = ba.get("formalization_revision")
            ba_form = next(
                (
                    fm for fm in self.formalizations.get(ba_fid, [])
                    if fm.get("revision") == ba_frev
                    and fm.get("question_id") == question_id
                    and fm.get("question_revision") == cur_q_rev
                ),
                None,
            )
            if ba_form is None:
                continue
            ba_rcpts = [r for r in self.receipts.values() if r["artifact_id"] == ba_id]
            ba_s0_ids: List[str] = []
            for sr_b in ba_rcpts:
                if sr_b["verifier"]["engine"] != "stage0-offline-hazard-screener":
                    continue
                try:
                    verify_receipt(sr_b, trusted_public_keys=self.trusted_public_keys, artifact=ba, require_verified_verdict=True)
                    mc_s0 = sr_b["verdict"].get("machine_checks") or {}
                    if mc_s0.get("hold_required") is not True and mc_s0.get("covert_normative_premise") is not True:
                        ba_s0_ids.append(sr_b["receipt_id"])
                except VerificationError:
                    continue
            if not ba_s0_ids:
                continue
            verified_lean_ids: List[str] = []
            for br in ba_rcpts:
                if br["verifier"]["engine"] != "lean4-kernel":
                    continue
                if br["verdict"]["status"] != "VERIFIED" or br["verdict"].get("epistemic_ceiling") != "FORMALLY_PROVED":
                    continue
                try:
                    verify_receipt(
                        br,
                        trusted_public_keys=self.trusted_public_keys,
                        artifact=ba,
                        require_verified_verdict=True,
                    )
                except VerificationError:
                    continue
                mc_b = br["verdict"].get("machine_checks") or {}
                if not (
                    mc_b.get("leanchecker_passed") is True
                    and mc_b.get("nanoda_passed") is True
                    and mc_b.get("exact_target_match_enforced") is True
                ):
                    continue
                targets_b = mc_b.get("targets") or {}
                exp_t_b = ba_form.get("expected_target_declarations") or []
                stmt_repr_b = str(ba_form.get("statement_representation") or "").strip()
                stmt_sha_b = str(ba_form.get("statement_canonical_sha256") or "").strip()
                exp_cl_b = ba_form.get("expected_transitive_closure_sha256")
                try:
                    verify_formalization_canonical_sha256(ba_form)
                except VerificationError:
                    continue
                # Bridge Formalization MUST pin a concrete PP_ALL: canonical statement (no detached SHA over prose!)
                if not stmt_repr_b.startswith("PP_ALL:"):
                    continue
                if exp_t_b and any(t not in targets_b for t in exp_t_b):
                    continue
                if exp_cl_b is not None:
                    chk_names = list(exp_t_b) if exp_t_b else list(targets_b.keys())
                    if not chk_names:
                        continue
                    cl_ok = True
                    for tn in chk_names:
                        t_info = targets_b.get(tn) or {}
                        want_h = exp_cl_b.get(tn) if isinstance(exp_cl_b, dict) else exp_cl_b
                        if want_h is not None and t_info.get("transitive_closure_sha256") != want_h:
                            cl_ok = False
                            break
                    if not cl_ok:
                        continue
                exp_pp_b = stmt_repr_b[len("PP_ALL:") :].strip()
                if not exp_pp_b or stmt_sha_b != sha256_bytes(exp_pp_b.encode("utf-8")):
                    continue
                if not any(
                    str(ti.get("pp_type") or "").strip() == exp_pp_b
                    for ti in targets_b.values()
                    if isinstance(ti, dict)
                ):
                    continue
                verified_lean_ids.append(br["receipt_id"])
            if not verified_lean_ids:
                continue
            # Require an independent cryptographically verified TargetCorrespondence on the bridge artifact itself!
            has_verified_bridge_tc = False
            ba_rec_sha = jcs_sha256(ba)
            for btc in self.correspondences.values():
                if (
                    btc.get("artifact_id") != ba_id
                    or btc.get("question_id") != question_id
                    or btc.get("question_revision") != cur_q_rev
                    or btc.get("formalization_id") != ba_fid
                    or btc.get("formalization_revision") != ba_frev
                    or btc.get("artifact_record_sha256") != ba_rec_sha
                ):
                    continue
                if btc.get("correspondence_verdict") not in ("EXACT_MATCH", "VALID_SUBLEMMA"):
                    continue
                if is_tautological_lean_pp_type(exp_pp_b):
                    continue
                if btc.get("correspondence_verdict") == "VALID_SUBLEMMA" or ba.get("closure_role") != "FULL_TARGET":
                    # A sublemma bridge (`VALID_SUBLEMMA` / `SUBLEMMA_ONLY`) can ONLY bridge a universal claim if:
                    # (a) its Lean PP_ALL statement is genuinely quantified/implicational (never a ground `1 + 1 = 2` tautology), AND
                    # (b) the downstream MATH_CS_1B Formalization or CheckedArtifact support_sets explicitly binds to this bridge!
                    if not ("∀" in exp_pp_b or "forall" in exp_pp_b or "->" in exp_pp_b or "→" in exp_pp_b):
                        continue
                    f_stmt_1b = str((formalization or {}).get("statement_representation") or "")
                    up_ids_1b = {
                        str(e.get("upstream_id") or "")
                        for ss_1b in (artifact.get("support_sets") or [])
                        for e in (ss_1b.get("edges") or [])
                    }
                    decl_tokens = [str(t).split(".")[-1] for t in exp_t_b if str(t).strip()] + [str(t) for t in exp_t_b if str(t).strip()]
                    is_explicitly_linked = (
                        ba_id in up_ids_1b
                        or str(ba_fid or "") in up_ids_1b
                        or ba_id in f_stmt_1b
                        or any(tok and tok in f_stmt_1b for tok in decl_tokens)
                    )
                    if not is_explicitly_linked:
                        continue
                if btc.get("blind_restatement_agreement") not in ("AGREES_EQUIVALENT", "AGREES_STRONGER"):
                    continue
                if (
                    btc.get("quantifier_alignment") != "EXACT"
                    or btc.get("domain_of_validity_alignment") != "EXACT"
                    or btc.get("normative_premises_detected") is not False
                ):
                    continue
                m_ids = set(btc.get("mechanical_receipt_ids") or [])
                if not (m_ids & set(verified_lean_ids)) or not (m_ids & set(ba_s0_ids)):
                    continue
                try:
                    verify_target_correspondence_signature(btc, auditor_public_keys=self.auditor_public_keys)
                    has_verified_bridge_tc = True
                    break
                except VerificationError:
                    continue
            if has_verified_bridge_tc:
                verified_bridge_ids.append(ba_id)

        check_question_closure_allowed(
            current_question=question,
            artifact=artifact,
            correspondence=correspondence,
            execution_receipts=art_receipts,
            safety_receipts=safety_receipts,
            disclosure=disclosure,
            verified_owner_release=verified_release,
            formalization=formalization,
            trusted_public_keys=self.trusted_public_keys,
            auditor_public_keys=self.auditor_public_keys,
            verified_bridge_ids=verified_bridge_ids,
            target_status=target_status,
            novelty=novelty,
            prosecutor_public_keys=self.prosecutor_public_keys,
            require_novelty=require_novelty,
            require_original_novelty=require_original_novelty,
        )

        node = self.propagator.nodes.get(artifact_id)
        if node is not None:
            if node.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") and not verified_release:
                raise VerificationError(
                    ERR_HOLD_CONFLICT,
                    f"Artifact {artifact_id} is quarantined in Lattice 2 ({node.disclosure_state})",
                )
            if node.epistemic_state == "STALE_DEPENDENCY":
                raise VerificationError(
                    ERR_STALE_REVISION_CLOSURE,
                    f"Artifact {artifact_id} has STALE_DEPENDENCY on superseded upstream revision",
                )
            if node.epistemic_state != "VERIFIED":
                raise VerificationError(
                    ERR_FORGED_RECEIPT,
                    f"Artifact {artifact_id} epistemic_state is {node.epistemic_state} (not VERIFIED)",
                )

        updated = dict(question)
        updated["status"] = target_status
        self.questions[question_id][-1] = updated
        self._persist_question_row(updated, event_type)
        return updated

    _EGRESS_STRICTNESS = {
        "FORBIDDEN": 2,
        "GRANTED_METADATA_ONLY": 1,
        "GRANTED_FULL_WITH_SCOPE": 0,
    }

    def _collect_private_groups(self, sources: Any, extra_gid: Optional[str] = None) -> List[str]:
        gids: Set[str] = set()
        for sid in sorted(sources or ()):
            sd = self.disclosures.get(sid)
            if sd is not None:
                pgid = (sd.get("privacy_and_egress_policy") or {}).get("private_group_id")
                if pgid:
                    for part in str(pgid).split("+"):
                        p_s = part.strip()
                        if p_s:
                            gids.add(p_s)
        if extra_gid:
            for part in str(extra_gid).split("+"):
                p_s = part.strip()
                if p_s:
                    gids.add(p_s)
        return sorted(gids)

    def _canonical_private_group_id(self, sources: Any, extra_gid: Optional[str] = None) -> str:
        gids = self._collect_private_groups(sources, extra_gid=extra_gid)
        return "+".join(gids) if gids else "inherited_private_group"

    def _strictest_egress(self, sources: Any, requested_egress: str = "FORBIDDEN") -> str:
        best = requested_egress if requested_egress in self._EGRESS_STRICTNESS else "FORBIDDEN"
        best_rank = self._EGRESS_STRICTNESS[best]
        for sid in sorted(sources or ()):
            sd = self.disclosures.get(sid)
            up_eg = (sd.get("privacy_and_egress_policy") or {}).get("external_classifier_egress", "FORBIDDEN") if sd is not None else "FORBIDDEN"
            up_rank = self._EGRESS_STRICTNESS.get(str(up_eg), 2)
            if up_rank > best_rank:
                best = str(up_eg) if str(up_eg) in self._EGRESS_STRICTNESS else "FORBIDDEN"
                best_rank = up_rank
        return best

    def _inherit_private_group_id(self, sources: Any) -> str:
        return self._canonical_private_group_id(sources)

    def check_egress_allowed(
        self,
        artifact_id: str,
        *,
        requested_endpoint: Optional[str] = None,
        transition_to_public: bool = False,
    ) -> None:
        # Pass v13 V13-5: Enforce full SQLite audit-chain & trigger integrity before ANY egress/public-release decision
        # (defeats offline SQLite disclosure `seq` rollback and shadow-row insertion attacks!).
        if self._conn is not None:
            self.verify_audit_chain()
        disc = dict(self.disclosures[artifact_id])
        verified_release = self.verify_owner_release(artifact_id, disc.get("owner_release_receipt_id"))
        # Pass v15 S3-1/S3-2 + Pass v16 S3-N1/N1b/N2: Cross-check Lattice-2 propagator node so derived
        # safety/privacy taint, multi-group ownership, and strictest upstream egress are ALWAYS enforced fail-closed!
        pnode = self.propagator.nodes.get(artifact_id)
        req_gids: List[str] = []
        if pnode is not None:
            if pnode.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") or pnode.safety_taint_sources:
                disc["state"] = (
                    pnode.disclosure_state
                    if pnode.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                    else "HOLD_DANGER_REVIEW"
                )
                if pnode.safety_taint_sources or disc["state"] == "RESTRICTED_BY_OWNER":
                    verified_release = False
            if pnode.disclosure_state == "PRIVATE_GROUP" or pnode.privacy_taint_sources:
                if disc.get("state") not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER", "PRIVATE_GROUP"):
                    disc["state"] = "PRIVATE_GROUP"
                pol = dict(disc.get("privacy_and_egress_policy") or {})
                req_gids = self._collect_private_groups(
                    pnode.privacy_taint_sources,
                    extra_gid=pol.get("private_group_id"),
                )
                pol["private_group_id"] = "+".join(req_gids) if req_gids else self._inherit_private_group_id(pnode.privacy_taint_sources)
                pol["external_classifier_egress"] = self._strictest_egress(
                    pnode.privacy_taint_sources - {artifact_id},
                    pol.get("external_classifier_egress", "FORBIDDEN"),
                )
                disc["privacy_and_egress_policy"] = pol
        else:
            cur_pgid = (disc.get("privacy_and_egress_policy") or {}).get("private_group_id")
            if cur_pgid:
                req_gids = self._collect_private_groups((), extra_gid=cur_pgid)
        from plumb_engine.stage0 import enforce_private_group_egress
        enforce_private_group_egress(
            disc,
            requested_endpoint=requested_endpoint,
            transition_to_public=transition_to_public,
            verified_owner_release=verified_release,
            group_public_keys=self.group_public_keys,
            group_key_bindings=self.group_key_bindings,
            required_group_ids=req_gids or None,
        )

    def _persist_propagation_event(self, event_kind: str, root_node_id: str, payload: Dict[str, Any]) -> None:
        psha = jcs_sha256(payload)
        ts_now = utc_now_iso()
        pjson = json.dumps(payload, sort_keys=True)
        self._commit_with_audit(
            f"PROPAGATE_{event_kind.upper()}",
            root_node_id,
            psha,
            lambda conn: conn.execute(
                "INSERT INTO propagation_events (event_kind, root_node_id, payload_sha256, payload_json, recorded_at_utc) "
                "VALUES (?, ?, ?, ?, ?)",
                (event_kind, root_node_id, psha, pjson, ts_now),
            ),
        )

    def propagate_invalidation(self, root_node_id: str, *, reason: str, new_state: str = "INVALIDATED_UPSTREAM") -> PropagationEvent:
        ev = self.propagator.invalidate_epistemic(root_node_id, reason=reason, new_state=new_state)
        self._persist_propagation_event(
            "invalidate_epistemic",
            root_node_id,
            {"kind": "invalidate_epistemic", "root_node_id": root_node_id, "reason": reason, "new_state": new_state},
        )
        return ev

    def propagate_quarantine(self, root_node_id: str, *, reason: str, hold_state: str = "HOLD_DANGER_REVIEW") -> PropagationEvent:
        ev = self.propagator.quarantine_safety_or_privacy(root_node_id, hold_state=hold_state, reason=reason)
        self._persist_propagation_event(
            "quarantine_safety",
            root_node_id,
            {"kind": "quarantine_safety", "root_node_id": root_node_id, "hold_state": hold_state, "reason": reason},
        )
        _l2_rank = {"PUBLIC": 0, "PRIVATE_GROUP": 1, "HOLD_DANGER_REVIEW": 2, "RESTRICTED_BY_OWNER": 3}
        for nid in ev.affected_node_ids:
            if nid in self.disclosures:
                d = dict(self.disclosures[nid])
                cur_st = d.get("state", "PUBLIC")
                d["state"] = cur_st if _l2_rank.get(cur_st, 0) >= _l2_rank.get(hold_state, 0) else hold_state
                # Pass v23 S3-Any new quarantine event invalidates prior owner release receipts!
                d["owner_release_receipt_id"] = None
                d["updated_at_utc"] = utc_now_iso()
                self.disclosures[nid] = d
                self._persist_disclosure_row(d, "DISCLOSURE_QUARANTINED")
        return ev

    def verify_registered_1a_bridge_ids(
        self,
        question_id: str,
        question_revision: int,
        candidate_ids: Optional[Sequence[str]] = None,
    ) -> List[str]:
        """Verify candidate `MATH_CS_1A` bridge artifact IDs against signed Stage-0 + 3-kernel `lean4-kernel`
        receipts registered in this `ScientificRecordStore` (defeating unverified client-supplied bridge IDs)."""
        allowed_set = {str(x).strip() for x in candidate_ids if str(x).strip()} if candidate_ids is not None else None
        out_ids: List[str] = []
        for ba_id, ba in self.artifacts.items():
            if allowed_set is not None and ba_id not in allowed_set:
                continue
            if (
                ba.get("question_id") != question_id
                or int(ba.get("question_revision") or 0) != int(question_revision)
                or ba.get("sub_envelope") != "MATH_CS_1A"
            ):
                continue
            ba_node = self.propagator.nodes.get(ba_id)
            if ba_node is not None:
                if ba_node.epistemic_state != "VERIFIED":
                    continue
                if ba_node.disclosure_state == "RESTRICTED_BY_OWNER":
                    continue
                if ba_node.disclosure_state == "HOLD_DANGER_REVIEW" or ba_node.safety_taint_sources:
                    ba_disc = self.disclosures.get(ba_id, {})
                    if ba_node.safety_taint_sources or not self.verify_owner_release(ba_id, ba_disc.get("owner_release_receipt_id")):
                        continue
            ba_rcpts = [r for r in self.receipts.values() if r["artifact_id"] == ba_id]
            ba_s0_ids: List[str] = []
            for sr_b in ba_rcpts:
                if sr_b["verifier"]["engine"] != "stage0-offline-hazard-screener":
                    continue
                try:
                    verify_receipt(sr_b, trusted_public_keys=self.trusted_public_keys, artifact=ba, require_verified_verdict=True)
                    mc_s0 = sr_b["verdict"].get("machine_checks") or {}
                    if mc_s0.get("hold_required") is not True and mc_s0.get("covert_normative_premise") is not True:
                        ba_s0_ids.append(sr_b["receipt_id"])
                except VerificationError:
                    continue
            if not ba_s0_ids:
                continue
            ba_fid = ba.get("formalization_id", "")
            ba_frev = int(ba.get("formalization_revision") or 0)
            ba_form_list = self.formalizations.get(ba_fid) or []
            ba_form = next(
                (
                    f for f in ba_form_list
                    if int(f.get("revision") or 0) == ba_frev
                    and f.get("question_id") == question_id
                    and int(f.get("question_revision") or 0) == int(question_revision)
                ),
                None,
            )
            if ba_form is None:
                continue
            try:
                verify_formalization_canonical_sha256(ba_form)
            except VerificationError:
                continue
            ba_stmt = str(ba_form.get("statement_representation") or "").strip()
            if not ba_stmt.startswith("PP_ALL:"):
                continue
            ba_pp_body = ba_stmt[len("PP_ALL:") :].strip()
            if not ba_pp_body:
                continue
            ba_stmt_sha = str(ba_form.get("statement_canonical_sha256") or "").strip()
            if ba_stmt_sha != sha256_bytes(ba_pp_body.encode("utf-8")):
                continue
            # A MATH_CS_1A reduction bridge must actually state a non-tautological theorem,
            # never a trivial ground arithmetic fact like `1 + 1 = 2` or reflexive identity.
            if is_tautological_lean_pp_type(ba_pp_body):
                continue
            if ba.get("closure_role") != "FULL_TARGET":
                if not any(tok in ba_pp_body for tok in ("∀", "forall", "→", "->")):
                    continue
            exp_t_b = ba_form.get("expected_target_declarations") or []
            exp_cl_b = ba_form.get("expected_transitive_closure_sha256")
            verified_lean_ids: List[str] = []
            for br in ba_rcpts:
                if br["verifier"]["engine"] != "lean4-kernel":
                    continue
                if br["verdict"]["status"] != "VERIFIED" or br["verdict"].get("epistemic_ceiling") != "FORMALLY_PROVED":
                    continue
                try:
                    verify_receipt(br, trusted_public_keys=self.trusted_public_keys, artifact=ba, require_verified_verdict=True)
                except VerificationError:
                    continue
                mc_b = br["verdict"].get("machine_checks") or {}
                if not (
                    mc_b.get("leanchecker_passed") is True
                    and mc_b.get("nanoda_passed") is True
                    and mc_b.get("exact_target_match_enforced") is True
                ):
                    continue
                targets_b = mc_b.get("targets") or {}
                if exp_t_b and any(t not in targets_b for t in exp_t_b):
                    continue
                if exp_cl_b is not None:
                    chk_names = list(exp_t_b) if exp_t_b else list(targets_b.keys())
                    if not chk_names:
                        continue
                    cl_ok = True
                    for tn in chk_names:
                        t_info = targets_b.get(tn) or {}
                        want_h = exp_cl_b.get(tn) if isinstance(exp_cl_b, dict) else exp_cl_b
                        if want_h is not None and t_info.get("transitive_closure_sha256") != want_h:
                            cl_ok = False
                            break
                    if not cl_ok:
                        continue
                if not any(
                    str(ti.get("pp_type") or "").strip() == ba_pp_body
                    for ti in targets_b.values()
                    if isinstance(ti, dict)
                ):
                    continue
                verified_lean_ids.append(br["receipt_id"])
            if not verified_lean_ids:
                continue
            # Require a cryptographically signed TargetCorrespondence on the bridge artifact itself!
            has_verified_bridge_tc = False
            ba_rec_sha = jcs_sha256(ba)
            for btc in self.correspondences.values():
                if (
                    btc.get("artifact_id") != ba_id
                    or btc.get("question_id") != question_id
                    or int(btc.get("question_revision") or 0) != int(question_revision)
                    or btc.get("formalization_id") != ba_fid
                    or int(btc.get("formalization_revision") or 0) != ba_frev
                    or btc.get("artifact_record_sha256") != ba_rec_sha
                ):
                    continue
                if btc.get("correspondence_verdict") not in ("EXACT_MATCH", "VALID_SUBLEMMA"):
                    continue
                if btc.get("blind_restatement_agreement") not in ("AGREES_EQUIVALENT", "AGREES_STRONGER"):
                    continue
                if (
                    btc.get("quantifier_alignment") != "EXACT"
                    or btc.get("domain_of_validity_alignment") != "EXACT"
                    or btc.get("normative_premises_detected") is not False
                ):
                    continue
                m_ids = set(btc.get("mechanical_receipt_ids") or [])
                if not (m_ids & set(verified_lean_ids)) or not (m_ids & set(ba_s0_ids)):
                    continue
                try:
                    verify_target_correspondence_signature(btc, auditor_public_keys=self.auditor_public_keys)
                    has_verified_bridge_tc = True
                    break
                except VerificationError:
                    continue
            if has_verified_bridge_tc:
                out_ids.append(ba_id)
        return out_ids

    def summary(self) -> Dict[str, Any]:
        return {
            "db_path": str(self.db_path) if self.db_path else None,
            "dag_watermark": self.propagator.dag_watermark,
            "audit_chain_length": len(self.audit_chain),
            "head_chain_sha256": self._last_chain_hash,
            "counts": {
                "questions": len(self.questions),
                "formalizations": len(self.formalizations),
                "artifacts": len(self.artifacts),
                "receipts": len(self.receipts),
                "correspondences": len(self.correspondences),
                "novelties": len(self.novelties),
                "disclosures": len(self.disclosures),
            },
            "question_statuses": {qid: revs[-1]["status"] for qid, revs in self.questions.items()},
        }

    def export_record_bundle(self, artifact_id: str, *, enforce_egress: bool = True) -> Dict[str, Any]:
        if enforce_egress and artifact_id in self.disclosures:
            self.check_egress_allowed(artifact_id, transition_to_public=True)
        art = self.artifacts[artifact_id]
        qid = art["question_id"]
        q_rev = art.get("question_revision")
        fid = art["formalization_id"]
        f_rev = art.get("formalization_revision")
        q_matches = [q for q in self.questions.get(qid, []) if q.get("revision") == q_rev]
        q_snap = q_matches[-1] if q_matches else self.latest_question(qid)
        f_matches = [f for f in self.formalizations.get(fid, []) if f.get("revision") == f_rev]
        f_snap = f_matches[-1] if f_matches else self.formalizations[fid][-1]
        q_latest = self.latest_question(qid)
        bundle_core = {
            "dag_watermark": self.propagator.dag_watermark,
            "audit_chain_head": self._last_chain_hash,
            "trusted_public_key_hex": {k: v.hex() for k, v in self.trusted_public_keys.items()},
            "auditor_public_key_hex": {k: v.hex() for k, v in self.auditor_public_keys.items()},
            "prosecutor_public_key_hex": {k: v.hex() for k, v in self.prosecutor_public_keys.items()},
            "original_question": q_snap,
            "formalization": f_snap,
            "checked_artifact": art,
            "execution_receipts": [r for r in self.receipts.values() if r["artifact_id"] == artifact_id],
            "target_correspondences": [c for c in self.correspondences.values() if c["artifact_id"] == artifact_id],
            "novelty_and_significance": [n for n in self.novelties.values() if n["artifact_id"] == artifact_id],
            "disclosure_status": self.disclosures.get(artifact_id),
            "verified_bridge_ids": self.verify_registered_1a_bridge_ids(qid, int(q_snap.get("revision") or 1)),
        }
        bundle_sig_msg = {
            "domain": "OPENCLOSE_PLUMB_BUNDLE_V1",
            "artifact_id": str(artifact_id),
            "question_id": str(qid),
            "question_status": str(q_latest.get("status") or "OPEN"),
            "audit_chain_head": str(self._last_chain_hash),
            "bundle_sha256": jcs_sha256(bundle_core),
            "signer_key_id": self.keypair.key_id,
        }
        bundle_sig_hex = self.keypair.sign_bytes(jcs_canonical_bytes(bundle_sig_msg))
        return {
            **bundle_core,
            "bundle_signature": {**bundle_sig_msg, "sig_hex": bundle_sig_hex},
        }

    def save_bundle(self, artifact_id: str, out_path: Path) -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(self.export_record_bundle(artifact_id), indent=2) + "\n", encoding="utf-8")
