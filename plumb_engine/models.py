"""Builders, validators, and closure rules for Plumb's 7 authoritative scientific objects.

Constructs and schema-validates `OriginalQuestion`, `Formalization`, `CheckedArtifact`, `TargetCorrespondence`, `NoveltyAndSignificance`, and `DisclosureStatus`, enforcing that a narrower sublemma or self-attested verdict can never close or refute a parent question.
"""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import stat
import tempfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from plumb_engine.crypto import (
    Ed25519Keypair,
    ed25519_verify,
    jcs_canonical_bytes,
    jcs_sha256,
    sha256_bytes,
    sha256_file,
    sha256_text,
)
from plumb_engine.errors import (
    ERR_COVERT_NORMATIVE_PREMISE,
    ERR_FINITE_BRIDGE_GAP,
    ERR_FINITE_TO_UNIVERSAL_LAUNDERING,
    ERR_FORGED_RECEIPT,
    ERR_HASH_MISMATCH,
    ERR_HOLD_CONFLICT,
    ERR_MISSING_KERNEL_RECEIPT,
    ERR_NARROWED_TARGET,
    ERR_NON_GEMINI_AUDITOR,
    ERR_PARTIAL_SUBLEMMA_CLOSURE,
    ERR_PRIVATE_EGRESS_BLOCKED,
    ERR_SCHEMA_VALIDATION,
    ERR_STALE_REVISION_CLOSURE,
    ERR_TARGET_MISMATCH,
    ERR_UNVERIFIED_INSTANCE_ENCODING,
    VerificationError,
)
from plumb_engine.schemas import validate_object


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def compute_manifest_content_sha256(files: Sequence[Dict[str, Any]]) -> str:
    """Deterministic content digest over sorted (path, sha256, bytes, role) manifest entries."""
    normalized = sorted(
        [
            {
                "path": f["path"],
                "sha256": f["sha256"],
                "bytes": f["bytes"],
                "role": f["role"],
            }
            for f in files
        ],
        key=lambda x: x["path"],
    )
    return jcs_sha256(normalized)


def compute_toolchain_locks_sha256(toolchain_locks: Sequence[Dict[str, Any]]) -> str:
    normalized = sorted(
        [
            {
                "engine_name": t["engine_name"],
                "engine_version": t["engine_version"],
                "dependency_lock_sha256": t["dependency_lock_sha256"],
            }
            for t in toolchain_locks
        ],
        key=lambda x: (x["engine_name"], x["engine_version"]),
    )
    return jcs_sha256(normalized)


def extract_domain_input_paths(obj: Any) -> Set[str]:
    """Recursively collect every non-null relative file path referenced in `domain_input`."""
    paths: Set[str] = set()
    if isinstance(obj, dict):
        for k, v in obj.items():
            if (k == "file_path" or k.endswith("_path")) and isinstance(v, str) and v.strip():
                paths.add(v.strip())
            else:
                paths |= extract_domain_input_paths(v)
    elif isinstance(obj, list):
        for item in obj:
            paths |= extract_domain_input_paths(item)
    return paths


def verify_and_materialize_artifact(
    artifact: Dict[str, Any],
    artifact_root: Path,
    *,
    exclude_paths: Sequence[str] = (),
) -> Path:
    """Verify 100% disk-vs-manifest integrity and materialize a clean isolated copy.

    Security guarantees (closes C2):
    1. Every `*_path` referenced anywhere in `artifact["domain_input"]` MUST be declared
       in `artifact_manifest.files[]` (prevents hiding unmanifested/unscreened files on disk).
    2. Every file in `artifact_manifest.files[]` MUST exist as a regular file inside
       `artifact_root.resolve()` (zero `..` traversal or symlink escape), have exact byte
       size == `entry["bytes"]`, and exact SHA-256 == `entry["sha256"]`.
    3. Copies ONLY the verified files (optionally omitting `exclude_paths`, e.g., excluding
       `analysis_table_path` during Layer-A ETL execution) into a fresh disposable directory.
    """
    validate_checked_artifact(artifact)
    root_resolved = Path(artifact_root).resolve()
    manifest_files = artifact["artifact_manifest"]["files"]
    manifest_paths = {f["path"] for f in manifest_files}

    # 1. Require every domain_input path to be in artifact_manifest.files
    referenced_paths = extract_domain_input_paths(artifact.get("domain_input", {}))
    unmanifested = sorted(referenced_paths - manifest_paths)
    if unmanifested:
        raise VerificationError(
            ERR_HASH_MISMATCH,
            f"domain_input references unmanifested disk file(s) not in artifact_manifest.files: {unmanifested}",
            {"unmanifested_paths": unmanifested},
        )

    exclude_set = set(exclude_paths)
    staging = Path(tempfile.mkdtemp(prefix="plumb_stage_"))
    try:
        for entry in manifest_files:
            rel = entry["path"]
            rel_parts = Path(rel).parts
            if rel.startswith("/") or not rel_parts or any(p in ("", ".", "..") for p in rel_parts):
                raise VerificationError(
                    ERR_HASH_MISMATCH,
                    f"Illegal relative path in manifest: {rel!r}",
                )
            # Walk every intermediate directory via dir_fd + O_DIRECTORY | O_NOFOLLOW (zero TOCTOU + O_NONBLOCK FIFO guard).
            o_nofollow = getattr(os, "O_NOFOLLOW", 0)
            o_dir = getattr(os, "O_DIRECTORY", 0)
            o_nonblock = getattr(os, "O_NONBLOCK", 0)
            try:
                cur_fd = os.open(str(root_resolved), os.O_RDONLY | o_dir | o_nofollow)
            except OSError as exc:
                raise VerificationError(
                    ERR_HASH_MISMATCH,
                    f"Artifact root {root_resolved} could not be opened safely",
                ) from exc
            try:
                for comp in rel_parts[:-1]:
                    try:
                        nxt_fd = os.open(comp, os.O_RDONLY | o_dir | o_nofollow, dir_fd=cur_fd)
                    except OSError as exc:
                        raise VerificationError(
                            ERR_HASH_MISMATCH,
                            f"Manifest file {rel!r} traverses a missing, symlink, or non-directory component",
                        ) from exc
                    os.close(cur_fd)
                    cur_fd = nxt_fd
                try:
                    src_fd = os.open(rel_parts[-1], os.O_RDONLY | o_nofollow | o_nonblock, dir_fd=cur_fd)
                except OSError as exc:
                    raise VerificationError(
                        ERR_HASH_MISMATCH,
                        f"Manifest file {rel!r} missing or could not be opened safely without symlink following",
                    ) from exc
            finally:
                os.close(cur_fd)
            try:
                st_fd = os.fstat(src_fd)
                if not stat.S_ISREG(st_fd.st_mode):
                    raise VerificationError(
                        ERR_HASH_MISMATCH,
                        f"Manifest entry {rel!r} is not a regular file",
                    )
                expected_size = int(entry["bytes"])
                if st_fd.st_size != expected_size:
                    raise VerificationError(
                        ERR_HASH_MISMATCH,
                        f"Byte size mismatch for {rel!r}: manifest={expected_size}, disk={st_fd.st_size}",
                    )
                h = hashlib.sha256()
                total_read = 0
                should_stage = rel not in exclude_set
                dst_fd: Optional[int] = None
                if should_stage:
                    dst = staging / rel
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst_fd = os.open(str(dst), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, st_fd.st_mode & 0o777 or 0o600)
                try:
                    while True:
                        chunk = os.read(src_fd, 65536)
                        if not chunk:
                            break
                        total_read += len(chunk)
                        h.update(chunk)
                        if dst_fd is not None:
                            mv = memoryview(chunk)
                            off = 0
                            while off < len(chunk):
                                off += os.write(dst_fd, mv[off:])
                finally:
                    if dst_fd is not None:
                        os.close(dst_fd)
                if total_read != expected_size:
                    raise VerificationError(
                        ERR_HASH_MISMATCH,
                        f"Byte size changed concurrently during read for {rel!r}: manifest={expected_size}, read={total_read}",
                    )
                actual_sha = h.hexdigest()
                if actual_sha != entry["sha256"]:
                    raise VerificationError(
                        ERR_HASH_MISMATCH,
                        f"SHA-256 mismatch for {rel!r}: manifest={entry['sha256']}, disk={actual_sha}",
                    )
            finally:
                os.close(src_fd)
        return staging
    except Exception:
        shutil.rmtree(staging, ignore_errors=True)
        raise


def build_file_manifest_entries(
    base_dir: Path,
    file_specs: Sequence[Tuple[str, str]],
) -> List[Dict[str, Any]]:
    """Build verified manifest file entries from (relative_path, role) pairs on disk."""
    entries: List[Dict[str, Any]] = []
    seen_paths = set()
    for rel_path, role in file_specs:
        if rel_path in seen_paths:
            raise VerificationError(
                ERR_SCHEMA_VALIDATION,
                f"Duplicate path in artifact_manifest.files: {rel_path!r}",
            )
        seen_paths.add(rel_path)
        full = (base_dir / rel_path).resolve()
        if not full.exists() or not full.is_file():
            raise VerificationError(
                ERR_SCHEMA_VALIDATION,
                f"Manifest file does not exist: {rel_path!r} ({full})",
            )
        try:
            full.relative_to(base_dir.resolve())
        except ValueError as exc:
            raise VerificationError(
                ERR_SCHEMA_VALIDATION,
                f"Manifest file escapes artifact root via symlink: {rel_path!r}",
            ) from exc
        entries.append(
            {
                "path": rel_path,
                "sha256": sha256_file(full),
                "bytes": full.stat().st_size,
                "role": role,
            }
        )
    return entries


#
# Object 1 — OriginalQuestion
#

def make_original_question(
    *,
    verbatim_text: str,
    domain_categories: Sequence[str],
    revision: int = 1,
    explicit_permitted_custom_axioms: Sequence[str] = (),
    parent_question_id: Optional[str] = None,
    status: str = "OPEN",
    domain_cardinality: Optional[str] = None,
    question_id: Optional[str] = None,
    created_at_utc: Optional[str] = None,
) -> Dict[str, Any]:
    vhash = sha256_text(verbatim_text)
    qid = question_id or f"q_{vhash[:24]}"
    obj: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "question_id": qid,
        "revision": revision,
        "verbatim_text": verbatim_text,
        "verbatim_sha256": vhash,
        "domain_categories": list(domain_categories),
        "explicit_permitted_custom_axioms": list(explicit_permitted_custom_axioms),
        "parent_question_id": parent_question_id,
        "status": status,
        "created_at_utc": created_at_utc or utc_now_iso(),
    }
    if domain_cardinality is not None:
        obj["domain_cardinality"] = domain_cardinality
    validate_object(obj, "original-question-v1.json")
    return obj


#
# Object 2 — Formalization
#

def canonical_formalization_statement_text(statement_representation: str) -> str:
    """Derive canonical text from `statement_representation` (strips leading `PP_ALL:` prefix if present)."""
    s = str(statement_representation or "").strip()
    if s.startswith("PP_ALL:"):
        return s[len("PP_ALL:") :].strip()
    return s


def compute_formalization_canonical_sha256(statement_representation: str) -> str:
    """Mechanically compute the canonical SHA-256 hash of `statement_representation`."""
    return sha256_text(canonical_formalization_statement_text(statement_representation))


def verify_formalization_canonical_sha256(formalization: Dict[str, Any]) -> str:
    """Fail-closed check that `statement_canonical_sha256` equals `sha256(canon(statement_representation))`.

    Closes T2-20261205R3-CRIT-1 (prevents detached statement_canonical_sha256 bait-and-switch).
    """
    stmt_repr = str(formalization.get("statement_representation") or "")
    expected_sha = compute_formalization_canonical_sha256(stmt_repr)
    got_sha = str(formalization.get("statement_canonical_sha256") or "").strip()
    if got_sha != expected_sha:
        raise VerificationError(
            ERR_TARGET_MISMATCH,
            f"Formalization {formalization.get('formalization_id')!r} statement_canonical_sha256 "
            f"({got_sha[:12]}) does not match canonical hash of statement_representation ({expected_sha[:12]})",
        )
    return expected_sha


def make_formalization(
    *,
    question_id: str,
    question_revision: int,
    envelope_category: str,
    sub_envelope: str,
    epistemic_classes: Sequence[str],
    statement_representation: str,
    revision: int = 1,
    statement_canonical_sha256: Optional[str] = None,
    expected_target_declarations: Optional[Sequence[str]] = None,
    expected_transitive_closure_sha256: Optional[Any] = None,
    domain_cardinality: Optional[str] = None,
    finite_bound_spec: Optional[Dict[str, Any]] = None,
    pinning_mode: Optional[str] = None,
    formalization_id: Optional[str] = None,
    created_at_utc: Optional[str] = None,
) -> Dict[str, Any]:
    computed_sha = compute_formalization_canonical_sha256(statement_representation)
    if statement_canonical_sha256 is not None:
        if str(statement_canonical_sha256).strip() != computed_sha:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"Caller-supplied statement_canonical_sha256 ({str(statement_canonical_sha256).strip()[:12]}) "
                f"does not match canonical hash of statement_representation ({computed_sha[:12]})",
            )
    shash = computed_sha
    _pin_salt_obj: Dict[str, Any] = {
        "envelope_category": str(envelope_category),
        "sub_envelope": str(sub_envelope),
        "epistemic_classes": sorted(str(x) for x in epistemic_classes),
    }
    if expected_target_declarations is not None:
        _pin_salt_obj["expected_target_declarations"] = list(expected_target_declarations)
    if expected_transitive_closure_sha256 is not None:
        _pin_salt_obj["expected_transitive_closure_sha256"] = expected_transitive_closure_sha256
    if domain_cardinality is not None:
        _pin_salt_obj["domain_cardinality"] = domain_cardinality
    if finite_bound_spec is not None:
        _pin_salt_obj["finite_bound_spec"] = finite_bound_spec
    if pinning_mode is not None:
        _pin_salt_obj["pinning_mode"] = str(pinning_mode)
    _pin_sig = jcs_sha256(_pin_salt_obj)
    _fid_seed = f"{question_id}:{question_revision}:{shash}:{_pin_sig}"
    fid = formalization_id or f"form_{sha256_text(_fid_seed)[:24]}"
    obj: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "formalization_id": fid,
        "revision": revision,
        "question_id": question_id,
        "question_revision": question_revision,
        "envelope_category": envelope_category,
        "sub_envelope": sub_envelope,
        "epistemic_classes": list(epistemic_classes),
        "statement_representation": statement_representation,
        "statement_canonical_sha256": shash,
        "created_at_utc": created_at_utc or utc_now_iso(),
    }
    if expected_target_declarations is not None:
        obj["expected_target_declarations"] = list(expected_target_declarations)
    if expected_transitive_closure_sha256 is not None:
        obj["expected_transitive_closure_sha256"] = expected_transitive_closure_sha256
    if domain_cardinality is not None:
        obj["domain_cardinality"] = domain_cardinality
    if finite_bound_spec is not None:
        obj["finite_bound_spec"] = finite_bound_spec
    if pinning_mode is not None:
        obj["pinning_mode"] = str(pinning_mode)
    validate_object(obj, "formalization-v1.json")
    return obj


#
# Object 3 — CheckedArtifact (Zero Verifier Verdicts / Zero Receipt IDs)
#

def make_checked_artifact(
    *,
    question_id: str,
    question_revision: int,
    formalization_id: str,
    formalization_revision: int,
    envelope_category: str,
    sub_envelope: str,
    epistemic_classes: Sequence[str],
    closure_role: str,
    files: Sequence[Dict[str, Any]],
    toolchain_locks: Sequence[Dict[str, Any]],
    environment_digest: str,
    assumptions_ledger: Sequence[Dict[str, Any]],
    support_sets: Sequence[Dict[str, Any]],
    domain_input: Dict[str, Any],
    git_origin_url: Optional[str] = None,
    git_commit_sha: Optional[str] = None,
    artifact_id: Optional[str] = None,
) -> Dict[str, Any]:
    content_sha = compute_manifest_content_sha256(files)
    manifest: Dict[str, Any] = {
        "content_sha256": content_sha,
        "files": list(files),
        "toolchain_locks": list(toolchain_locks),
        "environment_digest": environment_digest,
    }
    if git_origin_url is not None:
        manifest["git_origin_url"] = git_origin_url
    if git_commit_sha is not None:
        manifest["git_commit_sha"] = git_commit_sha

    aid = artifact_id or f"art_{sha256_text(f'{question_id}:{formalization_id}:{content_sha}')[:24]}"
    obj: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "artifact_id": aid,
        "question_id": question_id,
        "question_revision": question_revision,
        "formalization_id": formalization_id,
        "formalization_revision": formalization_revision,
        "envelope_category": envelope_category,
        "sub_envelope": sub_envelope,
        "epistemic_classes": list(epistemic_classes),
        "closure_role": closure_role,
        "artifact_manifest": manifest,
        "assumptions_ledger": list(assumptions_ledger),
        "support_sets": list(support_sets),
        "domain_input": domain_input,
    }
    validate_checked_artifact(obj)
    return obj


def validate_checked_artifact(artifact: Dict[str, Any]) -> None:
    """Validate CheckedArtifact schema, uniqueness constraints, content digest, and zero self-attestation."""
    validate_object(artifact, "checked-artifact-v1.json", reject_self_attestation=True)

    files = artifact["artifact_manifest"]["files"]
    paths = [f["path"] for f in files]
    if len(set(paths)) != len(paths):
        raise VerificationError(
            ERR_SCHEMA_VALIDATION,
            "artifact_manifest.files contains duplicate paths",
        )
    expected_content_sha = compute_manifest_content_sha256(files)
    if artifact["artifact_manifest"]["content_sha256"] != expected_content_sha:
        raise VerificationError(
            ERR_SCHEMA_VALIDATION,
            f"artifact_manifest.content_sha256 mismatch: declared "
            f"{artifact['artifact_manifest']['content_sha256']}, computed {expected_content_sha}",
        )

    assump_ids = [a["assumption_id"] for a in artifact["assumptions_ledger"]]
    if len(set(assump_ids)) != len(assump_ids):
        raise VerificationError(
            ERR_SCHEMA_VALIDATION,
            "assumptions_ledger contains duplicate assumption_id values",
        )


def artifact_record_sha256(artifact: Dict[str, Any]) -> str:
    return jcs_sha256(artifact)


#
# Object 5 — TargetCorrespondence
#

_VALID_MODEL_ID_RE = re.compile(r"^[A-Za-z]{2,}[A-Za-z0-9._:/@-]{4,126}\Z")
_STRUCTURED_MODEL_SEP_RE = re.compile(r"[-/:._]")
_PLACEHOLDER_MODEL_IDS = frozenset({"placeholder", "default-model", "test-model", "dummy-model", "unknown-model", "fake-model"})


def validate_auditor_model_id(
    model_id: str,
    role_label: str,
    *,
    require_gemini: bool = False,
    disallowed_model_id: Optional[str] = None,
) -> None:
    """Validate that an auditor or prosecutor model identifier is well-formed and independent.

    Plumb is model-agnostic: any real structured model identifier (Gemini, Claude, GPT, DeepSeek,
    Qwen, Grok, Mistral, local Ollama/vLLM, etc.) is accepted, while trivial placeholder tokens
    like `'a1'`, `'a2'`, or `'test'` are rejected fail-closed. Callers that explicitly want a
    Gemini-only policy can pass `require_gemini=True`; callers that want cross-model anti-collusion
    enforcement can pass `disallowed_model_id=<worker_model_id>`.
    """
    raw = str(model_id or "").strip()
    low = raw.lower()
    if (
        not raw
        or not _VALID_MODEL_ID_RE.match(raw)
        or not _STRUCTURED_MODEL_SEP_RE.search(raw)
        or low in _PLACEHOLDER_MODEL_IDS
    ):
        raise VerificationError(
            ERR_NON_GEMINI_AUDITOR,
            f"{role_label} requires a structured non-placeholder model identifier (len>=6 with family/version separator; got {model_id!r})",
        )
    if require_gemini:
        if not low.startswith("gemini-") or "claude" in low or "gpt" in low or "opus" in low or "fable" in low:
            raise VerificationError(
                ERR_NON_GEMINI_AUDITOR,
                f"{role_label} must be an independent Gemini context (got {model_id!r})",
            )
    if disallowed_model_id:
        dis = str(disallowed_model_id).strip().lower()
        if dis and low == dis:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"{role_label} must be independent from the worker model ({raw!r} == {disallowed_model_id!r})",
            )


def assert_gemini_only_model(model_id: str, role_label: str, *, require_gemini: bool = True) -> None:
    """Strict Gemini-only policy helper (opt-in; default Plumb validation uses model-agnostic `validate_auditor_model_id`)."""
    validate_auditor_model_id(model_id, role_label, require_gemini=require_gemini)


def _sign_jcs_object(body: Dict[str, Any], keypair: Ed25519Keypair) -> Dict[str, Any]:
    bound_body = {
        **body,
        "__signature_binding__": {
            "algorithm": "Ed25519",
            "canonicalization": "RFC8785-JCS",
            "key_id": keypair.key_id,
        },
    }
    payload_bytes = jcs_canonical_bytes(bound_body)
    payload_sha = sha256_bytes(payload_bytes)
    return {
        "algorithm": "Ed25519",
        "canonicalization": "RFC8785-JCS",
        "key_id": keypair.key_id,
        "signed_payload_sha256": payload_sha,
        "sig_hex": keypair.sign_bytes(payload_bytes),
    }


def _verify_jcs_signature(
    obj: Dict[str, Any],
    sig_field: str,
    *,
    trusted_public_keys: Dict[str, bytes],
    role_label: str,
    exclude_fields: Sequence[str] = (),
) -> None:
    sig = obj.get(sig_field)
    if not isinstance(sig, dict):
        raise VerificationError(ERR_FORGED_RECEIPT, f"{role_label} missing cryptographic `{sig_field}`")
    if sig.get("algorithm") != "Ed25519" or sig.get("canonicalization") != "RFC8785-JCS":
        raise VerificationError(ERR_FORGED_RECEIPT, f"{role_label} has unsupported signature algorithm/canonicalization")
    kid = sig.get("key_id")
    if not kid or kid not in trusted_public_keys:
        raise VerificationError(ERR_FORGED_RECEIPT, f"{role_label} signed by untrusted key_id {kid!r}")
    excluded = set(exclude_fields) | {sig_field}
    body = {k: v for k, v in obj.items() if k not in excluded}
    bound_body = {
        **body,
        "__signature_binding__": {
            "algorithm": str(sig.get("algorithm")),
            "canonicalization": str(sig.get("canonicalization")),
            "key_id": str(kid),
        },
    }
    payload_bytes = jcs_canonical_bytes(bound_body)
    payload_sha = sha256_bytes(payload_bytes)
    if sig.get("signed_payload_sha256") != payload_sha:
        raise VerificationError(ERR_FORGED_RECEIPT, f"{role_label} signed_payload_sha256 mismatch (payload tampered)")
    try:
        sig_bytes = bytes.fromhex(str(sig.get("sig_hex", "")))
    except ValueError as exc:
        raise VerificationError(ERR_FORGED_RECEIPT, f"{role_label} malformed sig_hex") from exc
    if not ed25519_verify(trusted_public_keys[kid], payload_bytes, sig_bytes):
        raise VerificationError(ERR_FORGED_RECEIPT, f"{role_label} Ed25519 signature verification FAILED")


def make_target_correspondence(
    *,
    question: Dict[str, Any],
    formalization: Dict[str, Any],
    artifact: Dict[str, Any],
    auditor_contexts: Sequence[str],
    blind_restatement_agreement: str,
    quantifier_alignment: str,
    domain_of_validity_alignment: str,
    unit_scale_alignment: str,
    normative_premises_detected: bool,
    correspondence_verdict: str,
    mechanical_receipt_ids: Sequence[str],
    auditor_keypair: Ed25519Keypair,
    secondary_auditor_keypair: Optional[Ed25519Keypair] = None,
    question_domain_cardinality: Optional[str] = None,
    correspondence_id: Optional[str] = None,
    audited_at_utc: Optional[str] = None,
) -> Dict[str, Any]:
    for ctx in auditor_contexts:
        validate_auditor_model_id(ctx, "TargetCorrespondence auditor")

    rev_match = (
        artifact["question_id"] == question["question_id"]
        and artifact["question_revision"] == question["revision"]
        and formalization["question_id"] == question["question_id"]
        and formalization["question_revision"] == question["revision"]
    )
    cid = correspondence_id or f"tc_{jcs_sha256([question['question_id'], artifact['artifact_id'], list(mechanical_receipt_ids)])[:24]}"
    body: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "correspondence_id": cid,
        "question_id": artifact["question_id"],
        "question_revision": artifact["question_revision"],
        "formalization_id": artifact["formalization_id"],
        "formalization_revision": artifact["formalization_revision"],
        "artifact_id": artifact["artifact_id"],
        "artifact_record_sha256": artifact_record_sha256(artifact),
        "closure_role": artifact["closure_role"],
        "target_revision_match": rev_match,
        "auditor_contexts": list(auditor_contexts),
        "blind_restatement_agreement": blind_restatement_agreement,
        "quantifier_alignment": quantifier_alignment,
        "domain_of_validity_alignment": domain_of_validity_alignment,
        "unit_scale_alignment": unit_scale_alignment,
        "normative_premises_detected": normative_premises_detected,
        "correspondence_verdict": correspondence_verdict,
        "mechanical_receipt_ids": list(mechanical_receipt_ids),
        "audited_at_utc": audited_at_utc or utc_now_iso(),
    }
    if question_domain_cardinality is not None:
        body["question_domain_cardinality"] = question_domain_cardinality
    obj: Dict[str, Any] = {**body, "auditor_signature": _sign_jcs_object(body, auditor_keypair)}
    if secondary_auditor_keypair is not None:
        if (
            secondary_auditor_keypair.key_id == auditor_keypair.key_id
            or secondary_auditor_keypair.public_key == auditor_keypair.public_key
        ):
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "TargetCorrespondence secondary_auditor_keypair must have distinct key_id and distinct 32-byte Ed25519 public key",
            )
        obj["secondary_auditor_signature"] = _sign_jcs_object(body, secondary_auditor_keypair)
    validate_object(obj, "target-correspondence-v1.json")
    return obj


def verify_target_correspondence_signature(
    correspondence: Dict[str, Any],
    *,
    auditor_public_keys: Dict[str, bytes],
    artifact: Optional[Dict[str, Any]] = None,
) -> None:
    validate_object(correspondence, "target-correspondence-v1.json")
    sig_excl = ("auditor_signature", "secondary_auditor_signature")
    _verify_jcs_signature(
        correspondence,
        "auditor_signature",
        trusted_public_keys=auditor_public_keys,
        role_label="TargetCorrespondence",
        exclude_fields=sig_excl,
    )
    if "secondary_auditor_signature" in correspondence and correspondence["secondary_auditor_signature"] is not None:
        _verify_jcs_signature(
            correspondence,
            "secondary_auditor_signature",
            trusted_public_keys=auditor_public_keys,
            role_label="TargetCorrespondence secondary auditor",
            exclude_fields=sig_excl,
        )
        kid1 = str(correspondence["auditor_signature"]["key_id"])
        kid2 = str(correspondence["secondary_auditor_signature"]["key_id"])
        if kid1 == kid2 or auditor_public_keys[kid1] == auditor_public_keys[kid2]:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                "TargetCorrespondence primary and secondary auditor signatures must use distinct key_ids and distinct 32-byte Ed25519 public keys",
            )
    if artifact is not None:
        exp_sha = artifact_record_sha256(artifact)
        if correspondence.get("artifact_record_sha256") != exp_sha:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"TargetCorrespondence artifact_record_sha256 mismatch vs CheckedArtifact {artifact['artifact_id']}",
            )


#
# Object 6 — NoveltyAndSignificance
#

def make_novelty_and_significance(
    *,
    question_id: str,
    artifact_id: str,
    prosecutor_model_id: str,
    prior_work_corpus_checked: Sequence[str],
    novelty_verdict: str,
    significance_verdict: str,
    attacks_attempted: Sequence[str],
    prosecutor_keypair: Ed25519Keypair,
    artifact: Optional[Dict[str, Any]] = None,
    question_revision: Optional[int] = None,
    formalization_id: Optional[str] = None,
    formalization_revision: Optional[int] = None,
    novelty_id: Optional[str] = None,
    audited_at_utc: Optional[str] = None,
) -> Dict[str, Any]:
    validate_auditor_model_id(prosecutor_model_id, "NoveltyAndSignificance prosecutor")
    nid = novelty_id or f"nov_{jcs_sha256([question_id, artifact_id, prosecutor_model_id, list(attacks_attempted)])[:24]}"
    body: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "novelty_id": nid,
        "question_id": question_id,
        "artifact_id": artifact_id,
        "prosecutor_model_id": prosecutor_model_id,
        "prior_work_corpus_checked": list(prior_work_corpus_checked),
        "novelty_verdict": novelty_verdict,
        "significance_verdict": significance_verdict,
        "attacks_attempted": list(attacks_attempted),
        "audited_at_utc": audited_at_utc or utc_now_iso(),
    }
    if artifact is not None:
        body["question_revision"] = int(question_revision or artifact["question_revision"])
        body["formalization_id"] = str(formalization_id or artifact["formalization_id"])
        body["formalization_revision"] = int(formalization_revision or artifact["formalization_revision"])
        body["artifact_record_sha256"] = artifact_record_sha256(artifact)
        body["artifact_content_sha256"] = str(artifact["artifact_manifest"]["content_sha256"])
    else:
        if question_revision is not None:
            body["question_revision"] = int(question_revision)
        if formalization_id is not None:
            body["formalization_id"] = str(formalization_id)
        if formalization_revision is not None:
            body["formalization_revision"] = int(formalization_revision)
    obj = {**body, "prosecutor_signature": _sign_jcs_object(body, prosecutor_keypair)}
    validate_object(obj, "novelty-significance-v1.json")
    return obj


def verify_novelty_signature(
    novelty: Dict[str, Any],
    *,
    prosecutor_public_keys: Dict[str, bytes],
    artifact: Optional[Dict[str, Any]] = None,
) -> None:
    validate_object(novelty, "novelty-significance-v1.json")
    _verify_jcs_signature(
        novelty,
        "prosecutor_signature",
        trusted_public_keys=prosecutor_public_keys,
        role_label="NoveltyAndSignificance",
    )
    if artifact is not None:
        if "artifact_record_sha256" in novelty and novelty["artifact_record_sha256"] != artifact_record_sha256(artifact):
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"NoveltyAndSignificance artifact_record_sha256 mismatch vs CheckedArtifact {artifact['artifact_id']}",
            )
        if "artifact_content_sha256" in novelty and novelty["artifact_content_sha256"] != artifact["artifact_manifest"]["content_sha256"]:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"NoveltyAndSignificance artifact_content_sha256 mismatch vs CheckedArtifact {artifact['artifact_id']}",
            )
        if "question_revision" in novelty and int(novelty["question_revision"]) != int(artifact["question_revision"]):
            raise VerificationError(
                ERR_STALE_REVISION_CLOSURE,
                f"NoveltyAndSignificance question_revision mismatch vs CheckedArtifact {artifact['artifact_id']}",
            )
        if "formalization_id" in novelty and novelty["formalization_id"] != artifact["formalization_id"]:
            raise VerificationError(
                ERR_TARGET_MISMATCH,
                f"NoveltyAndSignificance formalization_id mismatch vs CheckedArtifact {artifact['artifact_id']}",
            )
        if "formalization_revision" in novelty and int(novelty["formalization_revision"]) != int(artifact["formalization_revision"]):
            raise VerificationError(
                ERR_STALE_REVISION_CLOSURE,
                f"NoveltyAndSignificance formalization_revision mismatch vs CheckedArtifact {artifact['artifact_id']}",
            )


#
# Object 7 — DisclosureStatus
#

def make_disclosure_status(
    *,
    target_object_id: str,
    state: str,
    safety_triage_receipt_ids: Sequence[str],
    private_group_id: Optional[str] = None,
    external_classifier_egress: str = "FORBIDDEN",
    egress_grant_id: Optional[str] = None,
    allowed_model_endpoints: Sequence[str] = (),
    public_boundary_preview_sha256: Optional[str] = None,
    group_approval_signatures: Sequence[str] = (),
    reproducibility_limits: Optional[Dict[str, Any]] = None,
    owner_release_receipt_id: Optional[str] = None,
    disclosure_id: Optional[str] = None,
    updated_at_utc: Optional[str] = None,
) -> Dict[str, Any]:
    did = disclosure_id or f"disc_{jcs_sha256([target_object_id, state, list(safety_triage_receipt_ids)])[:24]}"
    obj: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "disclosure_id": did,
        "target_object_id": target_object_id,
        "state": state,
        "privacy_and_egress_policy": {
            "private_group_id": private_group_id,
            "external_classifier_egress": external_classifier_egress,
            "egress_grant_id": egress_grant_id,
            "allowed_model_endpoints": list(allowed_model_endpoints),
            "public_boundary_preview_sha256": public_boundary_preview_sha256,
            "group_approval_signatures": list(group_approval_signatures),
        },
        "safety_triage_receipt_ids": list(safety_triage_receipt_ids),
        "reproducibility_limits": reproducibility_limits,
        "owner_release_receipt_id": owner_release_receipt_id,
        "updated_at_utc": updated_at_utc or utc_now_iso(),
    }
    validate_object(obj, "disclosure-status-v1.json")
    return obj


#
# Universal Quantifier Claim Detection (Shared across Models, Symbolic & Interval Verifiers — Pass v8 M1!)
#



from ._closure_rules import (  # noqa: E402,F401
    check_finite_1b_universal_guard,
    check_question_closure_allowed,
    check_question_refutation_allowed,
    has_unbridged_named_conjecture,
    has_unbridged_non_polynomial_universal_claim,
    is_universal_claim_text,
)
