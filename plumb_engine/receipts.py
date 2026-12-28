"""Signed `ExecutionReceipt` and `SafetyTriageReceipt` creation and verification.

Packages verifier verdicts, sandbox limits, and artifact digests into schema-validated JSON receipts signed with Ed25519 over RFC 8785 canonical bytes.
"""
from __future__ import annotations

import platform
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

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
    ERR_FORGED_RECEIPT,
    ERR_HASH_MISMATCH,
    ERR_SANDBOX_VIOLATION,
    ERR_TOOLCHAIN_MISMATCH,
    VerificationError,
)
from plumb_engine.models import (
    artifact_record_sha256,
    compute_manifest_content_sha256,
    compute_toolchain_locks_sha256,
)
from plumb_engine.sandbox import SandboxResult
from plumb_engine.schemas import validate_object


def _signing_payload_view(receipt: Dict[str, Any]) -> Dict[str, Any]:
    """Build the exact canonical signing payload per MULTI_FIELD_EVIDENCE_ENVELOPES §2.2:
    Includes signature.{algorithm, canonicalization, key_id} and excludes ONLY
    signature.{signed_payload_sha256, sig_hex}.
    """
    copy_r = dict(receipt)
    sig = receipt.get("signature", {})
    copy_r["signature"] = {
        "algorithm": sig.get("algorithm"),
        "canonicalization": sig.get("canonicalization"),
        "key_id": sig.get("key_id"),
    }
    return copy_r


_HARNESS_SHA_CACHE_KEY: Optional[Tuple[Any, ...]] = None
_HARNESS_SHA_CACHE_VAL: Optional[str] = None


def compute_harness_binary_sha256() -> str:
    """Hash ALL core Plumb verification, receipt, crypto, sandbox, Stage-0, engine, schema, watchlist, and native helper TCB files.

    Caches the combined digest keyed by the directory/file mtimes of the watched TCB paths so repeated
    receipt emissions inside a warm daemon or process avoid ~930 `lstat` syscalls while immediately
    invalidating whenever any TCB file is created, removed, or modified.
    """
    global _HARNESS_SHA_CACHE_KEY, _HARNESS_SHA_CACHE_VAL
    from plumb_engine.provenance import sha256_file_stat_cached

    base = Path(__file__).resolve().parent
    root = base.parent
    py_scan_dirs = (
        base,
        base / "_stage0",
        root / "engines",
        root / "engines" / "_symbolic",
        root / "engines" / "_empirical",
    )
    json_dirs = (root / "watchlists", root / "schemas")
    extra_files = (
        root / "scripts" / "sandbox" / "plumb_rlimit_exec.c",
        root / ".tools" / "plumb_rlimit_exec",
    )
    # Exact per-file (rel, st_mtime_ns, st_size) validation key across all watched source/config/helper files
    # so in-place edits inside an existing directory ALWAYS invalidate the warm-daemon cache immediately.
    watched_files: List[tuple[str, Path]] = []
    for d in py_scan_dirs:
        if not d.is_dir():
            continue
        for p in sorted(d.glob("*.py")):
            watched_files.append((p.relative_to(root).as_posix(), p))
    for json_dir in json_dirs:
        if json_dir.is_dir():
            for p in sorted(json_dir.glob("*.json")):
                watched_files.append((p.relative_to(root).as_posix(), p))
    for extra_p in extra_files:
        if extra_p.is_file():
            watched_files.append((extra_p.relative_to(root).as_posix(), extra_p))

    file_stats: List[tuple[str, int, int]] = []
    for rel, fp in watched_files:
        try:
            st = fp.stat()
            file_stats.append((rel, int(st.st_mtime_ns), int(st.st_size)))
        except OSError:
            file_stats.append((rel, 0, -1))
    cache_key = (str(root), tuple(file_stats))
    if _HARNESS_SHA_CACHE_KEY == cache_key and _HARNESS_SHA_CACHE_VAL is not None:
        return _HARNESS_SHA_CACHE_VAL

    digests = [f"{rel}:{sha256_file_stat_cached(fp)}" for rel, fp in watched_files]
    val = sha256_text("\n".join(digests))
    _HARNESS_SHA_CACHE_KEY = cache_key
    _HARNESS_SHA_CACHE_VAL = val
    return val


def emit_signed_receipt(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    engine: str,
    engine_version: str,
    engine_binary_sha256: str,
    sandbox_result: SandboxResult,
    status: str,
    epistemic_ceiling: str,
    error_codes: Sequence[str],
    machine_checks: Dict[str, Any],
    corroborating_receipt_ids: Sequence[str] = (),
    verifier_challenge_seeds: Sequence[int] = (),
) -> Dict[str, Any]:
    """Construct, canonicalize (RFC 8785 JCS), and Ed25519-sign an ExecutionReceipt."""
    art_obj = artifact if isinstance(artifact, dict) else {}
    manifest = art_obj.get("artifact_manifest") if isinstance(art_obj.get("artifact_manifest"), dict) else {}
    raw_art_id = str(art_obj.get("artifact_id") or "")
    import re as _re_rcpt
    art_id = raw_art_id if _re_rcpt.match(r"^art_[a-f0-9]{16,64}$", raw_art_id) else f"art_{sha256_text(raw_art_id or 'malformed')[:24]}"
    raw_csha = str(manifest.get("content_sha256") or "")
    art_content_sha = raw_csha if _re_rcpt.match(r"^[a-f0-9]{64}$", raw_csha) else sha256_text(f"missing_manifest:{art_id}")
    try:
        art_record_sha = artifact_record_sha256(art_obj)
    except Exception:
        art_record_sha = sha256_text(repr(art_obj))
    tc_locks = manifest.get("toolchain_locks") if isinstance(manifest.get("toolchain_locks"), list) else []
    tc_locks_sha = compute_toolchain_locks_sha256(tc_locks)
    raw_env = str(manifest.get("environment_digest") or "")
    env_digest = raw_env if _re_rcpt.match(r"^(sha256:[a-f0-9]{64}|nix-sha256:[a-z0-9]{52}|elan-sha256:[a-f0-9]{64})$", raw_env) else f"sha256:{'0' * 64}"

    if sandbox_result.escape_violations_detected and status == "VERIFIED":
        status = "SANDBOX_VIOLATION"
        epistemic_ceiling = "REJECTED"
        error_codes = list(error_codes) + [ERR_SANDBOX_VIOLATION]

    # Deterministic receipt ID anchored to artifact, engine, execution stdout/stderr, and timestamp
    rid_seed = jcs_sha256(
        {
            "artifact_id": art_id,
            "engine": engine,
            "started": sandbox_result.started_at_utc,
            "stdout_sha256": sandbox_result.stdout_sha256,
            "stderr_sha256": sandbox_result.stderr_sha256,
            "status": status,
        }
    )
    receipt_id = f"rcpt_{rid_seed[:24]}"

    os_arch = f"{platform.system()}-{platform.release()}-{platform.machine()}"

    receipt: Dict[str, Any] = {
        "schema_version": "1.0.0",
        "receipt_id": receipt_id,
        "artifact_id": art_id,
        "artifact_content_sha256": art_content_sha,
        "artifact_record_sha256": art_record_sha,
        "toolchain_locks_sha256": tc_locks_sha,
        "environment_digest": env_digest,
        "verifier": {
            "engine": engine,
            "version": engine_version,
            "binary_sha256": engine_binary_sha256,
            "harness_binary_sha256": compute_harness_binary_sha256(),
            "os_kernel_arch": os_arch,
            "corroborating_receipt_ids": list(corroborating_receipt_ids),
            "verifier_challenge_seeds": list(verifier_challenge_seeds),
        },
        "sandbox": sandbox_result.to_sandbox_metadata(),
        "execution": sandbox_result.to_execution_metadata(),
        "verdict": {
            "status": status,
            "epistemic_ceiling": epistemic_ceiling,
            "error_codes": list(dict.fromkeys(error_codes)),
            "machine_checks": machine_checks,
        },
        "signature": {
            "algorithm": "Ed25519",
            "canonicalization": "RFC8785-JCS",
            "key_id": keypair.key_id,
            "signed_payload_sha256": "0" * 64,
            "sig_hex": "0" * 128,
        },
    }

    payload_bytes = jcs_canonical_bytes(_signing_payload_view(receipt))
    payload_sha = sha256_bytes(payload_bytes)
    sig_hex = keypair.sign_bytes(payload_bytes)
    receipt["signature"]["signed_payload_sha256"] = payload_sha
    receipt["signature"]["sig_hex"] = sig_hex

    validate_object(receipt, "execution-receipt-v1.json")
    return receipt


def verify_receipt(
    receipt: Dict[str, Any],
    *,
    trusted_public_keys: Dict[str, bytes],
    artifact: Optional[Dict[str, Any]] = None,
    require_verified_verdict: bool = True,
    expected_harness_sha256: Optional[str] = None,
) -> None:
    """Independently verify an ExecutionReceipt using ONLY public keys (zero shared secrets!).

    Checks:
    1. Strict JSON Schema 2020-12 compliance (`execution-receipt-v1.json`)
    2. Algorithm == Ed25519 (rejects HMAC/symmetric schemes) & key_id in `trusted_public_keys`
    3. Recomputed RFC 8785 JCS SHA-256 matches `signature.signed_payload_sha256`
    4. Ed25519 signature verifies over exact canonical payload bytes
    5. Sandbox invariants: zero `escape_violations_detected`, zero `external_api_calls`,
       `network_egress == "BLOCKED"`, `status != "SANDBOX_VIOLATION"`
    6. If `artifact` provided: exact match on `artifact_id`, `artifact_content_sha256`,
       `artifact_record_sha256`, `toolchain_locks_sha256`, and `environment_digest`
    """
    try:
        validate_object(receipt, "execution-receipt-v1.json")
    except VerificationError as exc:
        raise VerificationError(
            ERR_FORGED_RECEIPT,
            f"ExecutionReceipt failed schema validation: {exc.message}",
            exc.details,
        ) from exc

    sig = receipt["signature"]
    if sig["algorithm"] != "Ed25519" or sig["canonicalization"] != "RFC8785-JCS":
        raise VerificationError(
            ERR_FORGED_RECEIPT,
            f"Unsupported receipt signature algorithm/canonicalization: {sig['algorithm']}/{sig['canonicalization']}",
        )

    kid = sig["key_id"]
    if kid not in trusted_public_keys:
        raise VerificationError(
            ERR_FORGED_RECEIPT,
            f"Untrusted or unknown signing key_id: {kid!r}",
        )

    payload_bytes = jcs_canonical_bytes(_signing_payload_view(receipt))
    recomputed_sha = sha256_bytes(payload_bytes)
    if recomputed_sha != sig["signed_payload_sha256"]:
        raise VerificationError(
            ERR_FORGED_RECEIPT,
            f"Receipt payload tampered: signed_payload_sha256 mismatch "
            f"(expected {sig['signed_payload_sha256']}, recomputed {recomputed_sha})",
        )

    try:
        sig_bytes = bytes.fromhex(sig["sig_hex"])
    except ValueError as exc:
        raise VerificationError(ERR_FORGED_RECEIPT, "Invalid hex encoding in sig_hex") from exc

    if not ed25519_verify(trusted_public_keys[kid], payload_bytes, sig_bytes):
        raise VerificationError(
            ERR_FORGED_RECEIPT,
            f"Ed25519 signature verification FAILED for receipt {receipt['receipt_id']}",
        )

    sbx = receipt["sandbox"]
    if sbx.get("escape_violations_detected") or receipt["verdict"]["status"] == "SANDBOX_VIOLATION":
        raise VerificationError(
            ERR_SANDBOX_VIOLATION,
            f"Receipt {receipt['receipt_id']} recorded sandbox escape violations: {sbx.get('escape_violations_detected')}",
        )
    if sbx.get("external_api_calls"):
        raise VerificationError(
            ERR_SANDBOX_VIOLATION,
            f"Receipt {receipt['receipt_id']} recorded unauthorized external API calls",
        )
    enforced = sbx.get("enforced_limits") or {}
    if not enforced.get("network") or not enforced.get("default_deny_fs"):
        raise VerificationError(
            ERR_SANDBOX_VIOLATION,
            f"Receipt {receipt['receipt_id']} lacks mandatory sandbox confinement (network={enforced.get('network')}, default_deny_fs={enforced.get('default_deny_fs')})",
        )
    iso_mech = str(sbx.get("isolation_mechanism") or "")
    if iso_mech != "none-static-precheck" and receipt["verdict"]["status"] == "VERIFIED":
        req_lim = ["cpu", "fsize", "nofile"]
        if iso_mech in ("rootless-oci-seccomp", "oci-docker-seccomp-cgroups", "oci-docker-cgroups-rlimit", "nsjail"):
            req_lim.extend(["memory", "pids", "mount_namespace"])
        elif iso_mech in ("bubblewrap-namespaces-rlimit", "bubblewrap-seccomp"):
            req_lim.append("mount_namespace")
        missing_lim = [k for k in req_lim if not enforced.get(k)]
        if missing_lim:
            raise VerificationError(
                ERR_SANDBOX_VIOLATION,
                f"VERIFIED receipt {receipt['receipt_id']} under {iso_mech!r} missing enforced OS limits: {missing_lim}",
            )
    if expected_harness_sha256 is not None:
        actual_hsha = str((receipt.get("verifier") or {}).get("harness_binary_sha256") or "").strip().lower()
        if actual_hsha != str(expected_harness_sha256).strip().lower():
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Receipt {receipt['receipt_id']} harness_binary_sha256 mismatch (got {actual_hsha!r}, expected {expected_harness_sha256!r})",
            )

    if artifact is not None:
        if receipt["artifact_id"] != artifact["artifact_id"]:
            raise VerificationError(
                ERR_FORGED_RECEIPT,
                f"Receipt artifact_id {receipt['artifact_id']} does not match {artifact['artifact_id']}",
            )
        actual_content_sha = compute_manifest_content_sha256(artifact["artifact_manifest"]["files"])
        if receipt["artifact_content_sha256"] != actual_content_sha:
            raise VerificationError(
                ERR_HASH_MISMATCH,
                f"Receipt artifact_content_sha256 mismatch: receipt={receipt['artifact_content_sha256']} vs artifact={actual_content_sha}",
            )
        actual_record_sha = artifact_record_sha256(artifact)
        if receipt["artifact_record_sha256"] != actual_record_sha:
            raise VerificationError(
                ERR_HASH_MISMATCH,
                f"Receipt artifact_record_sha256 mismatch: receipt={receipt['artifact_record_sha256']} vs artifact={actual_record_sha}",
            )
        actual_tc_sha = compute_toolchain_locks_sha256(artifact["artifact_manifest"]["toolchain_locks"])
        if receipt["toolchain_locks_sha256"] != actual_tc_sha:
            raise VerificationError(
                ERR_TOOLCHAIN_MISMATCH,
                f"Receipt toolchain_locks_sha256 mismatch: receipt={receipt['toolchain_locks_sha256']} vs artifact={actual_tc_sha}",
            )
        if receipt["environment_digest"] != artifact["artifact_manifest"]["environment_digest"]:
            raise VerificationError(
                ERR_TOOLCHAIN_MISMATCH,
                f"Receipt environment_digest mismatch: receipt={receipt['environment_digest']} vs artifact={artifact['artifact_manifest']['environment_digest']}",
            )

    if require_verified_verdict and receipt["verdict"]["status"] != "VERIFIED":
        raise VerificationError(
            receipt["verdict"]["error_codes"][0] if receipt["verdict"]["error_codes"] else ERR_FORGED_RECEIPT,
            f"Receipt {receipt['receipt_id']} verdict is {receipt['verdict']['status']}, not VERIFIED",
        )
