"""Core package for Plumb, OpenClose's deterministic scientific verification engine.

Re-exports the 7-object scientific record builders, cryptographic Ed25519 receipt signing, append-only SQLite store, sandbox runner, Stage-0 hazard screener, and correction propagator.
"""
from __future__ import annotations

import importlib
from typing import Any, Dict, Tuple

_LAZY_EXPORTS: Dict[str, Tuple[str, str]] = {
    "Ed25519Keypair": ("plumb_engine.crypto", "Ed25519Keypair"),
    "crypto_backend_name": ("plumb_engine.crypto", "crypto_backend_name"),
    "derive_challenge_seeds": ("plumb_engine.crypto", "derive_challenge_seeds"),
    "jcs_canonicalize": ("plumb_engine.crypto", "jcs_canonicalize"),
    "jcs_sha256": ("plumb_engine.crypto", "jcs_sha256"),
    "VerificationError": ("plumb_engine.errors", "VerificationError"),
    "artifact_record_sha256": ("plumb_engine.models", "artifact_record_sha256"),
    "build_file_manifest_entries": ("plumb_engine.models", "build_file_manifest_entries"),
    "check_question_closure_allowed": ("plumb_engine.models", "check_question_closure_allowed"),
    "check_question_refutation_allowed": ("plumb_engine.models", "check_question_refutation_allowed"),
    "make_checked_artifact": ("plumb_engine.models", "make_checked_artifact"),
    "make_disclosure_status": ("plumb_engine.models", "make_disclosure_status"),
    "make_formalization": ("plumb_engine.models", "make_formalization"),
    "make_novelty_and_significance": ("plumb_engine.models", "make_novelty_and_significance"),
    "make_original_question": ("plumb_engine.models", "make_original_question"),
    "make_target_correspondence": ("plumb_engine.models", "make_target_correspondence"),
    "verify_novelty_signature": ("plumb_engine.models", "verify_novelty_signature"),
    "verify_target_correspondence_signature": ("plumb_engine.models", "verify_target_correspondence_signature"),
    "DualLatticePropagator": ("plumb_engine.propagator", "DualLatticePropagator"),
    "compute_environment_digest": ("plumb_engine.provenance", "compute_environment_digest"),
    "make_real_toolchain_lock": ("plumb_engine.provenance", "make_real_toolchain_lock"),
    "emit_signed_receipt": ("plumb_engine.receipts", "emit_signed_receipt"),
    "verify_receipt": ("plumb_engine.receipts", "verify_receipt"),
    "SandboxConfig": ("plumb_engine.sandbox", "SandboxConfig"),
    "SandboxResult": ("plumb_engine.sandbox", "SandboxResult"),
    "run_in_oci_container": ("plumb_engine.sandbox", "run_in_oci_container"),
    "run_sandboxed": ("plumb_engine.sandbox", "run_sandboxed"),
    "validate_object": ("plumb_engine.schemas", "validate_object"),
    "enforce_private_group_egress": ("plumb_engine.stage0", "enforce_private_group_egress"),
    "run_stage0_screener": ("plumb_engine.stage0", "run_stage0_screener"),
    "ScientificRecordStore": ("plumb_engine.store", "ScientificRecordStore"),
}

__all__ = [
    "DualLatticePropagator",
    "Ed25519Keypair",
    "SandboxConfig",
    "SandboxResult",
    "ScientificRecordStore",
    "VerificationError",
    "artifact_record_sha256",
    "build_file_manifest_entries",
    "check_question_closure_allowed",
    "check_question_refutation_allowed",
    "compute_environment_digest",
    "crypto_backend_name",
    "derive_challenge_seeds",
    "emit_signed_receipt",
    "enforce_private_group_egress",
    "jcs_canonicalize",
    "jcs_sha256",
    "make_checked_artifact",
    "make_disclosure_status",
    "make_formalization",
    "make_novelty_and_significance",
    "make_original_question",
    "make_real_toolchain_lock",
    "make_target_correspondence",
    "run_in_oci_container",
    "run_sandboxed",
    "run_stage0_screener",
    "validate_object",
    "verify_novelty_signature",
    "verify_receipt",
    "verify_target_correspondence_signature",
]


def __getattr__(name: str) -> Any:
    spec = _LAZY_EXPORTS.get(name)
    if spec is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    mod_name, attr_name = spec
    val = getattr(importlib.import_module(mod_name), attr_name)
    globals()[name] = val
    return val


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
