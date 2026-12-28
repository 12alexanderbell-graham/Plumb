"""Command-line interface for OpenClose Plumb (`python3 -m plumb_engine.cli`).

Exposes subcommands to verify Lean 4, symbolic, and empirical artifacts, inspect Lean targets and environments, generate keypairs, and verify SQLite ledger hash chains.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Dict, List, Optional

from plumb_engine.crypto import Ed25519Keypair, crypto_backend_name, self_test_rfc8032


def _load_json(path: str) -> Dict[str, Any]:
    return json.loads(Path(path).read_text(encoding="utf-8"))


def _load_or_gen_keypair(
    seed_hex: Optional[str],
    key_id: str,
    seed_file: Optional[str] = None,
) -> Ed25519Keypair:
    import os as _os
    if seed_hex and _os.environ.get("OPENCLOSE_ALLOW_ARGV_SECRETS", "").strip().lower() not in ("1", "true", "yes"):
        raise PermissionError(
            "--key-seed-hex on process argv is forbidden by default (exposes secret seed in `ps`); "
            "use --key-seed-file <path|-> instead (or set OPENCLOSE_ALLOW_ARGV_SECRETS=1 strictly for isolated local debugging)"
        )
    resolved_seed = seed_hex
    if not resolved_seed and seed_file:
        if seed_file == "-":
            import sys as _sys
            resolved_seed = _sys.stdin.read().strip()
        else:
            resolved_seed = Path(seed_file).read_text(encoding="utf-8").strip()
    if resolved_seed:
        return Ed25519Keypair.from_seed(bytes.fromhex(resolved_seed), key_id=key_id)
    return Ed25519Keypair.generate(key_id=key_id)


def _load_trusted_keyring(path_str: str) -> Dict[str, Any]:
    """Load an external out-of-band keyring JSON (pubkey-only or separated_keyring format, including `group` & `group_bindings`)."""
    raw = json.loads(Path(path_str).read_text(encoding="utf-8"))
    out: Dict[str, Any] = {
        "verifier": {},
        "auditor": {},
        "prosecutor": {},
        "owner": {},
        "group": {},
    }
    group_bindings: Dict[str, str] = {}
    if not isinstance(raw, dict):
        raise ValueError("trusted keyring JSON must be an object")
    role_map = {
        "verifier": "verifier",
        "auditor": "auditor",
        "secondary_auditor": "auditor",
        "prosecutor": "prosecutor",
        "owner": "owner",
        "group": "group",
    }
    for rkey, entry in raw.items():
        rk_low = str(rkey).strip().lower()
        if rk_low == "group_bindings" and isinstance(entry, dict):
            for bk, bv in entry.items():
                if isinstance(bv, str) and bv.strip():
                    group_bindings[str(bk)] = bv.strip()
            continue
        norm_role = role_map.get(rk_low)
        if norm_role is None:
            continue
        if isinstance(entry, dict) and ("key_id" in entry or "pubkey_hex" in entry or "public_key_hex" in entry or "seed_hex" in entry):
            kid = str(entry.get("key_id") or "").strip()
            pk_hex = str(entry.get("pubkey_hex") or entry.get("public_key_hex") or "").strip()
            s_hex = str(entry.get("seed_hex") or "").strip()
            if not pk_hex and len(s_hex) == 64:
                pk_hex = Ed25519Keypair.from_seed(bytes.fromhex(s_hex), key_id=kid or norm_role).public_key_hex
            if kid and len(pk_hex) == 64:
                out[norm_role][kid] = bytes.fromhex(pk_hex)
                if norm_role == "group" and entry.get("private_group_id"):
                    group_bindings[kid] = str(entry["private_group_id"]).strip()
        elif isinstance(entry, dict):
            for kid, val in entry.items():
                if isinstance(val, str) and len(val.strip()) == 64:
                    out[norm_role][str(kid)] = bytes.fromhex(val.strip())
                elif norm_role == "group" and isinstance(val, dict):
                    for sub_kid, sub_hex in val.items():
                        if isinstance(sub_hex, str) and len(sub_hex.strip()) == 64:
                            out["group"][str(sub_kid)] = bytes.fromhex(sub_hex.strip())
                            group_bindings[str(sub_kid)] = str(kid)
    out["group_bindings"] = group_bindings
    return out


def _emit_out(data: Any, out_path: Optional[str]) -> None:
    text = json.dumps(data, indent=2, sort_keys=True)
    if out_path:
        p = Path(out_path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)


def _rcpt_exit_code(rcpt: Dict[str, Any]) -> int:
    return 0 if rcpt.get("verdict", {}).get("status") == "VERIFIED" else 1


def _add_key_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("--key-seed-hex", default=None, help="Optional 32-byte hex Ed25519 signing seed (prefer --key-seed-file to keep secrets off argv)")
    p.add_argument("--key-seed-file", default=None, help="Path to 0600 file containing 32-byte hex Ed25519 signing seed (or '-' for stdin)")
    p.add_argument("--key-id", default="openclose-cli-harness-v2", help="Signing key_id")
    p.add_argument("--out", default=None, help="Optional output JSON file path (default: stdout)")


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="plumb",
        description="Plumb — Adversarial-Hardened Formal & Computational Proof Verifier",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_chk = sub.add_parser("check", help="Zero-boilerplate check of a Lean 4 file (3 kernels + vacuity + div_zero + unused-hyp audit)")
    p_chk.add_argument("file", help="Path to a .lean proof file")
    p_chk.add_argument("--target", action="append", default=[], dest="targets", help="Target theorem name(s) (repeatable; omit to auto-detect all theorems)")
    p_chk.add_argument("--witness", action="append", default=[], dest="witnesses", help="Optional non-vacuity witness mapping `target:witness_decl` (repeatable)")
    p_chk.add_argument("--axiom-profile", choices=["PURE_CONSTRUCTIVE", "STANDARD_CLASSICAL"], default="STANDARD_CLASSICAL")
    p_chk.add_argument("--role", choices=["FULL_TARGET", "HELPER_SUBLEMMA", "COUNTEREXAMPLE"], default="FULL_TARGET")
    p_chk.add_argument("--wall-timeout", type=int, default=None, help="Optional per-step wall timeout in seconds")
    p_chk.add_argument("--json", action="store_true", help="Emit full machine-readable verdict JSON")

    sub.add_parser("selftest-crypto", help="Run RFC 8032 Ed25519 + RFC 8785 JCS + OpenSSL backend self-test")

    p_val = sub.add_parser("validate-schema", help="Validate a JSON object against an OpenClose Draft 2020-12 schema")
    p_val.add_argument("--schema", required=True, help="Schema filename (e.g., checked-artifact-v1.json)")
    p_val.add_argument("--file", required=True, help="Path to JSON file")
    p_val.add_argument("--reject-self-attestation", action="store_true")

    p_rcpt = sub.add_parser("verify-receipt", help="Verify an Ed25519-signed ExecutionReceipt JSON file")
    p_rcpt.add_argument("--receipt", required=True, help="Path to receipt JSON")
    p_rcpt.add_argument("--pubkey-hex", required=True, help="32-byte Ed25519 public key hex")
    p_rcpt.add_argument("--artifact", default=None, help="Optional CheckedArtifact JSON to cross-verify")
    p_rcpt.add_argument("--allow-non-verified", action="store_true")

    p_s0 = sub.add_parser("stage0-screen", help="Run Stage-0 offline hazard & normative-taint screener")
    p_s0.add_argument("--artifact", required=True, help="Path to CheckedArtifact JSON")
    p_s0.add_argument("--artifact-root", required=True, help="Root directory containing manifest files")
    p_s0.add_argument("--question", default=None, help="Optional OriginalQuestion JSON")
    p_s0.add_argument("--formalization", default=None, help="Optional Formalization JSON")
    _add_key_args(p_s0)

    p_lean = sub.add_parser("verify-lean", help="Verify MATH_CS_1A Lean 4.35 artifact (lean + leanchecker + nanoda + PlumbKernelTcb + PlumbInspect)")
    p_lean.add_argument("--question", required=True, help="Path to OriginalQuestion JSON")
    p_lean.add_argument("--formalization", required=True, help="Path to Formalization JSON")
    p_lean.add_argument("--artifact", required=True, help="Path to CheckedArtifact JSON")
    p_lean.add_argument("--artifact-root", required=True, help="Root directory containing .lean files")
    p_lean.add_argument("--lean-verification-mode", choices=["STRICT_STATIC_SANDBOX", "AIRGAPPED_OCI_KERNEL"], default="STRICT_STATIC_SANDBOX")
    p_lean.add_argument("--allow-airgapped-seatbelt-host-lean", action="store_true", help="Permit zero-network Seatbelt/bwrap host Lean in AIRGAPPED_OCI_KERNEL mode")
    p_lean.add_argument("--wall-timeout", type=int, default=None, help="Optional per-step wall timeout in seconds (Mathlib-scale proofs)")
    p_lean.add_argument("--cpu-limit", type=int, default=None, help="Optional per-step CPU rlimit in seconds (Mathlib-scale proofs)")
    p_lean.add_argument("--memory-mb", type=int, default=None, help="Optional per-step memory cap in MB")
    _add_key_args(p_lean)

    p_linsp = sub.add_parser("inspect-lean-target", help="Single-compile 3-kernel extraction of PP_ALL + transitive_closure_sha256 for Lean targets")
    p_linsp.add_argument("--file", action="append", required=True, dest="files", help="Relative .lean file path inside --artifact-root (repeatable; primary last)")
    p_linsp.add_argument("--artifact-root", default=".", help="Root directory containing the .lean files (default: cwd)")
    p_linsp.add_argument("--target", action="append", default=[], dest="targets", help="Target declaration FQN to extract (repeatable; omit to inspect all user decls)")
    p_linsp.add_argument("--permitted-axiom", action="append", default=[], dest="permitted_axioms", help="Optional explicit permitted custom axiom (`Name : <type>`)")
    p_linsp.add_argument("--wall-timeout", type=int, default=None, help="Optional per-step wall timeout in seconds")
    p_linsp.add_argument("--cpu-limit", type=int, default=None, help="Optional per-step CPU rlimit in seconds")
    p_linsp.add_argument("--memory-mb", type=int, default=None, help="Optional per-step memory cap in MB")
    p_linsp.add_argument("--prepin-only", action="store_true", help="Fast TCB pre-pin extraction (skip duplicate 2nd/3rd kernel & lint passes when verify-lean runs immediately next)")
    p_linsp.add_argument("--fast-scratch", action="store_true", help="Inner-loop scratch theorem check (runs PlumbCstGate + lean -o + PlumbKernelTcb + PlumbInspect; skips 2nd/3rd kernel replays until submit_to_plumb)")
    p_linsp.add_argument("--out", default=None, help="Optional output JSON file path (default: stdout)")

    p_lenv = sub.add_parser("lean-env", help="Print resolved Lean 4.35 binary paths and Mathlib/Checked LEAN_PATH as JSON")
    p_lenv.add_argument("--out", default=None, help="Optional output JSON file path (default: stdout)")

    p_m1b = sub.add_parser("verify-math-1b", help="Verify MATH_CS_1B exact certificate (compiled C lrat-check / SOS / CAS / SAT / Arb)")
    p_m1b.add_argument("--question", required=True)
    p_m1b.add_argument("--formalization", required=True)
    p_m1b.add_argument("--artifact", required=True)
    p_m1b.add_argument("--artifact-root", required=True)
    p_m1b.add_argument("--verified-bridge-id", action="append", default=[], help="Verified MATH_CS_1A bridge artifact_id (repeatable)")
    p_m1b.add_argument("--no-oci", action="store_true", help="Force strict Seatbelt instead of OCI container for encoders")
    _add_key_args(p_m1b)

    p_phys = sub.add_parser("verify-physics", help="Verify PHYSICS artifact (SI/angle dims, IC symmetry challenge, MMS/dual-solver, FLINT/Arb)")
    p_phys.add_argument("--artifact", required=True)
    p_phys.add_argument("--artifact-root", required=True)
    p_phys.add_argument("--question", default=None, help="Optional OriginalQuestion JSON")
    p_phys.add_argument("--formalization", default=None, help="Optional Formalization JSON")
    p_phys.add_argument("--no-oci", action="store_true", help="Force strict Seatbelt instead of OCI container")
    _add_key_args(p_phys)

    p_chem = sub.add_parser("verify-chemistry", help="Verify CHEMISTRY artifact (RDKit SMILES/InChIKey/stoichiometry + XYZ/CIF/JCAMP-DX)")
    p_chem.add_argument("--artifact", required=True)
    p_chem.add_argument("--artifact-root", required=True)
    p_chem.add_argument("--question", default=None, help="Optional OriginalQuestion JSON")
    p_chem.add_argument("--formalization", default=None, help="Optional Formalization JSON")
    _add_key_args(p_chem)

    p_bio = sub.add_parser("verify-biology", help="Verify BIOLOGY artifact (raw CSV pseudobulk, K=5 challenge seeds, Ed25519 TSA commitment)")
    p_bio.add_argument("--artifact", required=True)
    p_bio.add_argument("--artifact-root", required=True)
    p_bio.add_argument("--question", default=None, help="Optional OriginalQuestion JSON")
    p_bio.add_argument("--formalization", default=None, help="Optional Formalization JSON")
    p_bio.add_argument("--tsa-pubkey", action="append", default=[], help="Trusted TSA key as key_id:64hex")
    p_bio.add_argument("--no-oci", action="store_true")
    _add_key_args(p_bio)

    p_b6 = sub.add_parser("verify-b6e6", help="Verify B6/E6 artifact (OCI-isolated Layer-A ETL, table-verified Layer-B, Layer-C normative firewall)")
    p_b6.add_argument("--artifact", required=True)
    p_b6.add_argument("--artifact-root", required=True)
    p_b6.add_argument("--stage0-receipt", default=None)
    p_b6.add_argument("--question", default=None, help="Optional OriginalQuestion JSON for Layer-C normative firewall")
    p_b6.add_argument("--formalization", default=None, help="Optional Formalization JSON for Layer-C normative firewall")
    p_b6.add_argument("--no-oci", action="store_true")
    _add_key_args(p_b6)

    p_insp = sub.add_parser("store-inspect", help="Inspect a persistent append-only SQLite ScientificRecordStore")
    p_insp.add_argument("--db", required=True, help="Path to SQLite store database")

    p_chain = sub.add_parser("store-verify-chain", help="Cryptographically verify SQLite store & audit_chain.jsonl integrity")
    p_chain.add_argument("--db", required=True, help="Path to SQLite store database")
    p_chain.add_argument("--audit-log", default=None, help="Optional path to audit_chain.jsonl")
    p_chain.add_argument("--head-checkpoint", default=None, help="Optional path to external signed ledger_head.sig.json checkpoint")
    p_chain.add_argument(
        "--trusted-keyring",
        default=None,
        help="Optional path to external out-of-band trusted keyring JSON to pin public keys (prevents self-referential DB-key trust)",
    )

    args = parser.parse_args(argv)

    if args.cmd == "check":
        import re
        import shutil
        import tempfile
        from engines.lean_verifier import verify_lean_artifact
        from plumb_engine.crypto import Ed25519Keypair
        from plumb_engine.models import (
            build_file_manifest_entries,
            make_checked_artifact,
            make_formalization,
            make_original_question,
        )
        from plumb_engine.provenance import compute_environment_digest, make_real_toolchain_lock
        from plumb_engine.sandbox import SandboxConfig

        lean_path = Path(args.file).resolve()
        if not lean_path.is_file():
            print(f"ERROR: file not found: {lean_path}", file=sys.stderr)
            return 2
        src_text = lean_path.read_text(encoding="utf-8")
        targets = list(args.targets or [])
        if not targets:
            targets = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)", src_text, flags=re.M)
        if not targets:
            print(f"ERROR: no theorem/lemma declarations found in {lean_path} (pass --target explicitly)", file=sys.stderr)
            return 2

        nv_wits = []
        for wspec in (args.witnesses or []):
            if ":" not in wspec:
                print(f"ERROR: --witness must be `target:witness_decl`, got {wspec!r}", file=sys.stderr)
                return 2
            t_decl, w_decl = wspec.split(":", 1)
            nv_wits.append({"target_declaration": t_decl.strip(), "witness_declaration": w_decl.strip()})

        kp = Ed25519Keypair.generate(key_id="plumb-cli-check")
        sbx_cfg = None
        if args.wall_timeout:
            sbx_cfg = SandboxConfig(
                cpu_limit_sec=max(30, int(args.wall_timeout)),
                wall_timeout_sec=max(30, int(args.wall_timeout)),
                memory_limit_mb=6144,
                allow_lean_toolchain=True,
            )
        with tempfile.TemporaryDirectory(prefix="plumb_check_") as td:
            td_p = Path(td)
            rel_name = lean_path.name
            shutil.copy2(lean_path, td_p / rel_name)
            q = make_original_question(verbatim_text=f"plumb check {rel_name}", domain_categories=["MATH_CS"])
            f = make_formalization(
                question_id=q["question_id"],
                question_revision=1,
                envelope_category="MATH_CS",
                sub_envelope="MATH_CS_1A",
                epistemic_classes=["FORMAL_DEDUCTION"],
                statement_representation=", ".join(targets),
                expected_target_declarations=targets,
            )
            art = make_checked_artifact(
                question_id=q["question_id"],
                question_revision=1,
                formalization_id=f["formalization_id"],
                formalization_revision=1,
                envelope_category="MATH_CS",
                sub_envelope="MATH_CS_1A",
                epistemic_classes=["FORMAL_DEDUCTION"],
                closure_role=args.role,
                files=build_file_manifest_entries(td_p, [(rel_name, "proof")]),
                toolchain_locks=[make_real_toolchain_lock("lean4", "4.35.0")],
                environment_digest=compute_environment_digest(),
                assumptions_ledger=[],
                support_sets=[],
                domain_input={
                    "prover": "lean4",
                    "requested_axiom_profile": args.axiom_profile,
                    "build_config_kind": "DECLARATIVE_LOCKED_TOML_ONLY",
                    "target_declarations": [{"fully_qualified_name": t, "declaration_role": "MAIN_CLAIM"} for t in targets],
                    "non_vacuity_witnesses": nv_wits,
                    "necessity_witnesses": [],
                },
            )
            rcpt = verify_lean_artifact(
                keypair=kp,
                question=q,
                formalization=f,
                artifact=art,
                artifact_root=td_p,
                sandbox_config=sbx_cfg,
                require_exact_target_match=False,
            )
        v = rcpt["verdict"]
        if args.json:
            print(json.dumps(v, indent=2))
        else:
            mc = v.get("machine_checks") or {}
            print(f"File:    {lean_path}")
            print(f"Targets: {', '.join(targets)}")
            print(f"Status:  {v.get('status')}  (ceiling={v.get('epistemic_ceiling')})")
            print(f"Kernels: lean_compile={mc.get('lean_compile_exit')}  leanchecker={mc.get('leanchecker_passed')}  nanoda={mc.get('nanoda_passed')}")
            if v.get("error_codes"):
                print(f"Errors:  {', '.join(v['error_codes'])}")
            for fnd in (v.get("findings") or [])[:5]:
                print(f"  - {fnd}")
        return _rcpt_exit_code(rcpt)

    if args.cmd == "selftest-crypto":
        self_test_rfc8032()
        print(f"OK: RFC 8032 Ed25519 + RFC 8785 JCS self-test passed (backend={crypto_backend_name()})")
        return 0

    if args.cmd == "validate-schema":
        from plumb_engine.schemas import validate_object
        data = _load_json(args.file)
        validate_object(data, args.schema, reject_self_attestation=args.reject_self_attestation)
        print(f"OK: {args.file} conforms to {args.schema}")
        return 0

    if args.cmd == "verify-receipt":
        from plumb_engine.receipts import verify_receipt
        rcpt = _load_json(args.receipt)
        art = _load_json(args.artifact) if args.artifact else None
        kid = rcpt["signature"]["key_id"]
        verify_receipt(
            rcpt,
            trusted_public_keys={kid: bytes.fromhex(args.pubkey_hex)},
            artifact=art,
            require_verified_verdict=not args.allow_non_verified,
        )
        st = rcpt["verdict"]["status"]
        ceil = rcpt["verdict"]["epistemic_ceiling"]
        print(f"OK: ExecutionReceipt {rcpt['receipt_id']} verified (status={st}, ceiling={ceil})")
        return 0

    if args.cmd == "stage0-screen":
        from plumb_engine.stage0 import run_stage0_screener
        kp = _load_or_gen_keypair(args.key_seed_hex, args.key_id, args.key_seed_file)
        art = _load_json(args.artifact)
        q = _load_json(args.question) if args.question else None
        form = _load_json(args.formalization) if args.formalization else None
        rcpt = run_stage0_screener(
            keypair=kp,
            artifact=art,
            artifact_root=Path(args.artifact_root),
            question=q,
            formalization=form,
        )
        _emit_out({"public_key_hex": kp.public_key_hex, "receipt": rcpt}, args.out)
        return _rcpt_exit_code(rcpt)

    if args.cmd == "verify-lean":
        from engines.lean_verifier import verify_lean_artifact
        from plumb_engine.sandbox import SandboxConfig
        kp = _load_or_gen_keypair(args.key_seed_hex, args.key_id, args.key_seed_file)
        sbx_cfg = None
        if args.wall_timeout or args.cpu_limit or args.memory_mb:
            sbx_cfg = SandboxConfig(
                cpu_limit_sec=max(30, int(args.cpu_limit or args.wall_timeout or 180)),
                wall_timeout_sec=max(30, int(args.wall_timeout or 240)),
                memory_limit_mb=max(2048, int(args.memory_mb or 6144)),
                allow_lean_toolchain=True,
            )
        rcpt = verify_lean_artifact(
            keypair=kp,
            question=_load_json(args.question),
            formalization=_load_json(args.formalization),
            artifact=_load_json(args.artifact),
            artifact_root=Path(args.artifact_root),
            sandbox_config=sbx_cfg,
            require_exact_target_match=True,
            lean_verification_mode=args.lean_verification_mode,
            allow_airgapped_seatbelt_for_host_lean=bool(args.allow_airgapped_seatbelt_host_lean),
        )
        _emit_out({"public_key_hex": kp.public_key_hex, "receipt": rcpt}, args.out)
        return _rcpt_exit_code(rcpt)

    if args.cmd == "inspect-lean-target":
        from engines.lean_verifier import inspect_lean_targets
        from plumb_engine.sandbox import SandboxConfig
        sbx_cfg = None
        if args.wall_timeout or args.cpu_limit or args.memory_mb:
            sbx_cfg = SandboxConfig(
                cpu_limit_sec=max(30, int(args.cpu_limit or args.wall_timeout or 180)),
                wall_timeout_sec=max(30, int(args.wall_timeout or 240)),
                memory_limit_mb=max(2048, int(args.memory_mb or 6144)),
                allow_lean_toolchain=True,
            )
        res = inspect_lean_targets(
            lean_files=args.files,
            artifact_root=Path(args.artifact_root),
            target_declarations=args.targets or None,
            permitted_custom_axioms=args.permitted_axioms or (),
            sandbox_config=sbx_cfg,
            prepin_only=bool(args.prepin_only),
            skip_extra_kernels_for_scratch=bool(args.fast_scratch),
        )
        _emit_out(res, args.out)
        return 0 if res.get("ok") else 1

    if args.cmd == "lean-env":
        from engines.lean_verifier import get_lean_environment_info
        res = get_lean_environment_info()
        _emit_out(res, args.out)
        return 0

    if args.cmd == "verify-math-1b":
        from engines.exact_symbolic_verifier import verify_math_1b_artifact
        kp = _load_or_gen_keypair(args.key_seed_hex, args.key_id, args.key_seed_file)
        rcpt = verify_math_1b_artifact(
            keypair=kp,
            question=_load_json(args.question),
            formalization=_load_json(args.formalization),
            artifact=_load_json(args.artifact),
            artifact_root=Path(args.artifact_root),
            verified_bridge_ids=list(args.verified_bridge_id or []),
            prefer_oci=not args.no_oci,
        )
        _emit_out({"public_key_hex": kp.public_key_hex, "receipt": rcpt}, args.out)
        return _rcpt_exit_code(rcpt)

    if args.cmd == "verify-physics":
        from engines.empirical_interval_verifier import verify_interval_enclosure, verify_physics_numerics
        from engines.exact_symbolic_verifier import verify_physics_dimensions_and_symmetries
        kp = _load_or_gen_keypair(args.key_seed_hex, args.key_id, args.key_seed_file)
        art = _load_json(args.artifact)
        q_p = _load_json(args.question) if args.question else None
        f_p = _load_json(args.formalization) if args.formalization else None
        root = Path(args.artifact_root)
        use_oci = not args.no_oci
        di_p = art.get("domain_input") or {}
        nspec_p = di_p.get("numerical_spec") or {}
        nmode_p = str(nspec_p.get("mode") or "NONE")
        enc_p = nspec_p.get("enclosure_certificate_path")
        r_dim = verify_physics_dimensions_and_symmetries(
            keypair=kp, artifact=art, artifact_root=root, question=q_p, formalization=f_p, prefer_oci=use_oci
        )
        rcpts = [r_dim]
        if nmode_p not in ("NONE", "RIGOROUS_ENCLOSURE") or di_p.get("empirical_calibration_spec") is not None:
            rcpts.append(verify_physics_numerics(keypair=kp, artifact=art, artifact_root=root, question=q_p, formalization=f_p, prefer_oci=use_oci))
        if enc_p or nmode_p == "RIGOROUS_ENCLOSURE":
            rcpts.append(verify_interval_enclosure(keypair=kp, artifact=art, artifact_root=root, certificate_rel_path=str(enc_p or ""), question=q_p, formalization=f_p, prefer_oci=use_oci))
        _emit_out({"public_key_hex": kp.public_key_hex, "receipts": rcpts}, args.out)
        return 0 if all(_rcpt_exit_code(r) == 0 for r in rcpts) else 1

    if args.cmd == "verify-chemistry":
        from engines.empirical_interval_verifier import verify_chemistry_manifest_and_assay
        from engines.exact_symbolic_verifier import verify_chemistry_identity_and_stoichiometry
        kp = _load_or_gen_keypair(args.key_seed_hex, args.key_id, args.key_seed_file)
        art = _load_json(args.artifact)
        q_c = _load_json(args.question) if args.question else None
        f_c = _load_json(args.formalization) if args.formalization else None
        root = Path(args.artifact_root)
        di_c = art.get("domain_input") or {}
        r_st = verify_chemistry_identity_and_stoichiometry(keypair=kp, artifact=art, artifact_root=root, question=q_c, formalization=f_c)
        rcpts = [r_st]
        if di_c.get("computational_spec") is not None or di_c.get("experimental_assay_spec") is not None:
            rcpts.append(verify_chemistry_manifest_and_assay(keypair=kp, artifact=art, artifact_root=root, question=q_c, formalization=f_c))
        _emit_out({"public_key_hex": kp.public_key_hex, "receipts": rcpts}, args.out)
        return 0 if all(_rcpt_exit_code(r) == 0 for r in rcpts) else 1

    if args.cmd == "verify-biology":
        from engines.empirical_interval_verifier import verify_biology_artifact
        kp = _load_or_gen_keypair(args.key_seed_hex, args.key_id, args.key_seed_file)
        tsa_keys: Dict[str, bytes] = {}
        for item in args.tsa_pubkey:
            kid, pk_hex = item.split(":", 1)
            tsa_keys[kid] = bytes.fromhex(pk_hex)
        rcpt = verify_biology_artifact(
            keypair=kp,
            artifact=_load_json(args.artifact),
            artifact_root=Path(args.artifact_root),
            trusted_tsa_public_keys=tsa_keys or None,
            question=_load_json(args.question) if args.question else None,
            formalization=_load_json(args.formalization) if args.formalization else None,
            prefer_oci=not args.no_oci,
        )
        _emit_out({"public_key_hex": kp.public_key_hex, "receipt": rcpt}, args.out)
        return _rcpt_exit_code(rcpt)

    if args.cmd == "verify-b6e6":
        from engines.empirical_interval_verifier import verify_b6e6_artifact
        kp = _load_or_gen_keypair(args.key_seed_hex, args.key_id, args.key_seed_file)
        s0 = _load_json(args.stage0_receipt) if args.stage0_receipt else None
        q = _load_json(args.question) if args.question else None
        form = _load_json(args.formalization) if args.formalization else None
        rcpt = verify_b6e6_artifact(
            keypair=kp,
            artifact=_load_json(args.artifact),
            artifact_root=Path(args.artifact_root),
            stage0_receipt=s0,
            question=q,
            formalization=form,
            prefer_oci=not args.no_oci,
        )
        _emit_out({"public_key_hex": kp.public_key_hex, "receipt": rcpt}, args.out)
        return _rcpt_exit_code(rcpt)

    if args.cmd == "store-inspect":
        from plumb_engine.store import ScientificRecordStore
        with ScientificRecordStore(db_path=Path(args.db), read_only=True) as store:
            _emit_out(store.summary(), None)
        return 0

    if args.cmd == "store-verify-chain":
        from plumb_engine.store import ScientificRecordStore
        alog = Path(args.audit_log) if args.audit_log else None
        hchk = Path(args.head_checkpoint) if args.head_checkpoint else None
        pinned = _load_trusted_keyring(args.trusted_keyring) if args.trusted_keyring else None
        with ScientificRecordStore(db_path=Path(args.db), audit_log_path=alog, head_checkpoint_path=hchk, read_only=True) as store:
            res = store.verify_audit_chain(pinned_public_keys=pinned)
            _emit_out(res, None)
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
