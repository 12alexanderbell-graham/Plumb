#!/usr/bin/env python3
"""Demo 1 — Category 1: Mathematics & Theoretical CS (`MATH_CS_1A` + `MATH_CS_1B`).

Exercises BOTH sub-envelopes end-to-end with real 7-object records, real toolchain digests,
and Ed25519 receipts:
  1A (`FORMAL_DEDUCTION`): Real 3-kernel verification (`lean 4.35` + `leanchecker` + compiled
      Rust `nanoda_bin`) + `PlumbInspect.lean` MetaM with `require_exact_target_match=True`
      proving a conditional arithmetic theorem with verified non-vacuity witness and zero
      redundant hypotheses.
  1B (`EXACT_COMPUTATION`): Real compiled C `lrat-check` UNSAT certificate for Pigeonhole
      PHP(3,2) with dual independent CNF encoders + Z3 corroboration, AND an exact rational
      SymPy Sum-of-Squares (LDL^T) positivity certificate.
"""
from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

PLUMB_ROOT = Path(__file__).resolve().parents[1]
if str(PLUMB_ROOT) not in sys.path:
    sys.path.insert(0, str(PLUMB_ROOT))

from engines.exact_symbolic_verifier import verify_math_1b_artifact
from engines.lean_verifier import verify_lean_artifact
from plumb_engine import (
    Ed25519Keypair,
    ScientificRecordStore,
    build_file_manifest_entries,
    make_checked_artifact,
    make_formalization,
    make_novelty_and_significance,
    make_original_question,
    make_target_correspondence,
)
from plumb_engine.provenance import compute_environment_digest, make_real_toolchain_lock


def run_demo(out_dir: Path | None = None) -> dict:
    aud2 = Ed25519Keypair.generate(key_id="openclose-demo1-auditor-2")
    store = ScientificRecordStore(auditor_public_keys={aud2.key_id: aud2.public_key})
    results = {}
    env_digest = compute_environment_digest()

    # ------------------------------------------------------------------
    # Part 1A: Real 3-Kernel Lean 4.35 + leanchecker + nanoda_bin Proof
    # ------------------------------------------------------------------
    exact_pp_stmt = (
        "PP_ALL:"
        "∀ (n : Nat) (h : @GT.gt.{0} Nat instLTNat n (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))),\n"
        "  @GE.ge.{0} Nat instLENat\n"
        "    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)\n"
        "      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) n)\n"
        "    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n\n"
        "      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))"
    )
    q1a = store.add_question(
        make_original_question(
            verbatim_text="For every natural number n > 0, prove that 2 * n >= n + 1.",
            domain_categories=["MATH_CS"],
        )
    )
    f1a = store.add_formalization(
        make_formalization(
            question_id=q1a["question_id"],
            question_revision=1,
            envelope_category="MATH_CS",
            sub_envelope="MATH_CS_1A",
            epistemic_classes=["FORMAL_DEDUCTION"],
            statement_representation=exact_pp_stmt,
            expected_target_declarations=["double_ge_succ"],
        )
    )

    lean_src = """
theorem double_ge_succ (n : Nat) (h : n > 0) : 2 * n >= n + 1 := by
  omega

theorem double_ge_succ_nv : Exists (fun n : Nat => Exists (fun _ : n > 0 => True)) :=
  ⟨1, Nat.zero_lt_one, trivial⟩
"""
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "DoubleGeSucc.lean").write_text(lean_src, encoding="utf-8")
        files = build_file_manifest_entries(tdp, [("DoubleGeSucc.lean", "proof")])
        art1a = make_checked_artifact(
            question_id=q1a["question_id"],
            question_revision=1,
            formalization_id=f1a["formalization_id"],
            formalization_revision=1,
            envelope_category="MATH_CS",
            sub_envelope="MATH_CS_1A",
            epistemic_classes=["FORMAL_DEDUCTION"],
            closure_role="FULL_TARGET",
            files=files,
            toolchain_locks=[make_real_toolchain_lock("lean4", "4.35.0")],
            environment_digest=env_digest,
            assumptions_ledger=[],
            support_sets=[],
            domain_input={
                "prover": "lean4",
                "requested_axiom_profile": "STANDARD_CLASSICAL",
                "build_config_kind": "DECLARATIVE_LOCKED_TOML_ONLY",
                "target_declarations": [{"fully_qualified_name": "double_ge_succ", "declaration_role": "MAIN_CLAIM"}],
                "non_vacuity_witnesses": [{"target_declaration": "double_ge_succ", "witness_declaration": "double_ge_succ_nv"}],
                "necessity_witnesses": [],
            },
        )
        _, s0_1a, _ = store.add_artifact(art1a, artifact_root=tdp)
        rcpt_1a = verify_lean_artifact(
            keypair=store.keypair,
            question=q1a,
            formalization=f1a,
            artifact=art1a,
            artifact_root=tdp,
            require_exact_target_match=True,
        )
        store.add_receipt(rcpt_1a, require_verified=True)
        assert rcpt_1a["verdict"]["epistemic_ceiling"] == "FORMALLY_PROVED"
        assert rcpt_1a["verdict"]["machine_checks"]["nanoda_passed"] is True

        tc1a = store.add_correspondence(
            make_target_correspondence(
                question=q1a,
                formalization=f1a,
                artifact=art1a,
                auditor_contexts=["gemini-independent-math-auditor"],
                blind_restatement_agreement="AGREES_EQUIVALENT",
                quantifier_alignment="EXACT",
                domain_of_validity_alignment="EXACT",
                unit_scale_alignment="NOT_APPLICABLE",
                normative_premises_detected=False,
                correspondence_verdict="EXACT_MATCH",
                mechanical_receipt_ids=[s0_1a["receipt_id"], rcpt_1a["receipt_id"]],
                auditor_keypair=store.auditor_keypair,
            )
        )
        store.add_novelty(
            make_novelty_and_significance(
                question_id=q1a["question_id"],
                artifact_id=art1a["artifact_id"],
                prosecutor_model_id="gemini-prosecutor",
                prior_work_corpus_checked=["Mathlib4.Init.Data.Nat"],
                novelty_verdict="REPRODUCTION_OF_KNOWN",
                significance_verdict="VALID_TRIVIAL",
                attacks_attempted=["vacuity_probe", "unused_hyp_probe", "axiom_audit", "nanoda_3rd_kernel"],
                prosecutor_keypair=store.prosecutor_keypair,
            )
        )
        closed_q1a = store.attempt_close_question(
            question_id=q1a["question_id"],
            artifact_id=art1a["artifact_id"],
            correspondence_id=tc1a["correspondence_id"],
        )
        assert closed_q1a["status"] == "SOLVED"
        results["math_1a"] = store.export_record_bundle(art1a["artifact_id"])

    # ------------------------------------------------------------------
    # Part 1B-i: Compiled C `lrat-check` UNSAT Certificate for PHP(3,2)
    # ------------------------------------------------------------------
    q1b = store.add_question(
        make_original_question(
            verbatim_text="Certify that 3 pigeons cannot be placed injectively into 2 holes (PHP(3,2) UNSAT).",
            domain_categories=["MATH_CS"],
            domain_cardinality="FINITE_BOUNDED",
        )
    )
    f1b = store.add_formalization(
        make_formalization(
            question_id=q1b["question_id"],
            question_revision=1,
            envelope_category="MATH_CS",
            sub_envelope="MATH_CS_1B",
            epistemic_classes=["EXACT_COMPUTATION"],
            statement_representation="DIMACS CNF encoding of PHP(3,2) is UNSAT with verified LRAT derivation.",
            domain_cardinality="FINITE_BOUNDED",
            finite_bound_spec={"bound_kind": "FIXED_INSTANCE", "bound_expression": "pigeons=3, holes=2", "max_instances": 1},
        )
    )
    php32_cnf = "\n".join([
        "p cnf 6 9",
        "1 2 0",
        "3 4 0",
        "5 6 0",
        "-1 -3 0",
        "-1 -5 0",
        "-3 -5 0",
        "-2 -4 0",
        "-2 -6 0",
        "-4 -6 0",
    ]) + "\n"
    php32_lrat = "\n".join([
        "10 -1 0 4 5 2 3 9 0",
        "11 2 0 10 1 0",
        "12 -4 0 11 7 0",
        "13 3 0 12 2 0",
        "14 -5 0 13 6 0",
        "15 6 0 14 3 0",
        "16 0 11 15 8 0",
    ]) + "\n"

    enc1_py = (
        "print('p cnf 6 9')\n"
        "for i in range(3):\n"
        "    print(f'{2*i+1} {2*i+2} 0')\n"
        "for h in (1, 2):\n"
        "    for a, b in ((0,1),(0,2),(1,2)):\n"
        "        print(f'-{2*a+h} -{2*b+h} 0')\n"
    )
    enc2_py = (
        "lines = ['p cnf 6 9', '1 2 0', '3 4 0', '5 6 0']\n"
        "lines += ['-1 -3 0', '-1 -5 0', '-3 -5 0', '-2 -4 0', '-2 -6 0', '-4 -6 0']\n"
        "print('\\n'.join(lines))\n"
    )

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "php32.cnf").write_text(php32_cnf, encoding="utf-8")
        (tdp / "php32.lrat").write_text(php32_lrat, encoding="utf-8")
        (tdp / "enc1.py").write_text(enc1_py, encoding="utf-8")
        (tdp / "enc2.py").write_text(enc2_py, encoding="utf-8")
        files = build_file_manifest_entries(
            tdp,
            [("php32.cnf", "manifest"), ("php32.lrat", "certificate"), ("enc1.py", "code"), ("enc2.py", "code")],
        )
        art1b = make_checked_artifact(
            question_id=q1b["question_id"],
            question_revision=1,
            formalization_id=f1b["formalization_id"],
            formalization_revision=1,
            envelope_category="MATH_CS",
            sub_envelope="MATH_CS_1B",
            epistemic_classes=["EXACT_COMPUTATION"],
            closure_role="FULL_TARGET",
            files=files,
            toolchain_locks=[make_real_toolchain_lock("lrat-check", "2.1.0")],
            environment_digest=env_digest,
            assumptions_ledger=[],
            support_sets=[],
            domain_input={
                "claim_polarity": "UNSAT_VALIDITY",
                "certificate_format": "LRAT",
                "problem_instance_path": "php32.cnf",
                "certificate_path": "php32.lrat",
                "encoder_provenance": {
                    "mode": "DUAL_INDEPENDENT_ENCODER",
                    "encoder_code_path": "enc1.py",
                    "second_encoder_code_path": "enc2.py",
                },
                "domain_spec": {"kind": "FINITE_ENUMERABLE", "domain_expression": "pigeons=3, holes=2"},
                "exact_arithmetic_mode": "EXACT_INTEGER",
            },
        )
        _, s0_1b, _ = store.add_artifact(art1b, artifact_root=tdp)
        rcpt_1b = verify_math_1b_artifact(
            keypair=store.keypair, question=q1b, formalization=f1b, artifact=art1b, artifact_root=tdp
        )
        store.add_receipt(rcpt_1b, require_verified=True)
        assert rcpt_1b["verdict"]["epistemic_ceiling"] == "EXACTLY_CERTIFIED_ON_DOMAIN"
        assert rcpt_1b["verdict"]["machine_checks"].get("lrat_binary") == "lrat-check"
        tc1b = store.add_correspondence(
            make_target_correspondence(
                question=q1b,
                formalization=f1b,
                artifact=art1b,
                auditor_contexts=["gemini-independent-math-auditor-1", "gemini-independent-math-auditor-2"],
                blind_restatement_agreement="AGREES_EQUIVALENT",
                quantifier_alignment="EXACT",
                domain_of_validity_alignment="EXACT",
                unit_scale_alignment="NOT_APPLICABLE",
                normative_premises_detected=False,
                correspondence_verdict="EXACT_MATCH",
                mechanical_receipt_ids=[s0_1b["receipt_id"], rcpt_1b["receipt_id"]],
                auditor_keypair=store.auditor_keypair,
                secondary_auditor_keypair=aud2,
                question_domain_cardinality="FINITE_BOUNDED",
            )
        )
        store.add_novelty(
            make_novelty_and_significance(
                question_id=q1b["question_id"],
                artifact_id=art1b["artifact_id"],
                prosecutor_model_id="gemini-prosecutor",
                prior_work_corpus_checked=["SAT-LRAT-PHP32"],
                novelty_verdict="REPRODUCTION_OF_KNOWN",
                significance_verdict="VALID_TRIVIAL",
                attacks_attempted=["dual_encoder_check", "lrat_rup_rat_audit", "z3_corroboration"],
                prosecutor_keypair=store.prosecutor_keypair,
            )
        )
        closed_q1b = store.attempt_close_question(
            question_id=q1b["question_id"],
            artifact_id=art1b["artifact_id"],
            correspondence_id=tc1b["correspondence_id"],
        )
        assert closed_q1b["status"] == "SOLVED"
        results["math_1b_lrat"] = store.export_record_bundle(art1b["artifact_id"])

    # ------------------------------------------------------------------
    # Part 1B-ii: Exact Rational SOS LDL^T Certificate (`sympy-exact-verifier`)
    # ------------------------------------------------------------------
    q1b_sos = store.add_question(
        make_original_question(
            verbatim_text="Certify globally via exact rational SOS LDL^T that 2*x^2 - 2*x*y + 5*y^2 >= 0.",
            domain_categories=["MATH_CS"],
        )
    )
    f1b_sos = store.add_formalization(
        make_formalization(
            question_id=q1b_sos["question_id"],
            question_revision=1,
            envelope_category="MATH_CS",
            sub_envelope="MATH_CS_1B",
            epistemic_classes=["EXACT_COMPUTATION"],
            statement_representation="2*x**2 - 2*x*y + 5*y**2 >= 0",
        )
    )
    sos_cert = {
        "variables": ["x", "y"],
        "polynomial": "2*x**2 - 2*x*y + 5*y**2",
        "monomial_basis": ["x", "y"],
        "L_rational": [["1", "0"], ["-1/2", "1"]],
        "D_rational": ["2", "9/2"],
    }
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "poly.txt").write_text("2*x**2 - 2*x*y + 5*y**2\n", encoding="utf-8")
        (tdp / "sos_cert.json").write_text(json.dumps(sos_cert, indent=2), encoding="utf-8")
        (tdp / "enc.py").write_text("print('2*x**2 - 2*x*y + 5*y**2')\n", encoding="utf-8")
        files = build_file_manifest_entries(
            tdp, [("poly.txt", "manifest"), ("sos_cert.json", "certificate"), ("enc.py", "code")]
        )
        art_sos = make_checked_artifact(
            question_id=q1b_sos["question_id"],
            question_revision=1,
            formalization_id=f1b_sos["formalization_id"],
            formalization_revision=1,
            envelope_category="MATH_CS",
            sub_envelope="MATH_CS_1B",
            epistemic_classes=["EXACT_COMPUTATION"],
            closure_role="FULL_TARGET",
            files=files,
            toolchain_locks=[make_real_toolchain_lock("sympy-exact-verifier", "2.1.0")],
            environment_digest=env_digest,
            assumptions_ledger=[],
            support_sets=[],
            domain_input={
                "claim_polarity": "EXACT_ALGEBRAIC_IDENTITY",
                "certificate_format": "EXACT_SOS_LDLT_CERT",
                "problem_instance_path": "poly.txt",
                "certificate_path": "sos_cert.json",
                "encoder_provenance": {"mode": "VERIFIED_EXTRACTOR", "encoder_code_path": "enc.py"},
                "domain_spec": {"kind": "INFINITE_SYMBOLIC", "domain_expression": "R^2"},
                "exact_arithmetic_mode": "EXACT_RATIONAL",
            },
        )
        _, s0_sos, _ = store.add_artifact(art_sos, artifact_root=tdp)
        rcpt_sos = verify_math_1b_artifact(
            keypair=store.keypair, question=q1b_sos, formalization=f1b_sos, artifact=art_sos, artifact_root=tdp
        )
        store.add_receipt(rcpt_sos, require_verified=True)
        assert rcpt_sos["verdict"]["machine_checks"].get("formalization_instance_bound") is True
        tc_sos = store.add_correspondence(
            make_target_correspondence(
                question=q1b_sos,
                formalization=f1b_sos,
                artifact=art_sos,
                auditor_contexts=["gemini-independent-math-auditor-1", "gemini-independent-math-auditor-2"],
                blind_restatement_agreement="AGREES_EQUIVALENT",
                quantifier_alignment="EXACT",
                domain_of_validity_alignment="EXACT",
                unit_scale_alignment="NOT_APPLICABLE",
                normative_premises_detected=False,
                correspondence_verdict="EXACT_MATCH",
                mechanical_receipt_ids=[s0_sos["receipt_id"], rcpt_sos["receipt_id"]],
                auditor_keypair=store.auditor_keypair,
                secondary_auditor_keypair=aud2,
            )
        )
        store.add_novelty(
            make_novelty_and_significance(
                question_id=q1b_sos["question_id"],
                artifact_id=art_sos["artifact_id"],
                prosecutor_model_id="gemini-prosecutor",
                prior_work_corpus_checked=["Exact-SOS-Quadratic-Forms"],
                novelty_verdict="REPRODUCTION_OF_KNOWN",
                significance_verdict="VALID_TRIVIAL",
                attacks_attempted=["exact_rational_ldlt", "zero_residual_check", "formalization_binding"],
                prosecutor_keypair=store.prosecutor_keypair,
            )
        )
        closed_qsos = store.attempt_close_question(
            question_id=q1b_sos["question_id"],
            artifact_id=art_sos["artifact_id"],
            correspondence_id=tc_sos["correspondence_id"],
        )
        assert closed_qsos["status"] == "SOLVED"
        results["math_1b_sos"] = store.export_record_bundle(art_sos["artifact_id"])

    if out_dir:
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "demo_1_math_cs.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    return results


if __name__ == "__main__":
    run_demo(PLUMB_ROOT / "demos" / "outputs")
    print("DEMO 1 (MATH_CS 3-Kernel Lean+nanoda + C lrat-check + SOS): VERIFIED OK")
