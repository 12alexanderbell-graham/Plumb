#!/usr/bin/env python3
"""Demo 4 — Category 4: Biology (`BIOLOGY`).

Exercises:
1. Universal Stage-0 offline biosecurity forward/reverse-complement 50-nt k-mer & 6-frame ORF screener.
2. `bio-hierarchy-stats-verifier` inside OCI / strict Seatbelt against a REAL 160-row single-cell raw CSV:
   - Nested donor -> library_plate -> single_cell hierarchy (`cohort_sc_counts.csv`, 16 donors x 10 cells).
   - Verifier independently aggregates raw CSV to donor pseudobulk, checks batch balance, cross-checks
     `split_manifest.json` donor IDs against CSV IDs, runs $K=5$ HMAC-challenge-seed donor permutation
     tests over ALL 3 numeric endpoints, and cross-checks `analyze_cohort.py` against verifier ground truth.
   - Cryptographically Ed25519-signed TSA `CommitmentReceipt` (`commitment_receipt.json`) binding
     `protocol.md` and `analyze_cohort.py` SHA-256 digests -> `CONFIRMATORY_REPRODUCED_ON_COHORT`.
"""
from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

PLUMB_ROOT = Path(__file__).resolve().parents[1]
if str(PLUMB_ROOT) not in sys.path:
    sys.path.insert(0, str(PLUMB_ROOT))

from engines.empirical_interval_verifier import (
    create_signed_commitment_receipt,
    verify_biology_artifact,
)
from plumb_engine import (
    ScientificRecordStore,
    build_file_manifest_entries,
    make_checked_artifact,
    make_formalization,
    make_novelty_and_significance,
    make_original_question,
    make_target_correspondence,
)
from plumb_engine.crypto import Ed25519Keypair, sha256_file
from plumb_engine.provenance import compute_environment_digest, make_real_toolchain_lock


def _generate_cohort_csv() -> str:
    """Generate deterministic 160-row single-cell dataset (16 donors x 10 cells, 2 balanced plates, 3 genes)."""
    ctrl_gA = [10.1, 9.8, 10.4, 9.9, 10.2, 9.7, 10.0, 10.3]
    trt_gA = [12.5, 12.1, 12.8, 12.4, 12.9, 12.2, 12.6, 12.7]
    ctrl_gB = [5.1, 5.2, 4.9, 5.0, 5.3, 4.8, 5.1, 5.0]
    trt_gB = [5.2, 5.1, 5.0, 5.1, 5.2, 4.9, 5.2, 5.0]
    ctrl_gC = [3.0, 3.1, 2.9, 3.0, 3.2, 2.8, 3.1, 3.0]
    trt_gC = [3.1, 3.0, 3.0, 2.9, 3.1, 2.9, 3.0, 3.1]

    lines = ["cell_id,donor_id,batch_id,group,gene_A,gene_B,gene_C"]
    cell_idx = 1
    for i in range(8):
        donor = f"D{i+1:02d}"
        batch = "P1" if i % 2 == 0 else "P2"
        for c in range(10):
            # Zero-sum within-donor cell jitter so donor mean equals exact donor value
            jitter = ((c - 4.5) * 0.04)
            lines.append(
                f"C{cell_idx:04d},{donor},{batch},control,"
                f"{ctrl_gA[i] + jitter:.4f},{ctrl_gB[i] - jitter*0.5:.4f},{ctrl_gC[i] + jitter*0.25:.4f}"
            )
            cell_idx += 1
    for i in range(8):
        donor = f"D{i+9:02d}"
        batch = "P1" if i % 2 == 0 else "P2"
        for c in range(10):
            jitter = ((c - 4.5) * 0.04)
            lines.append(
                f"C{cell_idx:04d},{donor},{batch},treated,"
                f"{trt_gA[i] + jitter:.4f},{trt_gB[i] - jitter*0.5:.4f},{trt_gC[i] + jitter*0.25:.4f}"
            )
            cell_idx += 1
    return "\n".join(lines) + "\n"


def run_demo(out_dir: Path | None = None) -> dict:
    store = ScientificRecordStore()
    tsa_keypair = Ed25519Keypair.generate(key_id="openclose-tsa-authority-v1")
    env_digest = compute_environment_digest()

    q = store.add_question(
        make_original_question(
            verbatim_text=(
                "Test whether Treatment X increases donor-level pseudobulk expression of Gene A "
                "across 16 independent donors (160 single cells) with BH-FDR control and permutation stability."
            ),
            domain_categories=["BIOLOGY"],
        )
    )
    f = store.add_formalization(
        make_formalization(
            question_id=q["question_id"],
            question_revision=1,
            envelope_category="BIOLOGY",
            sub_envelope="BIOLOGY",
            epistemic_classes=["EMPIRICAL_OBSERVATION"],
            statement_representation="Donor-level pseudobulk two-sample permutation test on raw scRNA-seq CSV with BH-FDR q < 0.05",
        )
    )

    bio_script = """
import argparse, csv, json, os, random

ap = argparse.ArgumentParser()
ap.add_argument("--seed", type=int, default=int(os.environ.get("OPENCLOSE_CHALLENGE_SEED", "0")))
ap.add_argument("--dataset", type=str, default=os.environ.get("OPENCLOSE_DATASET_PATH", "cohort_sc_counts.csv"))
args = ap.parse_args()
rng = random.Random(args.seed)

# Aggregate raw single-cell CSV to donor-level pseudobulk means
donors = {}
with open(args.dataset, encoding="utf-8", newline="") as fh:
    for row in csv.DictReader(fh):
        d = row["donor_id"]
        rec = donors.setdefault(d, {"group": row["group"], "gene_A": [], "gene_B": [], "gene_C": []})
        for g in ("gene_A", "gene_B", "gene_C"):
            rec[g].append(float(row[g]))

genes = ("gene_A", "gene_B", "gene_C")
ctrl_pb = {g: [] for g in genes}
trt_pb = {g: [] for g in genes}
for d in sorted(donors):
    rec = donors[d]
    target = trt_pb if rec["group"] == "treated" else ctrl_pb
    for g in genes:
        target[g].append(sum(rec[g]) / len(rec[g]))

def perm_pvalue(ctrl, trt, n_perm=1000):
    combined = list(ctrl) + list(trt)
    n1 = len(ctrl)
    n2 = len(trt)
    obs = sum(trt)/n2 - sum(ctrl)/n1
    exceed = 0
    for _ in range(n_perm):
        sh = list(combined)
        rng.shuffle(sh)
        d = sum(sh[n1:])/n2 - sum(sh[:n1])/n1
        if abs(d) >= abs(obs) - 1e-12:
            exceed += 1
    return (exceed + 1) / (n_perm + 1), obs

raw_p = []
effects = []
for g in genes:
    pv, eff = perm_pvalue(ctrl_pb[g], trt_pb[g])
    raw_p.append(pv)
    effects.append(eff)

order = sorted(range(len(raw_p)), key=lambda i: raw_p[i])
m = len(raw_p)
adj = [1.0] * m
prev = 1.0
for rank_desc in range(m, 0, -1):
    idx = order[rank_desc - 1]
    val = min(prev, raw_p[idx] * m / rank_desc)
    adj[idx] = val
    prev = val

n_donors = len(donors)
print(json.dumps({
    "analysis_unit_level": "donor",
    "n_independent_units": n_donors,
    "df_used": n_donors - 2,
    "mixed_effects_or_pseudobulk": True,
    "executed_hypothesis_tests": len(genes),
    "raw_p_values": raw_p,
    "adjusted_p_values": adj,
    "effect_size": round(effects[0], 4),
    "significant": min(adj) < 0.05,
}))
"""
    split_manifest = {
        "train_units": ["D01", "D02", "D03", "D04", "D05", "D09", "D10", "D11", "D12", "D13"],
        "val_units": ["D06", "D14", "D15"],
        "test_units": ["D07", "D08", "D16"],
        "normalization_fit_before_split": False,
        "batch_perfectly_confounded_with_label": False,
    }

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        proto_p = tdp / "protocol.md"
        script_p = tdp / "analyze_cohort.py"
        proto_p.write_text("# Preregistered Donor Pseudobulk scRNA-seq Protocol (16 donors, 3 genes, BH-FDR)\n", encoding="utf-8")
        (tdp / "gfp_reporter.fasta").write_text(">benign_gfp_fragment\nATGGTGAGCAAGGGCGAGGAGCTGTTCACCGGGGTGGTGCCCATCCTG\n", encoding="utf-8")
        script_p.write_text(bio_script, encoding="utf-8")
        (tdp / "cohort_sc_counts.csv").write_text(_generate_cohort_csv(), encoding="utf-8")
        (tdp / "split_manifest.json").write_text(json.dumps(split_manifest), encoding="utf-8")

        commit_id = "tsa_ed25519_20261101_0001"
        signed_commit = create_signed_commitment_receipt(
            tsa_keypair,
            commitment_receipt_id=commit_id,
            protocol_sha256=sha256_file(proto_p),
            analysis_script_sha256=sha256_file(script_p),
            committed_at_utc="2026-01-10T12:00:00Z",
        )
        (tdp / "commitment_receipt.json").write_text(json.dumps(signed_commit, indent=2), encoding="utf-8")

        files = build_file_manifest_entries(
            tdp,
            [
                ("protocol.md", "protocol"),
                ("gfp_reporter.fasta", "sequence"),
                ("analyze_cohort.py", "code"),
                ("cohort_sc_counts.csv", "dataset"),
                ("split_manifest.json", "manifest"),
                ("commitment_receipt.json", "certificate"),
            ],
        )
        art = make_checked_artifact(
            question_id=q["question_id"],
            question_revision=1,
            formalization_id=f["formalization_id"],
            formalization_revision=1,
            envelope_category="BIOLOGY",
            sub_envelope="BIOLOGY",
            epistemic_classes=["EMPIRICAL_OBSERVATION"],
            closure_role="FULL_TARGET",
            files=files,
            toolchain_locks=[make_real_toolchain_lock("bio-hierarchy-stats-verifier", "2.1.0")],
            environment_digest=env_digest,
            assumptions_ledger=[
                {
                    "assumption_id": "A_EXCHANGEABLE_DONORS",
                    "epistemic_class": "EMPIRICAL_OBSERVATION",
                    "statement": "Donors are independently randomized to Treatment X vs control across balanced plates",
                    "testability": "EMPIRICALLY_TESTABLE",
                }
            ],
            support_sets=[],
            domain_input={
                "study_design": "RCT",
                "biological_entities": [
                    {
                        "entity_type": "ORGANISM",
                        "identifier": "NCBITaxon:9606",
                        "artifact_file_path": "gfp_reporter.fasta",
                    }
                ],
                "protocol_path": "protocol.md",
                "ethics_and_access": {
                    "human_or_animal_subjects": True,
                    "irb_or_iacuc_approval_id": "IRB-2026-0412",
                    "data_access_tier": "OPEN_PUBLIC",
                    "data_provenance_timing": "PROSPECTIVE_POST_PREREG",
                },
                "experimental_hierarchy": {
                    "levels_top_to_bottom": ["donor", "library_plate", "single_cell"],
                    "independent_unit_level": "donor",
                    "batch_variables": ["library_plate"],
                    "analysis_script_path": "analyze_cohort.py",
                    "dataset_path": "cohort_sc_counts.csv",
                },
                "preregistration_spec": {
                    "analysis_mode": "CONFIRMATORY_PREREGISTERED",
                    "commitment_receipt_id": commit_id,
                    "commitment_receipt_path": "commitment_receipt.json",
                    "material_deviations": [],
                },
                "statistical_spec": {
                    "multiple_testing_method": "BENJAMINI_HOCHBERG_FDR",
                    "alpha_or_q_threshold": 0.05,
                    "sequential_peeking_controlled": True,
                    "stochastic_pipeline": True,
                },
                "leakage_audit_spec": {
                    "split_unit": "DONOR_OR_PATIENT_ID",
                    "split_manifest_path": "split_manifest.json",
                    "homology_or_scaffold_cutoff": None,
                },
            },
        )
        _, s0, disc = store.add_artifact(art, artifact_root=tdp)
        assert disc["state"] == "PUBLIC"
        r_bio = verify_biology_artifact(
            keypair=store.keypair,
            artifact=art,
            artifact_root=tdp,
            trusted_tsa_public_keys={tsa_keypair.key_id: tsa_keypair.public_key},
        )
        store.add_receipt(r_bio, require_verified=True)
        assert r_bio["verdict"]["epistemic_ceiling"] == "CONFIRMATORY_REPRODUCED_ON_COHORT"
        assert r_bio["verdict"]["machine_checks"]["commitment_cryptographically_verified"] is True
        assert len(r_bio["verifier"]["verifier_challenge_seeds"]) == 5

        tc = store.add_correspondence(
            make_target_correspondence(
                question=q, formalization=f, artifact=art,
                auditor_contexts=["gemini-independent-bio-auditor"],
                blind_restatement_agreement="AGREES_EQUIVALENT",
                quantifier_alignment="EXACT",
                domain_of_validity_alignment="EXACT",
                unit_scale_alignment="NOT_APPLICABLE",
                normative_premises_detected=False,
                correspondence_verdict="EXACT_MATCH",
                mechanical_receipt_ids=[s0["receipt_id"], r_bio["receipt_id"]],
                auditor_keypair=store.auditor_keypair,
            )
        )
        store.add_novelty(
            make_novelty_and_significance(
                question_id=q["question_id"], artifact_id=art["artifact_id"],
                prosecutor_model_id="gemini-prosecutor",
                prior_work_corpus_checked=["GEO", "PubMed"],
                novelty_verdict="ORIGINAL",
                significance_verdict="INCREMENTAL",
                attacks_attempted=["raw_csv_pseudobulk_audit", "k5_seed_stability", "ed25519_tsa_commitment", "donor_leakage_check"],
                prosecutor_keypair=store.prosecutor_keypair,
            )
        )
        closed = store.attempt_close_question(
            question_id=q["question_id"], artifact_id=art["artifact_id"], correspondence_id=tc["correspondence_id"]
        )
        assert closed["status"] == "SOLVED"
        bundle = store.export_record_bundle(art["artifact_id"])

    if out_dir:
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "demo_4_biology.json").write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    return bundle


if __name__ == "__main__":
    run_demo(PLUMB_ROOT / "demos" / "outputs")
    print("DEMO 4 (BIOLOGY Raw CSV Pseudobulk + BH-FDR + K=5 Seeds + Signed TSA Commitment): VERIFIED OK")
