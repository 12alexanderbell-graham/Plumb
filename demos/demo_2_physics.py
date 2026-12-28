#!/usr/bin/env python3
"""Demo 2 — Category 2: Physics (`PHYSICS`).

Exercises ALL Physics verification rules with real OCI/Seatbelt execution & Ed25519 receipts:
1. `physics-dim-sym-verifier`: Exact rational SI dimensional homogeneity + rational angle algebra +
   `NATURAL_C_EQ_1` algebraic restoration of `c` + verifier-driven `--ic-scale` energy-conservation challenge.
2. `arb-interval-verifier`: Real C-library `python-flint` (`flint.arb`) ball arithmetic inside OCI
   proving relativistic Lorentz factor gamma(v = 3/5 c) == 5/4 > 1 with strict rational inputs.
3. `physics-replication-verifier`: Verifier-driven 2-run 3-grid MMS challenge (`--grids` vs `0.8 * grids`)
   + dead-code-immune codebase-distinct dual harmonic-oscillator solvers (Velocity Verlet vs RK4).
"""
from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

PLUMB_ROOT = Path(__file__).resolve().parents[1]
if str(PLUMB_ROOT) not in sys.path:
    sys.path.insert(0, str(PLUMB_ROOT))

from engines.empirical_interval_verifier import verify_interval_enclosure, verify_physics_numerics
from engines.exact_symbolic_verifier import verify_physics_dimensions_and_symmetries
from plumb_engine import (
    ScientificRecordStore,
    build_file_manifest_entries,
    make_checked_artifact,
    make_formalization,
    make_novelty_and_significance,
    make_original_question,
    make_target_correspondence,
)
from plumb_engine.provenance import compute_environment_digest, make_real_toolchain_lock


def _rat(n: int, d: int = 1) -> dict:
    return {"num": n, "den": d}


def _si(L=0, M=0, T=0, I=0, Theta=0, N=0, J=0) -> dict:
    return {"L": _rat(L), "M": _rat(M), "T": _rat(T), "I": _rat(I), "Theta": _rat(Theta), "N": _rat(N), "J": _rat(J)}


def run_demo(out_dir: Path | None = None) -> dict:
    store = ScientificRecordStore()
    env_digest = compute_environment_digest()

    q = store.add_question(
        make_original_question(
            verbatim_text=(
                "Verify SI-restored relativistic dispersion E^2 = (p*c)^2 + (m*c^2)^2, "
                "symplectic energy conservation under IC perturbation, real FLINT/Arb Lorentz-factor enclosure at beta=3/5, "
                "and 3-grid dual-solver numerical convergence of the harmonic oscillator."
            ),
            domain_categories=["PHYSICS"],
        )
    )
    f = store.add_formalization(
        make_formalization(
            question_id=q["question_id"],
            question_revision=1,
            envelope_category="PHYSICS",
            sub_envelope="PHYSICS",
            epistemic_classes=["EXACT_COMPUTATION", "APPROXIMATE_SIMULATION"],
            statement_representation="Relativistic dispersion SI restoration + FLINT/Arb enclosure + 3-grid MMS & RK4/Verlet replication",
        )
    )

    si_restoration = {"eq_dispersion": "E**2 == (p * c)**2 + (m * c**2)**2"}
    sym_script = """
import argparse, json, os

ap = argparse.ArgumentParser()
ap.add_argument("--ic-scale", type=float, default=float(os.environ.get("OPENCLOSE_IC_SCALE", "1.0")))
ap.add_argument("--dt", type=float, default=float(os.environ.get("OPENCLOSE_DT", "0.005")))
args = ap.parse_args()

# Velocity Verlet conservation check for harmonic oscillator scaled by verifier's --ic-scale and --dt
dt = args.dt
t = 0.0
x, v = 1.0 * args.ic_scale, 0.0
trajectory = [{"t": t, "x": x, "v": v}]
energies = [0.5 * (x*x + v*v)]
for i in range(400):
    a = -x
    x_new = x + v*dt + 0.5*a*dt*dt
    a_new = -x_new
    v_new = v + 0.5*(a + a_new)*dt
    x, v = x_new, v_new
    t = (i + 1) * dt
    if (i + 1) % 10 == 0:
        trajectory.append({"t": t, "x": x, "v": v})
        energies.append(0.5 * (x*x + v*v))
print(json.dumps({
    "ic_scale": args.ic_scale,
    "dt": dt,
    "ode_rhs": {"x": "v", "v": "-x"},
    "invariant_expr": "0.5 * (x**2 + v**2)",
    "trajectory": trajectory,
    "conserved_values": energies,
}))
"""
    mms_script = """
import argparse, json, math, os

ap = argparse.ArgumentParser()
ap.add_argument("--grids", type=str, default=os.environ.get("OPENCLOSE_GRIDS", "0.1,0.05,0.025"))
ap.add_argument("--ic-scale", type=float, default=float(os.environ.get("OPENCLOSE_IC_SCALE", "1.0")))
args = ap.parse_args()
spacings = [float(g) for g in args.grids.split(",") if g.strip()]
sc = float(args.ic_scale)

# 3-grid convergence study for y'' + y = 0 on [0, 1] with y(0)=sc, y'(0)=0 using Velocity Verlet
sols = []
finest_traj = []
for idx, h in enumerate(spacings):
    steps = max(10, int(round(1.0 / h)))
    dt = 1.0 / steps
    x, v = sc, 0.0
    traj = [{"t": 0.0, "x": x, "v": v}]
    for k in range(steps):
        a = -x
        x_new = x + v*dt + 0.5*a*dt*dt
        v = v + 0.5*(a - x_new)*dt
        x = x_new
        if idx == len(spacings) - 1:
            traj.append({"t": (k + 1) * dt, "x": x, "v": v})
    sols.append(x)
    if idx == len(spacings) - 1:
        finest_traj = traj
print(json.dumps({
    "ic_scale": sc,
    "grid_spacings": spacings,
    "numerical_solutions": sols,
    "exact_solution": sc * math.cos(1.0),
    "solution_var": "x",
    "ode_rhs": {"x": "v", "v": "-x"},
    "trajectory": finest_traj,
}))
"""
    solver1_py = """
import argparse, json, os
ap = argparse.ArgumentParser()
ap.add_argument("--ic-scale", type=float, default=float(os.environ.get("OPENCLOSE_IC_SCALE", "1.0")))
args = ap.parse_args()
# Primary solver: Velocity Verlet (symplectic 2nd order)
h = 0.002
steps = 500
x, v = float(args.ic_scale), 0.0
traj_pts = [{"t": 0.0, "x": x, "v": v}]
for i in range(steps):
    a = -x
    x_new = x + v*h + 0.5*a*h*h
    v = v + 0.5*(a - x_new)*h
    x = x_new
    if (i + 1) % 20 == 0:
        traj_pts.append({"t": (i + 1) * h, "x": x, "v": v})
print(json.dumps({
    "ic_scale": float(args.ic_scale),
    "ode_rhs": {"x": "v", "v": "-x"},
    "observable_vars": {"x_t": "x"},
    "trajectory": traj_pts,
    "x_t": [pt["x"] for pt in traj_pts],
}))
"""
    solver2_py = """
import argparse, json, os
ap = argparse.ArgumentParser()
ap.add_argument("--ic-scale", type=float, default=float(os.environ.get("OPENCLOSE_IC_SCALE", "1.0")))
args = ap.parse_args()
# Secondary codebase-distinct solver: Classical RK4
h = 0.002
steps = 500
x, v = float(args.ic_scale), 0.0
traj_pts = [{"t": 0.0, "x": x, "v": v}]
for i in range(steps):
    k1x, k1v = v, -x
    k2x, k2v = v + 0.5*h*k1v, -(x + 0.5*h*k1x)
    k3x, k3v = v + 0.5*h*k2v, -(x + 0.5*h*k2x)
    k4x, k4v = v + h*k3v, -(x + h*k3x)
    x += (h/6.0)*(k1x + 2*k2x + 2*k3x + k4x)
    v += (h/6.0)*(k1v + 2*k2v + 2*k3v + k4v)
    if (i + 1) % 20 == 0:
        traj_pts.append({"t": (i + 1) * h, "x": x, "v": v})
print(json.dumps({
    "ic_scale": float(args.ic_scale),
    "ode_rhs": {"x": "v", "v": "-x"},
    "observable_vars": {"x_t": "x"},
    "trajectory": traj_pts,
    "x_t": [pt["x"] for pt in traj_pts],
}))
"""
    enclosure_cert = {
        "precision_dps": 60,
        "variables": {"beta": {"num": 3, "den": 5}},
        "claims": [
            {
                "claim_id": "lorentz_gamma_pos",
                "expression": "1 / sqrt(1 - beta**2) - 1",
                "relation": "GT_ZERO",
            },
            {
                "claim_id": "lorentz_gamma_exact_enclosure",
                "expression": "1 / sqrt(1 - beta**2)",
                "relation": "IN_INTERVAL",
                "target_lo": {"num": 12499, "den": 10000},
                "target_hi": {"num": 12501, "den": 10000},
            },
        ],
    }

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "si_restoration.json").write_text(json.dumps(si_restoration), encoding="utf-8")
        (tdp / "check_energy.py").write_text(sym_script, encoding="utf-8")
        (tdp / "mms_conv.py").write_text(mms_script, encoding="utf-8")
        (tdp / "solver_verlet.py").write_text(solver1_py, encoding="utf-8")
        (tdp / "solver_rk4.py").write_text(solver2_py, encoding="utf-8")
        (tdp / "lorentz_iv.json").write_text(json.dumps(enclosure_cert), encoding="utf-8")

        files = build_file_manifest_entries(
            tdp,
            [
                ("si_restoration.json", "manifest"),
                ("check_energy.py", "code"),
                ("mms_conv.py", "code"),
                ("solver_verlet.py", "code"),
                ("solver_rk4.py", "code"),
                ("lorentz_iv.json", "certificate"),
            ],
        )
        art = make_checked_artifact(
            question_id=q["question_id"],
            question_revision=1,
            formalization_id=f["formalization_id"],
            formalization_revision=1,
            envelope_category="PHYSICS",
            sub_envelope="PHYSICS",
            epistemic_classes=["EXACT_COMPUTATION", "APPROXIMATE_SIMULATION"],
            closure_role="FULL_TARGET",
            files=files,
            toolchain_locks=[make_real_toolchain_lock("physics-dim-sym-verifier", "2.1.0")],
            environment_digest=env_digest,
            assumptions_ledger=[
                {
                    "assumption_id": "A_FLAT_MINKOWSKI",
                    "epistemic_class": "FORMAL_DEDUCTION",
                    "statement": "Flat Minkowski spacetime metric without gravitational curvature",
                    "testability": "PHYSICAL_APPROXIMATION",
                }
            ],
            support_sets=[],
            domain_input={
                "physical_regime": {
                    "domain_of_validity_guards": ["v < c", "m >= 0"],
                    "explicit_approximations": ["Special relativity flat metric", "Ideal linear Hooke spring"],
                    "unit_system": {
                        "base_system": "NATURAL_C_EQ_1",
                        "scale_constants": {"c": "299792458 m/s"},
                        "si_restoration_map_path": "si_restoration.json",
                    },
                    "epistemic_scope": "MODEL_CONSEQUENCE",
                },
                "quantities": [
                    {"symbol": "E", "si_exponents": _si(L=2, M=1, T=-2), "angle_tag": "NONE", "tensor_rank": {"contravariant": 0, "covariant": 0, "metric_signature": "LORENTZ_MOSTLY_PLUS"}, "domain_guard": "E >= 0"},
                    {"symbol": "p", "si_exponents": _si(L=1, M=1, T=-1), "angle_tag": "NONE", "tensor_rank": {"contravariant": 0, "covariant": 0, "metric_signature": "LORENTZ_MOSTLY_PLUS"}, "domain_guard": "p >= 0"},
                    {"symbol": "m", "si_exponents": _si(M=1), "angle_tag": "NONE", "tensor_rank": {"contravariant": 0, "covariant": 0, "metric_signature": "LORENTZ_MOSTLY_PLUS"}, "domain_guard": "m >= 0"},
                    {"symbol": "x", "si_exponents": _si(), "angle_tag": "NONE", "tensor_rank": {"contravariant": 0, "covariant": 0, "metric_signature": "LORENTZ_MOSTLY_PLUS"}, "domain_guard": "abs(x) >= 0"},
                    {"symbol": "v", "si_exponents": _si(), "angle_tag": "NONE", "tensor_rank": {"contravariant": 0, "covariant": 0, "metric_signature": "LORENTZ_MOSTLY_PLUS"}, "domain_guard": "abs(v) >= 0"},
                ],
                "equations": [{"equation_id": "eq_dispersion", "ast_or_expr": "E**2 == p**2 + m**2"}],
                "declared_symmetries_and_physicality": [
                    {"property_kind": "ENERGY_CONSERVATION", "check_script_path": "check_energy.py", "tolerance": 1e-4}
                ],
                "numerical_spec": {
                    "mode": "CONVERGENT_FLOATING_POINT",
                    "enclosure_certificate_path": "lorentz_iv.json",
                    "mms_or_benchmark_test_path": "mms_conv.py",
                    "convergence_grid_levels": [0.1, 0.05, 0.025],
                    "regime": "DETERMINISTIC_TRAJECTORY",
                    "replication_protocol": {
                        "primary_solver_path": "solver_verlet.py",
                        "secondary_solver_path": "solver_rk4.py",
                        "observables": ["x_t"],
                        "norm": "LINF",
                        "window": "t in [0, 1]",
                        "tolerance": 1e-4,
                    },
                },
                "empirical_calibration_spec": None,
            },
        )
        _, s0, _ = store.add_artifact(art, artifact_root=tdp)
        r_dim = verify_physics_dimensions_and_symmetries(keypair=store.keypair, artifact=art, artifact_root=tdp)
        r_num = verify_physics_numerics(keypair=store.keypair, artifact=art, artifact_root=tdp)
        r_iv = verify_interval_enclosure(
            keypair=store.keypair, artifact=art, artifact_root=tdp, certificate_rel_path="lorentz_iv.json"
        )
        store.add_receipt(r_dim, require_verified=True)
        store.add_receipt(r_num, require_verified=True)
        store.add_receipt(r_iv, require_verified=True)
        assert r_dim["verdict"]["epistemic_ceiling"] == "MODEL_CONSEQUENCE_VERIFIED"
        assert r_num["verdict"]["machine_checks"]["is_certified_error_bound"] is False
        assert r_num["verdict"]["machine_checks"]["mms_responsive_to_grid_challenge"] is True
        assert r_iv["verdict"]["epistemic_ceiling"] == "EXACTLY_CERTIFIED_ON_DOMAIN"
        assert r_iv["verdict"]["machine_checks"]["arb_backend"] == "python-flint-C-Arb"

        tc = store.add_correspondence(
            make_target_correspondence(
                question=q, formalization=f, artifact=art,
                auditor_contexts=["gemini-independent-physics-auditor"],
                blind_restatement_agreement="AGREES_EQUIVALENT",
                quantifier_alignment="EXACT",
                domain_of_validity_alignment="EXACT",
                unit_scale_alignment="EXACT",
                normative_premises_detected=False,
                correspondence_verdict="EXACT_MATCH",
                mechanical_receipt_ids=[s0["receipt_id"], r_dim["receipt_id"], r_num["receipt_id"], r_iv["receipt_id"]],
                auditor_keypair=store.auditor_keypair,
            )
        )
        store.add_novelty(
            make_novelty_and_significance(
                question_id=q["question_id"], artifact_id=art["artifact_id"],
                prosecutor_model_id="gemini-prosecutor",
                prior_work_corpus_checked=["SpecialRelativity", "SymplecticIntegrators"],
                novelty_verdict="REPRODUCTION_OF_KNOWN",
                significance_verdict="VALID_TRIVIAL",
                attacks_attempted=["si_restoration_probe", "ic_scale_challenge", "mms_grid_challenge", "flint_arb_enclosure"],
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
        (out_dir / "demo_2_physics.json").write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    return bundle


if __name__ == "__main__":
    run_demo(PLUMB_ROOT / "demos" / "outputs")
    print("DEMO 2 (PHYSICS SI-restoration + FLINT/Arb + Grid/IC Challenges + Dual-Solver): VERIFIED OK")
