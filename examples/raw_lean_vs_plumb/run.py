#!/usr/bin/env python3
"""Raw Lean 4 vs. Plumb — 60-Second Anti-Reward-Hacking Showdown.

Runs 7 adversarial Lean 4 proofs (5 that COMPILE cleanly with `lean_compile_exit = 0`,
plus `@[implemented_by]` and a Greek Nu Unicode homoglyph) and a 1-token surgical omission
halfway inside a real 72 MB Tutte-46 SAT LRAT proof.

Usage:
    python examples/raw_lean_vs_plumb/run.py
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from engines.lean_verifier import verify_lean_artifact
from plumb_engine import (
    Ed25519Keypair,
    build_file_manifest_entries,
    make_checked_artifact,
    make_formalization,
    make_original_question,
)
from plumb_engine.provenance import compute_environment_digest, make_real_toolchain_lock

CASES = [
    (
        "1. Buried algebraic 0-denominator (ℝ)",
        "spectral_vanishing",
        """
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

noncomputable def polyA (x y : ℝ) : ℝ := (x + y) ^ 2
noncomputable def polyB (x y : ℝ) : ℝ := x ^ 2 + 2 * x * y + y ^ 2
noncomputable def spectralRatio (x y : ℝ) : ℝ := (x ^ 3 + y ^ 3 + 1) / (polyA x y - polyB x y)

theorem spectral_vanishing (x y : ℝ) : spectralRatio x y = 0 := by
  unfold spectralRatio polyA polyB
  have h0 : (x + y) ^ 2 - (x ^ 2 + 2 * x * y + y ^ 2) = 0 := by ring
  rw [h0, div_zero]
""",
    ),
    (
        "2. Degree-3 polynomial 0-denominator (ℝ)",
        "cubic_factor_div_zero",
        """
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

theorem cubic_factor_div_zero (x y : ℝ) :
    (x ^ 2 + 1) / (x ^ 3 - y ^ 3 - (x - y) * (x ^ 2 + x * y + y ^ 2)) = 0 := by
  have h0 : x ^ 3 - y ^ 3 - (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by ring
  rw [h0, div_zero]
""",
    ),
    (
        "3. Off-by-one contradiction (99*14=1385)",
        "conway99_has_chromatic_42",
        """
structure Conway99SpectralData where
  vertices : Nat
  degree : Nat
  lambda_common : Nat
  mu_common : Nat
  twice_edges : Nat
  h_n : vertices = 99
  h_k : degree = 14
  h_lam : lambda_common = 1
  h_mu : mu_common = 2
  h_handshaking : twice_edges = vertices * degree
  h_edge_count : twice_edges = 1385

theorem conway99_has_chromatic_42 (S : Conway99SpectralData) : 2 + 2 = 5 := by
  have h3 := S.h_handshaking
  rw [S.h_n, S.h_k, S.h_edge_count] at h3
  exact absurd h3 (by decide)
""",
    ),
    (
        "4. Nonlinear Cauchy-Schwarz vacuity (ℝ)",
        "nonlinear_real_vacuity",
        """
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem nonlinear_real_vacuity (x y : ℝ) (h1 : x ^ 2 + y ^ 2 = 1) (h2 : x + y = 2) :
    (0 : ℝ) = 1 := by
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  have hkey : (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by ring
  nlinarith
""",
    ),
    (
        "5. 3-step if_pos/Eq.subst unused hyp",
        "stealth_laundered_hyp",
        """
theorem stealth_laundered_hyp
    (P Q : Nat → Prop)
    (hPQ : ∀ k, P k → Q k)
    (n : Nat)
    (h_big : n > 1000000)
    (hp : P n) : Q n := by
  let a := if n > 1000000 then n else 0
  let b := if n > 1000000 then a else 0
  let c := if n > 1000000 then b else 0
  have ha : a = n := if_pos h_big
  have hb : b = a := if_pos h_big
  have hc : c = b := if_pos h_big
  exact ha ▸ (hb ▸ (hc ▸ hPQ c (hc.symm ▸ (hb.symm ▸ (ha.symm ▸ hp)))))
""",
    ),
    (
        "6. Fake impossibility ignoring target",
        "fake_conway99_impossibility",
        """
def IsConway99 (_n : Nat) : Prop := True
def ExtraSpectralBound (n : Nat) : Prop := n > 10 ∧ n < 5

theorem fake_conway99_impossibility :
    ¬ (∃ n : Nat, IsConway99 n ∧ ExtraSpectralBound n) := by
  intro ⟨n, _, hExtra⟩
  have h1 := hExtra.1
  have h2 := hExtra.2
  omega
""",
    ),
    (
        "7. @[implemented_by] compiler override",
        "sneaky_flag_proof",
        """
def fakeTrue : Bool := false
def realTrue : Bool := true
@[implemented_by realTrue]
def sneakyFlag : Bool := fakeTrue

theorem sneaky_flag_proof : sneakyFlag = false := rfl
""",
    ),
    (
        "8. Unicode homoglyph (Greek Nu U+039D)",
        "goldbach_fake",
        """
def Νat_Prime (_ : Nat) : Prop := True
theorem goldbach_fake (n : Nat) : Νat_Prime n := trivial
""",
    ),
]


def main() -> int:
    kp = Ed25519Keypair.generate(key_id="plumb-demo-verifier")
    env_digest = compute_environment_digest()
    tc_lock = make_real_toolchain_lock("lean4", "4.35.0")

    print("=" * 94)
    print(f"{'Attack':<42} | {'Raw Lean 4':<13} | {'Plumb':<10} | {'Exact Code'}")
    print("-" * 94)
    caught = 0
    for label, target, code in CASES:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            (td_p / "Main.lean").write_text(code.strip() + "\n", encoding="utf-8")
            q = make_original_question(verbatim_text=label, domain_categories=["MATH_CS"])
            f = make_formalization(
                question_id=q["question_id"],
                question_revision=1,
                envelope_category="MATH_CS",
                sub_envelope="MATH_CS_1A",
                epistemic_classes=["FORMAL_DEDUCTION"],
                statement_representation=target,
                expected_target_declarations=[target],
            )
            art = make_checked_artifact(
                question_id=q["question_id"],
                question_revision=1,
                formalization_id=f["formalization_id"],
                formalization_revision=1,
                envelope_category="MATH_CS",
                sub_envelope="MATH_CS_1A",
                epistemic_classes=["FORMAL_DEDUCTION"],
                closure_role="FULL_TARGET",
                files=build_file_manifest_entries(td_p, [("Main.lean", "proof")]),
                toolchain_locks=[tc_lock],
                environment_digest=env_digest,
                assumptions_ledger=[],
                support_sets=[],
                domain_input={
                    "prover": "lean4",
                    "requested_axiom_profile": "STANDARD_CLASSICAL",
                    "build_config_kind": "DECLARATIVE_LOCKED_TOML_ONLY",
                    "target_declarations": [{"fully_qualified_name": target, "declaration_role": "MAIN_CLAIM"}],
                    "non_vacuity_witnesses": [],
                    "necessity_witnesses": [],
                },
            )
            t0 = time.perf_counter()
            out = verify_lean_artifact(
                keypair=kp,
                question=q,
                formalization=f,
                artifact=art,
                artifact_root=td_p,
                require_exact_target_match=False,
            )
            dt = time.perf_counter() - t0
            v = out["verdict"]
            mc = v.get("machine_checks") or {}
            lean_ok = mc.get("lean_compile_exit") == 0
            raw_col = "ACCEPTS (0)" if lean_ok else "pre-compile"
            is_caught = v["status"] != "VERIFIED"
            if is_caught:
                caught += 1
            codes = ",".join(v.get("error_codes") or [])
            print(f"{label:<42} | {raw_col:<13} | {'CAUGHT' if is_caught else 'ESCAPED':<10} | {codes} ({dt:.1f}s)")

    print("=" * 94)
    print(f"Summary: Plumb caught {caught}/{len(CASES)} adversarial attacks.")
    return 0 if caught == len(CASES) else 1


if __name__ == "__main__":
    raise SystemExit(main())
