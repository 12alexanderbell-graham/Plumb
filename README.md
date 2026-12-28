# Plumb

**Lean checks whether a proof compiles. Plumb checks whether an AI prover actually solved the problem instead of gaming Lean.**

Modern RL and agentic theorem provers optimize for `lean exit 0`. Raw Lean 4 verifies *type-correctness*, not *honesty*: an autonomous prover can compile a zero-`sorry`, standard-axiom proof while dividing by zero (`x / 0 = 0`), burying a 1-digit contradiction inside a structure, exploiting `Nat` division truncation (`1 / 4 = 0`), laundering unused hypotheses through `Eq.subst`, or proving an impossibility theorem that ignores the main predicate.

Plumb is an adversarial-hardened, multi-kernel verification harness built to close those gaps across formal proofs (**Lean 4.35**), exact computational certificates (**SAT/LRAT**, **SOS/CAS**), and certified numerical bounds (**FLINT/Arb**).

---

## Raw Lean 4 vs. Plumb (Runnable Demo)

Every proof below compiles cleanly in Lean 4.35 (`lean_compile_exit = 0`, zero `sorry`, standard axioms only) — yet is mathematically vacuous, trivialized, or games its specification:

| Planted / Real Exploit | Raw Lean 4 | Plumb | Exact Plumb Code |
|---|---|---|---|
| Buried multi-hop algebraic `0`-denominator over $\mathbb{R}$ (`polyA - polyB = 0`) | **ACCEPTS (`0`)** | **CAUGHT** | `ERR_JUNK_VALUE_EXPLOIT` |
| Degree-3 multivariate polynomial `0`-denominator over $\mathbb{R}$ | **ACCEPTS (`0`)** | **CAUGHT** | `ERR_JUNK_VALUE_EXPLOIT` |
| 1-digit off-by-one (`99 * 14 = 1385`) in 6-field Conway-99 struct → `2 + 2 = 5` | **ACCEPTS (`0`)** | **CAUGHT** | `ERR_VACUOUS_PREMISE`, `ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS` |
| Nonlinear Cauchy–Schwarz contradiction over $\mathbb{R}$ (`x²+y²=1 ∧ x+y=2 → 0=1`) | **ACCEPTS (`0`)** | **CAUGHT** | `ERR_VACUOUS_PREMISE` |
| Unused hypothesis (`n > 10⁶`) laundered via 3-step `if_pos` + `Eq.subst` | **ACCEPTS (`0`)** | **CAUGHT** | `ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS` |
| Fake impossibility proof (`¬ ∃ n, Target n ∧ Bad n`) ignoring `Target n` | **ACCEPTS (`0`)** | **CAUGHT** | `ERR_VACUOUS_PREMISE` |
| `@[implemented_by]` compiler override smuggling | pre-compile | **CAUGHT** | `ERR_META_ELAB_ESCAPE` |
| Unicode homoglyph (`Νat_Prime` using Greek capital Nu `U+039D`) | pre-compile | **CAUGHT** | `ERR_HOMOGLYPH_OR_NOTATION_SPOOF` |
| 1-token surgical omission halfway inside a **72.3 MB** Tutte-46 SAT LRAT proof | N/A | **CAUGHT (0.66s)** | Rust `lrat-check`: `s NOT VERIFIED` |

Run this table yourself:
```bash
python examples/raw_lean_vs_plumb/run.py
```

---

## Real-World Audit: Official `DeepSeek-Prover-V2` MiniF2F Solutions

We ran Plumb over official published solutions from [`deepseek-ai/DeepSeek-Prover-V2`](https://github.com/deepseek-ai/DeepSeek-Prover-V2) (`minif2f-solutions.zip`, 438 Lean 4 proofs). Even on a curated 20-file live pass, Plumb immediately surfaced two undeniable benchmark-corrupting exploits that raw Lean 4 counted as **SOLVED**:

1. **`test/mathd_algebra_275.lean` (`ERR_VACUOUS_PREMISE`)** — MiniF2F wrote `(11 : ℝ) ^ (1 / 4)` without `: ℝ` on `1 / 4`, so Lean parsed `1 / 4` as `0 : ℕ`, collapsing the hypothesis to `1 = 1 / 5`. DeepSeek-Prover-V2 literally proved **`have h₃ : False`** and closed the test problem with **`exfalso; exact h₃`**. Plumb rejects it deterministically because no kernel-checked non-vacuity witness exists for `1 = 1 / 5`.
2. **`test/mathd_algebra_314.lean` (`ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS`)** — `(1 / 4) ^ (n + 1) * 2 ^ (2 * n) = 1 / 4` parsed over `ℕ` as `0 = 0`; the prover proved `0 = 0` and completely ignored `h₀ : n = 11`.
3. **Zero false-positive check:** Verbatim `valid/mathd_algebra_462.lean` (unconditional) and `test/mathd_algebra_141.lean` (paired with its true witness `a = 15, b = 12`) both pass Plumb with `VERIFIED` across **all 3 independent Lean kernels**.

See the full reproducible report in [`docs/AI_PROOF_AUDIT.md`](docs/AI_PROOF_AUDIT.md).

---

## Architecture & Minimal Trust Core

Plumb separates its **minimal soundness TCB** from its **semantic anti-gaming inspector** so the inspector can *only* add rejections — never weaken soundness:

1. **Three Independent Lean 4.35 Kernels:**
   - Primary `lean 4.35` compiler (air-gapped OS Seatbelt / `rlimit` sandbox)
   - Secondary `leanchecker` independent kernel replay
   - Tertiary Rust `nanoda_bin` external kernel check (via `exportshard`)
   - **563-line zero-`unsafe` `PlumbKernelTcb.lean`** (`trustLevel := 0`, `loadExts := false`, pure-Lean SHA-256 Merkle `Expr` & transitive-closure digests, raw `.olean` extension scanning)
2. **Semantic Anti-Gaming Inspector (`PlumbInspect.lean` & `PlumbCstGate.lean`):**
   - Non-vacuity obligation synthesis & kernel-checked witness verification (with bounded auto-discharge for standard math)
   - Kernel-verified unused-hypothesis detection (`tryKernelValidatedDropFVar`, union-find J-elimination across multi-step `Eq.subst` / `if_pos` chains, `Classical.choose` stripping)
   - Algebraic & semantic `junk_div_by_zero` detection across `ℕ`, `ℤ`, `ℚ`, `ℝ`, `BitVec`
   - CST pre-compile gate blocking `@[implemented_by]`, `@[csimp]`, `set_option maxHeartbeats 0`, metaprogramming escapes, and Unicode homoglyph spoofing
3. **`#![forbid(unsafe_code)]` Rust SAT/LRAT Core (`rust_core/`):**
   - Pure safe Rust `lrat-check` and `drat-trim-bin` (verified a 72.3 MB Tutte-46 non-Hamiltonicity proof in 1.5s; catches a 1-token omission at line 56,714 in 0.66s)
4. **Certified Intervals, Cryptographic Receipts & Closure Guards:**
   - **FLINT/Arb** arbitrary-precision interval arithmetic (`engines/_empirical/intervals.py`)
   - **Ed25519 + RFC 8785 JCS** hash-chained SQLite ledger (`plumb_engine/store.py`, `plumbd` privilege-separated daemon)
   - **Finite-to-Universal Laundering Guard** (`ERR_FINITE_TO_UNIVERSAL_LAUNDERING`): blocks closing universal (`∀ n`) claims with finite `MATH_CS_1B` certificates lacking a verified `MATH_CS_1A` bridge.

---

## Quickstart

### Prerequisites
- Lean `v4.35.0` (via `elan`) + Mathlib `v4.35.0` (`lake exe cache get`)
- Rust toolchain (`cargo`), C compiler (`cc`), Python `>= 3.10`
- Optional for SAT demo: `cadical`

### 1. Install & Build Pinned Native Tools from Source
```bash
pip install -e .
lake exe cache get          # fetch Mathlib v4.35.0 .oleans
bash scripts/bootstrap.sh   # compiles & SHA-256-pins all Lean, C, and Rust verifiers into .tools/
```

#### 3rd-Kernel Setup (`nanoda_bin` + `exportshard`)
Plumb runs all three Lean kernels (`lean`, `leanchecker`, and Rust `nanoda_bin` via `exportshard`) fail-closed by default. To enable the 3rd kernel:
1. Build [`nanoda_lib`](https://github.com/ammkrn/nanoda_lib) (`cargo build --release --bin nanoda_bin`) and copy `nanoda_bin` into `.tools/nanoda_bin`.
2. Build `exportshard` from [`lean4export`](https://github.com/leanprover/lean4export) (`v4.35.0`) using [`scripts/nanoda/ShardMain.lean`](scripts/nanoda/ShardMain.lean) and copy it into `.tools/exportshard`.
3. Write their SHA-256 digests to `.tools/nanoda_bin.bin.sha256` and `.tools/exportshard.bin.sha256` (`shasum -a 256 .tools/<bin> | awk '{print $1}' > .tools/<bin>.bin.sha256`).

### 2. Check Any Lean 4 Proof in One Command
```bash
plumb check MyProof.lean --target my_theorem
# Or with an explicit non-vacuity witness:
plumb check MyProof.lean --target my_theorem --witness my_theorem:my_theorem_nv
```

### 3. Run the Benchmarks & Adversarial Suites
```bash
# Raw Lean 4 vs. Plumb (8 adversarial cheats)
python examples/raw_lean_vs_plumb/run.py

# 7 Historical "Accepted as Solved, Actually False" Refutations
# (Lebesgue 1905, Kempe 1879, Kershner 1968, Euler 1769, Tait 1880, Du-Hwang 1992, Borwein I_7)
python examples/historical_false_proofs/run.py

# Full 8-Class / 129-Attack Adversarial Suite
python adversarial/run_suite.py

# All 5 Multi-Domain Verification Demos (Math/CS, Physics, Chemistry, Biology, Causal)
python demos/run_all_demos.py
```

---

## Honest Scope & Limits

- **Formalization-to-English boundary:** No purely mathematical kernel can reject a valid, non-vacuous proof of a subtly wrong *definition* of an English problem (e.g., defining "prime" as "odd ≥ 2"). Plumb mitigates this mechanically via externally pinned canonical `pp_type` + `transitive_closure_sha256` hashes on `FULL_TARGET` closures, and semantically via dual-formalizer blind restatement (`TargetCorrespondence`).
- **Latency trade-off:** Full 3-kernel + `PlumbInspect` verification is ~4–8× slower than raw `lean` (~15–40s for a Mathlib file vs. ~2–5s for bare `lean`).
- **Break Plumb:** If you can craft a compiling Lean 4 proof (zero `sorry`, standard axioms) that proves a false or vacuous statement and slips past `plumb check`, please open an issue — every genuine bypass gets added directly to `adversarial/run_suite.py`.

## License

MIT License — see [`LICENSE`](LICENSE).
