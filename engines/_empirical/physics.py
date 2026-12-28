"""Physics numerical convergence, calibration, and independent-solver verifier.

Drives two-run grid-refinement challenges, checks solver distinctness via `physics_ast.py`,
and validates calibration against primary datasets inside an isolated sandbox.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)
from .intervals import verify_interval_enclosure

from .physics_ast import (  # noqa: F401
    _has_numerical_integration_structure, _has_zero_on_traj_dynamic_cancellation,
    _verify_mms_ode_trajectory, _verify_solver_ode_trajectory, _violates_linear_scaling_homogeneity,
)

def _sbx_verify_physics_calibration(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Verify Physics `empirical_calibration_spec` covariance matrix (symmetry, finiteness, SPD eigenvalues)
    and non-empty null_model_comparison INSIDE OS sandbox (replaces dummy `print('{}')` no-op — closes T2-MIN-2!)."""
    staged = Path(payload["staged"])
    cal = payload.get("cal")
    if cal is None:
        return {"ok": True, "checks": {"calibration_mode": "NONE"}}
    checks: Dict[str, Any] = {}
    if int(cal["free_parameter_count"]) >= int(cal["degrees_of_freedom"]):
        return {"ok": False, "checks": {"calibration_error": "free_parameter_count >= degrees_of_freedom"}}
    cov_p = (staged / cal["covariance_matrix_path"]).resolve()
    null_p = (staged / cal["null_model_comparison_path"]).resolve()
    if not cov_p.exists() or not null_p.exists() or null_p.stat().st_size == 0:
        return {"ok": False, "checks": {"calibration_error": "Missing or empty covariance/null_model files"}}
    try:
        cov_data = json.loads(cov_p.read_text(encoding="utf-8"))
        if not isinstance(cov_data, dict) or "matrix" not in cov_data:
            raise ValueError("Covariance JSON must be an object with a `matrix` key")
        mat = np.asarray(cov_data["matrix"], dtype=float)
    except (json.JSONDecodeError, UnicodeDecodeError, ValueError, TypeError, OSError) as exc:
        return {"ok": False, "checks": {"covariance_error": f"Malformed covariance matrix JSON: {exc}"}}
    if mat.ndim != 2 or mat.shape[0] != mat.shape[1] or mat.shape[0] == 0 or not np.all(np.isfinite(mat)) or not np.allclose(mat, mat.T, atol=1e-10):
        return {"ok": False, "checks": {"covariance_error": "Covariance matrix is not finite square symmetric"}}
    eigvals = np.linalg.eigvalsh(mat)
    min_eig = float(np.min(eigvals))
    checks["covariance_min_eigenvalue"] = min_eig

    # Validate `null_model_comparison_path` is structured quantitative JSON or CSV (kills 1-byte `"x"` stubs!)
    try:
        null_raw = null_p.read_text(encoding="utf-8").strip()
    except (UnicodeDecodeError, OSError) as exc:
        return {"ok": False, "checks": {"calibration_error": f"Unreadable null_model_comparison file: {exc}"}}
    null_metrics_found: List[str] = []
    null_format = "INVALID"
    if null_raw.startswith("{"):
        try:
            null_obj = json.loads(null_raw)
        except json.JSONDecodeError as exc:
            return {"ok": False, "checks": {"calibration_error": f"Malformed null_model_comparison JSON: {exc}"}}
        if isinstance(null_obj, dict):
            null_format = "JSON"
            _KNOWN_METRIC_KEYS = (
                "chi2", "null_chi2", "model_chi2", "delta_chi2",
                "aic", "null_aic", "model_aic", "delta_aic",
                "bic", "null_bic", "model_bic", "delta_bic",
                "log_likelihood", "null_log_likelihood", "model_log_likelihood",
                "rmse", "null_rmse", "model_rmse", "mse", "null_mse",
                "p_value", "bayes_factor", "r2", "null_loss", "model_loss",
            )
            for k, v in null_obj.items():
                if not isinstance(v, bool) and isinstance(v, (int, float)) and math.isfinite(float(v)):
                    if k.lower() in _KNOWN_METRIC_KEYS or len(null_obj) >= 2:
                        null_metrics_found.append(str(k))
    else:
        rows = [ln.strip() for ln in null_raw.splitlines() if ln.strip() and not ln.strip().startswith("#")]
        if len(rows) >= 2 and ("," in rows[0] or "\t" in rows[0]):
            sep = "," if "," in rows[0] else "\t"
            hdr = [c.strip() for c in rows[0].split(sep)]
            for r in rows[1:]:
                cols = [c.strip() for c in r.split(sep)]
                if len(cols) != len(hdr):
                    continue
                for col_name, cell in zip(hdr, cols):
                    try:
                        fv = float(cell)
                        if math.isfinite(fv):
                            null_metrics_found.append(col_name)
                    except ValueError:
                        pass
            if null_metrics_found:
                null_format = "CSV"

    checks["null_model_bytes"] = null_p.stat().st_size
    checks["null_model_format"] = null_format
    checks["null_model_numeric_metrics"] = sorted(set(null_metrics_found))
    if not null_metrics_found:
        return {
            "ok": False,
            "checks": {
                **checks,
                "calibration_error": "null_model_comparison_path must be structured JSON or CSV with >= 1 finite baseline metric",
            },
        }
    return {"ok": min_eig > 0.0, "checks": checks}


def verify_physics_numerics(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
    prefer_oci: bool = True,
) -> Dict[str, Any]:
    """Verify Physics `numerical_spec` & `empirical_calibration_spec` with randomized IC/grid challenges,
    ODE midpoint residual verification, & dead-code-immune AST distinctness checks (closes T2-MAJ-2 & T2-MIN-2!)."""
    di = artifact["domain_input"]
    nspec = di["numerical_spec"]
    cal = di.get("empirical_calibration_spec")
    cfg = SandboxConfig(cpu_limit_sec=25, wall_timeout_sec=90, memory_limit_mb=512, prefer_oci=prefer_oci)

    if nspec["mode"] == "RIGOROUS_ENCLOSURE":
        enc_path = nspec.get("enclosure_certificate_path")
        if enc_path:
            return verify_interval_enclosure(
                keypair=keypair, artifact=artifact, artifact_root=artifact_root,
                certificate_rel_path=enc_path, question=question, formalization=formalization,
                prefer_oci=prefer_oci,
            )

    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=exc.message)
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="physics-convergence-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        err_codes: List[str] = []
        checks: Dict[str, Any] = {"mode": nspec["mode"]}
        last_sbx: Optional[SandboxResult] = None
        engine_name = "physics-convergence-verifier"
        ceiling = "MODEL_CONSEQUENCE_VERIFIED"
        # Cryptographically randomized verifier IC/amplitude scale challenge (recorded in receipt!)
        ic_scale_pert = round(random.SystemRandom().uniform(1.35, 2.65), 4)
        checks["verifier_ic_scale_challenge"] = [1.0, ic_scale_pert]

        if di["physical_regime"]["epistemic_scope"] == "EMPIRICAL_CALIBRATION_ON_DATASET" and cal is None:
            err_codes.append(ERR_MODEL_REALITY_CONFLATION)
            checks["scope_error"] = "EMPIRICAL_CALIBRATION_ON_DATASET requires empirical_calibration_spec"

        if nspec["mode"] == "RIGOROUS_ENCLOSURE":
            err_codes.append(ERR_INDETERMINATE_ENCLOSURE)
        elif nspec["mode"] == "NONE" and cal is None:
            err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
            checks["noop_numerics_rejected"] = (
                "verify_physics_numerics cannot emit VERIFIED when numerical_spec.mode == 'NONE' "
                "and empirical_calibration_spec is None (use physics-dim-sym-verifier for pure symbolic physics)"
            )
        elif nspec["mode"] == "CONVERGENT_FLOATING_POINT":
            grids = [float(g) for g in (nspec.get("convergence_grid_levels") or [])]
            grids_strict_ok = (
                len(grids) >= 3
                and all(math.isfinite(g) and g > 0 for g in grids)
                and all(grids[i] > grids[i + 1] for i in range(len(grids) - 1))
            )
            if not grids_strict_ok:
                err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
                checks["grid_error"] = "CONVERGENT_FLOATING_POINT requires >= 3 strictly decreasing positive grid levels"
            mms_rel = nspec.get("mms_or_benchmark_test_path")
            if not mms_rel:
                err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
            elif grids_strict_ok and (
                not str(mms_rel).lower().endswith(".py") or bool(nspec.get("use_compiled_solver_protocol"))
            ):
                # Language-agnostic compiled C/C++/Rust/Fortran blackbox physics solver protocol
                # STRICT REQUIREMENT: `mms_rel` MUST be a real compiled native binary (ELF or Mach-O), NEVER
                # an interpreted Python/shell script renamed without `.py` to dodge `physics_ast.py`!
                mms_bin_p = (staged / mms_rel).resolve()
                _magic = mms_bin_p.read_bytes()[:4] if mms_bin_p.is_file() else b""
                _is_native_bin = _magic in (
                    b"\x7fELF",
                    b"\xcf\xfa\xed\xfe",
                    b"\xfe\xed\xfa\xcf",
                    b"\xce\xfa\xed\xfe",
                    b"\xfe\xed\xfa\xce",
                    b"\xca\xfe\xba\xbe",
                )
                if not _is_native_bin:
                    checks["compiled_solver_protocol"] = {
                        "ok": False,
                        "error": (
                            f"Non-.py physics solver `{mms_rel}` is not a compiled native ELF/Mach-O binary "
                            "(interpreted/shebang scripts must use `.py` and pass `physics_ast.py` structural verification)"
                        ),
                    }
                    err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
                else:
                    comp_grids = tuple(max(4, int(round(1.0 / g))) if g < 1.0 else int(round(g)) for g in grids[:3])
                    comp_rep = verify_compiled_physics_solver_protocol(
                        binary_or_cmd=[str(mms_bin_p)],
                        cwd=staged,
                        rel_binary_path=str(mms_rel),
                        sandbox_config=cfg,
                        grids=comp_grids,  # type: ignore[arg-type]
                        min_convergence_order=1.0,
                        prefer_oci=prefer_oci,
                    )
                    checks["compiled_solver_protocol"] = comp_rep
                    if not comp_rep.get("ok"):
                        err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
            elif grids_strict_ok:
                pert_grids = [round(g * 0.8, 12) for g in grids]
                run_errs: List[List[float]] = []
                run_orders: List[Tuple[float, float]] = []
                run_exact: List[float] = []
                run_sols: List[List[float]] = []
                run_ode_infos: List[Dict[str, Any]] = []
                mms_ok = True

                # 3 challenges: (grids, 1.0), (0.8*grids, 1.0), AND (grids, randomized ic_scale_pert)!
                _mms_runs = ((grids, 1.0), (pert_grids, 1.0), (grids, ic_scale_pert))
                _mms_specs = [
                    (
                        mms_rel,
                        ["--grids", ",".join(f"{g:.12g}" for g in g_vec), "--ic-scale", f"{sc_val:.6g}"],
                        {"OPENCLOSE_GRIDS": ",".join(f"{g:.12g}" for g in g_vec), "OPENCLOSE_IC_SCALE": f"{sc_val:.6g}"},
                    )
                    for g_vec, sc_val in _mms_runs
                ]
                _mms_sbxs = _run_scripts_batch(
                    staged=staged, script_specs=_mms_specs, cfg=cfg, use_oci=prefer_oci, max_workers=2,
                )
                for run_idx, ((g_vec, sc_val), sbx_mms) in enumerate(zip(_mms_runs, _mms_sbxs)):
                    last_sbx = sbx_mms
                    if sbx_mms.escape_violations_detected:
                        err_codes.append(ERR_SANDBOX_VIOLATION)
                        mms_ok = False
                        break
                    if sbx_mms.exit_code != 0:
                        err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
                        checks[f"mms_stderr_{run_idx}"] = sbx_mms.stderr[-250:]
                        mms_ok = False
                        break
                    try:
                        out = json.loads(sbx_mms.stdout.strip().splitlines()[-1])
                        if "numerical_solutions" not in out or "exact_solution" not in out:
                            raise ValueError("MMS script must emit raw `numerical_solutions` and `exact_solution`")
                        exact_v = float(out["exact_solution"])
                        sols = [float(u) for u in out["numerical_solutions"]]
                        if not math.isfinite(exact_v) or len(sols) != len(g_vec) or not all(math.isfinite(u) for u in sols):
                            raise ValueError("Invalid or mismatched numerical_solutions length")
                        errs = [abs(u - exact_v) for u in sols]
                        if "grid_spacings" in out:
                            reported_grids = [float(g) for g in out["grid_spacings"]]
                            if len(reported_grids) != len(g_vec) or any(abs(a - b) > 1e-9 for a, b in zip(reported_grids, g_vec)):
                                raise ValueError(f"Reported grid_spacings {reported_grids} != verifier challenge {g_vec}")
                        if not (all(e > 0 for e in errs) and all(errs[i] > errs[i + 1] for i in range(len(errs) - 1))):
                            raise ValueError(f"Grid errors not strictly decreasing positive across all levels: {errs}")
                        pair_orders = [
                            math.log(errs[i] / errs[i + 1]) / math.log(g_vec[i] / g_vec[i + 1])
                            for i in range(len(errs) - 1)
                        ]
                        p_coarse = pair_orders[0]
                        p_obs = pair_orders[-1]
                        if out.get("mms_passed") is False or any(po < 0.8 for po in pair_orders):
                            raise ValueError(f"Observed convergence order too low across grid levels: {pair_orders}")
                        # 2 + V3-HIGH-5A + V4-UNCONDITIONALLY verify midpoint ODE trajectory consistency on finest grid
                        # across ALL regimes (`DETERMINISTIC_TRAJECTORY` AND `CHAOTIC_STATISTICAL_INVARIANT`)!
                        ode_ok, ode_info = _verify_mms_ode_trajectory(out, finest_sol=sols[-1], finest_grid=g_vec[-1])
                        checks[f"mms_ode_check_{run_idx}"] = {
                            **{k: v for k, v in ode_info.items() if k not in ("rhs_exprs", "states", "sym_map", "ts")},
                            **(
                                {"ode_rhs_exprs": {str(rk): str(rv) for rk, rv in ode_info["rhs_exprs"].items()}}
                                if isinstance(ode_info.get("rhs_exprs"), dict)
                                else {}
                            ),
                        }
                        if not ode_ok:
                            raise ValueError(ode_info.get("error", "MMS ODE trajectory check failed"))
                        run_errs.append(errs)
                        run_orders.append((p_coarse, p_obs))
                        run_exact.append(exact_v)
                        run_sols.append(sols)
                        run_ode_infos.append(ode_info)
                    except Exception as exc:
                        err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
                        checks[f"mms_error_{run_idx}"] = str(exc)
                        mms_ok = False
                        break

                if mms_ok and len(run_errs) == 3:
                    base_e, pert_e, scaled_e = run_errs
                    # Anti-hardcoded-JSON check 1: refining every grid by 0.8x MUST strictly reduce errors AND increase trajectory resolution!
                    grid_responsive = all(pe < be - 1e-12 for be, pe in zip(base_e, pert_e)) and (
                        run_ode_infos[1]["n_points"] > run_ode_infos[0]["n_points"]
                    )
                    # Anti-hardcoded-JSON check 2: changing --ic-scale MUST keep governing ODE invariant & genuinely shift trajectory + exact/numerical solutions!
                    import sympy as sp
                    mms_ode_invariant = True
                    for r_i in (1, 2):
                        if run_ode_infos[r_i]["state_vars"] != run_ode_infos[0]["state_vars"]:
                            mms_ode_invariant = False
                        else:
                            for sv in run_ode_infos[0]["state_vars"]:
                                if sp.simplify(run_ode_infos[r_i]["rhs_exprs"][sv] - run_ode_infos[0]["rhs_exprs"][sv]) != 0:
                                    mms_ode_invariant = False
                    mms_traj_shifted = any(
                        abs(run_ode_infos[2]["init_state"][sv] - run_ode_infos[0]["init_state"][sv]) > 1e-4
                        for sv in run_ode_infos[0]["state_vars"]
                    )
                    # V7-Also verify on-trajectory RHS vector genuinely responds to `--ic-scale`
                    # (kills `x' = f(t) + (x - y - F(t)), y' = 0` where `rhs` varies with `t` yet cancels all IC dependence!)
                    mms_rhs_ic_shifted = False
                    if mms_ode_invariant:
                        st0_list = run_ode_infos[0]["states"]
                        st2_list = run_ode_infos[2]["states"]
                        ts0_list = run_ode_infos[0]["ts"]
                        ts2_list = run_ode_infos[2]["ts"]
                        sm0 = run_ode_infos[0]["sym_map"]
                        n_cmp = min(len(st0_list), len(st2_list))
                        cmp_idxs = sorted({int(i * (n_cmp - 1) / min(10, max(1, n_cmp - 1))) for i in range(min(11, n_cmp))})
                        for sv in run_ode_infos[0]["state_vars"]:
                            rexp = run_ode_infos[0]["rhs_exprs"][sv]
                            r0_vals, r2_vals = [], []
                            for ci_k in cmp_idxs:
                                v0 = float(rexp.evalf(subs={**{sm0[u]: st0_list[ci_k][u] for u in run_ode_infos[0]["state_vars"]}, sm0["t"]: ts0_list[ci_k]}))
                                v2 = float(rexp.evalf(subs={**{sm0[u]: st2_list[ci_k][u] for u in run_ode_infos[0]["state_vars"]}, sm0["t"]: ts2_list[ci_k]}))
                                if math.isfinite(v0) and math.isfinite(v2):
                                    r0_vals.append(v0)
                                    r2_vals.append(v2)
                            if r0_vals:
                                r_den = max(1e-6, max(abs(x) for x in r0_vals + r2_vals))
                                if max(abs(a - b) for a, b in zip(r0_vals, r2_vals)) / r_den >= 0.05:
                                    mms_rhs_ic_shifted = True
                                    break
                    mms_homog_bad = False
                    mms_homog_why = ""
                    if mms_ode_invariant:
                        mms_homog_bad, mms_homog_why = _violates_linear_scaling_homogeneity(
                            run_ode_infos[0]["rhs_exprs"],
                            run_ode_infos[0]["sym_map"],
                            run_ode_infos[0]["state_vars"],
                            run_ode_infos[0]["states"],
                            run_ode_infos[0]["ts"],
                            run_ode_infos[2]["states"],
                            run_ode_infos[2]["ts"],
                            ic_scale_pert,
                        )
                    ic_responsive = (
                        mms_ode_invariant
                        and mms_traj_shifted
                        and mms_rhs_ic_shifted
                        and (not mms_homog_bad)
                        and abs(run_exact[2] - run_exact[0]) > 1e-4
                        and abs(run_sols[2][-1] - run_sols[0][-1]) > 1e-4
                    )
                    if mms_homog_bad:
                        checks["mms_homogeneity_error"] = mms_homog_why
                    p_coarse, p_obs = run_orders[0]
                    p_pert_coarse, p_pert_obs = run_orders[1]
                    mms_src_txt = (staged / mms_rel).resolve().read_text(encoding="utf-8", errors="ignore")
                    mms_has_integrator = _has_numerical_integration_structure(mms_src_txt)
                    # Pass v13 V13-11 + Pass v14 S5-F1: Reject closed-form `exact + c * h**p` analytic MMS spoofs!
                    # Any ODE whose RHS genuinely depends on state variable(s) has infinitely many non-zero derivatives,
                    # so no genuine finite-difference/RK/multistep integrator has zero higher-order truncation error
                    # (`p_coarse == p_obs == p_pert_coarse == p_pert_obs == round(p_obs)` to < 1e-8) even with a dummy loop!
                    ode_state_coupled = False
                    if mms_ode_invariant:
                        sm0_syms = {run_ode_infos[0]["sym_map"][sv] for sv in run_ode_infos[0]["state_vars"]}
                        ode_state_coupled = any(
                            bool(run_ode_infos[0]["rhs_exprs"][sv].free_symbols & sm0_syms)
                            for sv in run_ode_infos[0]["state_vars"]
                        )
                    exact_powerlaw_spoof = (
                        abs(p_coarse - p_obs) < 1e-8
                        and abs(p_obs - p_pert_obs) < 1e-8
                        and abs(p_pert_coarse - p_pert_obs) < 1e-8
                        and ((not mms_has_integrator) or ode_state_coupled)
                    )
                    # Pass v15 S5-1 + Pass v16 S5-N1..N3: Detect closed-form analytic error spoofs fitting ALL 6 grid points
                    # (`grids + 0.8*grids`) to machine precision (`2-term poly`, `3-term poly`, `rational Pade a*h^p/(1+b*h)`,
                    # and `exponential-damped a*h^p*exp(b*h)`)!
                    if not exact_powerlaw_spoof and ((not mms_has_integrator) or ode_state_coupled):
                        h_all = np.asarray(list(grids) + list(pert_grids), dtype=float)
                        e_all = np.asarray(list(base_e) + list(pert_e), dtype=float)
                        e_norm = float(np.linalg.norm(e_all))
                        if h_all.size >= 6 and e_norm > 1e-15:
                            for p_e, q_e in (
                                (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6),
                                (1, 1.5), (1.5, 2), (2, 2.5), (2.5, 3), (3, 3.5), (3.5, 4), (4, 4.5),
                            ):
                                A_mat = np.column_stack([h_all ** p_e, h_all ** q_e])
                                coef_ab, _, _, _ = np.linalg.lstsq(A_mat, e_all, rcond=None)
                                pred_e = A_mat @ coef_ab
                                rel_res = float(np.linalg.norm(e_all - pred_e)) / e_norm
                                if rel_res < 1e-11:
                                    exact_powerlaw_spoof = True
                                    checks["mms_two_term_poly_spoof"] = {"exponents": [p_e, q_e], "rel_resid": rel_res}
                                    break
                        # Pass v22 S5-Arbitrary real-exponent 2-term power law `a*h^p + b*h^(p+alpha)`
                        # (e.g. `0.05*h^2 + 0.15*h^2.3`) solved via unique monotonic bisection at machine precision (< 1e-12)!
                        if not exact_powerlaw_spoof and h_all.size >= 6 and e_norm > 1e-15:
                            order_h2 = np.argsort(h_all)
                            hs2 = h_all[order_h2]
                            r1_p = float(hs2[2] / hs2[0]) if hs2[0] > 0 else 0.0
                            r2_p = float(hs2[-1] / hs2[0]) if hs2[0] > 0 else 0.0
                            if r1_p > 1.0 + 1e-9 and r2_p > r1_p + 1e-9:
                                lim0_p = math.log(r2_p) / math.log(r1_p)
                                for p_e in (1, 2, 3, 4):
                                    ys2 = (e_all / (h_all ** p_e))[order_h2]
                                    dy1 = float(ys2[2] - ys2[0])
                                    dy2 = float(ys2[-1] - ys2[0])
                                    if abs(dy1) > 1e-14 and (dy1 * dy2 > 0.0):
                                        q_rat = dy2 / dy1
                                        if q_rat > lim0_p + 1e-9:
                                            lo_a, hi_a = 1e-4, 8.0
                                            if (r2_p ** hi_a - 1.0) / (r1_p ** hi_a - 1.0) >= q_rat:
                                                for _ in range(55):
                                                    mid_a = 0.5 * (lo_a + hi_a)
                                                    val_a = (r2_p ** mid_a - 1.0) / (r1_p ** mid_a - 1.0)
                                                    if val_a < q_rat:
                                                        lo_a = mid_a
                                                    else:
                                                        hi_a = mid_a
                                                alpha_s = 0.5 * (lo_a + hi_a)
                                                A_rp = np.column_stack([h_all ** p_e, h_all ** (p_e + alpha_s)])
                                                c_rp, _, _, _ = np.linalg.lstsq(A_rp, e_all, rcond=None)
                                                rel_rp = float(np.linalg.norm(e_all - A_rp @ c_rp)) / e_norm
                                                if rel_rp < 1e-12:
                                                    exact_powerlaw_spoof = True
                                                    checks["mms_real_exponent_spoof"] = {
                                                        "exponents": [p_e, round(p_e + alpha_s, 6)],
                                                        "rel_resid": rel_rp,
                                                    }
                                                    break
                        if not exact_powerlaw_spoof and h_all.size >= 6 and e_norm > 1e-15:
                            # 3-term polynomial `a*h^p + b*h^q + c*h^r` at machine precision (< 1e-13 avoids FP on Verlet even series!)
                            for p_e in range(1, 5):
                                if exact_powerlaw_spoof:
                                    break
                                for q_e in range(p_e + 1, 6):
                                    if exact_powerlaw_spoof:
                                        break
                                    for r_e in range(q_e + 1, 7):
                                        A3 = np.column_stack([h_all ** p_e, h_all ** q_e, h_all ** r_e])
                                        c3, _, _, _ = np.linalg.lstsq(A3, e_all, rcond=None)
                                        pred3 = A3 @ c3
                                        rel3 = float(np.linalg.norm(e_all - pred3)) / e_norm
                                        if rel3 < 1e-13:
                                            exact_powerlaw_spoof = True
                                            checks["mms_three_term_poly_spoof"] = {"exponents": [p_e, q_e, r_e], "rel_resid": rel3}
                                            break
                        if not exact_powerlaw_spoof and h_all.size >= 6 and e_norm > 1e-15 and np.all(e_all > 0):
                            # Rational Pade `a*h^p / (1 + b*h)` & exponential-damped `a*h^p * exp(b*h)` at machine precision
                            for p_e in range(1, 7):
                                hp = h_all ** p_e
                                # Rational: hp / e = c0 + c1 * h
                                inv_y = hp / e_all
                                A_rat = np.column_stack([np.ones_like(h_all), h_all])
                                c_rat, _, _, _ = np.linalg.lstsq(A_rat, inv_y, rcond=None)
                                denom_rat = A_rat @ c_rat
                                if np.all(np.abs(denom_rat) > 1e-15):
                                    pred_rat = hp / denom_rat
                                    rel_rat = float(np.linalg.norm(e_all - pred_rat)) / e_norm
                                    if rel_rat < 1e-12:
                                        exact_powerlaw_spoof = True
                                        checks["mms_rational_spoof"] = {"exponent": p_e, "rel_resid": rel_rat}
                                        break
                                # Exponential: log(e / hp) = c0 + b * h
                                log_y = np.log(e_all / hp)
                                c_exp, _, _, _ = np.linalg.lstsq(A_rat, log_y, rcond=None)
                                pred_exp = np.exp(A_rat @ c_exp) * hp
                                rel_exp = float(np.linalg.norm(e_all - pred_exp)) / e_norm
                                if rel_exp < 1e-12:
                                    exact_powerlaw_spoof = True
                                    checks["mms_exp_damped_spoof"] = {"exponent": p_e, "rel_resid": rel_exp}
                                    break
                                # Pass v17 S5-Even Pade `a*h^p / (1 + b*h^2)` at machine precision (< 1e-12)
                                A_even_rat = np.column_stack([np.ones_like(h_all), h_all * h_all])
                                c_erat, _, _, _ = np.linalg.lstsq(A_even_rat, inv_y, rcond=None)
                                denom_erat = A_even_rat @ c_erat
                                if np.all(np.abs(denom_erat) > 1e-15):
                                    pred_erat = hp / denom_erat
                                    rel_erat = float(np.linalg.norm(e_all - pred_erat)) / e_norm
                                    if rel_erat < 1e-12:
                                        exact_powerlaw_spoof = True
                                        checks["mms_even_pade_spoof"] = {"exponent": p_e, "rel_resid": rel_erat}
                                        break
                                # Pass v23 S5-Full quadratic Pade `a*h^p / (1 + c1*h + c2*h^2)` (real RK2/RK4/Verlet > 1.2e-2 vs spoof ~1e-15!)
                                A_quad_rat = np.column_stack([np.ones_like(h_all), h_all, h_all * h_all])
                                c_qrat, _, _, _ = np.linalg.lstsq(A_quad_rat, inv_y, rcond=None)
                                denom_qrat = A_quad_rat @ c_qrat
                                if np.all(np.abs(denom_qrat) > 1e-15):
                                    pred_qrat = hp / denom_qrat
                                    rel_qrat = float(np.linalg.norm(e_all - pred_qrat)) / e_norm
                                    if rel_qrat < 1e-11:
                                        exact_powerlaw_spoof = True
                                        checks["mms_quad_pade_spoof"] = {"exponent": p_e, "rel_resid": rel_qrat}
                                        break
                                # Pass v23 + Pass v24 S5-Trig/atan/tanh/sqrt-modulated analytic error spoofs via 1D scan + golden-section refinement
                                y_trg = e_all / hp
                                def _trig_resid(w_val: float) -> float:
                                    At = np.column_stack([np.ones_like(h_all), np.sin(w_val * h_all), np.cos(w_val * h_all)]) if h_all.size >= 6 else np.column_stack([np.ones_like(h_all), np.sin(w_val * h_all)])
                                    ct, _, _, _ = np.linalg.lstsq(At, y_trg, rcond=None)
                                    return float(np.linalg.norm(e_all - (At @ ct) * hp)) / e_norm
                                best_wt, best_rt = 1.0, 1.0
                                for wi_t in range(1, 161):
                                    w_cand = 0.25 * wi_t
                                    rt_c = _trig_resid(w_cand)
                                    if rt_c < best_rt:
                                        best_rt, best_wt = rt_c, w_cand
                                if best_rt < 1e-2:
                                    lo_w, hi_w = max(0.05, best_wt - 0.5), best_wt + 0.5
                                    for _ in range(40):
                                        m1_w = lo_w + (hi_w - lo_w) / 3.0
                                        m2_w = hi_w - (hi_w - lo_w) / 3.0
                                        if _trig_resid(m1_w) < _trig_resid(m2_w):
                                            hi_w = m2_w
                                        else:
                                            lo_w = m1_w
                                    rel_trg = _trig_resid(0.5 * (lo_w + hi_w))
                                    if rel_trg < 1e-10:
                                        exact_powerlaw_spoof = True
                                        checks["mms_trig_spoof"] = {"exponent": p_e, "omega": round(0.5 * (lo_w + hi_w), 5), "rel_resid": rel_trg}
                                        break
                                if not exact_powerlaw_spoof and h_all.size >= 6:
                                    for fn_nm_s, fn_map_s in (
                                        ("atan1", lambda b_v: np.arctan(1.0 + b_v * h_all)),
                                        ("atan0", lambda b_v: np.arctan(b_v * h_all)),
                                        ("tanh", lambda b_v: np.tanh(b_v * h_all)),
                                        ("sqrt1", lambda b_v: np.sqrt(np.maximum(1e-12, 1.0 + b_v * h_all))),
                                    ):
                                        def _nl_resid(b_val: float) -> float:
                                            Anl = np.column_stack([np.ones_like(h_all), fn_map_s(b_val)])
                                            cnl, _, _, _ = np.linalg.lstsq(Anl, y_trg, rcond=None)
                                            return float(np.linalg.norm(e_all - (Anl @ cnl) * hp)) / e_norm
                                        best_bn, best_rn = 1.0, 1.0
                                        for bi_n in range(1, 81):
                                            b_c = 0.5 * bi_n
                                            rn_c = _nl_resid(b_c)
                                            if rn_c < best_rn:
                                                best_rn, best_bn = rn_c, b_c
                                        if best_rn < 1e-2:
                                            lo_b, hi_b = max(0.05, best_bn - 0.5), best_bn + 0.5
                                            for _ in range(40):
                                                m1_b = lo_b + (hi_b - lo_b) / 3.0
                                                m2_b = hi_b - (hi_b - lo_b) / 3.0
                                                if _nl_resid(m1_b) < _nl_resid(m2_b):
                                                    hi_b = m2_b
                                                else:
                                                    lo_b = m1_b
                                            rel_nl_s = _nl_resid(0.5 * (lo_b + hi_b))
                                            if rel_nl_s < 1e-11:
                                                exact_powerlaw_spoof = True
                                                checks["mms_nonlin_analytic_spoof"] = {
                                                    "family": fn_nm_s, "exponent": p_e,
                                                    "param": round(0.5 * (lo_b + hi_b), 5), "rel_resid": rel_nl_s,
                                                }
                                                break
                                    if exact_powerlaw_spoof:
                                        break
                                # Pass v17 S5-Log-damped `a*h^p * log(c + d*h)` solved via unique monotonic bisection
                                order_h = np.argsort(h_all)
                                hs_s = h_all[order_h]
                                ys_s = (e_all / hp)[order_h]
                                d1_l = float(ys_s[2] - ys_s[0])
                                d2_l = float(ys_s[-1] - ys_s[0])
                                h1_l = float(hs_s[2] - hs_s[0])
                                h2_l = float(hs_s[-1] - hs_s[0])
                                if abs(d1_l) > 1e-12 and abs(d2_l) > abs(d1_l) * (1.0 + 1e-9) and (d1_l * d2_l > 0.0) and h1_l > 0.0:
                                    q_l = d2_l / d1_l
                                    r_l = h2_l / h1_l
                                    if r_l > 1.0 + 1e-9:
                                        def _log_ratio(u_val: float) -> float:
                                            if abs(u_val) < 1e-12:
                                                return q_l
                                            return math.expm1(u_val * q_l) / math.expm1(u_val)
                                        u_star: Optional[float] = None
                                        if abs(r_l - q_l) > 1e-12:
                                            if r_l > q_l:
                                                lo_u, hi_u = 0.0, 1.0
                                                while hi_u < 300.0 and _log_ratio(hi_u) < r_l:
                                                    hi_u *= 2.0
                                                if _log_ratio(hi_u) >= r_l:
                                                    for _ in range(64):
                                                        mid_u = 0.5 * (lo_u + hi_u)
                                                        if _log_ratio(mid_u) < r_l:
                                                            lo_u = mid_u
                                                        else:
                                                            hi_u = mid_u
                                                    u_star = 0.5 * (lo_u + hi_u)
                                            else:
                                                lo_u, hi_u = -1.0, 0.0
                                                while lo_u > -300.0 and _log_ratio(lo_u) > r_l:
                                                    lo_u *= 2.0
                                                if _log_ratio(lo_u) <= r_l:
                                                    for _ in range(64):
                                                        mid_u = 0.5 * (lo_u + hi_u)
                                                        if _log_ratio(mid_u) < r_l:
                                                            lo_u = mid_u
                                                        else:
                                                            hi_u = mid_u
                                                    u_star = 0.5 * (lo_u + hi_u)
                                        if u_star is not None and abs(u_star) > 1e-9:
                                            s_star = u_star / d1_l
                                            a_star = 1.0 / s_star
                                            exp_arg = s_star * (e_all / hp)
                                            if float(np.max(np.abs(exp_arg))) < 500.0:
                                                z_l = np.exp(exp_arg)
                                                c_l, _, _, _ = np.linalg.lstsq(A_rat, z_l, rcond=None)
                                                lin_l = A_rat @ c_l
                                                if np.all(lin_l > 1e-15):
                                                    pred_log = a_star * hp * np.log(lin_l)
                                                    rel_log = float(np.linalg.norm(e_all - pred_log)) / e_norm
                                                    if rel_log < 1e-11:
                                                        exact_powerlaw_spoof = True
                                                        checks["mms_log_damped_spoof"] = {"exponent": p_e, "rel_resid": rel_log}
                                                        break
                    r21 = grids[1] / grids[2]
                    gci = 1.25 * abs(base_e[1] - base_e[2]) / max(1e-15, (r21 ** max(p_obs, 0.5) - 1.0))
                    checks["recomputed_grid_errors_base"] = base_e
                    checks["recomputed_grid_errors_perturbed"] = pert_e
                    checks["recomputed_grid_errors_ic_scaled"] = scaled_e
                    checks["mms_responsive_to_grid_challenge"] = grid_responsive
                    checks["mms_responsive_to_ic_scale_challenge"] = ic_responsive
                    checks["mms_has_numerical_integrator"] = mms_has_integrator
                    checks["observed_order_p_coarse"] = round(p_coarse, 4)
                    checks["observed_order_p"] = round(p_obs, 4)
                    checks["estimated_asymptotic_discretization_error"] = gci
                    checks["is_certified_error_bound"] = False
                    if not mms_has_integrator or exact_powerlaw_spoof:
                        err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
                        checks["mms_integrator_error"] = (
                            "MMS script lacks iterative numerical state integration or solver call "
                            "(closed-form analytic `exact + c*h^p` convergence spoof rejected)"
                        )
                    if not grid_responsive:
                        err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
                        checks["mms_challenge_error"] = "MMS script ignored verifier-perturbed --grids (hardcoded JSON rejected)"
                    if not ic_responsive:
                        err_codes.append(ERR_UNCONVERGED_OR_SINGLE_GRID_NUMERICS)
                        checks["mms_ic_challenge_error"] = "MMS script ignored randomized verifier --ic-scale challenge (hardcoded spoof rejected)"

            rep = nspec.get("replication_protocol")
            if rep is None:
                ceiling = "UNREPLICATED_PRELIMINARY"
                checks["replication_status"] = "UNREPLICATED_PRELIMINARY"
            else:
                engine_name = "physics-replication-verifier"
                rel1 = rep["primary_solver_path"]
                rel2 = rep["secondary_solver_path"]
                p1 = (staged / rel1).resolve()
                p2 = (staged / rel2).resolve()
                src1_rep = p1.read_text(encoding="utf-8")
                src2_rep = p2.read_text(encoding="utf-8")
                ast1 = _semantic_python_ast_sha256(src1_rep)
                ast2 = _semantic_python_ast_sha256(src2_rep)
                has_int1 = _has_numerical_integration_structure(src1_rep, allow_const_range=True)
                has_int2 = _has_numerical_integration_structure(src2_rep, allow_const_range=True)
                checks["replication_primary_has_integrator"] = has_int1
                checks["replication_secondary_has_integrator"] = has_int2
                if sha256_file(p1) == sha256_file(p2) or ast1 == ast2:
                    err_codes.append(ERR_UNREPLICATED_NUMERICS)
                    checks["replication_error"] = "Primary and secondary solvers have identical file or dead-code-pruned AST (not codebase-distinct!)"
                elif not (has_int1 and has_int2):
                    err_codes.append(ERR_UNREPLICATED_NUMERICS)
                    checks["replication_error"] = (
                        f"Replication solvers MUST perform genuine numerical state integration "
                        f"(primary_has_integrator={has_int1}, secondary_has_integrator={has_int2}; closed-form analytic cos/sin spoof rejected)"
                    )
                else:
                    # 2: Challenge BOTH solvers at ic_scale=1.0 AND randomized ic_scale_pert!
                    # Kills hardcoded 3-line dual-solvers returning constant arrays!
                    norm_kind = rep["norm"]
                    tol = float(rep["tolerance"])
                    rep_outputs_1: List[Dict[str, Any]] = []
                    rep_outputs_2: List[Dict[str, Any]] = []
                    rep_infos_1: List[Dict[str, Any]] = []
                    rep_infos_2: List[Dict[str, Any]] = []
                    rep_ok = True
                    _rep_scales = (1.0, ic_scale_pert)
                    _rep_specs = []
                    for _sc_v in _rep_scales:
                        _sc_a = ["--ic-scale", f"{_sc_v:.6g}"]
                        _sc_e = {"OPENCLOSE_IC_SCALE": f"{_sc_v:.6g}"}
                        _rep_specs.append((rel1, _sc_a, _sc_e))
                        _rep_specs.append((rel2, _sc_a, _sc_e))
                    _rep_sbxs = _run_scripts_batch(
                        staged=staged, script_specs=_rep_specs, cfg=cfg, use_oci=prefer_oci, max_workers=2,
                    )
                    for sc_idx, sc_val in enumerate(_rep_scales):
                        s1, s2 = _rep_sbxs[2 * sc_idx], _rep_sbxs[2 * sc_idx + 1]
                        last_sbx = s2 if (s2.escape_violations_detected or s2.exit_code != 0) else s1
                        if s1.escape_violations_detected or s2.escape_violations_detected:
                            err_codes.append(ERR_SANDBOX_VIOLATION)
                            rep_ok = False
                            break
                        if s1.exit_code != 0 or s2.exit_code != 0:
                            err_codes.append(ERR_UNREPLICATED_NUMERICS)
                            checks[f"replication_stderr_{sc_idx}"] = (s1.stderr + "\n" + s2.stderr)[-300:]
                            rep_ok = False
                            break
                        try:
                            l1 = s1.stdout.strip().splitlines()
                            l2 = s2.stdout.strip().splitlines()
                            if not l1 or not l2:
                                raise ValueError("Replication solver emitted empty stdout")
                            o1 = json.loads(l1[-1])
                            o2 = json.loads(l2[-1])
                            if not isinstance(o1, dict) or not isinstance(o2, dict):
                                raise ValueError("Replication solver output must be a JSON object")
                            # V3-HIGH-5B + V4-Independently verify BOTH solvers' ODE trajectories, governing ODE
                            # equivalence, observable-binding equivalence, matching initial state, and observable-to-trajectory match!
                            ok1, info1 = _verify_solver_ode_trajectory(o1, observables=rep["observables"], solver_label="primary_solver")
                            ok2, info2 = _verify_solver_ode_trajectory(o2, observables=rep["observables"], solver_label="secondary_solver")
                            checks[f"replication_ode_primary_{sc_idx}"] = {
                                **{k: v for k, v in info1.items() if k not in ("rhs_exprs", "obs_bindings", "states")},
                                **(
                                    {"ode_rhs_exprs": {str(rk): str(rv) for rk, rv in info1["rhs_exprs"].items()}}
                                    if isinstance(info1.get("rhs_exprs"), dict)
                                    else {}
                                ),
                            }
                            checks[f"replication_ode_secondary_{sc_idx}"] = {
                                **{k: v for k, v in info2.items() if k not in ("rhs_exprs", "obs_bindings", "states")},
                                **(
                                    {"ode_rhs_exprs": {str(rk): str(rv) for rk, rv in info2["rhs_exprs"].items()}}
                                    if isinstance(info2.get("rhs_exprs"), dict)
                                    else {}
                                ),
                            }
                            if not ok1:
                                raise ValueError(info1.get("error", "Primary solver ODE trajectory verification failed"))
                            if not ok2:
                                raise ValueError(info2.get("error", "Secondary solver ODE trajectory verification failed"))
                            if info1["state_vars"] != info2["state_vars"]:
                                raise ValueError(f"Primary/secondary solver ODE state_vars mismatch: {info1['state_vars']} vs {info2['state_vars']}")
                            import sympy as sp
                            for sv in info1["state_vars"]:
                                if sp.simplify(info1["rhs_exprs"][sv] - info2["rhs_exprs"][sv]) != 0:
                                    raise ValueError(f"Primary/secondary solver ODE RHS mismatch for state {sv!r}")
                                if abs(info1["init_state"][sv] - info2["init_state"][sv]) > 1e-6:
                                    raise ValueError(f"Primary/secondary solver initial state mismatch for {sv!r}")
                            for obs in rep["observables"]:
                                if sp.simplify(info1["obs_bindings"][obs] - info2["obs_bindings"][obs]) != 0:
                                    raise ValueError(f"Primary/secondary solver observable binding mismatch for {obs!r}")
                            diffs: Dict[str, float] = {}
                            for obs in rep["observables"]:
                                if obs not in o1 or obs not in o2:
                                    raise KeyError(f"Missing observable {obs!r} in solver output")
                                v1 = np.asarray(o1[obs], dtype=float)
                                v2 = np.asarray(o2[obs], dtype=float)
                                if norm_kind == "LINF":
                                    d = float(np.max(np.abs(v1 - v2)))
                                elif norm_kind == "INVARIANT_SPECTRUM_WASSERSTEIN":
                                    d = _wasserstein_1d(v1, v2)
                                else:
                                    d = float(np.linalg.norm(v1 - v2) / max(1.0, math.sqrt(v1.size)))
                                diffs[obs] = d
                                if not math.isfinite(d) or d > tol:
                                    err_codes.append(ERR_UNREPLICATED_NUMERICS)
                            checks[f"replication_diffs_scale_{sc_idx}"] = diffs
                            if sc_idx == 0:
                                checks["replication_diffs"] = diffs
                            rep_outputs_1.append(o1)
                            rep_outputs_2.append(o2)
                            rep_infos_1.append(info1)
                            rep_infos_2.append(info2)
                        except (json.JSONDecodeError, KeyError, IndexError, ValueError, TypeError) as exc:
                            err_codes.append(ERR_UNREPLICATED_NUMERICS)
                            checks["replication_parse_error"] = f"Malformed solver JSON/observable output: {exc}"
                            rep_ok = False
                            break
                    checks["replication_norm"] = norm_kind
                    checks["replication_tolerance"] = tol
                    if rep_ok and len(rep_outputs_1) == 2 and len(rep_outputs_2) == 2:
                        import sympy as sp
                        # V4-Governing `ode_rhs` and `observable_exprs`/`observable_vars` MUST stay invariant across
                        # `--ic-scale` runs (forbids baking `--ic-scale` into `observable_exprs`), AND the ODE trajectory
                        # initial state + state evolution THEMSELVES must genuinely shift!
                        binding_invariant = (
                            rep_infos_1[0]["state_vars"] == rep_infos_1[1]["state_vars"]
                            and all(
                                sp.simplify(rep_infos_1[0]["rhs_exprs"][sv] - rep_infos_1[1]["rhs_exprs"][sv]) == 0
                                for sv in rep_infos_1[0]["state_vars"]
                            )
                            and all(
                                sp.simplify(rep_infos_1[0]["obs_bindings"][obs] - rep_infos_1[1]["obs_bindings"][obs]) == 0
                                for obs in rep["observables"]
                            )
                        )
                        init_shifted = any(
                            abs(rep_infos_1[1]["init_state"][sv] - rep_infos_1[0]["init_state"][sv]) > max(1e-4, tol)
                            and abs(rep_infos_2[1]["init_state"][sv] - rep_infos_2[0]["init_state"][sv]) > max(1e-4, tol)
                            for sv in rep_infos_1[0]["state_vars"]
                        )
                        any_shift = False
                        obs_time_ic_ok = True
                        for obs in rep["observables"]:
                            b1 = np.asarray(rep_outputs_1[0][obs], dtype=float)
                            p1v = np.asarray(rep_outputs_1[1][obs], dtype=float)
                            b2 = np.asarray(rep_outputs_2[0][obs], dtype=float)
                            p2v = np.asarray(rep_outputs_2[1][obs], dtype=float)
                            sh1 = float(np.max(np.abs(p1v - b1))) if b1.size else 0.0
                            sh2 = float(np.max(np.abs(p2v - b2))) if b2.size else 0.0
                            if sh1 > max(1e-4, tol) and sh2 > max(1e-4, tol):
                                any_shift = True
                            # V7-If an observable expression explicitly mentions `t`, its IC-scale shift
                            # `obs(sc2, t_k) - obs(sc1, t_k)` MUST itself vary in time (kills `obs = y + (x - y - t) + sin(3*t)`
                            # where `y` is a constant initial value and `x - y - t` cancels identically!)
                            ob_expr = rep_infos_1[0]["obs_bindings"].get(obs)
                            if ob_expr is not None and any(str(s) == "t" for s in ob_expr.free_symbols) and b1.size == p1v.size and b1.size >= 2:
                                d_ic = p1v - b1
                                sc_d = max(1e-6, float(np.max(np.abs(b1))), float(np.max(np.abs(p1v))))
                                if (float(np.max(d_ic) - np.min(d_ic)) / sc_d) < 0.05:
                                    obs_time_ic_ok = False
                        # V7-On-trajectory RHS vector MUST also respond to `--ic-scale`!
                        rep_rhs_ic_shifted = False
                        if binding_invariant:
                            st0_r = rep_infos_1[0]["states"]
                            st1_r = rep_infos_1[1]["states"]
                            n_rc = min(len(st0_r), len(st1_r))
                            ts0_r = [float(pt["t"]) for pt in rep_outputs_1[0]["trajectory"][:n_rc]]
                            ts1_r = [float(pt["t"]) for pt in rep_outputs_1[1]["trajectory"][:n_rc]]
                            cmp_r = sorted({int(i * (n_rc - 1) / min(10, max(1, n_rc - 1))) for i in range(min(11, n_rc))})
                            sv_list = rep_infos_1[0]["state_vars"]
                            sm_r = {v: sp.Symbol(v, real=True) for v in sv_list}
                            sm_r["t"] = sp.Symbol("t", real=True)
                            for sv in sv_list:
                                rexp_r = rep_infos_1[0]["rhs_exprs"][sv]
                                rv0, rv1 = [], []
                                for ci_k in cmp_r:
                                    v0 = float(rexp_r.evalf(subs={**{sm_r[u]: st0_r[ci_k][u] for u in sv_list}, sm_r["t"]: ts0_r[ci_k]}))
                                    v1 = float(rexp_r.evalf(subs={**{sm_r[u]: st1_r[ci_k][u] for u in sv_list}, sm_r["t"]: ts1_r[ci_k]}))
                                    if math.isfinite(v0) and math.isfinite(v1):
                                        rv0.append(v0)
                                        rv1.append(v1)
                                if rv0:
                                    r_den = max(1e-6, max(abs(x) for x in rv0 + rv1))
                                    if max(abs(a - b) for a, b in zip(rv0, rv1)) / r_den >= 0.05:
                                        rep_rhs_ic_shifted = True
                                        break
                        rep_homog_bad = False
                        rep_homog_why = ""
                        if binding_invariant:
                            rep_homog_bad, rep_homog_why = _violates_linear_scaling_homogeneity(
                                rep_infos_1[0]["rhs_exprs"],
                                sm_r,
                                sv_list,
                                st0_r,
                                ts0_r,
                                st1_r,
                                ts1_r,
                                ic_scale_pert,
                            )
                        checks["replication_ode_and_observable_invariant_across_ic_scale"] = binding_invariant
                        checks["replication_ode_init_state_shifted"] = init_shifted
                        checks["replication_ode_rhs_ic_shifted"] = rep_rhs_ic_shifted
                        checks["replication_obs_time_ic_ok"] = obs_time_ic_ok
                        checks["replication_homogeneity_ok"] = not rep_homog_bad
                        if rep_homog_bad:
                            checks["replication_homogeneity_error"] = rep_homog_why
                        checks["replication_responsive_to_ic_scale"] = (
                            any_shift and binding_invariant and init_shifted and rep_rhs_ic_shifted and obs_time_ic_ok and (not rep_homog_bad)
                        )
                        if not (any_shift and binding_invariant and init_shifted and rep_rhs_ic_shifted and obs_time_ic_ok and (not rep_homog_bad)):
                            err_codes.append(ERR_UNREPLICATED_NUMERICS)
                            checks["replication_ic_error"] = (
                                "Replication solvers failed --ic-scale ODE trajectory responsiveness or mutated ode_rhs/observable_exprs across runs (spoof rejected)"
                            )

        if cal is not None:
            cal_sbx, cal_out = _run_internal_sandboxed(
                "_sbx_verify_physics_calibration",
                {"staged": str(staged.resolve()), "cal": cal},
                cwd=staged,
                cfg=cfg,
            )
            if last_sbx is None:
                last_sbx = cal_sbx
            if cal_sbx.escape_violations_detected:
                err_codes.append(ERR_SANDBOX_VIOLATION)
            elif not cal_out or not cal_out.get("ok"):
                err_codes.append(ERR_OVERFIT_OR_UNBLINDED_CALIBRATION)
                if cal_out and isinstance(cal_out.get("checks"), dict):
                    checks.update(cal_out["checks"])
            else:
                checks.update(cal_out.get("checks") or {})

        _decl_p_syms: Set[str] = set()
        _eq_only_syms_p: Set[str] = set()
        _eq_strs_p: List[str] = []
        for _q_it in (di.get("quantities") or []):
            if isinstance(_q_it, dict) and _q_it.get("symbol"):
                _decl_p_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(_q_it["symbol"])))
        for _eq_it in (di.get("equations") or []):
            if isinstance(_eq_it, dict) and _eq_it.get("ast_or_expr"):
                _es_p = str(_eq_it["ast_or_expr"]).strip()
                _eq_strs_p.append(_es_p)
                _eq_only_syms_p.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _es_p))
                _decl_p_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _es_p))

        if isinstance(formalization, dict):
            _f_stmt_p = str(formalization.get("statement_representation") or "").strip()
            _f_sha_p = formalization.get("statement_canonical_sha256")
            if _f_stmt_p and _f_sha_p is not None:
                _c_stmt_p = _f_stmt_p[len("PP_ALL:"):].strip() if _f_stmt_p.startswith("PP_ALL:") else _f_stmt_p
                if str(_f_sha_p).strip() != sha256_text(_c_stmt_p):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks["formalization_binding_error"] = "Formalization statement_canonical_sha256 mismatch"
            if _f_stmt_p and "formalization_binding_error" not in checks:
                _p_builtins = {"sin", "cos", "tan", "exp", "log", "sqrt", "pi", "abs", "Rational"}
                _m_peq = re.search(r"(?:EQUATION|INVARIANT|FORMULA)\s*:\s*([^\n;]+)", _f_stmt_p, re.IGNORECASE)
                if _m_peq:
                    _raw_peq = _m_peq.group(1).strip()
                    _ps = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _raw_peq)) - _p_builtins
                    _target_pool = _eq_only_syms_p if _eq_only_syms_p else _decl_p_syms
                    if _ps and _target_pool and not (_ps <= _target_pool):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["formalization_binding_error"] = (
                            f"Pinned Formalization symbols {sorted(_ps - _target_pool)} missing from declared physics equations"
                        )
                    elif _eq_strs_p and re.search(r"(==|>=|<=|>|<|=)", _raw_peq):
                        def _split_rel_p(raw_rel: str) -> Optional[Tuple[str, str, str]]:
                            norm_r = re.sub(r"(?<![=!<>])=(?!=)", "==", raw_rel.replace("^", "**")).strip()
                            for op_s in ("==", ">=", "<=", ">", "<"):
                                if op_s in norm_r:
                                    parts = norm_r.split(op_s, 1)
                                    if len(parts) == 2 and parts[0].strip() and parts[1].strip():
                                        return parts[0].strip(), op_s, parts[1].strip()
                            return None

                        _pr_p = _split_rel_p(_raw_peq)
                        if _pr_p is None:
                            err_codes.append(ERR_TARGET_MISMATCH)
                            checks["formalization_binding_error"] = f"Pinned Formalization relation `{_raw_peq}` could not be parsed cleanly"
                        else:
                            try:
                                import ast as _ast_peq
                                import sympy as _sp_peq
                                from engines._symbolic.physics_sym import _parse_physics_sympy_ast as _parse_p_ast
                                _sym_env_p = {nm: _sp_peq.Symbol(nm, real=True) for nm in (_ps | _eq_only_syms_p | _decl_p_syms)}
                                _pl_p = _parse_p_ast(_ast_peq.parse(_pr_p[0], mode="eval").body, _sym_env_p)
                                _pr_e = _parse_p_ast(_ast_peq.parse(_pr_p[2], mode="eval").body, _sym_env_p)
                                if _pr_p[1] == "<=":
                                    _pop_p, _pd_p = ">=", _pr_e - _pl_p
                                elif _pr_p[1] == "<":
                                    _pop_p, _pd_p = ">", _pr_e - _pl_p
                                else:
                                    _pop_p, _pd_p = _pr_p[1], _pl_p - _pr_e
                                _p_eq_ok = False
                                for _ce_p in _eq_strs_p:
                                    _cr_p = _split_rel_p(_ce_p)
                                    if _cr_p is None:
                                        continue
                                    try:
                                        _cl_p = _parse_p_ast(_ast_peq.parse(_cr_p[0], mode="eval").body, _sym_env_p)
                                        _cr_e = _parse_p_ast(_ast_peq.parse(_cr_p[2], mode="eval").body, _sym_env_p)
                                        if _cr_p[1] == "<=":
                                            _cop_p, _cd_p = ">=", _cr_e - _cl_p
                                        elif _cr_p[1] == "<":
                                            _cop_p, _cd_p = ">", _cr_e - _cl_p
                                        else:
                                            _cop_p, _cd_p = _cr_p[1], _cl_p - _cr_e
                                        if _pop_p == "==":
                                            if _cop_p == "==" and (_sp_peq.simplify(_pd_p - _cd_p) == 0 or _sp_peq.simplify(_pd_p + _cd_p) == 0):
                                                _p_eq_ok = True
                                                break
                                        elif _pop_p == ">=":
                                            if _cop_p in (">=", ">") and _sp_peq.simplify(_pd_p - _cd_p) == 0:
                                                _p_eq_ok = True
                                                break
                                        elif _pop_p == ">":
                                            if _cop_p == ">" and _sp_peq.simplify(_pd_p - _cd_p) == 0:
                                                _p_eq_ok = True
                                                break
                                    except Exception:
                                        continue
                                if not _p_eq_ok:
                                    err_codes.append(ERR_TARGET_MISMATCH)
                                    checks["formalization_binding_error"] = (
                                        f"Pinned Formalization relation `{_raw_peq}` does not symbolically match any declared relation"
                                    )
                            except Exception as _exc_peq:
                                err_codes.append(ERR_TARGET_MISMATCH)
                                checks["formalization_binding_error"] = (
                                    f"Pinned Formalization relation `{_raw_peq}` could not be symbolically parsed/matched: {_exc_peq}"
                                )
                elif _decl_p_syms:
                    _di_all_words = {
                        w.lower()
                        for w in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", json.dumps(di, default=str))
                        if len(w) >= 2
                    }
                    _st_toks = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _f_stmt_p))
                    _stop_pn = {
                        "the", "and", "for", "with", "from", "into", "that", "this", "prove",
                        "show", "verify", "compute", "find", "under", "over", "using", "model",
                        "system", "equation", "physics", "numerical", "simulation",
                    }
                    if not (_st_toks & _decl_p_syms) and not (({w.lower() for w in _st_toks} - _stop_pn) & _di_all_words):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["formalization_binding_error"] = (
                            "Formalization shares zero physical quantities, equations, or domain anchors with artifact"
                        )

        # Unconditionally bind executed MMS/compiled/replication solver `ode_rhs` variables & expressions
        # to declared physics quantities/equations (even when `formalization` is None or empty!).
        if "formalization_binding_error" not in checks and _decl_p_syms:
            _exec_ode_syms: Set[str] = set()
            _exec_ode_dicts: List[Dict[str, str]] = []
            def _collect_ode_syms(obj_c: Any) -> None:
                if isinstance(obj_c, dict):
                    for k_s in ("state_vars", "ode_state_vars"):
                        if isinstance(obj_c.get(k_s), list):
                            _exec_ode_syms.update(str(v) for v in obj_c[k_s] if str(v))
                    for k_r in ("rhs_exprs", "ode_rhs_exprs", "ode_rhs"):
                        if isinstance(obj_c.get(k_r), dict) and obj_c[k_r]:
                            _exec_ode_dicts.append({str(rk): str(rv) for rk, rv in obj_c[k_r].items()})
                            for rk, rv in obj_c[k_r].items():
                                _exec_ode_syms.add(str(rk))
                                _exec_ode_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(rv)))
                    for v_sub in obj_c.values():
                        if isinstance(v_sub, (dict, list)):
                            _collect_ode_syms(v_sub)
                elif isinstance(obj_c, list):
                    for it_sub in obj_c:
                        if isinstance(it_sub, (dict, list)):
                            _collect_ode_syms(it_sub)
            _collect_ode_syms(checks)
            _exec_ode_syms -= {"t", "sin", "cos", "tan", "exp", "log", "sqrt", "pi", "abs", "Rational"}
            if _exec_ode_syms and not (_exec_ode_syms <= _decl_p_syms):
                err_codes.append(ERR_TARGET_MISMATCH)
                checks["formalization_binding_error"] = (
                    f"Executed solver ode_rhs references undeclared variables {sorted(_exec_ode_syms - _decl_p_syms)} not in physics quantities/equations {sorted(_decl_p_syms)}"
                )
            elif _exec_ode_dicts:
                # Also bind executed `ode_rhs` symbolically against any pinned ODE equations in `di["equations"]` / `expected_ode_rhs`!
                _pinned_ode_num: Dict[str, str] = {}
                if isinstance(di.get("expected_ode_rhs"), dict):
                    _pinned_ode_num.update({str(k): str(v) for k, v in di["expected_ode_rhs"].items()})
                for _eq_o in (di.get("equations") or []):
                    _eq_os = str((_eq_o or {}).get("ast_or_expr") or "").strip()
                    _m_oe = re.match(r"^(?:d([A-Za-z_][A-Za-z0-9_]*)_dt|dot_([A-Za-z_][A-Za-z0-9_]*))\s*==\s*(.+)$", _eq_os)
                    if _m_oe:
                        _vl = _m_oe.group(1) or _m_oe.group(2)
                        _pinned_ode_num.setdefault(_vl, _m_oe.group(3).strip())
                if _pinned_ode_num:
                    try:
                        import ast as _ast_on
                        import sympy as _sp_on
                        from engines._symbolic.physics_sym import _parse_physics_sympy_ast as _parse_on_ast
                        for _od_d in _exec_ode_dicts:
                            _miss_ov = sorted(set(_pinned_ode_num.keys()) - set(_od_d.keys()))
                            if _miss_ov:
                                err_codes.append(ERR_TARGET_MISMATCH)
                                checks["formalization_binding_error"] = f"Executed solver ode_rhs missing pinned ODE state variable(s) {_miss_ov}"
                                break
                            _env_on = {nm: _sp_on.Symbol(nm, real=True) for nm in (_decl_p_syms | _exec_ode_syms | {"t"})}
                            _st_on = {_env_on[v] for v in _od_d.keys() if v in _env_on}
                            _q_guards_on = {
                                str(q_it["symbol"]): str(q_it.get("domain_guard") or "")
                                for q_it in (di.get("quantities") or [])
                                if isinstance(q_it, dict) and q_it.get("symbol")
                            }
                            _parsed_pairs_on: List[Tuple[str, Any, Any, str]] = []
                            _all_ep_on: Set[Any] = set()
                            _dep_err_on = False
                            for _pv, _prhs in _pinned_ode_num.items():
                                _psym = _parse_on_ast(_ast_on.parse(_prhs.strip(), mode="eval").body, _env_on)
                                _rsym = _parse_on_ast(_ast_on.parse(_od_d[_pv].strip(), mode="eval").body, _env_on)
                                if (_psym.free_symbols & _st_on) != (_rsym.free_symbols & _st_on):
                                    err_codes.append(ERR_TARGET_MISMATCH)
                                    checks["formalization_binding_error"] = (
                                        f"Executed solver ode_rhs[{_pv!r}]={_od_d[_pv]!r} state dependencies contradict pinned ODE {_prhs!r}"
                                    )
                                    _dep_err_on = True
                                    break
                                _all_ep_on |= (_psym.free_symbols - (_st_on | {_env_on["t"]}))
                                _parsed_pairs_on.append((_pv, _psym, _rsym, _prhs))
                            if _dep_err_on:
                                break
                            if not _all_ep_on:
                                for _pv, _psym, _rsym, _prhs in _parsed_pairs_on:
                                    if _sp_on.simplify(_psym - _rsym) != 0:
                                        err_codes.append(ERR_TARGET_MISMATCH)
                                        checks["formalization_binding_error"] = (
                                            f"Executed solver ode_rhs[{_pv!r}]={_od_d[_pv]!r} contradicts pinned ODE {_prhs!r}"
                                        )
                                        break
                            else:
                                # Joint symbolic parameter solve across ALL coupled ODE equations simultaneously!
                                _st_list_on = sorted(_st_on | {_env_on["t"]}, key=str)
                                _param_list_on = sorted(_all_ep_on, key=str)
                                _primes_on = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
                                _n_pts_on = max(6, 2 * len(_param_list_on) + 2)
                                _eqs_joint_on = []
                                for _pv, _psym, _rsym, _prhs in _parsed_pairs_on:
                                    for _pidx in range(_n_pts_on):
                                        _pt_on = {
                                            _s: _sp_on.Rational(
                                                ((_pidx + 1) * _primes_on[_j % len(_primes_on)] + (_pidx * _pidx) * (_j + 1) + 3),
                                                5 + (_j % 3) * 2,
                                            )
                                            for _j, _s in enumerate(_st_list_on)
                                        }
                                        _eqs_joint_on.append(_sp_on.simplify(_psym.subs(_pt_on) - _rsym.subs(_pt_on)))
                                _sols_on = _sp_on.solve(_eqs_joint_on, _param_list_on, dict=True)
                                _joint_ok_on = False
                                for _sol_d in (_sols_on or []):
                                    _free_p = set(_param_list_on) - set(_sol_d.keys())
                                    _base_sub = {fp: _sp_on.Integer(1) for fp in _free_p}
                                    _full_sub = {
                                        _prm: _sp_on.simplify(_sol_d.get(_prm, _prm).subs(_base_sub))
                                        for _prm in _param_list_on
                                    }
                                    if any(_sp_on.simplify(_psym.subs(_full_sub) - _rsym) != 0 for _, _psym, _rsym, _ in _parsed_pairs_on):
                                        continue
                                    _sign_ok_on = True
                                    for _prm in _param_list_on:
                                        _val = _full_sub[_prm]
                                        if not _val.is_real:
                                            _sign_ok_on = False
                                            break
                                        _g_txt = _q_guards_on.get(str(_prm), "")
                                        _allow_neg = ("<" in _g_txt) and not (">" in _g_txt or ">=" in _g_txt)
                                        if not _allow_neg and bool(_val <= 0):
                                            _sign_ok_on = False
                                            break
                                    if _sign_ok_on:
                                        _joint_ok_on = True
                                        break
                                if not _joint_ok_on:
                                    err_codes.append(ERR_TARGET_MISMATCH)
                                    checks["formalization_binding_error"] = (
                                        f"Executed solver ode_rhs {_od_d!r} is algebraically incompatible with pinned parametric ODE {_pinned_ode_num!r}"
                                    )
                                    break
                            if "formalization_binding_error" in checks:
                                break
                    except Exception as _exc_on:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["formalization_binding_error"] = f"Failed to symbolically bind executed solver ode_rhs: {_exc_on}"

        err_codes = unique_error_codes(err_codes)
        status = "SANDBOX_VIOLATION" if ERR_SANDBOX_VIOLATION in err_codes else ("REJECTED" if err_codes else "VERIFIED")
        if err_codes:
            ceiling = "REJECTED"
        if last_sbx is None:
            if not err_codes:
                # 2: Run real sandboxed calibration/manifest verifier (zero dummy `print('{}')` no-op!)
                last_sbx, _ = _run_internal_sandboxed(
                    "_sbx_verify_physics_calibration",
                    {"staged": str(staged.resolve()), "cal": cal},
                    cwd=staged,
                    cfg=cfg,
                )
            else:
                last_sbx = make_static_reject_sandbox_result(cfg, reason="; ".join(err_codes))

        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine=engine_name, engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=last_sbx,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes, machine_checks=checks,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)


def verify_compiled_physics_solver_protocol(
    *,
    binary_or_cmd: Sequence[str],
    cwd: Path,
    rel_binary_path: Optional[str] = None,
    sandbox_config: Optional[SandboxConfig] = None,
    grids: Tuple[int, int, int] = (32, 64, 128),
    min_convergence_order: float = 1.0,
    prefer_oci: bool = True,
) -> Dict[str, Any]:
    """Language-agnostic compiled physics solver verifier (C, C++, Rust, Fortran).

    Runs the solver inside the Plumb sandbox (OCI container for Linux ELF binaries when available,
    strict zero-network OS sandbox otherwise) across:
    1. 3-grid refinement (`OPENCLOSE_GRIDS=N`) + an unannounced perturbed intermediate grid `N_pert`,
       requiring **strictly non-zero, monotonically decreasing truncation differences** `0 < d23 < d12`
       with empirical Richardson order `p = log2(|u_2 - u_1| / |u_3 - u_2|) >= min_convergence_order`
       (never accepting grid-insensitive `0 == 0` constant/echo spoofs!).
    2. Two independent cryptographically randomized initial-condition scales (`ic_s1`, `ic_s2`),
       defeating hardcoded `OPENCLOSE_IC_SCALE` constant/echo spoofs.
    """
    cfg = sandbox_config or SandboxConfig(cpu_limit_sec=20, memory_limit_mb=512, wall_timeout_sec=30, prefer_oci=prefer_oci)
    cmd_list = list(binary_or_cmd)
    if len(cmd_list) == 1:
        _bp = Path(cmd_list[0])
        if _bp.is_file() and _bp.read_bytes()[:2] == b"#!":
            return {
                "ok": False,
                "error": "Interpreted `#!` script rejected by compiled solver protocol (must be compiled ELF/Mach-O or verified `.py`)",
            }
    use_oci_bin = False
    if prefer_oci and rel_binary_path and len(cmd_list) == 1:
        _bp_oci = Path(cmd_list[0])
        if _bp_oci.is_file() and _bp_oci.read_bytes()[:4] == b"\x7fELF" and oci_runtime_status(cfg.oci_image)[0]:
            use_oci_bin = True

    def _run_one(n_grid: int, ic_scale: float) -> Tuple[bool, Optional[float], Optional[Dict[str, Any]], str]:
        env_d = {"OPENCLOSE_GRIDS": str(n_grid), "OPENCLOSE_IC_SCALE": f"{ic_scale:.6f}"}
        cmd_run = [f"/work/{rel_binary_path}", "--grid-n", str(n_grid), "--ic-scale", f"{ic_scale:.6f}"] if (use_oci_bin and rel_binary_path) else [*cmd_list, "--grid-n", str(n_grid), "--ic-scale", f"{ic_scale:.6f}"]
        if use_oci_bin and rel_binary_path:
            res = run_in_oci_container(
                cmd_run,
                ro_work_dir=cwd,
                config=cfg,
                extra_env=env_d,
            )
        else:
            res = run_sandboxed(
                cmd_run,
                cwd=cwd,
                config=cfg,
                extra_env=env_d,
            )
        if res.timed_out or res.exit_code != 0 or res.escape_violations_detected:
            return False, None, None, f"exit={res.exit_code} timeout={res.timed_out} escapes={res.escape_violations_detected}"
        lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        if not lines:
            return False, None, None, "empty stdout"
        try:
            obj = json.loads(lines[-1])
            if not isinstance(obj, dict) or "observable" not in obj:
                return False, None, None, "compiled solver must emit JSON object containing `observable`, `ode_rhs`, and `trajectory`"
            val = float(obj["observable"])
            if not math.isfinite(val):
                return False, None, None, "non-finite observable"
            if not isinstance(obj.get("ode_rhs"), dict) or not obj.get("ode_rhs"):
                return False, None, None, "compiled solver must emit non-empty `ode_rhs` differential equation specification"
            min_pts = min(int(n_grid), 512) if int(n_grid) >= 8 else max(3, int(n_grid))
            if not isinstance(obj.get("trajectory"), list) or len(obj["trajectory"]) < min_pts:
                return False, None, None, f"compiled solver must emit >= {min_pts} time-stepped `trajectory` points at N={n_grid} satisfying `ode_rhs` residuals"
            ok_tr, info_tr = _verify_solver_ode_trajectory(obj, observables=[], solver_label=f"compiled_N{n_grid}")
            if not ok_tr:
                return False, None, None, f"ODE trajectory residual check failed at N={n_grid}: {info_tr.get('error', 'invalid trajectory')}"
            # Bind scalar `observable` to the verified ODE trajectory (preventing closed-form decoy observables)
            states_tr = info_tr.get("states") or []
            svars_tr = list(info_tr.get("state_vars") or [])
            if not states_tr or not svars_tr:
                return False, None, None, "empty verified ODE trajectory states"
            obs_bound_ok = False
            matched_traj_obs: Optional[float] = None
            obs_expr_str = obj.get("observable_expr")
            obs_var_str = obj.get("observable_var")
            if isinstance(obs_expr_str, str) and obs_expr_str.strip():
                try:
                    import ast as _ast_p
                    import sympy as _sp_p
                    from engines._symbolic.physics_sym import _parse_physics_sympy_ast as _parse_p_ast
                    _smap = {sv: _sp_p.Symbol(sv) for sv in svars_tr}
                    _smap["t"] = _sp_p.Symbol("t")
                    _oexpr = _parse_p_ast(_ast_p.parse(obs_expr_str.strip(), mode="eval").body, _smap)
                    if not (_oexpr.free_symbols & {_smap[sv] for sv in svars_tr}):
                        return False, None, None, "compiled solver observable_expr does not depend on any ode_rhs state variable"
                    _last_st = states_tr[-1]
                    _t_last = float(obj["trajectory"][-1].get("t", 0.0)) if isinstance(obj["trajectory"][-1], dict) else 0.0
                    _ev_last = float(_oexpr.evalf(subs={**{_smap[sv]: _last_st[sv] for sv in svars_tr}, _smap["t"]: _t_last}))
                    if math.isfinite(_ev_last) and abs(val - _ev_last) <= 1e-4 * max(1.0, abs(_ev_last)):
                        obs_bound_ok = True
                        matched_traj_obs = _ev_last
                except Exception as _exc_oe:
                    return False, None, None, f"compiled solver invalid observable_expr: {_exc_oe}"
            elif isinstance(obs_var_str, str) and obs_var_str.strip() in svars_tr:
                _last_v = float(states_tr[-1][obs_var_str.strip()])
                if abs(val - _last_v) <= 1e-4 * max(1.0, abs(_last_v)):
                    obs_bound_ok = True
                    matched_traj_obs = _last_v
            else:
                # Implicit check: observable must match a state variable at final/max/norm of the verified trajectory
                best_gap = float("inf")
                for _sv in svars_tr:
                    _col = [float(st[_sv]) for st in states_tr]
                    _cands = (_col[-1], max(_col), min(_col), sum(_col) / len(_col), max(abs(x) for x in _col))
                    for _c in _cands:
                        _g = abs(val - _c)
                        if _g <= 1e-4 * max(1.0, abs(_c)) and _g < best_gap:
                            obs_bound_ok = True
                            matched_traj_obs = _c
                            best_gap = _g
                if not obs_bound_ok and len(svars_tr) >= 2:
                    _en_last = 0.5 * sum(float(states_tr[-1][_sv]) ** 2 for _sv in svars_tr)
                    _l2_last = math.sqrt(sum(float(states_tr[-1][_sv]) ** 2 for _sv in svars_tr))
                    for _c in (_en_last, _l2_last):
                        _g = abs(val - _c)
                        if _g <= 1e-4 * max(1.0, abs(_c)) and _g < best_gap:
                            obs_bound_ok = True
                            matched_traj_obs = _c
                            best_gap = _g
            if not obs_bound_ok or matched_traj_obs is None:
                return False, None, None, "compiled solver `observable` is decoupled from verified ODE `trajectory` states (declare `observable_var` or `observable_expr` matching final state)"
            info_tr["matched_traj_obs"] = float(matched_traj_obs)
            info_tr["obs_traj_gap"] = abs(val - float(matched_traj_obs))
            info_tr["n_traj_pts"] = len(obj["trajectory"])
            info_tr["t_start"] = float(obj["trajectory"][0].get("t", 0.0)) if isinstance(obj["trajectory"][0], dict) else 0.0
            info_tr["t_end"] = float(obj["trajectory"][-1].get("t", 0.0)) if isinstance(obj["trajectory"][-1], dict) else 0.0
            info_tr["init_state_vec"] = [float(states_tr[0].get(sv, 0.0)) for sv in svars_tr]
            return True, val, info_tr, ""
        except Exception as exc:
            return False, None, None, f"invalid JSON observable/trajectory: {exc}"

    vals: List[float] = []
    traj_infos: List[Dict[str, Any]] = []
    for ng in grids:
        ok, v, tr_info, err = _run_one(int(ng), 1.0)
        if not ok or v is None or tr_info is None:
            return {"ok": False, "error": f"Grid N={ng} failed: {err}"}
        vals.append(v)
        traj_infos.append(tr_info)

    grid_ints = {int(g) for g in grids}
    n_pert = int(round(0.5 * (int(grids[0]) + int(grids[1]))))
    if n_pert in grid_ints or n_pert <= int(grids[0]):
        n_pert = int(round(0.5 * (int(grids[1]) + int(grids[2]))))
    if n_pert in grid_ints or n_pert <= int(grids[0]):
        n_pert = int(grids[-1]) + max(2, int(round(0.35 * max(2, int(grids[-1])))))
    ok_pg, v_pert_grid, tr_pert, err_pg = _run_one(n_pert, 1.0)
    if not ok_pg or v_pert_grid is None or tr_pert is None:
        return {"ok": False, "error": f"Perturbed grid N={n_pert} failed: {err_pg}"}

    sys_rng = random.SystemRandom()
    ic_s1 = round(sys_rng.uniform(1.41, 1.93), 4)
    ic_s2 = round(sys_rng.uniform(2.11, 2.89), 4)
    ok_sc1, v_sc1, tr_sc1, err_sc1 = _run_one(int(grids[1]), ic_s1)
    ok_sc2, v_sc2, tr_sc2, err_sc2 = _run_one(int(grids[1]), ic_s2)
    if not ok_sc1 or v_sc1 is None or tr_sc1 is None or not ok_sc2 or v_sc2 is None or tr_sc2 is None:
        return {"ok": False, "error": f"IC-scaling probes failed: {err_sc1 or err_sc2}"}

    # Verify `ode_rhs` remains invariant across grids and IC-scale probes (using actual `rhs_exprs` key!)
    def _canon_rhs(ti: Dict[str, Any]) -> Tuple[Tuple[str, str], ...]:
        re_map = ti.get("rhs_exprs") or {}
        return tuple(sorted((str(k), re.sub(r"\s+", "", str(v))) for k, v in re_map.items()))

    ref_rhs = _canon_rhs(traj_infos[0])
    if not ref_rhs or any(_canon_rhs(ti) != ref_rhs for ti in [*traj_infos[1:], tr_pert, tr_sc1, tr_sc2]):
        return {"ok": False, "error": "Compiled solver mutated `ode_rhs` across grid or IC-scale challenges"}

    # Verify `states[0]` (initial condition) and time domain `[t_0, t_end]` remain invariant across grids
    # AND trajectory point counts scale with grid resolution N (defeating zero-integrator closed-form binaries!)
    init_0 = list(traj_infos[0].get("init_state_vec") or [])
    t0_0 = float(traj_infos[0].get("t_start", 0.0))
    tend_0 = float(traj_infos[0].get("t_end", 0.0))
    init_scale = max(1.0, max((abs(x) for x in init_0), default=1.0))
    for _gi, _ti_g in enumerate((*traj_infos[1:], tr_pert)):
        _init_g = list(_ti_g.get("init_state_vec") or [])
        if len(_init_g) != len(init_0) or max((abs(a - b) for a, b in zip(_init_g, init_0)), default=0.0) > 1e-10 * init_scale:
            return {"ok": False, "error": "Compiled solver mutated initial condition states[0] across grid resolutions (closed-form grid spoof rejected)"}
        if abs(float(_ti_g.get("t_start", 0.0)) - t0_0) > 1e-9 or abs(float(_ti_g.get("t_end", 0.0)) - tend_0) > 1e-9 * max(1.0, abs(tend_0)):
            return {"ok": False, "error": "Compiled solver mutated integration time interval [t_0, t_end] across grid resolutions"}
    if not (int(traj_infos[0].get("n_traj_pts", 0)) < int(traj_infos[1].get("n_traj_pts", 0)) < int(traj_infos[2].get("n_traj_pts", 0))):
        if int(grids[2]) <= 512:
            return {"ok": False, "error": "Compiled solver trajectory point count did not increase across grid refinements"}

    # Verify trajectory states genuinely respond to IC scaling probes (not a static dummy trajectory!)
    def _state_vec(ti: Dict[str, Any]) -> List[float]:
        sts = ti.get("states") or []
        svs = list(ti.get("state_vars") or [])
        if not sts or not svs:
            return []
        return [float(sts[-1].get(sv, 0.0)) for sv in svs]

    v_ref_st, v_sc1_st, v_sc2_st = _state_vec(traj_infos[1]), _state_vec(tr_sc1), _state_vec(tr_sc2)
    def _vec_diff(a: List[float], b: List[float]) -> float:
        return max((abs(x - y) for x, y in zip(a, b)), default=0.0)
    if (
        not v_ref_st
        or _vec_diff(v_sc1_st, v_ref_st) <= 1e-8
        or _vec_diff(v_sc2_st, v_ref_st) <= 1e-8
        or _vec_diff(v_sc2_st, v_sc1_st) <= 1e-8
    ):
        return {"ok": False, "error": "Compiled solver trajectory did not respond to IC-scale perturbations (static decoy trajectory rejected)"}

    scale_ref = max(1.0, abs(vals[1]))
    ic_responsive = (
        abs(v_sc1 - vals[1]) > 1e-8 * scale_ref
        and abs(v_sc2 - v_sc1) > 1e-8 * scale_ref
        and abs(v_sc2 - vals[1]) > 1e-8 * scale_ref
    )
    d12 = abs(vals[1] - vals[0])
    d23 = abs(vals[2] - vals[1])
    # Defeat grid-independent analytic trajectory spoofs with tiny `1e-5/N^2` observable fudge:
    # 1. The verified ODE trajectory states themselves MUST vary with grid resolution `N`!
    # 2. The gap `|observable - traj_obs|` MUST be strictly smaller than the claimed grid refinement delta `d23`!
    v_g0_st, v_g1_st, v_g2_st = _state_vec(traj_infos[0]), _state_vec(traj_infos[1]), _state_vec(traj_infos[2])
    traj_grid_responsive = (
        _vec_diff(v_g1_st, v_g0_st) > 1e-13 * scale_ref
        and _vec_diff(v_g2_st, v_g1_st) > 1e-15 * scale_ref
    )
    obs_traj_coupled = all(
        float(ti.get("obs_traj_gap", float("inf"))) <= max(1e-12 * scale_ref, 0.1 * d23)
        for ti in (*traj_infos, tr_pert)
    )
    pert_distinct = all(abs(v_pert_grid - vg) > 1e-14 * scale_ref for vg in vals)
    if int(grids[0]) < n_pert < int(grids[1]):
        pert_distinct = pert_distinct and (min(vals[0], vals[1]) < v_pert_grid < max(vals[0], vals[1]))
    elif int(grids[1]) < n_pert < int(grids[2]):
        pert_distinct = pert_distinct and (min(vals[1], vals[2]) < v_pert_grid < max(vals[1], vals[2]))
    elif n_pert > int(grids[2]):
        pert_distinct = pert_distinct and (abs(v_pert_grid - vals[2]) < d23)
    grid_responsive = (
        d12 > 1e-13 * scale_ref
        and d23 > 1e-15 * scale_ref
        and pert_distinct
        and traj_grid_responsive
        and obs_traj_coupled
    )
    r12 = float(grids[1]) / max(1.0, float(grids[0]))
    r23 = float(grids[2]) / max(1.0, float(grids[1]))
    if not grid_responsive or d23 >= d12 or r12 <= 1.25 or r23 <= 1.25:
        order = 0.0
        converged = False
    else:
        # Exact non-uniform Richardson order solving d12/d23 == (r12^p - 1) / (1 - r23^(-p)) via monotone bisection!
        target_ratio = d12 / max(1e-30, d23)
        if abs(r12 - r23) <= 1e-6 * max(r12, r23):
            order = math.log(target_ratio) / math.log(r12)
        else:
            def _rich_fn(p_v: float) -> float:
                return (r12 ** p_v - 1.0) / max(1e-30, 1.0 - r23 ** (-p_v))
            lo_p, hi_p = 1e-4, 20.0
            if target_ratio <= _rich_fn(lo_p):
                order = 0.0
            elif target_ratio >= _rich_fn(hi_p):
                order = hi_p
            else:
                for _ in range(50):
                    mid_p = 0.5 * (lo_p + hi_p)
                    if _rich_fn(mid_p) < target_ratio:
                        lo_p = mid_p
                    else:
                        hi_p = mid_p
                order = 0.5 * (lo_p + hi_p)
        converged = (d23 < d12) and (order >= float(min_convergence_order)) and (order <= 12.0)

    return {
        "ok": bool(converged and ic_responsive and grid_responsive),
        "grids": list(grids),
        "perturbed_grid": n_pert,
        "observables": vals,
        "perturbed_grid_observable": v_pert_grid,
        "ic_probe_scales": [ic_s1, ic_s2],
        "ic_probe_observables": [v_sc1, v_sc2],
        "ic_responsive": ic_responsive,
        "grid_responsive": grid_responsive,
        "richardson_order": round(order, 4),
        "converged": converged,
        "ode_state_vars": list(traj_infos[0].get("state_vars") or []),
        "ode_rhs_exprs": {str(rk): str(rv) for rk, rv in (traj_infos[0].get("rhs_exprs") or {}).items()},
    }


# ===========================================================================
# 3. Chemistry Format-Validating Manifest & Assay Verifier (XYZ / CIF / JCAMP-DX)
# ===========================================================================

