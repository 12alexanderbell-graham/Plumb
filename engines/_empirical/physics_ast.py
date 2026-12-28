"""AST and ODE trajectory structure analyzers for Plumb's physics verifier.

Inspects numerical physics solver scripts to verify genuine time/grid integration structure,
detect zero-cancellation or scaling shortcuts, and validate manufactured-solution trajectories.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)
from .intervals import verify_interval_enclosure

def _has_zero_on_traj_dynamic_cancellation(
    expr: Any,
    sym_map: Dict[str, Any],
    state_vars: Sequence[str],
    dynamic_states: Set[str],
    states: Sequence[Dict[str, float]],
    ts: Sequence[float],
    sample_indices: Sequence[int],
    *,
    is_autonomous_observable: bool = False,
) -> Tuple[bool, str]:
    """Detect zero-on-trajectory algebraic state-cancellation & constant-on-trajectory dynamic factors
    such as `y*cos(t) + (x - y*sin(t) - y)`, `y*cos(t) + sin(x - y*sin(t) - y)`, or
    `y*cos(t) * exp(x - y*sin(t) - y)` where an IC-scaled dummy constant state `y` (`y'=0`) and explicit `t`
    cancel dynamic state `x` identically along the trajectory (closes Pass v8 H3!)."""
    import itertools
    import sympy as sp

    dyn_syms = {sym_map[v] for v in dynamic_states if v in sym_map}
    if not dyn_syms or not (expr.free_symbols & dyn_syms):
        return False, ""
    has_t_or_const = (sym_map["t"] in expr.free_symbols) or any(
        sym_map[v] in expr.free_symbols for v in state_vars if v not in dynamic_states
    )
    if not has_t_or_const:
        return False, ""

    def _eval_vec(e: Any) -> Optional[List[float]]:
        vals: List[float] = []
        for idx_s in sample_indices:
            subs = {**{sym_map[u]: states[idx_s][u] for u in state_vars}, sym_map["t"]: ts[idx_s]}
            try:
                fv = float(e.evalf(subs=subs))
            except Exception:
                return None
            if not math.isfinite(fv):
                return None
            vals.append(fv)
        return vals

    expr_vec = _eval_vec(expr)
    if not expr_vec:
        return False, ""
    expr_scale = max(1e-6, max(abs(x) for x in expr_vec))
    mid_idx = len(states) // 2
    mid_base = {**{sym_map[u]: states[mid_idx][u] for u in state_vars}, sym_map["t"]: ts[mid_idx]}
    spans = {v: max(s[v] for s in states) - min(s[v] for s in states) for v in dynamic_states}

    def _off_traj_sensitive(e: Any, *, ref_scale: Optional[float] = None) -> bool:
        use_scale = expr_scale if ref_scale is None else max(1e-6, ref_scale)
        for dv in dynamic_states:
            if sym_map[dv] not in e.free_symbols:
                continue
            sp_v = spans.get(dv, 0.0)
            if sp_v <= 1e-6:
                continue
            subs_p = dict(mid_base)
            subs_p[sym_map[dv]] = mid_base[sym_map[dv]] + 0.5 * sp_v
            subs_m = dict(mid_base)
            subs_m[sym_map[dv]] = mid_base[sym_map[dv]] - 0.5 * sp_v
            try:
                vp = float(e.evalf(subs=subs_p))
                vm = float(e.evalf(subs=subs_m))
                v0 = float(e.evalf(subs=mid_base))
            except Exception:
                continue
            if math.isfinite(vp) and math.isfinite(vm) and math.isfinite(v0):
                if max(abs(vp - v0), abs(vm - v0)) > 1e-3 * max(1.0, use_scale):
                    return True
        return False

    # Check both unexpanded and expanded forms AND recursive Add/Mul subexpressions (e.g., inside `cos(t + x - y*sin(t) - y)`!)
    # Closes Pass v8 H3 AND Pass v9 H2 (composition-wrapped zero residuals)!
    def _check_single_expr(target_e: Any, *, sub_label: str = "", allow_full_sum: bool = True) -> Tuple[bool, str]:
        t_vec = _eval_vec(target_e)
        if not t_vec:
            return False, ""
        t_scale = max(1e-6, max(abs(x) for x in t_vec))
        local_forms: List[Any] = [target_e]
        for _xf in (
            lambda e: sp.powsimp(e, combine="exp"),
            lambda e: sp.logcombine(e, force=True),
            lambda e: sp.cancel(e),
            lambda e: sp.together(e),
            lambda e: sp.expand(e),
        ):
            try:
                cand = _xf(target_e)
                if cand != target_e and cand not in local_forms:
                    local_forms.append(cand)
            except Exception:
                pass
        for form in local_forms:
            terms = list(sp.Add.make_args(form))
            # 1. Check multiplicative factors within each term:
            # (a) single factor containing both dyn_syms & t/const that is constant along trajectory
            # (b) Pass v11 multiplicative subset of >= 2 varying factors (combining >= 1 dynamic factor
            # and >= 1 t/non-dyn factor, e.g. `exp(0.5*x) * exp(-0.5*y*(2+sin(t)))` or
            # `(x + 1) * 1/(y*(2+sin(t)) + 1)`) whose product is constant along trajectory while off-traj sensitive!
            for t_term in terms:
                m_factors = list(sp.Mul.make_args(t_term))
                for fac in m_factors:
                    if fac in dyn_syms or not (fac.free_symbols & dyn_syms):
                        continue
                    if not ((sym_map["t"] in fac.free_symbols) or any(sym_map[v] in fac.free_symbols for v in state_vars if v not in dynamic_states)):
                        continue
                    fvec = _eval_vec(fac)
                    if fvec and len(fvec) >= 2:
                        fscale = max(1.0, max(abs(x) for x in fvec))
                        if (max(fvec) - min(fvec)) <= 1e-3 * fscale and _off_traj_sensitive(fac):
                            return True, f"constant-on-trajectory dynamic factor `{fac}`{sub_label} cancels dynamic state along trajectory"

                if len(m_factors) >= 2:
                    var_facs: List[Tuple[Any, List[float], bool, bool]] = []
                    for fac in m_factors:
                        if not fac.free_symbols:
                            continue
                        fv = _eval_vec(fac)
                        if not fv or len(fv) < 2:
                            continue
                        fsc = max(1e-6, max(abs(x) for x in fv))
                        if (max(fv) - min(fv)) <= 1e-3 * fsc:
                            continue
                        is_d = bool(fac.free_symbols & dyn_syms)
                        is_tc = bool(
                            (sym_map["t"] in fac.free_symbols)
                            or any(sym_map[v] in fac.free_symbols for v in state_vars if v not in dynamic_states)
                        )
                        if is_d or is_tc:
                            var_facs.append((fac, fv, is_d, is_tc))
                    nv = len(var_facs)
                    if nv >= 2 and any(x[2] for x in var_facs) and any(x[3] for x in var_facs):
                        max_r = min(nv, 5) if nv <= 10 else 2
                        for r_sz in range(2, max_r + 1):
                            for idxs in itertools.combinations(range(nv), r_sz):
                                if not any(var_facs[i][2] for i in idxs):
                                    continue
                                if not any(var_facs[i][3] for i in idxs):
                                    continue
                                # Require >= 1 factor with dyn_syms and >= 1 OTHER factor with t/const
                                if not any(var_facs[i][2] and any(var_facs[j][3] for j in idxs if j != i) for i in idxs):
                                    continue
                                prod_vec = [1.0] * len(sample_indices)
                                finite_ok = True
                                for i in idxs:
                                    v_i = var_facs[i][1]
                                    for k in range(len(sample_indices)):
                                        prod_vec[k] *= v_i[k]
                                        if not math.isfinite(prod_vec[k]):
                                            finite_ok = False
                                            break
                                    if not finite_ok:
                                        break
                                if not finite_ok:
                                    continue
                                p_scale = max(1e-6, max(abs(x) for x in prod_vec))
                                if (max(prod_vec) - min(prod_vec)) <= 1e-3 * max(1.0, p_scale):
                                    prod_expr = sp.Integer(1)
                                    for i in idxs:
                                        prod_expr = prod_expr * var_facs[i][0]
                                    if _off_traj_sensitive(prod_expr, ref_scale=p_scale):
                                        return True, (
                                            f"split multiplicative dynamic cancellation across {r_sz} varying factors "
                                            f"`{prod_expr}`{sub_label} is constant along trajectory"
                                        )

            # 2. Check additive subsets containing >= 1 dynamic term whose sum vanishes on trajectory
            t_vecs: List[List[float]] = []
            t_is_dyn: List[bool] = []
            valid_terms = True
            for t_term in terms:
                tv = _eval_vec(t_term)
                if tv is None:
                    valid_terms = False
                    break
                t_vecs.append(tv)
                t_is_dyn.append(bool(t_term.free_symbols & dyn_syms))
            if not valid_terms or not terms:
                continue

            m = len(terms)
            # Single vanishing dynamic term (catches `y*cos(t) + sin(x - y*sin(t) - y)` or `+(x - y*sin(t) - y)**2`)
            for j in range(m):
                if t_is_dyn[j]:
                    max_j = max(abs(x) for x in t_vecs[j])
                    if max_j <= 1e-3 * t_scale and _off_traj_sensitive(terms[j]):
                        return True, f"vanishing-on-trajectory dynamic term `{terms[j]}`{sub_label} evaluates to ~0 along trajectory"

            if m >= 2:
                if m <= 14:
                    # Exact subset search over all subsets of size >= 2 containing at least one dynamic term
                    for r_sz in range(2, m + 1):
                        if (not allow_full_sum) and r_sz == m:
                            continue
                        for idxs in itertools.combinations(range(m), r_sz):
                            if not any(t_is_dyn[i] for i in idxs):
                                continue
                            sub_ref = max(t_scale, max(max(abs(x) for x in t_vecs[i]) for i in idxs))
                            if sub_ref <= 1e-6:
                                continue
                            sum_max = max(abs(sum(t_vecs[i][k] for i in idxs)) for k in range(len(sample_indices)))
                            if sum_max <= 1e-3 * sub_ref:
                                return True, (
                                    f"zero-on-trajectory algebraic term cancellation across {r_sz} terms{sub_label} "
                                    f"(max |sum|={sum_max:.3e} <= 1e-3*{sub_ref:.3e})"
                                )
                else:
                    # Linear projection check for very large expressions (> 14 terms)
                    dyn_idx = [i for i in range(m) if t_is_dyn[i]]
                    non_idx = [i for i in range(m) if not t_is_dyn[i]]
                    if dyn_idx and non_idx:
                        d_vec = np.array([sum(t_vecs[i][k] for i in dyn_idx) for k in range(len(sample_indices))], dtype=float)
                        d_scale = float(np.max(np.abs(d_vec)))
                        if d_scale > 1e-4:
                            n_mat = np.column_stack([np.array(t_vecs[i], dtype=float) for i in non_idx])
                            coef, _, _, _ = np.linalg.lstsq(n_mat, d_vec, rcond=None)
                            resid = float(np.max(np.abs(d_vec - n_mat @ coef)))
                            if resid <= 1e-3 * max(t_scale, d_scale):
                                return True, f"dynamic-state terms cancelled by non-dynamic terms{sub_label} along trajectory (resid={resid:.3e})"
        return False, ""

    # Pass v9 H2 + Pass v10 P1: Check raw expression AND trig-simplified form (`sp.trigsimp`) across both
    # top-level terms AND recursive proper `Add`/`Mul` subexpressions (catches expanded trig identities like
    # `y*cos(t)*sin(x)*sin(y*(2+sin(t))) + y*cos(t)*cos(x)*cos(y*(2+sin(t)))` -> `y*cos(t)*cos(x - y*(2+sin(t)))`!).
    top_forms: List[Any] = [expr]
    for _tfn in (lambda e: sp.trigsimp(e), lambda e: sp.logcombine(e, force=True)):
        try:
            cand_top = _tfn(expr)
            if cand_top != expr and cand_top not in top_forms:
                top_forms.append(cand_top)
        except Exception:
            pass

    # Pass v12 H7: Log-quotient & rational-sum pairwise cross-ratio cancellation check!
    # Catches 3-term transcendental cancellations like `log(u0 + u1) - log(v0 + v1) - g(y,t)`
    # where `(u0 * v1) / (u1 * v0) = exp(x - g(y,t)) == const` along trajectory while off-trajectory sensitive!
    def _check_sum_quotient_cross_ratios(num_e: Any, den_e: Any, ctx_label: str) -> Tuple[bool, str]:
        u_terms = list(sp.Add.make_args(num_e))
        v_terms = list(sp.Add.make_args(den_e))
        if not (2 <= len(u_terms) <= 8 and 2 <= len(v_terms) <= 8):
            return False, ""
        u_vecs = [_eval_vec(ut) for ut in u_terms]
        v_vecs = [_eval_vec(vt) for vt in v_terms]
        if any(x is None for x in u_vecs) or any(x is None for x in v_vecs):
            return False, ""
        for a in range(len(u_terms)):
            for b in range(a + 1, len(u_terms)):
                for c in range(len(v_terms)):
                    for d in range(len(v_terms)):
                        if c == d:
                            continue
                        syms_cr = (
                            u_terms[a].free_symbols | u_terms[b].free_symbols
                            | v_terms[c].free_symbols | v_terms[d].free_symbols
                        )
                        if not (syms_cr & dyn_syms):
                            continue
                        if not (
                            (sym_map["t"] in syms_cr)
                            or any(sym_map[v] in syms_cr for v in state_vars if v not in dynamic_states)
                        ):
                            continue
                        ua, ub, vc, vd = u_vecs[a], u_vecs[b], v_vecs[c], v_vecs[d]
                        cr_vals: List[float] = []
                        ok_cr = True
                        for k_i in range(len(sample_indices)):
                            denom_k = ub[k_i] * vc[k_i]
                            if abs(denom_k) <= 1e-12:
                                ok_cr = False
                                break
                            rv_k = (ua[k_i] * vd[k_i]) / denom_k
                            if not math.isfinite(rv_k):
                                ok_cr = False
                                break
                            cr_vals.append(rv_k)
                        if not ok_cr or len(cr_vals) < 2:
                            continue
                        cr_scale = max(1e-6, max(abs(x) for x in cr_vals))
                        if (max(cr_vals) - min(cr_vals)) <= 1e-3 * max(1.0, cr_scale):
                            cr_expr = (u_terms[a] * v_terms[d]) / (u_terms[b] * v_terms[c])
                            if _off_traj_sensitive(cr_expr, ref_scale=cr_scale):
                                return True, (
                                    f"transcendental/rational cross-ratio dynamic cancellation `{cr_expr}` "
                                    f"inside {ctx_label} is constant along trajectory"
                                )
        return False, ""

    for top_e in top_forms:
        hit, why = _check_single_expr(top_e, allow_full_sum=not is_autonomous_observable)
        if hit:
            return True, why

        visited_subs = 0
        for sub in sp.preorder_traversal(top_e):
            if sub.is_Atom:
                continue
            if visited_subs >= 96:
                break
            if not (sub.free_symbols & dyn_syms):
                continue
            if not ((sym_map["t"] in sub.free_symbols) or any(sym_map[v] in sub.free_symbols for v in state_vars if v not in dynamic_states)):
                continue
            if sub.func == sp.log and len(sub.args) == 1:
                num_l, den_l = sp.fraction(sp.together(sub.args[0]))
                hit_cr, why_cr = _check_sum_quotient_cross_ratios(num_l, den_l, f"log({sub.args[0]})")
                if hit_cr:
                    return True, why_cr
            if isinstance(sub, sp.Mul):
                num_q, den_q = sp.fraction(sub)
                if den_q != 1:
                    hit_cr, why_cr = _check_sum_quotient_cross_ratios(num_q, den_q, f"quotient `{sub}`")
                    if hit_cr:
                        return True, why_cr
            if sub is not top_e and isinstance(sub, (sp.Add, sp.Mul)):
                visited_subs += 1
                hit_s, why_s = _check_single_expr(sub, sub_label=f" inside subexpression `{sub}`", allow_full_sum=True)
                if hit_s:
                    return True, why_s

    # Pass v10 P1: Stationary-on-trajectory Jacobian sensitivity guard!
    # Any smooth cancellation `f(x - x_exact(t))` with `f'(0) = 0` (expanded trig identities, Gaussian bumps,
    # squares `(x - x_exact(t))^2`, etc.) has `d(expr)/d(dv) == 0` along the trajectory while non-zero off-trajectory!
    for dv in dynamic_states:
        dsym = sym_map[dv]
        if dsym not in expr.free_symbols:
            continue
        sp_v = spans.get(dv, 0.0)
        if sp_v <= 1e-6:
            continue
        try:
            d_expr = sp.diff(expr, dsym)
        except Exception:
            continue
        if not d_expr.free_symbols:
            continue
        d_vec = _eval_vec(d_expr)
        if d_vec and len(d_vec) >= 2:
            grad_ref = max(1.0, expr_scale / max(1e-6, sp_v))
            if max(abs(x) for x in d_vec) <= 1e-3 * grad_ref and _off_traj_sensitive(d_expr):
                return True, (
                    f"stationary-on-trajectory Jacobian cancellation: d/d({dv}) vanishes along trajectory "
                    f"(max |d/d({dv})|={max(abs(x) for x in d_vec):.3e}) while non-zero off-trajectory"
                )
    return False, ""


def _violates_linear_scaling_homogeneity(
    rhs_exprs: Dict[str, Any],
    sym_map: Dict[str, Any],
    state_vars: Sequence[str],
    st0_list: Sequence[Dict[str, float]],
    ts0_list: Sequence[float],
    st2_list: Sequence[Dict[str, float]],
    ts2_list: Sequence[float],
    sc_val: float,
) -> Tuple[bool, str]:
    """Pass v12 H7 defense-in-depth: if the randomized `--ic-scale` trajectory scales linearly
    (`X_2(t) == s * X_1(t)` for random `s`), then by ODE uniqueness the governing `ode_rhs` itself MUST
    be degree-1 homogeneous off-trajectory (`f(s * X_off, t) == s * f(X_off, t)`). Defeats ANY nonlinear
    transcendental cancellation (`log`/`exp`/`atan`/`sinh`/etc.) masking a closed-form linearly scaled spoof!"""
    n_cmp = min(len(st0_list), len(st2_list), len(ts0_list), len(ts2_list))
    if n_cmp < 5 or abs(sc_val - 1.0) < 0.05:
        return False, ""
    cmp_idxs = sorted({int(i * (n_cmp - 1) / min(10, n_cmp - 1)) for i in range(min(11, n_cmp))})
    # Check time alignment and exact linear state scaling across ALL state variables
    for ci in cmp_idxs:
        if abs(ts2_list[ci] - ts0_list[ci]) > 1e-3:
            return False, ""
    spans: Dict[str, float] = {}
    for v in state_vars:
        v0s = [st0_list[ci][v] for ci in cmp_idxs]
        v2s = [st2_list[ci][v] for ci in cmp_idxs]
        v_scale = max(1.0, max(abs(x) for x in v0s), max(abs(x) for x in v2s))
        max_lin_err = max(abs(b - sc_val * a) for a, b in zip(v0s, v2s))
        if max_lin_err > 1e-2 * v_scale:
            return False, ""
        spans[v] = max(v0s) - min(v0s)
    dyn_vs = [v for v in state_vars if spans[v] > 1e-4]
    if not dyn_vs:
        return False, ""
    mid_i = cmp_idxs[len(cmp_idxs) // 2]
    base_pt = {v: st0_list[mid_i][v] for v in state_vars}
    t_mid = ts0_list[mid_i]
    for dv in dyn_vs:
        for sign in (0.5, -0.5):
            x_off = dict(base_pt)
            x_off[dv] = base_pt[dv] + sign * spans[dv]
            subs_1 = {**{sym_map[u]: x_off[u] for u in state_vars}, sym_map["t"]: t_mid}
            subs_s = {**{sym_map[u]: sc_val * x_off[u] for u in state_vars}, sym_map["t"]: t_mid}
            for sv in state_vars:
                try:
                    f1 = float(rhs_exprs[sv].evalf(subs=subs_1))
                    fs = float(rhs_exprs[sv].evalf(subs=subs_s))
                except Exception:
                    continue
                if math.isfinite(f1) and math.isfinite(fs):
                    f_ref = max(1.0, abs(sc_val * f1), abs(fs))
                    if abs(fs - sc_val * f1) > 0.05 * f_ref:
                        return True, (
                            f"off-trajectory homogeneity violation on ode_rhs[{sv!r}]: "
                            f"trajectory scales linearly with ic_scale={sc_val}, yet f(s*X_off)={fs:.4g} != s*f(X_off)={sc_val*f1:.4g}"
                        )
    return False, ""


def _verify_mms_ode_trajectory(
    out: Dict[str, Any],
    *,
    finest_sol: float,
    finest_grid: float,
) -> Tuple[bool, Dict[str, Any]]:
    """Independently verify that an MMS output (across ALL regimes, deterministic or chaotic)
    carries a genuine time-indexed trajectory satisfying a non-trivial state-dependent `ode_rhs`
    via midpoint residual AND matching `numerical_solutions[-1]` (closes T2-MAJ-2 & V3-HIGH-5A!)."""
    import sympy as sp
    from engines.exact_symbolic_verifier import _parse_physics_sympy_ast

    ode_rhs = out.get("ode_rhs")
    traj = out.get("trajectory")
    sol_var = out.get("solution_var")
    if not isinstance(ode_rhs, dict) or len(ode_rhs) < 1:
        return False, {"error": "CONVERGENT_FLOATING_POINT MMS must declare non-empty `ode_rhs`"}
    if not isinstance(traj, list) or len(traj) < 10:
        return False, {"error": "CONVERGENT_FLOATING_POINT MMS must emit `trajectory` with >= 10 time-indexed points on the finest grid"}
    state_vars = sorted(str(k) for k in ode_rhs.keys())
    if sol_var is None:
        sol_var = state_vars[0]
    if sol_var not in ode_rhs:
        return False, {"error": f"Declared solution_var {sol_var!r} not in ode_rhs keys {state_vars}"}
    try:
        sym_map = {v: sp.Symbol(v, real=True) for v in state_vars}
        sym_map["t"] = sp.Symbol("t", real=True)
        rhs_exprs = {
            v: _parse_physics_sympy_ast(ast.parse(str(ode_rhs[v]), mode="eval").body, sym_map)
            for v in state_vars
        }
    except Exception as exc:
        return False, {"error": f"Invalid ode_rhs expression: {exc}"}

    state_syms = {sym_map[v] for v in state_vars}
    if not any(bool(expr.free_symbols & state_syms) for expr in rhs_exprs.values()):
        return False, {"error": "MMS ode_rhs has zero state-variable dependence (trivial constant-slope spoof rejected)"}

    ts: List[float] = []
    states: List[Dict[str, float]] = []
    for idx, pt in enumerate(traj):
        if not isinstance(pt, dict) or "t" not in pt:
            return False, {"error": f"Trajectory point {idx} missing numeric `t`"}
        try:
            t_val = float(pt["t"])
            st = {v: float(pt[v]) for v in state_vars}
        except (KeyError, TypeError, ValueError) as exc:
            return False, {"error": f"Trajectory point {idx} malformed: {exc}"}
        if not math.isfinite(t_val) or not all(math.isfinite(val) for val in st.values()):
            return False, {"error": f"Non-finite state at trajectory point {idx}"}
        if ts and t_val <= ts[-1]:
            return False, {"error": f"Trajectory time must be strictly increasing at point {idx}"}
        ts.append(t_val)
        states.append(st)

    if ts[-1] - ts[0] < 0.25:
        return False, {"error": f"Trajectory time span too short ({ts[-1] - ts[0]:.4g})"}

    # Check final trajectory value matches reported finest-grid numerical solution
    end_diff = abs(states[-1][sol_var] - finest_sol)
    if end_diff > 1e-5:
        return False, {"error": f"Finest numerical_solutions[-1]={finest_sol} disagrees with trajectory[-1][{sol_var!r}]={states[-1][sol_var]}"}

    # Check non-constant dynamic evolution
    span_var = max(s[sol_var] for s in states) - min(s[sol_var] for s in states)
    if span_var < 1e-4:
        return False, {"error": f"MMS trajectory variable {sol_var!r} shows negligible dynamic evolution ({span_var:.3e})"}

    # Check midpoint ODE residual AND scale-normalized state coupling (kills `1 + 1e-12 * x` epsilon spoofs — V4-!)
    max_res = 0.0
    max_dt = 0.0
    max_rhs_mag = {v: 0.0 for v in state_vars}
    for k in range(len(ts) - 1):
        dt = ts[k + 1] - ts[k]
        if dt > max_dt:
            max_dt = dt
        mid = {sym_map[v]: 0.5 * (states[k][v] + states[k + 1][v]) for v in state_vars}
        mid[sym_map["t"]] = 0.5 * (ts[k] + ts[k + 1])
        for v in state_vars:
            lhs_deriv = (states[k + 1][v] - states[k][v]) / dt
            rhs_val = float(rhs_exprs[v].evalf(subs=mid))
            if abs(rhs_val) > max_rhs_mag[v]:
                max_rhs_mag[v] = abs(rhs_val)
            res = abs(lhs_deriv - rhs_val)
            if not math.isfinite(res):
                return False, {"error": f"Non-finite ODE residual at step {k}"}
            if res > max_res:
                max_res = res

    # V4- + V5- + V6- + Pass v8 H3: Global finite state-variation coupling,
    # on-trajectory state-driven RHS variation, AND zero-on-trajectory dynamic-state algebraic
    # cancellation check along the reachable ODE dependency graph of `sol_var`!
    sample_indices = sorted({int(i * (len(states) - 1) / min(10, len(states) - 1)) for i in range(min(11, len(states)))})
    dynamic_states = {
        v for v in state_vars
        if (max(s[v] for s in states) - min(s[v] for s in states)) > 1e-4 and max_rhs_mag[v] > 1e-6
    }
    for v in state_vars:
        has_cancel, cancel_reason = _has_zero_on_traj_dynamic_cancellation(
            rhs_exprs[v], sym_map, state_vars, dynamic_states, states, ts, sample_indices,
            is_autonomous_observable=False,
        )
        if has_cancel:
            return False, {"error": f"MMS ode_rhs[{v!r}] rejected: {cancel_reason}"}
    mid_idx = len(states) // 2
    mid_base = {**{sym_map[u]: states[mid_idx][u] for u in state_vars}, sym_map["t"]: ts[mid_idx]}
    var_coupling: Dict[str, Dict[str, float]] = {v: {} for v in state_vars}
    on_traj_rhs_var: Dict[str, float] = {v: 0.0 for v in state_vars}
    adj_coupled: Dict[str, Set[str]] = {v: set() for v in state_vars}
    for v in state_vars:
        denom = max(1e-6, max_rhs_mag[v])
        traj_diffs: List[float] = []
        actual_rhs_vals: List[float] = []
        for idx_s in sample_indices:
            subs_k = {**{sym_map[u]: states[idx_s][u] for u in state_vars}, sym_map["t"]: ts[idx_s]}
            subs_0 = {**{sym_map[u]: states[0][u] for u in state_vars}, sym_map["t"]: ts[idx_s]}
            rk = float(rhs_exprs[v].evalf(subs=subs_k))
            r0 = float(rhs_exprs[v].evalf(subs=subs_0))
            if math.isfinite(rk) and math.isfinite(r0):
                traj_diffs.append(rk - r0)
                actual_rhs_vals.append(rk)
        if len(traj_diffs) >= 2:
            # V7-Require BOTH `rk - r0` variation AND actual on-trajectory `rk` variation!
            # Kills time-assisted algebraic cancellation (`x' = 1 + x - y - t, y' = 0` where `rk == 1.0` identically!)
            diff_var = (max(traj_diffs) - min(traj_diffs)) / denom
            actual_var = (max(actual_rhs_vals) - min(actual_rhs_vals)) / denom
            on_traj_rhs_var[v] = min(diff_var, actual_var)
        for sj in state_vars:
            if sym_map[sj] not in rhs_exprs[v].free_symbols:
                continue
            evals: List[float] = []
            for idx_s in sample_indices:
                subs_pt = dict(mid_base)
                subs_pt[sym_map[sj]] = states[idx_s][sj]
                fv = float(rhs_exprs[v].evalf(subs=subs_pt))
                if math.isfinite(fv):
                    evals.append(fv)
            if len(evals) >= 2:
                gv = (max(evals) - min(evals)) / denom
                var_coupling[v][sj] = gv
                if gv >= 0.05 and on_traj_rhs_var[v] >= 0.05:
                    adj_coupled[v].add(sj)
    # BFS from `sol_var` over actively on-trajectory coupled ODE edges: require genuine non-cancelling state coupling!
    reachable: Set[str] = set()
    queue = [sol_var]
    while queue:
        cur = queue.pop(0)
        if cur in reachable:
            continue
        reachable.add(cur)
        for nxt in adj_coupled.get(cur, ()):
            if nxt not in reachable:
                queue.append(nxt)
    sol_chain_coupling = max(
        (var_coupling[u].get(w, 0.0) for u in reachable if on_traj_rhs_var[u] >= 0.05 for w in var_coupling[u]),
        default=0.0,
    )
    sol_chain_on_traj = max((on_traj_rhs_var[u] for u in reachable), default=0.0)
    if sol_chain_coupling < 0.05 or sol_chain_on_traj < 0.05:
        return False, {
            "error": (
                f"MMS solution_var={sol_var!r} reachable ODE state coupling={sol_chain_coupling:.3e}, "
                f"on-trajectory state-driven RHS variation={sol_chain_on_traj:.3e} < 0.05 "
                "(constant-velocity, algebraic state-cancellation, epsilon ripple, or decoupled dummy-state spoof rejected)"
            )
        }
    max_norm_coupling = min(sol_chain_coupling, sol_chain_on_traj)

    if max_dt > 2.5 * finest_grid + 1e-9:
        return False, {"error": f"MMS finest-grid trajectory max_dt={max_dt:.4g} exceeds 2.5 * finest_grid={finest_grid:.4g}"}

    tol_ode = max(2e-3, 15.0 * finest_grid * finest_grid)
    if max_res > tol_ode:
        return False, {"error": f"MMS midpoint ODE residual {max_res:.4e} exceeds tolerance {tol_ode:.4e}", "max_ode_residual": max_res}
    return True, {
        "max_ode_residual": max_res,
        "max_norm_state_coupling": round(max_norm_coupling, 6),
        "n_points": len(ts),
        "solution_var": sol_var,
        "state_vars": state_vars,
        "rhs_exprs": rhs_exprs,
        "sym_map": sym_map,
        "ts": ts,
        "init_state": states[0],
        "states": states,
    }


def _verify_solver_ode_trajectory(
    out: Dict[str, Any],
    *,
    observables: Sequence[str],
    solver_label: str,
) -> Tuple[bool, Dict[str, Any]]:
    """Independently verify that a dual-solver replication output carries a genuine time-indexed
    trajectory satisfying a non-trivial state-coupled `ode_rhs` via midpoint residual AND that
    every declared observable genuinely depends on ODE state variables and matches the verified
    trajectory (closes V3-HIGH-5B & V4-HIGH-1!)."""
    import sympy as sp
    from engines.exact_symbolic_verifier import _parse_physics_sympy_ast

    ode_rhs = out.get("ode_rhs")
    traj = out.get("trajectory")
    if not isinstance(ode_rhs, dict) or len(ode_rhs) < 1:
        return False, {"error": f"{solver_label} must declare non-empty `ode_rhs`"}
    if not isinstance(traj, list) or len(traj) < 10:
        return False, {"error": f"{solver_label} must emit `trajectory` with >= 10 time-indexed points"}
    state_vars = sorted(str(k) for k in ode_rhs.keys())
    try:
        sym_map = {v: sp.Symbol(v, real=True) for v in state_vars}
        sym_map["t"] = sp.Symbol("t", real=True)
        rhs_exprs = {
            v: _parse_physics_sympy_ast(ast.parse(str(ode_rhs[v]), mode="eval").body, sym_map)
            for v in state_vars
        }
    except Exception as exc:
        return False, {"error": f"{solver_label} invalid ode_rhs expression: {exc}"}

    state_syms = {sym_map[v] for v in state_vars}
    if not any(bool(expr.free_symbols & state_syms) for expr in rhs_exprs.values()):
        return False, {"error": f"{solver_label} ode_rhs has zero state-variable dependence (trivial constant-slope spoof rejected)"}

    ts: List[float] = []
    states: List[Dict[str, float]] = []
    for idx, pt in enumerate(traj):
        if not isinstance(pt, dict) or "t" not in pt:
            return False, {"error": f"{solver_label} trajectory point {idx} missing numeric `t`"}
        try:
            t_val = float(pt["t"])
            st = {v: float(pt[v]) for v in state_vars}
        except (KeyError, TypeError, ValueError) as exc:
            return False, {"error": f"{solver_label} trajectory point {idx} malformed: {exc}"}
        if not math.isfinite(t_val) or not all(math.isfinite(val) for val in st.values()):
            return False, {"error": f"{solver_label} non-finite state at trajectory point {idx}"}
        if ts and t_val <= ts[-1]:
            return False, {"error": f"{solver_label} trajectory time must be strictly increasing at point {idx}"}
        ts.append(t_val)
        states.append(st)

    if ts[-1] - ts[0] < 0.25:
        return False, {"error": f"{solver_label} trajectory time span too short ({ts[-1] - ts[0]:.4g})"}

    max_span = max(max(s[v] for s in states) - min(s[v] for s in states) for v in state_vars)
    if max_span < 1e-4:
        return False, {"error": f"{solver_label} trajectory shows negligible dynamic evolution ({max_span:.3e})"}

    max_res = 0.0
    max_dt = 0.0
    max_rhs_mag = {v: 0.0 for v in state_vars}
    for k in range(len(ts) - 1):
        dt = ts[k + 1] - ts[k]
        if dt > max_dt:
            max_dt = dt
        mid = {sym_map[v]: 0.5 * (states[k][v] + states[k + 1][v]) for v in state_vars}
        mid[sym_map["t"]] = 0.5 * (ts[k] + ts[k + 1])
        for v in state_vars:
            lhs_deriv = (states[k + 1][v] - states[k][v]) / dt
            rhs_val = float(rhs_exprs[v].evalf(subs=mid))
            if abs(rhs_val) > max_rhs_mag[v]:
                max_rhs_mag[v] = abs(rhs_val)
            res = abs(lhs_deriv - rhs_val)
            if not math.isfinite(res):
                return False, {"error": f"{solver_label} non-finite ODE residual at step {k}"}
            if res > max_res:
                max_res = res

    # V4- + V5- + V6- + Pass v8 H3: Global finite state-variation coupling,
    # on-trajectory state-driven RHS variation, AND zero-on-trajectory dynamic-state cancellation check!
    sample_indices = sorted({int(i * (len(states) - 1) / min(10, len(states) - 1)) for i in range(min(11, len(states)))})
    dynamic_states = {
        v for v in state_vars
        if (max(s[v] for s in states) - min(s[v] for s in states)) > 1e-4 and max_rhs_mag[v] > 1e-6
    }
    for v in state_vars:
        has_cancel, cancel_reason = _has_zero_on_traj_dynamic_cancellation(
            rhs_exprs[v], sym_map, state_vars, dynamic_states, states, ts, sample_indices,
            is_autonomous_observable=False,
        )
        if has_cancel:
            return False, {"error": f"{solver_label} ode_rhs[{v!r}] rejected: {cancel_reason}"}
    mid_idx = len(states) // 2
    mid_base = {**{sym_map[u]: states[mid_idx][u] for u in state_vars}, sym_map["t"]: ts[mid_idx]}
    var_coupling: Dict[str, Dict[str, float]] = {v: {} for v in state_vars}
    on_traj_rhs_var: Dict[str, float] = {v: 0.0 for v in state_vars}
    adj_coupled: Dict[str, Set[str]] = {v: set() for v in state_vars}
    max_norm_coupling = 0.0
    max_on_traj_coupling = 0.0
    for v in state_vars:
        denom = max(1e-6, max_rhs_mag[v])
        traj_diffs: List[float] = []
        actual_rhs_vals: List[float] = []
        for idx_s in sample_indices:
            subs_k = {**{sym_map[u]: states[idx_s][u] for u in state_vars}, sym_map["t"]: ts[idx_s]}
            subs_0 = {**{sym_map[u]: states[0][u] for u in state_vars}, sym_map["t"]: ts[idx_s]}
            rk = float(rhs_exprs[v].evalf(subs=subs_k))
            r0 = float(rhs_exprs[v].evalf(subs=subs_0))
            if math.isfinite(rk) and math.isfinite(r0):
                traj_diffs.append(rk - r0)
                actual_rhs_vals.append(rk)
        if len(traj_diffs) >= 2:
            # V7-Require BOTH `rk - r0` variation AND actual on-trajectory `rk` variation!
            # Kills time-assisted algebraic cancellation (`x' = 1 + x - y - t, y' = 0` where `rk == 1.0` identically!)
            diff_var = (max(traj_diffs) - min(traj_diffs)) / denom
            actual_var = (max(actual_rhs_vals) - min(actual_rhs_vals)) / denom
            on_traj_rhs_var[v] = min(diff_var, actual_var)
            if on_traj_rhs_var[v] > max_on_traj_coupling:
                max_on_traj_coupling = on_traj_rhs_var[v]
        for sj in state_vars:
            if sym_map[sj] not in rhs_exprs[v].free_symbols:
                continue
            evals: List[float] = []
            for idx_s in sample_indices:
                subs_pt = dict(mid_base)
                subs_pt[sym_map[sj]] = states[idx_s][sj]
                fv = float(rhs_exprs[v].evalf(subs=subs_pt))
                if math.isfinite(fv):
                    evals.append(fv)
            if len(evals) >= 2:
                gv = (max(evals) - min(evals)) / denom
                var_coupling[v][sj] = gv
                if gv > max_norm_coupling and on_traj_rhs_var[v] >= 0.05:
                    max_norm_coupling = gv
                if gv >= 0.05 and on_traj_rhs_var[v] >= 0.05:
                    adj_coupled[v].add(sj)
    if max_norm_coupling < 0.05 or max_on_traj_coupling < 0.05:
        return False, {
            "error": (
                f"{solver_label} ode_rhs global state variation={max_norm_coupling:.3e}, "
                f"on-trajectory state-driven RHS variation={max_on_traj_coupling:.3e} < 0.05 "
                "(algebraic state-cancellation or epsilon spoof rejected)"
            )
        }

    tol_ode = max(2e-3, 15.0 * max_dt * max_dt)
    if max_res > tol_ode:
        return False, {"error": f"{solver_label} midpoint ODE residual {max_res:.4e} exceeds tolerance {tol_ode:.4e}"}

    # Verify every declared observable genuinely depends on coupled ODE state variables AND matches the verified trajectory!
    obs_vars = out.get("observable_vars") if isinstance(out.get("observable_vars"), dict) else {}
    obs_exprs = out.get("observable_exprs") if isinstance(out.get("observable_exprs"), dict) else {}
    obs_bindings: Dict[str, Any] = {}
    for obs in observables:
        if obs not in out:
            return False, {"error": f"{solver_label} missing observable {obs!r}"}
        vals = np.asarray(out[obs], dtype=float)
        if vals.ndim != 1 or vals.size != len(states) or not np.all(np.isfinite(vals)):
            return False, {"error": f"{solver_label} observable {obs!r} must be a 1-D finite array matching trajectory length {len(states)}"}
        obs_seed_vars: Set[str] = set()
        if obs in obs_exprs:
            try:
                expr = _parse_physics_sympy_ast(ast.parse(str(obs_exprs[obs]), mode="eval").body, sym_map)
                used_state_syms = expr.free_symbols & state_syms
                # V4-Observable expressions MUST depend on at least one ODE state variable!
                if not used_state_syms:
                    return False, {"error": f"{solver_label} observable_exprs[{obs!r}] has zero ODE state-variable dependence (baked-in constant/time spoof rejected)"}
                obs_bindings[obs] = expr
                expected = np.array(
                    [float(expr.evalf(subs={**{sym_map[v]: st[v] for v in state_vars}, sym_map["t"]: t_val})) for t_val, st in zip(ts, states)],
                    dtype=float,
                )
                # V5- + V6-Observable MUST show >= 0.05 scale-normalized global sensitivity to at least one
                # ODE state variable AND (whenever `t` appears in `expr`, or no genuine conserved invariant) >= 0.05
                # ON-TRAJECTORY state-driven variation `obs(state_k, t_k) - obs(state_0, t_k)` (kills algebraic
                # cancellation spoofs like `x - y + 0.001*x + 0.9 - 0.1*t` while still accepting conserved energy `0.5*(x**2+v**2)`!)
                obs_scale = max(1e-6, float(np.max(np.abs(expected))) if expected.size else 1.0)
                obs_traj_diffs: List[float] = []
                for idx_s in sample_indices:
                    subs_k = {**{sym_map[u]: states[idx_s][u] for u in state_vars}, sym_map["t"]: ts[idx_s]}
                    subs_0 = {**{sym_map[u]: states[0][u] for u in state_vars}, sym_map["t"]: ts[idx_s]}
                    ok_v = float(expr.evalf(subs=subs_k))
                    o0_v = float(expr.evalf(subs=subs_0))
                    if math.isfinite(ok_v) and math.isfinite(o0_v):
                        obs_traj_diffs.append(ok_v - o0_v)
                on_traj_obs_var = (
                    (max(obs_traj_diffs) - min(obs_traj_diffs)) / obs_scale
                    if len(obs_traj_diffs) >= 2 else 0.0
                )
                max_obs_state_sens = 0.0
                for sv in state_vars:
                    if sym_map[sv] not in used_state_syms:
                        continue
                    oevals: List[float] = []
                    for idx_s in sample_indices:
                        subs_pt = dict(mid_base)
                        subs_pt[sym_map[sv]] = states[idx_s][sv]
                        ov = float(expr.evalf(subs=subs_pt))
                        if math.isfinite(ov):
                            oevals.append(ov)
                    if len(oevals) >= 2:
                        sv_sens = (max(oevals) - min(oevals)) / obs_scale
                        if sv_sens > max_obs_state_sens:
                            max_obs_state_sens = sv_sens
                        if sv_sens >= 0.05:
                            obs_seed_vars.add(sv)
                if max_obs_state_sens < 0.05:
                    return False, {
                        "error": (
                            f"{solver_label} observable_exprs[{obs!r}] global state sensitivity {max_obs_state_sens:.3e} < 0.05 "
                            "(epsilon state-coupling spoof rejected)"
                        )
                    }
                if (sym_map["t"] in expr.free_symbols) and on_traj_obs_var < 0.05:
                    return False, {
                        "error": (
                            f"{solver_label} observable_exprs[{obs!r}] on-trajectory state-driven variation {on_traj_obs_var:.3e} < 0.05 "
                            "(algebraic state-cancellation time spoof rejected)"
                        )
                    }
                obs_cancel, obs_cancel_reason = _has_zero_on_traj_dynamic_cancellation(
                    expr, sym_map, state_vars, dynamic_states, states, ts, sample_indices,
                    is_autonomous_observable=(sym_map["t"] not in expr.free_symbols),
                )
                if obs_cancel:
                    return False, {"error": f"{solver_label} observable_exprs[{obs!r}] rejected: {obs_cancel_reason}"}
            except Exception as exc:
                return False, {"error": f"{solver_label} invalid observable_exprs[{obs!r}]: {exc}"}
        else:
            mapped = obs_vars.get(obs)
            if mapped is None:
                if obs in state_vars:
                    mapped = obs
                elif obs.split("_")[0] in state_vars:
                    mapped = obs.split("_")[0]
            if mapped not in state_vars:
                return False, {"error": f"{solver_label} observable {obs!r} is not bound to any ode_rhs state variable (declare `observable_vars` or `observable_exprs`)"}
            obs_bindings[obs] = sym_map[mapped]
            obs_seed_vars.add(mapped)
            expected = np.array([st[mapped] for st in states], dtype=float)
        # V5- + V6-Require genuine non-cancelling on-trajectory state coupling within THIS observable's own reachable ODE state chain!
        obs_reach: Set[str] = set()
        oq = list(obs_seed_vars)
        while oq:
            cur = oq.pop(0)
            if cur in obs_reach:
                continue
            obs_reach.add(cur)
            for nxt in adj_coupled.get(cur, ()):
                if nxt not in obs_reach:
                    oq.append(nxt)
        obs_chain_coupling = max(
            (var_coupling[u].get(w, 0.0) for u in obs_reach if on_traj_rhs_var[u] >= 0.05 for w in var_coupling[u]),
            default=0.0,
        )
        obs_chain_on_traj = max((on_traj_rhs_var[u] for u in obs_reach), default=0.0)
        if obs_chain_coupling < 0.05 or obs_chain_on_traj < 0.05:
            return False, {
                "error": (
                    f"{solver_label} observable {obs!r} depends only on uncoupled/cancelling state vars {sorted(obs_seed_vars)} "
                    f"(chain coupling={obs_chain_coupling:.3e}, on-trajectory RHS var={obs_chain_on_traj:.3e} < 0.05; spoof rejected)"
                )
            }
        diff = float(np.max(np.abs(vals - expected)))
        if not math.isfinite(diff) or diff > 1e-6:
            return False, {"error": f"{solver_label} observable {obs!r} disagrees with ODE trajectory (max diff={diff:.4e})"}

    return True, {
        "max_ode_residual": max_res,
        "max_norm_state_coupling": round(max_norm_coupling, 6),
        "n_points": len(ts),
        "state_vars": state_vars,
        "rhs_exprs": rhs_exprs,
        "obs_bindings": obs_bindings,
        "init_state": states[0],
        "states": states,
    }


def _has_numerical_integration_structure(src: str, *, allow_const_range: bool = False) -> bool:
    """Return True iff a Python physics MMS script contains genuine iterative state-marching
    (loop-carried numeric state dependency in a `for`/`while` loop or recursive stepper) OR calls
    a standard numerical ODE/PDE/linear-system solver (rejects zero-integration closed-form
    `exact + c * h**p` analytic MMS spoofs — Pass v13 V13-11; 0 FPs on real Verlet/RK4/Euler/FD/scipy solvers!)."""
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return False

    _SOLVER_CALLS = frozenset({
        "solve_ivp", "odeint", "solve_bvp", "RK45", "RK23", "DOP853", "Radau", "BDF", "LSODA",
        "spsolve", "solve", "lstsq", "cg", "gmres", "bicgstab", "ode", "quad", "trapezoid", "simpson",
        "rfft", "irfft", "fft", "ifft", "fft2", "ifft2", "fftn", "ifftn",
        "expm", "expm_multiply", "eigsh", "eigs", "splu", "factorized",
        "solve_banded", "solve_triangular", "cumulative_trapezoid", "romb",
        "fixed_quad", "quad_vec", "dblquad", "tplquad", "nquad",
    })
    _TRUSTED_SOLVER_ROOTS = frozenset({
        "scipy", "numpy", "torch", "jax", "sympy", "mpmath", "diffrax",
        "fenics", "dolfin", "firedrake", "dedalus", "cantera", "petsc4py", "cvxpy", "casadi",
    })
    # Pass v16 S5-N1 + Pass v17 S5-Only accept solver calls genuinely imported from trusted
    # scientific libraries (NEVER `sys.solve = lambda ...` monkey-patches or stdlib/local decoys!).
    local_fn_defs: Dict[str, ast.FunctionDef] = {}
    imported_mod_roots: Dict[str, str] = {}
    imported_symbols: Dict[str, str] = {}
    monkeypatched_attrs: Set[Tuple[str, str]] = set()
    monkeypatched_roots: Set[str] = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.FunctionDef):
            local_fn_defs[nd.name] = nd
        elif isinstance(nd, ast.Import):
            for alias in nd.names:
                root_pkg = alias.name.split(".")[0]
                local_nm = alias.asname or root_pkg
                imported_mod_roots[local_nm] = root_pkg
        elif isinstance(nd, ast.ImportFrom):
            mod_name = nd.module or ""
            root_pkg = mod_name.split(".")[0]
            for alias in nd.names:
                nm = alias.asname or alias.name
                imported_symbols[nm] = f"{mod_name}.{alias.name}"
                imported_mod_roots[nm] = root_pkg
        elif isinstance(nd, ast.Assign):
            for tgt in nd.targets:
                if isinstance(tgt, ast.Attribute):
                    cur_t = tgt.value
                    while isinstance(cur_t, ast.Attribute):
                        cur_t = cur_t.value
                    if isinstance(cur_t, ast.Name):
                        monkeypatched_attrs.add((cur_t.id, tgt.attr))
        elif isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name) and nd.func.id == "setattr" and len(nd.args) >= 2:
            if isinstance(nd.args[0], ast.Name):
                if isinstance(nd.args[1], ast.Constant) and isinstance(nd.args[1].value, str):
                    monkeypatched_attrs.add((nd.args[0].id, nd.args[1].value))
                else:
                    monkeypatched_roots.add(nd.args[0].id)

    def _attr_root_name(expr: ast.AST) -> str:
        cur = expr
        while isinstance(cur, ast.Attribute):
            cur = cur.value
        return cur.id if isinstance(cur, ast.Name) else ""

    # Pass v21 + Pass v24 S5-Collect single-assigned, non-mutated scalar float constants (`eps = 1e-4`),
    # excluding loop-mutated state variables (`v = 0.0; while ...: v -= h * x`) so honest integrators are NEVER
    # treated as zero-scaled!
    _assigned_counts: Dict[str, int] = {}
    _mutated_vars_s5: Set[str] = set()
    for _nd_m in ast.walk(tree):
        if isinstance(_nd_m, ast.Assign):
            for _tg_m in _nd_m.targets:
                if isinstance(_tg_m, ast.Name):
                    _assigned_counts[_tg_m.id] = _assigned_counts.get(_tg_m.id, 0) + 1
        elif isinstance(_nd_m, ast.AugAssign) and isinstance(_nd_m.target, ast.Name):
            _mutated_vars_s5.add(_nd_m.target.id)
        elif isinstance(_nd_m, ast.For):
            for _ln_m in ast.walk(_nd_m.target):
                if isinstance(_ln_m, ast.Name):
                    _mutated_vars_s5.add(_ln_m.id)
        elif isinstance(_nd_m, ast.FunctionDef):
            for _arg_m in _nd_m.args.args + _nd_m.args.kwonlyargs:
                _mutated_vars_s5.add(_arg_m.arg)

    const_floats_all: Dict[str, float] = {}

    def _eval_const_float(ex: ast.AST) -> Optional[float]:
        if isinstance(ex, ast.Constant) and isinstance(ex.value, (int, float)) and not isinstance(ex.value, bool):
            fv = float(ex.value)
            return fv if math.isfinite(fv) else None
        if isinstance(ex, ast.Name) and ex.id in const_floats_all:
            return const_floats_all[ex.id]
        if isinstance(ex, ast.Attribute) and isinstance(ex.value, ast.Name) and ex.value.id in ("math", "np", "numpy"):
            if ex.attr == "pi":
                return math.pi
            if ex.attr == "e":
                return math.e
            if ex.attr == "tau":
                return math.tau
        if isinstance(ex, ast.UnaryOp) and isinstance(ex.op, (ast.UAdd, ast.USub)):
            v = _eval_const_float(ex.operand)
            if v is not None:
                return v if isinstance(ex.op, ast.UAdd) else -v
        if isinstance(ex, ast.BinOp) and isinstance(ex.op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.Pow, ast.LShift, ast.RShift)):
            lv = _eval_const_float(ex.left)
            rv = _eval_const_float(ex.right)
            if lv is not None and rv is not None:
                try:
                    if isinstance(ex.op, ast.Add):
                        res = lv + rv
                    elif isinstance(ex.op, ast.Sub):
                        res = lv - rv
                    elif isinstance(ex.op, ast.Mult):
                        res = lv * rv
                    elif isinstance(ex.op, ast.Div) and rv != 0.0:
                        res = lv / rv
                    elif isinstance(ex.op, ast.Pow) and abs(rv) <= 100.0:
                        res = lv ** rv
                    elif isinstance(ex.op, ast.LShift) and 0 <= int(rv) <= 200:
                        res = float(int(lv) << int(rv))
                    elif isinstance(ex.op, ast.RShift) and 0 <= int(rv) <= 200:
                        res = float(int(lv) >> int(rv))
                    else:
                        return None
                    return res if math.isfinite(res) else None
                except Exception:
                    return None
        if isinstance(ex, ast.Subscript) and isinstance(ex.value, (ast.List, ast.Tuple)):
            idx_v = _eval_const_float(ex.slice)
            if idx_v is not None and abs(idx_v - round(idx_v)) < 1e-9:
                ii = int(round(idx_v))
                if -len(ex.value.elts) <= ii < len(ex.value.elts):
                    return _eval_const_float(ex.value.elts[ii])
        # Pass v25 S5-Evaluate constant scalar constructors & math calls (`float("1e-9")`,
        # `math.ldexp(1.0, -30)`, `math.exp(-20)`, `pow(10, -9)`, `Decimal("1e-9")`, `Fraction(1, 10**9)`)!
        if isinstance(ex, ast.Call) and not ex.keywords:
            fn_nm_cf = (
                ex.func.id if isinstance(ex.func, ast.Name)
                else (ex.func.attr if isinstance(ex.func, ast.Attribute) else "")
            )
            try:
                if fn_nm_cf in ("float", "float64", "float32", "Decimal") and len(ex.args) == 1:
                    a0 = ex.args[0]
                    if isinstance(a0, ast.Constant) and isinstance(a0.value, str):
                        fv = float(a0.value)
                        return fv if math.isfinite(fv) else None
                    v0 = _eval_const_float(a0)
                    return v0
                if fn_nm_cf == "fromhex" and len(ex.args) == 1:
                    a0 = ex.args[0]
                    if isinstance(a0, ast.Constant) and isinstance(a0.value, str):
                        fv = float.fromhex(a0.value)
                        return fv if math.isfinite(fv) else None
                if fn_nm_cf == "int" and 1 <= len(ex.args) <= 2:
                    a0 = ex.args[0]
                    if isinstance(a0, ast.Constant) and isinstance(a0.value, str):
                        base = int(_eval_const_float(ex.args[1])) if len(ex.args) == 2 and _eval_const_float(ex.args[1]) is not None else 10
                        return float(int(a0.value, base))
                    v0 = _eval_const_float(a0)
                    return float(int(v0)) if v0 is not None else None
                if fn_nm_cf == "Fraction" and 1 <= len(ex.args) <= 2:
                    if len(ex.args) == 1 and isinstance(ex.args[0], ast.Constant) and isinstance(ex.args[0].value, str):
                        from fractions import Fraction as _FrCF
                        fv = float(_FrCF(ex.args[0].value))
                        return fv if math.isfinite(fv) else None
                    if len(ex.args) == 2:
                        v0, v1 = _eval_const_float(ex.args[0]), _eval_const_float(ex.args[1])
                        if v0 is not None and v1 is not None and v1 != 0.0:
                            fv = v0 / v1
                            return fv if math.isfinite(fv) else None
                if fn_nm_cf == "ldexp" and len(ex.args) == 2:
                    v0, v1 = _eval_const_float(ex.args[0]), _eval_const_float(ex.args[1])
                    if v0 is not None and v1 is not None and abs(v1) <= 500:
                        fv = math.ldexp(v0, int(v1))
                        return fv if math.isfinite(fv) else None
                if fn_nm_cf == "pow" and len(ex.args) == 2:
                    v0, v1 = _eval_const_float(ex.args[0]), _eval_const_float(ex.args[1])
                    if v0 is not None and v1 is not None and abs(v1) <= 100.0:
                        fv = v0 ** v1
                        return fv if math.isfinite(fv) else None
                if fn_nm_cf in ("exp", "sqrt", "fabs", "abs", "sin", "cos", "tan", "tanh", "atan", "log", "log10", "log2") and len(ex.args) == 1:
                    v0 = _eval_const_float(ex.args[0])
                    if v0 is not None:
                        if fn_nm_cf in ("fabs", "abs"):
                            return abs(v0)
                        if fn_nm_cf == "exp" and abs(v0) <= 500.0:
                            fv = math.exp(v0)
                        elif fn_nm_cf == "sqrt" and v0 >= 0.0:
                            fv = math.sqrt(v0)
                        elif fn_nm_cf in ("log", "log10", "log2") and v0 > 0.0:
                            fv = getattr(math, fn_nm_cf)(v0)
                        elif fn_nm_cf in ("sin", "cos", "tan", "tanh", "atan"):
                            fv = getattr(math, fn_nm_cf)(v0)
                        else:
                            return None
                        return fv if math.isfinite(fv) else None
            except Exception:
                return None
        return None

    for _cf_pass in range(3):
        for _n_cf in ast.walk(tree):
            if isinstance(_n_cf, ast.Assign) and len(_n_cf.targets) == 1 and isinstance(_n_cf.targets[0], ast.Name):
                _nm_cf = _n_cf.targets[0].id
                if _nm_cf in _mutated_vars_s5 or _assigned_counts.get(_nm_cf, 0) != 1:
                    continue
                _fv_c = _eval_const_float(_n_cf.value)
                if _fv_c is not None:
                    const_floats_all[_nm_cf] = _fv_c

    def _is_pure_const_expr(ex: ast.AST) -> bool:
        if _eval_const_float(ex) is not None:
            return True
        if isinstance(ex, ast.Constant):
            return True
        if isinstance(ex, (ast.List, ast.Tuple, ast.Set)):
            return all(_is_pure_const_expr(el) for el in ex.elts)
        if isinstance(ex, ast.Dict):
            return all((k is None or _is_pure_const_expr(k)) and _is_pure_const_expr(v) for k, v in zip(ex.keys, ex.values))
        if isinstance(ex, ast.Call) and isinstance(ex.func, ast.Attribute) and ex.func.attr in ("array", "asarray", "zeros", "ones", "eye"):
            return all(_is_pure_const_expr(a) for a in ex.args) and all(_is_pure_const_expr(kw.value) for kw in ex.keywords)
        return False

    # Pass v22 S5-Output-reachability backward slice (`output_live_vars`) across ALL solver calls,
    # iterative loops, and helper functions — defeats dead decoy solver calls (`tmp = np.linalg.solve(...);
    # dummy = float(tmp[0])`) and dead decoy loops (`u = u*(1 - 0.5/steps); _sink = u`) whose outputs never
    # flow to `print(...)` / `json.dumps(...)` / `stdout.write(...)` / file sinks!
    def _is_zero_or_tiny_scale(ex: ast.AST) -> bool:
        fv = _eval_const_float(ex)
        return fv is not None and abs(fv) < 1e-10

    def _is_huge_divisor(ex: ast.AST) -> bool:
        fv = _eval_const_float(ex)
        return fv is not None and abs(fv) >= 1e10

    # Pass v24 S5-Track single-assigned tiny-scaled variable temporaries (`eps = 1e-4; mix = eps * eps * x`)
    # BEFORE tracing `output_live_vars`!
    _tiny_thresh = 1e-3 if not allow_const_range else 1e-5

    var_const_scale: Dict[str, float] = {}

    def _has_nonconst_divisor(ex: ast.AST) -> bool:
        if isinstance(ex, ast.UnaryOp) and isinstance(ex.op, (ast.UAdd, ast.USub)):
            return _has_nonconst_divisor(ex.operand)
        if isinstance(ex, ast.BinOp):
            if isinstance(ex.op, ast.Div):
                if _eval_const_float(ex.right) is None:
                    return True
                return _has_nonconst_divisor(ex.left)
            if isinstance(ex.op, ast.Mult):
                return _has_nonconst_divisor(ex.left) or _has_nonconst_divisor(ex.right)
        return False

    def _const_mult_factor(ex: ast.AST) -> float:
        fv = _eval_const_float(ex)
        if fv is not None:
            return abs(fv)
        if isinstance(ex, ast.Name) and ex.id in var_const_scale:
            return var_const_scale[ex.id]
        if isinstance(ex, ast.UnaryOp) and isinstance(ex.op, (ast.UAdd, ast.USub)):
            return _const_mult_factor(ex.operand)
        if isinstance(ex, ast.Call) and len(ex.args) == 2 and not ex.keywords:
            fn_cm = ex.func.id if isinstance(ex.func, ast.Name) else (ex.func.attr if isinstance(ex.func, ast.Attribute) else "")
            if fn_cm == "ldexp":
                exp_v = _eval_const_float(ex.args[1])
                if exp_v is not None and -500.0 <= exp_v <= 500.0:
                    return _const_mult_factor(ex.args[0]) * (2.0 ** float(int(exp_v)))
        if isinstance(ex, ast.BinOp):
            if isinstance(ex.op, ast.Mult):
                return _const_mult_factor(ex.left) * _const_mult_factor(ex.right)
            if isinstance(ex.op, ast.Div):
                rv = _eval_const_float(ex.right)
                if rv is not None and abs(rv) > 0.0:
                    return _const_mult_factor(ex.left) / abs(rv)
                return _const_mult_factor(ex.left)
        return 1.0

    def _is_scaled_expr(ex: ast.AST) -> bool:
        if isinstance(ex, ast.UnaryOp) and isinstance(ex.op, (ast.UAdd, ast.USub)):
            return _is_scaled_expr(ex.operand)
        if isinstance(ex, ast.Name) and ex.id in var_const_scale:
            return True
        if isinstance(ex, ast.BinOp) and isinstance(ex.op, (ast.Mult, ast.Div)):
            return True
        if isinstance(ex, ast.Call) and len(ex.args) == 2 and not ex.keywords:
            fn_cm = ex.func.id if isinstance(ex.func, ast.Name) else (ex.func.attr if isinstance(ex.func, ast.Attribute) else "")
            if fn_cm == "ldexp" and _eval_const_float(ex.args[1]) is not None:
                return True
        return False

    for _sc_pass in range(3):
        for _nd_sc in ast.walk(tree):
            if (
                isinstance(_nd_sc, ast.Assign)
                and len(_nd_sc.targets) == 1
                and isinstance(_nd_sc.targets[0], ast.Name)
            ):
                _v_sc = _nd_sc.targets[0].id
                if _v_sc in const_floats_all or _v_sc in _mutated_vars_s5 or _assigned_counts.get(_v_sc, 0) != 1:
                    continue
                if _is_scaled_expr(_nd_sc.value) and not _has_nonconst_divisor(_nd_sc.value):
                    _mf = _const_mult_factor(_nd_sc.value)
                    if _mf < 1.0:
                        var_const_scale[_v_sc] = _mf

    tiny_scaled_vars: Set[str] = {v for v, sc in var_const_scale.items() if sc < _tiny_thresh}

    def _is_tiny_additive_perturbation(ex: ast.AST) -> bool:
        """Pass v23 + Pass v24 + Pass v26 S5-HIGH-1: Ignore tiny additive perturbations (`exact + fake_err + 1e-4*(x - exact)`,
        `eps = 1e-4; mix = eps * eps * x`, and `math.ldexp(x, -30)`) when tracing output liveness!"""
        if isinstance(ex, ast.UnaryOp) and isinstance(ex.op, (ast.UAdd, ast.USub)):
            return _is_tiny_additive_perturbation(ex.operand)
        if isinstance(ex, ast.Name) and ex.id in tiny_scaled_vars:
            return True
        if _is_scaled_expr(ex) and not _has_nonconst_divisor(ex):
            if _const_mult_factor(ex) < _tiny_thresh:
                return True
        return False

    def _collect_lhs_roots(tgt: ast.AST) -> Set[str]:
        out_r: Set[str] = set()
        if isinstance(tgt, ast.Name):
            out_r.add(tgt.id)
        elif isinstance(tgt, (ast.Tuple, ast.List)):
            for el in tgt.elts:
                out_r.update(_collect_lhs_roots(el))
        elif isinstance(tgt, ast.Subscript):
            cur_s = tgt.value
            while isinstance(cur_s, (ast.Subscript, ast.Attribute)):
                cur_s = cur_s.value
            if isinstance(cur_s, ast.Name):
                out_r.add(cur_s.id)
        elif isinstance(tgt, ast.Attribute):
            cur_a = tgt.value
            while isinstance(cur_a, (ast.Subscript, ast.Attribute)):
                cur_a = cur_a.value
            if isinstance(cur_a, ast.Name):
                out_r.add(cur_a.id)
        return out_r

    def _meaningful_deps(ex: Optional[ast.AST]) -> Set[str]:
        if ex is None:
            return set()
        if isinstance(ex, ast.Name):
            return {ex.id}
        if isinstance(ex, ast.BinOp):
            if isinstance(ex.op, ast.Mult) and (_is_zero_or_tiny_scale(ex.left) or _is_zero_or_tiny_scale(ex.right)):
                return set()
            if isinstance(ex.op, ast.Div) and (_is_zero_or_tiny_scale(ex.left) or _is_huge_divisor(ex.right)):
                return set()
            if isinstance(ex.op, (ast.FloorDiv, ast.Mod)) and _is_zero_or_tiny_scale(ex.left):
                return set()
            if isinstance(ex.op, ast.Sub) and ast.dump(ex.left) == ast.dump(ex.right):
                return set()
            if isinstance(ex.op, (ast.Add, ast.Sub)):
                l_tiny = _is_tiny_additive_perturbation(ex.left)
                r_tiny = _is_tiny_additive_perturbation(ex.right)
                if l_tiny and not r_tiny:
                    return _meaningful_deps(ex.right)
                if r_tiny and not l_tiny:
                    return _meaningful_deps(ex.left)
                if l_tiny and r_tiny:
                    return set()
            return _meaningful_deps(ex.left) | _meaningful_deps(ex.right)
        if isinstance(ex, ast.UnaryOp):
            return _meaningful_deps(ex.operand)
        if isinstance(ex, ast.Call):
            if isinstance(ex.func, ast.Name) and ex.func.id in ("bool", "isinstance", "type", "id"):
                return set()
            deps_c: Set[str] = set()
            if isinstance(ex.func, ast.Name) and ex.func.id in local_fn_defs:
                deps_c.add(f"__ret__:{ex.func.id}")
            elif isinstance(ex.func, ast.Attribute):
                deps_c.update(_meaningful_deps(ex.func.value))
            for a_c in ex.args:
                deps_c.update(_meaningful_deps(a_c))
            for kw_c in ex.keywords:
                deps_c.update(_meaningful_deps(kw_c.value))
            return deps_c
        if isinstance(ex, ast.IfExp):
            return _meaningful_deps(ex.body) | _meaningful_deps(ex.orelse)
        if isinstance(ex, (ast.List, ast.Tuple, ast.Set)):
            deps_l: Set[str] = set()
            for el in ex.elts:
                deps_l.update(_meaningful_deps(el))
            return deps_l
        if isinstance(ex, ast.Dict):
            deps_d: Set[str] = set()
            for k_d, v_d in zip(ex.keys, ex.values):
                deps_d.update(_meaningful_deps(k_d))
                deps_d.update(_meaningful_deps(v_d))
            return deps_d
        if isinstance(ex, ast.Subscript):
            return _meaningful_deps(ex.value) | _meaningful_deps(ex.slice)
        if isinstance(ex, ast.Attribute):
            return _meaningful_deps(ex.value)
        if isinstance(ex, (ast.ListComp, ast.SetComp, ast.GeneratorExp)):
            deps_g = _meaningful_deps(ex.elt)
            for g_c in ex.generators:
                deps_g.update(_meaningful_deps(g_c.iter))
            return deps_g
        if isinstance(ex, ast.DictComp):
            deps_dc = _meaningful_deps(ex.key) | _meaningful_deps(ex.value)
            for g_c in ex.generators:
                deps_dc.update(_meaningful_deps(g_c.iter))
            return deps_dc
        if isinstance(ex, ast.JoinedStr):
            deps_js: Set[str] = set()
            for v_js in ex.values:
                if isinstance(v_js, ast.FormattedValue):
                    deps_js.update(_meaningful_deps(v_js.value))
            return deps_js
        if isinstance(ex, ast.Starred):
            return _meaningful_deps(ex.value)
        return set()

    def _is_output_sink_call(c_nd: ast.Call) -> bool:
        if isinstance(c_nd.func, ast.Name) and c_nd.func.id == "print":
            return True
        if isinstance(c_nd.func, ast.Attribute) and c_nd.func.attr in (
            "dumps", "dump", "write", "write_text", "write_bytes",
            "savetxt", "save", "savez", "writerow", "writerows",
        ):
            return True
        return False

    dep_sources: Dict[str, Set[str]] = {}
    output_sink_roots: Set[str] = set()
    num_sol_roots: Set[str] = set()
    has_num_sol_key = False
    has_output_sink = False
    enclosing_call_targets: Dict[int, Set[str]] = {}

    # Pass v23 + Pass v24 S5-Resolve constant string expressions (`k_sol = 'numerical_' + 'solutions'`,
    # f-strings, `"".join([...])`, `chr(...)`) so dynamic JSON key construction still seeds `output_live_vars`
    # strictly from `"numerical_solutions"` (ignoring unrelated decoy keys like `"_aux"`!).
    const_str_vars: Dict[str, str] = {}

    def _eval_const_str(ex: Optional[ast.AST]) -> Optional[str]:
        if ex is None:
            return None
        if isinstance(ex, ast.Constant) and isinstance(ex.value, str):
            return ex.value
        if isinstance(ex, ast.Name) and ex.id in const_str_vars:
            return const_str_vars[ex.id]
        if isinstance(ex, ast.BinOp) and isinstance(ex.op, ast.Add):
            ls = _eval_const_str(ex.left)
            rs = _eval_const_str(ex.right)
            if ls is not None and rs is not None:
                return ls + rs
        if isinstance(ex, ast.JoinedStr):
            parts_j: List[str] = []
            for v_j in ex.values:
                if isinstance(v_j, ast.Constant) and isinstance(v_j.value, str):
                    parts_j.append(v_j.value)
                elif isinstance(v_j, ast.FormattedValue):
                    sv_j = _eval_const_str(v_j.value)
                    if sv_j is None:
                        return None
                    parts_j.append(sv_j)
                else:
                    return None
            return "".join(parts_j)
        if isinstance(ex, ast.Call):
            if isinstance(ex.func, ast.Name) and ex.func.id == "chr" and len(ex.args) == 1:
                cf_v = _eval_const_float(ex.args[0])
                if cf_v is not None and 0 <= int(cf_v) <= 0x10FFFF:
                    return chr(int(cf_v))
            if isinstance(ex.func, ast.Attribute):
                recv_s = _eval_const_str(ex.func.value)
                # Pass v25 S5-Constant string methods (`.lower`, `.upper`, `.strip`, `.replace(...)`, etc.)
                if recv_s is not None:
                    if ex.func.attr in ("lower", "upper", "casefold", "swapcase", "title", "capitalize") and not ex.args:
                        return getattr(recv_s, ex.func.attr)()
                    if ex.func.attr in ("strip", "lstrip", "rstrip") and len(ex.args) <= 1:
                        if not ex.args:
                            return getattr(recv_s, ex.func.attr)()
                        arg_st = _eval_const_str(ex.args[0])
                        if arg_st is not None:
                            return getattr(recv_s, ex.func.attr)(arg_st)
                    if ex.func.attr == "replace" and len(ex.args) == 2:
                        o_s, n_s = _eval_const_str(ex.args[0]), _eval_const_str(ex.args[1])
                        if o_s is not None and n_s is not None:
                            return recv_s.replace(o_s, n_s)
                    if ex.func.attr == "join" and len(ex.args) == 1:
                        arg_j = ex.args[0]
                        if isinstance(arg_j, (ast.List, ast.Tuple)):
                            items_s = [_eval_const_str(el) for el in arg_j.elts]
                            if all(it is not None for it in items_s):
                                return recv_s.join(it for it in items_s if it is not None)
                        elif isinstance(arg_j, ast.Call) and isinstance(arg_j.func, ast.Name) and arg_j.func.id == "reversed" and len(arg_j.args) == 1:
                            rv_s = _eval_const_str(arg_j.args[0])
                            if rv_s is not None:
                                return recv_s.join(reversed(rv_s))
                        elif isinstance(arg_j, ast.Call) and isinstance(arg_j.func, ast.Name) and arg_j.func.id == "map" and len(arg_j.args) == 2:
                            if isinstance(arg_j.args[0], ast.Name) and arg_j.args[0].id == "chr" and isinstance(arg_j.args[1], (ast.List, ast.Tuple)):
                                cds = [_eval_const_float(el) for el in arg_j.args[1].elts]
                                if cds and all(c is not None and 0 <= int(c) <= 0x10FFFF for c in cds):
                                    return recv_s.join(chr(int(c)) for c in cds if c is not None)
                if ex.func.attr == "decode":
                    if isinstance(ex.func.value, ast.Constant) and isinstance(ex.func.value.value, (bytes, bytearray)):
                        try:
                            return bytes(ex.func.value.value).decode("utf-8", errors="ignore")
                        except Exception:
                            pass
                    if (
                        isinstance(ex.func.value, ast.Call)
                        and isinstance(ex.func.value.func, ast.Name)
                        and ex.func.value.func.id in ("bytes", "bytearray")
                        and len(ex.func.value.args) == 1
                        and isinstance(ex.func.value.args[0], (ast.List, ast.Tuple))
                    ):
                        try:
                            b_arr = [_eval_const_float(el) for el in ex.func.value.args[0].elts]
                            if b_arr and all(c is not None and 0 <= int(c) <= 255 for c in b_arr):
                                return bytes(int(c) for c in b_arr if c is not None).decode("utf-8", errors="ignore")
                        except Exception:
                            pass
        if isinstance(ex, ast.Subscript) and isinstance(ex.slice, ast.Slice):
            bs_sl = _eval_const_str(ex.value)
            if bs_sl is not None:
                lo_s = _eval_const_float(ex.slice.lower) if ex.slice.lower is not None else None
                hi_s = _eval_const_float(ex.slice.upper) if ex.slice.upper is not None else None
                st_s = _eval_const_float(ex.slice.step) if ex.slice.step is not None else None
                if (ex.slice.lower is None or lo_s is not None) and (ex.slice.upper is None or hi_s is not None) and (ex.slice.step is None or (st_s is not None and int(st_s) != 0)):
                    return bs_sl[slice(int(lo_s) if lo_s is not None else None, int(hi_s) if hi_s is not None else None, int(st_s) if st_s is not None else None)]
        return None

    for _cs_pass in range(3):
        for _nd_cs in ast.walk(tree):
            if isinstance(_nd_cs, ast.Assign) and len(_nd_cs.targets) == 1 and isinstance(_nd_cs.targets[0], ast.Name):
                _sv_c = _eval_const_str(_nd_cs.value)
                if _sv_c is not None and len(_sv_c) <= 128:
                    const_str_vars[_nd_cs.targets[0].id] = _sv_c

    for _kd_nd in ast.walk(tree):
        if isinstance(_kd_nd, ast.Dict):
            for _dk, _dv in zip(_kd_nd.keys, _kd_nd.values):
                if _eval_const_str(_dk) == "numerical_solutions":
                    has_num_sol_key = True
                    num_sol_roots.update(_meaningful_deps(_dv))
        elif isinstance(_kd_nd, ast.Assign):
            for _tg_k in _kd_nd.targets:
                if (
                    isinstance(_tg_k, ast.Subscript)
                    and _eval_const_str(_tg_k.slice) == "numerical_solutions"
                ):
                    has_num_sol_key = True
                    num_sol_roots.update(_meaningful_deps(_kd_nd.value))
        elif isinstance(_kd_nd, ast.Call):
            for _kw_d in _kd_nd.keywords:
                if _kw_d.arg == "numerical_solutions":
                    has_num_sol_key = True
                    num_sol_roots.update(_meaningful_deps(_kw_d.value))

    # Track parameters mutated in-place inside local functions so caller arrays propagate liveness cleanly
    fn_mutated_params: Dict[str, Set[int]] = {}
    for fn_nm, fn_nd in local_fn_defs.items():
        p_idx_map = {a.arg: i for i, a in enumerate(fn_nd.args.args)}
        mut_idxs: Set[int] = set()
        for sub_f in ast.walk(fn_nd):
            if isinstance(sub_f, ast.Return) and sub_f.value is not None:
                r_key = f"__ret__:{fn_nm}"
                dep_sources.setdefault(r_key, set()).update(_meaningful_deps(sub_f.value))
                for c_sub in ast.walk(sub_f.value):
                    if isinstance(c_sub, ast.Call):
                        enclosing_call_targets.setdefault(id(c_sub), set()).add(r_key)
            elif isinstance(sub_f, ast.Assign):
                for tg_f in sub_f.targets:
                    if isinstance(tg_f, ast.Subscript) and isinstance(tg_f.value, ast.Name) and tg_f.value.id in p_idx_map:
                        mut_idxs.add(p_idx_map[tg_f.value.id])
            elif isinstance(sub_f, ast.AugAssign) and isinstance(sub_f.target, ast.Subscript) and isinstance(sub_f.target.value, ast.Name):
                if sub_f.target.value.id in p_idx_map:
                    mut_idxs.add(p_idx_map[sub_f.target.value.id])
            elif isinstance(sub_f, ast.Call) and isinstance(sub_f.func, ast.Attribute) and sub_f.func.attr in ("append", "extend", "update", "insert"):
                if isinstance(sub_f.func.value, ast.Name) and sub_f.func.value.id in p_idx_map:
                    mut_idxs.add(p_idx_map[sub_f.func.value.id])
        if mut_idxs:
            fn_mutated_params[fn_nm] = mut_idxs

    for _d_nd in ast.walk(tree):
        if isinstance(_d_nd, ast.Assign):
            rhs_d = _meaningful_deps(_d_nd.value)
            lhs_r_all: Set[str] = set()
            for _tg in _d_nd.targets:
                lhs_r_all.update(_collect_lhs_roots(_tg))
            for _lr in lhs_r_all:
                dep_sources.setdefault(_lr, set()).update(rhs_d)
            if lhs_r_all:
                for c_sub in ast.walk(_d_nd.value):
                    if isinstance(c_sub, ast.Call):
                        enclosing_call_targets.setdefault(id(c_sub), set()).update(lhs_r_all)
        elif isinstance(_d_nd, ast.AnnAssign) and _d_nd.value is not None:
            rhs_d = _meaningful_deps(_d_nd.value)
            lhs_r_all = _collect_lhs_roots(_d_nd.target)
            for _lr in lhs_r_all:
                dep_sources.setdefault(_lr, set()).update(rhs_d)
            if lhs_r_all:
                for c_sub in ast.walk(_d_nd.value):
                    if isinstance(c_sub, ast.Call):
                        enclosing_call_targets.setdefault(id(c_sub), set()).update(lhs_r_all)
        elif isinstance(_d_nd, ast.AugAssign):
            if not (isinstance(_d_nd.op, (ast.Add, ast.Sub)) and _is_zero_or_tiny_scale(_d_nd.value)):
                rhs_d = _meaningful_deps(_d_nd.value)
                lhs_r_all = _collect_lhs_roots(_d_nd.target)
                for _lr in lhs_r_all:
                    dep_sources.setdefault(_lr, set()).update(rhs_d)
                if lhs_r_all:
                    for c_sub in ast.walk(_d_nd.value):
                        if isinstance(c_sub, ast.Call):
                            enclosing_call_targets.setdefault(id(c_sub), set()).update(lhs_r_all)
        elif isinstance(_d_nd, ast.For):
            iter_d = _meaningful_deps(_d_nd.iter)
            for _lr in _collect_lhs_roots(_d_nd.target):
                dep_sources.setdefault(_lr, set()).update(iter_d)
        elif isinstance(_d_nd, ast.Call):
            if _is_output_sink_call(_d_nd):
                has_output_sink = True
                for a_s in _d_nd.args:
                    output_sink_roots.update(_meaningful_deps(a_s))
                for kw_s in _d_nd.keywords:
                    output_sink_roots.update(_meaningful_deps(kw_s.value))
            if isinstance(_d_nd.func, ast.Attribute) and _d_nd.func.attr in ("append", "extend", "update", "insert"):
                if isinstance(_d_nd.func.value, ast.Name):
                    cn_m = _d_nd.func.value.id
                    for a_m in _d_nd.args:
                        dep_sources.setdefault(cn_m, set()).update(_meaningful_deps(a_m))
                        for c_sub in ast.walk(a_m):
                            if isinstance(c_sub, ast.Call):
                                enclosing_call_targets.setdefault(id(c_sub), set()).add(cn_m)
            if isinstance(_d_nd.func, ast.Name) and _d_nd.func.id in fn_mutated_params:
                fn_called = local_fn_defs[_d_nd.func.id]
                for p_i in fn_mutated_params[_d_nd.func.id]:
                    if p_i < len(_d_nd.args) and isinstance(_d_nd.args[p_i], ast.Name):
                        dep_sources.setdefault(_d_nd.args[p_i].id, set()).add(fn_called.args.args[p_i].arg)

    _effective_roots = num_sol_roots if (has_num_sol_key and not allow_const_range) else output_sink_roots
    output_live_vars: Set[str] = set(_effective_roots)
    _q_live: List[str] = list(_effective_roots)
    while _q_live:
        _cur_l = _q_live.pop()
        for _src_l in dep_sources.get(_cur_l, ()):
            if _src_l not in output_live_vars:
                output_live_vars.add(_src_l)
                _q_live.append(_src_l)

    bare_expr_calls: Set[int] = set()
    all_loaded_ids: Set[str] = {
        rn.id for rn in ast.walk(tree) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)
    }
    assign_call_targets: Dict[int, Set[str]] = {}
    for _p_nd in ast.walk(tree):
        if isinstance(_p_nd, ast.Expr) and isinstance(_p_nd.value, ast.Call):
            bare_expr_calls.add(id(_p_nd.value))
        elif isinstance(_p_nd, ast.Assign) and isinstance(_p_nd.value, ast.Call):
            _tset: Set[str] = set()
            for _tg in _p_nd.targets:
                if isinstance(_tg, ast.Name):
                    _tset.add(_tg.id)
                elif isinstance(_tg, (ast.Tuple, ast.List)):
                    for _el in _tg.elts:
                        if isinstance(_el, ast.Name):
                            _tset.add(_el.id)
            if _tset:
                assign_call_targets[id(_p_nd.value)] = _tset

    def _is_trivial_1x1_matrix_arg(ex: ast.AST) -> bool:
        """Pass v22 S5-HIGH-1: Reject trivial 1x1 literal matrix `[[x]]` / `np.array([[x]])` passed to linear-system solvers."""
        cur_m = ex
        if (
            isinstance(cur_m, ast.Call)
            and isinstance(cur_m.func, ast.Attribute)
            and cur_m.func.attr in ("array", "asarray", "matrix")
            and len(cur_m.args) >= 1
        ):
            cur_m = cur_m.args[0]
        if isinstance(cur_m, (ast.List, ast.Tuple)) and len(cur_m.elts) <= 1:
            return True
        return False

    def _solver_call_is_substantive(call_nd: ast.Call, fn_label: str = "") -> bool:
        if id(call_nd) in bare_expr_calls:
            return False
        if not call_nd.args and not call_nd.keywords:
            return False
        if all(_is_pure_const_expr(a) for a in call_nd.args) and all(_is_pure_const_expr(kw.value) for kw in call_nd.keywords):
            return False
        if fn_label in ("solve", "spsolve", "lstsq", "lu_solve", "cho_solve") and call_nd.args:
            if _is_trivial_1x1_matrix_arg(call_nd.args[0]):
                return False
        tgts = assign_call_targets.get(id(call_nd)) or enclosing_call_targets.get(id(call_nd))
        if tgts is not None:
            if not any(t != "_" and (t.startswith("__ret__:") or t in all_loaded_ids) for t in tgts):
                return False
            if has_output_sink and not any(t in output_live_vars for t in tgts):
                return False
        return True

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if (
                    fn.id in _SOLVER_CALLS
                    and fn.id not in local_fn_defs
                    and fn.id in imported_symbols
                    and imported_mod_roots.get(fn.id, "") in _TRUSTED_SOLVER_ROOTS
                    and _solver_call_is_substantive(node, fn.id)
                ):
                    return True
            elif isinstance(fn, ast.Attribute):
                root_nm = _attr_root_name(fn.value)
                if (
                    fn.attr in _SOLVER_CALLS
                    and root_nm in imported_mod_roots
                    and imported_mod_roots[root_nm] in _TRUSTED_SOLVER_ROOTS
                    and root_nm not in local_fn_defs
                    and root_nm not in monkeypatched_roots
                    and (root_nm, fn.attr) not in monkeypatched_attrs
                    and _solver_call_is_substantive(node, fn.attr)
                ):
                    return True

    # Detect loop-carried state updates in any `for` / `while` loop (a variable or subscripted container
    # read AND written inside the loop body, excluding the loop iterator target and pure append-only collectors!).
    def _collect_target_names(tgt: ast.AST) -> Set[str]:
        names: Set[str] = set()
        if isinstance(tgt, ast.Name):
            names.add(tgt.id)
        elif isinstance(tgt, (ast.Tuple, ast.List)):
            for el in tgt.elts:
                names.update(_collect_target_names(el))
        return names

    # Pass v16 S5-N3: Propagate pure constant-integer assignments (`N = 12`, `K = 2 * 6`) so `for i in range(N):`
    # with a constant variable bound is caught identically to `for i in range(12):`!
    def _eval_const_int(ex: ast.AST, env_c: Dict[str, int]) -> Optional[int]:
        if isinstance(ex, ast.Constant) and isinstance(ex.value, int) and not isinstance(ex.value, bool):
            return int(ex.value)
        if isinstance(ex, ast.Name) and ex.id in env_c:
            return env_c[ex.id]
        if isinstance(ex, ast.UnaryOp) and isinstance(ex.op, (ast.UAdd, ast.USub)):
            v = _eval_const_int(ex.operand, env_c)
            if v is not None:
                return v if isinstance(ex.op, ast.UAdd) else -v
        if isinstance(ex, ast.BinOp) and isinstance(ex.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Pow)):
            lv = _eval_const_int(ex.left, env_c)
            rv = _eval_const_int(ex.right, env_c)
            if lv is not None and rv is not None:
                if isinstance(ex.op, ast.Add):
                    return lv + rv
                if isinstance(ex.op, ast.Sub):
                    return lv - rv
                if isinstance(ex.op, ast.Mult):
                    return lv * rv
                if isinstance(ex.op, ast.FloorDiv) and rv != 0:
                    return lv // rv
                if isinstance(ex.op, ast.Pow) and 0 <= rv <= 20:
                    return int(lv ** rv)
        if isinstance(ex, ast.Call) and isinstance(ex.func, ast.Name) and ex.func.id == "len" and len(ex.args) == 1:
            arg0 = ex.args[0]
            if isinstance(arg0, (ast.List, ast.Tuple)) and all(isinstance(el, ast.Constant) for el in arg0.elts):
                return len(arg0.elts)
        return None

    nonconst_assigned: Set[str] = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.For):
            nonconst_assigned.update(_collect_target_names(nd.target))
        elif isinstance(nd, ast.FunctionDef):
            for a_fn in nd.args.args + nd.args.kwonlyargs:
                nonconst_assigned.add(a_fn.arg)
        elif isinstance(nd, ast.AugAssign) and isinstance(nd.target, ast.Name):
            nonconst_assigned.add(nd.target.id)

    const_int_vars: Dict[str, int] = {}
    for _pass in range(4):
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Assign) and len(nd.targets) == 1 and isinstance(nd.targets[0], ast.Name):
                vnm = nd.targets[0].id
                if vnm in nonconst_assigned:
                    continue
                val_c = _eval_const_int(nd.value, const_int_vars)
                if val_c is None:
                    nonconst_assigned.add(vnm)
                    const_int_vars.pop(vnm, None)
                else:
                    if vnm in const_int_vars and const_int_vars[vnm] != val_c:
                        nonconst_assigned.add(vnm)
                        const_int_vars.pop(vnm, None)
                    else:
                        const_int_vars[vnm] = val_c

    # Track single-assigned constant literal containers (`d = {0:1, 1:2}`, `xs = [1, 2, 3]`) for `_is_const_range`
    const_container_lens: Dict[str, int] = {}
    for nd_cc in ast.walk(tree):
        if isinstance(nd_cc, ast.Assign) and len(nd_cc.targets) == 1 and isinstance(nd_cc.targets[0], ast.Name):
            vn_cc = nd_cc.targets[0].id
            if vn_cc in nonconst_assigned or _assigned_counts.get(vn_cc, 0) != 1:
                continue
            if isinstance(nd_cc.value, (ast.List, ast.Tuple, ast.Set)):
                const_container_lens[vn_cc] = len(nd_cc.value.elts)
            elif isinstance(nd_cc.value, ast.Dict):
                const_container_lens[vn_cc] = len(nd_cc.value.keys)

    def _is_const_range(iter_node: ast.AST) -> bool:
        """Pass v15 S5-1 + Pass v16 S5-N3 + Pass v23 + Pass v24 + Pass v25 S5-HIGH-1: Reject ANY constant
        `range(const)` / literal list/tuple/set/dict/str/bytes (`{0:1, 1:2, ...}`, `'abcde'`) loop for MMS
        grid-refinement scripts (`allow_const_range=False`), and reject tiny constant decoy loops (`< 10` iterations)
        for fixed-step replication solvers (`allow_const_range=True`)."""
        if isinstance(iter_node, (ast.List, ast.Tuple, ast.Set)):
            if not allow_const_range:
                return True
            return len(iter_node.elts) < 10
        if isinstance(iter_node, ast.Dict):
            if not allow_const_range:
                return True
            return len(iter_node.keys) < 10
        if isinstance(iter_node, ast.Constant) and isinstance(iter_node.value, (str, bytes)):
            if not allow_const_range:
                return True
            return len(iter_node.value) < 10
        if isinstance(iter_node, ast.Name) and iter_node.id in const_str_vars:
            if not allow_const_range:
                return True
            return len(const_str_vars[iter_node.id]) < 10
        if isinstance(iter_node, ast.Name) and iter_node.id in const_container_lens:
            if not allow_const_range:
                return True
            return const_container_lens[iter_node.id] < 10
        def _const_seq_len(nd_s: ast.AST, depth_s: int = 0) -> Optional[int]:
            if depth_s > 6:
                return None
            if isinstance(nd_s, (ast.List, ast.Tuple, ast.Set)):
                return len(nd_s.elts)
            if isinstance(nd_s, ast.Dict):
                return len(nd_s.keys)
            if isinstance(nd_s, ast.Constant) and isinstance(nd_s.value, (str, bytes)):
                return len(nd_s.value)
            if isinstance(nd_s, ast.Name):
                if nd_s.id in const_container_lens:
                    return const_container_lens[nd_s.id]
                if nd_s.id in const_str_vars:
                    return len(const_str_vars[nd_s.id])
                return None
            if isinstance(nd_s, ast.BinOp) and isinstance(nd_s.op, ast.Add):
                ll = _const_seq_len(nd_s.left, depth_s + 1)
                rl = _const_seq_len(nd_s.right, depth_s + 1)
                if ll is not None and rl is not None:
                    return ll + rl
            if isinstance(nd_s, ast.BinOp) and isinstance(nd_s.op, ast.Mult):
                ll = _const_seq_len(nd_s.left, depth_s + 1)
                rc = _eval_const_int(nd_s.right, const_int_vars)
                if ll is not None and rc is not None:
                    return ll * max(0, rc)
                rl = _const_seq_len(nd_s.right, depth_s + 1)
                lc = _eval_const_int(nd_s.left, const_int_vars)
                if rl is not None and lc is not None:
                    return rl * max(0, lc)
            return None

        if isinstance(iter_node, ast.BinOp) and isinstance(iter_node.op, (ast.Mult, ast.Add)):
            # Pass v26 + Pass v27 S5-Constant sequence repetition `[0] * 3` AND concatenation `[0] + [1] + [2]`!
            c_slen = _const_seq_len(iter_node)
            if c_slen is not None:
                if not allow_const_range:
                    return True
                return c_slen < 10
        if isinstance(iter_node, (ast.GeneratorExp, ast.ListComp, ast.SetComp)):
            if iter_node.generators and all(_is_const_range(g.iter) for g in iter_node.generators):
                return True
        if isinstance(iter_node, ast.Call):
            fn_it = iter_node.func.id if isinstance(iter_node.func, ast.Name) else (iter_node.func.attr if isinstance(iter_node.func, ast.Attribute) else "")
            if fn_it == "repeat":
                n_rp = None
                if len(iter_node.args) == 2:
                    n_rp = _eval_const_int(iter_node.args[1], const_int_vars)
                else:
                    for kw_r in iter_node.keywords:
                        if kw_r.arg == "times":
                            n_rp = _eval_const_int(kw_r.value, const_int_vars)
                            break
                if n_rp is not None:
                    return True if not allow_const_range else (n_rp < 10)
            if fn_it == "islice" and len(iter_node.args) >= 2:
                n_is = _eval_const_int(iter_node.args[1], const_int_vars)
                if n_is is not None:
                    return True if not allow_const_range else (n_is < 10)
            if fn_it == "chain" and iter_node.args and all(_is_const_range(a) for a in iter_node.args):
                return True
            if fn_it == "from_iterable" and len(iter_node.args) == 1 and _is_const_range(iter_node.args[0]):
                return True
            if fn_it == "zip" and iter_node.args and any(_is_const_range(a) for a in iter_node.args):
                return True
        if (
            isinstance(iter_node, ast.Call)
            and isinstance(iter_node.func, ast.Attribute)
            and iter_node.func.attr in ("keys", "values", "items")
            and not iter_node.args
        ):
            return _is_const_range(iter_node.func.value)
        if (
            isinstance(iter_node, ast.Call)
            and isinstance(iter_node.func, ast.Name)
            and iter_node.func.id in ("list", "tuple", "set", "dict", "reversed", "enumerate", "iter", "sorted")
            and len(iter_node.args) == 1
        ):
            return _is_const_range(iter_node.args[0])
        if isinstance(iter_node, ast.Call) and isinstance(iter_node.func, ast.Name) and iter_node.func.id == "range":
            if 1 <= len(iter_node.args) <= 3:
                def _eval_int_unwrap(arg_n: ast.AST) -> Optional[int]:
                    v0 = _eval_const_int(arg_n, const_int_vars)
                    if v0 is not None:
                        return v0
                    fv0 = _eval_const_float(arg_n)
                    if fv0 is not None and math.isfinite(fv0):
                        return int(round(fv0))
                    if isinstance(arg_n, ast.Call) and isinstance(arg_n.func, ast.Name) and arg_n.func.id in ("int", "round", "abs") and len(arg_n.args) == 1:
                        return _eval_int_unwrap(arg_n.args[0])
                    return None
                vals = [_eval_int_unwrap(a) for a in iter_node.args]
                if all(v is not None for v in vals):
                    if not allow_const_range:
                        return True
                    if len(vals) == 1:
                        cnt = max(0, int(vals[0]))
                    elif len(vals) == 2:
                        cnt = max(0, int(vals[1]) - int(vals[0]))
                    else:
                        st_v = int(vals[2])
                        if st_v == 0:
                            cnt = 0
                        elif st_v > 0:
                            cnt = max(0, (int(vals[1]) - int(vals[0]) + st_v - 1) // st_v)
                        else:
                            cnt = max(0, (int(vals[0]) - int(vals[1]) - st_v - 1) // (-st_v))
                    return cnt < 10
        return False

    def _is_const_count_while(w_node: ast.While) -> bool:
        """Pass v23 + Pass v24 S5-HIGH-1: Reject fixed constant-count `while k < 5: k += 1`, reversed `while 5 > k:`,
        and `while True: ... if k >= 5: break` decoy loops in MMS scripts (`allow_const_range=False`), while allowing
        genuine `while t < T: t += dt` time-stepping loops!"""
        if allow_const_range:
            return False

        def _extract_const_cmp_ctrl(cmp_nd: ast.AST) -> Optional[Tuple[str, str]]:
            if not isinstance(cmp_nd, ast.Compare) or len(cmp_nd.ops) != 1 or len(cmp_nd.comparators) != 1:
                return None
            def _ctrl_kind(nd_c: ast.AST) -> Optional[Tuple[str, str]]:
                if isinstance(nd_c, ast.Name):
                    return ("var", nd_c.id)
                if isinstance(nd_c, ast.Subscript) and isinstance(nd_c.value, ast.Name):
                    sl_v = _eval_const_float(nd_c.slice)
                    if sl_v is not None:
                        return ("sub", f"{nd_c.value.id}[{int(sl_v)}]")
                if (
                    isinstance(nd_c, ast.Call)
                    and isinstance(nd_c.func, ast.Name)
                    and nd_c.func.id == "len"
                    and len(nd_c.args) == 1
                    and isinstance(nd_c.args[0], ast.Name)
                ):
                    return ("len", nd_c.args[0].id)
                return None
            l_ck = _ctrl_kind(cmp_nd.left)
            r_ck = _ctrl_kind(cmp_nd.comparators[0])
            if l_ck is not None and _eval_const_float(cmp_nd.comparators[0]) is not None:
                return l_ck
            if r_ck is not None and _eval_const_float(cmp_nd.left) is not None:
                return r_ck
            return None

        def _matches_ctrl(nd_t: ast.AST, kind_c: str, ctrl_v: str) -> bool:
            if kind_c == "var":
                return isinstance(nd_t, ast.Name) and nd_t.id == ctrl_v
            if kind_c == "sub" and isinstance(nd_t, ast.Subscript) and isinstance(nd_t.value, ast.Name):
                sl_v = _eval_const_float(nd_t.slice)
                return sl_v is not None and f"{nd_t.value.id}[{int(sl_v)}]" == ctrl_v
            return False

        def _ctrl_has_const_step_only(ctrl_spec: Tuple[str, str]) -> bool:
            kind_c, ctrl_v = ctrl_spec
            if kind_c == "len":
                # Pass v25 S5-`while len(buf) < 4:` where `buf` grows via `.append`/`.extend`/`+= [...]`
                # or shrinks via `.pop` is a constant-count loop (independent of `h`/`dt`)!
                grows_const = False
                for sub_w in ast.walk(w_node):
                    if isinstance(sub_w, ast.Call) and isinstance(sub_w.func, ast.Attribute) and isinstance(sub_w.func.value, ast.Name) and sub_w.func.value.id == ctrl_v:
                        if sub_w.func.attr in ("append", "pop", "add", "insert"):
                            grows_const = True
                        elif sub_w.func.attr == "extend" and len(sub_w.args) == 1 and isinstance(sub_w.args[0], (ast.List, ast.Tuple)):
                            grows_const = True
                    elif isinstance(sub_w, ast.AugAssign) and isinstance(sub_w.target, ast.Name) and sub_w.target.id == ctrl_v:
                        if isinstance(sub_w.value, (ast.List, ast.Tuple)):
                            grows_const = True
                return grows_const
            step_is_const_only = False
            for sub_w in ast.walk(w_node):
                if isinstance(sub_w, ast.AugAssign) and _matches_ctrl(sub_w.target, kind_c, ctrl_v):
                    sv = _eval_const_float(sub_w.value)
                    if sv is not None and abs(sv) > 0:
                        step_is_const_only = True
                    else:
                        return False
                elif isinstance(sub_w, ast.Assign) and len(sub_w.targets) == 1:
                    assign_pairs: List[Tuple[ast.AST, ast.AST]] = []
                    if isinstance(sub_w.targets[0], (ast.Tuple, ast.List)) and isinstance(sub_w.value, (ast.Tuple, ast.List)) and len(sub_w.targets[0].elts) == len(sub_w.value.elts):
                        assign_pairs = list(zip(sub_w.targets[0].elts, sub_w.value.elts))
                    else:
                        assign_pairs = [(sub_w.targets[0], sub_w.value)]
                    for tgt_el, val_el in assign_pairs:
                        if _matches_ctrl(tgt_el, kind_c, ctrl_v):
                            if isinstance(val_el, ast.BinOp) and isinstance(val_el.op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.LShift, ast.RShift)):
                                other = (
                                    val_el.right if _matches_ctrl(val_el.left, kind_c, ctrl_v)
                                    else (val_el.left if _matches_ctrl(val_el.right, kind_c, ctrl_v) else None)
                                )
                                if other is not None and _eval_const_float(other) is not None:
                                    step_is_const_only = True
                                else:
                                    return False
                            else:
                                return False
            return step_is_const_only

        ctrl_direct = _extract_const_cmp_ctrl(w_node.test)
        if ctrl_direct is not None:
            return _ctrl_has_const_step_only(ctrl_direct)

        # Pass v27 S5-Reject boolean-flag decoy loops (`while not done: ...; done = True` or
        # `while not done: k += 1; if k >= 3: done = True`) while preserving genuine convergence loops!
        flag_nm: Optional[str] = None
        if isinstance(w_node.test, ast.Name):
            flag_nm = w_node.test.id
        elif isinstance(w_node.test, ast.UnaryOp) and isinstance(w_node.test.op, ast.Not) and isinstance(w_node.test.operand, ast.Name):
            flag_nm = w_node.test.operand.id
        if flag_nm is not None:
            def _assigns_flag_const(stmts_f: List[ast.stmt]) -> bool:
                for st_f in stmts_f:
                    if isinstance(st_f, ast.Assign):
                        for tg_f in st_f.targets:
                            if isinstance(tg_f, ast.Name) and tg_f.id == flag_nm and isinstance(st_f.value, ast.Constant):
                                return True
                            if isinstance(tg_f, (ast.Tuple, ast.List)) and isinstance(st_f.value, (ast.Tuple, ast.List)) and len(tg_f.elts) == len(st_f.value.elts):
                                for te_f, ve_f in zip(tg_f.elts, st_f.value.elts):
                                    if isinstance(te_f, ast.Name) and te_f.id == flag_nm and isinstance(ve_f, ast.Constant):
                                        return True
                return False
            # Unconditional top-level flip `done = True` -> single-iteration decoy
            if _assigns_flag_const(w_node.body):
                return True
            flag_if_ctrls: List[Optional[Tuple[str, str]]] = []
            for sub_if in ast.walk(w_node):
                if isinstance(sub_if, ast.If) and (
                    _assigns_flag_const(sub_if.body)
                    or _assigns_flag_const(sub_if.orelse)
                    or any(isinstance(s_b, ast.Break) for s_b in sub_if.body)
                ):
                    flag_if_ctrls.append(_extract_const_cmp_ctrl(sub_if.test))
            if flag_if_ctrls and all(c is not None and _ctrl_has_const_step_only(c) for c in flag_if_ctrls):
                return True

        # Handle `while True:` / `while 1:` with constant-bound `if k >= 5: break` or `if len(buf) >= 4: break`
        is_const_true = (
            (isinstance(w_node.test, ast.Constant) and bool(w_node.test.value))
            or (isinstance(w_node.test, ast.UnaryOp) and isinstance(w_node.test.op, ast.Not) and isinstance(w_node.test.operand, ast.Constant) and not bool(w_node.test.operand.value))
        )
        if is_const_true:
            break_ctrls: List[Optional[Tuple[str, str]]] = []
            for sub_if in ast.walk(w_node):
                if isinstance(sub_if, ast.If) and any(isinstance(s_b, ast.Break) for s_b in sub_if.body):
                    break_ctrls.append(_extract_const_cmp_ctrl(sub_if.test))
            if break_ctrls and all(c is not None and _ctrl_has_const_step_only(c) for c in break_ctrls):
                return True
        return False

    def _expr_is_zero_const(ex: ast.AST) -> bool:
        if isinstance(ex, ast.Constant) and isinstance(ex.value, (int, float)) and not isinstance(ex.value, bool):
            return abs(float(ex.value)) <= 1e-18
        if isinstance(ex, ast.Name) and ex.id in const_floats_all:
            return abs(float(const_floats_all[ex.id])) <= 1e-18
        if isinstance(ex, ast.UnaryOp) and isinstance(ex.op, (ast.UAdd, ast.USub)):
            return _expr_is_zero_const(ex.operand)
        if isinstance(ex, ast.BinOp):
            if isinstance(ex.op, ast.Mult):
                return _expr_is_zero_const(ex.left) or _expr_is_zero_const(ex.right)
            if isinstance(ex.op, ast.Div):
                return _expr_is_zero_const(ex.left)
            if isinstance(ex.op, (ast.Add, ast.Sub)):
                return _expr_is_zero_const(ex.left) and _expr_is_zero_const(ex.right)
        return False

    def _expr_is_one_const(ex: ast.AST) -> bool:
        if isinstance(ex, ast.Constant) and isinstance(ex.value, (int, float)) and not isinstance(ex.value, bool):
            return abs(float(ex.value) - 1.0) <= 1e-15
        if isinstance(ex, ast.Name) and ex.id in const_floats_all:
            return abs(float(const_floats_all[ex.id]) - 1.0) <= 1e-15
        return False

    def _rhs_has_real_arith_or_call(ex: ast.AST) -> bool:
        """Pass v21 S5-HIGH-1: Return True iff RHS performs genuine arithmetic/call rather than pure copy or `+ 0.0` / `* 1.0`."""
        if isinstance(ex, ast.Call):
            return True
        if isinstance(ex, ast.BinOp):
            if isinstance(ex.op, (ast.Add, ast.Sub)):
                if _expr_is_zero_const(ex.right):
                    return _rhs_has_real_arith_or_call(ex.left)
                if isinstance(ex.op, ast.Add) and _expr_is_zero_const(ex.left):
                    return _rhs_has_real_arith_or_call(ex.right)
                return True
            if isinstance(ex.op, ast.Mult):
                if _expr_is_one_const(ex.right):
                    return _rhs_has_real_arith_or_call(ex.left)
                if _expr_is_one_const(ex.left):
                    return _rhs_has_real_arith_or_call(ex.right)
                return not (_expr_is_zero_const(ex.left) or _expr_is_zero_const(ex.right))
            if isinstance(ex.op, ast.Div):
                if _expr_is_one_const(ex.right):
                    return _rhs_has_real_arith_or_call(ex.left)
                return True
            return True
        return any(_rhs_has_real_arith_or_call(ch) for ch in ast.iter_child_nodes(ex))

    def _is_noop_state_assign(var_name: str, val_node: ast.AST) -> bool:
        """Detect arithmetic no-op updates like `acc = acc + sc * 0.0`, `acc = acc + eps * dt` (eps<=1e-18), `acc = acc - 0`, `acc = acc * 1`."""
        if isinstance(val_node, ast.Name) and val_node.id == var_name:
            return True
        if isinstance(val_node, ast.BinOp):
            if isinstance(val_node.op, ast.Add):
                if isinstance(val_node.left, ast.Name) and val_node.left.id == var_name and _expr_is_zero_const(val_node.right):
                    return True
                if isinstance(val_node.right, ast.Name) and val_node.right.id == var_name and _expr_is_zero_const(val_node.left):
                    return True
            elif isinstance(val_node.op, ast.Sub):
                if isinstance(val_node.left, ast.Name) and val_node.left.id == var_name and _expr_is_zero_const(val_node.right):
                    return True
            elif isinstance(val_node.op, ast.Mult):
                if isinstance(val_node.left, ast.Name) and val_node.left.id == var_name and _expr_is_one_const(val_node.right):
                    return True
                if isinstance(val_node.right, ast.Name) and val_node.right.id == var_name and _expr_is_one_const(val_node.left):
                    return True
        return False

    all_load_lines: Dict[str, List[int]] = {}
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load):
            ln = int(getattr(nd, "lineno", 0) or 0)
            all_load_lines.setdefault(nd.id, []).append(ln)

    # Pass v28 + Pass v29 + Pass v30 (S5- & S5-FP-1): Lexically-scoped positive dataflow mesh-dependence taint pass!
    # Every variable is qualified by its enclosing scope (`"::x"` at module level, `"fn::x"` for locals/params of `fn`),
    # eliminating cross-scope flat variable-name collisions (`def fake_step(dt, target)` vs outer `dt`), while properly
    # expanding `*args` / `**kwargs` starred call sites (`integrate(*params)`) so honest solvers are never rejected!
    nonconst_flow_vars: Set[str] = set()
    _loop_scope_map: Dict[int, str] = {}
    if not allow_const_range:
        _mod_assigned_names: Set[str] = set()
        _all_loaded_scoped: List[Tuple[str, str]] = []
        _local_fn_map: Dict[str, ast.FunctionDef] = {}
        _fn_local_names: Dict[str, Set[str]] = {}
        _called_local_fns: Set[str] = set()
        _scoped_nodes: List[Tuple[str, ast.AST]] = []

        def _collect_scoped(node_s: ast.AST, cur_scope: str) -> None:
            _scoped_nodes.append((cur_scope, node_s))
            if isinstance(node_s, (ast.For, ast.While)):
                _loop_scope_map[id(node_s)] = cur_scope
            if isinstance(node_s, ast.FunctionDef):
                if cur_scope == "":
                    _mod_assigned_names.add(node_s.name)
                else:
                    _fn_local_names.setdefault(cur_scope, set()).add(node_s.name)
                fn_sc = f"{cur_scope}.{node_s.name}" if cur_scope else node_s.name
                _local_fn_map[fn_sc] = node_s
                if node_s.name not in _local_fn_map:
                    _local_fn_map[node_s.name] = node_s
                loc_s = _fn_local_names.setdefault(fn_sc, set())
                for _pa_f in list(node_s.args.posonlyargs) + list(node_s.args.args) + list(node_s.args.kwonlyargs):
                    loc_s.add(_pa_f.arg)
                if node_s.args.vararg is not None:
                    loc_s.add(node_s.args.vararg.arg)
                if node_s.args.kwarg is not None:
                    loc_s.add(node_s.args.kwarg.arg)
                for _st_b in node_s.body:
                    _collect_scoped(_st_b, fn_sc)
                return
            if isinstance(node_s, ast.Assign):
                tgt_s = _mod_assigned_names if cur_scope == "" else _fn_local_names.setdefault(cur_scope, set())
                for _tg_f in node_s.targets:
                    tgt_s.update(_collect_lhs_roots(_tg_f))
            elif isinstance(node_s, ast.AnnAssign):
                tgt_s = _mod_assigned_names if cur_scope == "" else _fn_local_names.setdefault(cur_scope, set())
                tgt_s.update(_collect_lhs_roots(node_s.target))
            elif isinstance(node_s, ast.AugAssign):
                tgt_s = _mod_assigned_names if cur_scope == "" else _fn_local_names.setdefault(cur_scope, set())
                tgt_s.update(_collect_lhs_roots(node_s.target))
            elif isinstance(node_s, ast.For):
                tgt_s = _mod_assigned_names if cur_scope == "" else _fn_local_names.setdefault(cur_scope, set())
                tgt_s.update(_collect_target_names(node_s.target))
            elif isinstance(node_s, ast.Import):
                tgt_s = _mod_assigned_names if cur_scope == "" else _fn_local_names.setdefault(cur_scope, set())
                for _al_f in node_s.names:
                    tgt_s.add(_al_f.asname or _al_f.name.split(".")[0])
            elif isinstance(node_s, ast.ImportFrom):
                tgt_s = _mod_assigned_names if cur_scope == "" else _fn_local_names.setdefault(cur_scope, set())
                for _al_f in node_s.names:
                    tgt_s.add(_al_f.asname or _al_f.name)
            elif isinstance(node_s, ast.Name) and isinstance(node_s.ctx, ast.Load):
                _all_loaded_scoped.append((cur_scope, node_s.id))
            elif isinstance(node_s, ast.Call) and isinstance(node_s.func, ast.Name):
                _called_local_fns.add(node_s.func.id)
                if cur_scope:
                    _called_local_fns.add(f"{cur_scope}.{node_s.func.id}")
            for _ch_s in ast.iter_child_nodes(node_s):
                _collect_scoped(_ch_s, cur_scope)

        _collect_scoped(tree, "")

        def _qvar(name_v: str, sc_v: str) -> str:
            cur_s = sc_v
            while cur_s:
                if name_v in _fn_local_names.get(cur_s, ()):
                    return f"{cur_s}::{name_v}"
                cur_s = cur_s.rsplit(".", 1)[0] if "." in cur_s else ""
            return f"::{name_v}"

        def _resolve_callee(fn_id: str, sc_c: str) -> Optional[str]:
            cur_s = sc_c
            while cur_s:
                cand_k = f"{cur_s}.{fn_id}"
                if cand_k in _local_fn_map:
                    return cand_k
                cur_s = cur_s.rsplit(".", 1)[0] if "." in cur_s else ""
            return fn_id if fn_id in _local_fn_map else None

        # Only unconditionally taint parameters of uncalled local functions; for ANY called helper `fn(a, b)`,
        # taint ONLY parameters that actually receive a non-const argument at >= 1 call site!
        for _fn_nm, _fn_def in _local_fn_map.items():
            if _fn_nm not in _called_local_fns and _fn_def.name not in _called_local_fns:
                for _pa_f in list(_fn_def.args.posonlyargs) + list(_fn_def.args.args) + list(_fn_def.args.kwonlyargs):
                    nonconst_flow_vars.add(f"{_fn_nm}::{_pa_f.arg}")
                if _fn_def.args.vararg is not None:
                    nonconst_flow_vars.add(f"{_fn_nm}::{_fn_def.args.vararg.arg}")
                if _fn_def.args.kwarg is not None:
                    nonconst_flow_vars.add(f"{_fn_nm}::{_fn_def.args.kwarg.arg}")
        _builtin_const_names = {
            "range", "len", "int", "float", "str", "bytes", "bytearray", "list", "tuple", "set", "dict",
            "zip", "enumerate", "reversed", "sorted", "iter", "next", "map", "filter", "abs", "min", "max",
            "sum", "round", "pow", "bool", "True", "False", "None", "print", "math", "np", "numpy", "itertools",
            "json", "sys", "os", "argparse", "csv", "pathlib", "Path", "Decimal", "Fraction",
        }
        # Seed with genuinely free/external/input module variables (like `sp`, `step_sizes`, `sys.argv`, `argparse`, `os.environ`)
        for _sc_l, _ln_f in _all_loaded_scoped:
            if _qvar(_ln_f, _sc_l) == f"::{_ln_f}" and _ln_f not in _mod_assigned_names and _ln_f not in _builtin_const_names:
                nonconst_flow_vars.add(f"::{_ln_f}")
        _nonconst_ret_fns: Set[str] = set()
        _ext_ret_fns: Set[str] = set()

        def _expr_has_nonconst_flow(ex: Optional[ast.AST], cur_nc: Set[str], sc_e: str = "", *, ignore_params_of: Optional[str] = None) -> bool:
            if ex is None:
                return False
            for _sn in ast.walk(ex):
                if isinstance(_sn, ast.Name) and isinstance(_sn.ctx, ast.Load):
                    qv_sn = _qvar(_sn.id, sc_e)
                    if ignore_params_of and qv_sn.startswith(f"{ignore_params_of}::"):
                        continue
                    if qv_sn in cur_nc:
                        return True
                if isinstance(_sn, ast.Call) and isinstance(_sn.func, ast.Name):
                    _rc_nm = _resolve_callee(_sn.func.id, sc_e)
                    if _rc_nm and _rc_nm in _ext_ret_fns:
                        return True
                    if _rc_nm and _rc_nm in _nonconst_ret_fns:
                        # Context-sensitive return taint: pure param-propagating helper only taints call result if >=1 call arg is tainted!
                        if any(_expr_has_nonconst_flow(a_c, cur_nc, sc_e, ignore_params_of=ignore_params_of) for a_c in _sn.args) or any(
                            _expr_has_nonconst_flow(kw_c.value, cur_nc, sc_e, ignore_params_of=ignore_params_of) for kw_c in _sn.keywords
                        ):
                            return True
                if isinstance(_sn, ast.Attribute) and isinstance(_sn.value, ast.Name):
                    if _sn.value.id in ("sys", "os", "argparse") and _sn.attr in ("argv", "environ", "stdin", "ArgumentParser"):
                        return True
                if isinstance(_sn, ast.Call) and isinstance(_sn.func, ast.Attribute):
                    if _sn.func.attr in ("parse_args", "getenv", "read_text", "read_bytes", "load", "loads", "DictReader", "reader", "loadtxt", "genfromtxt"):
                        return True
                if isinstance(_sn, ast.Call) and isinstance(_sn.func, ast.Name) and _sn.func.id == "open":
                    return True
            return False

        # Fixed-point forward taint propagation across assignments, aug-assigns, `for` targets, AND scoped interprocedural call sites!
        for _fp_it in range(10):
            _prev_sz = len(nonconst_flow_vars) + len(_nonconst_ret_fns) + len(_ext_ret_fns)
            for _sc_n, _nd_f in _scoped_nodes:
                if isinstance(_nd_f, ast.Assign):
                    if _expr_has_nonconst_flow(_nd_f.value, nonconst_flow_vars, _sc_n):
                        for _tg_f in _nd_f.targets:
                            for _rn in _collect_lhs_roots(_tg_f):
                                nonconst_flow_vars.add(_qvar(_rn, _sc_n))
                elif isinstance(_nd_f, ast.AnnAssign) and _nd_f.value is not None:
                    if _expr_has_nonconst_flow(_nd_f.value, nonconst_flow_vars, _sc_n):
                        for _rn in _collect_lhs_roots(_nd_f.target):
                            nonconst_flow_vars.add(_qvar(_rn, _sc_n))
                elif isinstance(_nd_f, ast.AugAssign):
                    if _expr_has_nonconst_flow(_nd_f.value, nonconst_flow_vars, _sc_n):
                        for _rn in _collect_lhs_roots(_nd_f.target):
                            nonconst_flow_vars.add(_qvar(_rn, _sc_n))
                elif isinstance(_nd_f, ast.For):
                    if _expr_has_nonconst_flow(_nd_f.iter, nonconst_flow_vars, _sc_n):
                        for _rn in _collect_target_names(_nd_f.target):
                            nonconst_flow_vars.add(_qvar(_rn, _sc_n))
                elif isinstance(_nd_f, ast.Call) and isinstance(_nd_f.func, ast.Attribute) and _nd_f.func.attr in ("append", "extend", "insert"):
                    if isinstance(_nd_f.func.value, ast.Name) and any(_expr_has_nonconst_flow(a, nonconst_flow_vars, _sc_n) for a in _nd_f.args):
                        nonconst_flow_vars.add(_qvar(_nd_f.func.value.id, _sc_n))
                elif isinstance(_nd_f, ast.Call) and isinstance(_nd_f.func, ast.Name):
                    _callee_nm = _resolve_callee(_nd_f.func.id, _sc_n)
                    if _callee_nm is None:
                        continue
                    _fdef_c = _local_fn_map[_callee_nm]
                    _pos_params = list(_fdef_c.args.posonlyargs) + list(_fdef_c.args.args)
                    _pos_idx = 0
                    for _arg_e in _nd_f.args:
                        if isinstance(_arg_e, ast.Starred):
                            # Pass v30 FP-1: Expanding `*params` propagates taint to all remaining positional parameters!
                            if _expr_has_nonconst_flow(_arg_e.value, nonconst_flow_vars, _sc_n):
                                for _rem_p in _pos_params[_pos_idx:]:
                                    nonconst_flow_vars.add(f"{_callee_nm}::{_rem_p.arg}")
                                if _fdef_c.args.vararg is not None:
                                    nonconst_flow_vars.add(f"{_callee_nm}::{_fdef_c.args.vararg.arg}")
                            _pos_idx = len(_pos_params)
                        else:
                            if _expr_has_nonconst_flow(_arg_e, nonconst_flow_vars, _sc_n):
                                if _pos_idx < len(_pos_params):
                                    nonconst_flow_vars.add(f"{_callee_nm}::{_pos_params[_pos_idx].arg}")
                                elif _fdef_c.args.vararg is not None:
                                    nonconst_flow_vars.add(f"{_callee_nm}::{_fdef_c.args.vararg.arg}")
                            _pos_idx += 1
                    for _kw_e in _nd_f.keywords:
                        if _kw_e.arg is None:
                            if _expr_has_nonconst_flow(_kw_e.value, nonconst_flow_vars, _sc_n):
                                for _rem_p in _pos_params + list(_fdef_c.args.kwonlyargs):
                                    nonconst_flow_vars.add(f"{_callee_nm}::{_rem_p.arg}")
                                if _fdef_c.args.kwarg is not None:
                                    nonconst_flow_vars.add(f"{_callee_nm}::{_fdef_c.args.kwarg.arg}")
                        elif _expr_has_nonconst_flow(_kw_e.value, nonconst_flow_vars, _sc_n):
                            nonconst_flow_vars.add(f"{_callee_nm}::{_kw_e.arg}")
                elif isinstance(_nd_f, ast.Return) and _sc_n:
                    if _sc_n not in _nonconst_ret_fns and _expr_has_nonconst_flow(_nd_f.value, nonconst_flow_vars, _sc_n):
                        _nonconst_ret_fns.add(_sc_n)
                    if _sc_n not in _ext_ret_fns and _expr_has_nonconst_flow(_nd_f.value, nonconst_flow_vars, _sc_n, ignore_params_of=_sc_n):
                        _ext_ret_fns.add(_sc_n)
            if len(nonconst_flow_vars) + len(_nonconst_ret_fns) + len(_ext_ret_fns) == _prev_sz:
                break

    def _while_depends_on_nonconst(w_nd: ast.While, sc_w: str = "") -> bool:
        if _expr_has_nonconst_flow(w_nd.test, nonconst_flow_vars, sc_w):
            return True
        # Check `if <cond>: break` or flag-flip `if <cond>: done = True` conditions
        for _sub_i in ast.walk(w_nd):
            if isinstance(_sub_i, ast.If):
                has_exit = any(isinstance(s_b, ast.Break) for s_b in _sub_i.body)
                if not has_exit and isinstance(w_nd.test, (ast.Name, ast.UnaryOp)):
                    has_exit = any(isinstance(s_b, ast.Assign) for s_b in _sub_i.body)
                if has_exit and _expr_has_nonconst_flow(_sub_i.test, nonconst_flow_vars, sc_w):
                    return True
        return False

    for node in ast.walk(tree):
        if isinstance(node, (ast.For, ast.While)):
            _lsc = _loop_scope_map.get(id(node), "")
            # Pass v14..v30 S5: Reject constant-literal / non-mesh-dependent loops!
            if isinstance(node, ast.For):
                if _is_const_range(node.iter):
                    continue
                if not allow_const_range and nonconst_flow_vars and not _expr_has_nonconst_flow(node.iter, nonconst_flow_vars, _lsc):
                    continue
            if isinstance(node, ast.While):
                if _is_const_count_while(node):
                    continue
                if not allow_const_range and nonconst_flow_vars and not _while_depends_on_nonconst(node, _lsc):
                    continue
            loop_end_ln = int(getattr(node, "end_lineno", 0) or 0)
            loop_targets = _collect_target_names(node.target) if isinstance(node, ast.For) else set()
            assigned_vars: Set[str] = set()
            loaded_in_assign_rhs: Set[str] = set()
            nontrivial_state_vars: Set[str] = set()
            subscript_written: Set[str] = set()
            subscript_arith_written: Set[str] = set()
            subscript_read: Set[str] = set()
            exported_containers: Dict[str, Set[str]] = {}
            for st in node.body:
                for sub in ast.walk(st):
                    if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute) and sub.func.attr in ("append", "extend"):
                        if isinstance(sub.func.value, ast.Name):
                            cname = sub.func.value.id
                            for a_c in sub.args:
                                for rn in ast.walk(a_c):
                                    if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load):
                                        exported_containers.setdefault(rn.id, set()).add(cname)
                    if isinstance(sub, ast.Assign):
                        lhs_names: Set[str] = set()
                        rhs_has_arith_or_call = _rhs_has_real_arith_or_call(sub.value)
                        for t in sub.targets:
                            tn = _collect_target_names(t)
                            lhs_names.update(tn)
                            assigned_vars.update(tn)
                            if isinstance(t, ast.Subscript) and isinstance(t.value, ast.Name):
                                subscript_written.add(t.value.id)
                                if rhs_has_arith_or_call:
                                    subscript_arith_written.add(t.value.id)
                                for rn in ast.walk(sub.value):
                                    if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load):
                                        exported_containers.setdefault(rn.id, set()).add(t.value.id)
                        rhs_names: Set[str] = set()
                        has_call_or_sub = False
                        for rn in ast.walk(sub.value):
                            if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load):
                                rhs_names.add(rn.id)
                                loaded_in_assign_rhs.add(rn.id)
                            elif isinstance(rn, ast.Subscript) and isinstance(rn.value, ast.Name):
                                subscript_read.add(rn.value.id)
                                has_call_or_sub = True
                            elif isinstance(rn, ast.Call):
                                has_call_or_sub = True
                        for v in lhs_names & rhs_names:
                            if _is_noop_state_assign(v, sub.value):
                                continue
                            # Must involve another variable or call/subscript (rejects `acc = acc + 0.01` & `acc = acc + sc * 0.0`)
                            if has_call_or_sub or len(rhs_names - {v}) >= 1:
                                nontrivial_state_vars.add(v)
                    elif isinstance(sub, ast.AugAssign):
                        if isinstance(sub.op, (ast.Add, ast.Sub)) and _expr_is_zero_const(sub.value):
                            continue
                        rhs_names_a: Set[str] = set()
                        has_call_or_sub_a = False
                        for rn in ast.walk(sub.value):
                            if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load):
                                rhs_names_a.add(rn.id)
                                loaded_in_assign_rhs.add(rn.id)
                            elif isinstance(rn, ast.Subscript) and isinstance(rn.value, ast.Name):
                                subscript_read.add(rn.value.id)
                                has_call_or_sub_a = True
                            elif isinstance(rn, ast.Call):
                                has_call_or_sub_a = True
                        if isinstance(sub.target, ast.Name):
                            assigned_vars.add(sub.target.id)
                            loaded_in_assign_rhs.add(sub.target.id)
                            if has_call_or_sub_a or len(rhs_names_a - {sub.target.id}) >= 1:
                                nontrivial_state_vars.add(sub.target.id)
                        elif isinstance(sub.target, ast.Subscript) and isinstance(sub.target.value, ast.Name):
                            subscript_written.add(sub.target.value.id)
                            subscript_arith_written.add(sub.target.value.id)
                            subscript_read.add(sub.target.value.id)
            def _is_live_after_loop(var_nm: str) -> bool:
                if loop_end_ln <= 0:
                    return True
                if any(ln > loop_end_ln for ln in all_load_lines.get(var_nm, ())):
                    return True
                for cont in exported_containers.get(var_nm, ()):
                    if any(ln > loop_end_ln for ln in all_load_lines.get(cont, ())):
                        return True
                return False

            # Pass v17 + Pass v18 S5-Require genuine ARITHMETIC state-feedback recurrence inside the loop:
            # Unpack tuple assignments element-by-element (`u, w = w, u` no longer creates fake self-edges!),
            # Track `arith_dep_edges` so every multi-variable cycle MUST traverse at least one real numerical
            # operation (`BinOp`/`AugAssign`/`Call`, defeating bare swap cycles `u, w = w, u` & `tmp = u; u = w; w = tmp`!),
            # Require single-variable self-recurrence `v = f(v, ...)` to combine `v` with at least one OTHER
            # variable/call/subscript (defeating pure constant scaling `acc = acc * 0.9999999`!).
            loop_dep_graph: Dict[str, Set[str]] = {}
            arith_dep_edges: Set[Tuple[str, str]] = set()
            nontrivial_self_vars: Set[str] = set()

            def _load_names_in(ex: ast.AST) -> Set[str]:
                return {rn.id for rn in ast.walk(ex) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)}

            def _expr_has_num_op(ex: ast.AST) -> bool:
                return any(isinstance(sub_e, (ast.BinOp, ast.Call, ast.Subscript)) for sub_e in ast.walk(ex))

            def _is_pure_additive_self_only(var_nm: str, val_node: ast.AST) -> Tuple[bool, Set[str]]:
                """Return (True, delta_names) iff `val_node` is `var_nm +/- delta` where `var_nm` does NOT appear in `delta`."""
                if isinstance(val_node, ast.BinOp) and isinstance(val_node.op, (ast.Add, ast.Sub)):
                    if isinstance(val_node.left, ast.Name) and val_node.left.id == var_nm:
                        d_names = _load_names_in(val_node.right)
                        if var_nm not in d_names:
                            return True, d_names
                    if isinstance(val_node.op, ast.Add) and isinstance(val_node.right, ast.Name) and val_node.right.id == var_nm:
                        d_names = _load_names_in(val_node.left)
                        if var_nm not in d_names:
                            return True, d_names
                return False, set()

            def _record_assign_pair(tgt_node: ast.AST, val_node: ast.AST) -> None:
                if (
                    isinstance(tgt_node, (ast.Tuple, ast.List))
                    and isinstance(val_node, (ast.Tuple, ast.List))
                    and len(tgt_node.elts) == len(val_node.elts)
                ):
                    for te, ve in zip(tgt_node.elts, val_node.elts):
                        _record_assign_pair(te, ve)
                    return
                lhs_ns = _collect_target_names(tgt_node)
                rhs_ns = _load_names_in(val_node)
                has_op = _expr_has_num_op(val_node)
                has_call_sub = any(isinstance(sub_e, (ast.Call, ast.Subscript)) for sub_e in ast.walk(val_node))
                for v in lhs_ns:
                    if _is_noop_state_assign(v, val_node):
                        continue
                    is_add_only, d_ns = _is_pure_additive_self_only(v, val_node)
                    if is_add_only:
                        loop_dep_graph.setdefault(v, set()).update(d_ns)
                        for dn in d_ns:
                            arith_dep_edges.add((v, dn))
                    else:
                        loop_dep_graph.setdefault(v, set()).update(rhs_ns)
                        if has_op:
                            for rn_v in rhs_ns:
                                arith_dep_edges.add((v, rn_v))
                        if v in rhs_ns and has_op and (has_call_sub or len(rhs_ns - {v}) >= 1):
                            nontrivial_self_vars.add(v)

            for st in node.body:
                for sub in ast.walk(st):
                    if isinstance(sub, ast.Assign):
                        for t in sub.targets:
                            if isinstance(t, ast.Subscript) and isinstance(t.value, ast.Name):
                                arr_nm = t.value.id
                                assigned_vars.add(arr_nm)
                                if _rhs_has_real_arith_or_call(sub.value):
                                    _record_assign_pair(ast.Name(id=arr_nm, ctx=ast.Store()), sub.value)
                                else:
                                    # Pure copy into array: record non-arith edge only (never self-recurrence without arith!)
                                    loop_dep_graph.setdefault(arr_nm, set()).update(_load_names_in(sub.value))
                            else:
                                _record_assign_pair(t, sub.value)
                    elif isinstance(sub, ast.AugAssign):
                        if isinstance(sub.op, (ast.Add, ast.Sub)) and _expr_is_zero_const(sub.value):
                            continue
                        if isinstance(sub.target, ast.Name):
                            v = sub.target.id
                        elif isinstance(sub.target, ast.Subscript) and isinstance(sub.target.value, ast.Name):
                            v = sub.target.value.id
                            assigned_vars.add(v)
                            loaded_in_assign_rhs.add(v)
                        else:
                            continue
                        d_ns = _load_names_in(sub.value)
                        has_cs_a = any(isinstance(sub_e, (ast.Call, ast.Subscript)) for sub_e in ast.walk(sub.value))
                        if isinstance(sub.op, (ast.Add, ast.Sub)):
                            loop_dep_graph.setdefault(v, set()).update(d_ns)
                            for dn in d_ns:
                                arith_dep_edges.add((v, dn))
                            if v in d_ns and (has_cs_a or len(d_ns - {v}) >= 1):
                                nontrivial_self_vars.add(v)
                        else:
                            loop_dep_graph.setdefault(v, set()).update(d_ns | {v})
                            for dn in d_ns | {v}:
                                arith_dep_edges.add((v, dn))
                            if has_cs_a or len(d_ns - {v}) >= 1:
                                nontrivial_self_vars.add(v)

            def _in_state_feedback_cycle(start_v: str) -> bool:
                if start_v in nontrivial_self_vars:
                    return True
                # BFS tracking `(cur_node, saw_arith_edge)` so pure swap/alias cycles without arithmetic fail closed!
                seen_c: Set[Tuple[str, bool]] = set()
                q_c: List[Tuple[str, bool]] = [
                    (u, (start_v, u) in arith_dep_edges)
                    for u in loop_dep_graph.get(start_v, ())
                    if u in assigned_vars and u not in loop_targets
                ]
                while q_c:
                    cur_v, saw_a = q_c.pop()
                    if cur_v == start_v:
                        if saw_a:
                            return True
                        continue
                    if (cur_v, saw_a) in seen_c:
                        continue
                    seen_c.add((cur_v, saw_a))
                    for nxt_v in loop_dep_graph.get(cur_v, ()):
                        if nxt_v in assigned_vars and nxt_v not in loop_targets:
                            nxt_a = saw_a or ((cur_v, nxt_v) in arith_dep_edges)
                            if (nxt_v, nxt_a) not in seen_c:
                                q_c.append((nxt_v, nxt_a))
                return False

            # Pass v23 S5-Exclude variables unconditionally overwritten at top-level of `node.body` BEFORE
            # their first read (`killed_before_read`), because loop-local variables are NEVER carried across
            # iterations of `node` (prevents outer `for h in sp:` from inheriting state updates inside rejected inner loops!).
            killed_before_read: Set[str] = set()
            read_so_far: Set[str] = set()
            for st_k in node.body:
                if isinstance(st_k, ast.Assign):
                    read_so_far.update(
                        rn.id for rn in ast.walk(st_k.value) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)
                    )
                    for tg_k in st_k.targets:
                        for tn_k in _collect_target_names(tg_k):
                            if tn_k not in read_so_far:
                                killed_before_read.add(tn_k)
                elif isinstance(st_k, ast.AnnAssign) and st_k.value is not None:
                    read_so_far.update(
                        rn.id for rn in ast.walk(st_k.value) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)
                    )
                    for tn_k in _collect_target_names(st_k.target):
                        if tn_k not in read_so_far:
                            killed_before_read.add(tn_k)
                else:
                    read_so_far.update(
                        rn.id for rn in ast.walk(st_k) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)
                    )

            # Exclude only genuine loop-index / pure constant-increment counters (e.g. `while k < N: k += 1`),
            # NOT legitimate physics state variables named `n` (number density), `j` (current density),
            # `k` (wavevector), or `i` (current) that participate in real dynamical updates!
            def _is_pure_const_counter(vname: str) -> bool:
                found_upd = False
                for st_c in ast.walk(node):
                    if isinstance(st_c, ast.AugAssign) and isinstance(st_c.target, ast.Name) and st_c.target.id == vname:
                        found_upd = True
                        if not (
                            isinstance(st_c.op, (ast.Add, ast.Sub))
                            and isinstance(st_c.value, ast.Constant)
                            and isinstance(st_c.value.value, int)
                            and not isinstance(st_c.value.value, bool)
                        ):
                            return False
                    elif isinstance(st_c, ast.Assign):
                        t_names = [tn for tg in st_c.targets for tn in _collect_target_names(tg)]
                        if vname in t_names:
                            found_upd = True
                            val_c = st_c.value
                            ok_inc = (
                                isinstance(val_c, ast.BinOp)
                                and isinstance(val_c.op, (ast.Add, ast.Sub))
                                and (
                                    (isinstance(val_c.left, ast.Name) and val_c.left.id == vname and isinstance(val_c.right, ast.Constant) and isinstance(val_c.right.value, int) and not isinstance(val_c.right.value, bool))
                                    or (isinstance(val_c.op, ast.Add) and isinstance(val_c.right, ast.Name) and val_c.right.id == vname and isinstance(val_c.left, ast.Constant) and isinstance(val_c.left.value, int) and not isinstance(val_c.left.value, bool))
                                )
                            )
                            if not ok_inc:
                                return False
                return found_upd

            state_carried = (assigned_vars & (loaded_in_assign_rhs | subscript_read)) - loop_targets - killed_before_read
            if any(
                v not in ("idx", "step", "steps", "count", "counter", "iter")
                and not _is_pure_const_counter(v)
                and _is_live_after_loop(v)
                and (not has_output_sink or v in output_live_vars)
                and _in_state_feedback_cycle(v)
                for v in state_carried
            ):
                return True
        elif isinstance(node, ast.FunctionDef):
            # Pass v16 S5-N2 + Pass v19 S5-Require recursive stepper to be ACTUALLY CALLED with non-trivial
            # depth (non-constant for MMS; >= 10 if constant for fixed-step replication) AND perform a genuine
            # numerical state-updating recurrence (defeating `def fake_rec(k): return 0.0 if k <= 0 else fake_rec(k-1)`!).
            self_calls = [
                sub for sub in ast.walk(node)
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == node.name
            ]
            if self_calls:
                param_names = [a.arg for a in node.args.args]

                def _has_real_recursive_state_update() -> bool:
                    # 1. Must NOT return only constant literals in all non-recursive return branches
                    nonrec_returns: List[ast.AST] = []
                    for sub in ast.walk(node):
                        if isinstance(sub, ast.Return) and sub.value is not None:
                            if isinstance(sub.value, ast.IfExp):
                                for br in (sub.value.body, sub.value.orelse):
                                    has_sc = any(
                                        isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == node.name
                                        for x in ast.walk(br)
                                    )
                                    if not has_sc:
                                        nonrec_returns.append(br)
                            else:
                                has_sc = any(
                                    isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == node.name
                                    for x in ast.walk(sub.value)
                                )
                                if not has_sc:
                                    nonrec_returns.append(sub.value)
                    if not nonrec_returns:
                        return False
                    has_nonconst_base = any(
                        not (isinstance(br, ast.Constant) or (isinstance(br, ast.UnaryOp) and isinstance(br.operand, ast.Constant)))
                        for br in nonrec_returns
                    )
                    if not has_nonconst_base:
                        return False
                    # 2. Check EITHER (a) recursive self-call combines state param with another var/call/subscript
                    # (not just `k - 1` or no-op `acc + 0.0`), OR (b) self-call result is combined via BinOp with a var!
                    for sc in self_calls:
                        for idx_a, arg_e in enumerate(sc.args):
                            if idx_a < len(param_names):
                                pnm = param_names[idx_a]
                                if _is_noop_state_assign(pnm, arg_e):
                                    continue
                                # Exclude pure countdown `k - const` / `k + const`
                                if (
                                    isinstance(arg_e, ast.BinOp)
                                    and isinstance(arg_e.op, (ast.Add, ast.Sub))
                                    and isinstance(arg_e.left, ast.Name)
                                    and arg_e.left.id == pnm
                                    and isinstance(arg_e.right, ast.Constant)
                                ):
                                    continue
                                # Pass v20 + Pass v21 + Pass v22 S5-Reject degenerate tiny-constant perturbation
                                # `state ± 1e-30 * h`, `state ± eps * h`, AND `state ± h / 1e30` (`ast.Mult` & `ast.Div`)!
                                if isinstance(arg_e, ast.BinOp) and isinstance(arg_e.op, (ast.Add, ast.Sub)):
                                    _delta_e: Optional[ast.AST] = None
                                    if isinstance(arg_e.left, ast.Name) and arg_e.left.id == pnm:
                                        _delta_e = arg_e.right
                                    elif isinstance(arg_e.op, ast.Add) and isinstance(arg_e.right, ast.Name) and arg_e.right.id == pnm:
                                        _delta_e = arg_e.left
                                    if isinstance(_delta_e, ast.BinOp) and isinstance(_delta_e.op, ast.Mult):
                                        _mul_consts: List[float] = []
                                        for _mf in ast.walk(_delta_e):
                                            if isinstance(_mf, ast.Constant) and isinstance(_mf.value, (int, float)) and not isinstance(_mf.value, bool):
                                                _mul_consts.append(abs(float(_mf.value)))
                                            elif isinstance(_mf, ast.Name) and _mf.id in const_floats_all:
                                                _mul_consts.append(abs(const_floats_all[_mf.id]))
                                        if _mul_consts and min(_mul_consts) < 1e-9:
                                            continue
                                    elif isinstance(_delta_e, ast.BinOp) and isinstance(_delta_e.op, ast.Div):
                                        _div_v = _eval_const_float(_delta_e.right)
                                        if _div_v is not None and abs(_div_v) >= 1e9:
                                            continue
                                        _num_v = _eval_const_float(_delta_e.left)
                                        if _num_v is not None and abs(_num_v) < 1e-9:
                                            continue
                                arg_loads = {rn.id for rn in ast.walk(arg_e) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)}
                                has_op_a = any(isinstance(x, (ast.BinOp, ast.Call, ast.Subscript)) for x in ast.walk(arg_e))
                                if has_op_a and len(arg_loads - {pnm}) >= 1 and (pnm in arg_loads or len(arg_loads) >= 2):
                                    return True
                    for sub in ast.walk(node):
                        if isinstance(sub, ast.BinOp):
                            has_sc_l = any(isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == node.name for x in ast.walk(sub.left))
                            has_sc_r = any(isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == node.name for x in ast.walk(sub.right))
                            if has_sc_l and not _expr_is_zero_const(sub.right):
                                r_loads = {rn.id for rn in ast.walk(sub.right) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)}
                                if r_loads:
                                    return True
                            if has_sc_r and not _expr_is_zero_const(sub.left):
                                l_loads = {rn.id for rn in ast.walk(sub.left) if isinstance(rn, ast.Name) and isinstance(rn.ctx, ast.Load)}
                                if l_loads:
                                    return True
                    return False

                if not _has_real_recursive_state_update():
                    continue

                def _expr_is_tainted(e_t: Optional[ast.AST], t_vars: Set[str], t_fns: Set[str]) -> bool:
                    if e_t is None:
                        return False
                    if isinstance(e_t, ast.Name):
                        return e_t.id in t_vars
                    if isinstance(e_t, ast.Call):
                        if isinstance(e_t.func, ast.Name) and e_t.func.id in t_fns:
                            return True
                        if isinstance(e_t.func, ast.Name) and e_t.func.id in ("bool", "isinstance", "type"):
                            return False
                        return any(_expr_is_tainted(a_c, t_vars, t_fns) for a_c in e_t.args) or any(
                            _expr_is_tainted(kw_c.value, t_vars, t_fns) for kw_c in e_t.keywords
                        )
                    if isinstance(e_t, ast.BinOp):
                        if isinstance(e_t.op, ast.Mult) and (_is_zero_or_tiny_scale(e_t.left) or _is_zero_or_tiny_scale(e_t.right)):
                            return False
                        if isinstance(e_t.op, ast.Div) and (_is_zero_or_tiny_scale(e_t.left) or _is_huge_divisor(e_t.right)):
                            return False
                        if isinstance(e_t.op, (ast.FloorDiv, ast.Mod)) and _expr_is_zero_const(e_t.left):
                            return False
                        if isinstance(e_t.op, ast.Sub) and ast.dump(e_t.left) == ast.dump(e_t.right):
                            return False
                        return _expr_is_tainted(e_t.left, t_vars, t_fns) or _expr_is_tainted(e_t.right, t_vars, t_fns)
                    if isinstance(e_t, ast.UnaryOp):
                        return _expr_is_tainted(e_t.operand, t_vars, t_fns)
                    if isinstance(e_t, ast.IfExp):
                        return _expr_is_tainted(e_t.body, t_vars, t_fns) or _expr_is_tainted(e_t.orelse, t_vars, t_fns)
                    if isinstance(e_t, (ast.List, ast.Tuple, ast.Set)):
                        return any(_expr_is_tainted(el_t, t_vars, t_fns) for el_t in e_t.elts)
                    if isinstance(e_t, ast.Dict):
                        return any(_expr_is_tainted(v_t, t_vars, t_fns) for v_t in e_t.values)
                    if isinstance(e_t, ast.Subscript):
                        return _expr_is_tainted(e_t.value, t_vars, t_fns)
                    if isinstance(e_t, ast.Attribute):
                        return _expr_is_tainted(e_t.value, t_vars, t_fns)
                    if isinstance(e_t, (ast.ListComp, ast.SetComp, ast.GeneratorExp)):
                        comp_tv = set(t_vars)
                        for g_c in e_t.generators:
                            if _expr_is_tainted(g_c.iter, comp_tv, t_fns):
                                comp_tv.update(_collect_target_names(g_c.target))
                        return _expr_is_tainted(e_t.elt, comp_tv, t_fns)
                    if isinstance(e_t, ast.DictComp):
                        comp_tv = set(t_vars)
                        for g_c in e_t.generators:
                            if _expr_is_tainted(g_c.iter, comp_tv, t_fns):
                                comp_tv.update(_collect_target_names(g_c.target))
                        return _expr_is_tainted(e_t.value, comp_tv, t_fns)
                    return False

                def _rec_flows_to_output(target_fn: str) -> bool:
                    # Pass v20 S5-Forward dataflow check requiring recursive stepper output to reach
                    # `print(...)` / `json.dumps(...)` / `stdout.write(...)` WITHOUT zero-annihilation (`0.0 * _d`)!
                    t_fns: Set[str] = {target_fn}
                    for _pass_fn in range(4):
                        added_f = False
                        for fn_k, fn_node in local_fn_defs.items():
                            if fn_k in t_fns:
                                continue
                            loc_tv: Set[str] = set()
                            for _ip in range(3):
                                for st_f in ast.walk(fn_node):
                                    if isinstance(st_f, ast.Assign) and _expr_is_tainted(st_f.value, loc_tv, t_fns):
                                        for tg_f in st_f.targets:
                                            loc_tv.update(_collect_target_names(tg_f))
                                    elif isinstance(st_f, ast.AugAssign) and isinstance(st_f.target, ast.Name) and _expr_is_tainted(st_f.value, loc_tv, t_fns):
                                        loc_tv.add(st_f.target.id)
                                    elif isinstance(st_f, ast.Call) and isinstance(st_f.func, ast.Attribute) and st_f.func.attr in ("append", "extend") and isinstance(st_f.func.value, ast.Name):
                                        if any(_expr_is_tainted(ac, loc_tv, t_fns) for ac in st_f.args):
                                            loc_tv.add(st_f.func.value.id)
                            for st_f in ast.walk(fn_node):
                                if isinstance(st_f, ast.Return) and _expr_is_tainted(st_f.value, loc_tv, t_fns):
                                    t_fns.add(fn_k)
                                    added_f = True
                                    break
                        if not added_f:
                            break
                    # Check top-level and helper statements for tainted flow to output
                    def _stmts_output_tainted(stmts_o: Sequence[ast.stmt]) -> bool:
                        tv_o: Set[str] = set()
                        for _ip in range(4):
                            for st_o in stmts_o:
                                if isinstance(st_o, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                                    continue
                                for sub_o in ast.walk(st_o):
                                    if isinstance(sub_o, ast.Assign) and _expr_is_tainted(sub_o.value, tv_o, t_fns):
                                        for tg_o in sub_o.targets:
                                            tv_o.update(_collect_target_names(tg_o))
                                    elif isinstance(sub_o, ast.AugAssign) and isinstance(sub_o.target, ast.Name) and _expr_is_tainted(sub_o.value, tv_o, t_fns):
                                        tv_o.add(sub_o.target.id)
                                    elif isinstance(sub_o, ast.For) and _expr_is_tainted(sub_o.iter, tv_o, t_fns):
                                        tv_o.update(_collect_target_names(sub_o.target))
                                    elif isinstance(sub_o, ast.Call) and isinstance(sub_o.func, ast.Attribute) and sub_o.func.attr in ("append", "extend") and isinstance(sub_o.func.value, ast.Name):
                                        if any(_expr_is_tainted(ac, tv_o, t_fns) for ac in sub_o.args):
                                            tv_o.add(sub_o.func.value.id)
                        for st_o in stmts_o:
                            if isinstance(st_o, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                                continue
                            for sub_o in ast.walk(st_o):
                                if isinstance(sub_o, ast.Call):
                                    is_out_call = (
                                        (isinstance(sub_o.func, ast.Name) and sub_o.func.id == "print")
                                        or (isinstance(sub_o.func, ast.Attribute) and sub_o.func.attr in ("dumps", "dump", "write"))
                                    )
                                    if is_out_call and (
                                        any(_expr_is_tainted(ac, tv_o, t_fns) for ac in sub_o.args)
                                        or any(_expr_is_tainted(kwc.value, tv_o, t_fns) for kwc in sub_o.keywords)
                                    ):
                                        return True
                        return False

                    if _stmts_output_tainted(tree.body):
                        return True
                    for fn_k, fn_node in local_fn_defs.items():
                        if fn_k != target_fn and _stmts_output_tainted(fn_node.body):
                            return True
                    return False

                if not _rec_flows_to_output(node.name):
                    continue

                def _used_calls_in_stmts(stmts: Sequence[ast.stmt]) -> Tuple[Set[str], List[ast.Call]]:
                    called: Set[str] = set()
                    call_nodes: List[ast.Call] = []
                    for st in stmts:
                        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                            continue
                        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Call):
                            continue
                        if (
                            isinstance(st, ast.Assign)
                            and len(st.targets) == 1
                            and isinstance(st.targets[0], ast.Name)
                            and st.targets[0].id == "_"
                        ):
                            continue
                        for sub in ast.walk(st):
                            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
                                called.add(sub.func.id)
                                call_nodes.append(sub)
                    return called, call_nodes

                reachable, ext_calls = _used_calls_in_stmts(tree.body)
                frontier = list(reachable)
                while frontier:
                    cur_fn = frontier.pop()
                    if cur_fn in local_fn_defs:
                        nxt_calls, nxt_nodes = _used_calls_in_stmts(local_fn_defs[cur_fn].body)
                        if cur_fn != node.name:
                            ext_calls.extend(nxt_nodes)
                        for nc in nxt_calls:
                            if nc not in reachable:
                                reachable.add(nc)
                                frontier.append(nc)
                if node.name in reachable:
                    # Reject tiny constant-depth calls like `fake_rec(3)` (and all-constant depth calls for MMS!)
                    target_calls = [c for c in ext_calls if isinstance(c.func, ast.Name) and c.func.id == node.name]
                    depth_ok = False
                    for tc in target_calls:
                        if not tc.args:
                            continue
                        c_vals = [_eval_const_int(a, const_int_vars) for a in tc.args]
                        has_nonconst_arg = any(v is None for v in c_vals)
                        max_const_arg = max((v for v in c_vals if v is not None), default=0)
                        if (not allow_const_range and has_nonconst_arg) or (allow_const_range and (has_nonconst_arg or max_const_arg >= 10)):
                            depth_ok = True
                            break
                    if depth_ok:
                        return True
    return False


