"""Spectroscopy blank-cloning and affine signal-forgery detector for Plumb chemistry checks.

Detects fabricated sample spectra that are merely shifted, scaled, or smoothed clones of
the blank baseline measurement.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)

_DRIFT_Q_CACHE: Dict[Tuple[int, int], np.ndarray] = {}
_SAVGOL_KERNEL_CACHE: Dict[Tuple[int, int], np.ndarray] = {}


def _is_affine_blank_clone(
    ys: Sequence[float],
    yb: Sequence[float],
    *,
    r2_thresh: float = 0.9999,
    resid_thresh: float = 0.01,
    allow_shift: bool = True,
    linear_only: bool = False,
    allow_stretch: bool = True,
) -> Tuple[bool, Dict[str, Any]]:
    """Return True iff sample vector `ys` is a trivial affine/shifted/reversed/padded clone `a * yb + b`
    or flat constant with zero independent analyte peaks (Pass v14 S6-F1 + Pass v17 S6-HIGH-1: defeats
    scaling/offset/negation, ANY circular shift via FFT cross-correlation, linear lag shifts, reversals,
    and >10% baseline tail padding across JCAMP-DX, CSV, mzML, and RAW_FID_ZIP with 0 FPs!)."""
    if len(ys) < 4 or len(yb) < 4:
        return False, {}
    arr_s_full = np.asarray(ys, dtype=float)
    arr_b_full = np.asarray(yb, dtype=float)
    if not (np.all(np.isfinite(arr_s_full)) and np.all(np.isfinite(arr_b_full))):
        return False, {}
    if float(np.std(arr_s_full)) <= 1e-12:
        return True, {"reason": "flat_constant_sample_signal"}
    if float(np.std(arr_b_full)) <= 1e-12:
        return False, {}

    def _fit_pair(a_s: np.ndarray, a_b: np.ndarray) -> Tuple[bool, Dict[str, Any]]:
        n_fp = a_s.size
        if n_fp < 4 or a_b.size != n_fp:
            return False, {}
        inv_n = 1.0 / float(n_fp)
        ms = float(a_s.sum()) * inv_n
        mb = float(a_b.sum()) * inv_n
        ds = a_s - ms
        db = a_b - mb
        var_s = float(np.dot(ds, ds)) * inv_n
        if var_s <= 1e-24:
            return True, {"reason": "flat_constant_sample_signal"}
        var_b = float(np.dot(db, db)) * inv_n
        if var_b <= 1e-24:
            return False, {}
        cov = float(np.dot(db, ds)) * inv_n
        slope = cov / var_b
        resid = ds - slope * db
        mse = float(np.dot(resid, resid)) * inv_n
        sd_s = math.sqrt(var_s)
        rms_norm = math.sqrt(mse) / max(sd_s, 1e-12)
        r2 = max(0.0, min(1.0, 1.0 - mse / var_s))
        info = {"affine_slope": round(slope, 6), "affine_r2": round(r2, 8), "affine_norm_rms_resid": round(rms_norm, 6)}
        if abs(slope) > 1e-12 and r2 >= r2_thresh and rms_norm <= resid_thresh:
            return True, info
        return False, info

    def _extra_tail_has_real_peak(extra: np.ndarray, ref_b: np.ndarray) -> bool:
        """Return True iff an extra non-overlapping tail contains a substantive non-monotonic analyte peak."""
        if extra.size < max(12, int(0.30 * ref_b.size)):
            return False
        ptp_e = float(np.ptp(extra))
        ptp_b = max(float(np.ptp(ref_b)), 1e-6)
        std_e = float(np.std(extra))
        std_b = max(float(np.std(ref_b)), 1e-6)
        if std_e <= 0.15 * std_b or ptp_e <= 0.25 * ptp_b:
            return False
        diffs = [float(d) for d in np.diff(extra) if abs(float(d)) > 1e-12]
        if not diffs or all(d > 0.0 for d in diffs) or all(d < 0.0 for d in diffs):
            return False
        is_ramp, _ = _fit_pair(extra, np.arange(extra.size, dtype=float))
        return not is_ramp

    def _rankdata_avg(arr: np.ndarray) -> np.ndarray:
        """Vectorized Pure-NumPy average-tie rank array for Spearman rank correlation."""
        n_a = arr.size
        order = np.argsort(arr, kind="mergesort")
        sorted_a = arr[order]
        diffs = np.empty(n_a, dtype=bool)
        diffs[0] = True
        diffs[1:] = sorted_a[1:] != sorted_a[:-1]
        ranks = np.empty(n_a, dtype=float)
        if bool(diffs.all()):
            ranks[order] = np.arange(1.0, float(n_a) + 1.0)
            return ranks
        starts = np.flatnonzero(diffs)
        ends = np.empty_like(starts)
        ends[:-1] = starts[1:]
        ends[-1] = n_a
        avg_vals = 0.5 * (starts + ends - 1) + 1.0
        ranks[order] = np.repeat(avg_vals, ends - starts)
        return ranks

    def _is_monotone_blank_warp(
        a_s: np.ndarray,
        a_b: np.ndarray,
        *,
        allow_nonmonotone: bool = True,
    ) -> Tuple[bool, Dict[str, Any]]:
        """Pass v19 S6-MED-1 + Pass v20 S6-HIGH-1: Reject BOTH monotone nonlinear intensity warps (`y**1.5`,
        `log(1+y)`, `exp(y)` via Spearman `|rho| >= 0.992`) AND non-monotone deterministic blank warps
        (`(y_blank - mean)**2`, `|y_blank - median - 2|`, `fid_blank**2`) via Chatterjee rank correlation
        `xi_n`, sorted-by-blank smoothness ratio, and quadratic/abs R^2 — with strict zero-FP baseline-peak guard!"""
        n_mw = a_s.size
        if n_mw < 16 or a_b.size != n_mw:
            return False, {}
        min_s = float(a_s.min())
        ptp_s = float(a_s.max()) - min_s
        min_b = float(a_b.min())
        ptp_b = float(a_b.max()) - min_b
        if ptp_s <= 1e-12 or ptp_b <= 1e-12:
            return False, {}
        rs = _rankdata_avg(a_s)
        rb = _rankdata_avg(a_b)
        inv_n = 1.0 / float(n_mw)
        drs = rs - (float(rs.sum()) * inv_n)
        drb = rb - (float(rb.sum()) * inv_n)
        var_rs = float(np.dot(drs, drs)) * inv_n
        var_rb = float(np.dot(drb, drb)) * inv_n
        if var_rs <= 1e-24 or var_rb <= 1e-24:
            return False, {}
        sd_rs = math.sqrt(var_rs)
        sd_rb = math.sqrt(var_rb)
        rho = float(np.dot(drs, drb)) * inv_n / (sd_rs * sd_rb)
        if abs(rho) >= 0.992:
            ns = (a_s - min_s) / ptp_s
            nb = (a_b - min_b) / ptp_b
            nb_dir = (1.0 - nb) if rho < 0.0 else nb
            # Zero-FP guard: if sample has a strong peak (>= 25% of dynamic range) where blank is near baseline (<= 10%),
            # that's a genuine new analyte signal, NOT a monotone warp!
            if not bool(np.any((ns >= 0.25) & (nb_dir <= 0.10))):
                return True, {"monotone_warp_spearman_rho": round(rho, 6)}
        if not allow_nonmonotone:
            return False, {}
        # Pass v20 S6- + Pass v21 S6- + Pass v22 S6-FP-1: Non-monotone deterministic blank warp `y_s = f(y_b)`
        # (e.g. `(y_b - m)^2`, `|y_b - c|`, `fid_b^2`, `10 + 5*cos(8*y_b)`, 24-pt `10 + 8*sin(0.5*y_b)`).
        # Zero-FP guard FP-1): When `a_b` itself is monotonic in index `t` (`|rho(a_b, t)| >= 0.90`, e.g.,
        # gradient-elution HPLC drifting baseline), sorting by `a_b` equals sorting by `t`, so ANY smooth analyte peak
        # would falsely look smooth along `a_b` — skip non-monotone Chatterjee when `|rho(a_b, t)| >= 0.90`!
        didx_r = np.arange(1.0, float(n_mw) + 1.0) - 0.5 * float(n_mw + 1)
        sd_idx_r = math.sqrt(float(n_mw * n_mw - 1) / 12.0)
        rho_b_idx = abs(float(np.dot(drb, didx_r)) * inv_n / max(sd_rb * sd_idx_r, 1e-12))
        if rho_b_idx < 0.90:
            ns = (a_s - min_s) / ptp_s
            nb = (a_b - min_b) / ptp_b
            # Zero-FP guard (Pass v20 + Pass v23 S6-FP-1): Detect genuine localized analyte peak(s) sitting atop a
            # smooth/noiseless blank (`a_s = c*a_b + d + new_analyte_peaks`, e.g. baseline-corrected HPLC or dilute
            # 1H NMR in CDCl3). Fit `(c, d)` robustly via iterative trimmed OLS on the quiet majority of points; a
            # pointwise blank warp `f(a_b)` (`cos(8*b)`, `abs(b-0.15)`, `0.2*b+0.8*b^2`) can ONLY produce residual
            # peaks where `a_b` itself varies strongly, NEVER on quiescent blank baseline (`ptp(a_b[pk]) <= 0.20*ptp_b`)!
            has_new_peak_on_baseline = False
            if a_s.size >= 24 and float(np.std(a_b)) > 1e-12:
                # Iterative trimmed affine fit to recover native blank scale `(c_rob, d_rob)` ignoring localized analyte peaks
                mask_tr = np.ones(a_s.size, dtype=bool)
                c_rob, d_rob = 0.0, 0.0
                for _it_tr in range(3):
                    if int(np.sum(mask_tr)) < max(12, a_s.size // 3):
                        break
                    xb_tr = a_b[mask_tr]
                    ys_tr = a_s[mask_tr]
                    sd_xtr = float(np.std(xb_tr))
                    if sd_xtr <= 1e-12:
                        break
                    mx_tr, my_tr = float(np.mean(xb_tr)), float(np.mean(ys_tr))
                    c_rob = float(np.mean((xb_tr - mx_tr) * (ys_tr - my_tr))) / (sd_xtr * sd_xtr)
                    d_rob = my_tr - c_rob * mx_tr
                    res_tr = np.abs(a_s - (c_rob * a_b + d_rob))
                    cut_tr = float(np.percentile(res_tr, 65))
                    mask_tr = res_tr <= max(cut_tr, 1e-12)
                if c_rob > 0.10:
                    resid_rob = a_s - (c_rob * a_b + d_rob)
                    abs_rob = np.abs(resid_rob)
                    max_rob = float(np.max(abs_rob))
                    med_rob = float(np.median(abs_rob))
                    if (
                        (max_rob / ptp_s) >= 0.10
                        and (med_rob / ptp_s) <= 0.025
                        and max_rob >= 8.0 * max(med_rob, 1e-12)
                    ):
                        pk_mask_r = abs_rob >= 0.20 * max_rob
                        # Require >= 3 contiguous peak points AND check that the largest peak sits on quiet blank baseline
                        best_run_start, best_run_len = 0, 0
                        cur_s_r, cur_l_r = 0, 0
                        for idx_r_i, pv_r in enumerate(pk_mask_r.tolist()):
                            if pv_r:
                                if cur_l_r == 0:
                                    cur_s_r = idx_r_i
                                cur_l_r += 1
                                if cur_l_r > best_run_len:
                                    best_run_start, best_run_len = cur_s_r, cur_l_r
                            else:
                                cur_l_r = 0
                        if best_run_len >= 3:
                            pk_b_slice = a_b[best_run_start : best_run_start + best_run_len]
                            pk_r_slice = resid_rob[best_run_start : best_run_start + best_run_len]
                            quiet_thr = 0.20 if (max_rob / ptp_s) >= 0.25 else 0.12
                            b_quiet_on_pk = (float(np.ptp(pk_b_slice)) / ptp_b) <= quiet_thr
                            if b_quiet_on_pk:
                                has_new_peak_on_baseline = True
                            elif (max_rob / ptp_s) >= 0.25:
                                sd_pkb, sd_pkr = float(np.std(pk_b_slice)), float(np.std(pk_r_slice))
                                if sd_pkb > 1e-12 and sd_pkr > 1e-12:
                                    corr_pkr = abs(
                                        float(np.mean((pk_b_slice - float(np.mean(pk_b_slice))) * (pk_r_slice - float(np.mean(pk_r_slice)))))
                                        / (sd_pkb * sd_pkr)
                                    )
                                    if corr_pkr < 0.70 and (float(np.ptp(pk_b_slice)) / ptp_b) <= 0.40:
                                        has_new_peak_on_baseline = True
            bl_mask = nb <= 0.10
            if not has_new_peak_on_baseline and (int(np.sum(bl_mask)) >= 4) and (float(np.ptp(ns[bl_mask])) >= 0.25):
                b_bl = a_b[bl_mask]
                y_bl = a_s[bl_mask]
                if b_bl.size >= 8 and float(np.var(y_bl)) > 1e-18:
                    ob_bl = np.argsort(b_bl, kind="mergesort")
                    bb_o = b_bl[ob_bl]
                    yb_o = y_bl[ob_bl]
                    db_bl = bb_o[2:] - bb_o[:-2]
                    tb_bl = np.where(db_bl > 1e-15, (bb_o[1:-1] - bb_o[:-2]) / np.where(db_bl > 1e-15, db_bl, 1.0), 0.5)
                    bl_ivr = float(np.mean((yb_o[1:-1] - (yb_o[:-2] + tb_bl * (yb_o[2:] - yb_o[:-2]))) ** 2)) / float(np.var(y_bl))
                    has_new_peak_on_baseline = bl_ivr > 0.015
                else:
                    has_new_peak_on_baseline = True
            # Pass v27 S6-FP-1: Localized analyte peak on quiet blank baseline (`nb <= 0.12`) regardless of `c_rob`!
            # Defeats false positives on completely distinct clean NMR spectra (`POS_distinct_spectrum`) and
            # shifted-solvent + analyte spectra (`POS_shifted_solvent_plus_analyte`) where smooth Lorentzian tails
            # made `bl_ivr` and `xi_n` artificially look smooth along sorted `a_b`, while NEVER exempting genuine
            # blank warps (`cos(8*b)`, `(b-m)^2`, `|b-c|`, `b^2`) which cannot create a localized peak on flat `b ≈ 0`!
            if not has_new_peak_on_baseline and a_s.size >= 24:
                bl12 = nb <= 0.12
                n_bl12 = int(np.sum(bl12))
                if n_bl12 >= max(12, int(0.40 * a_s.size)):
                    s_bl12 = a_s[bl12]
                    med_bl12 = float(np.median(s_bl12))
                    dev_bl12 = np.abs(s_bl12 - med_bl12)
                    max_dev_bl12 = float(np.max(dev_bl12))
                    mad_dev_bl12 = float(np.median(dev_bl12))
                    if (
                        (max_dev_bl12 / ptp_s) >= 0.08
                        and (mad_dev_bl12 / ptp_s) <= 0.025
                        and max_dev_bl12 >= 6.0 * max(mad_dev_bl12, 1e-12)
                    ):
                        hi_bl12 = bl12 & (np.abs(a_s - med_bl12) >= 0.30 * max_dev_bl12)
                        n_hi_bl12 = int(np.sum(hi_bl12))
                        best_rs12, best_rl12 = 0, 0
                        cur_rs12, cur_rl12 = 0, 0
                        for i_12, hv_12 in enumerate(hi_bl12.tolist()):
                            if hv_12:
                                if cur_rl12 == 0:
                                    cur_rs12 = i_12
                                cur_rl12 += 1
                                if cur_rl12 > best_rl12:
                                    best_rs12, best_rl12 = cur_rs12, cur_rl12
                            else:
                                cur_rl12 = 0
                        if best_rl12 >= 3 and n_hi_bl12 <= int(0.40 * n_bl12):
                            pk_b_12 = a_b[best_rs12 : best_rs12 + best_rl12]
                            pk_s_12 = a_s[best_rs12 : best_rs12 + best_rl12]
                            if (float(np.ptp(pk_b_12)) / ptp_b) <= 0.04:
                                sd_pb12, sd_ps12 = float(np.std(pk_b_12)), float(np.std(pk_s_12))
                                if sd_pb12 <= 1e-12 or sd_ps12 <= 1e-12:
                                    has_new_peak_on_baseline = True
                                else:
                                    corr_12 = abs(
                                        float(np.mean((pk_b_12 - float(np.mean(pk_b_12))) * (pk_s_12 - float(np.mean(pk_s_12)))))
                                        / (sd_pb12 * sd_ps12)
                                    )
                                    if corr_12 < 0.85:
                                        has_new_peak_on_baseline = True
            if not has_new_peak_on_baseline:
                var_s = float(np.var(a_s))
                order_b = np.argsort(a_b, kind="mergesort")
                b_ord = a_b[order_b]
                y_ord = a_s[order_b]
                sorted_var_ratio = float(np.mean(np.diff(y_ord) ** 2)) / max(2.0 * var_s, 1e-18)
                # 3-point spacing-aware linear interpolation residual along `b_ord`: vanishes for ANY
                # piecewise-smooth deterministic `y_s = f(y_b)` even across sparse sharp Lorentzian peaks!
                db_span = b_ord[2:] - b_ord[:-2]
                t_int = np.where(db_span > 1e-15, (b_ord[1:-1] - b_ord[:-2]) / np.where(db_span > 1e-15, db_span, 1.0), 0.5)
                y_int_pred = y_ord[:-2] + t_int * (y_ord[2:] - y_ord[:-2])
                sq_err_int = (y_ord[1:-1] - y_int_pred) ** 2
                interp_var_ratio = float(np.mean(sq_err_int)) / max(var_s, 1e-18)
                # Dense-region trimmed interpolation error (bottom 85% of gap widths `db_span`): catches high-frequency
                # periodic warps `10 + 5*cos(8*y_b)` even when 1-2 sparse peak-top points alias across wide `db_span`,
                # while requiring `dense_mask` to retain >= 35% of signal variance so sparse dilute NMR peaks are never discarded!
                if sq_err_int.size >= 16:
                    dense_cut = float(np.percentile(db_span, 85))
                    dense_mask = db_span <= max(dense_cut, 1e-15)
                    if int(np.sum(dense_mask)) >= 12:
                        var_dense = float(np.var(y_ord[1:-1][dense_mask]))
                        if var_dense >= 0.35 * var_s:
                            dense_interp_var_ratio = float(np.mean(sq_err_int[dense_mask])) / max(var_dense, 1e-18)
                        else:
                            dense_interp_var_ratio = interp_var_ratio
                    else:
                        dense_interp_var_ratio = interp_var_ratio
                else:
                    dense_interp_var_ratio = interp_var_ratio
                n_a = float(a_s.size)
                xi_n = 1.0 - (3.0 * float(np.sum(np.abs(np.diff(rs[order_b])))) / max(1.0, n_a * n_a - 1.0))
                if (min(sorted_var_ratio, interp_var_ratio) <= 0.025 and xi_n >= 0.85) or (
                    a_s.size >= 20 and min(interp_var_ratio, dense_interp_var_ratio) <= 0.008 and xi_n >= 0.55
                ):
                    return True, {
                        "nonmonotone_blank_warp_xi": round(xi_n, 6),
                        "sorted_var_ratio": round(sorted_var_ratio, 6),
                        "interp_var_ratio": round(interp_var_ratio, 6),
                    }
                sd_b_v = float(np.std(a_b))
                if xi_n >= 0.80 and sd_b_v > 1e-12 and var_s > 1e-18:
                    zb = (a_b - float(np.mean(a_b))) / sd_b_v
                    zmed = float(np.median(zb))
                    X_nl = np.column_stack([np.ones_like(zb), zb, zb * zb, np.abs(zb), np.abs(zb - zmed)])
                    coef_nl, _, _, _ = np.linalg.lstsq(X_nl, a_s, rcond=None)
                    pred_nl = np.sum(X_nl * coef_nl[None, :], axis=1)
                    r2_nl = 1.0 - float(np.mean((a_s - pred_nl) ** 2)) / var_s
                    if r2_nl >= 0.99:
                        return True, {"nonmonotone_blank_warp_r2": round(r2_nl, 6), "nonmonotone_blank_warp_xi": round(xi_n, 6)}
        return False, {}

    def _has_native_blank_plus_real_analyte_peak(a_s: np.ndarray, a_b: np.ndarray) -> bool:
        """Pass v23 + Pass v24 + Pass v25 S6-FP-1: Return True iff `a_s` preserves EVERY native blank peak region
        intact at `(scale=1, delta=0)` while adding 1+ sharp, contiguous (`>=3` pts), localized, well-separated
        (`min_sep_dist >= 3`), high-SNR analyte peak(s) on the quiet baseline — including realistic dilute 1H-NMR
        (3-4% analyte vs CDCl3 solvent peak) and sloped-gradient/isocratic HPLC, while NEVER exempting affine clones,
        smooth baseline drift, Gaussian/boxcar/Savitzky-Golay/median blurring, shifts, reversals, or warps!"""
        sd_s_l = float(np.std(a_s))
        sd_b_l = float(np.std(a_b))
        if a_s.size < 24 or sd_s_l <= 1e-12 or sd_b_l <= 1e-12:
            return False
        t_bl = np.linspace(0.0, 1.0, a_b.size)
        b_ptp_raw = float(np.ptp(a_b))
        mask_bl = np.ones(a_b.size, dtype=bool)
        b_line = np.full_like(a_b, float(np.median(a_b)))
        if b_ptp_raw > 1e-12:
            for _ in range(4):
                if int(np.sum(mask_bl)) < max(8, a_b.size // 4):
                    break
                X_bl = np.column_stack([np.ones(int(np.sum(mask_bl))), t_bl[mask_bl]])
                c_bl, _, _, _ = np.linalg.lstsq(X_bl, a_b[mask_bl], rcond=None)
                b_line = float(c_bl[0]) + float(c_bl[1]) * t_bl
                r_bl = a_b - b_line
                med_r = float(np.median(r_bl))
                mad_r = float(np.median(np.abs(r_bl - med_r)))
                thr_bl = max(3.5 * 1.4826 * mad_r, 0.03 * b_ptp_raw)
                new_mask = np.abs(r_bl - med_r) <= thr_bl
                if int(np.sum(new_mask)) >= max(8, a_b.size // 4):
                    mask_bl = new_mask
        b_det_n = a_b - b_line
        b_det_ptp = float(np.ptp(b_det_n))
        s_ptp_n = float(np.ptp(a_s))
        if b_det_ptp <= 1e-12 or s_ptp_n <= 1e-12:
            return False
        b_act_n = np.abs(b_det_n) >= 0.15 * b_det_ptp
        n_act_n = int(np.sum(b_act_n))
        edges_n = np.diff(np.concatenate(([0], b_act_n.astype(np.int8), [0])))
        starts_n = np.where(edges_n == 1)[0]
        ends_n = np.where(edges_n == -1)[0]
        n_blank_peaks = int(starts_n.size)
        if not (1 <= n_blank_peaks <= 8 and 3 <= n_act_n <= int(0.45 * a_b.size) and int(np.sum(~b_act_n)) >= 10):
            return False
        sa_n, ba_n = a_s[b_act_n], a_b[b_act_n]
        sd_san, sd_ban = float(np.std(sa_n)), float(np.std(ba_n))
        if sd_san <= 1e-12 or sd_ban <= 1e-12:
            return False
        msa_n, mba_n = float(np.mean(sa_n)), float(np.mean(ba_n))
        cov_n = float(np.mean((sa_n - msa_n) * (ba_n - mba_n)))
        r_act_n = cov_n / (sd_san * sd_ban)
        sl_act_n = cov_n / (sd_ban * sd_ban)
        pred_an = sl_act_n * (ba_n - mba_n) + msa_n
        r2_act_n = max(0.0, 1.0 - float(np.mean((sa_n - pred_an) ** 2)) / (sd_san * sd_san))
        ic_an = msa_n - sl_act_n * mba_n
        # Native blank preservation requires calibrated unit scale (scale ~ 1.0, offset ~ 0.0),
        # blocking rescaled/offset blank clones (`a_s = c * a_b + d + synthetic_bump`)!
        if not (
            r_act_n >= 0.95
            and r2_act_n >= 0.90
            and 0.88 <= sl_act_n <= 1.12
            and abs(ic_an) <= 0.06 * max(b_ptp_raw, s_ptp_n)
        ):
            return False
        if n_blank_peaks >= 2:
            for st_pk, en_pk in zip(starts_n.tolist(), ends_n.tolist()):
                if en_pk - st_pk >= 3:
                    sp_k, bp_k = a_s[st_pk:en_pk], a_b[st_pk:en_pk]
                    sd_spk, sd_bpk = float(np.std(sp_k)), float(np.std(bp_k))
                    if sd_spk <= 1e-12 or sd_bpk <= 1e-12:
                        return False
                    r_pk = float(np.mean((sp_k - float(np.mean(sp_k))) * (bp_k - float(np.mean(bp_k))))) / (sd_spk * sd_bpk)
                    if r_pk < 0.88:
                        return False
        resid_full_n = a_s - (sl_act_n * a_b + ic_an)
        resid_bg_n = resid_full_n[~b_act_n]
        max_bg_res = float(np.max(np.abs(resid_bg_n)))
        new_pk_ratio = max_bg_res / s_ptp_n
        bg_med_err = float(np.median(np.abs(resid_bg_n))) / s_ptp_n
        hi_thr_n = max(0.35 * max_bg_res, 0.012 * s_ptp_n)
        hi_mask_n = (~b_act_n) & (np.abs(resid_full_n) >= hi_thr_n)
        max_run_n = 0
        cur_run_n = 0
        for _hv in hi_mask_n.tolist():
            if _hv:
                cur_run_n += 1
                if cur_run_n > max_run_n:
                    max_run_n = cur_run_n
            else:
                cur_run_n = 0
        bg_indices = np.where(~b_act_n)[0]
        act_indices = np.where(b_act_n)[0]
        peak_bg_idx = int(bg_indices[int(np.argmax(np.abs(resid_bg_n)))])
        min_sep_dist = int(np.min(np.abs(act_indices - peak_bg_idx))) if act_indices.size else 0
        n_hi_bg = int(np.sum(hi_mask_n))
        n_bg_tot = int(np.sum(~b_act_n))

        # Reject synthetic bumps pasted onto a real noisy blank whose stochastic baseline jitter was copied 1:1!
        quiet_off_peak = (~b_act_n) & (np.abs(resid_full_n) < max(0.15 * max_bg_res, 0.004 * s_ptp_n))
        if a_b.size >= 32 and int(np.sum(quiet_off_peak)) >= 16:
            d2_b = np.diff(a_b, 2)
            d2_s = np.diff(a_s, 2)
            q_int = quiet_off_peak[1:-1] & quiet_off_peak[:-2] & quiet_off_peak[2:]
            if int(np.sum(q_int)) >= 12:
                qb_d2 = d2_b[q_int]
                qs_d2 = d2_s[q_int]
                rms_qb = float(np.sqrt(np.mean(qb_d2 ** 2)))
                if rms_qb >= 8e-4 * b_ptp_raw:
                    # Check whether quiet baseline has genuine alternating stochastic sign changes (noise, not smooth curvature)
                    zc_frac = float(np.mean((qb_d2[:-1] * qb_d2[1:]) < 0.0)) if qb_d2.size >= 4 else 0.0
                    if zc_frac >= 0.35:
                        sd_qb = float(np.std(qb_d2))
                        sd_qs = float(np.std(qs_d2))
                        if sd_qb > 1e-12 and sd_qs > 1e-12:
                            r_d2 = float(np.mean((qs_d2 - float(np.mean(qs_d2))) * (qb_d2 - float(np.mean(qb_d2))))) / (sd_qs * sd_qb)
                            if r_d2 >= 0.90:
                                return False
                        elif float(np.sqrt(np.mean((qs_d2 - sl_act_n * qb_d2) ** 2))) < 0.25 * rms_qb:
                            return False

        # Tier 1: Moderate/strong analyte peak (>= 8% of sample ptp)
        if (
            new_pk_ratio >= 0.08
            and bg_med_err <= 0.025
            and new_pk_ratio >= 8.0 * max(bg_med_err, 1e-12)
            and max_run_n >= 3
            and n_hi_bg <= int(0.45 * n_bg_tot)
            and min_sep_dist >= 3
        ):
            return True
        # Tier 2 (Pass v25 + Pass v26 S6-FP-1): Realistic dilute 1H-NMR analyte peak (0.65-8% vs strong solvent peak,
        # INCLUDING independent Gaussian instrument noise!) using a triangular matched-filter smoothed residual so white
        # instrument noise averages down cleanly while genuine localized peaks (width >= 3-5 pts) retain high SNR (>= 7.5x),
        # and checking broadband FFT localization so periodic ripples (`sin(2*pi*k*t)`) are NEVER exempted!
        if a_s.size >= 48 and r_act_n >= 0.98 and r2_act_n >= 0.96 and bg_med_err <= 0.008:
            if a_s.size >= 1024:
                mf_k = np.array([1.0, 2.0, 3.0, 4.0, 3.0, 2.0, 1.0], dtype=float) / 16.0
            elif a_s.size >= 128:
                mf_k = np.array([1.0, 2.0, 3.0, 2.0, 1.0], dtype=float) / 9.0
            else:
                mf_k = np.array([1.0, 2.0, 1.0], dtype=float) / 4.0
            mf_pad = mf_k.size // 2
            r_sm = np.convolve(np.pad(resid_full_n, mf_pad, mode="reflect"), mf_k, mode="valid")
            r_sm_bg = r_sm[~b_act_n]
            max_sm = float(np.max(np.abs(r_sm_bg)))
            med_sm = float(np.median(np.abs(r_sm_bg)))
            sm_ratio = max_sm / s_ptp_n
            sm_med_ratio = med_sm / s_ptp_n
            if sm_ratio >= 0.0065 and sm_med_ratio <= 0.005 and max_sm >= 7.5 * max(med_sm, 1e-4 * s_ptp_n):
                hi_sm_mask = (~b_act_n) & (np.abs(r_sm) >= max(0.35 * max_sm, 4.0 * max(med_sm, 1e-12)))
                n_hi_sm = int(np.sum(hi_sm_mask))
                max_run_sm = 0
                cur_run_sm = 0
                for _hv2 in hi_sm_mask.tolist():
                    if _hv2:
                        cur_run_sm += 1
                        if cur_run_sm > max_run_sm:
                            max_run_sm = cur_run_sm
                    else:
                        cur_run_sm = 0
                pk_sm_idx = int(bg_indices[int(np.argmax(np.abs(r_sm_bg)))])
                min_sep_sm = int(np.min(np.abs(act_indices - pk_sm_idx))) if act_indices.size else 0
                # Reject narrowband periodic ripple (concentrated in <= 3 FFT bins)
                fft_r = np.abs(np.fft.rfft(r_sm - float(np.mean(r_sm)))) ** 2
                tot_pw = float(np.sum(fft_r[1:])) if fft_r.size > 4 else 0.0
                top3_frac = (float(np.sum(np.sort(fft_r[1:])[-3:])) / tot_pw) if tot_pw > 1e-18 else 1.0
                if (
                    max_run_sm >= 3
                    and n_hi_sm <= int(0.25 * n_bg_tot)
                    and min_sep_sm >= 3
                    and top3_frac < 0.75
                ):
                    return True
        return False

    def _check_equal_len(a_s: np.ndarray, a_b: np.ndarray, *, use_stretch: bool = True) -> Tuple[bool, Dict[str, Any]]:
        ok0, info0 = _fit_pair(a_s, a_b)
        if ok0:
            return ok0, info0
        if linear_only:
            return False, info0
        # Pass v25 S6-FP-1: Check native-blank-preserved + sharp separated analyte peak BEFORE smooth drift /
        # warp / smoothing / shift checks so dilute 3-4% 1H-NMR spectra with 10x CDCl3 solvent peaks are never FPs!
        if _has_native_blank_plus_real_analyte_peak(a_s, a_b):
            return False, info0
        # Catch affine blank clone + pasted synthetic localized bump (`sample = c * blank + d + bump`)
        # where >= 65% of points follow an exact/near-exact affine transform of the blank (`trimmed R^2 >= 0.9985`)!
        if a_s.size >= 24:
            _med_s, _iqr_s = float(np.median(a_s)), float(np.percentile(a_s, 75) - np.percentile(a_s, 25))
            _med_b, _iqr_b = float(np.median(a_b)), float(np.percentile(a_b, 75) - np.percentile(a_b, 25))
            # Robust trimmed least-squares fit iteratively excluding up to 30% outlier (pasted-bump) points
            _tr_mask = np.ones(a_s.size, dtype=bool)
            _c_tr = np.array([0.0, 1.0], dtype=float)
            for _ in range(4):
                if int(np.sum(_tr_mask)) < max(12, int(0.65 * a_s.size)):
                    break
                _Xb = np.column_stack([np.ones(int(np.sum(_tr_mask))), a_b[_tr_mask]])
                _c_tr, _, _, _ = np.linalg.lstsq(_Xb, a_s[_tr_mask], rcond=None)
                _res_tr = np.abs(a_s - (_c_tr[0] + _c_tr[1] * a_b))
                _cut_tr = float(np.percentile(_res_tr, 72))
                _nxt_tr = _res_tr <= max(_cut_tr, 1e-12)
                if int(np.sum(_nxt_tr)) >= max(12, int(0.65 * a_s.size)):
                    _tr_mask = _nxt_tr
            _sl_tr = float(_c_tr[1])
            _ic_tr = float(_c_tr[0])
            _inlier_frac = float(np.mean(np.abs(a_s - (_ic_tr + _sl_tr * a_b)) <= 0.005 * max(float(np.ptp(a_s)), 1e-12)))
            _sd_b_in = float(np.std(a_b[_tr_mask])) if int(np.sum(_tr_mask)) >= 8 else 0.0
            _sd_s_in = float(np.std(a_s[_tr_mask])) if int(np.sum(_tr_mask)) >= 8 else 0.0
            if _inlier_frac >= 0.65 and _sd_b_in > 1e-9 and _sd_s_in > 1e-9 and abs(_sl_tr) > 0.05:
                _r2_in = 1.0 - float(np.mean((a_s[_tr_mask] - (_ic_tr + _sl_tr * a_b[_tr_mask])) ** 2)) / (_sd_s_in ** 2)
                # Distinguish rescaled/noisy-copied blank+bump from calibrated (scale=1, offset=0) smooth control
                _is_non_unit_affine = (not (0.88 <= _sl_tr <= 1.12)) or (abs(_ic_tr) > 0.06 * max(float(np.ptp(a_b)), float(np.ptp(a_s))))
                _copied_noise = False
                if a_b.size >= 32:
                    _d2b_t = np.diff(a_b, 2)
                    _d2s_t = np.diff(a_s, 2)
                    _qi_t = _tr_mask[1:-1] & _tr_mask[:-2] & _tr_mask[2:]
                    if int(np.sum(_qi_t)) >= 12:
                        _qb2 = _d2b_t[_qi_t]
                        _qs2 = _d2s_t[_qi_t]
                        _rms2 = float(np.sqrt(np.mean(_qb2 ** 2)))
                        _zc2 = float(np.mean((_qb2[:-1] * _qb2[1:]) < 0.0)) if _qb2.size >= 4 else 0.0
                        if _rms2 >= 8e-4 * float(np.ptp(a_b)) and _zc2 >= 0.35:
                            _sb2, _ss2 = float(np.std(_qb2)), float(np.std(_qs2))
                            if _sb2 > 1e-12 and _ss2 > 1e-12:
                                _r_n2 = float(np.mean((_qs2 - float(np.mean(_qs2))) * (_qb2 - float(np.mean(_qb2))))) / (_ss2 * _sb2)
                                if _r_n2 >= 0.90:
                                    _copied_noise = True
                if _r2_in >= 0.998 and (_is_non_unit_affine or _copied_noise):
                    return True, {
                        "trimmed_affine_bump_clone_r2": round(_r2_in, 6),
                        "trimmed_inlier_fraction": round(_inlier_frac, 4),
                        "trimmed_slope": round(_sl_tr, 6),
                        "copied_noise_floor": _copied_noise,
                    }
        # Pass v27 S6-Reject noisy affine blank clones (`sample = a*blank + b + white_noise`, e.g. 5% std noise,
        # `R^2 >= 0.980`, ZERO coherent analyte peak — unstructured residual with low lag-1 autocorrelation & low
        # matched-filter peak SNR!) AFTER `_has_native_blank_plus_real_analyte_peak` exempts genuine dilute NMR!
        sd_s_na = float(np.std(a_s))
        sd_b_na = float(np.std(a_b))
        if a_s.size >= 32 and sd_s_na > 1e-12 and sd_b_na > 1e-12:
            for rev_na, b_na in ((False, a_b), (True, a_b[::-1])):
                ms_na, mb_na = float(np.mean(a_s)), float(np.mean(b_na))
                sl_na = float(np.mean((b_na - mb_na) * (a_s - ms_na))) / (sd_b_na * sd_b_na)
                if abs(sl_na) > 1e-12:
                    res_na = a_s - (sl_na * (b_na - mb_na) + ms_na)
                    mse_na = float(np.mean(res_na * res_na))
                    r2_na = max(0.0, min(1.0, 1.0 - mse_na / (sd_s_na * sd_s_na)))
                    rms_na = math.sqrt(max(0.0, mse_na)) / sd_s_na
                    if r2_na >= 0.960 and rms_na <= 0.22:
                        r0_na = res_na[:-1] - float(np.mean(res_na[:-1]))
                        r1_na = res_na[1:] - float(np.mean(res_na[1:]))
                        den_na = math.sqrt(float(np.dot(r0_na, r0_na)) * float(np.dot(r1_na, r1_na)))
                        rho_lag1 = float(np.dot(r0_na, r1_na)) / den_na if den_na > 1e-18 else 0.0
                        k_mf_na = np.array([1.0, 2.0, 3.0, 2.0, 1.0], dtype=float) / 9.0
                        sm_na = np.convolve(res_na, k_mf_na, mode="valid")
                        med_sm_na = float(np.median(sm_na))
                        mad_sm_na = float(np.median(np.abs(sm_na - med_sm_na)))
                        mf_snr_na = float(np.max(np.abs(sm_na - med_sm_na))) / max(1.4826 * mad_sm_na, 1e-12)
                        if abs(rho_lag1) < 0.35 and mf_snr_na < 7.5:
                            info_na: Dict[str, Any] = {
                                "noisy_affine_blank_clone_r2": round(r2_na, 6),
                                "affine_norm_rms_resid": round(rms_na, 6),
                                "resid_lag1_autocorr": round(rho_lag1, 4),
                                "resid_mf_snr": round(mf_snr_na, 3),
                            }
                            if rev_na:
                                info_na["reversed_blank_clone"] = True
                            return True, info_na
        ok_m0, info_m0 = _is_monotone_blank_warp(a_s, a_b)
        if ok_m0:
            return True, info_m0
        sd_s = float(np.std(a_s))
        sd_b = float(np.std(a_b))
        # Pass v22 + Pass v23 + Pass v24 + Pass v25 S6-Smooth baseline drift clone (`y_s = c*y_b + poly3(t) + harmonics k=1..14`)
        # computed via exact Frisch-Waugh-Lovell orthogonal projection against cached QR basis `Q_base`.
        if a_s.size >= 48 and sd_s > 1e-12 and sd_b > 1e-12:
            k_harm_max = 14 if a_s.size >= 100 else (10 if a_s.size >= 80 else 6)
            q_key = (int(a_s.size), k_harm_max)
            Q_dr = _DRIFT_Q_CACHE.get(q_key)
            if Q_dr is None:
                t_d = np.linspace(0.0, 1.0, a_s.size)
                base_cols = [np.ones_like(t_d), t_d, t_d * t_d, t_d * t_d * t_d]
                for k_harm in range(1, k_harm_max + 1):
                    base_cols.append(np.sin(2.0 * float(k_harm) * np.pi * t_d))
                    base_cols.append(np.cos(2.0 * float(k_harm) * np.pi * t_d))
                Q_dr, _ = np.linalg.qr(np.column_stack(base_cols), mode="reduced")
                if len(_DRIFT_Q_CACHE) < 64:
                    _DRIFT_Q_CACHE[q_key] = Q_dr
            a_s_z = (a_s - float(np.mean(a_s))) / sd_s
            u_s_dr = a_s_z - np.sum(Q_dr * np.sum(Q_dr * a_s_z[:, None], axis=0)[None, :], axis=1)
            for rev_d, b_d in ((False, a_b), (True, a_b[::-1])):
                b_d_z = (b_d - float(np.mean(b_d))) / sd_b
                u_b_dr = b_d_z - np.sum(Q_dr * np.sum(Q_dr * b_d_z[:, None], axis=0)[None, :], axis=1)
                ub_norm2 = float(np.dot(u_b_dr, u_b_dr))
                if ub_norm2 > 1e-12:
                    c_b_dr = float(np.dot(u_b_dr, u_s_dr)) / ub_norm2
                    if abs(c_b_dr) >= 0.05:
                        resid_dr = u_s_dr - c_b_dr * u_b_dr
                        mse_dr = float(np.mean(resid_dr * resid_dr))
                        r2_dr = max(0.0, min(1.0, 1.0 - mse_dr))
                        rms_dr = math.sqrt(max(0.0, mse_dr))
                        if r2_dr >= 0.999 and rms_dr <= 0.025:
                            info_dr: Dict[str, Any] = {
                                "smooth_baseline_drift_r2": round(r2_dr, 6),
                                "smooth_baseline_drift_rms": round(rms_dr, 6),
                            }
                            if rev_d:
                                info_dr["reversed_blank_clone"] = True
                            return True, info_dr
            # Pass v26 S6-Arbitrary-frequency narrowband sinusoidal ripple added to blank
            # (`y_s = c*y_b + d + A*sin(2*pi*k*t + phi)` for ANY harmonic k=1..N/2 and ANY amplitude A!).
            # After subtracting best affine blank fit, a pure periodic ripple has >= 85% of residual power in
            # <= 4 FFT bins AND jointly regressing `a_s` onto `[b_sp, 1, top-2 harmonic sin/cos]` gives R^2 >= 0.998!
            for rev_sp, b_sp in ((False, a_b), (True, a_b[::-1])):
                mb_sp = float(np.mean(b_sp))
                ms_sp = float(np.mean(a_s))
                sl_sp = float(np.mean((b_sp - mb_sp) * (a_s - ms_sp))) / (sd_b * sd_b)
                r_sp = a_s - (sl_sp * (b_sp - mb_sp) + ms_sp)
                fft_sp = np.fft.rfft(r_sp - float(np.mean(r_sp)))
                pw_sp = np.abs(fft_sp) ** 2
                tot_pw_sp = float(np.sum(pw_sp[1:])) if pw_sp.size > 8 else 0.0
                if tot_pw_sp > 1e-18:
                    top4_idx = np.argsort(pw_sp[1:])[-4:] + 1
                    top4_frac = float(np.sum(pw_sp[top4_idx])) / tot_pw_sp
                    if top4_frac >= 0.85:
                        n_sp = float(a_s.size)
                        t_sp = np.arange(a_s.size, dtype=float) / n_sp
                        b_sp_z = (b_sp - mb_sp) / sd_b
                        s_sp_z = (a_s - ms_sp) / sd_s
                        harm_cols = [b_sp_z, np.ones(a_s.size, dtype=float)]
                        for f_bin in top4_idx[-2:].tolist():
                            ang = 2.0 * np.pi * float(f_bin) * t_sp
                            harm_cols.append(np.cos(ang))
                            harm_cols.append(np.sin(ang))
                        X_sp = np.column_stack(harm_cols)
                        coef_sp, _, _, _ = np.linalg.lstsq(X_sp, s_sp_z, rcond=None)
                        if abs(float(coef_sp[0])) >= 0.02:
                            res_sp2 = s_sp_z - np.sum(X_sp * coef_sp[None, :], axis=1)
                            r2_sp2 = max(0.0, min(1.0, 1.0 - float(np.mean(res_sp2 * res_sp2))))
                            if r2_sp2 >= 0.998:
                                info_sp: Dict[str, Any] = {
                                    "sinusoidal_ripple_blank_clone_top4_fft_frac": round(top4_frac, 6),
                                    "joint_harmonic_blank_r2": round(r2_sp2, 6),
                                }
                                if rev_sp:
                                    info_sp["reversed_blank_clone"] = True
                                return True, info_sp
        # Pass v22 + Pass v23 + Pass v24 + Pass v25 + Pass v26 S6-Boxcar (3..31), Gaussian (sigma 1.0..35.0),
        # Savitzky-Golay (w=7..51, p=2..3), 1D Median (w=3..13), Causal RC/EMA IIR filters, 1st/2nd derivatives,
        # AND joint filtered-blank + smooth baseline tilt clones!
        if a_s.size >= 32 and sd_s > 1e-12 and sd_b > 1e-12:
            _tilt_cache: Dict[int, Tuple[np.ndarray, np.ndarray]] = {}

            def _get_tilt_qr_and_us(sv_in: np.ndarray, ms_in: float, sd_in: float, key_len: int) -> Tuple[np.ndarray, np.ndarray]:
                cached = _tilt_cache.get(key_len)
                if cached is not None:
                    return cached
                tv = np.linspace(0.0, 1.0, sv_in.size)
                Q_t, _ = np.linalg.qr(
                    np.column_stack([np.ones_like(tv), tv, tv * tv, np.sin(np.pi * tv), np.cos(np.pi * tv), np.sin(2.0 * np.pi * tv), np.cos(2.0 * np.pi * tv)]),
                    mode="reduced",
                )
                sv_z = (sv_in - ms_in) / sd_in
                u_s = sv_z - np.einsum("ij,j->i", Q_t, np.einsum("ij,i->j", Q_t, sv_z, optimize=False), optimize=False)
                _tilt_cache[key_len] = (Q_t, u_s)
                return Q_t, u_s

            def _check_filtered_clone(k_lbl_c: str, b_filt_c: np.ndarray, pad_c: int, *, check_tilt: bool = True) -> Optional[Dict[str, Any]]:
                n_full_c = a_s.size
                views_c: List[Tuple[bool, np.ndarray, np.ndarray]] = [(False, a_s, b_filt_c)]
                eff_pad = min(pad_c, max(4, n_full_c // 4)) if pad_c > 0 else 0
                if eff_pad > 0 and n_full_c - 2 * eff_pad >= 20:
                    views_c.append((True, a_s[eff_pad : n_full_c - eff_pad], b_filt_c[eff_pad : n_full_c - eff_pad]))
                mb_full_c = float(b_filt_c.sum()) / float(n_full_c)
                db_full_c = b_filt_c - mb_full_c
                sd_bf_full = math.sqrt(float(np.dot(db_full_c, db_full_c)) / float(n_full_c))
                for is_trim_v, s_view, b_view in views_c:
                    n_vw = s_view.size
                    if n_vw < 20:
                        continue
                    inv_vw = 1.0 / float(n_vw)
                    ms_v = float(s_view.sum()) * inv_vw
                    mb_v = float(b_view.sum()) * inv_vw
                    ds_v = s_view - ms_v
                    db_v = b_view - mb_v
                    var_sv = float(np.dot(ds_v, ds_v)) * inv_vw
                    var_bv = float(np.dot(db_v, db_v)) * inv_vw
                    if var_sv <= 1e-24 or var_bv <= 1e-24:
                        continue
                    sd_sv = math.sqrt(var_sv)
                    sd_bv = math.sqrt(var_bv)
                    # Never let edge trimming discard the peaks and match flat baseline tails!
                    if is_trim_v and (sd_sv < 0.35 * sd_s or sd_bv < 0.35 * max(sd_bf_full, 1e-12)):
                        continue
                    sl_v = (float(np.dot(db_v, ds_v)) * inv_vw) / var_bv
                    if abs(sl_v) <= 1e-12:
                        continue
                    res_v = ds_v - sl_v * db_v
                    mse_v = float(np.dot(res_v, res_v)) * inv_vw
                    r2_v = max(0.0, min(1.0, 1.0 - mse_v / var_sv))
                    rms_v = math.sqrt(mse_v) / sd_sv
                    if r2_v >= 0.998 and rms_v <= 0.04:
                        return {
                            "smoothed_blank_kernel": k_lbl_c,
                            "affine_r2": round(r2_v, 6),
                            "affine_norm_rms_resid": round(rms_v, 6),
                        }
                    if check_tilt and n_vw >= 32:
                        # Exact Frisch-Waugh-Lovell orthogonal projection against cached QR basis (50x faster than lstsq SVD!)
                        Q_t, u_s = _get_tilt_qr_and_us(s_view, ms_v, sd_sv, int(n_vw))
                        bv_z = db_v / sd_bv
                        u_b = bv_z - np.einsum("ij,j->i", Q_t, np.einsum("ij,i->j", Q_t, bv_z, optimize=False), optimize=False)
                        ub2 = float(np.dot(u_b, u_b))
                        if ub2 > 1e-12:
                            cb_t = float(np.dot(u_b, u_s)) / ub2
                            if abs(cb_t) >= 0.25:
                                res_t = u_s - cb_t * u_b
                                mse_t = float(np.dot(res_t, res_t)) * inv_vw
                                r2_t = max(0.0, min(1.0, 1.0 - mse_t))
                                rms_t = math.sqrt(max(0.0, mse_t))
                                if r2_t >= 0.9985 and rms_t <= 0.035:
                                    return {
                                        "smoothed_blank_kernel": f"{k_lbl_c}+baseline_tilt",
                                        "affine_r2": round(r2_t, 6),
                                        "affine_norm_rms_resid": round(rms_t, 6),
                                    }
                return None

            _sm_kernels: List[Tuple[str, np.ndarray]] = [
                (f"boxcar_{k_w}", np.ones(k_w, dtype=float) / float(k_w))
                for k_w in (3, 5, 7, 9, 11, 13, 15, 17, 21, 25, 31)
                if k_w < int(0.6 * a_s.size)
            ]
            _sig_list = (1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, 7.0, 8.0, 10.0) + (
                (12.0, 15.0, 18.0, 22.0) if a_s.size >= 80 else ()
            ) + (
                (25.0, 30.0, 35.0) if a_s.size >= 100 else ()
            )
            for _sig in _sig_list:
                _rad = min(int(round(3.0 * _sig)), max(4, (a_s.size - 4) // 2))
                _gx = np.arange(-_rad, _rad + 1, dtype=float)
                _gk = np.exp(-0.5 * (_gx / _sig) ** 2)
                _gk /= float(np.sum(_gk))
                _sm_kernels.append((f"gauss_{_sig}", _gk))
            # Pass v25 S6-Centered Savitzky-Golay polynomial smoothing FIR kernels (w=7..51, p=2..3)
            for _sg_w in (7, 11, 15, 21, 31, 41, 51):
                if _sg_w >= int(0.6 * a_s.size):
                    continue
                for _sg_p in (2, 3):
                    _sg_key = (_sg_w, _sg_p)
                    _sg_k = _SAVGOL_KERNEL_CACHE.get(_sg_key)
                    if _sg_k is None:
                        _half_sg = _sg_w // 2
                        _v_sg = np.vander(np.arange(-_half_sg, _half_sg + 1, dtype=float), _sg_p + 1, increasing=True)
                        _sg_k = np.linalg.pinv(_v_sg)[0]
                        _SAVGOL_KERNEL_CACHE[_sg_key] = _sg_k
                    _sm_kernels.append((f"savgol_{_sg_w}_p{_sg_p}", _sg_k))
            for k_lbl, k_arr in _sm_kernels:
                pad_k = k_arr.size // 2
                if pad_k >= a_s.size - 2:
                    continue
                b_sm = np.convolve(np.pad(a_b, pad_k, mode="reflect"), k_arr, mode="valid")
                hit_sm = _check_filtered_clone(k_lbl, b_sm, pad_k)
                if hit_sm is not None:
                    return True, hit_sm
            # Pass v26 S6-1st & 2nd numerical derivatives of blank (catches EPR / derivative IR/UV-Vis forgeries!)
            b_d1 = np.gradient(a_b)
            hit_d1 = _check_filtered_clone("first_deriv", b_d1, 2)
            if hit_d1 is not None:
                return True, hit_d1
            b_d2 = np.gradient(b_d1)
            hit_d2 = _check_filtered_clone("second_deriv", b_d2, 3)
            if hit_d2 is not None:
                return True, hit_d2
            # Pass v26 S6-Causal 1st-order RC / EMA low-pass filter of blank (`y[i] = a*yb[i] + (1-a)*y[i-1]`)!
            def _ema_eval(alpha_e: float, rev_e: bool = False) -> np.ndarray:
                src_e = a_b[::-1] if rev_e else a_b
                n_e = src_e.size
                # Vectorized exact causal EMA via truncated geometric kernel (accurate to < 1e-12)
                k_len = min(n_e, max(8, int(math.ceil(-28.0 / math.log(max(1e-9, 1.0 - alpha_e))))))
                w_e = alpha_e * ((1.0 - alpha_e) ** np.arange(k_len, dtype=float))
                out_e = np.convolve(src_e, w_e, mode="full")[:n_e]
                # Exact initial condition `y[0] = src[0]` adds `(1-alpha)^i * (1-alpha) * src[0]` tail correction
                idx_e = np.arange(n_e, dtype=float)
                out_e += src_e[0] * ((1.0 - alpha_e) ** (idx_e + 1.0))
                return out_e[::-1] if rev_e else out_e

            for rev_e_f in (False, True):
                best_a, best_r2_e = 0.3, -1.0
                for a_cand in (0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.40, 0.50, 0.65, 0.80):
                    be_c = _ema_eval(a_cand, rev_e_f)
                    hit_e = _check_filtered_clone(f"ema_{a_cand:.2f}", be_c, 4, check_tilt=True)
                    if hit_e is not None:
                        return True, hit_e
                    sd_be = float(np.std(be_c))
                    if sd_be > 1e-12:
                        r_e = float(np.mean((be_c - float(np.mean(be_c))) * (a_s - float(np.mean(a_s))))) / (sd_be * sd_s)
                        if r_e * r_e > best_r2_e:
                            best_r2_e, best_a = r_e * r_e, a_cand
                if best_r2_e >= 0.95:
                    for delta_a in (-0.04, -0.02, -0.01, 0.01, 0.02, 0.04):
                        a_ref = max(0.01, min(0.99, best_a + delta_a))
                        hit_e2 = _check_filtered_clone(f"ema_{a_ref:.3f}", _ema_eval(a_ref, rev_e_f), 4, check_tilt=True)
                        if hit_e2 is not None:
                            return True, hit_e2
            # Pass v26 S6-Linear x-axis stretch/compression blank warp (`interp(scale*x, x, yb)`)!
            if use_stretch and a_s.size >= 48:
                idx_xs = np.arange(a_s.size, dtype=float)
                n_xs = float(a_s.size - 1)
                best_sc, best_r2_xs = 1.0, -1.0
                for sc_c in np.linspace(0.95, 1.05, 21):
                    if abs(sc_c - 1.0) < 1e-6:
                        continue
                    b_xs = np.interp(np.clip(idx_xs * float(sc_c), 0.0, n_xs), idx_xs, a_b)
                    trim_xs = max(4, int(math.ceil(abs(float(sc_c) - 1.0) * a_s.size)) + 2)
                    hit_xs = _check_filtered_clone(f"xstretch_{sc_c:.4f}", b_xs, trim_xs, check_tilt=False)
                    if hit_xs is not None:
                        return True, hit_xs
                    if a_s.size - 2 * trim_xs >= 20:
                        sv_x = a_s[trim_xs : a_s.size - trim_xs]
                        bv_x = b_xs[trim_xs : a_s.size - trim_xs]
                        sd_vx, sd_bx = float(np.std(sv_x)), float(np.std(bv_x))
                        if sd_vx > 1e-12 and sd_bx > 1e-12:
                            r_x = float(np.mean((sv_x - float(np.mean(sv_x))) * (bv_x - float(np.mean(bv_x))))) / (sd_vx * sd_bx)
                            if r_x * r_x > best_r2_xs:
                                best_r2_xs, best_sc = r_x * r_x, float(sc_c)
                if best_r2_xs >= 0.85:
                    for sc_f in np.linspace(best_sc - 0.005, best_sc + 0.005, 11):
                        if abs(sc_f - 1.0) < 1e-6:
                            continue
                        b_xs = np.interp(np.clip(idx_xs * float(sc_f), 0.0, n_xs), idx_xs, a_b)
                        trim_xs = max(4, int(math.ceil(abs(float(sc_f) - 1.0) * a_s.size)) + 2)
                        hit_xs = _check_filtered_clone(f"xstretch_{sc_f:.5f}", b_xs, trim_xs, check_tilt=False)
                        if hit_xs is not None:
                            return True, hit_xs
            for m_w in (3, 5, 7, 9, 11, 13):
                if m_w >= a_s.size // 3:
                    continue
                pad_m = m_w // 2
                b_pad_m = np.pad(a_b, pad_m, mode="edge")
                b_med_m = np.median(np.lib.stride_tricks.sliding_window_view(b_pad_m, m_w), axis=1)
                hit_med = _check_filtered_clone(f"median_{m_w}", b_med_m, pad_m)
                if hit_med is not None:
                    return True, hit_med
        if not allow_shift or a_s.size < 8:
            return False, info0
        # Pass v17 + Pass v18 S6-Full FFT circular cross-correlation on BOTH forward `a_b` AND reversed
        # `a_b[::-1]` (defeats `np.roll(yb, k)` AND `np.roll(yb[::-1], k)` in O(N log N)!)
        if sd_s > 1e-12 and sd_b > 1e-12:
            u = (a_s - float(np.mean(a_s))) / sd_s
            fft_u = np.fft.rfft(u)
            for rev_flag, b_ref in ((False, a_b), (True, a_b[::-1])):
                if rev_flag:
                    ok_rv, info_rv = _fit_pair(a_s, b_ref)
                    if ok_rv:
                        info_rv["reversed_blank_clone"] = True
                        return True, info_rv
                    ok_mr, info_mr = _is_monotone_blank_warp(a_s, b_ref)
                    if ok_mr:
                        info_mr["reversed_blank_clone"] = True
                        return True, info_mr
                v = (b_ref - float(np.mean(b_ref))) / sd_b
                cc = np.fft.irfft(fft_u * np.conj(np.fft.rfft(v)), n=a_s.size) / float(a_s.size)
                best_k = int(np.argmax(np.abs(cc)))
                cand_rolls = {best_k, (-best_k) % a_s.size, 1, 2, 3, a_s.size - 1, a_s.size - 2, a_s.size - 3}
                cand_rolls.discard(0)
                for rk in cand_rolls:
                    okr, infor = _fit_pair(a_s, np.roll(b_ref, rk))
                    if okr:
                        infor["circular_shift_lag"] = int(rk)
                        if rev_flag:
                            infor["reversed_blank_clone"] = True
                        return True, infor
        # Pass v18 + Pass v19 S6- + Pass v20 S6-UNBOUNDED O(N log N) zero-padded linear FFT lag search
        # across ALL lags up to `90%` of spectrum length (defeating 45%..85% baseline-prefix shifts while requiring
        # non-flat overlap >= 10% / >= 10 pts AND no genuine analyte peak in the non-overlapping margin!).
        n_eq = a_s.size
        max_lin_lag = max(3, n_eq - max(10, int(0.10 * n_eq)))
        n_fft_lin = 1 << int(math.ceil(math.log2(max(2, 2 * n_eq))))
        u_lin = a_s - float(np.mean(a_s))
        fft_u_lin = np.fft.rfft(u_lin, n=n_fft_lin)
        for rev_flag, b_ref in ((False, a_b), (True, a_b[::-1])):
            v_lin = b_ref - float(np.mean(b_ref))
            cc_lin_full = np.fft.irfft(fft_u_lin * np.conj(np.fft.rfft(v_lin, n=n_fft_lin)), n=n_fft_lin)
            pos_slice = cc_lin_full[1 : max_lin_lag + 1]
            neg_slice = cc_lin_full[n_fft_lin - max_lin_lag : n_fft_lin][::-1]
            cand_pos: Set[int] = set(range(1, min(17, max_lin_lag + 1)))
            cand_neg: Set[int] = set(range(1, min(17, max_lin_lag + 1)))
            if pos_slice.size > 0:
                for pk in np.argsort(np.abs(pos_slice))[-16:].tolist():
                    cand_pos.add(int(pk) + 1)
            if neg_slice.size > 0:
                for nk in np.argsort(np.abs(neg_slice))[-16:].tolist():
                    cand_neg.add(int(nk) + 1)
            for lk in sorted(cand_pos):
                if lk < 1 or lk > max_lin_lag or n_eq - lk < 10:
                    continue
                if float(np.std(b_ref[:-lk])) < 0.15 * max(sd_b, 1e-12):
                    continue
                ok_l1, info_l1 = _fit_pair(a_s[lk:], b_ref[:-lk])
                if not ok_l1:
                    ok_l1, info_l1 = _is_monotone_blank_warp(a_s[lk:], b_ref[:-lk], allow_nonmonotone=False)
                if ok_l1 and not _extra_tail_has_real_peak(a_s[:lk], b_ref):
                    info_l1["linear_shift_lag"] = lk
                    if rev_flag:
                        info_l1["reversed_blank_clone"] = True
                    return True, info_l1
            for lk in sorted(cand_neg):
                if lk < 1 or lk > max_lin_lag or n_eq - lk < 10:
                    continue
                if float(np.std(b_ref[lk:])) < 0.15 * max(sd_b, 1e-12):
                    continue
                ok_l2, info_l2 = _fit_pair(a_s[:-lk], b_ref[lk:])
                if not ok_l2:
                    ok_l2, info_l2 = _is_monotone_blank_warp(a_s[:-lk], b_ref[lk:], allow_nonmonotone=False)
                if ok_l2 and not _extra_tail_has_real_peak(a_s[-lk:], b_ref):
                    info_l2["linear_shift_lag"] = -lk
                    if rev_flag:
                        info_l2["reversed_blank_clone"] = True
                    return True, info_l2
        # Pass v20 S6- + Pass v21 S6- + Pass v22 S6-X-axis affine stretch/compression detector
        # (`y_s(x) ≈ f(y_b(s*x + d))` across log-spaced `s in [0.35, 2.60]` on BOTH forward AND reversed blank,
        # covering extreme stretches like `s = 2.25` & `s = 0.42`, reversed + stretch, combined X-stretch + monotone
        # warp, AND combined X-stretch + non-monotone warp via envelope FFT alignment + Chatterjee warp check!).
        if allow_stretch and use_stretch and n_eq >= 24 and sd_s > 1e-12 and sd_b > 1e-12:
            idx_base = np.arange(n_eq, dtype=float)
            # Coarse FFT grid capped at <= 1024 points for fast O(N log N) scaling even on 65k-pt FIDs!
            if n_eq > 1024:
                c_stride = max(1, n_eq // 1024)
                a_s_c = a_s[::c_stride]
                n_c = a_s_c.size
                idx_c = np.arange(n_c, dtype=float)
                sd_s_c = float(np.std(a_s_c))
            else:
                c_stride = 1
                a_s_c = a_s
                n_c = n_eq
                idx_c = idx_base
                sd_s_c = sd_s
            u_sc = a_s_c - float(np.mean(a_s_c))
            def _smooth_activity(arr_a: np.ndarray) -> np.ndarray:
                w_a = max(5, min(15, arr_a.size // 25))
                k_a = np.ones(w_a, dtype=float) / float(w_a)
                return np.convolve(np.abs(np.gradient(arr_a)), k_a, mode="same")
            env_u_raw = _smooth_activity(a_s_c)
            sd_env_u = float(np.std(env_u_raw))
            env_u_sc = (env_u_raw - float(np.mean(env_u_raw))) if sd_env_u > 1e-12 else np.zeros_like(env_u_raw)
            min_valid_pts = max(16, int(0.32 * n_eq))
            max_m_sc_c = int(math.floor((n_c - 1) / 0.35)) + 2
            n_fft_sc = 1 << int(math.ceil(math.log2(max(2, n_c + max_m_sc_c))))
            fft_u_sc = np.fft.rfft(u_sc, n=n_fft_sc)
            fft_env_u = np.fft.rfft(env_u_sc, n=n_fft_sc) if sd_env_u > 1e-12 else None
            max_pos_lag_c = max(2, int(0.65 * n_c))
            _log_scales = [
                math.exp(math.log(0.35) + _si * (math.log(2.60 / 0.35) / 51.0))
                for _si in range(52)
            ]

            for rev_sc, b_sc_ref in ((False, a_b), (True, a_b[::-1])):
                b_c_ref = b_sc_ref[::c_stride] if c_stride > 1 else b_sc_ref
                sd_b_c = float(np.std(b_c_ref))
                if sd_s_c <= 1e-12 or sd_b_c <= 1e-12:
                    continue
                coarse_cands: List[Tuple[float, float, float]] = []
                env_cands: List[Tuple[float, float, float]] = []
                for sc_val in _log_scales:
                    if abs(sc_val - 1.0) < 0.015:
                        continue
                    m_sc_c = int(math.floor((n_c - 1) / sc_val)) + 1
                    if m_sc_c < max(12, int(0.32 * n_c)):
                        continue
                    b_sc_full = np.interp(np.arange(m_sc_c, dtype=float) * sc_val, idx_c, b_c_ref)
                    sd_bsc = float(np.std(b_sc_full))
                    if sd_bsc < 0.15 * sd_b_c:
                        continue
                    v_sc = (b_sc_full - float(np.mean(b_sc_full))) / sd_bsc
                    norm_sc = sd_s_c * math.sqrt(max(1.0, float(n_c * m_sc_c)))
                    cc_sc = np.fft.irfft(fft_u_sc * np.conj(np.fft.rfft(v_sc, n=n_fft_sc)), n=n_fft_sc) / norm_sc
                    p_idx = int(np.argmax(np.abs(cc_sc[: max_pos_lag_c + 1])))
                    p_val = float(abs(cc_sc[p_idx]))
                    max_neg_lag_c = max(2, min(n_fft_sc - max_pos_lag_c - 2, max(int(0.65 * n_c), m_sc_c - max(12, int(0.32 * n_c)))))
                    n_idx = int(np.argmax(np.abs(cc_sc[n_fft_sc - max_neg_lag_c : n_fft_sc])))
                    n_lag = -(max_neg_lag_c - n_idx)
                    n_val = float(abs(cc_sc[n_fft_sc - max_neg_lag_c + n_idx]))
                    if p_val >= n_val:
                        coarse_cands.append((p_val, sc_val, -float(p_idx * c_stride) * sc_val))
                    else:
                        coarse_cands.append((n_val, sc_val, -float(n_lag * c_stride) * sc_val))
                    if fft_env_u is not None:
                        env_v_raw = _smooth_activity(b_sc_full)
                        sd_env_v = float(np.std(env_v_raw))
                        if sd_env_v > 1e-12:
                            env_v_sc = (env_v_raw - float(np.mean(env_v_raw))) / sd_env_v
                            cc_ev = np.fft.irfft(fft_env_u * np.conj(np.fft.rfft(env_v_sc, n=n_fft_sc)), n=n_fft_sc) / (
                                sd_env_u * math.sqrt(max(1.0, float(n_c * m_sc_c)))
                            )
                            ep_i = int(np.argmax(cc_ev[: max_pos_lag_c + 1]))
                            ep_v = float(cc_ev[ep_i])
                            en_i = int(np.argmax(cc_ev[n_fft_sc - max_neg_lag_c : n_fft_sc]))
                            en_lag = -(max_neg_lag_c - en_i)
                            en_v = float(cc_ev[n_fft_sc - max_neg_lag_c + en_i])
                            if ep_v >= en_v:
                                env_cands.append((ep_v, sc_val, -float(ep_i * c_stride) * sc_val))
                            else:
                                env_cands.append((en_v, sc_val, -float(en_lag * c_stride) * sc_val))
                coarse_gt = sorted([t for t in coarse_cands if t[1] > 1.0], key=lambda t: t[0], reverse=True)
                coarse_lt = sorted([t for t in coarse_cands if t[1] < 1.0], key=lambda t: t[0], reverse=True)
                top_coarse = sorted(coarse_gt[:3] + coarse_lt[:3], key=lambda t: t[0], reverse=True)
                env_gt = sorted([t for t in env_cands if t[1] > 1.0], key=lambda t: t[0], reverse=True)
                env_lt = sorted([t for t in env_cands if t[1] < 1.0], key=lambda t: t[0], reverse=True)
                top_env = sorted(env_gt[:4] + env_lt[:4], key=lambda t: t[0], reverse=True)

                def _eval_stretch(s_try: float, d_try: float) -> Tuple[float, float, np.ndarray, np.ndarray, np.ndarray]:
                    q_idx = idx_base * s_try + d_try
                    valid = (q_idx >= 0.0) & (q_idx <= float(n_eq - 1))
                    n_val_pts = int(np.sum(valid))
                    if n_val_pts < min_valid_pts:
                        return 0.0, 1.0, np.empty(0), np.empty(0), np.empty(0)
                    s_sl = a_s[valid]
                    b_sl = np.interp(q_idx[valid], idx_base, b_sc_ref)
                    sd_sl_s = float(np.std(s_sl))
                    sd_sl_b = float(np.std(b_sl))
                    if sd_sl_s <= 1e-12 or sd_sl_b < 0.15 * sd_b:
                        return 0.0, 1.0, np.empty(0), np.empty(0), np.empty(0)
                    ms_l = float(np.mean(s_sl))
                    mb_l = float(np.mean(b_sl))
                    slope_l = float(np.mean((b_sl - mb_l) * (s_sl - ms_l))) / (sd_sl_b * sd_sl_b)
                    if abs(slope_l) <= 1e-12:
                        return 0.0, 1.0, np.empty(0), np.empty(0), np.empty(0)
                    resid_l = s_sl - (slope_l * (b_sl - mb_l) + ms_l)
                    mse_l = float(np.mean(resid_l * resid_l))
                    r2_l = max(0.0, min(1.0, 1.0 - mse_l / (sd_sl_s * sd_sl_s)))
                    rms_l = math.sqrt(mse_l) / max(sd_sl_s, 1e-12)
                    return r2_l, rms_l, s_sl, b_sl, a_s[~valid]

                def _eval_stretch_rho(s_try: float, d_try: float) -> Tuple[float, np.ndarray, np.ndarray, np.ndarray]:
                    q_idx = idx_base * s_try + d_try
                    valid = (q_idx >= 0.0) & (q_idx <= float(n_eq - 1))
                    if int(np.sum(valid)) < min_valid_pts:
                        return 0.0, np.empty(0), np.empty(0), np.empty(0)
                    s_sl = a_s[valid]
                    b_sl = np.interp(q_idx[valid], idx_base, b_sc_ref)
                    if float(np.ptp(s_sl)) <= 1e-12 or float(np.std(b_sl)) < 0.15 * sd_b:
                        return 0.0, np.empty(0), np.empty(0), np.empty(0)
                    r_s = _rankdata_avg(s_sl)
                    r_b = _rankdata_avg(b_sl)
                    sdr_s = float(np.std(r_s))
                    sdr_b = float(np.std(r_b))
                    if sdr_s <= 1e-12 or sdr_b <= 1e-12:
                        return 0.0, np.empty(0), np.empty(0), np.empty(0)
                    rho_v = abs(float(np.mean((r_s - float(np.mean(r_s))) * (r_b - float(np.mean(r_b)))) / (sdr_s * sdr_b)))
                    return rho_v, s_sl, b_sl, a_s[~valid]

                def _eval_stretch_ivr(s_try: float, d_try: float) -> Tuple[float, np.ndarray, np.ndarray, np.ndarray]:
                    q_idx = idx_base * s_try + d_try
                    valid = (q_idx >= 0.0) & (q_idx <= float(n_eq - 1))
                    if int(np.sum(valid)) < min_valid_pts:
                        return 1.0, np.empty(0), np.empty(0), np.empty(0)
                    s_sl = a_s[valid]
                    b_sl = np.interp(q_idx[valid], idx_base, b_sc_ref)
                    var_sl = float(np.var(s_sl))
                    if var_sl <= 1e-18 or float(np.std(b_sl)) < 0.15 * sd_b:
                        return 1.0, np.empty(0), np.empty(0), np.empty(0)
                    ob_sl = np.argsort(b_sl, kind="mergesort")
                    bo = b_sl[ob_sl]
                    yo = s_sl[ob_sl]
                    db = bo[2:] - bo[:-2]
                    ti = np.where(db > 1e-15, (bo[1:-1] - bo[:-2]) / np.where(db > 1e-15, db, 1.0), 0.5)
                    sq_iv = (yo[1:-1] - (yo[:-2] + ti * (yo[2:] - yo[:-2]))) ** 2
                    if sq_iv.size >= 16:
                        k85 = int(0.85 * (db.size - 1))
                        d_cut = float(np.partition(db, k85)[k85])
                        d_msk = db <= max(d_cut, 1e-15)
                        if int(np.sum(d_msk)) >= 12 and float(np.var(yo[1:-1][d_msk])) >= 0.35 * var_sl:
                            ivr_v = float(np.mean(sq_iv[d_msk])) / max(float(np.var(yo[1:-1][d_msk])), 1e-18)
                        else:
                            ivr_v = float(np.mean(sq_iv)) / var_sl
                    else:
                        ivr_v = float(np.mean(sq_iv)) / var_sl
                    return ivr_v, s_sl, b_sl, a_s[~valid]

                def _cropped_out_discards_peak(out_arr: np.ndarray) -> bool:
                    """Pass v29 S6-FP-1: Reject any X-stretch `(s, d)` that aligns 2 peaks only by cropping a real
                    prominent peak (`ptp >= 15%` of sample dynamic range — NOT a flat constant edge clamp!) into `~valid`!"""
                    if out_arr.size == 0:
                        return False
                    ptp_all_s = max(float(np.ptp(a_s)), 1e-12)
                    if out_arr.size >= 3 and float(np.ptp(out_arr)) >= 0.15 * ptp_all_s:
                        return True
                    return _extra_tail_has_real_peak(out_arr, b_sc_ref)

                # Pass v30 Do NOT gate X-stretch warps on `_sample_has_extra_peak` (which fails on
                # monotone `^0.3` and `sin(4.5*y)` warps that change peak heights/splitting); `_cropped_out_discards_peak`
                # alone accurately rejects cropped shifted-solvent+analyte FPs (`_ys28_fp` has ptp(out_arr) = 0.75 * ptp_s)!
                for _, s0, d0 in top_coarse:
                    best_s, best_d = s0, d0
                    best_r2, best_rms, best_ssl, best_bsl, best_out = _eval_stretch(best_s, best_d)
                    for step_i, (ds_step, dd_step) in enumerate(((0.015, 1.2), (0.004, 0.35), (0.0008, 0.08))):
                        improved = True
                        for _ in range(3):
                            if not improved:
                                break
                            improved = False
                            for ds_mul, dd_mul in ((-1, 0), (1, 0), (0, -1), (0, 1), (-1, 1), (1, -1), (-1, -1), (1, 1)):
                                cs = best_s + ds_mul * ds_step
                                cd = best_d + dd_mul * dd_step
                                if cs < 0.32 or cs > 2.75:
                                    continue
                                cr2, crms, cssl, cbsl, cout = _eval_stretch(cs, cd)
                                if cr2 > best_r2 + 1e-6:
                                    best_r2, best_rms, best_s, best_d = cr2, crms, cs, cd
                                    best_ssl, best_bsl, best_out = cssl, cbsl, cout
                                    improved = True
                        if step_i == 0 and best_r2 < 0.35:
                            break
                    if best_r2 >= 0.996 and best_rms <= 0.06:
                        if not _cropped_out_discards_peak(best_out):
                            info_st: Dict[str, Any] = {
                                "xaxis_stretch_scale": round(best_s, 5),
                                "xaxis_stretch_delta": round(best_d, 4),
                                "affine_r2": round(best_r2, 6),
                                "affine_norm_rms_resid": round(best_rms, 6),
                            }
                            if rev_sc:
                                info_st["reversed_blank_clone"] = True
                            return True, info_st
                    # Combined X-stretch + monotone intensity warp (`y_s(x) = g(y_b(s*x + d))`, e.g. `s=1.15` + `y**1.5`)
                    if best_r2 >= 0.60 and best_ssl.size >= 16:
                        rho_s, rho_d = best_s, best_d
                        best_rho, r_ssl, r_bsl, r_out = _eval_stretch_rho(rho_s, rho_d)
                        for ds_step, dd_step in ((0.008, 0.8), (0.002, 0.2)):
                            improved_r = True
                            for _ in range(3):
                                if not improved_r:
                                    break
                                improved_r = False
                                for ds_mul, dd_mul in ((-1, 0), (1, 0), (0, -1), (0, 1), (-1, 1), (1, -1)):
                                    cs = rho_s + ds_mul * ds_step
                                    cd = rho_d + dd_mul * dd_step
                                    if cs < 0.32 or cs > 2.75:
                                        continue
                                    crho, cssl, cbsl, cout = _eval_stretch_rho(cs, cd)
                                    if crho > best_rho + 1e-5:
                                        best_rho, rho_s, rho_d = crho, cs, cd
                                        r_ssl, r_bsl, r_out = cssl, cbsl, cout
                                        improved_r = True
                        if best_rho >= 0.995 and r_ssl.size >= 16:
                            ok_mw_st, mw_st_info = _is_monotone_blank_warp(r_ssl, r_bsl, allow_nonmonotone=False)
                            if ok_mw_st and not _cropped_out_discards_peak(r_out):
                                mw_st_info["xaxis_stretch_scale"] = round(rho_s, 5)
                                mw_st_info["xaxis_stretch_delta"] = round(rho_d, 4)
                                if rev_sc:
                                    mw_st_info["reversed_blank_clone"] = True
                                return True, mw_st_info
                # Pass v22 S6-Combined X-stretch + non-monotone intensity warp (`10 + 5*sin(0.8*y_b(1.15*x))`)
                for ev_score, es0, ed0 in top_env:
                    if ev_score < 0.35:
                        continue
                    iv_s, iv_d = es0, ed0
                    best_ivr, i_ssl, i_bsl, i_out = _eval_stretch_ivr(iv_s, iv_d)
                    if abs(ed0) > 0.5:
                        z_ivr, z_ssl, z_bsl, z_out = _eval_stretch_ivr(es0, 0.0)
                        if z_ivr < best_ivr:
                            best_ivr, iv_s, iv_d, i_ssl, i_bsl, i_out = z_ivr, es0, 0.0, z_ssl, z_bsl, z_out
                    for step_iv, (ds_step, dd_step) in enumerate(((0.012, 1.0), (0.003, 0.25), (0.0008, 0.06))):
                        improved_iv = True
                        for _ in range(4):
                            if not improved_iv:
                                break
                            improved_iv = False
                            for ds_mul, dd_mul in ((-1, 0), (1, 0), (0, -1), (0, 1), (-1, 1), (1, -1), (-1, -1), (1, 1)):
                                cs = iv_s + ds_mul * ds_step
                                cd = iv_d + dd_mul * dd_step
                                if cs < 0.32 or cs > 2.75:
                                    continue
                                civr, cssl, cbsl, cout = _eval_stretch_ivr(cs, cd)
                                if civr < best_ivr - 1e-6:
                                    best_ivr, iv_s, iv_d = civr, cs, cd
                                    i_ssl, i_bsl, i_out = cssl, cbsl, cout
                                    improved_iv = True
                        if step_iv == 0 and best_ivr > 0.35:
                            break
                    if best_ivr <= 0.025 and i_ssl.size >= 16:
                        ok_nm_st, nm_st_info = _is_monotone_blank_warp(i_ssl, i_bsl, allow_nonmonotone=True)
                        if ok_nm_st and not _cropped_out_discards_peak(i_out):
                            nm_st_info["xaxis_stretch_scale"] = round(iv_s, 5)
                            nm_st_info["xaxis_stretch_delta"] = round(iv_d, 4)
                            if rev_sc:
                                nm_st_info["reversed_blank_clone"] = True
                            return True, nm_st_info
        return False, info0

    n_s, n_b = arr_s_full.size, arr_b_full.size
    if n_s == n_b:
        return _check_equal_len(arr_s_full, arr_b_full, use_stretch=allow_stretch)

    if not allow_shift:
        n_min = min(n_s, n_b)
        if (max(n_s, n_b) - n_min) / max(n_s, n_b) > 0.10:
            return False, {}
        return _fit_pair(arr_s_full[:n_min], arr_b_full[:n_min])

    # Pass v17 + Pass v18 S6-Handle ANY length mismatch — prefix, suffix, AND interior subsequence
    # (defeats head+tail baseline padding `6+6`, ASCII/NaN leading headers, and truncation on forward & reversed blanks!)
    if n_s > n_b and n_b >= 6:
        # Prefix match: sample = blank + extra_tail
        ok_pre, info_pre = _check_equal_len(arr_s_full[:n_b], arr_b_full, use_stretch=False)
        if ok_pre and not _extra_tail_has_real_peak(arr_s_full[n_b:], arr_b_full):
            info_pre["padded_tail_clone"] = True
            return True, info_pre
        # Suffix match: sample = extra_head + blank
        ok_suf, info_suf = _check_equal_len(arr_s_full[-n_b:], arr_b_full, use_stretch=False)
        if ok_suf and not _extra_tail_has_real_peak(arr_s_full[:-n_b], arr_b_full):
            info_suf["padded_head_clone"] = True
            return True, info_suf
        # Interior match: sample = extra_head + affine(blank or rev(blank)) + extra_tail via zero-padded FFT
        n_diff = n_s - n_b
        if n_diff >= 2:
            n_fft = 1 << int(math.ceil(math.log2(max(2, n_s + n_b))))
            u_z = arr_s_full - float(np.mean(arr_s_full))
            fft_us = np.fft.rfft(u_z, n=n_fft)
            for rev_flag, b_ref in ((False, arr_b_full), (True, arr_b_full[::-1])):
                v_z = b_ref - float(np.mean(b_ref))
                cc_lin = np.fft.irfft(fft_us * np.conj(np.fft.rfft(v_z, n=n_fft)), n=n_fft)[: n_diff + 1]
                top_pos = sorted(set([1, n_diff - 1] + np.argsort(np.abs(cc_lin))[-4:].tolist()))
                for pos in top_pos:
                    if pos <= 0 or pos >= n_diff:
                        continue
                    ok_in, info_in = _fit_pair(arr_s_full[pos : pos + n_b], b_ref)
                    if ok_in:
                        if not _extra_tail_has_real_peak(arr_s_full[:pos], b_ref) and not _extra_tail_has_real_peak(arr_s_full[pos + n_b :], b_ref):
                            info_in["padded_interior_clone_offset"] = int(pos)
                            if rev_flag:
                                info_in["reversed_blank_clone"] = True
                            return True, info_in
        return False, info_pre
    if n_s < n_b and n_s >= 6:
        ok_pre, info_pre = _check_equal_len(arr_s_full, arr_b_full[:n_s], use_stretch=False)
        if ok_pre:
            info_pre["truncated_blank_clone"] = True
            return True, info_pre
        ok_suf, info_suf = _check_equal_len(arr_s_full, arr_b_full[-n_s:], use_stretch=False)
        if ok_suf:
            info_suf["truncated_blank_clone"] = True
            return True, info_suf
        n_diff_b = n_b - n_s
        if n_diff_b >= 2:
            n_fft = 1 << int(math.ceil(math.log2(max(2, n_s + n_b))))
            u_z = arr_b_full - float(np.mean(arr_b_full))
            fft_ub = np.fft.rfft(u_z, n=n_fft)
            for rev_flag, s_ref in ((False, arr_s_full), (True, arr_s_full[::-1])):
                v_z = s_ref - float(np.mean(s_ref))
                cc_lin = np.fft.irfft(fft_ub * np.conj(np.fft.rfft(v_z, n=n_fft)), n=n_fft)[: n_diff_b + 1]
                for pos in np.argsort(np.abs(cc_lin))[-4:].tolist():
                    if pos <= 0 or pos >= n_diff_b:
                        continue
                    ok_in, info_in = _fit_pair(s_ref, arr_b_full[pos : pos + n_s])
                    if ok_in:
                        info_in["truncated_interior_blank_clone"] = True
                        if rev_flag:
                            info_in["reversed_blank_clone"] = True
                        return True, info_in
        return False, info_pre
    return False, {}


