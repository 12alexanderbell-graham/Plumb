"""Donor-level pseudobulk statistics, permutation testing, and preregistration receipts.

Provides signed preregistration commitment receipts, multiplicity adjustments (BH/Holm),
and independent raw-CSV donor cohort analysis used by Plumb's biology verifier.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)

def create_signed_commitment_receipt(
    tsa_keypair: Ed25519Keypair,
    *,
    commitment_receipt_id: str,
    protocol_sha256: str,
    analysis_script_sha256: str,
    committed_at_utc: str = "2026-01-15T00:00:00Z",
) -> Dict[str, Any]:
    """Create a cryptographically Ed25519-signed preregistration CommitmentReceipt."""
    body = {
        "commitment_receipt_id": commitment_receipt_id,
        "protocol_sha256": protocol_sha256,
        "analysis_script_sha256": analysis_script_sha256,
        "committed_at_utc": committed_at_utc,
        "tsa_key_id": tsa_keypair.key_id,
    }
    canon = jcs_canonical_bytes(body)
    sig_hex = tsa_keypair.sign_bytes(canon)
    return {
        **body,
        "signature": {
            "algorithm": "Ed25519",
            "canonicalization": "RFC8785-JCS",
            "key_id": tsa_keypair.key_id,
            "sig_hex": sig_hex,
        },
    }


def verify_commitment_receipt(
    receipt: Dict[str, Any],
    *,
    expected_commitment_id: str,
    expected_protocol_sha256: str,
    expected_script_sha256: str,
    trusted_tsa_public_keys: Optional[Dict[str, bytes]],
) -> bool:
    """Verify Ed25519 signature and exact file SHA-256 bindings on a preregistration CommitmentReceipt."""
    if not trusted_tsa_public_keys or not isinstance(receipt, dict):
        return False
    if receipt.get("commitment_receipt_id") != expected_commitment_id:
        return False
    if receipt.get("protocol_sha256") != expected_protocol_sha256:
        return False
    if receipt.get("analysis_script_sha256") != expected_script_sha256:
        return False
    sig = receipt.get("signature")
    if not isinstance(sig, dict) or sig.get("algorithm") != "Ed25519":
        return False
    kid = sig.get("key_id")
    if not kid or kid != receipt.get("tsa_key_id") or kid not in trusted_tsa_public_keys:
        return False
    body = {k: v for k, v in receipt.items() if k != "signature"}
    try:
        sig_bytes = bytes.fromhex(str(sig["sig_hex"]))
    except Exception:
        return False
    return ed25519_verify(trusted_tsa_public_keys[kid], jcs_canonical_bytes(body), sig_bytes)


def _script_consumes_challenge_seed(script_src: str) -> bool:
    """AST check verifying a stochastic script reads `--seed` or `OPENCLOSE_CHALLENGE_SEED` into a dynamic RNG."""
    try:
        tree = ast.parse(script_src)
    except SyntaxError:
        return False

    reads_seed_input = False
    seeds_rng_dynamically = False
    for node in ast.walk(tree):
        if isinstance(node, ast.Subscript):
            sl = node.slice
            if isinstance(sl, ast.Constant) and sl.value == "OPENCLOSE_CHALLENGE_SEED":
                reads_seed_input = True
        elif isinstance(node, ast.Call):
            fn = node.func
            fn_name = fn.attr if isinstance(fn, ast.Attribute) else (fn.id if isinstance(fn, ast.Name) else "")
            if fn_name in ("getenv", "get"):
                for arg in node.args:
                    if isinstance(arg, ast.Constant) and arg.value == "OPENCLOSE_CHALLENGE_SEED":
                        reads_seed_input = True
            if fn_name == "add_argument":
                for arg in node.args:
                    if isinstance(arg, ast.Constant) and arg.value == "--seed":
                        reads_seed_input = True
            if fn_name in ("Random", "seed", "default_rng", "RandomState"):
                if node.args and not isinstance(node.args[0], ast.Constant):
                    seeds_rng_dynamically = True
                for kw in node.keywords:
                    if kw.arg in ("seed", "x", "a") and not isinstance(kw.value, ast.Constant):
                        seeds_rng_dynamically = True
        elif isinstance(node, ast.Compare):
            if any(isinstance(c, ast.Constant) and c.value == "--seed" for c in [node.left, *node.comparators]):
                reads_seed_input = True
    return reads_seed_input and seeds_rng_dynamically


def _adjust_pvalues(method: str, raw_pvals: Sequence[float]) -> List[float]:
    """Compute exact verifier-side adjusted p-values for standard multiplicity procedures."""
    m = len(raw_pvals)
    if m == 0:
        return []
    p = [min(1.0, max(0.0, float(x))) for x in raw_pvals]
    if method == "BONFERRONI":
        return [min(1.0, x * m) for x in p]
    if method == "HOLM":
        order = sorted(range(m), key=lambda i: p[i])
        adj = [0.0] * m
        running = 0.0
        for rank, idx in enumerate(order):
            val = min(1.0, p[idx] * (m - rank))
            running = max(running, val)
            adj[idx] = running
        return adj
    if method in ("BENJAMINI_HOCHBERG_FDR", "STOREY_Q"):
        order = sorted(range(m), key=lambda i: p[i])
        adj = [0.0] * m
        running = 1.0
        for rank in range(m - 1, -1, -1):
            idx = order[rank]
            val = min(1.0, p[idx] * m / (rank + 1))
            running = min(running, val)
            adj[idx] = running
        return adj
    if method == "BENJAMINI_YEKUTIELI":
        c_m = sum(1.0 / k for k in range(1, m + 1))
        order = sorted(range(m), key=lambda i: p[i])
        adj = [0.0] * m
        running = 1.0
        for rank in range(m - 1, -1, -1):
            idx = order[rank]
            val = min(1.0, p[idx] * m * c_m / (rank + 1))
            running = min(running, val)
            adj[idx] = running
        return adj
    # H-05: Never return unadjusted raw p-values for fallback/Bayesian/alpha-spending methods — apply BH-FDR floor!
    order = sorted(range(m), key=lambda i: p[i])
    adj = [0.0] * m
    running = 1.0
    for rank in range(m - 1, -1, -1):
        idx = order[rank]
        val = min(1.0, p[idx] * m / (rank + 1))
        running = min(running, val)
        adj[idx] = running
    return adj


def _check_multiplicity_floor(method: str, raw_pvals: List[float], reported_adj: List[float], exec_tests: int) -> bool:
    """Recompute exact verifier-side lower bound on adjusted p/q values across ALL 9 schema methods (closes F-10 & H-05!)."""
    if not raw_pvals or not reported_adj:
        return False
    if any(not math.isfinite(p) or p < 0.0 or p > 1.0 for p in raw_pvals + reported_adj):
        return False
    if len(raw_pvals) < exec_tests or len(reported_adj) != len(raw_pvals):
        return False
    m = len(raw_pvals)
    s_p = sorted(raw_pvals)
    min_adj = min(reported_adj)
    bh_min = min(min(1.0, p * m / (idx + 1)) for idx, p in enumerate(s_p))

    if method in ("BONFERRONI", "HOLM"):
        expected_min = min(1.0, s_p[0] * m)
        return min_adj + 1e-9 >= expected_min
    if method == "BENJAMINI_HOCHBERG_FDR":
        return min_adj + 1e-9 >= bh_min
    if method == "BENJAMINI_YEKUTIELI":
        c_m = sum(1.0 / k for k in range(1, m + 1))
        by_min = min(min(1.0, p * m * c_m / (idx + 1)) for idx, p in enumerate(s_p))
        return min_adj + 1e-9 >= by_min
    if method == "STOREY_Q":
        if m > 1:
            if any(a + 1e-12 < r for a, r in zip(reported_adj, raw_pvals)):
                return False
            n_null_like = sum(1 for p in raw_pvals if p > 0.05)
            pi0_lb = max(0.5, n_null_like / float(m)) if n_null_like > 0 else 0.5
            if min_adj + 1e-9 < max(s_p[0], pi0_lb * bh_min):
                return False
            if 0.0 < s_p[0] < 1.0 and any(p > s_p[0] + 1e-12 for p in raw_pvals) and min_adj <= s_p[0] + 1e-12:
                return False
        return True
    # H-05: For PERMUTATION_MAX_T, BAYESIAN_HIERARCHICAL, ALPHA_SPENDING_OR_EVALUE, etc., enforce
    # element-wise monotonicity AND at least BH-FDR lower bound (defeating `+1e-6` on raw min_p under 20-endpoint p-hacking!)
    if m > 1:
        if any(a + 1e-12 < r for a, r in zip(reported_adj, raw_pvals)):
            return False
        if min_adj + 1e-9 < bh_min:
            return False
    return True


def _sbx_analyze_bio_raw_csv(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Verifier-owned raw-CSV pseudobulk aggregation, batch-confounding check, and K-seed permutation tests."""
    csv_path = Path(payload["dataset_path"])
    unit_level = str(payload["independent_unit_level"]).lower()
    method = str(payload["multiple_testing_method"])
    seeds: List[int] = [int(s) for s in payload["seeds"]]

    with csv_path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        cols = list(reader.fieldnames or [])
        rows = list(reader)

    if len(rows) < 4 or not cols:
        return {"ok": False, "error": "Biological dataset CSV must have header and >= 4 rows"}

    # Identify independent-unit column
    unit_candidates = [unit_level, f"{unit_level}_id", "donor_id", "patient_id", "subject_id", "mouse_id", "cage_id", "cluster_id"]
    unit_col = next((c for c in cols if c.lower() in unit_candidates), None)
    if unit_col is None:
        return {"ok": False, "error": f"CSV missing independent-unit column (expected one of {unit_candidates[:4]}, got {cols})"}

    group_col = next((c for c in cols if c.lower() in ("group", "arm", "treatment", "condition")), None)
    if group_col is None:
        return {"ok": False, "error": f"CSV missing `group`/`treatment`/`condition` column (got {cols})"}

    # Pass v17 + Pass v18 S7-Check ALL declared `experimental_hierarchy.batch_variables`, standard
    # batch/plate/site/hospital/clinic/lab columns, PLUS any remaining undeclared low-cardinality non-numeric
    # categorical covariate columns (catches 100% / V>=0.85 confounding in arbitrarily named columns like `hospital`!)
    declared_batch_low = {str(b).strip().lower() for b in (payload.get("batch_variables") or []) if str(b).strip()}
    _BATCH_EXACT = {
        "batch_id", "batch", "plate", "plate_id", "site", "site_id", "site_num", "center", "center_id", "centre", "centre_id",
        "run_batch", "seq_batch", "flowcell", "lane", "cohort_batch", "study_site", "ward", "ward_id", "ward_num",
        "hospital", "hospital_id", "clinic", "clinic_id", "facility", "facility_id", "cohort", "cohort_id",
        "block", "block_id", "stratum", "strata", "cage", "cage_id", "tank", "pen", "room", "floor", "location", "region",
        "lab", "lab_id", "institution", "operator", "technician", "instrument", "scanner", "slide", "chip", "well", "tray", "pool",
    }
    batch_cols: List[str] = []
    for c in cols:
        if c in (unit_col, group_col):
            continue
        cl = c.lower()
        if (
            cl in declared_batch_low
            or cl in _BATCH_EXACT
            or cl.endswith(("_batch", "_plate", "_site", "_lane", "_center", "_centre", "_flowcell", "_hospital", "_clinic", "_lab", "_facility", "_ward", "_block", "_stratum", "_cohort"))
            or cl.startswith(("batch_", "plate_", "site_", "run_batch", "hospital_", "clinic_", "ward_", "center_", "centre_", "facility_", "lab_"))
        ):
            batch_cols.append(c)

    # Detect survival cohort (`SURVIVAL_COX_KM` or `(surv_time|time)` + `(event|status_event)`) so the survival
    # time outcome is NEVER misclassified as a confounding batch `time_col` and the 0/1 censoring indicator does not
    # replace survival time as the sole endpoint!
    _study_design_early = str(payload.get("study_design") or "").strip().upper()
    _low_cols_s = {c.lower(): c for c in cols if c not in (unit_col, group_col)}
    _surv_time_col: Optional[str] = None
    _surv_event_col: Optional[str] = None
    if (
        (_study_design_early == "SURVIVAL_COX_KM" or ("surv_time" in _low_cols_s or "time" in _low_cols_s))
        and ("event" in _low_cols_s or "status_event" in _low_cols_s)
    ):
        _surv_time_col = _low_cols_s.get("surv_time") or _low_cols_s.get("time")
        _surv_event_col = _low_cols_s.get("status_event") or _low_cols_s.get("event")

    # Also detect any temporal/timepoint column so `TEMPORAL_CUTOFF` split manifests can be genuinely validated!
    _TIME_EXACT = {"time", "timepoint", "date", "visit", "period", "year", "day", "week", "month", "timestamp", "collection_date"}
    time_cols: List[str] = [
        c for c in cols
        if c not in (unit_col, group_col)
        and c != _surv_time_col
        and (
            c.lower() in _TIME_EXACT or c.lower().endswith(("_date", "_time", "_timepoint", "_period", "_year", "_visit"))
        )
    ]

    _GROUP_SYNONYMS_EXCL = {
        "group", "arm", "treatment", "condition", "status", "label", "class", "target",
        "diagnosis", "phenotype", "outcome", "response", "case_control", "cohort_arm",
    }
    _STANDARD_ARM_STATUS_VALS = {
        "control", "ctrl", "treated", "treatment", "case", "cases", "controls", "placebo", "vehicle", "sham",
        "wt", "wildtype", "wild_type", "ko", "knockout", "mutant", "healthy", "diseased", "normal", "tumor", "tumour",
        "responder", "nonresponder", "non-responder", "positive", "negative", "pos", "neg", "alive", "dead",
        "survived", "deceased", "yes", "no", "true", "false", "0", "1", "a", "b",
    }
    group_vals_low = {str(r.get(group_col, "")).strip().lower() for r in rows if str(r.get(group_col, "")).strip()}
    meta_cols = {unit_col, group_col} | set(batch_cols) | set(time_cols)
    if _surv_time_col is not None and _surv_event_col is not None:
        meta_cols.add(_surv_event_col)
    for c in cols:
        if c.lower() in ("cell_id", "obs_id", "sample_id", "row_id", "replicate_id"):
            meta_cols.add(c)

    endpoint_cols: List[str] = []
    baseline_cov_cols: List[str] = []
    extra_cat_cols: List[str] = []
    int_like_endpoint_meta: Dict[str, Set[str]] = {}
    _NA_TOKENS = {"", "na", "n/a", "nan", "null", "none", "inf", "-inf", "+inf", "infinity"}
    # Pass v24 S7-FP-1: Standard clinical/biomedical baseline demographic & QC covariates should NOT inflate
    # `n_endpoints` under `SINGLE_PRIMARY_ENDPOINT` when >=1 other numeric endpoint exists (while low-cardinality
    # discrete covariates are STILL audited for donor-level batch confounding!).
    _BASELINE_COVARIATE_EXACT = {
        "age", "age_yr", "age_yrs", "age_year", "age_years", "patient_age", "donor_age", "subject_age", "baseline_age",
        "sample_age", "bmi", "body_mass_index", "baseline_bmi",
        "height", "height_cm", "height_m", "height_in", "baseline_height",
        "weight", "weight_kg", "weight_lb", "body_weight", "baseline_weight",
        "sex", "gender", "smoking", "smoker", "smoking_status", "pack_years", "ethnicity", "race", "ancestry",
        "rin", "pmi", "read_depth", "library_size", "sequencing_depth", "gc_content", "mito_pct", "pct_mt", "n_genes", "n_counts",
        "storage_days", "storage_time", "storage_hours", "storage_months", "storage_temp", "storage_temperature",
        "days_stored", "shelf_life", "freeze_thaw", "freeze_thaw_cycles", "thaw_cycles", "freeze_time", "thaw_time",
        "cold_ischemia", "warm_ischemia", "ischemia_time", "fixation_time", "formalin_time", "postmortem_interval",
        "processing_time", "processing_hours", "processing_delay", "prep_time", "isolation_time", "hold_time", "wait_time",
        "collection_time", "harvest_time", "time_to_freeze", "hours_to_freeze", "hours_to_process",
        "passage", "passage_num", "passage_number", "viability", "cell_viability", "ambient_temp", "humidity",
    }
    _PREANALYTICAL_COV_TOKENS = {
        "storage", "stored", "freeze", "frozen", "thaw", "ischemia", "fixation", "formalin",
        "postmortem", "pmi", "rin", "passage", "viability", "sequencing", "library",
        "preanalytical", "humidity", "shelf",
    }
    _PREANALYTICAL_COV_PREFIXES = (
        "baseline_", "cov_", "covariate_", "storage_", "freeze_", "thaw_", "processing_",
        "prep_", "isolation_", "collection_", "harvest_", "hold_time", "wait_time",
        "ambient_temp", "time_to_freeze", "hours_to_",
    )
    _PREANALYTICAL_COV_SUFFIXES = (
        "_storage", "_stored", "_delay", "_hold_time", "_wait_time", "_prep_time",
        "_processing_time", "_read_depth", "_mito_pct", "_gc_content",
    )
    _UNDECLARED_ID_CONFOUNDER_SFX = (
        "_id", "_code", "_num", "_batch", "_site", "_ward", "_clinic", "_center", "_centre",
        "_lab", "_plate", "_hospital", "_facility", "_cohort", "_operator", "_technician", "_block", "_stratum",
        "_run", "_prep", "_lane", "_chip", "_wave", "_rack", "_well", "_tray", "_shift", "_cage", "_litter",
    )
    _UNDECLARED_CONFOUNDER_TOKENS = {
        "batch", "process", "processing", "run", "prep", "lane", "chip", "wave", "plate",
        "site", "ward", "clinic", "center", "centre", "lab", "hospital", "facility", "cohort",
        "operator", "tech", "technician", "block", "stratum", "rack", "well", "tray",
        "shift", "instrument", "machine", "cluster", "cage", "litter", "id", "code", "num", "idx", "index",
    }
    allow_missing_endpoints = bool(payload.get("allow_missing_endpoints", False))
    missing_counts_per_endpoint: Dict[str, int] = {}
    for c in cols:
        if c in meta_cols:
            continue
        cl_c = c.lower()
        cl_tokens = set(re.split(r"[^a-z0-9]+", cl_c))
        n_finite = 0
        n_na_or_nonfinite = 0
        n_nonnumeric_str = 0
        int_like_vals: Set[int] = set()
        finite_str_vals: Set[str] = set()
        str_vals_low: Set[str] = set()
        all_int_like = True
        for r in rows:
            cell = str(r.get(c, "")).strip()
            if cell:
                str_vals_low.add(cell.lower())
            if cell.lower() in _NA_TOKENS:
                n_na_or_nonfinite += 1
                all_int_like = False
                continue
            try:
                v = float(cell)
                if math.isfinite(v):
                    n_finite += 1
                    finite_str_vals.add(f"{v:.12g}")
                    if v == int(v):
                        int_like_vals.add(int(v))
                    else:
                        all_int_like = False
                else:
                    n_na_or_nonfinite += 1
                    all_int_like = False
            except ValueError:
                n_nonnumeric_str += 1
                all_int_like = False
        is_clean_or_allowed_missing = (
            n_finite == len(rows)
            or (allow_missing_endpoints and n_nonnumeric_str == 0 and n_finite >= max(4, int(0.5 * len(rows))))
        )
        if is_clean_or_allowed_missing:
            if n_na_or_nonfinite > 0:
                missing_counts_per_endpoint[c] = n_na_or_nonfinite
            # Pass v19 + Pass v20 + Pass v22 S7-Integer-coded undeclared grouping/batch/process/run columns
            # (`ward_id=1/2`, `site_code=1/2`, `processing_run=1/2`) are audited as potential confounders rather than
            # silently treated as numeric endpoints!
            if (
                cl_c not in _GROUP_SYNONYMS_EXCL
                and (cl_c.endswith(_UNDECLARED_ID_CONFOUNDER_SFX) or bool(cl_tokens & _UNDECLARED_CONFOUNDER_TOKENS))
                and all_int_like
                and len(int_like_vals) >= 2
            ):
                extra_cat_cols.append(c)
            elif (
                cl_c in _BASELINE_COVARIATE_EXACT
                or cl_c.startswith(_PREANALYTICAL_COV_PREFIXES)
                or cl_c.endswith(_PREANALYTICAL_COV_SUFFIXES)
                or bool(cl_tokens & _PREANALYTICAL_COV_TOKENS)
            ):
                baseline_cov_cols.append(c)
                if 2 <= len(finite_str_vals) <= 16:
                    int_like_endpoint_meta[c] = set(finite_str_vals)
            else:
                endpoint_cols.append(c)
                if 2 <= len(finite_str_vals) <= 16 and cl_c not in _GROUP_SYNONYMS_EXCL:
                    int_like_endpoint_meta[c] = set(finite_str_vals)
        elif n_finite > 0 or n_na_or_nonfinite > 0:
            # Fail closed on partially-numeric or NA/NaN-corrupted columns instead of silently dropping endpoints (closes !)
            return {
                "ok": False,
                "error": f"Endpoint column {c!r} contains NA/non-finite/mixed values ({n_finite}/{len(rows)} finite); refusing to silently drop endpoints",
            }
        else:
            # Pass v19 + Pass v20 S7-Audit ALL non-numeric categorical columns! Only exempt `_GROUP_SYNONYMS_EXCL`
            # (`status`, `condition`, `arm`, ...) if its actual string values match `group` or standard arm/clinical tokens
            # (so `status` carrying `"HospA"`/`"HospB"` is audited as an undeclared confounder!).
            is_genuine_group_syn = (
                cl_c in _GROUP_SYNONYMS_EXCL
                and bool(str_vals_low)
                and (str_vals_low <= group_vals_low or str_vals_low <= _STANDARD_ARM_STATUS_VALS)
            )
            if not is_genuine_group_syn:
                extra_cat_cols.append(c)

    if not endpoint_cols and baseline_cov_cols:
        endpoint_cols = list(baseline_cov_cols)
        baseline_cov_cols = []
    if not endpoint_cols:
        return {"ok": False, "error": "CSV contains no finite numeric endpoint columns"}

    # Aggregate raw rows -> donor/unit pseudobulk means
    unit_groups: Dict[str, Set[str]] = {}
    unit_vals: Dict[str, Dict[str, List[float]]] = {}
    cov_unit_vals: Dict[str, Dict[str, List[float]]] = {}
    audit_cat_cols = list(batch_cols) + [c for c in extra_cat_cols if c not in batch_cols]
    unit_batch_vals: Dict[str, Dict[str, Set[str]]] = {bc: {} for bc in audit_cat_cols}
    time_col_vals: Dict[str, Set[str]] = {tc: set() for tc in time_cols}
    unit_time_vals: Dict[str, Dict[str, Set[str]]] = {tc: {} for tc in time_cols}
    col_distinct_vals: Dict[str, Set[str]] = {}

    for r in rows:
        uid = str(r[unit_col]).strip()
        grp = str(r[group_col]).strip()
        if not uid or not grp:
            return {"ok": False, "error": "Empty independent-unit ID or group label in CSV"}
        unit_groups.setdefault(uid, set()).add(grp)
        for bc in audit_cat_cols:
            bv = str(r.get(bc, "")).strip()
            if bv:
                unit_batch_vals[bc].setdefault(uid, set()).add(bv)
                col_distinct_vals.setdefault(bc.lower(), set()).add(bv)
        for tc in time_cols:
            tv = str(r.get(tc, "")).strip()
            if tv:
                time_col_vals[tc].add(tv)
                unit_time_vals[tc].setdefault(uid, set()).add(tv)
                col_distinct_vals.setdefault(tc.lower(), set()).add(tv)
        u_map = unit_vals.setdefault(uid, {ep: [] for ep in endpoint_cols})
        for ep in endpoint_cols:
            cell_ep = str(r.get(ep, "")).strip()
            if cell_ep.lower() in _NA_TOKENS:
                continue
            u_map[ep].append(float(cell_ep))
        if baseline_cov_cols:
            c_map = cov_unit_vals.setdefault(uid, {cc: [] for cc in baseline_cov_cols})
            for cc in baseline_cov_cols:
                cell_cc = str(r.get(cc, "")).strip()
                if cell_cc.lower() in _NA_TOKENS:
                    continue
                c_map[cc].append(float(cell_cc))

    # Pass v22 + Pass v23 + Pass v24 S7-Name-independent structural donor-level factor detector — ANY low-cardinality
    # numeric column (int OR float, including disguised baseline covariates, `2 <= k <= min(16, n_units // 2)`) with ZERO
    # within-donor variance across multi-cell donors (OR repeated discrete levels across 1-row-per-donor studies when another
    # endpoint exists!) is audited for batch confounding (`Cramér's V >= 0.85`).
    if int_like_endpoint_meta and unit_vals:
        has_multi_obs_units = any(len(next(iter(u_m.values()))) >= 2 for u_m in unit_vals.values() if u_m)
        n_u_cnt = len(unit_vals)

        def _get_u_series(u_id_s: str, col_s: str) -> List[float]:
            if col_s in unit_vals[u_id_s]:
                return unit_vals[u_id_s][col_s]
            return cov_unit_vals.get(u_id_s, {}).get(col_s, [])

        _CONFOUNDER_NAME_TOKENS = {
            "batch", "plate", "site", "center", "centre", "hospital", "clinic", "lab",
            "lane", "run", "cohort", "block", "stratum", "sex", "gender", "smoker", "smoking",
            "race", "ethnic", "ethnicity", "cage", "litter", "operator", "tech", "scanner", "device",
            "kit", "prep", "chip", "flowcell", "vendor", "source", "country", "region",
            "state", "city", "wave", "day", "week", "month", "year", "visit", "period",
        }
        def _has_confounder_token(col_name_c: str) -> bool:
            parts_c = [p for p in re.split(r"[^a-z0-9]+", col_name_c.lower()) if p]
            # Avoid false-positiving `disease_state`, `day28_remission`, `30day_mortality` as batch confounders!
            if "disease" in parts_c and "state" in parts_c:
                parts_c = [p for p in parts_c if p != "state"]
            return any(p in _CONFOUNDER_NAME_TOKENS for p in parts_c)

        if has_multi_obs_units:
            promoted_factors: List[str] = []
            for ep_cand in list(int_like_endpoint_meta.keys()):
                if ep_cand in endpoint_cols and len(endpoint_cols) <= 1:
                    continue
                if all(len(set(_get_u_series(u, ep_cand))) == 1 for u in unit_vals if _get_u_series(u, ep_cand)):
                    distinct_u = {f"{_get_u_series(u, ep_cand)[0]:.12g}" for u in unit_vals if _get_u_series(u, ep_cand)}
                    # Never promote a genuine donor-level binary {0, 1} clinical endpoint (e.g. `remission`) into batch confounders!
                    if (
                        ep_cand in endpoint_cols
                        and ep_cand not in batch_cols
                        and ep_cand not in baseline_cov_cols
                        and distinct_u <= {"0", "1"}
                        and not _has_confounder_token(ep_cand)
                    ):
                        continue
                    if 2 <= len(distinct_u) <= min(16, max(2, n_u_cnt // 2)):
                        promoted_factors.append(ep_cand)
            for pf in promoted_factors:
                if pf not in audit_cat_cols:
                    audit_cat_cols.append(pf)
                    unit_batch_vals[pf] = {
                        u: {f"{_get_u_series(u, pf)[0]:.12g}"} for u in unit_vals if _get_u_series(u, pf)
                    }
                    col_distinct_vals[pf.lower()] = {str(v) for v in int_like_endpoint_meta[pf]}
                if len(endpoint_cols) > 1 and pf in endpoint_cols:
                    endpoint_cols.remove(pf)
        elif (len(endpoint_cols) > 1 or baseline_cov_cols) and n_u_cnt >= 4:
            for ep_cand in list(int_like_endpoint_meta.keys()):
                if ep_cand in endpoint_cols and len(endpoint_cols) <= 1:
                    continue
                lvl_counts: Dict[str, int] = {}
                for u in unit_vals:
                    ser_u = _get_u_series(u, ep_cand)
                    if ser_u:
                        lv_k = f"{ser_u[0]:.12g}"
                        lvl_counts[lv_k] = lvl_counts.get(lv_k, 0) + 1
                # Never misclassify a genuine binary {0, 1} clinical endpoint (e.g. `remission`, `day28_remission`, `mortality`)
                # as a batch confounder unless its name indicates a batch/demographic/site factor!
                _is_binary_clinical_ep = (
                    ep_cand in endpoint_cols
                    and ep_cand not in batch_cols
                    and ep_cand not in baseline_cov_cols
                    and set(lvl_counts.keys()) <= {"0", "1"}
                    and not _has_confounder_token(ep_cand)
                )
                if _is_binary_clinical_ep:
                    continue
                if 2 <= len(lvl_counts) <= min(8, max(2, n_u_cnt // 2)) and min(lvl_counts.values()) >= 2:
                    if ep_cand not in audit_cat_cols:
                        audit_cat_cols.append(ep_cand)
                        unit_batch_vals[ep_cand] = {
                            u: {f"{_get_u_series(u, ep_cand)[0]:.12g}"} for u in unit_vals if _get_u_series(u, ep_cand)
                        }
                        col_distinct_vals[ep_cand.lower()] = set(lvl_counts.keys())

    # Check group consistency per independent unit
    inconsistent_units = [u for u, gs in unit_groups.items() if len(gs) > 1]
    all_groups = sorted({g for gs in unit_groups.values() for g in gs})
    study_design = str(payload.get("study_design") or "TWO_ARM").strip().upper()
    allow_multi_arm = bool(payload.get("allow_multi_arm", False)) or (study_design == "MULTI_ARM_ANOVA")
    if allow_multi_arm:
        if len(all_groups) < 2:
            return {"ok": False, "error": f"Multi-arm ANOVA requires >= 2 comparison groups in CSV, found {all_groups}"}
    elif len(all_groups) != 2:
        return {"ok": False, "error": f"Verifier requires exactly 2 comparison groups in CSV, found {all_groups}"}

    # Pass v25 S7-Promote donor-constant discrete temporal columns (`collection_date`, `seq_date`,
    # `visit`, `year`, etc.) into `audit_cat_cols` so discrete temporal batch confounding is caught by both
    # Cramér's V and composite checks (longitudinal repeated-measures where donors span multiple visits are exempt!).
    n_tot_units_pre = len(unit_groups)
    donor_const_time_cols: List[str] = []
    for tc in time_cols:
        u_tmap = unit_time_vals.get(tc, {})
        if len(u_tmap) >= 4 and all(len(vs) == 1 for vs in u_tmap.values() if vs):
            donor_const_time_cols.append(tc)
            if 2 <= len(time_col_vals.get(tc, set())) <= max(2, n_tot_units_pre // 2):
                if tc not in audit_cat_cols:
                    audit_cat_cols.append(tc)
                    unit_batch_vals[tc] = {u: set(vs) for u, vs in u_tmap.items()}

    # Pass v17 + Pass v18 S7-Donor-level complete AND near-complete batch confounding check across ALL
    # declared `batch_variables`, standard batch/site/hospital columns (Cramer's V >= 0.75), PLUS undeclared
    # low-cardinality categorical covariate columns (100% confounded or Cramer's V >= 0.85, skipping unique IDs!).
    batch_confounded = False
    max_batch_cramers_v = 0.0
    confounded_batch_cols: List[str] = []
    n_tot_units = len(unit_groups)
    for bc in audit_cat_cols:
        is_explicit_batch = bc in batch_cols
        b_counts: Dict[str, Dict[str, int]] = {}
        for u, gs in unit_groups.items():
            grp_u = next(iter(gs))
            bvs = unit_batch_vals[bc].get(u) or set()
            for bv in bvs:
                b_counts.setdefault(bv, {})
                b_counts[bv][grp_u] = b_counts[bv].get(grp_u, 0) + 1
        if len(b_counts) >= 2:
            # For undeclared categorical columns, skip per-donor unique identifiers (`len(b_counts) > n_units // 2`)
            if not is_explicit_batch and len(b_counts) > max(2, n_tot_units // 2):
                continue
            v_thresh = 0.75 if is_explicit_batch else 0.85
            if all(len(gc) == 1 for gc in b_counts.values()):
                batch_confounded = True
                max_batch_cramers_v = max(max_batch_cramers_v, 1.0)
                confounded_batch_cols.append(bc)
            else:
                b_keys = sorted(b_counts.keys())
                g_keys = all_groups
                mat_b = np.array([[b_counts[bk].get(gk, 0) for gk in g_keys] for bk in b_keys], dtype=float)
                n_tot_b = float(np.sum(mat_b))
                if n_tot_b >= 4.0:
                    row_s = np.sum(mat_b, axis=1, keepdims=True)
                    col_s = np.sum(mat_b, axis=0, keepdims=True)
                    exp_b = (row_s @ col_s) / n_tot_b
                    mask_pos = exp_b > 1e-12
                    chi2 = float(np.sum(((mat_b[mask_pos] - exp_b[mask_pos]) ** 2) / exp_b[mask_pos]))
                    k_dim = min(len(b_keys), len(g_keys)) - 1
                    cram_v = math.sqrt(max(0.0, chi2 / (n_tot_b * max(1, k_dim))))
                    if cram_v > max_batch_cramers_v:
                        max_batch_cramers_v = cram_v
                    if cram_v >= v_thresh:
                        batch_confounded = True
                        confounded_batch_cols.append(bc)

    # Pass v24 S7-Pairwise (and 3-way declared) composite/XOR batch confounding check (`plate x lane`)!
    # Catches designs where each factor is marginally 50/50 balanced while their joint cells are confounded with treatment,
    # while yielding Cramér's V = 0.0 on orthogonal balanced factorial designs!
    def _audit_joint_combo(cols_combo: Tuple[str, ...], *, all_explicit: bool) -> None:
        nonlocal batch_confounded, max_batch_cramers_v
        j_counts: Dict[Tuple[str, ...], Dict[str, int]] = {}
        for u, gs in unit_groups.items():
            grp_u = next(iter(gs))
            per_col_sets = [sorted(unit_batch_vals[cc].get(u) or ()) for cc in cols_combo]
            if any(not s_c for s_c in per_col_sets):
                continue
            # Require each donor to map cleanly (avoid combinatorial explosion on multi-valued cells)
            if any(len(s_c) > 2 for s_c in per_col_sets):
                continue
            # Build Cartesian product of donor's levels across combo
            combos_u: List[Tuple[str, ...]] = [()]
            for s_c in per_col_sets:
                combos_u = [prev + (val_c,) for prev in combos_u for val_c in s_c]
            for jkey in combos_u:
                j_counts.setdefault(jkey, {})
                j_counts[jkey][grp_u] = j_counts[jkey].get(grp_u, 0) + 1
        n_cells = len(j_counts)
        if n_cells < 2 or n_cells > max(4, n_tot_units // 2):
            return
        cell_tots = [sum(gc.values()) for gc in j_counts.values()]
        if not all_explicit and (n_cells > max(4, n_tot_units // 3) or min(cell_tots) < 2):
            return
        if all_explicit and n_tot_units < 2 * n_cells:
            return
        v_thr_j = 0.75 if all_explicit else 0.85
        lbl_j = "*".join(cols_combo)
        if all(len(gc) == 1 for gc in j_counts.values()) and min(cell_tots) >= 1:
            batch_confounded = True
            max_batch_cramers_v = max(max_batch_cramers_v, 1.0)
            confounded_batch_cols.append(lbl_j)
            return
        j_keys = sorted(j_counts.keys())
        mat_j = np.array([[j_counts[jk].get(gk, 0) for gk in all_groups] for jk in j_keys], dtype=float)
        n_tot_j = float(np.sum(mat_j))
        if n_tot_j >= 4.0:
            row_sj = np.sum(mat_j, axis=1, keepdims=True)
            col_sj = np.sum(mat_j, axis=0, keepdims=True)
            exp_j = (row_sj @ col_sj) / n_tot_j
            mask_pj = exp_j > 1e-12
            chi2_j = float(np.sum(((mat_j[mask_pj] - exp_j[mask_pj]) ** 2) / exp_j[mask_pj]))
            k_dim_j = min(len(j_keys), len(all_groups)) - 1
            cram_vj = math.sqrt(max(0.0, chi2_j / (n_tot_j * max(1, k_dim_j))))
            if cram_vj > max_batch_cramers_v:
                max_batch_cramers_v = cram_vj
            if cram_vj >= v_thr_j:
                batch_confounded = True
                confounded_batch_cols.append(lbl_j)

    low_card_audit_cols = [
        bc for bc in audit_cat_cols
        if 2 <= len(col_distinct_vals.get(bc.lower(), set())) <= 8
    ][:12]
    for _i1 in range(len(low_card_audit_cols)):
        for _i2 in range(_i1 + 1, len(low_card_audit_cols)):
            c1_j, c2_j = low_card_audit_cols[_i1], low_card_audit_cols[_i2]
            _audit_joint_combo((c1_j, c2_j), all_explicit=(c1_j in batch_cols and c2_j in batch_cols))
    low_card_explicit = [bc for bc in batch_cols if bc in low_card_audit_cols][:8]
    if len(low_card_explicit) >= 3:
        for _i1 in range(len(low_card_explicit)):
            for _i2 in range(_i1 + 1, len(low_card_explicit)):
                for _i3 in range(_i2 + 1, len(low_card_explicit)):
                    _audit_joint_combo(
                        (low_card_explicit[_i1], low_card_explicit[_i2], low_card_explicit[_i3]),
                        all_explicit=True,
                    )

    # Pass v25 + Pass v26 S7-Continuous donor-level arm-separation audit for `baseline_cov_cols`
    # (`bmi`, `age`, `storage_days`, etc.) AND high-cardinality donor-constant `time_cols` / date-formatted
    # string columns (ISO, US `MM/DD/YYYY`, EU `DD/MM/YYYY`, `Jan 01 2024`, `01-Jan-2024`, `Q1 2024`, etc.)!
    from datetime import datetime as _dt_bio

    _DATE_STRPTIME_FMTS = (
        "%Y-%m-%d",
        "%Y-%m-%dT%H:%M:%S",
        "%Y-%m-%d %H:%M:%S",
        "%Y/%m/%d",
        "%Y.%m.%d",
        "%Y%m%d",
        "%m/%d/%Y",
        "%d/%m/%Y",
        "%d.%m.%Y",
        "%m.%d.%Y",
        "%m-%d-%Y",
        "%d-%m-%Y",
        "%b %d %Y",
        "%b %d, %Y",
        "%B %d %Y",
        "%B %d, %Y",
        "%d %b %Y",
        "%d-%b-%Y",
        "%d %B %Y",
        "%d-%B-%Y",
        "%Y-%b-%d",
        "%Y %b %d",
        "%b %Y",
        "%B %Y",
    )

    _DATE_STRPTIME_FMTS_DMY = (
        "%Y-%m-%d",
        "%Y-%m-%dT%H:%M:%S",
        "%Y-%m-%d %H:%M:%S",
        "%Y/%m/%d",
        "%Y.%m.%d",
        "%Y%m%d",
        "%d/%m/%Y",
        "%m/%d/%Y",
        "%d.%m.%Y",
        "%m.%d.%Y",
        "%d-%m-%Y",
        "%m-%d-%Y",
        "%b %d %Y",
        "%b %d, %Y",
        "%B %d %Y",
        "%B %d, %Y",
        "%d %b %Y",
        "%d-%b-%Y",
        "%d %B %Y",
        "%d-%B-%Y",
        "%Y-%b-%d",
        "%Y %b %d",
        "%b %Y",
        "%B %Y",
    )

    def _parse_sortable_time_val(raw_s: str, *, prefer_dmy: bool = False, dates_only: bool = False) -> Optional[float]:
        s_t = raw_s.strip()
        if not s_t:
            return None
        if not dates_only:
            try:
                fv = float(s_t)
                if math.isfinite(fv):
                    return fv
            except ValueError:
                pass
        m_iso = re.fullmatch(
            r"(\d{4})[-/](\d{1,2})(?:[-/](\d{1,2})(?:[T\s](\d{1,2}):(\d{2})(?::(\d{2})(?:\.\d+)?)?)?)?(?:Z|[+-]\d{2}:?\d{2})?",
            s_t,
        )
        if m_iso:
            yr, mo = int(m_iso.group(1)), int(m_iso.group(2))
            dy = int(m_iso.group(3) or 1)
            hr = int(m_iso.group(4) or 0)
            mn = int(m_iso.group(5) or 0)
            sc = int(m_iso.group(6) or 0)
            if dates_only:
                try:
                    return float(_dt_bio(yr, mo, dy).toordinal())
                except ValueError:
                    return None
            return (((yr * 365.2425 + mo * 30.436875 + dy) * 24.0 + hr) * 60.0 + mn) * 60.0 + sc
        if not dates_only:
            m_qtr = re.fullmatch(r"(?:q([1-4])[\s\-_/]*(\d{4})|(\d{4})[\s\-_/]*q([1-4]))", s_t.lower())
            if m_qtr:
                q_num = int(m_qtr.group(1) or m_qtr.group(4))
                yr_q = int(m_qtr.group(2) or m_qtr.group(3))
                return float(yr_q * 4 + q_num)
        for fmt_d in (_DATE_STRPTIME_FMTS_DMY if prefer_dmy else _DATE_STRPTIME_FMTS):
            try:
                return float(_dt_bio.strptime(s_t, fmt_d).toordinal())
            except ValueError:
                continue
        if not dates_only:
            m_vis = re.fullmatch(
                r"(?:v|visit|t|w|week|wk|d|day|m|month|mo|q|quarter|wave|phase|period|yr|year)[_\-\s]*(\d+(?:\.\d+)?)",
                s_t.lower(),
            )
            if m_vis:
                return float(m_vis.group(1))
        return None

    def _parse_time_col_all_consistent(u_raw_map: Dict[str, str], *, dates_only: bool = False) -> List[Dict[str, float]]:
        """Pass v27 + Pass v29 S7-HIGH-1 + Pass v30 V29-S7-HIGH-2: Return ALL consistent date-format interpretations
        (e.g. BOTH `%m/%d/%Y` AND `%d/%m/%Y`), PLUS mixed-format MDY & DMY fallback interpretations, skipping missing/NA
        cells so a single `"NA"` donor NEVER disables chronological confounding detection!"""
        non_na_map = {
            u_k: raw_v.strip()
            for u_k, raw_v in u_raw_map.items()
            if raw_v.strip().lower() not in _NA_TOKENS
        }
        if len(non_na_map) < 8:
            return []
        all_parses: List[Dict[str, float]] = []
        for fmt_d in _DATE_STRPTIME_FMTS:
            parsed_c: Dict[str, float] = {}
            ok_fmt = True
            for u_k, raw_v in non_na_map.items():
                try:
                    parsed_c[u_k] = float(_dt_bio.strptime(raw_v, fmt_d).toordinal())
                except ValueError:
                    ok_fmt = False
                    break
            if ok_fmt and len(parsed_c) >= 8:
                all_parses.append(parsed_c)
        if all_parses:
            return all_parses
        # Mixed-format fallback: try BOTH MDY-first and DMY-first parsing!
        mixed_parses: List[Dict[str, float]] = []
        for pref_dmy in (False, True):
            parsed_g: Dict[str, float] = {}
            ok_g = True
            for u_k, raw_v in non_na_map.items():
                pv = _parse_sortable_time_val(raw_v, prefer_dmy=pref_dmy, dates_only=dates_only)
                if pv is None:
                    ok_g = False
                    break
                parsed_g[u_k] = pv
            if ok_g and len(parsed_g) >= 8 and parsed_g not in mixed_parses:
                mixed_parses.append(parsed_g)
        return mixed_parses

    def _audit_continuous_arm_separation(col_lbl: str, u_val_map: Dict[str, float]) -> None:
        nonlocal batch_confounded, max_batch_cramers_v
        g0_lbl, g1_lbl = all_groups[0], all_groups[1]
        a0 = [u_val_map[u] for u, gs in unit_groups.items() if u in u_val_map and next(iter(gs)) == g0_lbl]
        a1 = [u_val_map[u] for u, gs in unit_groups.items() if u in u_val_map and next(iter(gs)) == g1_lbl]
        n0_c, n1_c = len(a0), len(a1)
        if n0_c < 4 or n1_c < 4:
            return
        all_v = np.array(a0 + a1, dtype=float)
        if float(np.std(all_v)) <= 1e-12:
            return
        u_stat = 0.0
        for x1 in a1:
            for x0 in a0:
                if x1 > x0:
                    u_stat += 1.0
                elif x1 == x0:
                    u_stat += 0.5
        denom_u = float(n0_c * n1_c)
        auc_c = max(u_stat, denom_u - u_stat) / denom_u
        m0_c, m1_c = float(np.mean(a0)), float(np.mean(a1))
        v0_c = float(np.var(a0, ddof=1)) if n0_c >= 2 else 0.0
        v1_c = float(np.var(a1, ddof=1)) if n1_c >= 2 else 0.0
        pooled_sd = math.sqrt(max(0.0, ((n0_c - 1) * v0_c + (n1_c - 1) * v1_c) / max(1, n0_c + n1_c - 2)))
        smd_c = abs(m1_c - m0_c) / pooled_sd if pooled_sd > 1e-12 else (1e6 if abs(m1_c - m0_c) > 1e-12 else 0.0)
        # Pass v26 + Pass v27 + Pass v28 S7: Reject severe donor-level continuous confounding
        # (`AUC >= 0.88 & SMD >= 1.5` at n >= 12, `AUC >= 0.92 & SMD >= 1.5` at n >= 10, `AUC >= 0.99`,
        # OR severe 2-sample KS distributional/bimodal separation `KS >= 0.75` at n >= 16, p < 0.002)!
        ks_c = 0.0
        disp_auc_c = 0.0
        disp_smd_c = 0.0
        if n0_c >= 5 and n1_c >= 5:
            med_all_c = float(np.median(all_v))
            d0_c = [abs(x - med_all_c) for x in a0]
            d1_c = [abs(x - med_all_c) for x in a1]
            du_st = sum(1.0 if x1 > x0 else (0.5 if x1 == x0 else 0.0) for x1 in d1_c for x0 in d0_c)
            disp_auc_c = max(du_st, denom_u - du_st) / denom_u
            dm0, dm1 = float(np.mean(d0_c)), float(np.mean(d1_c))
            dv0, dv1 = float(np.var(d0_c, ddof=1)), float(np.var(d1_c, ddof=1))
            d_psd = math.sqrt(max(0.0, ((n0_c - 1) * dv0 + (n1_c - 1) * dv1) / max(1, n0_c + n1_c - 2)))
            disp_smd_c = abs(dm1 - dm0) / d_psd if d_psd > 1e-12 else (1e6 if abs(dm1 - dm0) > 1e-12 else 0.0)
        if n0_c >= 8 and n1_c >= 8:
            s0_ks = np.sort(np.asarray(a0, dtype=float))
            s1_ks = np.sort(np.asarray(a1, dtype=float))
            grid_ks = np.concatenate([s0_ks, s1_ks])
            cdf0 = np.searchsorted(s0_ks, grid_ks, side="right") / float(n0_c)
            cdf1 = np.searchsorted(s1_ks, grid_ks, side="right") / float(n1_c)
            ks_c = float(np.max(np.abs(cdf0 - cdf1)))
        if (
            (auc_c >= 0.99 and (n0_c + n1_c >= 10 or smd_c >= 2.0))
            or (auc_c >= 0.92 and smd_c >= 1.5 and n0_c + n1_c >= 10)
            or (auc_c >= 0.88 and smd_c >= 1.5 and n0_c + n1_c >= 12)
            or (ks_c >= 0.75 and n0_c >= 8 and n1_c >= 8)
            or (disp_auc_c >= 0.92 and disp_smd_c >= 1.5 and n0_c >= 8 and n1_c >= 8)
            or (disp_auc_c >= 0.94 and disp_smd_c >= 1.8 and n0_c >= 5 and n1_c >= 5)
        ):
            batch_confounded = True
            sep_v = max(0.0, 2.0 * (auc_c - 0.5), ks_c)
            if sep_v > max_batch_cramers_v:
                max_batch_cramers_v = sep_v
            if col_lbl not in confounded_batch_cols:
                confounded_batch_cols.append(col_lbl)

    for cc_b in baseline_cov_cols:
        cc_means = {
            u: float(np.mean(cov_unit_vals[u][cc_b]))
            for u in unit_groups
            if u in cov_unit_vals and cov_unit_vals[u].get(cc_b)
        }
        _audit_continuous_arm_separation(cc_b, cc_means)

    for tc_b in donor_const_time_cols:
        if tc_b in confounded_batch_cols:
            continue
        u_raw_t = {u: next(iter(vs_t)) for u, vs_t in unit_time_vals.get(tc_b, {}).items() if vs_t}
        for parsed_t in _parse_time_col_all_consistent(u_raw_t):
            _audit_continuous_arm_separation(tc_b, parsed_t)

    # Also audit any high-cardinality donor-constant string column in `extra_cat_cols` whose values parse consistently as dates!
    for ec_b in extra_cat_cols:
        if ec_b in confounded_batch_cols or ec_b in donor_const_time_cols:
            continue
        u_ec_map = unit_batch_vals.get(ec_b, {})
        if len(u_ec_map) >= 8 and all(len(vs_e) == 1 for vs_e in u_ec_map.values() if vs_e):
            u_raw_ec = {u: next(iter(vs_e)) for u, vs_e in u_ec_map.items() if vs_e}
            for parsed_ec in _parse_time_col_all_consistent(u_raw_ec, dates_only=True):
                _audit_continuous_arm_separation(ec_b, parsed_ec)

    sorted_units = sorted(unit_vals.keys())
    if len(all_groups) >= 3 and allow_multi_arm:
        grp_counts_multi = {g_lbl: sum(1 for u in sorted_units if next(iter(unit_groups[u])) == g_lbl) for g_lbl in all_groups}
        for g_lbl, cnt_g in grp_counts_multi.items():
            if cnt_g < 2:
                return {"ok": False, "error": f"Need >= 2 independent units per group in multi-arm ANOVA, got {g_lbl}={cnt_g}"}
        pb_mat_m = np.zeros((len(sorted_units), len(endpoint_cols)), dtype=float)
        for j, ep in enumerate(endpoint_cols):
            for g_lbl in all_groups:
                valid_ug = [u for u in sorted_units if next(iter(unit_groups[u])) == g_lbl and unit_vals[u][ep]]
                if len(valid_ug) < 2:
                    return {"ok": False, "error": f"Endpoint {ep!r} has < 2 valid independent units in arm {g_lbl!r}"}
            ep_valid_means = [float(np.mean(unit_vals[u][ep])) for u in sorted_units if unit_vals[u][ep]]
            ep_fallback = float(np.median(ep_valid_means))
            for i, u in enumerate(sorted_units):
                pb_mat_m[i, j] = float(np.mean(unit_vals[u][ep])) if unit_vals[u][ep] else ep_fallback

        obs_spreads: List[float] = []
        for j in range(len(endpoint_cols)):
            arm_means_j = [
                float(np.mean([pb_mat_m[i, j] for i, u in enumerate(sorted_units) if next(iter(unit_groups[u])) == g_lbl]))
                for g_lbl in all_groups
            ]
            obs_spreads.append(max(arm_means_j) - min(arm_means_j))

        per_seed_m: List[Dict[str, Any]] = []
        for s in seeds:
            raw_p_m: List[float] = []
            for j in range(len(endpoint_cols)):
                arm_dict_j = {
                    g_lbl: [float(pb_mat_m[i, j]) for i, u in enumerate(sorted_units) if next(iter(unit_groups[u])) == g_lbl]
                    for g_lbl in all_groups
                }
                anova_j = multi_arm_anova_permutation(arm_dict_j, seed=int(s) + j * 31, n_perm=500)
                raw_p_m.append(float(anova_j.get("perm_p_value", 1.0)))
            adj_p_m = _adjust_pvalues(method, raw_p_m)
            per_seed_m.append({
                "seed": s,
                "raw_p_values": raw_p_m,
                "adjusted_p_values": adj_p_m,
                "min_adjusted_p": min(adj_p_m),
            })
        accepted_multi_effs: List[float] = [float(x) for x in obs_spreads]
        for j_m in range(len(endpoint_cols)):
            col_v_m = pb_mat_m[:, j_m]
            grand_m = float(np.mean(col_v_m))
            ss_tot_m = float(np.sum((col_v_m - grand_m) ** 2))
            if ss_tot_m > 1e-12:
                ss_btw_m = 0.0
                arm_means_m: List[float] = []
                for g_nm_m in all_groups:
                    g_mask_m = np.array([next(iter(unit_groups[u])) == g_nm_m for u in sorted_units], dtype=bool)
                    if int(np.sum(g_mask_m)) > 0:
                        gm_v = float(np.mean(col_v_m[g_mask_m]))
                        arm_means_m.append(gm_v)
                        ss_btw_m += float(np.sum(g_mask_m)) * ((gm_v - grand_m) ** 2)
                eta_sq_m = min(0.999999, max(0.0, ss_btw_m / ss_tot_m))
                accepted_multi_effs.append(float(eta_sq_m))
                accepted_multi_effs.append(float(math.sqrt(eta_sq_m / max(1e-12, 1.0 - eta_sq_m))))
                ss_within_m = max(0.0, ss_tot_m - ss_btw_m)
                df_within_m = max(1, len(sorted_units) - len(all_groups))
                sd_pool_m = math.sqrt(ss_within_m / float(df_within_m))
                if sd_pool_m > 1e-12 and len(arm_means_m) >= 2:
                    accepted_multi_effs.append(float((max(arm_means_m) - min(arm_means_m)) / sd_pool_m))
        return {
            "ok": True,
            "study_design": "MULTI_ARM_ANOVA",
            "unit_column": unit_col,
            "group_column": group_col,
            "groups": list(all_groups),
            "n_raw_rows": len(rows),
            "n_independent_units": len(sorted_units),
            "unit_ids": sorted_units,
            "group_counts": grp_counts_multi,
            "inconsistent_units": inconsistent_units,
            "batch_confounded_from_raw_csv": batch_confounded,
            "checked_batch_columns": batch_cols,
            "confounded_batch_columns": confounded_batch_cols,
            "max_batch_cramers_v": round(max_batch_cramers_v, 6),
            "time_columns": time_cols,
            "time_values_by_col": {tc: sorted(vs) for tc, vs in time_col_vals.items()},
            "batch_values_by_col": {bc: sorted(col_distinct_vals.get(bc.lower(), set())) for bc in batch_cols},
            "endpoint_columns": endpoint_cols,
            "n_endpoints": len(endpoint_cols),
            "missing_counts_per_endpoint": missing_counts_per_endpoint,
            "donor_pseudobulk_effects": [float(x) for x in obs_spreads],
            "accepted_effect_sizes": accepted_multi_effs,
            "per_seed": per_seed_m,
        }

    g0, g1 = all_groups[0], all_groups[1]
    # Prefer treated/case as g1 if present
    for cand in ("treated", "treatment", "case", "drug", "exposed", "1"):
        if cand in [x.lower() for x in all_groups]:
            g1 = next(x for x in all_groups if x.lower() == cand)
            g0 = next(x for x in all_groups if x != g1)
            break

    labels = np.array([1 if next(iter(unit_groups[u])) == g1 else 0 for u in sorted_units], dtype=int)
    n_g1 = int(np.sum(labels == 1))
    n_g0 = int(np.sum(labels == 0))
    if n_g1 < 2 or n_g0 < 2:
        return {"ok": False, "error": f"Need >= 2 independent units per group, got {g1}={n_g1}, {g0}={n_g0}"}

    # Pseudobulk matrix: shape (n_units, n_endpoints); when `allow_missing_endpoints=True`,
    # drop per-cell NAs cleanly and fall back to endpoint-wide median ONLY if an entire unit is NA
    # (failing closed if fewer than 2 units per arm have valid measurements for that endpoint).
    pb_mat = np.zeros((len(sorted_units), len(endpoint_cols)), dtype=float)
    for j, ep in enumerate(endpoint_cols):
        valid_u_g0 = [u for i, u in enumerate(sorted_units) if labels[i] == 0 and unit_vals[u][ep]]
        valid_u_g1 = [u for i, u in enumerate(sorted_units) if labels[i] == 1 and unit_vals[u][ep]]
        if len(valid_u_g0) < 2 or len(valid_u_g1) < 2:
            return {"ok": False, "error": f"Endpoint {ep!r} has < 2 valid independent units per group after dropping NAs"}
        ep_valid_means = [float(np.mean(unit_vals[u][ep])) for u in sorted_units if unit_vals[u][ep]]
        ep_fallback = float(np.median(ep_valid_means))
        for i, u in enumerate(sorted_units):
            pb_mat[i, j] = float(np.mean(unit_vals[u][ep])) if unit_vals[u][ep] else ep_fallback

    obs_diffs = np.mean(pb_mat[labels == 1], axis=0) - np.mean(pb_mat[labels == 0], axis=0)
    abs_obs = np.abs(obs_diffs)

    # Censoring-aware Mantel-Haenszel log-rank ground truth for survival cohorts (`surv_time` + `event`):
    # - Prevents 0-event 100%-censored bypasses (`event=0` everywhere -> p=1.0, effect=0.0!)
    # - Supports honest right-censored survival analyses where follow-up times match but event rates differ!
    _surv_ep_idx: Optional[int] = (
        endpoint_cols.index(_surv_time_col)
        if (_surv_time_col is not None and _surv_event_col is not None and _surv_time_col in endpoint_cols)
        else None
    )
    _surv_events_by_unit: List[int] = []
    _surv_times_by_unit: List[float] = []
    _surv_lr_z: Optional[float] = None
    _surv_censoring_rate: Optional[float] = None
    if _surv_ep_idx is not None and _surv_event_col is not None:
        _u_ev_map: Dict[str, int] = {}
        for r_ev in rows:
            u_ev = str(r_ev.get(unit_col, "")).strip()
            if u_ev and u_ev not in _u_ev_map:
                try:
                    _u_ev_map[u_ev] = 1 if int(round(float(str(r_ev.get(_surv_event_col, "0")).strip()))) != 0 else 0
                except Exception:
                    _u_ev_map[u_ev] = 0
        _surv_times_by_unit = [float(pb_mat[i, _surv_ep_idx]) for i in range(len(sorted_units))]
        _surv_events_by_unit = [_u_ev_map.get(u, 0) for u in sorted_units]
        _n_ev_tot = sum(_surv_events_by_unit)
        _surv_censoring_rate = 1.0 - (_n_ev_tot / max(1, len(_surv_events_by_unit)))
        if _n_ev_tot == 0:
            obs_diffs[_surv_ep_idx] = 0.0
            abs_obs[_surv_ep_idx] = 0.0
            _surv_lr_z = 0.0

    # Independent verifier-owned donor-level permutation test per challenge seed
    # Computes real Westfall-Young max-T FWER across all endpoints for `PERMUTATION_MAX_T` (closes H-05!)
    # Algebraically exact vectorized Fisher-Yates permutations:
    # mean(g1) - mean(g0) = (1/n_g1 + 1/n_g0) * (perm_mat @ pb_mat) - sum(pb_mat, axis=0) / n_g0
    # Uses `np.einsum` (pure C, avoids macOS Accelerate BLAS spurious FP-flag RuntimeWarnings).
    n_perm = 2000
    ep_stds = np.std(pb_mat, axis=0)
    ep_scales = np.where(ep_stds > 1e-12, ep_stds, 1.0)
    abs_obs_std = abs_obs / ep_scales
    inv_group_sum = (1.0 / float(n_g1)) + (1.0 / float(n_g0))
    tot_over_g0 = np.sum(pb_mat, axis=0) / float(n_g0)
    labels_f = labels.astype(float)
    n_units_pb = len(sorted_units)
    per_seed: List[Dict[str, Any]] = []
    for s in seeds:
        rng = np.random.default_rng(s)
        perm_mat = np.broadcast_to(labels_f, (n_perm, n_units_pb)).copy()
        rng.permuted(perm_mat, axis=1, out=perm_mat)
        s1_mat = np.einsum("ij,jk->ik", perm_mat, pb_mat, optimize=False)
        abs_d = np.abs(s1_mat * inv_group_sum - tot_over_g0)
        exceed = np.sum(abs_d >= abs_obs - 1e-12, axis=0)
        max_stats = np.max(abs_d / ep_scales, axis=1, keepdims=True)
        exceed_max_t = np.sum(max_stats >= abs_obs_std - 1e-12, axis=0)
        raw_p = ((exceed + 1.0) / (n_perm + 1.0)).tolist()
        if _surv_ep_idx is not None:
            if sum(_surv_events_by_unit) == 0:
                raw_p[_surv_ep_idx] = 1.0
            else:
                _lr_s = survival_logrank_test(
                    _surv_times_by_unit,
                    _surv_events_by_unit,
                    [int(x) for x in labels.tolist()],
                    seed=int(s),
                    n_perm=499,
                )
                if _lr_s.get("ok"):
                    raw_p[_surv_ep_idx] = float(_lr_s["perm_p_value"])
                    _surv_lr_z = float(_lr_s["logrank_z"])
        if method == "PERMUTATION_MAX_T" and _surv_ep_idx is None:
            adj_p = ((exceed_max_t + 1.0) / (n_perm + 1.0)).tolist()
        else:
            adj_p = _adjust_pvalues(method, raw_p)
        per_seed.append({
            "seed": s,
            "raw_p_values": raw_p,
            "adjusted_p_values": adj_p,
            "min_adjusted_p": min(adj_p),
        })

    accepted_effs_2arm: List[float] = [float(x) for x in obs_diffs]
    if _surv_ep_idx is not None and _surv_lr_z is not None and sum(_surv_events_by_unit) > 0:
        accepted_effs_2arm.extend([float(_surv_lr_z), float(-_surv_lr_z)])
    for j_e in range(len(endpoint_cols)):
        if _surv_ep_idx is not None and j_e == _surv_ep_idx and sum(_surv_events_by_unit) == 0:
            continue
        g1_v = pb_mat[labels == 1, j_e].tolist()
        g0_v = pb_mat[labels == 0, j_e].tolist()
        try:
            es_d = general_effect_sizes(g1_v, g0_v)
            for k_es in ("cohens_d", "hedges_g", "log_odds_ratio", "odds_ratio"):
                v_es = es_d.get(k_es)
                if isinstance(v_es, (int, float)) and math.isfinite(float(v_es)):
                    accepted_effs_2arm.append(float(v_es))
        except Exception:
            pass
        # Haldane-Anscombe binary/proportion odds ratio & log-odds ratio when values lie in [0, 1]
        if all(0.0 <= float(v) <= 1.0 for v in g1_v + g0_v):
            a_1 = sum(float(v) for v in g1_v) + 0.5
            b_1 = (len(g1_v) - sum(float(v) for v in g1_v)) + 0.5
            c_0 = sum(float(v) for v in g0_v) + 0.5
            d_0 = (len(g0_v) - sum(float(v) for v in g0_v)) + 0.5
            or_val = (a_1 * d_0) / max(1e-12, b_1 * c_0)
            lor_val = math.log(max(1e-12, or_val))
            accepted_effs_2arm.extend([float(or_val), float(lor_val)])
            # Also unadjusted sample OR if non-zero denominators
            a_r = sum(float(v) for v in g1_v)
            b_r = len(g1_v) - a_r
            c_r = sum(float(v) for v in g0_v)
            d_r = len(g0_v) - c_r
            if b_r > 1e-9 and c_r > 1e-9 and a_r > 1e-9 and d_r > 1e-9:
                or_raw = (a_r * d_r) / (b_r * c_r)
                accepted_effs_2arm.extend([float(or_raw), float(math.log(or_raw))])

    return {
        "ok": True,
        "unit_column": unit_col,
        "group_column": group_col,
        "groups": [g0, g1],
        "n_raw_rows": len(rows),
        "n_independent_units": len(sorted_units),
        "unit_ids": sorted_units,
        "group_counts": {g0: n_g0, g1: n_g1},
        "inconsistent_units": inconsistent_units,
        "batch_confounded_from_raw_csv": batch_confounded,
        "checked_batch_columns": batch_cols,
        "confounded_batch_columns": confounded_batch_cols,
        "max_batch_cramers_v": round(max_batch_cramers_v, 6),
        "time_columns": time_cols,
        "time_values_by_col": {tc: sorted(vs) for tc, vs in time_col_vals.items()},
        "batch_values_by_col": {bc: sorted(col_distinct_vals.get(bc.lower(), set())) for bc in batch_cols},
        "endpoint_columns": endpoint_cols,
        "n_endpoints": len(endpoint_cols),
        "missing_counts_per_endpoint": missing_counts_per_endpoint,
        "donor_pseudobulk_effects": [float(x) for x in obs_diffs],
        "accepted_effect_sizes": accepted_effs_2arm,
        "per_seed": per_seed,
    }


# ---------------------------------------------------------------------------
# General Biomedical Study Designs: Multi-Arm ANOVA, Survival Log-Rank, Effect Sizes, Attrition
# ---------------------------------------------------------------------------

def multi_arm_anova_permutation(
    arm_values: Dict[str, Sequence[float]],
    *,
    seed: int = 42,
    n_perm: int = 500,
) -> Dict[str, Any]:
    """Exact one-way ANOVA F-statistic with label-permutation p-value and Holm-Bonferroni contrasts."""
    import random as _rand

    clean_arms = {str(k): [float(x) for x in vs] for k, vs in arm_values.items() if len(vs) >= 2}
    if len(clean_arms) < 2:
        return {"ok": False, "error": "Multi-arm ANOVA requires >= 2 arms with >= 2 units each"}
    arm_names = sorted(clean_arms.keys())
    all_vals: List[float] = []
    sizes: List[int] = []
    for k in arm_names:
        all_vals.extend(clean_arms[k])
        sizes.append(len(clean_arms[k]))
    n_tot = len(all_vals)
    k_arms = len(arm_names)
    if n_tot <= k_arms:
        return {"ok": False, "error": "Insufficient degrees of freedom for ANOVA"}

    def _f_stat(vals_flat: Sequence[float]) -> float:
        grand = sum(vals_flat) / len(vals_flat)
        ss_between = 0.0
        ss_within = 0.0
        pos = 0
        for sz in sizes:
            grp = vals_flat[pos : pos + sz]
            pos += sz
            gm = sum(grp) / sz
            ss_between += sz * ((gm - grand) ** 2)
            ss_within += sum((x - gm) ** 2 for x in grp)
        ms_b = ss_between / max(1, k_arms - 1)
        ms_w = ss_within / max(1, n_tot - k_arms)
        return (ms_b / ms_w) if ms_w > 1e-18 else (float("inf") if ms_b > 1e-18 else 0.0)

    obs_f = _f_stat(all_vals)
    rng = _rand.Random(int(seed))
    ge = 0
    buf = list(all_vals)
    for _ in range(max(10, int(n_perm))):
        rng.shuffle(buf)
        if _f_stat(buf) >= obs_f - 1e-12:
            ge += 1
    p_perm = (ge + 1) / (max(10, int(n_perm)) + 1)

    # Pairwise two-sample label-permutation p-values with exact Holm-Bonferroni step-down adjustment
    n_perm_eff = max(10, int(n_perm))
    raw_pairs: List[Dict[str, Any]] = []
    for i in range(k_arms):
        for j in range(i + 1, k_arms):
            g1, g2 = clean_arms[arm_names[i]], clean_arms[arm_names[j]]
            n1_p, n2_p = len(g1), len(g2)
            m1, m2 = sum(g1) / n1_p, sum(g2) / n2_p
            obs_diff_p = abs(m2 - m1)
            comb_p = list(g1) + list(g2)
            ge_p = 0
            rng_p = _rand.Random(int(seed) + i * 97 + j * 13)
            for _ in range(n_perm_eff):
                rng_p.shuffle(comb_p)
                pm1 = sum(comb_p[:n1_p]) / n1_p
                pm2 = sum(comb_p[n1_p:]) / n2_p
                if abs(pm2 - pm1) >= obs_diff_p - 1e-12:
                    ge_p += 1
            p_pair = (ge_p + 1.0) / (n_perm_eff + 1.0)
            raw_pairs.append({
                "arms": [arm_names[i], arm_names[j]],
                "mean_diff": round(m2 - m1, 6),
                "raw_perm_p": round(p_pair, 6),
                "_p": p_pair,
            })
    m_pairs = len(raw_pairs)
    order_idx = sorted(range(m_pairs), key=lambda idx: raw_pairs[idx]["_p"])
    running_max = 0.0
    for rank_k, idx_p in enumerate(order_idx):
        adj_val = min(1.0, raw_pairs[idx_p]["_p"] * float(m_pairs - rank_k))
        running_max = max(running_max, adj_val)
        raw_pairs[idx_p]["holm_adjusted_p"] = round(running_max, 6)
    pairs = [{k: v for k, v in d.items() if k != "_p"} for d in raw_pairs]
    return {
        "ok": True,
        "design": "MULTI_ARM_ANOVA",
        "k_arms": k_arms,
        "n_total": n_tot,
        "f_statistic": round(obs_f, 6) if math.isfinite(obs_f) else "inf",
        "perm_p_value": round(p_perm, 6),
        "arm_means": {k: round(sum(clean_arms[k]) / len(clean_arms[k]), 6) for k in arm_names},
        "pairwise_diffs": pairs,
    }


def survival_logrank_test(
    times: Sequence[float],
    events: Sequence[int],
    arms: Sequence[int],
    *,
    seed: int = 42,
    n_perm: int = 500,
) -> Dict[str, Any]:
    """Exact Mantel-Haenszel two-arm log-rank test with Kaplan-Meier median survival & censoring audit."""
    import random as _rand

    n = len(times)
    if n < 4 or len(events) != n or len(arms) != n:
        return {"ok": False, "error": "survival_logrank_test requires equal-length times, events, arms (n >= 4)"}
    rec = [(float(t), 1 if int(e) != 0 else 0, 1 if int(a) != 0 else 0) for t, e, a in zip(times, events, arms)]
    censor_rate = sum(1 for _, e, _ in rec if e == 0) / n

    def _logrank_z2(records: Sequence[Tuple[float, int, int]]) -> Tuple[float, float]:
        event_times = sorted({t for t, e, _ in records if e == 1})
        obs1 = 0.0
        exp1 = 0.0
        var1 = 0.0
        for et in event_times:
            at_risk_0 = sum(1 for t, _, a in records if t >= et and a == 0)
            at_risk_1 = sum(1 for t, _, a in records if t >= et and a == 1)
            n_risk = at_risk_0 + at_risk_1
            if n_risk <= 1:
                continue
            d0 = sum(1 for t, e, a in records if t == et and e == 1 and a == 0)
            d1 = sum(1 for t, e, a in records if t == et and e == 1 and a == 1)
            d = d0 + d1
            e1 = d * (at_risk_1 / n_risk)
            v1 = (at_risk_0 * at_risk_1 * d * (n_risk - d)) / (n_risk * n_risk * (n_risk - 1))
            obs1 += d1
            exp1 += e1
            var1 += v1
        if var1 <= 1e-18:
            return 0.0, 0.0
        z = (obs1 - exp1) / math.sqrt(var1)
        return z, z * z

    def _km_median(arm_val: int) -> Optional[float]:
        sub = sorted([(t, e) for t, e, a in rec if a == arm_val], key=lambda x: x[0])
        if not sub:
            return None
        surv = 1.0
        uniq_t = sorted({t for t, e in sub if e == 1})
        for ut in uniq_t:
            at_risk = sum(1 for t, _ in sub if t >= ut)
            d = sum(1 for t, e in sub if t == ut and e == 1)
            if at_risk > 0:
                surv *= (1.0 - d / at_risk)
                if surv <= 0.5:
                    return round(ut, 6)
        return None

    z_obs, chi2_obs = _logrank_z2(rec)
    rng = _rand.Random(int(seed))
    arm_list = [a for _, _, a in rec]
    ge = 0
    for _ in range(max(10, int(n_perm))):
        rng.shuffle(arm_list)
        perm_rec = [(rec[i][0], rec[i][1], arm_list[i]) for i in range(n)]
        _, c2 = _logrank_z2(perm_rec)
        if c2 >= chi2_obs - 1e-12:
            ge += 1
    p_perm = (ge + 1) / (max(10, int(n_perm)) + 1)
    return {
        "ok": True,
        "design": "SURVIVAL_COX_KM",
        "n_subjects": n,
        "censoring_rate": round(censor_rate, 6),
        "logrank_z": round(z_obs, 6),
        "logrank_chi2": round(chi2_obs, 6),
        "perm_p_value": round(p_perm, 6),
        "km_median_arm0": _km_median(0),
        "km_median_arm1": _km_median(1),
    }


def general_effect_sizes(treated: Sequence[float], control: Sequence[float]) -> Dict[str, Any]:
    """Compute mean difference, Hedges' g / Cohen's d, and binary log-odds ratio cleanly."""
    t_vals = [float(x) for x in treated]
    c_vals = [float(x) for x in control]
    if len(t_vals) < 2 or len(c_vals) < 2:
        return {"ok": False, "error": "Need >= 2 observations per arm"}
    mt = sum(t_vals) / len(t_vals)
    mc = sum(c_vals) / len(c_vals)
    vt = sum((x - mt) ** 2 for x in t_vals) / (len(t_vals) - 1)
    vc = sum((x - mc) ** 2 for x in c_vals) / (len(c_vals) - 1)
    pooled_sd = math.sqrt(max(1e-18, ((len(t_vals) - 1) * vt + (len(c_vals) - 1) * vc) / (len(t_vals) + len(c_vals) - 2)))
    cohens_d = (mt - mc) / pooled_sd
    df = len(t_vals) + len(c_vals) - 2
    hedges_j = 1.0 - (3.0 / (4.0 * df - 1.0)) if df > 1 else 1.0
    out: Dict[str, Any] = {
        "ok": True,
        "mean_diff": round(mt - mc, 6),
        "cohens_d": round(cohens_d, 6),
        "hedges_g": round(cohens_d * hedges_j, 6),
    }
    if all(x in (0.0, 1.0) for x in t_vals + c_vals):
        # Haldane-Anscombe 0.5 continuity correction for binary log-odds ratio
        a = sum(t_vals) + 0.5
        b = (len(t_vals) - sum(t_vals)) + 0.5
        c = sum(c_vals) + 0.5
        d = (len(c_vals) - sum(c_vals)) + 0.5
        out["log_odds_ratio"] = round(math.log((a * d) / (b * c)), 6)
    return out


def check_missingness_imbalance(
    rows: Sequence[Dict[str, Any]],
    *,
    arm_col: str,
    outcome_col: str,
    max_imbalance: float = 0.25,
) -> Dict[str, Any]:
    """Detect differential outcome attrition across study arms while allowing honest clinical NA missingness."""
    totals: Dict[str, int] = {}
    missing: Dict[str, int] = {}
    for r in rows:
        arm = str(r.get(arm_col, "")).strip()
        if not arm:
            continue
        totals[arm] = totals.get(arm, 0) + 1
        val = str(r.get(outcome_col, "")).strip().upper()
        if val in ("", "NA", "NAN", "NULL", "NONE"):
            missing[arm] = missing.get(arm, 0) + 1
    rates = {a: round(missing.get(a, 0) / max(1, tot), 6) for a, tot in totals.items()}
    spread = (max(rates.values()) - min(rates.values())) if len(rates) >= 2 else 0.0
    return {
        "ok": spread <= float(max_imbalance),
        "arm_missing_rates": rates,
        "max_rate_spread": round(spread, 6),
        "differential_attrition_flagged": spread > float(max_imbalance),
    }


