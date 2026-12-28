"""Causal identification, multiverse diagnostics, and engineering-doc helpers for B6/E6.

Independently recomputes DiD, pre-trend, descriptive, and engineering checks directly from
Layer-A ETL output tables so author summary numbers cannot be fabricated.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)

def _verify_b6e6_analysis_table_causal(
    tbl_path: Path,
    diag_out: Dict[str, Any],
    mv_out: Dict[str, Any],
    *,
    identification_strategy: str = "",
    dag_path: Optional[Path] = None,
    require_nonempty_dag: bool = True,
    context_vocab: Optional[Set[str]] = None,
) -> Tuple[bool, Dict[str, Any]]:
    """Independently compute 2x2 / staggered DiD ATT, Pearl SCM DAG checks, and pre-trend diagnostics
    directly from `analysis_table.csv`."""
    try:
        with tbl_path.open("r", encoding="utf-8", newline="") as f:
            reader = csv.DictReader(f)
            cols = list(reader.fieldnames or [])
            rows = list(reader)
    except Exception as exc:
        return False, {"error": f"Failed to parse analysis_table CSV: {exc}"}

    if len(rows) < 4:
        return False, {"error": "Causal analysis_table.csv must contain >= 4 rows"}

    info: Dict[str, Any] = {"n_rows": len(rows), "columns": cols, "identification_strategy": identification_strategy}
    low_map = {c.lower(): c for c in cols}
    parsed_dag_obj: Dict[str, Any] = {}
    if dag_path is not None and dag_path.exists():
        try:
            raw_dag_s = dag_path.read_text(encoding="utf-8", errors="ignore").strip()
            if not raw_dag_s or raw_dag_s == "{}":
                if require_nonempty_dag:
                    return False, {
                        **info,
                        "error": f"Causal DAG file {dag_path.name!r} is empty ({raw_dag_s!r}); must declare explicit directed causal edges",
                    }
                info["dag_edges_declared"] = False
            else:
                if raw_dag_s.startswith("{"):
                    loaded_dag = json.loads(raw_dag_s)
                    if not isinstance(loaded_dag, dict):
                        return False, {**info, "error": f"Causal DAG JSON in {dag_path.name} must be an object"}
                    parsed_dag_obj = dict(loaded_dag)
                elif raw_dag_s.startswith("["):
                    loaded_arr = json.loads(raw_dag_s)
                    if not isinstance(loaded_arr, list):
                        return False, {**info, "error": f"Causal DAG JSON in {dag_path.name} must be an object or edge list"}
                    parsed_dag_obj = {"edges": loaded_arr}
                text_arrow_edges: List[Tuple[str, str]] = []
                for _chain_m in re.finditer(r"\b[A-Za-z_][A-Za-z0-9_]*(?:\s*->\s*[A-Za-z_][A-Za-z0-9_]*)+\b", raw_dag_s):
                    _cparts = [p.strip() for p in _chain_m.group(0).split("->") if p.strip()]
                    for _ci in range(len(_cparts) - 1):
                        text_arrow_edges.append((_cparts[_ci], _cparts[_ci + 1]))
                if not (parsed_dag_obj.get("edges") or parsed_dag_obj.get("directed_edges") or parsed_dag_obj.get("arrows")) and text_arrow_edges:
                    parsed_dag_obj["edges"] = text_arrow_edges
                has_dag_edges = bool(
                    parsed_dag_obj.get("edges") or parsed_dag_obj.get("directed_edges") or parsed_dag_obj.get("arrows")
                )
                if not has_dag_edges:
                    return False, {
                        **info,
                        "error": f"Causal DAG file {dag_path.name!r} declared zero directed edges (empty edge list or prose without `A -> B` edges rejected)",
                    }
                # Normalize edge & node case for case-insensitive matching against text arrows / CSV headers
                norm_dag_obj = dict(parsed_dag_obj)
                raw_ed_list = norm_dag_obj.get("edges") or norm_dag_obj.get("directed_edges") or norm_dag_obj.get("arrows") or []
                norm_edges_scm: List[Tuple[str, str]] = []
                for _ed_i in raw_ed_list:
                    if isinstance(_ed_i, (list, tuple)) and len(_ed_i) == 2:
                        norm_edges_scm.append((str(_ed_i[0]).strip().lower(), str(_ed_i[1]).strip().lower()))
                    elif isinstance(_ed_i, dict):
                        _se = _ed_i.get("from") or _ed_i.get("source") or _ed_i.get("src")
                        _te = _ed_i.get("to") or _ed_i.get("target") or _ed_i.get("dst")
                        if _se and _te:
                            norm_edges_scm.append((str(_se).strip().lower(), str(_te).strip().lower()))
                    elif isinstance(_ed_i, str) and "->" in _ed_i:
                        _parts_e = [_p.strip().lower() for _p in _ed_i.split("->") if _p.strip()]
                        for _ip_e in range(len(_parts_e) - 1):
                            norm_edges_scm.append((_parts_e[_ip_e], _parts_e[_ip_e + 1]))
                if not norm_edges_scm:
                    return False, {**info, "error": f"Causal DAG file {dag_path.name!r} contained zero parseable directed edges"}
                norm_dag_obj["edges"] = norm_edges_scm
                if "nodes" in norm_dag_obj and isinstance(norm_dag_obj["nodes"], list):
                    norm_dag_obj["nodes"] = [str(x).strip().lower() for x in norm_dag_obj["nodes"]]

                from engines._empirical.scm_dag import CausalDAG as _CausalDagAuto
                _g_base = _CausalDagAuto.from_dict(norm_dag_obj)
                if not _g_base.is_acyclic():
                    return False, {**info, "error": f"Causal graph in {dag_path.name!r} contains a directed cycle (not a valid DAG)"}
                info["dag_edges_declared"] = True

                res_cols_dag = resolve_causal_columns(cols, parsed_dag_obj)
                trt_dag = (
                    parsed_dag_obj.get("treatment")
                    or parsed_dag_obj.get("endogenous")
                    or parsed_dag_obj.get("d")
                    or parsed_dag_obj.get("treatment_col")
                    or res_cols_dag.get("treatment")
                    or (low_map.get("running_var") if ("RDD" in identification_strategy.upper() or "DISCONTINUITY" in identification_strategy.upper()) else "")
                )
                out_dag = (
                    parsed_dag_obj.get("outcome")
                    or parsed_dag_obj.get("y")
                    or parsed_dag_obj.get("outcome_col")
                    or res_cols_dag.get("outcome")
                )
                inst_dag = (
                    parsed_dag_obj.get("instrument")
                    or parsed_dag_obj.get("z")
                    or parsed_dag_obj.get("iv")
                    or parsed_dag_obj.get("instrument_col")
                    or res_cols_dag.get("instrument")
                    or ""
                )
                _is_iv_strat = (
                    "IV" in re.split(r"[^A-Z0-9]+", identification_strategy.upper())
                    or "INSTRUMENT" in identification_strategy.upper()
                )
                dag_design = str(parsed_dag_obj.get("design") or ("IV" if _is_iv_strat else "BACKDOOR")).upper()
                # Never allow ANY non-IV identification_strategy (e.g. BACKDOOR_ADJUSTMENT, EVENT_STUDY, RCT,
                # REGRESSION_ADJUSTMENT, PANEL_FE, DIFF_IN_DIFF, RDD, SYNTHETIC_CONTROL) to smuggle `"design": "IV"`
                # in its DAG JSON to bypass BOTH Pearl backdoor confounding rejection AND IV first-stage F checks!
                if dag_design == "IV" and not _is_iv_strat and bool(identification_strategy.strip()):
                    return False, {
                        **info,
                        "error": (
                            f"Causal DAG declared design='IV' which contradicts non-IV identification_strategy={identification_strategy!r}"
                        ),
                    }
                _dag_node_set = {u for u, _ in norm_edges_scm} | {v for _, v in norm_edges_scm}
                _known_vocab = set(low_map.keys()) | {str(w).strip().lower() for w in (context_vocab or set()) if str(w).strip()}

                t_l_scm = str(trt_dag or "").strip().lower()
                o_l_scm = str(out_dag or "").strip().lower()
                i_l_scm = str(inst_dag or "").strip().lower()

                # If DAG uses conceptual domain variable names rather than raw CSV headers (e.g. `subsidy -> ridership`),
                # verify domain grounding (blocking dummy `foo -> bar` bypasses!) and infer structural (treatment, outcome)!
                if t_l_scm not in _dag_node_set or o_l_scm not in _dag_node_set:
                    if not (_dag_node_set & _known_vocab):
                        return False, {
                            **info,
                            "error": (
                                f"Causal DAG nodes {sorted(_dag_node_set)} do not match analysis_table columns {cols} "
                                "or declared domain variables (unbound dummy DAG rejected)"
                            ),
                        }
                    if o_l_scm not in _dag_node_set:
                        _out_deg = {nd: 0 for nd in _dag_node_set}
                        for _u_e, _v_e in norm_edges_scm:
                            _out_deg[_u_e] = _out_deg.get(_u_e, 0) + 1
                        _sinks = sorted([nd for nd, od in _out_deg.items() if od == 0])
                        if len(_sinks) == 1:
                            o_l_scm = _sinks[0]
                    if t_l_scm not in _dag_node_set and o_l_scm in _dag_node_set:
                        _anc_o = _g_base.ancestors({o_l_scm}) - {o_l_scm}
                        _in_deg = {nd: 0 for nd in _dag_node_set}
                        for _u_e, _v_e in norm_edges_scm:
                            _in_deg[_v_e] = _in_deg.get(_v_e, 0) + 1
                        # Prefer a grounded root/ancestor of outcome; if an unobserved fork parent points to both T and Y,
                        # pick the grounded treatment node that has an incoming edge or matches context_vocab!
                        _cand_trts = sorted([nd for nd in _anc_o if nd in _known_vocab]) or sorted(_anc_o)
                        if _cand_trts:
                            # Prefer non-confounder treatment candidate (direct parent of o_l_scm with fewest non-o children)
                            _direct_parents = [u for u, v in norm_edges_scm if v == o_l_scm and u in _cand_trts]
                            if _direct_parents:
                                _direct_parents.sort(key=lambda nd: (-_in_deg.get(nd, 0), nd))
                                t_l_scm = _direct_parents[0]
                            else:
                                t_l_scm = _cand_trts[0]

                if (
                    (_is_iv_strat or dag_design == "IV")
                    and (not i_l_scm or i_l_scm not in _dag_node_set)
                    and t_l_scm in _dag_node_set
                    and o_l_scm in _dag_node_set
                ):
                    _dir_o_parents = {u for u, v in norm_edges_scm if v == o_l_scm}
                    _t_parents = sorted({u for u, v in norm_edges_scm if v == t_l_scm and u not in (t_l_scm, o_l_scm)})
                    _excl_t_parents = [u for u in _t_parents if u not in _dir_o_parents]
                    _anc_t = sorted((_g_base.ancestors({t_l_scm}) - {t_l_scm, o_l_scm}) - _dir_o_parents)
                    for _pool_z in (
                        [u for u in _excl_t_parents if u in _known_vocab],
                        _excl_t_parents,
                        [u for u in _anc_t if u in _known_vocab],
                        _anc_t,
                        _t_parents,
                    ):
                        if _pool_z:
                            i_l_scm = _pool_z[0]
                            break

                if not t_l_scm or not o_l_scm or t_l_scm not in _dag_node_set or o_l_scm not in _dag_node_set:
                    return False, {
                        **info,
                        "error": (
                            f"Causal DAG nodes {sorted(_dag_node_set)} missing treatment ({trt_dag!r}) or outcome ({out_dag!r})"
                        ),
                    }
                # Enforce strict grounding for conceptual DAGs: BOTH treatment & outcome must ground in CSV columns
                # or authoritative question/formalization vocabulary (never decoupled dummy chains!), and IV DAGs MUST
                # bind directly to observed CSV columns (or via explicit schema-checked `column_mapping` to CSV columns).
                _col_map_explicit = parsed_dag_obj.get("column_mapping") if isinstance(parsed_dag_obj.get("column_mapping"), dict) else {}
                _mapped_to_csv = {
                    str(k).strip().lower(): str(v).strip().lower()
                    for k, v in _col_map_explicit.items()
                    if str(v).strip().lower() in low_map
                }
                # Enforce symmetric grounding on BOTH treatment & outcome:
                # 1. If the DAG uses CSV headers (e.g. `t_l_scm` in CSV), `o_l_scm` MUST ALSO bind to a CSV column
                #    (defeating dummy `fake_outcome` endpoints that evade confounding on the real CSV outcome!).
                # 2. If conceptual names are used, BOTH `t_l_scm` and `o_l_scm` must ground in `_known_vocab`.
                _t_in_csv = (t_l_scm in low_map) or (t_l_scm in _mapped_to_csv)
                _o_in_csv = (o_l_scm in low_map) or (o_l_scm in _mapped_to_csv)
                if _t_in_csv != _o_in_csv:
                    return False, {
                        **info,
                        "error": (
                            f"Causal DAG treatment/outcome ({t_l_scm!r}, {o_l_scm!r}) are asymmetrically bound to "
                            f"analysis_table columns {cols} (ungrounded dummy endpoint rejected)"
                        ),
                    }
                if (not _t_in_csv) or (not _o_in_csv):
                    if t_l_scm not in _known_vocab or o_l_scm not in _known_vocab:
                        return False, {
                            **info,
                            "error": (
                                f"Causal DAG treatment/outcome ({t_l_scm!r}, {o_l_scm!r}) are not grounded in "
                                f"analysis_table columns {cols} or question/formalization vocabulary"
                            ),
                        }
                if (_is_iv_strat or dag_design == "IV"):
                    if not i_l_scm or i_l_scm not in _dag_node_set:
                        return False, {
                            **info,
                            "error": f"IV causal DAG nodes {sorted(_dag_node_set)} missing instrument ({inst_dag!r})",
                        }
                    _iv_unbound = [
                        nm for nm in (i_l_scm, t_l_scm, o_l_scm)
                        if nm not in low_map and nm not in _mapped_to_csv
                    ]
                    if _iv_unbound:
                        return False, {
                            **info,
                            "error": (
                                f"IV causal DAG core node(s) {_iv_unbound} are not bound to analysis_table.csv columns "
                                f"{cols} (declare CSV column names or explicit `column_mapping`)"
                            ),
                        }
                if True:
                    if True:
                        raw_exp_meds = [str(x).strip().lower() for x in (parsed_dag_obj.get("mediators") or []) if str(x).strip()]
                        if dag_design == "FRONTDOOR" or raw_exp_meds:
                            unobs_meds = [m_u for m_u in raw_exp_meds if m_u not in low_map and m_u not in _mapped_to_csv]
                            if unobs_meds:
                                return False, {**info, "error": f"Causal DAG declared unobserved frontdoor mediator(s) not in CSV: {unobs_meds}"}
                        raw_exp_adj = None
                        for _ak_scm in ("adjustment_set", "controls", "covariates", "conditioning_set"):
                            if isinstance(parsed_dag_obj.get(_ak_scm), list):
                                raw_exp_adj = [str(x).strip().lower() for x in parsed_dag_obj[_ak_scm] if str(x).strip()]
                                break
                        if raw_exp_adj is not None:
                            unobs_exp = [c_u for c_u in raw_exp_adj if c_u not in low_map and c_u not in _mapped_to_csv]
                            if unobs_exp:
                                return False, {**info, "error": f"Causal DAG declared unobserved control variable(s) not in CSV: {unobs_exp}"}
                            scm_res = verify_causal_dag_specification(
                                norm_dag_obj,
                                design=dag_design,
                                treatment=t_l_scm,
                                outcome=o_l_scm,
                                instrument=i_l_scm,
                                adjustment_set=raw_exp_adj,
                                mediators=raw_exp_meds,
                            )
                        else:
                            # Do NOT silently invent unverified auto-conditioning sets when `adjustment_set`/`controls`
                            # is omitted: if unconditional identification fails, require explicit declared controls!
                            scm_res = verify_causal_dag_specification(
                                norm_dag_obj,
                                design=dag_design,
                                treatment=t_l_scm,
                                outcome=o_l_scm,
                                instrument=i_l_scm,
                                adjustment_set=[],
                                mediators=raw_exp_meds,
                            )
                        info["scm_dag_identification"] = scm_res
                        if not scm_res.get("valid", scm_res.get("ok", True)):
                            return False, {**info, "error": f"Causal DAG failed Pearl {dag_design} identification (`scm_dag.py`): {scm_res}"}
        except json.JSONDecodeError as exc_dj:
            return False, {**info, "error": f"Malformed JSON in causal DAG file {dag_path.name}: {exc_dj}"}
        except Exception as exc_dag:
            return False, {**info, "error": f"Causal DAG specification error in {dag_path.name}: {exc_dag}"}
    is_did_strategy = "DIFF_IN_DIFF" in identification_strategy.upper()
    col_map_2x2 = resolve_causal_columns(cols, parsed_dag_obj)
    has_2x2_cols = bool(
        all(k in low_map for k in ("treated", "post", "outcome"))
        or (
            bool(col_map_2x2.get("treatment") and col_map_2x2.get("post") and col_map_2x2.get("outcome"))
            and not bool(col_map_2x2.get("cohort"))
        )
    )
    if has_2x2_cols:
        if all(k in low_map for k in ("treated", "post", "outcome")):
            c_t, c_p, c_y = low_map["treated"], low_map["post"], low_map["outcome"]
        else:
            c_t, c_p, c_y = col_map_2x2["treatment"], col_map_2x2["post"], col_map_2x2["outcome"]
        c_w_cand = (
            col_map_2x2.get("weight")
            or next(
                (low_map[wk] for wk in ("weight", "weights", "pop_weight", "sample_weight", "survey_weight") if wk in low_map),
                "",
            )
        )
        use_2x2_weights = False
        if c_w_cand:
            try:
                _ws_chk = [float(r[c_w_cand]) for r in rows]
                use_2x2_weights = bool(_ws_chk) and all(math.isfinite(w_i) and w_i > 0.0 for w_i in _ws_chk)
            except Exception:
                use_2x2_weights = False
        cells: Dict[Tuple[int, int], List[float]] = {(0, 0): [], (0, 1): [], (1, 0): [], (1, 1): []}
        cell_weights: Dict[Tuple[int, int], List[float]] = {(0, 0): [], (0, 1): [], (1, 0): [], (1, 1): []}
        pre_by_tp: Dict[Tuple[int, float], List[float]] = {}
        _DID_TIME_CANDS = (
            "period", "year", "time", "quarter", "qtr", "month", "week", "day", "wave", "round",
            "session", "epoch", "cycle", "visit", "phase", "cal_time", "event_time", "rel_time",
            "rel_period", "time_idx", "t_idx", "step", "timepoint", "t",
        )
        c_per = col_map_2x2.get("time") or next((low_map[k_tm] for k_tm in _DID_TIME_CANDS if k_tm in low_map), None)
        if c_per is None:
            # Pass v26 S8-Structural fallback for arbitrarily named DiD time column:
            # numeric column with >=2 distinct pre values where EVERY value maps purely to post==0 or post==1
            # and all pre values strictly precede all post values!
            _did_time_excl = {c_t, c_p, c_y}
            for cand_tm in cols:
                if cand_tm in _did_time_excl or cand_tm.lower().endswith("_id"):
                    continue
                val_posts: Dict[float, Set[int]] = {}
                ok_tm = True
                for r_tm in rows:
                    try:
                        pv_tm = int(float(r_tm[c_p]))
                        tv_tm = float(r_tm[cand_tm])
                    except (KeyError, TypeError, ValueError):
                        ok_tm = False
                        break
                    if not math.isfinite(tv_tm) or pv_tm not in (0, 1):
                        ok_tm = False
                        break
                    val_posts.setdefault(tv_tm, set()).add(pv_tm)
                if not ok_tm or not val_posts:
                    continue
                if all(len(ps) == 1 for ps in val_posts.values()):
                    pre_vs = [v for v, ps in val_posts.items() if next(iter(ps)) == 0]
                    post_vs = [v for v, ps in val_posts.items() if next(iter(ps)) == 1]
                    if len(pre_vs) >= 2 and post_vs and max(pre_vs) < min(post_vs):
                        c_per = cand_tm
                        break

        for r in rows:
            try:
                t_v = int(float(r[c_t]))
                p_v = int(float(r[c_p]))
                y_v = float(r[c_y])
            except (KeyError, TypeError, ValueError):
                return False, {"error": f"Non-numeric treated/post/outcome row: {r}"}
            if not math.isfinite(y_v) or t_v not in (0, 1) or p_v not in (0, 1):
                return False, {"error": f"Invalid treated/post/outcome row: {r}"}
            cells[(t_v, p_v)].append(y_v)
            if use_2x2_weights:
                cell_weights[(t_v, p_v)].append(float(r[c_w_cand]))
            if p_v == 0 and c_per:
                try:
                    per_v = float(r[c_per])
                except (KeyError, TypeError, ValueError):
                    return False, {"error": f"Non-numeric period column in row: {r}"}
                if not math.isfinite(per_v):
                    return False, {"error": f"Non-finite period value in row: {r}"}
                pre_by_tp.setdefault((t_v, per_v), []).append(y_v)

        if any(len(v) == 0 for v in cells.values()):
            return False, {"error": "DiD analysis_table.csv missing one of the 4 treated x post cells"}

        did_att_unw = (float(np.mean(cells[(1, 1)])) - float(np.mean(cells[(1, 0)]))) - (
            float(np.mean(cells[(0, 1)])) - float(np.mean(cells[(0, 0)]))
        )
        if use_2x2_weights and all(sum(cell_weights[k]) > 0.0 for k in cell_weights):
            def _wmean_cell(ck: Tuple[int, int]) -> float:
                ws_c = cell_weights[ck]
                ys_c = cells[ck]
                return sum(w_i * y_i for w_i, y_i in zip(ws_c, ys_c)) / sum(ws_c)
            did_att = (_wmean_cell((1, 1)) - _wmean_cell((1, 0))) - (_wmean_cell((0, 1)) - _wmean_cell((0, 0)))
            info["verifier_did_att_unweighted"] = round(did_att_unw, 6)
        else:
            did_att = did_att_unw
        info["verifier_did_att"] = round(did_att, 6)

        # Pass v14 S8-F2 + Pass v15 S8-3 + Pass v16 S8-N3a..e + Pass v17 S8- + Pass v18 S8-
        # Recursively flatten nested dicts/lists and cross-check ANY causal effect estimate key emitted by `diag_out`
        # (including `{"diagnostics": {"att": 999.0}}`, `primary_estimate_pct`, `treatment_contrast`, `att_pct`,
        # `estimated_effect_t`, `headline_result`, `policy_delta`, `treatment_lift`, `att_score`) against raw DiD ATT!
        _DID_EXPLICIT_ESTIMAND_WORDS = frozenset({
            "att", "ate", "did", "late", "cate", "tau", "itt", "effect", "lift", "delta", "impact", "contrast",
        })
        _DID_EXPLICIT_ESTIMAND_MODIFIERS = frozenset({
            "primary", "treatment", "causal", "policy", "headline", "main", "overall", "pooled", "average",
        })
        _DID_EFFECT_POS_WORDS = _DID_EXPLICIT_ESTIMAND_WORDS | frozenset({
            "estimate", "est", "coeff", "coef", "beta", "gain", "shift", "change", "diff",
            "result", "finding", "magnitude", "slope",
        })
        # Pass v19 S8-Never blanket-exempt `metadata`/`sample` ancestors (which hid `{"metadata": {"att_estimate": ...}}`
        # and `{"sample": {"treatment_effect": ...}}`), and allow `headline_slope` / `causal_magnitude` while still
        # skipping `pretrend_slope`, `parallel_trends_slope`, `sample_size`, and `t_stat`!
        _DID_ANCESTOR_HARD_NEG_WORDS = frozenset({
            "pretrend", "placebo", "balance", "falsification", "null", "permutation", "power",
            "ci", "conf", "se", "stderr", "pval", "pvalue", "pvalues", "bounds", "weights",
            "bandwidth", "mccrary", "first", "stage", "breakdown",
        })
        _DID_EFFECT_HARD_NEG_WORDS = frozenset({
            "p", "pval", "pvalue", "se", "stderr", "std", "sd", "err", "error", "ci", "conf", "lo", "hi",
            "low", "high", "lower", "upper", "n", "count", "rows", "obs", "f", "fstat", "r2", "smd", "bw",
            "bandwidth", "drift", "pretrend", "placebo", "breakdown", "m", "mbar", "min", "max", "width",
            "power", "ratio", "alpha", "stat", "tstat", "zstat", "tval", "zval", "df", "dof", "z", "chi2",
            "aic", "bic", "rmse", "mse", "mae", "var", "variance", "bias", "pass", "passed", "ok", "valid",
            "flag", "trend", "trends", "weight", "cutoff",
            "test", "diag", "diagnostic", "diagnostics", "check", "first", "stage", "mccrary", "balance",
        })
        _DID_EFFECT_SOFT_NEG_WORDS = frozenset({"level", "score", "pct", "t", "slope"})

        def _flatten_diag_scalars(obj_d: Any, prefix: str = "") -> List[Tuple[str, Any]]:
            out_items: List[Tuple[str, Any]] = []
            if isinstance(obj_d, dict):
                for k_d, v_d in obj_d.items():
                    kp = f"{prefix}.{k_d}" if prefix else str(k_d)
                    if isinstance(v_d, (dict, list)):
                        out_items.extend(_flatten_diag_scalars(v_d, kp))
                    else:
                        out_items.append((kp, v_d))
            elif isinstance(obj_d, list):
                for idx_l, v_d in enumerate(obj_d):
                    kp = f"{prefix}[{idx_l}]"
                    if isinstance(v_d, (dict, list)):
                        out_items.extend(_flatten_diag_scalars(v_d, kp))
                    else:
                        out_items.append((kp, v_d))
            return out_items

        def _split_did_ident_tokens(s_id: str) -> Set[str]:
            # Pass v20 S8-Split camelCase (`treatmentEffect`, `didAtt`, `causalImpact`) BEFORE lowercasing!
            s_cc = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", s_id)
            s_cc = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", s_cc)
            return {w for w in re.split(r"[^a-z0-9]+", s_cc.lower()) if w}

        _DID_STRICT_ESTIMAND_LEAF = frozenset({"att", "ate", "did", "late", "cate", "tau", "itt"})
        _DID_SUMMARY_WRAPPER_ANC = frozenset({"summary", "result", "results", "headline", "main", "primary", "estimate", "estimates"})
        _DID_STRICT_ANC_EXEMPT = frozenset({
            "pretrend", "placebo", "falsification", "null", "permutation", "power",
            "ci", "conf", "se", "stderr", "pval", "pvalue", "pvalues", "bounds", "weights",
            "bandwidth", "mccrary", "breakdown",
        })

        for _dk, raw_de in _flatten_diag_scalars(diag_out):
            if raw_de is None:
                continue
            dk_parts = str(_dk).rsplit(".", 1)
            anc_toks_dk = _split_did_ident_tokens(dk_parts[0]) if len(dk_parts) > 1 else set()
            leaf_key_dk = dk_parts[-1]
            leaf_toks_dk = _split_did_ident_tokens(leaf_key_dk)
            if leaf_toks_dk & _DID_EFFECT_HARD_NEG_WORDS:
                continue
            has_strict_leaf = bool(leaf_toks_dk & _DID_STRICT_ESTIMAND_LEAF) or (
                bool(leaf_toks_dk & _DID_EXPLICIT_ESTIMAND_MODIFIERS) and bool(leaf_toks_dk & _DID_EXPLICIT_ESTIMAND_WORDS)
            )
            # Never allow `balance`/`first_stage` ancestor to hide an explicit causal estimand (`att`, `att_estimate`, `treatment_effect`)!
            if anc_toks_dk & (_DID_STRICT_ANC_EXEMPT if has_strict_leaf else _DID_ANCESTOR_HARD_NEG_WORDS):
                continue
            has_any_pos = bool(leaf_toks_dk & _DID_EFFECT_POS_WORDS) or (
                bool(leaf_toks_dk & {"value", "point"}) and bool(anc_toks_dk & _DID_SUMMARY_WRAPPER_ANC)
            )
            if not has_any_pos:
                continue
            has_explicit_est = bool(leaf_toks_dk & _DID_EXPLICIT_ESTIMAND_WORDS) or bool(
                leaf_toks_dk & _DID_EXPLICIT_ESTIMAND_MODIFIERS
            ) or (bool(leaf_toks_dk & {"value", "point"}) and bool(anc_toks_dk & _DID_SUMMARY_WRAPPER_ANC))
            if (leaf_toks_dk & _DID_EFFECT_SOFT_NEG_WORDS) and not has_explicit_est:
                continue
            if isinstance(raw_de, bool):
                return False, {**info, "error": f"Boolean `{_dk}` forbidden in design diagnostics output"}
            try:
                de_val = float(raw_de)
            except (TypeError, ValueError) as exc:
                return False, {**info, "error": f"Non-numeric `{_dk}` in design diagnostics output: {exc}"}
            if not math.isfinite(de_val):
                return False, {**info, "error": f"Non-finite `{_dk}` in design diagnostics output"}
            tol_de = max(0.5, 0.35 * abs(did_att))
            if abs(de_val - did_att) > tol_de:
                return False, {
                    **info,
                    "error": f"Design diagnostics `{_dk}`={de_val:.4f} contradicts verifier-computed DiD ATT={did_att:.4f} from analysis_table.csv",
                }

        if "att_min" not in mv_out or "att_max" not in mv_out:
            if is_did_strategy:
                return False, {**info, "error": "DiD multiverse script MUST emit finite `att_min` and `att_max` for verifier table cross-check"}
        else:
            raw_lo, raw_hi = mv_out["att_min"], mv_out["att_max"]
            if isinstance(raw_lo, bool) or isinstance(raw_hi, bool):
                return False, {**info, "error": "Boolean att_min/att_max forbidden in multiverse output"}
            try:
                lo_a, hi_a = float(raw_lo), float(raw_hi)
            except (TypeError, ValueError) as exc:
                return False, {**info, "error": f"Non-numeric att_min/att_max in multiverse output: {exc}"}
            if not (math.isfinite(lo_a) and math.isfinite(hi_a) and lo_a <= hi_a):
                return False, {**info, "error": f"Invalid att_min/att_max range [{lo_a}, {hi_a}]"}
            span = max(0.5, 0.35 * abs(did_att))
            if not (lo_a - span <= did_att <= hi_a + span):
                return False, {
                    **info,
                    "error": f"Multiverse ATT range [{lo_a}, {hi_a}] contradicts verifier-computed DiD ATT={did_att:.4f} from analysis_table.csv",
                }

        # Check pre-treatment differential trend if >= 2 pre periods exist (unconditional fail-closed on severe drift —
        # closes , Pass v24 S8-, AND Pass v25 S8- V-shape interior shock & unit-column alias!)
        pre_periods = sorted({per for (_, per) in pre_by_tp.keys()})
        if len(pre_periods) >= 2:
            t1_means = [float(np.mean(pre_by_tp[(1, p)])) for p in pre_periods if (1, p) in pre_by_tp]
            t0_means = [float(np.mean(pre_by_tp[(0, p)])) for p in pre_periods if (0, p) in pre_by_tp]
            if len(t1_means) == len(pre_periods) and len(t0_means) == len(pre_periods):
                diff_series = np.array(t1_means) - np.array(t0_means)
                pre_drift = float(abs(diff_series[-1] - diff_series[0]))
                pre_range_drift = float(np.max(diff_series) - np.min(diff_series))
                pre_eff_drift = max(pre_drift, pre_range_drift)
                info["verifier_pretrend_abs_drift"] = round(pre_drift, 6)
                info["verifier_pretrend_range_drift"] = round(pre_range_drift, 6)
                if abs(did_att) > 1e-6 and pre_eff_drift > 0.8 * abs(did_att):
                    return False, {
                        **info,
                        "error": (
                            f"Severe pre-treatment trend/shock drift (end_drift={pre_drift:.4f}, range_drift={pre_range_drift:.4f}) "
                            f"in analysis_table.csv invalidates parallel trends (ATT={did_att:.4f})"
                        ),
                    }
                # Pass v24 S8- + Pass v25 S8-Independent unit-level pre-trend slope AND interior
                # period-contrast Welch t-test (with name-independent structural panel-unit auto-inference!)
                _DID_UNIT_CANDS = (
                    "unit", "unit_id", "city", "id", "state", "entity", "region", "county", "firm", "school",
                    "panel_id", "subject", "hospital", "clinic", "district", "municipality", "borough", "ward",
                    "precinct", "store", "plant", "factory", "facility", "country", "province", "zip", "zipcode",
                    "tract", "cluster", "household", "person", "worker", "patient", "student", "site",
                )
                c_unit_d = col_map_2x2.get("unit") or next((low_map[k_u] for k_u in _DID_UNIT_CANDS if k_u in low_map), None)
                if c_unit_d is None:
                    _did_excl = {c_t, c_p, c_y} | ({c_per} if c_per else set())
                    best_u_col: Optional[str] = None
                    best_u_cnt = 0
                    for cand_u in cols:
                        if cand_u in _did_excl:
                            continue
                        u_t_map: Dict[str, Set[int]] = {}
                        u_row_cnt: Dict[str, int] = {}
                        for r in rows:
                            uk_v = str(r.get(cand_u, "")).strip()
                            if not uk_v:
                                continue
                            u_t_map.setdefault(uk_v, set()).add(int(float(r[c_t])))
                            u_row_cnt[uk_v] = u_row_cnt.get(uk_v, 0) + 1
                        n_u_c = len(u_t_map)
                        if 4 <= n_u_c <= len(rows) // 2 and all(len(ts) == 1 for ts in u_t_map.values()):
                            n_u_t1 = sum(1 for ts in u_t_map.values() if next(iter(ts)) == 1)
                            n_u_t0 = sum(1 for ts in u_t_map.values() if next(iter(ts)) == 0)
                            if n_u_t1 >= 2 and n_u_t0 >= 2 and n_u_c > best_u_cnt:
                                best_u_col = cand_u
                                best_u_cnt = n_u_c
                    c_unit_d = best_u_col
                if c_unit_d is not None and c_per is not None:
                    info["verifier_pretrend_unit_col"] = c_unit_d
                    u_pre: Dict[Tuple[int, str], List[Tuple[float, float]]] = {}
                    u_by_per: Dict[Tuple[int, str], Dict[float, List[float]]] = {}
                    for r in rows:
                        if int(float(r[c_p])) == 0:
                            tv_r = int(float(r[c_t]))
                            uk_r = str(r[c_unit_d]).strip()
                            pv_r = float(r[c_per])
                            yv_r = float(r[c_y])
                            u_pre.setdefault((tv_r, uk_r), []).append((pv_r, yv_r))
                            u_by_per.setdefault((tv_r, uk_r), {}).setdefault(pv_r, []).append(yv_r)
                    sl_1: List[float] = []
                    sl_0: List[float] = []
                    for (tv_u, _uk), pts_u in u_pre.items():
                        if len(pts_u) >= 2:
                            ts_u = np.array([pt[0] for pt in pts_u], dtype=float)
                            ys_u = np.array([pt[1] for pt in pts_u], dtype=float)
                            dt_var = float(np.var(ts_u))
                            if dt_var > 1e-12:
                                sl_val = float(np.cov(ts_u, ys_u, ddof=0)[0, 1]) / dt_var
                                (sl_1 if tv_u == 1 else sl_0).append(sl_val)
                    if len(sl_1) >= 2 and len(sl_0) >= 2:
                        m1_s, m0_s = float(np.mean(sl_1)), float(np.mean(sl_0))
                        v1_s = float(np.var(sl_1, ddof=1))
                        v0_s = float(np.var(sl_0, ddof=1))
                        se_s = math.sqrt(v1_s / len(sl_1) + v0_s / len(sl_0))
                        t_pre = abs(m1_s - m0_s) / max(se_s, 1e-9)
                        info["verifier_pretrend_welch_t"] = round(t_pre, 4)
                        if t_pre >= 4.5 and pre_drift > 0.20 * max(abs(did_att), 1e-6):
                            return False, {
                                **info,
                                "error": (
                                    f"Statistically significant pre-treatment trend divergence in analysis_table.csv "
                                    f"(Welch |t|={t_pre:.2f} >= 4.5, pre_drift={pre_drift:.4f}, ATT={did_att:.4f})"
                                ),
                            }
                    # Non-linear / interior V-shape pre-treatment shock test across all pre-period pairs (pa, pb)
                    max_step_t = 0.0
                    max_step_diff = 0.0
                    pre_pair_list = pre_periods[:10]
                    per_to_idx = {p_v: idx_p for idx_p, p_v in enumerate(pre_periods)}
                    for i_pa in range(len(pre_pair_list)):
                        for i_pb in range(i_pa + 1, len(pre_pair_list)):
                            pa_v, pb_v = pre_pair_list[i_pa], pre_pair_list[i_pb]
                            d1_p: List[float] = []
                            d0_p: List[float] = []
                            for (tv_u, _uk), pmap_u in u_by_per.items():
                                if pa_v in pmap_u and pb_v in pmap_u:
                                    dv_u = float(np.mean(pmap_u[pb_v])) - float(np.mean(pmap_u[pa_v]))
                                    (d1_p if tv_u == 1 else d0_p).append(dv_u)
                            if len(d1_p) >= 2 and len(d0_p) >= 2:
                                se_p = math.sqrt(float(np.var(d1_p, ddof=1)) / len(d1_p) + float(np.var(d0_p, ddof=1)) / len(d0_p))
                                t_step = abs(float(np.mean(d1_p)) - float(np.mean(d0_p))) / max(se_p, 1e-9)
                                step_diff = float(abs(diff_series[per_to_idx[pb_v]] - diff_series[per_to_idx[pa_v]]))
                                if t_step > max_step_t:
                                    max_step_t = t_step
                                    max_step_diff = step_diff
                    if max_step_t > 0.0:
                        info["verifier_pretrend_max_step_welch_t"] = round(max_step_t, 4)
                    if max_step_t >= 4.5 and max_step_diff > 0.20 * max(abs(did_att), 1e-6):
                        return False, {
                            **info,
                            "error": (
                                f"Statistically significant non-linear/interior pre-treatment shock in analysis_table.csv "
                                f"(Welch |t|={max_step_t:.2f} >= 4.5, step_diff={max_step_diff:.4f}, ATT={did_att:.4f})"
                            ),
                        }
        return True, info

    if is_did_strategy:
        col_map = resolve_causal_columns(cols, parsed_dag_obj)
        if all(bool(col_map.get(k)) for k in ("unit", "time", "cohort", "outcome")):
            stag_res = compute_staggered_did_att(
                rows,
                unit_col=col_map["unit"],
                time_col=col_map["time"],
                cohort_col=col_map["cohort"],
                outcome_col=col_map["outcome"],
                weight_col=col_map.get("weight", ""),
            )
            if stag_res.get("ok"):
                info["verifier_staggered_did"] = stag_res
                ver_att = float(stag_res["overall_att"])
                info["verifier_did_att"] = ver_att
                matched_diag_att = False
                for k_att in ("att", "overall_att", "did_estimate", "effect", "primary_estimate", "cs_att", "point_estimate"):
                    if k_att in diag_out and isinstance(diag_out[k_att], (int, float)) and not isinstance(diag_out[k_att], bool):
                        matched_diag_att = True
                        rep_att = float(diag_out[k_att])
                        if not math.isfinite(rep_att) or abs(rep_att - ver_att) > max(0.05, 0.25 * abs(ver_att)):
                            return False, {
                                **info,
                                "error": f"Reported staggered DiD {k_att}={rep_att} diverges from verifier Callaway-Sant'Anna ATT={ver_att}",
                            }
                if not matched_diag_att:
                    return False, {
                        **info,
                        "error": (
                            "Staggered DiD design_diagnostics JSON omitted numeric ATT estimate "
                            "(expected one of: att, overall_att, did_estimate, effect, primary_estimate, cs_att, point_estimate)"
                        ),
                    }
                # Enforce multiverse interval cross-check on staggered DiD (`att_min <= ver_att <= att_max`)
                mv_lo: Optional[float] = None
                mv_hi: Optional[float] = None
                for k_lo, k_hi in (("att_min", "att_max"), ("estimate_min", "estimate_max"), ("effect_min", "effect_max"), ("ci_lower", "ci_upper")):
                    if (
                        isinstance(mv_out, dict)
                        and k_lo in mv_out and k_hi in mv_out
                        and isinstance(mv_out[k_lo], (int, float)) and not isinstance(mv_out[k_lo], bool)
                        and isinstance(mv_out[k_hi], (int, float)) and not isinstance(mv_out[k_hi], bool)
                    ):
                        mv_lo, mv_hi = float(mv_out[k_lo]), float(mv_out[k_hi])
                        break
                if mv_lo is None or mv_hi is None or not (math.isfinite(mv_lo) and math.isfinite(mv_hi)) or mv_lo > mv_hi:
                    return False, {**info, "error": "Staggered DiD multiverse JSON must report finite ordered att_min <= att_max"}
                tol_mv = max(0.25, 0.35 * abs(ver_att))
                if ver_att < mv_lo - tol_mv or ver_att > mv_hi + tol_mv:
                    return False, {
                        **info,
                        "error": f"Staggered DiD multiverse range [{mv_lo}, {mv_hi}] incompatible with verifier Callaway-Sant'Anna ATT={ver_att}",
                    }
                return True, info
            return False, {**info, "error": str(stag_res.get("error") or "Staggered DiD verification failed")}
        return False, {
            **info,
            "error": (
                f"Identification strategy {identification_strategy!r} requires either 2x2 columns "
                "('treated', 'post', 'outcome') or staggered panel columns ('unit', 'time', 'cohort', 'outcome') in analysis_table.csv"
            ),
        }

    strat_up = identification_strategy.upper()
    is_iv_any = ("IV" in strat_up or "INSTRUMENT" in strat_up)
    # For non-DiD causal strategies (IV, RDD, synthetic control, etc.), require >= 2 finite numeric columns
    # (or >= 1 finite numeric outcome + >= 1 non-empty categorical/IV column for string-coded / NA-containing IV tables).
    num_cols_map: Dict[str, List[float]] = {}
    for c in cols:
        try:
            vals = [float(r[c]) for r in rows]
            if all(math.isfinite(v) for v in vals):
                num_cols_map[c] = vals
        except Exception:
            continue
    num_cols = len(num_cols_map)
    non_empty_cols = [c for c in cols if any(str(r.get(c, "")).strip() for r in rows)]
    if num_cols < 2 and not (is_iv_any and num_cols >= 1 and len(non_empty_cols) >= 3):
        return False, {**info, "error": f"Causal analysis_table.csv lacks >= 2 finite numeric columns (found {num_cols})"}
    info["numeric_columns"] = num_cols

    # Pass v24 + Pass v25 + Pass v26 S8- / S8-FP-1: Independent verifier-owned multi-scale local-linear
    # McCrary (2008) RDD cutoff density-discontinuity test with binary string treatment parsing (`yes`/`no`, `treated`/`control`),
    # Fuzzy RDD max-jump cutoff auto-inference, and exact slope-adjusted local-linear WLS (zero FP on unmanipulated sloped
    # Normal/Gamma distributions while catching sharp, fuzzy, narrow-band, and empty-gap bunching!).
    if "RDD" in strat_up or "REGRESSION_DISCONTINUITY" in strat_up:
        _RDD_RUN_CANDS = (
            "running_var", "running", "forcing_var", "forcing", "running_score", "score",
            "x", "dist", "distance", "cutoff_dist", "margin", "centered_x", "x_centered", "z_score",
            "gpa", "grade", "test_score", "exam_score", "income", "poverty_index", "vote_share",
            "voteshare", "birth_weight", "birthweight", "age", "population", "pop", "cutoff_var",
            "index_score", "rating", "threshold_var",
        )
        _RDD_ID_EXCL = {"id", "index", "idx", "row", "unit", "unit_id", "obs", "sample", "respondent", "student_id", "person_id"}
        _RDD_BIN_STR_PAIRS = (
            ({"yes", "y", "true", "t", "1"}, {"no", "n", "false", "f", "0"}),
            ({"treated", "treatment", "treat", "exposed", "case"}, {"control", "untreated", "unexposed", "placebo"}),
            ({"eligible", "admitted", "accepted", "awarded", "pass", "passed", "win", "won", "above"},
             {"ineligible", "rejected", "denied", "not_awarded", "fail", "failed", "loss", "lost", "below"}),
        )
        bin_tr_map: Dict[str, List[float]] = {}
        for c_b in cols:
            if c_b in num_cols_map:
                arr_b0 = np.asarray(num_cols_map[c_b], dtype=float)
                if np.all(np.isin(arr_b0, [0.0, 1.0])) and np.any(arr_b0 == 0.0) and np.any(arr_b0 == 1.0):
                    bin_tr_map[c_b] = num_cols_map[c_b]
            else:
                raw_s = [str(r.get(c_b, "")).strip().lower() for r in rows]
                u_s = {v for v in raw_s if v}
                if len(u_s) == 2 and len(raw_s) == len(rows) and all(raw_s):
                    for pos_set, neg_set in _RDD_BIN_STR_PAIRS:
                        if any(v in pos_set for v in u_s) and any(v in neg_set for v in u_s) and u_s <= (pos_set | neg_set):
                            bin_tr_map[c_b] = [1.0 if v in pos_set else 0.0 for v in raw_s]
                            break

        c_run = next((low_map[k] for k in _RDD_RUN_CANDS if k in low_map and low_map[k] in num_cols_map), None)
        c_tr_rdd = next(
            (low_map[k] for k in ("treated", "treatment", "treat", "d", "above_cutoff", "eligible", "assigned", "award", "scholarship", "pass", "passed", "win", "won") if k in low_map and low_map[k] in bin_tr_map),
            None,
        )
        if c_tr_rdd is None:
            for c_bin in bin_tr_map:
                if c_bin == c_run or c_bin.lower() in _RDD_ID_EXCL or c_bin.lower().endswith("_id"):
                    continue
                c_tr_rdd = c_bin
                break
        if c_run is None and c_tr_rdd is not None:
            ds_tmp = np.asarray(bin_tr_map[c_tr_rdd], dtype=float)
            for c_cand, vs_cand in num_cols_map.items():
                if c_cand == c_tr_rdd or c_cand.lower() in _RDD_ID_EXCL or c_cand.lower().endswith("_id"):
                    continue
                arr_c = np.asarray(vs_cand, dtype=float)
                if len(np.unique(arr_c)) < 8:
                    continue
                lo0, hi0 = float(np.min(arr_c[ds_tmp == 0.0])), float(np.max(arr_c[ds_tmp == 0.0]))
                lo1, hi1 = float(np.min(arr_c[ds_tmp == 1.0])), float(np.max(arr_c[ds_tmp == 1.0]))
                if hi0 <= lo1 + 1e-9 or hi1 <= lo0 + 1e-9:
                    c_run = c_cand
                    break
        if c_run is None:
            oc_rdd, _ = _select_b6e6_outcome_column(cols, rows)
            span_zero_cands = [
                c_cand for c_cand, vs_cand in num_cols_map.items()
                if c_cand not in (c_tr_rdd, oc_rdd)
                and c_cand.lower() not in _RDD_ID_EXCL
                and not c_cand.lower().endswith("_id")
                and len(np.unique(vs_cand)) >= 8
                and min(vs_cand) < 0.0 < max(vs_cand)
            ]
            if len(span_zero_cands) == 1:
                c_run = span_zero_cands[0]
        if c_run is not None:
            info["verifier_rdd_run_col"] = c_run
            xs_rdd = np.asarray(num_cols_map[c_run], dtype=float)
            c0_rdd: Optional[float] = None
            gap_lo_edge: Optional[float] = None
            gap_hi_edge: Optional[float] = None
            if c_tr_rdd is not None:
                ds_rdd = np.asarray(bin_tr_map[c_tr_rdd], dtype=float)
                x_lo_max = float(np.max(xs_rdd[ds_rdd == 0.0]))
                x_hi_min = float(np.min(xs_rdd[ds_rdd == 1.0]))
                if x_lo_max <= x_hi_min + 1e-9:
                    gap_lo_edge, gap_hi_edge = x_lo_max, x_hi_min
                    c0_rdd = 0.0 if (x_lo_max < 0.0 <= x_hi_min) else 0.5 * (x_lo_max + x_hi_min)
                else:
                    x_hi_max = float(np.max(xs_rdd[ds_rdd == 1.0]))
                    x_lo_min = float(np.min(xs_rdd[ds_rdd == 0.0]))
                    if x_hi_max <= x_lo_min + 1e-9:
                        gap_lo_edge, gap_hi_edge = x_hi_max, x_lo_min
                        c0_rdd = 0.0 if (x_hi_max < 0.0 <= x_lo_min) else 0.5 * (x_hi_max + x_lo_min)
                # Pass v26 S8-Fuzzy RDD cutoff auto-inference via O(N) local-window treatment-probability jump!
                if c0_rdd is None and len(xs_rdd) >= 40:
                    ord_f = np.argsort(xs_rdd, kind="mergesort")
                    xs_s = xs_rdd[ord_f]
                    ds_s = ds_rdd[ord_f]
                    n_f = len(xs_s)
                    w_f = max(15, min(60, n_f // 8))
                    if n_f >= 2 * w_f + 4:
                        csum_d = np.concatenate(([0.0], np.cumsum(ds_s)))
                        idx_arr = np.arange(w_f, n_f - w_f + 1)
                        p_left_f = (csum_d[idx_arr] - csum_d[idx_arr - w_f]) / float(w_f)
                        p_right_f = (csum_d[idx_arr + w_f] - csum_d[idx_arr]) / float(w_f)
                        jumps_f = np.abs(p_right_f - p_left_f)
                        # Only split at genuine x-value transitions (`xs_s[i-1] < xs_s[i]`)
                        valid_sp = xs_s[idx_arr - 1] < xs_s[idx_arr]
                        if np.any(valid_sp):
                            jumps_masked = np.where(valid_sp, jumps_f, -1.0)
                            best_pos = int(np.argmax(jumps_masked))
                            best_jump = float(jumps_masked[best_pos])
                            pl_b = float(p_left_f[best_pos])
                            pr_b = float(p_right_f[best_pos])
                            se_b = math.sqrt(max(1e-9, (pl_b * (1.0 - pl_b) + pr_b * (1.0 - pr_b)) / float(w_f)))
                            z_jump = best_jump / se_b
                            if best_jump >= 0.25 and z_jump >= 4.0:
                                i_sp = int(idx_arr[best_pos])
                                c0_rdd = 0.5 * (float(xs_s[i_sp - 1]) + float(xs_s[i_sp]))
                                info["verifier_rdd_fuzzy_jump"] = {
                                    "inferred_cutoff": round(c0_rdd, 6),
                                    "p_left": round(pl_b, 4),
                                    "p_right": round(pr_b, 4),
                                    "z_jump": round(z_jump, 3),
                                }
            if c0_rdd is None and float(np.min(xs_rdd)) < 0.0 < float(np.max(xs_rdd)):
                c0_rdd = 0.0
            # Shift-invariant cutoff empty-gap discontinuity test (catches arbitrary cutoff c0=0, 3.0, 100.0
            # where an empty desert immediately flanks the boundary while >=15 distinct points bunch right next to it,
            # with zero FP on discrete integer grids where open interval `(edge, edge+gap)` has 0 grid points!)
            if gap_lo_edge is not None and gap_hi_edge is not None:
                gap_w = gap_hi_edge - gap_lo_edge
                if gap_w > 1e-12:
                    strict_r = xs_rdd[(xs_rdd > gap_hi_edge + 1e-12) & (xs_rdd < gap_hi_edge + gap_w - 1e-12)]
                    strict_l = xs_rdd[(xs_rdd < gap_lo_edge - 1e-12) & (xs_rdd > gap_lo_edge - gap_w + 1e-12)]
                    n_sr, u_sr = int(len(strict_r)), int(len(np.unique(strict_r)))
                    n_sl, u_sl = int(len(strict_l)), int(len(np.unique(strict_l)))
                    if (n_sr >= 15 and u_sr >= 12) or (n_sl >= 15 and u_sl >= 12):
                        return False, {
                            **info,
                            "verifier_rdd_gap": {
                                "gap_lo": round(gap_lo_edge, 6),
                                "gap_hi": round(gap_hi_edge, 6),
                                "gap_width": round(gap_w, 6),
                                "strict_left_count": n_sl,
                                "strict_right_count": n_sr,
                            },
                            "error": (
                                f"Severe RDD cutoff empty-gap discontinuity / asymmetric sorting detected in "
                                f"analysis_table.csv (empty gap [{gap_lo_edge:.4f}, {gap_hi_edge:.4f}] flanked by "
                                f"n_left={n_sl}, n_right={n_sr} distinct observations within 1x gap width)"
                            ),
                        }
            if c0_rdd is not None:
                def _local_linear_mccrary_z(x_vals: np.ndarray, c_cut: float, half_h: float, k_bins: int) -> Optional[Tuple[float, float, int, int]]:
                    """Exact McCrary (2008) binned local-linear triangular-WLS density discontinuity Wald Z at `c_cut`."""
                    if half_h <= 1e-12 or k_bins < 2:
                        return None
                    bw_bin = half_h / float(k_bins)
                    xl = x_vals[(x_vals >= c_cut - half_h) & (x_vals < c_cut)]
                    xr = x_vals[(x_vals >= c_cut) & (x_vals <= c_cut + half_h)]
                    n_l_m, n_r_m = int(xl.size), int(xr.size)
                    min_side = max(8, 2 * k_bins)
                    if n_l_m + n_r_m < 24 or n_l_m < min_side or n_r_m < min_side:
                        return None
                    cl_bins, _ = np.histogram(xl, bins=np.linspace(c_cut - half_h, c_cut, k_bins + 1))
                    cr_bins, _ = np.histogram(xr, bins=np.linspace(c_cut, c_cut + half_h, k_bins + 1))
                    cl = cl_bins.astype(float)
                    cr = cr_bins.astype(float)
                    u_l = -(float(k_bins) - np.arange(k_bins, dtype=float) - 0.5) * bw_bin
                    u_r = (np.arange(k_bins, dtype=float) + 0.5) * bw_bin
                    w_l = 1.0 - np.abs(u_l) / half_h
                    w_r = 1.0 - np.abs(u_r) / half_h

                    def _wls_intercept(c_vec: np.ndarray, u_vec: np.ndarray, w_vec: np.ndarray) -> Optional[Tuple[float, float]]:
                        s0 = float(np.sum(w_vec))
                        s1 = float(np.sum(w_vec * u_vec))
                        s2 = float(np.sum(w_vec * u_vec * u_vec))
                        det = s0 * s2 - s1 * s1
                        if det <= 1e-18:
                            return None
                        a_vec = w_vec * (s2 - s1 * u_vec) / det
                        y_hat = float(np.sum(a_vec * c_vec))
                        var_hat = float(np.sum((a_vec * a_vec) * np.maximum(c_vec, 1.0)))
                        return y_hat, var_hat

                    est_l = _wls_intercept(cl, u_l, w_l)
                    est_r = _wls_intercept(cr, u_r, w_r)
                    if est_l is None or est_r is None:
                        return None
                    yl_h, vl_h = est_l
                    yr_h, vr_h = est_r
                    se_m = math.sqrt(max(1e-12, vl_h + vr_h))
                    z_m = abs(yr_h - yl_h) / se_m
                    p_m = math.erfc(z_m / math.sqrt(2.0))
                    return z_m, p_m, n_l_m, n_r_m

                def _poisson_lrt_mccrary(x_vals: np.ndarray, c_cut: float, half_h: float, k_bins: int) -> Optional[Tuple[float, float, float, int, int]]:
                    """Log-linear Poisson GLM Likelihood Ratio Test: H0 log(mu)=a+b*u vs H1 log(mu)=a+b*u+tau*I(u>=0).
                    Exact 0-bias on Uniform & Exponential densities; catches small-sample cliffs (e.g. 4 vs 36)!"""
                    if half_h <= 1e-12 or k_bins < 2:
                        return None
                    xl = x_vals[(x_vals >= c_cut - half_h) & (x_vals < c_cut)]
                    xr = x_vals[(x_vals >= c_cut) & (x_vals <= c_cut + half_h)]
                    n_l_p, n_r_p = int(xl.size), int(xr.size)
                    if n_l_p + n_r_p < 20 or n_l_p < 2 or n_r_p < 2:
                        return None
                    cl_p, _ = np.histogram(xl, bins=np.linspace(c_cut - half_h, c_cut, k_bins + 1))
                    cr_p, _ = np.histogram(xr, bins=np.linspace(c_cut, c_cut + half_h, k_bins + 1))
                    y_p = np.concatenate([cl_p, cr_p]).astype(float)
                    u_l = -(float(k_bins) - np.arange(k_bins, dtype=float) - 0.5) / float(k_bins)
                    u_r = (np.arange(k_bins, dtype=float) + 0.5) / float(k_bins)
                    u_p = np.concatenate([u_l, u_r])
                    ind_p = np.concatenate([np.zeros(k_bins, dtype=float), np.ones(k_bins, dtype=float)])

                    def _fit_pois_glm(X_p: np.ndarray) -> Tuple[float, np.ndarray]:
                        p_dim = X_p.shape[1]
                        beta = np.zeros(p_dim, dtype=float)
                        beta[0] = math.log(max(0.5, float(np.mean(y_p))))
                        eye_p = 1e-6 * np.eye(p_dim, dtype=float)
                        for _ in range(15):
                            eta = np.clip(np.sum(X_p * beta[None, :], axis=1), -15.0, 15.0)
                            mu = np.exp(eta)
                            H_p = np.einsum("ij,i,ik->jk", X_p, mu, X_p) + eye_p
                            g_p = np.sum(X_p * (y_p - mu)[:, None], axis=0) - 1e-6 * beta
                            try:
                                step = np.linalg.solve(H_p, g_p)
                            except np.linalg.LinAlgError:
                                break
                            beta = beta + step
                            if float(np.max(np.abs(step))) < 1e-8:
                                break
                        mu = np.exp(np.clip(np.sum(X_p * beta[None, :], axis=1), -15.0, 15.0))
                        ll = float(np.sum(y_p * np.log(np.maximum(mu, 1e-12)) - mu))
                        return ll, beta

                    X0_p = np.column_stack([np.ones_like(u_p), u_p])
                    X1_p = np.column_stack([np.ones_like(u_p), u_p, ind_p])
                    ll0, _ = _fit_pois_glm(X0_p)
                    ll1, b1 = _fit_pois_glm(X1_p)
                    z_lrt = math.sqrt(max(0.0, 2.0 * (ll1 - ll0)))
                    p_lrt = math.erfc(z_lrt / math.sqrt(2.0))
                    return z_lrt, p_lrt, abs(float(b1[2])), n_l_p, n_r_p

                left_span = float(c0_rdd - np.min(xs_rdd))
                right_span = float(np.max(xs_rdd) - c0_rdd)
                bw_sym = min(left_span, right_span)
                abs_d_rdd = np.abs(xs_rdd - c0_rdd)
                sd_x = float(np.std(xs_rdd))
                h_rot = 1.8 * sd_x * (max(1, len(xs_rdd)) ** (-0.2)) if sd_x > 1e-12 else bw_sym

                # Cap all McCrary local-linear bandwidths at `h_cap = min(bw_sym, 1.25 * h_rot)` so a global window
                # spanning > 2*sigma never fits a straight line across the curved mode of a smooth Normal/Gamma density;
                # only widen toward `bw_sym` when `h_cap` contains < 10 points on either side (small-N sparse-side cliffs!).
                h_cap = min(bw_sym, 1.25 * h_rot) if (bw_sym > 1e-12 and h_rot > 1e-12) else bw_sym
                if bw_sym > h_cap + 1e-12:
                    n_l_cap = int(np.sum((xs_rdd >= c0_rdd - h_cap) & (xs_rdd < c0_rdd)))
                    n_r_cap = int(np.sum((xs_rdd >= c0_rdd) & (xs_rdd <= c0_rdd + h_cap)))
                    if min(n_l_cap, n_r_cap) < 10:
                        h_cap = bw_sym
                cand_h: List[Tuple[str, float]] = []
                if h_cap > 1e-12:
                    for lbl_h, h_val in (
                        ("rot_125", h_cap),
                        ("rot_full", min(h_cap, h_rot)),
                        ("rot_065", min(h_cap, 0.65 * h_rot)),
                        ("sym_q25", min(h_cap, 0.25 * bw_sym)),
                    ):
                        if h_val > 1e-12:
                            cand_h.append((lbl_h, h_val))
                for q_lbl, q_val in (("quant_30", 0.30), ("quant_18", 0.18)):
                    bw_q = min(h_cap, float(np.quantile(abs_d_rdd, q_val))) if h_cap > 1e-12 else float(np.quantile(abs_d_rdd, q_val))
                    if bw_q > 1e-12:
                        cand_h.append((q_lbl, bw_q))

                z_max_rdd = 0.0
                p_min_rdd = 1.0
                severe_cliff_lrt = False
                rdd_counts_info: Dict[str, Any] = {"cutoff": round(c0_rdd, 6), "running_col": c_run, "estimator": "local_linear_mccrary"}
                seen_h: List[float] = []
                for w_lbl, w_bw in cand_h:
                    if any(abs(w_bw - sh) <= 1e-6 * max(1.0, w_bw) for sh in seen_h):
                        continue
                    seen_h.append(w_bw)
                    # Evaluate BOTH K=6/2 local-linear McCrary WLS AND K=4/2 log-linear Poisson GLM LRT
                    best_w_res: Optional[Tuple[float, float, int, int]] = None
                    for k_b in (6, 2):
                        res_ll = _local_linear_mccrary_z(xs_rdd, c0_rdd, w_bw, k_b)
                        if res_ll is not None:
                            if best_w_res is None or res_ll[0] > best_w_res[0]:
                                best_w_res = res_ll
                    for k_p in (4, 2):
                        res_pl = _poisson_lrt_mccrary(xs_rdd, c0_rdd, w_bw, k_p)
                        if res_pl is not None:
                            z_pl, p_pl, lj_pl, nl_pl, nr_pl = res_pl
                            if z_pl >= 2.8 and lj_pl >= 1.5:
                                severe_cliff_lrt = True
                            if best_w_res is None or z_pl > best_w_res[0]:
                                best_w_res = (z_pl, p_pl, nl_pl, nr_pl)
                    if best_w_res is not None:
                        z_w, p_w, n_lw, n_rw = best_w_res
                        rdd_counts_info[w_lbl] = {
                            "n_left": n_lw,
                            "n_right": n_rw,
                            "mccrary_z": round(z_w, 4),
                            "mccrary_p": round(p_w, 8),
                        }
                        if z_w > z_max_rdd:
                            z_max_rdd = z_w
                            p_min_rdd = p_w
                info["verifier_rdd_density"] = rdd_counts_info
                if z_max_rdd >= 4.0 or severe_cliff_lrt:
                    return False, {
                        **info,
                        "error": (
                            f"Severe RDD cutoff density discontinuity (bunching/sorting) directly detected in "
                            f"analysis_table.csv (local-linear McCrary |Z|={z_max_rdd:.2f}, p={p_min_rdd:.3e}; {rdd_counts_info})"
                        ),
                    }
                for _mc_k in ("mccrary_pvalue", "density_pvalue", "cutoff_density_pvalue"):
                    if _mc_k in diag_out and isinstance(diag_out[_mc_k], (int, float)) and not isinstance(diag_out[_mc_k], bool):
                        if float(diag_out[_mc_k]) > 0.10 and z_max_rdd >= 3.6:
                            return False, {
                                **info,
                                "error": f"Reported {_mc_k}={diag_out[_mc_k]} contradicts verifier local-linear McCrary p={p_min_rdd:.4e} (|Z|={z_max_rdd:.2f})",
                            }

    # Pass v24 S8- + Pass v25 S8-Independent verifier-owned IV first-stage F-statistic check (Staiger-Stock F >= 10)
    # with DAG edge parsing (`Z -> D -> Y`), expanded domain aliases (`lottery`/`schooling`), and 3-column symmetric fallback!
    _dag_declared_iv = bool(
        isinstance(parsed_dag_obj, dict)
        and str(parsed_dag_obj.get("design") or "").strip().upper() == "IV"
    )
    if "IV" in re.split(r"[^A-Z0-9]+", strat_up) or "INSTRUMENT" in strat_up or _dag_declared_iv:
        _IV_Z_CANDS = (
            "z", "iv", "instrument", "encouragement", "assigned", "assignment", "z_iv", "inst",
            "lottery", "draft", "draft_num", "quarter", "qob", "rainfall", "rain", "weather",
            "distance", "proximity", "judge", "examiner", "voucher", "eligibility", "offer",
            "random_offer", "shift_share", "bartik",
        )
        _IV_D_CANDS = (
            "d", "endog", "endogenous", "treated", "treatment", "treat", "uptake", "takeup",
            "received", "x_endog", "schooling", "education", "educ", "years_schooling",
            "attendance", "enrollment", "enrolled", "dosage", "dose", "exposure", "hours",
            "participation", "program", "training", "price", "quantity", "migration",
            "incarceration", "insurance",
        )
        c_z: Optional[str] = None
        c_d: Optional[str] = None
        # 1. Try reading exact Z -> D -> Y structure from manifested causal DAG / equations file
        if dag_path is not None and dag_path.exists():
            try:
                dag_txt = dag_path.read_text(encoding="utf-8", errors="ignore")
                dag_edges: List[Tuple[str, str]] = []
                dag_explicit_controls: Optional[List[str]] = None
                dag_txt_stripped = dag_txt.strip()
                if dag_txt_stripped.startswith(("{", "[")):
                    try:
                        dag_obj = json.loads(dag_txt_stripped)
                    except json.JSONDecodeError as exc:
                        return False, {**info, "error": f"Malformed JSON in causal DAG file {dag_path.name}: {exc}"}
                    if isinstance(dag_obj, dict):
                        _col_map_dag_raw = dag_obj.get("column_mapping") or {}
                        _node_to_csv_low: Dict[str, str] = {}
                        if isinstance(_col_map_dag_raw, dict):
                            for _k_cm, _v_cm in _col_map_dag_raw.items():
                                _ks = str(_k_cm).strip().lower()
                                _vs = str(_v_cm).strip().lower()
                                if _ks and _vs:
                                    _node_to_csv_low[_ks] = _vs
                        def _map_dag_n(nm_raw: Any) -> str:
                            s_m = str(nm_raw).strip().lower()
                            return _node_to_csv_low.get(s_m, s_m)
                        for k_z_d in ("instrument", "z", "iv", "instrument_col", "instrument_column"):
                            vz_d = dag_obj.get(k_z_d)
                            if isinstance(vz_d, str):
                                vz_m = _map_dag_n(vz_d)
                                if vz_m in low_map:
                                    c_z = low_map[vz_m]
                                    break
                        for k_d_d in ("treatment", "endogenous", "d", "treatment_col", "endogenous_col"):
                            vd_d = dag_obj.get(k_d_d)
                            if isinstance(vd_d, str):
                                vd_m = _map_dag_n(vd_d)
                                if vd_m in low_map and low_map[vd_m] != c_z:
                                    c_d = low_map[vd_m]
                                    break
                        for k_c_d in ("controls", "covariates", "adjustment_set", "conditioning_set"):
                            vc_d = dag_obj.get(k_c_d)
                            if isinstance(vc_d, list):
                                dag_explicit_controls = [_map_dag_n(x_c) for x_c in vc_d if str(x_c).strip()]
                                break
                        raw_edges = dag_obj.get("edges") or dag_obj.get("directed_edges") or dag_obj.get("arrows") or []
                        if isinstance(raw_edges, list):
                            for ed in raw_edges:
                                if isinstance(ed, (list, tuple)) and len(ed) == 2:
                                    dag_edges.append((_map_dag_n(ed[0]), _map_dag_n(ed[1])))
                                elif isinstance(ed, dict):
                                    s_e = ed.get("from") or ed.get("source") or ed.get("src")
                                    t_e = ed.get("to") or ed.get("target") or ed.get("dst")
                                    if s_e and t_e:
                                        dag_edges.append((_map_dag_n(s_e), _map_dag_n(t_e)))
                                elif isinstance(ed, str) and "->" in ed:
                                    _ed_parts = [_p.strip() for _p in ed.split("->") if _p.strip()]
                                    for _i_ep in range(len(_ed_parts) - 1):
                                        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", _ed_parts[_i_ep]) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", _ed_parts[_i_ep + 1]):
                                            dag_edges.append((_map_dag_n(_ed_parts[_i_ep]), _map_dag_n(_ed_parts[_i_ep + 1])))
                if not dag_edges:
                    for _line_d in re.split(r"[\r\n,;]+", dag_txt):
                        if "->" not in _line_d:
                            continue
                        _lparts = [_p.strip() for _p in _line_d.split("->") if _p.strip()]
                        for _i_lp in range(len(_lparts) - 1):
                            m_u = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*$", _lparts[_i_lp])
                            m_v = re.match(r"^\s*([A-Za-z_][A-Za-z0-9_]*)", _lparts[_i_lp + 1])
                            if m_u and m_v:
                                dag_edges.append((m_u.group(1).lower(), m_v.group(1).lower()))
                if not dag_edges:
                    if dag_txt_stripped == "{}" and not require_nonempty_dag:
                        info["dag_edges_declared"] = False
                    else:
                        return False, {
                            **info,
                            "error": f"IV causal DAG file {dag_path.name!r} declared zero directed edges (plain prose or empty DAG rejected)",
                        }
                if dag_edges:
                    # Pass v26 + Pass v27 S8-Exact graph-theoretic Exclusion Restriction IV verification!
                    # Build full DAG over ALL declared nodes (including unobserved mediators like `u_med`), and check
                    # directed reachability from `Z` to outcome `Y` in `G \ {D}` (catching BOTH direct `Z -> Y` AND
                    # indirect `Z -> U -> ... -> Y` bypassing `D`!). Fail closed immediately if the declared instrument
                    # or EVERY candidate instrument triple violates the Exclusion Restriction!
                    num_low = {c.lower() for c in num_cols_map}
                    # Pass v30 FP-1: Include ALL observed CSV columns (both numeric AND categorical/string
                    # covariates like `region`) as observed nodes in Pearl IV DAG d-separation!
                    all_obs_low = {c.lower() for c in cols}
                    adj_out_all: Dict[str, Set[str]] = {}
                    adj_in_all: Dict[str, Set[str]] = {}
                    dag_nodes_all: Set[str] = set()
                    for u_e, v_e in dag_edges:
                        # Pass v30 Reject self-loops immediately (a self-loop `z -> z` is a 1-cycle!)
                        if u_e == v_e:
                            return False, {
                                **info,
                                "error": f"IV causal graph contains a self-loop cycle on {u_e!r} (not a valid DAG)",
                            }
                        adj_out_all.setdefault(u_e, set()).add(v_e)
                        adj_in_all.setdefault(v_e, set()).add(u_e)
                        dag_nodes_all.add(u_e)
                        dag_nodes_all.add(v_e)

                    def _reachable_nodes(start_n: str) -> Set[str]:
                        seen_r: Set[str] = set()
                        q_r = list(adj_out_all.get(start_n, ()))
                        while q_r:
                            c_r = q_r.pop(0)
                            if c_r not in seen_r:
                                seen_r.add(c_r)
                                q_r.extend(adj_out_all.get(c_r, ()))
                        return seen_r

                    def _has_path_avoiding(src_n: str, dst_n: str, blocked_n: Set[str]) -> bool:
                        if src_n == dst_n:
                            return True
                        q_p = [src_n]
                        seen_p = {src_n} | set(blocked_n)
                        while q_p:
                            cur_p = q_p.pop(0)
                            for nxt_p in adj_out_all.get(cur_p, ()):
                                if nxt_p == dst_n:
                                    return True
                                if nxt_p not in seen_p:
                                    seen_p.add(nxt_p)
                                    q_p.append(nxt_p)
                        return False

                    # Pass v29 S8-Verify DAG acyclicity via 3-color DFS! Any directed cycle
                    # (e.g. reverse causality `z -> d -> y -> z`) immediately violates DAG identification!
                    _dfs_col: Dict[str, int] = {}
                    def _dag_has_cycle() -> bool:
                        for st_n in sorted(dag_nodes_all):
                            if _dfs_col.get(st_n, 0) != 0:
                                continue
                            stk_c: List[Tuple[str, Any]] = [(st_n, iter(sorted(adj_out_all.get(st_n, set()))))]
                            _dfs_col[st_n] = 1
                            while stk_c:
                                cur_c, it_c = stk_c[-1]
                                try:
                                    nxt_c = next(it_c)
                                    st_col = _dfs_col.get(nxt_c, 0)
                                    if st_col == 1:
                                        return True
                                    if st_col == 0:
                                        _dfs_col[nxt_c] = 1
                                        stk_c.append((nxt_c, iter(sorted(adj_out_all.get(nxt_c, set())))))
                                except StopIteration:
                                    _dfs_col[cur_c] = 2
                                    stk_c.pop()
                        return False

                    if _dag_has_cycle():
                        return False, {
                            **info,
                            "error": "IV causal graph contains a directed cycle (not a valid DAG; reverse causality rejected)",
                        }

                    oc_dag_hint, _ = _select_b6e6_outcome_column(cols, rows)
                    y_sinks = sorted(n for n in dag_nodes_all if not adj_out_all.get(n) and adj_in_all.get(n))
                    # Always include declared outcome / CSV outcome column even if `adj_in_all` is empty
                    # (so reverse causality `outcome -> d` is explicitly caught rather than skipped!).
                    _explicit_y_cands = [
                        _map_dag_n(parsed_dag_obj.get(k_y))
                        for k_y in ("outcome", "y", "outcome_col")
                        if str(parsed_dag_obj.get(k_y) or "").strip()
                    ]
                    if oc_dag_hint:
                        _explicit_y_cands.append(oc_dag_hint.lower())
                    for _ey in reversed(_explicit_y_cands):
                        if _ey and _ey in dag_nodes_all:
                            if _ey not in y_sinks:
                                y_sinks = [_ey] + y_sinks
                            else:
                                y_sinks = [_ey] + [y for y in y_sinks if y != _ey]

                    # Pass v30 , FP-1): Exact Brito & Pearl (2002) IV Graphical Identification
                    # via Bayes-Ball d-separation on the manipulated DAG `G_{\underline{D}}` (outgoing edges of `D` removed)!
                    # Completely handles exclusion restriction (even without `d -> y`), post-treatment mediators/colliders,
                    # descendant-of-Z colliders, M-bias & butterfly bias, AND observed categorical covariates (`region`)!
                    def _ancestors_in(adj_in_g: Dict[str, Set[str]], starts: Set[str]) -> Set[str]:
                        anc = set(starts)
                        q_a = list(starts)
                        while q_a:
                            c_a = q_a.pop(0)
                            for p_a in adj_in_g.get(c_a, ()):
                                if p_a not in anc:
                                    anc.add(p_a)
                                    q_a.append(p_a)
                        return anc

                    def _d_separated(adj_out_g: Dict[str, Set[str]], adj_in_g: Dict[str, Set[str]], src_n: str, dst_n: str, cond_s: Set[str]) -> bool:
                        """Exact Pearl Bayes-Ball d-separation: True iff `src_n ⊥ dst_n | cond_s` in DAG."""
                        if src_n == dst_n:
                            return False
                        anc_c = _ancestors_in(adj_in_g, cond_s)
                        # Queue items: (node, came_from_child: bool) — True = moving UP (via parent), False = moving DOWN (via child)
                        q_bb: List[Tuple[str, bool]] = [(src_n, True), (src_n, False)]
                        vis_bb: Set[Tuple[str, bool]] = set(q_bb)
                        while q_bb:
                            nd_b, from_child = q_bb.pop(0)
                            if nd_b == dst_n:
                                return False
                            in_cond = nd_b in cond_s
                            if from_child and not in_cond:
                                # Pass UP to parents & DOWN to children (fork/chain non-collider)
                                for p_b in adj_in_g.get(nd_b, ()):
                                    if (p_b, True) not in vis_bb:
                                        vis_bb.add((p_b, True)); q_bb.append((p_b, True))
                                for ch_b in adj_out_g.get(nd_b, ()):
                                    if (ch_b, False) not in vis_bb:
                                        vis_bb.add((ch_b, False)); q_bb.append((ch_b, False))
                            elif not from_child:
                                if not in_cond:
                                    # Chain continuing DOWN to children
                                    for ch_b in adj_out_g.get(nd_b, ()):
                                        if (ch_b, False) not in vis_bb:
                                            vis_bb.add((ch_b, False)); q_bb.append((ch_b, False))
                                if nd_b in anc_c:
                                    # Collider (conditioned on itself or a descendant): pass UP to parents!
                                    for p_b in adj_in_g.get(nd_b, ()):
                                        if (p_b, True) not in vis_bb:
                                            vis_bb.add((p_b, True)); q_bb.append((p_b, True))
                        return True

                    def _check_iv_pearl_dsep(z_n: str, d_n: str, y_n: str) -> Optional[str]:
                        # Build G_{\underline{D}}: remove all outgoing edges of d_n
                        adj_out_ud = {u: (set() if u == d_n else set(vs)) for u, vs in adj_out_all.items()}
                        adj_in_ud: Dict[str, Set[str]] = {}
                        for u, vs in adj_out_ud.items():
                            for v in vs:
                                adj_in_ud.setdefault(v, set()).add(u)
                        desc_z = _reachable_nodes(z_n)
                        desc_d = _reachable_nodes(d_n)
                        desc_y = _reachable_nodes(y_n)
                        if dag_explicit_controls is not None:
                            w_set = set(dag_explicit_controls)
                            unobs_c = [c for c in sorted(w_set) if c not in all_obs_low]
                            if unobs_c:
                                return f"unobserved control variable(s) {unobs_c!r}"
                            bad_post = [c for c in sorted(w_set) if c in desc_d or c in desc_y or c in (z_n, d_n, y_n)]
                            if bad_post:
                                return f"invalid post-treatment/post-outcome control(s) {bad_post!r}"
                            if _d_separated(adj_out_all, adj_in_all, z_n, d_n, w_set):
                                return f"controls {sorted(w_set)!r} d-separate instrument {z_n!r} from treatment {d_n!r} (Relevance blocked)"
                            if not _d_separated(adj_out_ud, adj_in_ud, z_n, y_n, w_set):
                                return f"instrument {z_n!r} is NOT d-separated from outcome {y_n!r} in G_under_{d_n} given {sorted(w_set)!r}"
                            return None
                        # When `controls`/`adjustment_set` is omitted, require unconditional IV identification (∅) —
                        # do NOT silently invent an unverified conditioning set `w_anc`!
                        if not _d_separated(adj_out_all, adj_in_all, z_n, d_n, set()) and _d_separated(adj_out_ud, adj_in_ud, z_n, y_n, set()):
                            return None
                        # Identify an explicit violating confounder if present for clear diagnostics
                        for u_n in sorted(dag_nodes_all):
                            if u_n not in (z_n, d_n, y_n):
                                if _has_path_avoiding(u_n, z_n, {d_n, y_n}) and _has_path_avoiding(u_n, y_n, {z_n, d_n}):
                                    return f"confounder {u_n!r} opens unblocked path between {z_n!r} and {y_n!r} (declare explicit `adjustment_set`/`controls` if observed and conditioned in estimator)"
                        return f"instrument {z_n!r} is NOT d-separated from outcome {y_n!r} in manipulated DAG G_under_{d_n}"

                    def _check_iv_dag_pair(cz_in: str, cd_in: str) -> Optional[str]:
                        cz_l, cd_l = cz_in.lower(), cd_in.lower()
                        if cz_l not in dag_nodes_all or cd_l not in dag_nodes_all or not y_sinks:
                            return (
                                f"IV causal DAG nodes {sorted(dag_nodes_all)} do not cover instrument {cz_in!r}, "
                                f"treatment {cd_in!r}, and outcome {y_sinks!r} (unbound conceptual IV DAG rejected)"
                            )
                        if not _has_path_avoiding(cz_l, cd_l, set()):
                            return (
                                f"IV causal DAG violates Relevance: no directed path from "
                                f"instrument {cz_in!r} to treatment {cd_in!r}"
                            )
                        for y_k in y_sinks:
                            if y_k in (cz_l, cd_l):
                                continue
                            if _has_path_avoiding(y_k, cd_l, set()):
                                return (
                                    f"IV causal DAG violates causal directionality: outcome {y_k!r} is an ancestor "
                                    f"of treatment {cd_in!r} (reverse causality forbidden)"
                                )
                            if _has_path_avoiding(cz_l, y_k, {cd_l}):
                                return (
                                    f"IV causal DAG violates Exclusion Restriction: directed path from "
                                    f"instrument {cz_in!r} to outcome {y_k!r} bypassing treatment {cd_in!r}"
                                )
                            dsep_err = _check_iv_pearl_dsep(cz_l, cd_l, y_k)
                            if dsep_err is not None:
                                return f"IV causal DAG violates Independence/d-separation: {dsep_err}"
                        return None

                    # Explicit `instrument` & `treatment` declared in DAG JSON: verify ALL 3 Pearl IV criteria directly!
                    if c_z is not None and c_d is not None:
                        _dag_err_decl = _check_iv_dag_pair(c_z, c_d)
                        if _dag_err_decl:
                            return False, {**info, "error": _dag_err_decl}

                    if c_z is None or c_d is None:
                        cand_iv_triples: List[Tuple[int, str, str]] = []
                        violating_iv_triples: List[Tuple[str, str, str, str]] = []
                        cols_low_set = {c.lower() for c in cols}
                        for y_k in y_sinks:
                            # Pass v29 S8-Search BOTH 1-hop AND multi-hop ancestors `z_k ->* d_k ->* y_k` (including string-coded z/d)!
                            d_cands = [n_d for n_d in sorted(dag_nodes_all) if n_d in cols_low_set and n_d != y_k and _has_path_avoiding(n_d, y_k, set())]
                            for d_k in d_cands:
                                for z_k in sorted(dag_nodes_all):
                                    if z_k not in cols_low_set or z_k == y_k or z_k == d_k:
                                        continue
                                    if not _has_path_avoiding(z_k, d_k, {y_k}):
                                        continue
                                    # Strict Exclusion Restriction: Z must have NO directed path (direct OR indirect!)
                                    # to Y when D is removed from the DAG!
                                    if _has_path_avoiding(z_k, y_k, {d_k}):
                                        violating_iv_triples.append(("exclusion", z_k, d_k, y_k))
                                        continue
                                    # Strict Pearl d-separation (Independence + no mediator/collider bias)
                                    dsep_c_err = _check_iv_pearl_dsep(z_k, d_k, y_k)
                                    if dsep_c_err is not None:
                                        violating_iv_triples.append((f"independence({dsep_c_err})", z_k, d_k, y_k))
                                        continue
                                    z_parents = adj_in_all.get(z_k, set())
                                    non_conf_parents = sum(1 for wp in z_parents if not _has_path_avoiding(wp, y_k, {z_k, d_k}))
                                    is_direct_d_y = 0 if d_k in adj_in_all.get(y_k, set()) else 1
                                    is_direct_z_d = 0 if z_k in adj_in_all.get(d_k, set()) else 1
                                    cand_iv_triples.append((is_direct_d_y * 10 + is_direct_z_d * 5 + non_conf_parents, z_k, d_k))
                        if cand_iv_triples:
                            cand_iv_triples.sort(key=lambda t_iv: (t_iv[0], len(adj_in_all.get(t_iv[1], set())), t_iv[1], t_iv[2]))
                            _, best_z_k, best_d_k = cand_iv_triples[0]
                            c_z = c_z or low_map[best_z_k]
                            c_d = c_d or low_map[best_d_k]
                        elif violating_iv_triples:
                            vkind, vz_k, vd_k, vy_k = violating_iv_triples[0]
                            return False, {
                                **info,
                                "error": (
                                    f"IV causal DAG violates {vkind}: candidate instrument {vz_k!r} for treatment "
                                    f"{vd_k!r} and outcome {vy_k!r} fails Pearl IV graphical identification"
                                ),
                            }
                        else:
                            # Fallback to legacy 2-hop no-shortcut search if DAG lacks a clean sink
                            for z_k, outs_z in adj_out_all.items():
                                if z_k not in num_low or adj_in_all.get(z_k):
                                    continue
                                for d_k in outs_z:
                                    if d_k not in num_low:
                                        continue
                                    outs_d = adj_out_all.get(d_k, set())
                                    if outs_d and not any(_has_path_avoiding(z_k, y_o, {d_k}) for y_o in outs_d):
                                        c_z = c_z or low_map[z_k]
                                        c_d = c_d or low_map[d_k]
                                        break
                                if c_z and c_d:
                                    break
            except Exception as exc:
                return False, {**info, "error": f"Failed validating IV causal DAG {dag_path.name}: {exc}"}
        # 2. Expanded canonical IV instrument / endogenous treatment column names (including string-coded / NA-bearing columns!)
        if c_z is None:
            c_z = next((low_map[k] for k in _IV_Z_CANDS if k in low_map and low_map[k] != c_d), None)
        if c_d is None:
            c_d = next((low_map[k] for k in _IV_D_CANDS if k in low_map and low_map[k] != c_z), None)
        # Pass v29 S8-ALWAYS re-check Pearl IV DAG criteria whenever canonical fallback resolved `(c_z, c_d)`
        # AND both nodes exist in the parsed DAG!
        if c_z is not None and c_d is not None and dag_path is not None:
            try:
                if "_check_iv_dag_pair" in locals():
                    _dag_err_post = _check_iv_dag_pair(c_z, c_d)
                    if _dag_err_post:
                        return False, {**info, "error": _dag_err_post}
            except Exception as exc:
                return False, {**info, "error": f"Failed post-check of IV causal DAG: {exc}"}
        # 3. Exact Frisch-Waugh-Lovell symmetric fallback (`F(d ~ z | X) == F(z ~ d | X)` when 2 non-outcome,
        # non-covariate numeric columns remain, OR exact vectorized precision-matrix partial F-stat across ALL
        # unordered pairs when 3..60 opaque non-outcome columns exist without a matched DAG — Pass v29 S8-!)
        oc_iv, _ = _select_b6e6_outcome_column(cols, rows)
        if c_z is None or c_d is None:
            _iv_id_excl = {"id", "index", "idx", "row", "unit", "unit_id", "city", "respondent", "sample", "obs"}
            _iv_cov_excl = {
                "age", "age_yr", "age_yrs", "sex", "gender", "female", "male", "bmi", "weight", "height",
                "race", "ethnicity", "married", "urban", "rural", "region", "state", "county", "district",
                "stratum", "stratum_idx", "strata", "cohort", "year", "wave", "period", "month", "quarter",
                "baseline", "pre_outcome", "experience", "tenure", "household_size", "hh_size", "family_size",
                "site", "hospital", "clinic", "school", "firm", "industry", "occupation", "control",
                "covariate", "cov", "cov1", "cov2", "x1", "x2", "x3", "w", "w1", "w2",
            }
            rem_iv_cols = [
                c_n for c_n in num_cols_map
                if c_n != oc_iv and c_n.lower() not in _iv_id_excl and not c_n.lower().endswith("_id")
            ]
            if len(rem_iv_cols) > 2:
                rem_no_cov = [
                    c_n for c_n in rem_iv_cols
                    if c_n.lower() not in _iv_cov_excl and not c_n.lower().startswith(("cov_", "control_", "baseline_", "stratum_"))
                ]
                if len(rem_no_cov) == 2:
                    rem_iv_cols = rem_no_cov
            if len(rem_iv_cols) == 2:
                if c_z is None and c_d is None:
                    c_z, c_d = rem_iv_cols[0], rem_iv_cols[1]
                elif c_z is None:
                    c_z = next((c_n for c_n in rem_iv_cols if c_n != c_d), None)
                elif c_d is None:
                    c_d = next((c_n for c_n in rem_iv_cols if c_n != c_z), None)
            elif len(rem_iv_cols) >= 5:
                # Pass v30 Fail closed on wide opaque IV tables (>= 5 unnamed non-outcome columns
                # with NO matched DAG and NO canonical instrument/treatment column names) — prevents both >60-col
                # cap evasion AND nuisance-covariate collinearity (`c3 = 2*c2`) spoofing!
                return False, {
                    **info,
                    "error": (
                        f"Opaque IV analysis_table.csv has {len(rem_iv_cols)} unnamed non-outcome numeric columns "
                        f"without an explicit DAG (`dag_path`) or standard instrument/treatment column names; "
                        f"cannot verify Staiger-Stock F >= 10 without role identification (fail-closed)"
                    ),
                }
            elif 3 <= len(rem_iv_cols) <= 4:
                if len(rows) < 8:
                    return False, {
                        **info,
                        "error": f"Insufficient rows (N={len(rows)} < 8) to verify Staiger-Stock F >= 10 on opaque IV analysis_table.csv (fail-closed)",
                    }
                # Pass v27 + Pass v29 + Pass v30 Exact FWL partial F-stat across all 3..4 opaque
                # non-outcome columns, IGNORING exact/near-exact collinear copies (`R^2 >= 0.9999`) so a deterministic
                # duplicate column (`c3 = 2*c2`) can NEVER spoof a valid IV first stage!
                nonconst_rem = [c_n for c_n in rem_iv_cols if float(np.std(np.asarray(num_cols_map[c_n], dtype=float))) > 1e-12]
                p_nc = len(nonconst_rem)
                df2_all = len(rows) - p_nc - 1
                max_pair_f = -1.0
                best_pair_cols: Optional[Tuple[str, str]] = None
                if p_nc >= 2 and df2_all >= 2:
                    ones_p = np.ones(len(rows), dtype=float)
                    for i_p in range(p_nc):
                        for j_p in range(i_p + 1, p_nc):
                            ca_p, cb_p = nonconst_rem[i_p], nonconst_rem[j_p]
                            if c_z is not None and c_z not in (ca_p, cb_p):
                                continue
                            if c_d is not None and c_d not in (ca_p, cb_p):
                                continue
                            other_p = [c_n for c_n in nonconst_rem if c_n not in (ca_p, cb_p)]
                            Xa_p = np.asarray(num_cols_map[ca_p], dtype=float)
                            Xb_p = np.asarray(num_cols_map[cb_p], dtype=float)
                            X_red_p = np.column_stack([ones_p] + [np.asarray(num_cols_map[cc], dtype=float) for cc in other_p]) if other_p else ones_p[:, None]
                            X_full_p = np.column_stack([X_red_p, Xa_p])
                            df2_p = len(rows) - X_full_p.shape[1]
                            if df2_p >= 2:
                                b_r, _, _, _ = np.linalg.lstsq(X_red_p, Xb_p, rcond=None)
                                b_f, _, _, _ = np.linalg.lstsq(X_full_p, Xb_p, rcond=None)
                                rss_r = float(np.sum((Xb_p - np.sum(X_red_p * b_r[None, :], axis=1)) ** 2))
                                rss_f = float(np.sum((Xb_p - np.sum(X_full_p * b_f[None, :], axis=1)) ** 2))
                                if rss_r <= 1e-15 or rss_f <= 1e-4 * rss_r:
                                    # Exact/near-exact deterministic collinearity (R^2 >= 0.9999): reject as nuisance copy
                                    continue
                                f_p = max(0.0, rss_r - rss_f) / max(rss_f / float(df2_p), 1e-15)
                                if f_p > max_pair_f:
                                    max_pair_f = f_p
                                    best_pair_cols = (ca_p, cb_p)
                if max_pair_f < 10.0:
                    info["verifier_iv_opaque_max_partial_f"] = round(max(0.0, max_pair_f), 4)
                    return False, {
                        **info,
                        "error": (
                            f"Weak IV first-stage instrument directly detected across all non-collinear opaque column pairs "
                            f"in analysis_table.csv (max partial F={max(0.0, max_pair_f):.2f} < 10.0 Staiger-Stock floor; "
                            f"best pair={best_pair_cols})"
                        ),
                    }
        if c_z is None or c_d is None:
            return False, {
                **info,
                "error": (
                    f"Cannot verify IV Staiger-Stock first-stage F >= 10: unable to identify both instrument ({c_z!r}) "
                    f"and endogenous treatment ({c_d!r}) columns in analysis_table.csv (fail-closed)"
                ),
            }
        if c_z is not None and c_d is not None:
            info["verifier_iv_z_col"] = c_z
            info["verifier_iv_d_col"] = c_d
            _IV_EXCL_COV = {c_z, c_d, oc_iv} if oc_iv else {c_z, c_d}
            # When a causal DAG is present, condition STRICTLY on DAG-declared `controls`/`adjustment_set`
            # (never blindly conditioning on undeclared extra/collider CSV columns that inflate weak-IV F!).
            if dag_path is not None and dag_path.exists():
                _allowed_iv_ctrl = set(dag_explicit_controls or ())
                cov_cols_iv = [
                    c_n for c_n in num_cols_map
                    if c_n not in _IV_EXCL_COV and c_n.lower() in _allowed_iv_ctrl
                ][:8]
            else:
                cov_cols_iv = [
                    c_n for c_n in num_cols_map
                    if c_n not in _IV_EXCL_COV
                    and c_n.lower() not in ("id", "index", "idx", "row", "unit", "unit_id", "city", "respondent", "sample", "obs")
                ][:8]
            # Support BOTH numeric (with optional NA rows filtered complete-case) AND string-coded categorical
            # instruments/binary treatments so string-coded or NA-bearing IV tables NEVER fail open!
            _IV_NA_SET = {"", "na", "n/a", "nan", "null", "none", "missing", "."}
            def _try_float_iv(raw_val: Any) -> Optional[float]:
                s_v = str(raw_val if raw_val is not None else "").strip()
                if s_v.lower() in _IV_NA_SET:
                    return None
                try:
                    fv = float(s_v)
                    return fv if math.isfinite(fv) else None
                except ValueError:
                    return None

            valid_row_idxs: List[int] = []
            z_raw_valid: List[str] = []
            d_raw_valid: List[str] = []
            for _ri, _rr in enumerate(rows):
                _zv_s = str(_rr.get(c_z, "")).strip()
                _dv_s = str(_rr.get(c_d, "")).strip()
                if _zv_s.lower() in _IV_NA_SET or _dv_s.lower() in _IV_NA_SET:
                    continue
                valid_row_idxs.append(_ri)
                z_raw_valid.append(_zv_s)
                d_raw_valid.append(_dv_s)

            n_iv_valid = len(valid_row_idxs)
            if n_iv_valid < 6:
                return False, {
                    **info,
                    "error": f"Insufficient complete-case sample size (N={n_iv_valid} < 6) to verify IV Staiger-Stock F >= 10 (fail-closed)",
                }
            # Parse treatment `d`: numeric OR binary string-coded
            d_floats = [_try_float_iv(x) for x in d_raw_valid]
            if all(x is not None for x in d_floats):
                d_arr = np.asarray([float(x) for x in d_floats], dtype=float)
            else:
                d_cats = sorted(set(d_raw_valid))
                if len(d_cats) == 2:
                    d_arr = np.asarray([1.0 if x == d_cats[1] else 0.0 for x in d_raw_valid], dtype=float)
                elif len(d_cats) < 2:
                    info["verifier_iv_first_stage_f"] = 0.0
                    return False, {
                        **info,
                        "error": f"Constant/zero-variance endogenous treatment `{c_d}` (F=0.0 < 10.0 Staiger-Stock floor; fail-closed)",
                    }
                else:
                    return False, {
                        **info,
                        "error": f"Non-numeric multi-category endogenous treatment `{c_d}` ({len(d_cats)} categories); cannot compute IV first-stage F (fail-closed)",
                    }
            # Parse instrument `z`: numeric OR categorical (2..12 categories -> K-1 dummy matrix)
            z_floats = [_try_float_iv(x) for x in z_raw_valid]
            if all(x is not None for x in z_floats):
                z_mat = np.asarray([float(x) for x in z_floats], dtype=float)[:, None]
                if float(np.std(z_mat)) <= 1e-12:
                    info["verifier_iv_first_stage_f"] = 0.0
                    return False, {
                        **info,
                        "error": f"Constant/zero-variance IV instrument `{c_z}` (F=0.0 < 10.0 Staiger-Stock floor; fail-closed)",
                    }
            else:
                z_cats = sorted(set(z_raw_valid))
                if len(z_cats) < 2:
                    info["verifier_iv_first_stage_f"] = 0.0
                    return False, {
                        **info,
                        "error": f"Constant/zero-variance string-coded IV instrument `{c_z}` (F=0.0 < 10.0 Staiger-Stock floor; fail-closed)",
                    }
                if len(z_cats) > 12:
                    return False, {
                        **info,
                        "error": f"String-coded IV instrument `{c_z}` has too many categories ({len(z_cats)} > 12); fail-closed",
                    }
                z_mat = np.column_stack([
                    np.asarray([1.0 if x == cat else 0.0 for x in z_raw_valid], dtype=float)
                    for cat in z_cats[1:]
                ])

            if float(np.std(d_arr)) <= 1e-12:
                info["verifier_iv_first_stage_f"] = 0.0
                return False, {
                    **info,
                    "error": f"Constant/zero-variance endogenous treatment `{c_d}` (F=0.0 < 10.0 Staiger-Stock floor; fail-closed)",
                }
            ones_iv = np.ones(n_iv_valid, dtype=float)
            X_red = np.column_stack(
                [ones_iv] + [np.asarray([num_cols_map[cc][idx_r] for idx_r in valid_row_idxs], dtype=float) for cc in cov_cols_iv]
            ) if cov_cols_iv else ones_iv[:, None]
            X_full = np.column_stack([X_red, z_mat])
            df1_iv = z_mat.shape[1]
            df2_iv = n_iv_valid - X_full.shape[1]
            if df2_iv < 2:
                return False, {
                    **info,
                    "error": f"Insufficient residual degrees of freedom (df2={df2_iv} < 2) to verify IV first-stage F (fail-closed)",
                }
            b_red, _, _, _ = np.linalg.lstsq(X_red, d_arr, rcond=None)
            b_full, _, _, _ = np.linalg.lstsq(X_full, d_arr, rcond=None)
            rss_red = float(np.sum((d_arr - np.sum(X_red * b_red[None, :], axis=1)) ** 2))
            rss_full = float(np.sum((d_arr - np.sum(X_full * b_full[None, :], axis=1)) ** 2))
            if rss_full <= 1e-18 and rss_red > 1e-18:
                f_iv = 1e9
            elif rss_full > 1e-18:
                f_iv = max(0.0, ((rss_red - rss_full) / float(df1_iv)) / (rss_full / float(df2_iv)))
            else:
                f_iv = 0.0
            info["verifier_iv_first_stage_f"] = round(f_iv, 6)
            if f_iv < 10.0:
                return False, {
                    **info,
                    "error": (
                        f"Weak IV first-stage directly computed from analysis_table.csv "
                        f"(F={f_iv:.4f} < 10.0; instrument={c_z!r}, treatment={c_d!r})"
                    ),
                }
            for _fk in ("first_stage_f", "first_stage_f_stat", "f_stat", "iv_f_stat"):
                if _fk in diag_out and isinstance(diag_out[_fk], (int, float)) and not isinstance(diag_out[_fk], bool):
                    rep_f = float(diag_out[_fk])
                    if f_iv < 1e8 and abs(rep_f - f_iv) > max(5.0, 0.50 * f_iv):
                        return False, {
                            **info,
                            "error": f"Reported {_fk}={rep_f:.4f} contradicts verifier-computed IV first-stage F={f_iv:.4f}",
                        }
    return True, info


_B6E6_EXCLUDED_OUTCOME_COLS = {
    "treated", "treatment", "treat", "post", "after", "year", "time", "period",
    "id", "index", "idx", "row", "run", "sample", "trial", "city", "unit",
    "state", "region", "country", "group", "arm", "stratum", "weight", "respondent",
    # Pass v10 E4-FP: Exclude IV instruments, endogenous treatments, and RDD running variables from outcome selection!
    "z", "iv", "instrument", "encouragement", "assigned", "assignment",
    "d", "endog", "endogenous", "uptake", "takeup", "received",
    "running", "running_var", "forcing", "forcing_var", "x", "dist", "distance", "cutoff_dist", "cutoff",
}
_B6E6_CANONICAL_OUTCOME_NAMES = (
    "outcome", "y", "ridership_k", "target", "response", "measurement", "value", "metric", "score", "rate",
)


def _select_b6e6_outcome_column(
    fieldnames: Sequence[str],
    rows: Sequence[Dict[str, Any]],
) -> Tuple[Optional[str], List[str]]:
    """Select the primary FINITE NUMERIC outcome column from a B6/E6 `analysis_table.csv`
    (closes Pass v8 H6 bypass + BOTH false positives: filters out string columns like `region`
    so `float()` never crashes, AND prefers canonical outcome names like `outcome` over leading
    covariates like `population`!)."""
    numeric_cols: List[str] = []
    for c in fieldnames:
        cl = c.strip().lower()
        if cl in _B6E6_EXCLUDED_OUTCOME_COLS or cl.endswith("_id"):
            continue
        if not rows:
            continue
        ok_num = True
        for r in rows:
            try:
                v = float(r.get(c, ""))
                if not math.isfinite(v):
                    ok_num = False
                    break
            except (TypeError, ValueError):
                ok_num = False
                break
        if ok_num:
            numeric_cols.append(c)
    if not numeric_cols:
        return None, []
    lower_map = {c.strip().lower(): c for c in numeric_cols}
    for pref in _B6E6_CANONICAL_OUTCOME_NAMES:
        if pref in lower_map:
            return lower_map[pref], numeric_cols
    for c in numeric_cols:
        cl = c.strip().lower()
        if any(tok in cl for tok in ("outcome", "ridership", "response", "target", "measurement")):
            return c, numeric_cols
    # Covariates typically precede the outcome column; prefer the last numeric measurement column
    return numeric_cols[-1], numeric_cols


def _validate_engineering_doc_file(path: Path, kind_key: str) -> Tuple[bool, Dict[str, Any]]:
    """Structurally validate Engineering BOM/firmware manifest, FMEA/fault tree, and calibration
    certificate files (closes Pass v8 C6: rejects 1-byte stub files like `'x'`!)."""
    try:
        txt = path.read_text(encoding="utf-8", errors="ignore").strip()
    except Exception as exc:
        return False, {"ok": False, "error": f"Failed reading {kind_key}: {exc}"}
    if len(txt) < 40:
        return False, {"ok": False, "error": f"{kind_key} too short ({len(txt)} bytes < 40); stub file rejected"}
    low = txt.lower()
    if kind_key == "bom_and_firmware_manifest_path":
        kws = ("part", "component", "firmware", "version", "sha256", "revision", "serial", "bom", "hardware", "model", "item")
    elif kind_key == "fmea_or_fault_tree_path":
        kws = ("failure", "mode", "effect", "severity", "mitigation", "hazard", "risk", "cause", "fault", "rpn", "fmea", "likelihood", "probability")
    else:
        kws = ("calibrat", "instrument", "sensor", "standard", "uncertainty", "traceab", "nist", "iso", "serial", "date", "certificate", "accuracy")

    if txt.startswith(("{", "[")):
        try:
            obj = json.loads(txt)
            kw_hits = sum(1 for kw in kws if kw in low)
            if isinstance(obj, dict) and kw_hits >= 2:
                has_rich_nested = any(
                    (isinstance(v, list) and len(v) >= 1 and isinstance(v[0], dict) and len(v[0]) >= 2)
                    or (isinstance(v, dict) and len(v) >= 2)
                    for v in obj.values()
                )
                if len(obj) >= 2 or has_rich_nested:
                    return True, {"ok": True, "format": "json", "n_keys": len(obj)}
            if isinstance(obj, list) and len(obj) >= 1 and isinstance(obj[0], dict) and len(obj[0]) >= 2 and kw_hits >= 2:
                return True, {"ok": True, "format": "json_list", "n_items": len(obj)}
            return False, {"ok": False, "error": f"{kind_key} JSON lacks required domain structure/fields"}
        except Exception as exc:
            return False, {"ok": False, "error": f"{kind_key} malformed JSON: {exc}"}

    nonempty_lines = [ln.strip() for ln in txt.splitlines() if ln.strip()]
    structured_kv_or_table = sum(1 for ln in nonempty_lines if (":" in ln or "," in ln or "|" in ln or "=" in ln))
    if len(txt) >= 100 and len(nonempty_lines) >= 4 and sum(1 for kw in kws if kw in low) >= 3 and structured_kv_or_table >= 3:
        return True, {"ok": True, "format": "structured_text", "n_lines": len(nonempty_lines)}
    return False, {
        "ok": False,
        "error": f"{kind_key} must be a structured JSON or multi-field (>=4 lines, >=100 bytes) technical document containing domain fields (not a stub)",
    }


def _csv_rows_to_bytes_generic(fieldnames: Sequence[str], rows: Sequence[Dict[str, Any]]) -> bytes:
    import io as _io_g
    buf = _io_g.StringIO()
    w = csv.DictWriter(buf, fieldnames=fieldnames, lineterminator="\n")
    w.writeheader()
    for rr in rows:
        w.writerow(rr)
    return buf.getvalue().encode("utf-8")


# ---------------------------------------------------------------------------
# General Econometrics & Graph-Theoretic Causal Identification Extensions (v2)
# ---------------------------------------------------------------------------

def resolve_causal_columns(
    fieldnames: Sequence[str],
    column_mapping: Optional[Dict[str, Any]] = None,
) -> Dict[str, str]:
    """Resolve declarative `column_mapping` (flat or nested inside a DAG JSON object) with clean fallback."""
    avail = {str(c).strip(): str(c) for c in fieldnames}
    low_map = {str(c).strip().lower(): str(c) for c in fieldnames}
    raw_cm = dict(column_mapping or {})
    nested_cm = raw_cm.get("column_mapping") if isinstance(raw_cm.get("column_mapping"), dict) else {}
    # Case-insensitive map from DAG node aliases -> physical CSV columns (from nested `column_mapping`)
    alias_to_col: Dict[str, str] = {}
    for k_al, v_al in nested_cm.items():
        if isinstance(v_al, str) and v_al.strip():
            alias_to_col[str(k_al).strip().lower()] = v_al.strip()

    def _resolve_col(req_raw: str) -> str:
        req = str(req_raw).strip()
        if not req:
            return ""
        # Follow up to 2 hops through nested `column_mapping` (e.g. `outcome: "Y"` + `column_mapping: {"Y": "wage"}`)
        seen_r: Set[str] = set()
        cur = req
        for _ in range(3):
            if cur in avail:
                return avail[cur]
            if cur.lower() in low_map:
                return low_map[cur.lower()]
            nxt = alias_to_col.get(cur.lower())
            if not nxt or nxt.lower() in seen_r:
                break
            seen_r.add(cur.lower())
            cur = nxt
        return ""

    def _pick(keys: Sequence[str], defaults: Sequence[str]) -> str:
        # Check nested `column_mapping` first, then top-level DAG keys (supports both `*_col` and short DAG keys)
        for src_d in (nested_cm, raw_cm):
            for k in keys:
                val = src_d.get(k)
                if isinstance(val, str) and val.strip():
                    hit = _resolve_col(val)
                    if hit:
                        return hit
        for d in defaults:
            if d in low_map:
                return low_map[d]
        return ""

    return {
        "outcome": _pick(("outcome_col", "outcome", "y", "response"), ("outcome", "y", "value", "response", "score")),
        "treatment": _pick(("treatment_col", "treatment", "treated", "endogenous", "d"), ("treated", "treatment", "treat", "d", "exposure")),
        "post": _pick(("post_col", "post", "after"), ("post", "after", "period_post")),
        "unit": _pick(("unit_col", "unit", "unit_id", "cluster", "entity"), ("unit_id", "unit", "id", "cluster_id", "entity", "state", "firm")),
        "time": _pick(("time_col", "time", "period", "year", "t"), ("time", "period", "year", "t", "date")),
        "cohort": _pick(("cohort_col", "cohort", "first_treat", "treat_time", "g"), ("cohort", "first_treat", "treat_time", "g")),
        "weight": _pick(("weight_col", "weight", "weights", "w"), ("weight", "weights", "w", "pop_weight", "sample_weight", "survey_weight")),
        "instrument": _pick(("instrument_col", "instrument", "z", "iv"), ("instrument", "z", "iv")),
    }


def compute_staggered_did_att(
    rows: Sequence[Dict[str, Any]],
    *,
    unit_col: str,
    time_col: str,
    cohort_col: str,
    outcome_col: str,
    weight_col: str = "",
) -> Dict[str, Any]:
    """Callaway-Sant'Anna style cohort-time ATT(g, t) estimator avoiding TWFE negative weighting.

    Units with `cohort <= 0` or empty/NA cohort are treated as never-treated controls.
    Supports optional sampling weights and binary or continuous outcomes.
    """
    from collections import defaultdict

    # Map (unit, time) -> (outcome, weight, cohort)
    unit_cohort: Dict[str, int] = {}
    unit_time_val: Dict[Tuple[str, int], Tuple[float, float]] = {}
    times_set: set[int] = set()
    cohorts_set: set[int] = set()

    for r in rows:
        u = str(r.get(unit_col, "")).strip()
        if not u:
            continue
        t_raw = r.get(time_col)
        y_raw = r.get(outcome_col)
        if t_raw is None or y_raw is None or str(y_raw).strip().upper() in ("", "NA", "NAN", "NULL"):
            continue
        def _parse_period_int(raw_v: Any) -> int:
            s_v = str(raw_v or "").strip()
            try:
                f_v = float(s_v)
                if not math.isfinite(f_v):
                    raise ValueError(f"Non-finite period {raw_v!r}")
                return int(f_v)
            except (TypeError, ValueError):
                from datetime import datetime as _dt_sd
                for fmt_sd in ("%Y-%m-%d", "%Y/%m/%d", "%Y-%m"):
                    try:
                        return _dt_sd.strptime(s_v, fmt_sd).toordinal()
                    except ValueError:
                        continue
                raise ValueError(f"Unparseable staggered DiD period value {raw_v!r}")

        try:
            t = _parse_period_int(t_raw)
            y = float(y_raw)
        except (TypeError, ValueError) as exc_sd:
            return {"ok": False, "error": f"Invalid staggered DiD row for unit {u!r}: {exc_sd}"}
        if not math.isfinite(y):
            return {"ok": False, "error": f"Non-finite outcome value for unit {u!r} at time {t}"}
        try:
            w = float(r.get(weight_col)) if (weight_col and r.get(weight_col) not in (None, "")) else 1.0
            if not math.isfinite(w) or w < 0:
                return {"ok": False, "error": f"Invalid weight {w!r} for unit {u!r}"}
            c_raw = str(r.get(cohort_col, "")).strip()
            g = _parse_period_int(c_raw) if (c_raw and c_raw.upper() not in ("NA", "NAN", "NONE", "NEVER", "0")) else 0
        except (TypeError, ValueError) as exc_sd2:
            return {"ok": False, "error": f"Invalid staggered DiD cohort/weight for unit {u!r}: {exc_sd2}"}
        if u in unit_cohort and unit_cohort[u] != g:
            return {
                "ok": False,
                "error": f"Staggered DiD unit {u!r} has time-varying cohort assignment ({unit_cohort[u]} vs {g}); cohort must be unit-invariant",
            }
        unit_cohort[u] = g
        unit_time_val[(u, t)] = (y, max(1e-12, w))
        times_set.add(t)
        if g > 0:
            cohorts_set.add(g)

    sorted_times = sorted(times_set)
    never_treated = [u for u, g in unit_cohort.items() if g <= 0]
    if not never_treated or not cohorts_set:
        return {"ok": False, "error": "Staggered DiD requires both >=1 treated cohort and >=1 never-treated control unit"}

    att_gt: List[Dict[str, Any]] = []
    pre_placebos: List[Dict[str, Any]] = []
    max_pre_placebo_t = 0.0
    max_pre_cum_drift = 0.0
    has_small_n_pre_cell = False
    weighted_sum = 0.0
    total_w = 0.0

    for g in sorted(cohorts_set):
        pre_times = [t for t in sorted_times if t < g]
        if not pre_times:
            continue
        t_base = pre_times[-1]
        g_units = [u for u, cg in unit_cohort.items() if cg == g]
        # Pre-treatment parallel-trends placebo check across adjacent pairs PLUS cumulative span `(pre_times[0], pre_times[-1])`
        pre_pairs_to_check = [(pre_times[idx_pt], pre_times[idx_pt + 1]) for idx_pt in range(len(pre_times) - 1)]
        if len(pre_times) >= 3:
            pre_pairs_to_check.append((pre_times[0], pre_times[-1]))
        for t_p0, t_p1 in pre_pairs_to_check:
            tp_dw = [
                (unit_time_val[(u, t_p1)][0] - unit_time_val[(u, t_p0)][0], unit_time_val[(u, t_p1)][1])
                for u in g_units if (u, t_p0) in unit_time_val and (u, t_p1) in unit_time_val
            ]
            cp_dw = [
                (unit_time_val[(u, t_p1)][0] - unit_time_val[(u, t_p0)][0], unit_time_val[(u, t_p1)][1])
                for u in never_treated if (u, t_p0) in unit_time_val and (u, t_p1) in unit_time_val
            ]
            if tp_dw and cp_dw:
                wtp_sum = sum(w for _, w in tp_dw)
                wcp_sum = sum(w for _, w in cp_dw)
                mp_t = (sum(d * w for d, w in tp_dw) / wtp_sum) if wtp_sum > 0 else (sum(d for d, _ in tp_dw) / len(tp_dw))
                mp_c = (sum(d * w for d, w in cp_dw) / wcp_sum) if wcp_sum > 0 else (sum(d for d, _ in cp_dw) / len(cp_dw))
                placebo_diff = mp_t - mp_c
                if len(tp_dw) >= 2 and len(cp_dw) >= 2 and wtp_sum > 0 and wcp_sum > 0:
                    # Effective sample size Kish n_eff = (sum w)^2 / sum(w^2) for weighted Welch SE
                    neff_t = (wtp_sum ** 2) / max(1e-12, sum(w * w for _, w in tp_dw))
                    neff_c = (wcp_sum ** 2) / max(1e-12, sum(w * w for _, w in cp_dw))
                    vp_t = sum(w * ((x - mp_t) ** 2) for x, w in tp_dw) / max(1e-9, wtp_sum * max(0.5, (neff_t - 1.0) / max(1.0, neff_t)))
                    vp_c = sum(w * ((x - mp_c) ** 2) for x, w in cp_dw) / max(1e-9, wcp_sum * max(0.5, (neff_c - 1.0) / max(1.0, neff_c)))
                    se_p = math.sqrt(max(1e-9, vp_t / max(1.0, neff_t) + vp_c / max(1.0, neff_c)))
                    t_stat_p = abs(placebo_diff) / se_p
                else:
                    t_stat_p = 0.0
                    has_small_n_pre_cell = True
                max_pre_placebo_t = max(max_pre_placebo_t, t_stat_p)
                if t_p0 == pre_times[0] and t_p1 == pre_times[-1]:
                    max_pre_cum_drift = max(max_pre_cum_drift, abs(placebo_diff))
                pre_placebos.append({"cohort": g, "t_from": t_p0, "t_to": t_p1, "placebo_diff": round(placebo_diff, 8), "welch_t": round(t_stat_p, 4)})
        for t in [tt for tt in sorted_times if tt >= g]:
            # Treated cohort diff (t vs t_base)
            t_diffs: List[Tuple[float, float]] = []
            for u in g_units:
                if (u, t) in unit_time_val and (u, t_base) in unit_time_val:
                    yt, wt = unit_time_val[(u, t)]
                    y0, _ = unit_time_val[(u, t_base)]
                    t_diffs.append((yt - y0, wt))
            # Never-treated control diff (t vs t_base)
            c_diffs: List[Tuple[float, float]] = []
            for u in never_treated:
                if (u, t) in unit_time_val and (u, t_base) in unit_time_val:
                    yt, wt = unit_time_val[(u, t)]
                    y0, _ = unit_time_val[(u, t_base)]
                    c_diffs.append((yt - y0, wt))
            if not t_diffs or not c_diffs:
                continue
            w_t = sum(w for _, w in t_diffs)
            w_c = sum(w for _, w in c_diffs)
            mean_t = sum(d * w for d, w in t_diffs) / w_t
            mean_c = sum(d * w for d, w in c_diffs) / w_c
            est = mean_t - mean_c
            att_gt.append({"cohort": g, "time": t, "base_time": t_base, "n_treated": len(t_diffs), "n_control": len(c_diffs), "att": round(est, 8)})
            weighted_sum += est * w_t
            total_w += w_t

    if not att_gt or total_w <= 0:
        return {"ok": False, "error": "No valid (cohort, post-period) cells with pre-period baseline"}
    overall_cs_att = weighted_sum / total_w
    if max_pre_placebo_t >= 4.5 or (
        abs(overall_cs_att) > 1e-6
        and max_pre_cum_drift > 0.8 * abs(overall_cs_att)
        and (max_pre_placebo_t >= 2.5 or has_small_n_pre_cell)
    ):
        return {
            "ok": False,
            "error": (
                f"Staggered DiD failed pre-treatment parallel-trends placebo check "
                f"(max pre-period Welch |t|={max_pre_placebo_t:.2f}, cumulative drift={max_pre_cum_drift:.4f})"
            ),
            "pre_trend_placebos": pre_placebos,
        }
    return {
        "ok": True,
        "estimator": "callaway_santanna_cohort_time_att",
        "overall_att": round(overall_cs_att, 8),
        "n_cells": len(att_gt),
        "cohort_time_atts": att_gt,
        "pre_trend_placebos": pre_placebos,
        "max_pre_placebo_t": round(max_pre_placebo_t, 4),
    }


def verify_causal_dag_specification(
    dag_spec: Dict[str, Any],
    *,
    design: str,
    treatment: str,
    outcome: str,
    instrument: str = "",
    adjustment_set: Sequence[str] = (),
    mediators: Sequence[str] = (),
) -> Dict[str, Any]:
    """Run exact graph-theoretic Pearl identification checks (`scm_dag.py`) on a declared causal DAG."""
    from engines._empirical.scm_dag import (
        CausalDAG,
        satisfies_backdoor_criterion,
        satisfies_frontdoor_criterion,
        verify_iv_validity,
    )

    dag = CausalDAG.from_dict(dag_spec)
    d = str(design or "").strip().upper()
    if d == "IV":
        return verify_iv_validity(dag, instrument, treatment, outcome, conditioned=adjustment_set)
    if d == "FRONTDOOR":
        return satisfies_frontdoor_criterion(dag, treatment, outcome, mediators)
    return satisfies_backdoor_criterion(dag, treatment, outcome, adjustment_set)


