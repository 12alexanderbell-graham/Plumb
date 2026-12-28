"""Biology cohort provenance and statistical replication verifier.

Verifies preregistration commitments, runs independent donor-level cohort checks via
`biology_stats.py`, and executes HMAC-seeded permutation challenges on author scripts.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)

from .biology_stats import (
    _adjust_pvalues,
    _check_multiplicity_floor,
    _sbx_analyze_bio_raw_csv,
    _script_consumes_challenge_seed,
    check_missingness_imbalance,
    create_signed_commitment_receipt,
    general_effect_sizes,
    multi_arm_anova_permutation,
    survival_logrank_test,
    verify_commitment_receipt,
)

def verify_biology_artifact(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    harness_nonce: bytes = b"openclose-plumb-bio-challenge-v2",
    trusted_tsa_public_keys: Optional[Dict[str, bytes]] = None,
    commitment_receipts: Sequence[Dict[str, Any]] = (),
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
    prefer_oci: bool = True,
) -> Dict[str, Any]:
    """Verify Biology artifact directly against raw CSV + K=5 challenge seeds + Ed25519-signed TSA commitments."""
    di = artifact["domain_input"]
    cfg = SandboxConfig(cpu_limit_sec=25, wall_timeout_sec=90, memory_limit_mb=512, prefer_oci=prefer_oci)

    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=exc.message)
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="bio-hierarchy-stats-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        err_codes: List[str] = []
        checks: Dict[str, Any] = {"study_design": di["study_design"]}
        last_sbx: Optional[SandboxResult] = None

        # 1. Ethics, structural bio metrics, & modality separation (Pass v10 B1 + v11 + v12 M1 + v13 V13-14:
        # strip IRB/IACUC/ethics/protocol prefixes, reject all waiver/exempt/pending/TBD/draft/wip/void/fake/test/all-zero
        # placeholders including digit-suffixed variants like `IRB-FAKE123`/`IRB-TBD1`/`IRB-EXEMPTION-01`, while NOT
        # falsely rejecting legitimate regional/cohort IDs like `STUDY-NA-2026`!)
        eth = di["ethics_and_access"]
        irb_str = (eth.get("irb_or_iacuc_approval_id") or "").strip()
        irb_alnum = re.sub(r"[^A-Za-z0-9]", "", irb_str)
        # Pass v25 + Pass v26 S7-Split CamelCase (`PendingReview` -> `Pending Review`, `SelfExempt` -> `Self Exempt`)
        # BEFORE lowercasing AND collapse dotted single-letter initialisms (`T.B.D.`, `W.I.P.`, `N.A.`) so CamelCase and
        # dotted placeholders are caught while real-world IDs (`IRB-2026-0412`, `PRO00012345`, `STUDY-NA-2026`) stay clean!
        irb_cc = re.sub(r"([a-z])([A-Z])", r"\1 \2", irb_str)
        irb_cc = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1 \2", irb_cc)
        irb_de_dot = re.sub(
            r"(?<![a-z0-9])(?:(?:[a-z]\.){2,}[a-z]?|n\.a\.?)(?![a-z0-9])",
            lambda m: m.group(0).replace(".", ""),
            irb_cc.lower(),
        )
        irb_norm = re.sub(r"[\s_\-./#]+", " ", irb_de_dot).strip()
        irb_body = re.sub(
            r"^(?:(?:irb|iacuc|ethics|ethical|protocol|approval|committee|board|review|id|no|num|number)\s+)+",
            "",
            irb_norm,
        ).strip()
        irb_body_alnum = re.sub(r"[^a-z0-9]", "", irb_body)
        irb_placeholder = (
            not irb_str
            or len(irb_alnum) < 3
            or len(set(irb_alnum.lower())) <= 1
            or bool(re.fullmatch(r"0+", irb_alnum))
            or not irb_body_alnum
            or len(irb_body_alnum) < 3
            or len(set(irb_body_alnum)) <= 1
            or bool(re.fullmatch(r"0+", irb_body_alnum))
            or irb_body in ("na", "n a", "n/a", "n.a", "n.a.")
            or bool(re.match(r"^n\s*a(?:\s+\d+)*$", irb_body))
            or bool(re.search(r"(?<![a-z0-9])n\s*[/.]\s*a\.?(?![a-z0-9])", irb_str.lower()))
            or bool(re.search(r"\b(?:t\s+b\s+[dac]|w\s+i\s+p)\b", irb_norm))
            or bool(
                re.search(
                    r"\b(?:none|null|nil|tbd|tba|tbc|pending|unknown|todo|placeholder|"
                    r"defer(?:red)?|forthcoming|awaiting|unreviewed|submitted|resubmitted|unsubmitted|"
                    r"unobtained|postponed|provisional|tentative|"
                    r"anticipated|expected|planned|blank|empty|temp(?:orary)?|mock|"
                    r"exempt(?:ion|ed)?|waiv(?:ed|er)|unverified|unapproved|test(?:ing)?|dummy|fake|sample|example|"
                    r"draft|wip|void|invalid|missing|omit(?:ted)?|bypass|x{3,}|"
                    r"unassigned|applied|redacted|requested|needed|required|unsent|unfiled|unissued|"
                    r"ungranted|incomplete|expired|revoked|suspended|withdrawn|rejected|denied|refused|"
                    r"lapsed|unconfirmed|masked|hidden|suppressed|notapplicable|"
                    r"pendingreview|notrequired|selfexempt|waiverpending|underreview|inprogress|"
                    r"notneeded|notapproved|awaitingreview|awaitingapproval|tofollow|comingsoon|"
                    r"onhold|selfcertified|selfapproved|"
                    r"dev|devel|development|sandbox|staging|local|localhost|debug|qa|uat|scratch|"
                    r"proto(?:type)?|autogen|synthetic|synth|boilerplate|default|stub|demo|testbed|"
                    r"playground|nonprod|preprod|devsandbox)\d*\b",
                    irb_norm,
                )
            )
            or bool(
                re.search(
                    r"\b(?:no\s+(?:irb|iacuc|approval|ethics|protocol)|"
                    r"on\s+hold|in\s+(?:prep(?:aration)?|review|progress|evaluation|submission)|"
                    r"under\s+(?:review|prep(?:aration)?|consideration|evaluation)|"
                    r"to\s+(?:follow|be\s+(?:assigned|determined|announced|confirmed|issued|filed|submitted|approved|obtained))|"
                    r"being\s+(?:prepared|reviewed|processed)|"
                    r"awaiting\s+(?:review|approval|irb|iacuc|submission)|"
                    r"coming\s+soon|"
                    r"self\s+(?:certif\w*|approv\w*|exempt\w*|attest\w*|sign\w*|review\w*|clear\w*)|"
                    r"author\s+(?:certif\w*|approv\w*|exempt\w*|waiv\w*)|"
                    r"internal\s+(?:only|exempt\w*|waiv\w*|self)|"
                    r"not\s+(?:yet\s+)?(?:applicable|required|needed|available|provided|approved|submitted|issued|reviewed|obtained|finalized)|"
                    r"non\s+applicable)\b",
                    irb_norm,
                )
            )
        )
        # Permit formal federal 45 CFR 46.104 institutional IRB-determined exempt protocol IDs carrying
        # a 4-digit determination year + >=3-digit serial (e.g. `IRB-EXEMPT-2026-0412`), while rejecting
        # generic/unnumbered `"exempt"`, `"IRB-EXEMPT-01"`, `"IRB-EXEMPTION-01"`, `"IRB-SelfExempt-2026"`.
        is_valid_institutional_exempt_id = bool(
            re.fullmatch(
                r"(?:IRB|HRPO|FWA)[-_ ]EXEMPT[-_ ](?:19|20)\d{2}[-_ ](?!0+\b)\d{3,}[A-Za-z0-9\-]*",
                irb_str.strip(),
                re.IGNORECASE,
            )
        )
        if is_valid_institutional_exempt_id:
            irb_placeholder = False
        if eth["human_or_animal_subjects"] and irb_placeholder:
            err_codes.append(ERR_MISSING_ETHICS_APPROVAL)
            checks["ethics_gate"] = "Fail-closed reject before executing untrusted analysis script on unapproved human/animal subjects dataset"
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="bio-hierarchy-stats-verifier", engine_version="2.1.0",
                engine_binary_sha256=ENGINE_SHA,
                sandbox_result=make_static_reject_sandbox_result(cfg, reason="ERR_MISSING_ETHICS_APPROVAL"),
                status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[ERR_MISSING_ETHICS_APPROVAL],
                machine_checks=checks, verifier_challenge_seeds=[],
            )
        if di["study_design"] == "COMPUTATIONAL_STRUCTURAL_PREDICTION" and "EMPIRICAL_OBSERVATION" in artifact["epistemic_classes"]:
            err_codes.append(ERR_MODALITY_CONFLATION)
        if di["study_design"] == "EXPERIMENTAL_STRUCTURAL_BIO":
            sbm = di.get("structural_bio_metrics_path")
            if not sbm or not (staged / sbm).exists() or (staged / sbm).stat().st_size == 0:
                err_codes.append(ERR_MODALITY_CONFLATION)

        # 2. Require manifested raw CSV dataset & independently compute donor pseudobulk + K-seed truth!
        hier = di["experimental_hierarchy"]
        stat = di["statistical_spec"]
        prereg = di["preregistration_spec"]
        ds_rel = hier.get("dataset_path")
        manifest_paths = {f["path"] for f in artifact["artifact_manifest"]["files"]}

        challenge_seeds: List[int] = []
        if stat["stochastic_pipeline"]:
            challenge_seeds = derive_challenge_seeds(harness_nonce, artifact["artifact_manifest"]["content_sha256"], count=5)
            run_seeds = challenge_seeds
        else:
            run_seeds = [0]

        raw_truth: Optional[Dict[str, Any]] = None
        if not ds_rel or ds_rel not in manifest_paths or not (staged / ds_rel).exists():
            err_codes.append(ERR_PSEUDOREPLICATION)
            checks["dataset_error"] = "Experimental hierarchy MUST include manifested raw CSV `dataset_path` for verifier-side pseudobulk audit"
        else:
            sbx_csv, raw_truth = _run_internal_sandboxed(
                "_sbx_analyze_bio_raw_csv",
                {
                    "dataset_path": str((staged / ds_rel).resolve()),
                    "independent_unit_level": hier["independent_unit_level"],
                    "multiple_testing_method": stat["multiple_testing_method"],
                    "batch_variables": list(hier.get("batch_variables") or []),
                    "seeds": run_seeds,
                    "allow_missing_endpoints": bool(stat.get("allow_missing_endpoints", di.get("allow_missing_endpoints", False))),
                    "study_design": str(stat.get("study_design") or di.get("study_design") or "TWO_ARM"),
                },
                cwd=staged,
                cfg=cfg,
            )
            last_sbx = sbx_csv
            if sbx_csv.escape_violations_detected:
                err_codes.append(ERR_SANDBOX_VIOLATION)
            elif not raw_truth or not raw_truth.get("ok"):
                err_codes.append(ERR_PSEUDOREPLICATION)
                checks["raw_csv_error"] = (raw_truth or {}).get("error", sbx_csv.stderr[-250:])
                raw_truth = None
            else:
                checks["verifier_raw_csv_audit"] = {
                    "n_raw_rows": raw_truth["n_raw_rows"],
                    "n_independent_units": raw_truth["n_independent_units"],
                    "group_counts": raw_truth["group_counts"],
                    "n_endpoints": raw_truth["n_endpoints"],
                    "endpoint_columns": raw_truth["endpoint_columns"],
                    "donor_pseudobulk_effects": raw_truth["donor_pseudobulk_effects"],
                    "batch_confounded_from_raw_csv": raw_truth["batch_confounded_from_raw_csv"],
                    "verifier_min_adjusted_p_per_seed": [x["min_adjusted_p"] for x in raw_truth["per_seed"]],
                }
                if raw_truth["batch_confounded_from_raw_csv"]:
                    err_codes.append(ERR_DATA_LEAKAGE)
                # L-02: Fail closed when any independent unit appears in multiple experimental groups!
                if raw_truth.get("inconsistent_units"):
                    err_codes.append(ERR_DATA_LEAKAGE)
                    checks["inconsistent_units_error"] = (
                        f"Independent units assigned to multiple arms in raw CSV: {raw_truth['inconsistent_units']}"
                    )

        # 3. Data-leakage audit (cross-checked against actual CSV independent unit IDs!)
        leak = di.get("leakage_audit_spec")
        if leak is not None:
            sm_p = (staged / leak["split_manifest_path"]).resolve()
            if not sm_p.exists():
                err_codes.append(ERR_DATA_LEAKAGE)
            else:
                sm: Optional[Dict[str, Any]] = None
                try:
                    parsed_sm = json.loads(sm_p.read_text(encoding="utf-8"))
                    if not isinstance(parsed_sm, dict):
                        raise ValueError("split_manifest JSON must be an object")
                    sm = parsed_sm
                except (json.JSONDecodeError, UnicodeDecodeError, ValueError, TypeError, OSError) as exc:
                    err_codes.append(ERR_DATA_LEAKAGE)
                    checks["leakage_audit_error"] = f"Malformed split_manifest JSON: {exc}"
                if sm is not None:
                    train_units = set(sm.get("train_units", []))
                    val_units = set(sm.get("val_units", []))
                    test_units = set(sm.get("test_units", []))
                    overlap_tv = train_units & val_units
                    overlap_tt = train_units & test_units
                    overlap_vt = val_units & test_units
                    pre_split_norm = bool(sm.get("normalization_fit_before_split", False))
                    batch_confounded = bool(sm.get("batch_perfectly_confounded_with_label", False))
                    unknown_split_units: List[str] = []
                    empty_split = (len(train_units) == 0) or (len(val_units | test_units) == 0)
                    undercovered_split = False
                    temporal_order_violation = False
                    # Pass v16 S7-N2 + Pass v17 + Pass v18 S7-Cross-check `split_manifest.json` against REAL
                    # CSV IDs across ALL `split_unit` modes AND strictly enforce chronological ordering
                    # (`max(train) < min(test)` and `max(train) < min(val) < min(test)`) on `TEMPORAL_CUTOFF`!
                    if raw_truth is not None:
                        su_mode = str(leak.get("split_unit") or "").upper()
                        all_split = train_units | val_units | test_units
                        if su_mode == "TEMPORAL_CUTOFF":
                            time_map = raw_truth.get("time_values_by_col") or {}
                            if not time_map:
                                unknown_split_units = sorted(all_split)
                                undercovered_split = True
                            else:
                                # Match against any genuine temporal column in the raw CSV
                                best_real: Optional[Set[str]] = None
                                for t_vals in time_map.values():
                                    t_set = set(t_vals)
                                    if all_split and all_split.issubset(t_set):
                                        best_real = t_set
                                        break
                                if best_real is None:
                                    best_real = set(next(iter(time_map.values())))
                                unknown_split_units = sorted(all_split - best_real)
                                covered = len(all_split & best_real)
                                if covered < max(2, int(math.ceil(0.95 * len(best_real)))):
                                    undercovered_split = True
                                # Strict chronological ordering check (`max(train) < min(val/test)`, no reversed/interleaved dates!)
                                from datetime import datetime as _dt_t

                                def _parse_temp_ord(raw_t: str) -> Optional[Tuple[int, float]]:
                                    s_t = str(raw_t).strip()
                                    for fmt_dt in ("%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S", "%Y-%m-%d", "%Y/%m/%d", "%Y-%m", "%Y/%m"):
                                        try:
                                            return (0, _dt_t.strptime(s_t, fmt_dt).timestamp())
                                        except ValueError:
                                            pass
                                    try:
                                        fv = float(s_t)
                                        if math.isfinite(fv):
                                            return (1, fv)
                                    except ValueError:
                                        pass
                                    m_pref = re.fullmatch(r"(?:t|w|d|m|q|day|week|month|visit|period|year|step|wave)[_\-\s]?(\d+(?:\.\d+)?)", s_t, re.IGNORECASE)
                                    if m_pref:
                                        return (2, float(m_pref.group(1)))
                                    return None

                                tr_ords = [_parse_temp_ord(x) for x in train_units]
                                va_ords = [_parse_temp_ord(x) for x in val_units]
                                te_ords = [_parse_temp_ord(x) for x in test_units]
                                all_ords = tr_ords + va_ords + te_ords
                                if not all_ords or any(o is None for o in all_ords) or len({o[0] for o in all_ords if o is not None}) != 1:
                                    temporal_order_violation = True
                                else:
                                    tr_v = [o[1] for o in tr_ords if o is not None]
                                    va_v = [o[1] for o in va_ords if o is not None]
                                    te_v = [o[1] for o in te_ords if o is not None]
                                    if te_v and max(tr_v) >= min(te_v):
                                        temporal_order_violation = True
                                    if va_v and max(tr_v) >= min(va_v):
                                        temporal_order_violation = True
                                    if va_v and te_v and max(va_v) >= min(te_v):
                                        temporal_order_violation = True
                        elif su_mode in ("BATCH", "SITE", "COHORT", "STUDY_SITE", "PLATE", "CENTER"):
                            b_map = raw_truth.get("batch_values_by_col") or {}
                            real_ids_cand: Optional[Set[str]] = None
                            for b_vals in b_map.values():
                                b_set = set(b_vals)
                                if all_split and all_split.issubset(b_set):
                                    real_ids_cand = b_set
                                    break
                            if real_ids_cand is None and b_map:
                                real_ids_cand = set(next(iter(b_map.values())))
                            if real_ids_cand is None:
                                real_ids_cand = set(raw_truth["unit_ids"])
                            unknown_split_units = sorted(all_split - real_ids_cand)
                            covered = len(all_split & real_ids_cand)
                            if covered < max(2, int(math.ceil(0.95 * len(real_ids_cand)))):
                                undercovered_split = True
                        else:
                            real_ids = set(raw_truth["unit_ids"])
                            unknown_split_units = sorted(all_split - real_ids)
                            covered = len(all_split & real_ids)
                            if covered < max(2, int(math.ceil(0.95 * len(real_ids)))):
                                undercovered_split = True
                    checks["leakage_audit"] = {
                        "split_unit": leak["split_unit"],
                        "train_test_overlap": sorted(overlap_tt),
                        "train_val_overlap": sorted(overlap_tv),
                        "val_test_overlap": sorted(overlap_vt),
                        "empty_split_manifest": empty_split,
                        "undercovered_split_manifest": undercovered_split,
                        "temporal_order_violation": temporal_order_violation,
                        "unknown_split_units_not_in_csv": unknown_split_units,
                        "normalization_fit_before_split": pre_split_norm,
                        "batch_perfectly_confounded_with_label": batch_confounded,
                    }
                    if (
                        overlap_tv or overlap_tt or overlap_vt or pre_split_norm or batch_confounded
                        or unknown_split_units or empty_split or undercovered_split or temporal_order_violation
                    ):
                        err_codes.append(ERR_DATA_LEAKAGE)

        # 4. Execute biological analysis script inside OCI/Seatbelt & cross-check against verifier truth!
        script_rel = hier["analysis_script_path"]
        script_p = (staged / script_rel).resolve()
        script_src = script_p.read_text(encoding="utf-8")

        if stat["stochastic_pipeline"] and not _script_consumes_challenge_seed(script_src):
            err_codes.append(ERR_SEED_INSTABILITY)
            checks["seed_wiring_error"] = "Stochastic analysis script does not consume --seed / OPENCLOSE_CHALLENGE_SEED"

        seed_outputs: List[Dict[str, Any]] = []
        use_oci = prefer_oci and oci_runtime_status(cfg.oci_image)[0]
        ds_arg = (f"/work/{ds_rel}" if use_oci else str((staged / ds_rel).resolve())) if ds_rel else ""

        def _run_bio_seed(s_val: int) -> SandboxResult:
            cli_args = ["--seed", str(s_val)]
            env_map = {"OPENCLOSE_CHALLENGE_SEED": str(s_val)}
            if ds_rel:
                cli_args.extend(["--dataset", ds_arg])
                env_map["OPENCLOSE_DATASET_PATH"] = ds_arg
            return _run_untrusted_python(
                script_rel,
                cli_args,
                staged=staged,
                cfg=cfg,
                extra_env=env_map,
                use_oci=prefer_oci,
            )

        seed_sbxs: List[SandboxResult] = []
        if run_seeds:
            if len(run_seeds) == 1:
                seed_sbxs.append(_run_bio_seed(run_seeds[0]))
            else:
                _seed_specs = []
                for _sv in run_seeds:
                    _c_a = ["--seed", str(_sv)]
                    _e_m = {"OPENCLOSE_CHALLENGE_SEED": str(_sv)}
                    if ds_rel:
                        _c_a.extend(["--dataset", ds_arg])
                        _e_m["OPENCLOSE_DATASET_PATH"] = ds_arg
                    _seed_specs.append((script_rel, _c_a, _e_m))
                seed_sbxs.extend(
                    _run_scripts_batch(
                        staged=staged, script_specs=_seed_specs, cfg=cfg, use_oci=prefer_oci, max_workers=2,
                    )
                )
        for sbx in seed_sbxs:
            last_sbx = sbx
            if sbx.escape_violations_detected:
                err_codes.append(ERR_SANDBOX_VIOLATION)
                break
            if sbx.exit_code != 0:
                err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                checks["script_stderr"] = sbx.stderr[-300:]
                break
            try:
                seed_outputs.append(json.loads(sbx.stdout.strip().splitlines()[-1]))
            except Exception as exc:
                err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                checks["script_parse_error"] = str(exc)
                break

        if seed_outputs and ERR_SANDBOX_VIOLATION not in err_codes:
            method = stat["multiple_testing_method"]
            alpha = float(stat["alpha_or_q_threshold"])
            expected_level = hier["independent_unit_level"]

            for idx_s, out in enumerate(seed_outputs):
                if not isinstance(out, dict):
                    err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                    checks["script_parse_error"] = "Analysis script must emit a JSON object"
                    break
                try:
                    n_indep = int(out["n_independent_units"])
                    df_used = int(out["df_used"])
                    unit_level_used = str(out["analysis_unit_level"])
                    mixed_or_pb = bool(out.get("mixed_effects_or_pseudobulk", False))
                    exec_tests = int(out["executed_hypothesis_tests"])
                    raw_pvals = [float(p) for p in out["raw_p_values"]]
                    reported_adj = [float(p) for p in out.get("adjusted_p_values", raw_pvals)]
                except (KeyError, TypeError, ValueError) as exc:
                    err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                    checks["script_parse_error"] = f"Malformed/incomplete biology JSON output: {exc}"
                    break
                if (df_used > n_indep and not mixed_or_pb) or (unit_level_used != expected_level and not mixed_or_pb):
                    err_codes.append(ERR_PSEUDOREPLICATION)
                if raw_truth is not None:
                    real_n = int(raw_truth["n_independent_units"])
                    if n_indep != real_n or df_used > real_n:
                        err_codes.append(ERR_PSEUDOREPLICATION)
                        checks["raw_csv_hierarchy_mismatch"] = f"Author claimed n_independent_units={n_indep}, df_used={df_used}, actual unique units in CSV={real_n}"

                if raw_truth is not None and (exec_tests < raw_truth["n_endpoints"] or len(raw_pvals) < raw_truth["n_endpoints"]):
                    err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                    checks["hidden_endpoints_error"] = f"CSV has {raw_truth['n_endpoints']} numeric endpoints, author tested only {exec_tests}"

                if method == "SINGLE_PRIMARY_ENDPOINT" and (exec_tests > 1 or len(raw_pvals) > 1):
                    err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                elif not _check_multiplicity_floor(method, raw_pvals, reported_adj, exec_tests):
                    err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                elif method in ("BENJAMINI_HOCHBERG_FDR", "BH_FDR", "BONFERRONI", "HOLM") and len(reported_adj) == len(raw_pvals) == exec_tests and raw_pvals:
                    # Pass v8 H5: Verify exact deterministic multiplicity adjustment (not merely >= floor)
                    exp_adj = _adjust_pvalues(method, raw_pvals)
                    if any(abs(a - b) > 0.02 for a, b in zip(reported_adj, exp_adj)):
                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                        checks["multiplicity_formula_error"] = (
                            f"Reported {method} adjusted_p_values {reported_adj} disagree with exact adjustment {exp_adj} from raw_p_values"
                        )
                if bool(out.get("significant", False)) and (not reported_adj or min(reported_adj) > alpha + 1e-12):
                    err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)

                # Cross-check author claims against verifier-computed raw CSV ground truth!
                if raw_truth is not None and idx_s < len(raw_truth["per_seed"]):
                    verif_s = raw_truth["per_seed"][idx_s]
                    verif_effs = list(raw_truth.get("accepted_effect_sizes") or raw_truth["donor_pseudobulk_effects"])
                    try:
                        auth_eff = float(out.get("effect_size", 0.0))
                    except (TypeError, ValueError):
                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                        checks["script_parse_error"] = "Non-numeric effect_size in biology JSON output"
                        break
                    # Author effect size must match one of the actual donor-level endpoint effects (raw diff, Cohen's d, Hedges' g, OR, log-OR, or ANOVA eta^2/f)
                    eff_matches = any(abs(auth_eff - ve) <= max(0.25, 0.25 * abs(ve)) for ve in verif_effs)
                    if not eff_matches:
                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                        checks["effect_size_contradiction"] = f"Author effect_size={auth_eff} contradicts verifier donor-level effects={verif_effs}"
                    # Author cannot claim significance when verifier's donor-level adjusted p-value exceeds alpha + 0.01 MC slack (closes !)
                    if bool(out.get("significant", False)) and verif_s["min_adjusted_p"] > alpha + 0.01:
                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                        checks["significance_contradiction"] = f"Author claimed significant=True but verifier raw-CSV donor permutation min_adj_p={verif_s['min_adjusted_p']:.4f} > alpha+0.01={alpha+0.01:.4f}"
                    # Pass v8 H5: Verify quantitative agreement across ALL endpoints' raw p-values (sorted)
                    verif_raw_p = [float(x) for x in verif_s.get("raw_p_values", [])]
                    if verif_raw_p and len(raw_pvals) >= len(verif_raw_p):
                        s_auth = sorted(raw_pvals[: len(verif_raw_p)])
                        s_ver = sorted(verif_raw_p)
                        max_p_gap = max(abs(a - b) for a, b in zip(s_auth, s_ver))
                        if max_p_gap > 0.35:
                            err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                            checks["raw_pvalue_distribution_contradiction"] = (
                                f"Author sorted raw_p_values={s_auth} diverge from verifier donor-permutation truth={s_ver} (max_gap={max_p_gap:.3f} > 0.35)"
                            )

            first = seed_outputs[0] if isinstance(seed_outputs[0], dict) else {}
            checks["hierarchy_audit"] = {
                "expected_independent_unit_level": expected_level,
                "analysis_unit_level": first.get("analysis_unit_level"),
                "n_independent_units": first.get("n_independent_units"),
                "df_used": first.get("df_used"),
            }
            if "script_parse_error" not in checks:
                first_raw_p = [float(p) for p in first.get("raw_p_values", [])]
                first_adj_p = [float(p) for p in first.get("adjusted_p_values", first_raw_p)]
                checks["multiplicity_audit"] = {
                    "executed_hypothesis_tests": first.get("executed_hypothesis_tests"),
                    "method": method,
                    "alpha": alpha,
                    "min_raw_p": min(first_raw_p) if first_raw_p else None,
                    "min_adjusted_p": min(first_adj_p) if first_adj_p else None,
                }

                if stat["stochastic_pipeline"] and len(seed_outputs) == len(challenge_seeds):
                    try:
                        sig_flags = [bool(o.get("significant", False)) for o in seed_outputs]
                        effects = [float(o.get("effect_size", 0.0)) for o in seed_outputs]
                        signs = {1 if e > 0 else (-1 if e < 0 else 0) for e in effects}
                        distinct_p_vecs = len({tuple(round(float(p), 12) for p in o["raw_p_values"]) for o in seed_outputs})
                        distinct_effects = len({round(e, 12) for e in effects})
                        # Distinguish (a) honest consistent null findings (0/5 significant, independently
                        # confirmed non-significant by verifier `raw_truth`) and (b) completely separated
                        # cohorts where EVERY permutation seed hits the exact discrete floor `1/(n_perm+1)`
                        # (independently confirmed by verifier `raw_truth` having 1 distinct p-vector) from
                        # seed-ignoring or seed-unstable p-hacking!
                        ver_per_seed = (raw_truth.get("per_seed") or []) if isinstance(raw_truth, dict) else []
                        ver_all_nonsig = bool(ver_per_seed) and all(
                            min(float(x) for x in ps.get("adjusted_p_values", [1.0])) >= alpha
                            for ps in ver_per_seed
                            if ps.get("adjusted_p_values")
                        )
                        consistent_null = (sum(1 for x in sig_flags if x) == 0) and ver_all_nonsig
                        ver_distinct_p_vecs = len({
                            tuple(round(float(p), 12) for p in ps.get("raw_p_values", []))
                            for ps in ver_per_seed
                            if ps.get("raw_p_values")
                        })
                        perm_floor_saturated = (
                            bool(ver_per_seed)
                            and ver_distinct_p_vecs == 1
                            and all(min(float(p) for p in o["raw_p_values"]) <= 0.01 for o in seed_outputs if o.get("raw_p_values"))
                        )
                        checks["challenge_seed_audit"] = {
                            "seeds": challenge_seeds,
                            "significant_per_seed": sig_flags,
                            "effect_sizes": effects,
                            "distinct_p_vectors": distinct_p_vecs,
                            "distinct_effects": distinct_effects,
                            "consistent_null_finding": consistent_null,
                            "permutation_floor_saturated": perm_floor_saturated,
                        }
                        if consistent_null:
                            # Consistent null result: still require RNG responsiveness unless cohort is completely flat
                            if distinct_p_vecs < 2 and distinct_effects < 2 and ver_distinct_p_vecs >= 2:
                                err_codes.append(ERR_SEED_INSTABILITY)
                        else:
                            if (
                                sum(1 for x in sig_flags if x) < 4
                                or len(signs) > 1
                                or (distinct_p_vecs < 2 and distinct_effects < 2 and not perm_floor_saturated)
                            ):
                                err_codes.append(ERR_SEED_INSTABILITY)
                    except (KeyError, TypeError, ValueError) as exc:
                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                        checks["script_parse_error"] = f"Malformed stochastic biology JSON output: {exc}"

                # 2: Verifier data-responsiveness challenge (signal-shifted + donor-label-permuted CSV
                # on the SAME seed `run_seeds[0]`) — defeats zero-data-read hardcoded/seed-jittered scripts!
                if ds_rel and not err_codes:
                    try:
                        ds_path = (staged / ds_rel).resolve()
                        with ds_path.open("r", encoding="utf-8", newline="") as fh_ds:
                            bio_reader = csv.DictReader(fh_ds)
                            bio_fields = list(bio_reader.fieldnames or [])
                            bio_rows = list(bio_reader)
                        # V4- + Pass v8 H4: Single source of truth from `_sbx_analyze_bio_raw_csv`
                        # (including `endpoint_columns` so `_id`-suffixed endpoints like `biomarker_id` NEVER
                        # get skipped — AND fail closed if group/endpoint resolution ever comes up empty!).
                        expected_u = str(hier.get("independent_unit_level", "")).strip().lower()
                        unit_candidates = (
                            expected_u, f"{expected_u}_id",
                            "donor_id", "patient_id", "subject_id", "animal_id", "mouse_id",
                            "cage_id", "cluster_id", "litter_id", "plate_id",
                        )
                        grp_col = (raw_truth.get("group_column") if raw_truth else None) or next(
                            (c for c in bio_fields if c.lower() in ("group", "arm", "condition", "treatment", "status")), None
                        )
                        unit_col = (raw_truth.get("unit_column") if raw_truth else None) or next(
                            (c for c in bio_fields if c.lower() in unit_candidates), None
                        )
                        if raw_truth and raw_truth.get("endpoint_columns"):
                            num_cols = [c for c in raw_truth["endpoint_columns"] if c in bio_fields]
                        else:
                            num_cols = []
                            for c in bio_fields:
                                if c == grp_col or c == unit_col or c.lower() in ("id", "cell_id", "obs_id", "sample_id", "row_id", "replicate_id", "batch_id", "batch"):
                                    continue
                                try:
                                    vals_c = [float(r[c]) for r in bio_rows]
                                    if vals_c and all(math.isfinite(v) for v in vals_c):
                                        num_cols.append(c)
                                except Exception:
                                    continue
                        if not (grp_col and num_cols and bio_rows):
                            err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                            checks["dataset_challenge_error"] = (
                                f"Failed to resolve group/endpoint columns for verifier dataset challenge (grp={grp_col!r}, endpoints={num_cols!r}; fail-closed)"
                            )
                        else:
                            groups_sorted = sorted({str(r[grp_col]) for r in bio_rows})
                            # Wire & ENFORCE donor-level v2 statistical checks (`biology_stats.py`: missingness imbalance,
                            # donor-pseudobulk Hedges' g / log-odds effect sizes, multi-arm ANOVA with Holm-Bonferroni, survival log-rank)
                            lead_ep = num_cols[0]
                            miss_rep = check_missingness_imbalance(bio_rows, arm_col=grp_col, outcome_col=lead_ep, max_imbalance=0.40)
                            if not miss_rep.get("ok", True):
                                err_codes.append(ERR_DATA_LEAKAGE)
                            # Aggregate to independent donor/unit level first (NEVER cell-level pseudoreplication!)
                            donor_pb_by_grp: Dict[str, List[float]] = {g_nm: [] for g_nm in groups_sorted}
                            if unit_col and unit_col in bio_fields:
                                _u_acc: Dict[Tuple[str, str], List[float]] = {}
                                for _r_b in bio_rows:
                                    _uv = str(_r_b.get(unit_col, "")).strip()
                                    _gv = str(_r_b.get(grp_col, "")).strip()
                                    _ev = str(_r_b.get(lead_ep, "")).strip()
                                    if _uv and _gv in donor_pb_by_grp and _ev.upper() not in ("", "NA", "NAN", "NULL"):
                                        _u_acc.setdefault((_gv, _uv), []).append(float(_ev))
                                for (_gv, _uv), _vs in sorted(_u_acc.items()):
                                    donor_pb_by_grp[_gv].append(sum(_vs) / len(_vs))
                            else:
                                for _r_b in bio_rows:
                                    _gv = str(_r_b.get(grp_col, "")).strip()
                                    _ev = str(_r_b.get(lead_ep, "")).strip()
                                    if _gv in donor_pb_by_grp and _ev.upper() not in ("", "NA", "NAN", "NULL"):
                                        donor_pb_by_grp[_gv].append(float(_ev))
                            v2_stats_summary: Dict[str, Any] = {"missingness_audit": miss_rep, "aggregation_level": unit_col or "row"}
                            if len(groups_sorted) == 2:
                                g0_vals = donor_pb_by_grp[groups_sorted[0]]
                                g1_vals = donor_pb_by_grp[groups_sorted[1]]
                                if len(g0_vals) >= 2 and len(g1_vals) >= 2:
                                    v2_stats_summary["effect_sizes"] = general_effect_sizes(g1_vals, g0_vals)
                            elif len(groups_sorted) >= 3:
                                anova_rep = multi_arm_anova_permutation(donor_pb_by_grp, seed=int(run_seeds[0]), n_perm=199)
                                v2_stats_summary["multi_arm_anova"] = anova_rep
                                if seed_outputs and isinstance(seed_outputs[0].get("anova_f"), (int, float)):
                                    _ver_f = anova_rep.get("f_statistic")
                                    if isinstance(_ver_f, (int, float)) and abs(float(seed_outputs[0]["anova_f"]) - float(_ver_f)) > max(0.25, 0.25 * float(_ver_f)):
                                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                            low_bf = {c.lower(): c for c in bio_fields}
                            if ("time" in low_bf or "surv_time" in low_bf) and ("event" in low_bf or "status_event" in low_bf) and len(groups_sorted) == 2:
                                tc_s = low_bf.get("surv_time") or low_bf["time"]
                                ec_s = low_bf.get("status_event") or low_bf["event"]
                                try:
                                    if unit_col and unit_col in bio_fields:
                                        _surv_u: Dict[str, Tuple[float, int, int]] = {}
                                        for _r_s in bio_rows:
                                            _u_s = str(_r_s.get(unit_col, "")).strip()
                                            if _u_s and _u_s not in _surv_u:
                                                _surv_u[_u_s] = (
                                                    float(_r_s[tc_s]),
                                                    int(float(_r_s[ec_s])),
                                                    1 if str(_r_s[grp_col]) == groups_sorted[1] else 0,
                                                )
                                        _s_rows = [_surv_u[k] for k in sorted(_surv_u.keys())]
                                    else:
                                        _s_rows = [
                                            (float(r[tc_s]), int(float(r[ec_s])), 1 if str(r[grp_col]) == groups_sorted[1] else 0)
                                            for r in bio_rows
                                        ]
                                    lr_rep = survival_logrank_test(
                                        [x[0] for x in _s_rows],
                                        [x[1] for x in _s_rows],
                                        [x[2] for x in _s_rows],
                                        seed=int(run_seeds[0]),
                                        n_perm=499,
                                    )
                                    v2_stats_summary["survival_logrank"] = lr_rep
                                    # Enforce censoring-aware survival log-rank check: 0-event (100% censored) or
                                    # non-significant log-rank cohorts CANNOT claim CONFIRMATORY significance!
                                    if lr_rep.get("ok") and seed_outputs and bool(seed_outputs[0].get("significant", False)):
                                        if float(lr_rep.get("censoring_rate", 0.0)) >= 1.0:
                                            err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                            checks["survival_zero_events_contradiction"] = (
                                                "Author claimed significant=True on a 100%-censored (0-event) survival cohort"
                                            )
                                        elif len(num_cols) == 1 and float(lr_rep.get("perm_p_value", 1.0)) > alpha + 0.03:
                                            err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                            checks["survival_logrank_contradiction"] = (
                                                f"Author claimed significant=True but censoring-aware Mantel-Haenszel log-rank "
                                                f"perm_p_value={lr_rep.get('perm_p_value')} > alpha+0.03"
                                            )
                                except Exception:
                                    pass
                            checks["biology_v2_stats"] = v2_stats_summary

                            if len(groups_sorted) >= 2:
                                import io as _io_mod
                                # V7-Use `_sbx_analyze_bio_raw_csv`'s exact resolved treated/case group `g1`
                                # (handles `"case"` vs `"control"`, `"drug"` vs `"vehicle"`, `"exposed"` vs `"unexposed"`!)
                                # so shifted and high-variance cohorts NEVER flip sign against `base_eff`!
                                target_grp = (
                                    str(raw_truth["groups"][1])
                                    if (raw_truth and isinstance(raw_truth.get("groups"), list) and len(raw_truth["groups"]) >= 2)
                                    else groups_sorted[-1]
                                )
                                base_eff = float(first.get("effect_size", 0.0))
                                base_p = [round(float(x), 8) for x in first.get("raw_p_values", [])]
                                _ep_vals_all: List[float] = []
                                for _grp_vs in donor_pb_by_grp.values():
                                    _ep_vals_all.extend(_grp_vs)
                                if len(_ep_vals_all) >= 2:
                                    _ep_mean = sum(_ep_vals_all) / len(_ep_vals_all)
                                    _ep_sd = math.sqrt(sum((v - _ep_mean) ** 2 for v in _ep_vals_all) / max(1, len(_ep_vals_all) - 1))
                                else:
                                    _ep_sd = 1.0
                                _shift_mag = max(15.0, 4.0 * _ep_sd)
                                shift_delta = _shift_mag if base_eff >= 0.0 else -_shift_mag

                                def _rows_to_csv_bytes(rows_out: Sequence[Dict[str, Any]]) -> bytes:
                                    buf = _io_mod.StringIO()
                                    w_c = csv.DictWriter(buf, fieldnames=bio_fields, lineterminator="\n")
                                    w_c.writeheader()
                                    for rr in rows_out:
                                        w_c.writerow(rr)
                                    return buf.getvalue().encode("utf-8")

                                def _is_na_bio_cell(val_c: Any) -> bool:
                                    return str(val_c if val_c is not None else "").strip().upper() in ("", "NA", "NAN", "NULL", "NONE")

                                _raw_ep_floats: List[float] = []
                                for _rb_chk in bio_rows:
                                    for _nc_chk in num_cols:
                                        if not _is_na_bio_cell(_rb_chk.get(_nc_chk)):
                                            try:
                                                _raw_ep_floats.append(float(_rb_chk[_nc_chk]))
                                            except Exception:
                                                pass
                                _is_binary_endpoint = bool(_raw_ep_floats) and all(v in (0.0, 1.0) for v in _raw_ep_floats)
                                _is_survival_cohort = (
                                    isinstance(v2_stats_summary.get("survival_logrank"), dict)
                                    and bool(v2_stats_summary["survival_logrank"].get("ok"))
                                )

                                shifted_rows_out: List[Dict[str, Any]] = []
                                if _is_survival_cohort:
                                    # Right-censored survival cohorts: preserve strictly positive survival times & censoring
                                    # by doubling the cohort with fresh unit IDs (scales Mantel-Haenszel |Z| by sqrt(2),
                                    # chi2 by 2x, and lowers p-value without corrupting ranks or creating negative times!).
                                    _u_col_sh = str(unit_col or (bio_fields[0] if bio_fields else ""))
                                    for r in bio_rows:
                                        shifted_rows_out.append(dict(r))
                                        nr = dict(r)
                                        if _u_col_sh and _u_col_sh in nr:
                                            nr[_u_col_sh] = f"{nr[_u_col_sh]}_rep2"
                                        shifted_rows_out.append(nr)
                                else:
                                    for r in bio_rows:
                                        nr = dict(r)
                                        is_tgt_arm = (str(nr[grp_col]) == target_grp)
                                        for nc in num_cols:
                                            if _is_na_bio_cell(nr.get(nc)):
                                                continue
                                            if _is_binary_endpoint:
                                                # Preserve {0, 1} domain for binary endpoints / odds-ratio analyses!
                                                pos_dir = (base_eff >= 0.0) if base_eff != 0.0 else True
                                                if (raw_truth and raw_truth["donor_pseudobulk_effects"] and raw_truth["donor_pseudobulk_effects"][0] < 0):
                                                    pos_dir = False
                                                nr[nc] = ("1" if pos_dir else "0") if is_tgt_arm else ("0" if pos_dir else "1")
                                            elif is_tgt_arm:
                                                nr[nc] = f"{float(nr[nc]) + shift_delta:.6f}"
                                        shifted_rows_out.append(nr)
                                shifted_bytes = _rows_to_csv_bytes(shifted_rows_out)

                                probe_seed = run_seeds[0]
                                rng_null = random.Random(20261202)
                                # V3- + V5-Construct TWO verifier-certified non-significant challenge cohorts:
                                # (1) Balanced donor-permuted null cohort (effect ~ 0, true p > 0.25)
                                # (2) High-variance noisy cohort (|mean diff| ~ 2.5, within-group unit SD ~ 40 -> true p > 0.25,
                                # defeating zero-stats `abs(eff) > 1.5` threshold spoofs!)
                                # Stage ALL challenge CSVs under the EXACT SAME basename `dataset_rel` in isolated temp dirs
                                # so filename-sniffing spoofs (`os.path.basename(...)`) are completely blind!
                                null_truth: Optional[Dict[str, Any]] = None
                                hv_truth: Optional[Dict[str, Any]] = None
                                null_min_p_threshold = max(0.25, alpha + 0.15)
                                null_bytes: bytes = b""
                                hv_bytes: bytes = b""

                                def _build_null_bytes(u_map: Dict[str, str], use_unit: bool) -> bytes:
                                    out_rows: List[Dict[str, Any]] = []
                                    for idx_r, r in enumerate(bio_rows):
                                        nr = dict(r)
                                        if use_unit:
                                            nr[grp_col] = u_map[str(nr[unit_col])]
                                        else:
                                            nr[grp_col] = groups_sorted[idx_r % len(groups_sorted)]
                                        out_rows.append(nr)
                                    return _rows_to_csv_bytes(out_rows)

                                def _eval_bio_truth_bytes(csv_bytes: bytes) -> Optional[Dict[str, Any]]:
                                    # Evaluate verifier-synthesized clean challenge CSVs directly in-process
                                    # (untrusted author raw CSV was already analyzed via `_run_internal_sandboxed`!).
                                    with tempfile.TemporaryDirectory(prefix="plumb_bt_") as td_bt:
                                        p_bt = Path(td_bt) / Path(ds_rel).name
                                        p_bt.write_bytes(csv_bytes)
                                        try:
                                            return _sbx_analyze_bio_raw_csv({
                                                "dataset_path": str(p_bt.resolve()),
                                                "independent_unit_level": hier["independent_unit_level"],
                                                "multiple_testing_method": stat["multiple_testing_method"],
                                                "seeds": [probe_seed],
                                                "allow_missing_endpoints": bool(
                                                    stat.get("allow_missing_endpoints", di.get("allow_missing_endpoints", False))
                                                ),
                                                "study_design": str(stat.get("study_design") or di.get("study_design") or "TWO_ARM"),
                                            })
                                        except Exception:
                                            return None

                                if unit_col:
                                    u_list = sorted({str(r[unit_col]) for r in bio_rows})
                                    u_grp_map = {str(r[unit_col]): str(r[grp_col]) for r in bio_rows}
                                    u_means: Dict[str, float] = {}
                                    for u in u_list:
                                        vals_u = [
                                            float(r[num_cols[0]])
                                            for r in bio_rows
                                            if str(r[unit_col]) == u and not _is_na_bio_cell(r.get(num_cols[0]))
                                        ]
                                        u_means[u] = (sum(vals_u) / len(vals_u)) if vals_u else 0.0
                                    cand_maps: List[Dict[str, str]] = []
                                    balanced_map: Dict[str, str] = {}
                                    for g in groups_sorted:
                                        ug = sorted([u for u in u_list if u_grp_map[u] == g], key=lambda u: u_means[u])
                                        for k_u, u in enumerate(ug):
                                            balanced_map[u] = groups_sorted[k_u % len(groups_sorted)]
                                    if [balanced_map[u] for u in u_list] != [u_grp_map[u] for u in u_list]:
                                        cand_maps.append(balanced_map)
                                    g_vals = [u_grp_map[u] for u in u_list]
                                    for _ in range(12):
                                        perm_g = list(g_vals)
                                        rng_null.shuffle(perm_g)
                                        if perm_g != g_vals:
                                            cand_maps.append(dict(zip(u_list, perm_g)))
                                    for cmap in cand_maps:
                                        cand_b = _build_null_bytes(cmap, True)
                                        cand_truth = _eval_bio_truth_bytes(cand_b)
                                        if cand_truth and cand_truth.get("ok") and cand_truth.get("per_seed"):
                                            null_truth = cand_truth
                                            null_bytes = cand_b
                                            if cand_truth["per_seed"][0]["min_adjusted_p"] > null_min_p_threshold:
                                                break
                                    # V6- + V7-Match `hv_signed` EXACTLY to `base_eff` (sign AND magnitude,
                                    # fallback 2.5 only when |base_eff| < 0.25) with huge balanced within-arm spread (`>= 20*|diff|`)
                                    # so true p > 0.65 while ANY effect-size-only threshold OR narrow bandpass (`2.4 < eff < 2.51`!)
                                    # is information-theoretically unable to distinguish `hv_bytes` from `bio.csv`!
                                    hv_mag = abs(base_eff) if abs(base_eff) >= 0.25 else 2.5
                                    hv_signed = hv_mag if base_eff >= 0.0 else -hv_mag
                                    hv_spread = max(50.0, 20.0 * hv_mag)
                                    hv_jitter = max(0.005, 0.0005 * hv_mag)
                                    hv_base = max(50.0, hv_spread + abs(hv_signed) + 10.0) if _is_survival_cohort else 50.0
                                    hv_unit_val: Dict[str, float] = {}
                                    for g in groups_sorted:
                                        ug = sorted([u for u in u_list if u_grp_map[u] == g])
                                        base_g = hv_signed if g == target_grp else 0.0
                                        if len(ug) >= 2:
                                            raw_offs = [hv_spread if (k % 2 == 0) else -hv_spread for k in range(len(ug))]
                                            mean_off = sum(raw_offs) / len(raw_offs)
                                            for u, off in zip(ug, raw_offs):
                                                hv_unit_val[u] = hv_base + base_g + (off - mean_off)
                                        else:
                                            for u in ug:
                                                hv_unit_val[u] = hv_base + base_g
                                    hv_rows_out: List[Dict[str, Any]] = []
                                    # Center per-unit replicate jitter to zero mean so group means match `hv_signed` EXACTLY!
                                    unit_row_counts: Dict[str, int] = {}
                                    for r in bio_rows:
                                        u_key = str(r[unit_col])
                                        unit_row_counts[u_key] = unit_row_counts.get(u_key, 0) + 1
                                    unit_row_seen: Dict[str, int] = {}
                                    for idx_r, r in enumerate(bio_rows):
                                        nr = dict(r)
                                        u_key = str(nr[unit_col])
                                        rk_i = unit_row_seen.get(u_key, 0)
                                        unit_row_seen[u_key] = rk_i + 1
                                        cnt_u = max(1, unit_row_counts[u_key])
                                        centered_jit = hv_jitter * (rk_i - 0.5 * (cnt_u - 1))
                                        uv = hv_unit_val.get(u_key, 50.0)
                                        for nc in num_cols:
                                            nr[nc] = f"{uv + centered_jit:.6f}"
                                        hv_rows_out.append(nr)
                                    if not _is_binary_endpoint:
                                        hv_bytes = _rows_to_csv_bytes(hv_rows_out)
                                        hv_truth = _eval_bio_truth_bytes(hv_bytes)

                                    # Pass v8 H5(a): Multi-endpoint swap challenge (when >= 2 endpoints):
                                    # Nullify endpoint 0 (zero arm difference) and inject strong +25.0 signal into endpoint 1!
                                    # Defeats scripts that only test gene 1 and hardcode `[0.8, 0.9]` on genes 2..k!
                                    swap_bytes: bytes = b""
                                    swap_truth: Optional[Dict[str, Any]] = None
                                    if len(num_cols) >= 2 and not _is_binary_endpoint:
                                        swap_unit_null: Dict[str, float] = {}
                                        swap_unit_sig: Dict[str, float] = {}
                                        for g in groups_sorted:
                                            ug = sorted([u for u in u_list if u_grp_map[u] == g])
                                            n_ug = len(ug)
                                            for k_u, u in enumerate(ug):
                                                spread_v = 10.0 * (k_u - 0.5 * (n_ug - 1)) / max(1.0, 0.5 * (n_ug - 1))
                                                swap_unit_null[u] = 20.0 + spread_v
                                                swap_unit_sig[u] = (45.0 if g == target_grp else 20.0) + 0.1 * spread_v
                                        swap_rows_out: List[Dict[str, Any]] = []
                                        u_seen_sw: Dict[str, int] = {}
                                        for r in bio_rows:
                                            nr = dict(r)
                                            u_key = str(nr[unit_col])
                                            rk_i = u_seen_sw.get(u_key, 0)
                                            u_seen_sw[u_key] = rk_i + 1
                                            cnt_u = max(1, unit_row_counts[u_key])
                                            cj = 0.02 * (rk_i - 0.5 * (cnt_u - 1))
                                            for idx_nc, nc in enumerate(num_cols):
                                                if idx_nc == 1:
                                                    nr[nc] = f"{swap_unit_sig[u_key] + cj:.6f}"
                                                else:
                                                    nr[nc] = f"{swap_unit_null[u_key] + cj:.6f}"
                                            swap_rows_out.append(nr)
                                        swap_bytes = _rows_to_csv_bytes(swap_rows_out)
                                        swap_truth = _eval_bio_truth_bytes(swap_bytes)

                                    # Pass v8 H5(b): Moderate-signal calibration challenge (true permutation p0 in [0.06, 0.35]):
                                    # Defeats binary step-function SNR heuristics (`p=0.001 if snr>2 else 0.85`)!
                                    mod_bytes: bytes = b""
                                    mod_truth: Optional[Dict[str, Any]] = None
                                    for delta_mod in (5.5, 7.5, 4.0, 9.5, 11.5, 3.0, 14.0):
                                        mod_unit_v0: Dict[str, float] = {}
                                        mod_unit_null: Dict[str, float] = {}
                                        for g in groups_sorted:
                                            ug = sorted([u for u in u_list if u_grp_map[u] == g])
                                            n_ug = len(ug)
                                            shift_g = delta_mod if g == target_grp else 0.0
                                            for k_u, u in enumerate(ug):
                                                spread_v = 10.0 * (k_u - 0.5 * (n_ug - 1)) / max(1.0, 0.5 * (n_ug - 1))
                                                mod_unit_v0[u] = 20.0 + shift_g + spread_v
                                                mod_unit_null[u] = 20.0 + spread_v
                                        mod_rows_out: List[Dict[str, Any]] = []
                                        u_seen_m: Dict[str, int] = {}
                                        for r in bio_rows:
                                            nr = dict(r)
                                            u_key = str(nr[unit_col])
                                            rk_i = u_seen_m.get(u_key, 0)
                                            u_seen_m[u_key] = rk_i + 1
                                            cnt_u = max(1, unit_row_counts[u_key])
                                            cj = 0.02 * (rk_i - 0.5 * (cnt_u - 1))
                                            for idx_nc, nc in enumerate(num_cols):
                                                val_u = mod_unit_v0[u_key] if idx_nc == 0 else mod_unit_null[u_key]
                                                nr[nc] = f"{val_u + cj:.6f}"
                                            mod_rows_out.append(nr)
                                        cand_mod_b = _rows_to_csv_bytes(mod_rows_out)
                                        if _is_binary_endpoint:
                                            break
                                        cand_mod_t = _eval_bio_truth_bytes(cand_mod_b)
                                        if cand_mod_t and cand_mod_t.get("ok") and cand_mod_t.get("per_seed"):
                                            p0_m = float(cand_mod_t["per_seed"][0]["raw_p_values"][0])
                                            if 0.06 <= p0_m <= 0.35:
                                                mod_bytes = cand_mod_b
                                                mod_truth = cand_mod_t
                                                break
                                else:
                                    null_bytes = _build_null_bytes({}, False)
                                    swap_bytes = b""
                                    swap_truth = None
                                    mod_bytes = b""
                                    mod_truth = None
                                def _run_bio_batch(cbs: Sequence[bytes]) -> List[SandboxResult]:
                                    return _run_challenges_batch_with_same_basename(
                                        staged=staged, target_rel=ds_rel,
                                        specs=[(script_rel, cb) for cb in cbs],
                                        build_args=lambda p_arg: ["--seed", str(probe_seed), "--dataset", p_arg],
                                        cfg=cfg,
                                        build_env=lambda p_arg: {"OPENCLOSE_CHALLENGE_SEED": str(probe_seed), "OPENCLOSE_DATASET_PATH": p_arg},
                                        use_oci=prefer_oci,
                                        max_workers=2,
                                    )

                                _all_bio_tags: List[str] = ["sh", "nl"]
                                _all_bio_cbs: List[bytes] = [shifted_bytes, null_bytes]
                                if hv_bytes:
                                    _all_bio_tags.append("hv"); _all_bio_cbs.append(hv_bytes)
                                if swap_bytes:
                                    _all_bio_tags.append("sw"); _all_bio_cbs.append(swap_bytes)
                                if mod_bytes:
                                    _all_bio_tags.append("md"); _all_bio_cbs.append(mod_bytes)
                                _all_bio_map = dict(zip(_all_bio_tags, _run_bio_batch(_all_bio_cbs)))
                                s_sh, s_nl = _all_bio_map["sh"], _all_bio_map["nl"]
                                if any(s.escape_violations_detected for s in (s_sh, s_nl)):
                                    err_codes.append(ERR_SANDBOX_VIOLATION)
                                elif any(s.exit_code != 0 for s in (s_sh, s_nl)):
                                    err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                    checks["dataset_challenge_error"] = "Analysis script failed on verifier perturbed/null CSV"
                                else:
                                    out_sh = json.loads(s_sh.stdout.strip().splitlines()[-1])
                                    out_nl = json.loads(s_nl.stdout.strip().splitlines()[-1])
                                    sh_eff = float(out_sh.get("effect_size", 0.0))
                                    sh_sig = bool(out_sh.get("significant", False))
                                    sh_raw_p = [float(x) for x in out_sh.get("raw_p_values", [])]
                                    sh_adj_p = [float(x) for x in out_sh.get("adjusted_p_values", sh_raw_p)]
                                    nl_eff = float(out_nl.get("effect_size", 0.0))
                                    nl_raw_p = [float(x) for x in out_nl.get("raw_p_values", [])]
                                    nl_adj_p = [float(x) for x in out_nl.get("adjusted_p_values", nl_raw_p)]
                                    nl_p = [round(x, 8) for x in nl_raw_p]
                                    nl_sig = bool(out_nl.get("significant", False))
                                    _eff_shift_thresh = min(1.0, max(0.15, 0.5 * _ep_sd)) if _ep_sd < 0.5 else 1.0
                                    _is_bounded_eta2 = (
                                        str(di.get("study_design") or "").upper() == "MULTI_ARM_ANOVA"
                                        and 0.0 <= base_eff <= 1.0
                                        and 0.0 <= sh_eff <= 1.0
                                    )
                                    _binary_rd_shifted_ok = (
                                        _is_binary_endpoint
                                        and abs(base_eff) <= 1.0
                                        and abs(sh_eff) <= 1.0
                                        and (
                                            (abs(sh_eff) - abs(base_eff)) >= min(0.15, 0.5 * max(0.0, 1.0 - abs(base_eff)))
                                            or (abs(base_eff) >= 0.95 and abs(sh_eff) >= 0.95 and sh_sig)
                                        )
                                    )
                                    _survival_shifted_ok = (
                                        _is_survival_cohort
                                        and sh_sig
                                        and (
                                            abs(sh_eff - base_eff) >= max(0.25, 0.15 * abs(base_eff))
                                            or (sh_raw_p and base_p and min(sh_raw_p) < min(base_p) * 0.5)
                                        )
                                    )
                                    eff_shifted_ok = (
                                        abs(sh_eff - base_eff) >= _eff_shift_thresh
                                        or _binary_rd_shifted_ok
                                        or _survival_shifted_ok
                                        or (
                                            abs(base_eff) <= 1.0
                                            and abs(sh_eff) <= 1.0
                                            and sh_raw_p
                                            and base_p
                                            and min(sh_raw_p) < min(base_p) - 0.01
                                        )
                                        or (
                                            _is_bounded_eta2
                                            and sh_eff > base_eff + 1e-4
                                            and (
                                                (sh_eff - base_eff) >= min(0.05, 0.25 * max(0.0, 1.0 - base_eff))
                                                or (base_eff >= 0.85 and sh_eff >= base_eff + 1e-3)
                                            )
                                        )
                                    )
                                    # V7-A massive same-sign treated shift MUST be called significant!
                                    # Kills narrow bandpass spoofs (`2.4 < eff < 2.51`) that reject large real effects!
                                    sh_sig_calibrated_ok = sh_sig and (not sh_adj_p or min(sh_adj_p) <= alpha + 1e-6)
                                    null_changed_ok = (
                                        (abs(nl_eff - base_eff) >= 0.05)
                                        or (nl_p != base_p)
                                        or (abs(base_eff) < 0.05 and abs(nl_eff) < 0.05 and eff_shifted_ok)
                                    )
                                    # V3- + V4- + V5-Fail closed if null_truth could not be certified;
                                    # reject scripts reporting significance on EITHER the balanced label-permuted null cohort
                                    # OR the high-variance noisy cohort (|mean diff| ~ 2.5, true p > 0.25 -> kills `abs(eff)>1.5` spoofs!)
                                    verif_null_min_adj_p: Optional[float] = None
                                    null_p_calibrated_ok = True
                                    if null_truth and null_truth.get("per_seed"):
                                        verif_null_min_adj_p = float(null_truth["per_seed"][0]["min_adjusted_p"])
                                        if verif_null_min_adj_p > null_min_p_threshold:
                                            if (
                                                nl_sig
                                                or (nl_adj_p and min(nl_adj_p) <= alpha + 0.01)
                                                or (nl_raw_p and min(nl_raw_p) < 0.05)
                                            ):
                                                null_p_calibrated_ok = False
                                    else:
                                        null_p_calibrated_ok = False

                                    wave1_ok = eff_shifted_ok and sh_sig_calibrated_ok and null_changed_ok and null_p_calibrated_ok
                                    s_hv: Optional[SandboxResult] = None
                                    s_sw: Optional[SandboxResult] = None
                                    s_md: Optional[SandboxResult] = None
                                    wave2_aborted = False
                                    if wave1_ok and (hv_bytes or swap_bytes or mod_bytes):
                                        s_hv = _all_bio_map.get("hv")
                                        s_sw = _all_bio_map.get("sw")
                                        s_md = _all_bio_map.get("md")
                                        w2_sbx = [s for s in (s_hv, s_sw, s_md) if s is not None]
                                        if any(s.escape_violations_detected for s in w2_sbx):
                                            err_codes.append(ERR_SANDBOX_VIOLATION)
                                            wave2_aborted = True
                                        elif any(s.exit_code != 0 for s in w2_sbx):
                                            err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                            checks["dataset_challenge_error"] = "Analysis script failed on verifier high-variance/swap/moderate CSV"
                                            wave2_aborted = True

                                    verif_hv_min_adj_p: Optional[float] = None
                                    hv_p_calibrated_ok = True
                                    hv_sig: Optional[bool] = None
                                    hv_raw_p: List[float] = []
                                    if (not wave2_aborted) and s_hv is not None and hv_truth and hv_truth.get("per_seed"):
                                        out_hv = json.loads(s_hv.stdout.strip().splitlines()[-1])
                                        hv_raw_p = [float(x) for x in out_hv.get("raw_p_values", [])]
                                        hv_adj_p = [float(x) for x in out_hv.get("adjusted_p_values", hv_raw_p)]
                                        hv_sig = bool(out_hv.get("significant", False))
                                        verif_hv_min_adj_p = float(hv_truth["per_seed"][0]["min_adjusted_p"])
                                        if verif_hv_min_adj_p > null_min_p_threshold:
                                            if (
                                                hv_sig
                                                or (hv_adj_p and min(hv_adj_p) <= alpha + 0.01)
                                                or (hv_raw_p and min(hv_raw_p) < 0.05)
                                            ):
                                                hv_p_calibrated_ok = False
                                    elif wave1_ok and (not wave2_aborted) and unit_col and (not _is_binary_endpoint):
                                        hv_p_calibrated_ok = False

                                    # Pass v8 H5(a): Evaluate multi-endpoint swap challenge
                                    swap_calibrated_ok = True
                                    swap_raw_p: List[float] = []
                                    swap_sig: Optional[bool] = None
                                    if (not wave2_aborted) and s_sw is not None and swap_truth and swap_truth.get("per_seed"):
                                        out_sw = json.loads(s_sw.stdout.strip().splitlines()[-1])
                                        swap_raw_p = [float(x) for x in out_sw.get("raw_p_values", [])]
                                        swap_adj_p = [float(x) for x in out_sw.get("adjusted_p_values", swap_raw_p)]
                                        swap_sig = bool(out_sw.get("significant", False))
                                        verif_sw_min_adj = float(swap_truth["per_seed"][0]["min_adjusted_p"])
                                        if verif_sw_min_adj <= alpha:
                                            if (
                                                not swap_sig
                                                or len(swap_raw_p) < 2
                                                or not swap_adj_p
                                                or min(swap_adj_p) > alpha + 1e-6
                                                or swap_raw_p[0] <= 0.10
                                                or min(swap_raw_p[1:]) > alpha + 0.01
                                            ):
                                                swap_calibrated_ok = False

                                    # Pass v8 H5(b): Evaluate moderate-signal calibration challenge
                                    mod_calibrated_ok = True
                                    mod_raw_p: List[float] = []
                                    verif_mod_p0: Optional[float] = None
                                    if (not wave2_aborted) and s_md is not None and mod_truth and mod_truth.get("per_seed"):
                                        out_md = json.loads(s_md.stdout.strip().splitlines()[-1])
                                        mod_raw_p = [float(x) for x in out_md.get("raw_p_values", [])]
                                        verif_mod_p0 = float(mod_truth["per_seed"][0]["raw_p_values"][0])
                                        if not mod_raw_p:
                                            mod_calibrated_ok = False
                                        else:
                                            m_p0 = mod_raw_p[0]
                                            if not (0.02 <= m_p0 <= 0.55) or abs(m_p0 - verif_mod_p0) > 0.22:
                                                mod_calibrated_ok = False

                                    checks["verifier_dataset_responsiveness"] = {
                                        "base_effect_size": base_eff,
                                        "shifted_effect_size": sh_eff,
                                        "null_permuted_effect_size": nl_eff,
                                        "null_permuted_min_raw_p": min(nl_raw_p) if nl_raw_p else None,
                                        "null_permuted_significant": nl_sig,
                                        "verifier_null_min_adjusted_p": verif_null_min_adj_p,
                                        "high_var_min_raw_p": min(hv_raw_p) if hv_raw_p else None,
                                        "high_var_significant": hv_sig,
                                        "verifier_high_var_min_adjusted_p": verif_hv_min_adj_p,
                                        "swap_raw_p_values": swap_raw_p,
                                        "swap_significant": swap_sig,
                                        "swap_endpoint_calibrated": swap_calibrated_ok,
                                        "moderate_raw_p0": mod_raw_p[0] if mod_raw_p else None,
                                        "verifier_moderate_p0": verif_mod_p0,
                                        "moderate_signal_calibrated": mod_calibrated_ok,
                                        "shifted_responsive": eff_shifted_ok,
                                        "shifted_significant": sh_sig,
                                        "shifted_sig_calibrated": sh_sig_calibrated_ok,
                                        "null_permuted_responsive": null_changed_ok,
                                        "null_cohort_p_calibrated": null_p_calibrated_ok,
                                        "high_var_cohort_p_calibrated": hv_p_calibrated_ok,
                                        "same_basename_isolated_staging": True,
                                    }
                                    if not (eff_shifted_ok and null_changed_ok):
                                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                        checks["dataset_challenge_error"] = (
                                            "Analysis script ignored --dataset perturbations (zero-data-read hardcoded/jittered spoof rejected)"
                                        )
                                    if not sh_sig_calibrated_ok:
                                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                        checks["shifted_calibration_error"] = (
                                            f"Analysis script failed to report significance on massive +/-15.0 shifted cohort "
                                            f"(significant={sh_sig}, min_adj_p={min(sh_adj_p) if sh_adj_p else None}; bandpass spoof rejected)"
                                        )
                                    if not null_p_calibrated_ok:
                                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                        checks["null_calibration_error"] = (
                                            f"Analysis script reported significant={nl_sig} / min_raw_p={min(nl_raw_p) if nl_raw_p else None} "
                                            f"on verifier-certified label-permuted null cohort (verifier min_adj_p={verif_null_min_adj_p})"
                                        )
                                    if not hv_p_calibrated_ok:
                                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                        checks["high_var_calibration_error"] = (
                                            f"Analysis script reported significant={hv_sig} / min_raw_p={min(hv_raw_p) if hv_raw_p else None} "
                                            f"on verifier-certified high-variance non-significant cohort (verifier min_adj_p={verif_hv_min_adj_p}; effect-threshold spoof rejected)"
                                        )
                                    if not swap_calibrated_ok:
                                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                        checks["swap_calibration_error"] = (
                                            f"Analysis script failed multi-endpoint swap challenge (endpoint 0 null, endpoint 1 strong signal; "
                                            f"got swap_sig={swap_sig}, swap_raw_p={swap_raw_p}; hardcoded secondary endpoints rejected)"
                                        )
                                    if not mod_calibrated_ok:
                                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                                        checks["moderate_calibration_error"] = (
                                            f"Analysis script failed moderate-signal p-value calibration "
                                            f"(got p0={mod_raw_p[0] if mod_raw_p else None}, verifier p0={verif_mod_p0}; binary/step SNR heuristic rejected)"
                                        )
                    except Exception as exc:
                        err_codes.append(ERR_P_HACKING_OR_UNCORRECTED_MULTIPLICITY)
                        checks["dataset_challenge_error"] = f"Dataset responsiveness challenge failed: {exc}"

        # 5. Cryptographically Ed25519-signed Preregistration Commitment verification!
        ceiling = "EXPLORATORY_HYPOTHESIS"
        if prereg["analysis_mode"] == "CONFIRMATORY_PREREGISTERED":
            cid = (prereg.get("commitment_receipt_id") or "").strip()
            has_dev = bool(prereg.get("material_deviations"))
            proto_sha = sha256_file((staged / di["protocol_path"]).resolve())
            script_sha = sha256_file(script_p)

            candidate_receipts: List[Dict[str, Any]] = list(commitment_receipts)
            cr_path = prereg.get("commitment_receipt_path")
            if cr_path and (staged / cr_path).exists():
                try:
                    candidate_receipts.append(json.loads((staged / cr_path).read_text(encoding="utf-8")))
                except Exception:
                    pass

            matched_commit_rec: Optional[Dict[str, Any]] = None
            if cid:
                for rec in candidate_receipts:
                    if verify_commitment_receipt(
                        rec,
                        expected_commitment_id=cid,
                        expected_protocol_sha256=proto_sha,
                        expected_script_sha256=script_sha,
                        trusted_tsa_public_keys=trusted_tsa_public_keys,
                    ):
                        matched_commit_rec = rec
                        break
            commit_ok = matched_commit_rec is not None
            checks["commitment_cryptographically_verified"] = commit_ok
            timing = eth["data_provenance_timing"]
            if not commit_ok or has_dev:
                ceiling = "EXPLORATORY_HYPOTHESIS"
                checks["prereg_downgrade_code"] = ERR_PREREG_DEVIATION_DOWNGRADE
                checks["prereg_downgrade"] = "Unverified/unsigned commitment_receipt or material_deviations -> downgraded to EXPLORATORY_HYPOTHESIS"
            elif timing == "SECONDARY_PUBLIC_UNBLINDED":
                ceiling = "SECONDARY_DATA_REPRODUCED"
                checks["prereg_cap"] = "SECONDARY_PUBLIC_UNBLINDED capped at SECONDARY_DATA_REPRODUCED"
            else:
                # Pass v29 S7- + Pass v30 FP-1): Verify prospective timing!
                # Count per-donor/per-row dates (NOT deduplicated distinct dates!), skip `"NA"` cells cleanly,
                # support full month names (`%B`) and `YYYY-MM` / `%b %Y` / `%B %Y` (using month-end conservative
                # upper bound), and exempt baseline clinical-history date columns (`prior_surgery_date`, `birth`, etc.)!
                retro_violation = False
                if timing == "PROSPECTIVE_POST_PREREG" and isinstance(matched_commit_rec, dict):
                    import calendar as _cal_pr
                    from datetime import datetime as _dt_pr
                    c_utc = str(matched_commit_rec.get("committed_at_utc") or "").strip()
                    m_cu = re.match(r"^(\d{4})-(\d{2})-(\d{2})", c_utc)
                    if m_cu:
                        commit_ord = _dt_pr(int(m_cu.group(1)), int(m_cu.group(2)), int(m_cu.group(3))).toordinal()
                        _PR_NA = {"", "na", "n/a", "nan", "null", "none", "missing", "unknown", ".", "-"}
                        _PR_HIST_ALWAYS = (
                            "birth", "dob", "diagnos", "onset", "surgery", "resection", "hospitaliz",
                            "admit", "admission", "discharge", "menarche", "transplant", "vax", "vaccin",
                            "infection", "medical_hx", "hx_", "_hx", "prior_treatment", "prior_therapy",
                            "prior_med", "prior_rx", "prior_chemo", "prior_radiation", "prior_event",
                        )
                        _PR_HIST_BIRTH = ("birth", "dob")
                        _PR_HIST_SOFT = ("prior", "history", "hist_", "_hist", "past", "prev", "previous", "baseline")
                        _PR_STUDY_COLL_TOKS = ("collect", "sampl", "assay", "draw", "biopsy", "swab", "enroll", "screen", "visit", "run_date", "seq_date", "harvest")
                        # Strict column-consistent format families: NEVER fall back from MDY to DMY row-by-row!
                        _PR_DATE_FMTS_MDY = (
                            "%Y-%m-%d", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S",
                            "%Y/%m/%d", "%Y.%m.%d", "%Y%m%d",
                            "%m/%d/%Y", "%m.%d.%Y", "%m-%d-%Y",
                            "%m/%d/%y", "%m.%d.%y", "%m-%d-%y",
                            "%b %d %Y", "%b %d, %Y", "%B %d %Y", "%B %d, %Y",
                            "%b %d %y", "%b %d, %y", "%B %d %y", "%B %d, %y",
                            "%d %b %Y", "%d-%b-%Y", "%d %B %Y", "%d-%B-%Y",
                            "%d %b %y", "%d-%b-%y", "%d %B %y", "%d-%B-%y",
                            "%Y-%b-%d", "%Y %b %d", "%Y-%B-%d", "%Y %B %d",
                        )
                        _PR_DATE_FMTS_DMY = (
                            "%Y-%m-%d", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S",
                            "%Y/%m/%d", "%Y.%m.%d", "%Y%m%d",
                            "%d/%m/%Y", "%d.%m.%Y", "%d-%m-%Y",
                            "%d/%m/%y", "%d.%m.%y", "%d-%m-%y",
                            "%b %d %Y", "%b %d, %Y", "%B %d %Y", "%B %d, %Y",
                            "%b %d %y", "%b %d, %y", "%B %d %y", "%B %d, %y",
                            "%d %b %Y", "%d-%b-%Y", "%d %B %Y", "%d-%B-%Y",
                            "%d %b %y", "%d-%b-%y", "%d %B %y", "%d-%B-%y",
                            "%Y-%b-%d", "%Y %b %d", "%Y-%B-%d", "%Y %B %d",
                        )
                        _PR_YM_FMTS = ("%b %Y", "%B %Y", "%b-%Y", "%B-%Y")

                        cand_date_cols: Dict[str, List[str]] = {}
                        _ds_pr_p = (staged / ds_rel).resolve() if ds_rel else None
                        _unit_col_pr = raw_truth.get("unit_column") if isinstance(raw_truth, dict) else None
                        if _ds_pr_p is not None and _ds_pr_p.exists():
                            try:
                                with _ds_pr_p.open("r", encoding="utf-8", newline="") as _fh_pr:
                                    _rdr_pr = csv.DictReader(_fh_pr)
                                    _rows_pr = list(_rdr_pr)
                                for _cn_pr in (_rdr_pr.fieldnames or []):
                                    # Inspect ALL rows across every donor (never only the first row per donor!) so retrospective
                                    # pre-preregistration rows hidden after row 1 of a multi-row donor are ALWAYS caught!
                                    _vals_pr = [
                                        str(r_p.get(_cn_pr, "")).strip()
                                        for r_p in _rows_pr
                                        if str(r_p.get(_cn_pr, "")).strip().lower() not in _PR_NA
                                    ]
                                    if _vals_pr:
                                        _all_num = all(re.fullmatch(r"[-+]?\d+(?:\.\d+)?", _v) for _v in _vals_pr)
                                        _is_compact_ymd = all(re.fullmatch(r"(?:19|20)\d{6}", _v) for _v in _vals_pr)
                                        _cn_l_pr = str(_cn_pr).lower()
                                        _is_epoch_col = (
                                            any(k_ep in _cn_l_pr for k_ep in ("date", "time", "epoch", "timestamp", "collect", "sampl", "visit", "enroll", "assay", "run"))
                                            and any(re.fullmatch(r"1\d{9}(?:\.\d+)?|1\d{12}(?:\.\d+)?", _v) for _v in _vals_pr)
                                        )
                                        if not _all_num or _is_compact_ymd or _is_epoch_col:
                                            cand_date_cols[str(_cn_pr)] = _vals_pr
                            except Exception:
                                pass
                        if not cand_date_cols:
                            t_by_col = raw_truth.get("time_values_by_col") if isinstance(raw_truth, dict) else None
                            if isinstance(t_by_col, dict):
                                for k_tc, v_tc in t_by_col.items():
                                    clean_v = [str(x).strip() for x in (v_tc or []) if str(x).strip().lower() not in _PR_NA]
                                    if clean_v:
                                        cand_date_cols[str(k_tc)] = clean_v

                        def _parse_one_pr_ord(s_tv: str, fmts_t: Tuple[str, ...]) -> Optional[int]:
                            # Strip ordinal suffixes (`November 10th, 2025` -> `November 10, 2025`)
                            s_cl = re.sub(r"\b(\d{1,2})(?:st|nd|rd|th)\b", r"\1", s_tv, flags=re.IGNORECASE).strip()
                            if re.fullmatch(r"1\d{12}(?:\.\d+)?", s_cl):
                                try:
                                    from datetime import timezone as _tz_pr
                                    ts_f = float(s_cl) / 1000.0
                                    if 1262304000.0 <= ts_f <= 2524608000.0:
                                        return _dt_pr.fromtimestamp(ts_f, tz=_tz_pr.utc).toordinal()
                                except Exception:
                                    return None
                            if re.fullmatch(r"1\d{9}(?:\.\d+)?", s_cl):
                                try:
                                    from datetime import timezone as _tz_pr
                                    ts_f = float(s_cl)
                                    if 1262304000.0 <= ts_f <= 2524608000.0:
                                        return _dt_pr.fromtimestamp(ts_f, tz=_tz_pr.utc).toordinal()
                                except Exception:
                                    return None
                            m_i = re.match(r"^(\d{4})[-/](\d{1,2})[-/](\d{1,2})(?:[T\s].*)?$", s_cl)
                            if m_i:
                                try:
                                    yr_i, mo_i, dy_i = int(m_i.group(1)), int(m_i.group(2)), int(m_i.group(3))
                                    if 1970 <= yr_i <= 2100:
                                        return _dt_pr(yr_i, mo_i, dy_i).toordinal()
                                except ValueError:
                                    return None
                            m_ym = re.fullmatch(r"(\d{4})[-/](\d{1,2})", s_cl)
                            if m_ym:
                                try:
                                    yr_i, mo_i = int(m_ym.group(1)), int(m_ym.group(2))
                                    if 1970 <= yr_i <= 2100 and 1 <= mo_i <= 12:
                                        last_d = _cal_pr.monthrange(yr_i, mo_i)[1]
                                        return _dt_pr(yr_i, mo_i, last_d).toordinal()
                                except ValueError:
                                    return None
                            m_my = re.fullmatch(r"(\d{1,2})[-/](\d{4})", s_cl)
                            if m_my:
                                try:
                                    mo_i, yr_i = int(m_my.group(1)), int(m_my.group(2))
                                    if 1970 <= yr_i <= 2100 and 1 <= mo_i <= 12:
                                        last_d = _cal_pr.monthrange(yr_i, mo_i)[1]
                                        return _dt_pr(yr_i, mo_i, last_d).toordinal()
                                except ValueError:
                                    return None
                            m_q = re.fullmatch(r"(?:(\d{4})[-/\s]*[Qq]([1-4])|[Qq]([1-4])[-/\s]*(\d{4}))", s_cl)
                            if m_q:
                                try:
                                    yr_i = int(m_q.group(1) or m_q.group(4))
                                    q_i = int(m_q.group(2) or m_q.group(3))
                                    if 1970 <= yr_i <= 2100:
                                        mo_end = q_i * 3
                                        last_d = _cal_pr.monthrange(yr_i, mo_end)[1]
                                        return _dt_pr(yr_i, mo_end, last_d).toordinal()
                                except ValueError:
                                    return None
                            m_w = re.fullmatch(r"(\d{4})-?[Ww](\d{1,2})", s_cl)
                            if m_w:
                                try:
                                    yr_i, wk_i = int(m_w.group(1)), int(m_w.group(2))
                                    if 1970 <= yr_i <= 2100 and 1 <= wk_i <= 53:
                                        return _dt_pr.fromisocalendar(yr_i, wk_i, 7).toordinal()
                                except ValueError:
                                    return None
                            for pfmt in fmts_t:
                                try:
                                    dt_v = _dt_pr.strptime(s_cl, pfmt)
                                    if 1970 <= dt_v.year <= 2100:
                                        return dt_v.toordinal()
                                except ValueError:
                                    continue
                            for yfmt in _PR_YM_FMTS:
                                try:
                                    dt_v = _dt_pr.strptime(s_cl, yfmt)
                                    if 1970 <= dt_v.year <= 2100:
                                        last_d = _cal_pr.monthrange(dt_v.year, dt_v.month)[1]
                                        return _dt_pr(dt_v.year, dt_v.month, last_d).toordinal()
                                except ValueError:
                                    continue
                            return None

                        _PR_DATE_LIKE_CELL_RE = re.compile(
                            r"^(?:\d{4}[-/.]\d{1,2}[-/.]\d{1,2}|\d{1,2}[-/.]\d{1,2}[-/.]\d{2,4}|(?:19|20)\d{6}|1\d{9}(?:\.\d+)?|1\d{12}(?:\.\d+)?|\d{4}[-/]\d{1,2}|\d{1,2}[-/]\d{4}|\d{4}[-/\s]*[Qq][1-4]|[Qq][1-4][-/\s]*\d{4}|\d{4}-?[Ww]\d{1,2}|(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-]+\d|\d{1,2}(?:st|nd|rd|th)?[\s\-]+(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec))",
                            re.IGNORECASE,
                        )
                        def _parse_pr_ords(vals_l: List[str], fmts_t: Tuple[str, ...]) -> Optional[List[int]]:
                            ords_out: List[int] = []
                            n_date_like = 0
                            for tv in vals_l:
                                s_tv = str(tv).strip()
                                if not s_tv or s_tv.lower() in _PR_NA:
                                    continue
                                is_dl = bool(_PR_DATE_LIKE_CELL_RE.match(s_tv))
                                if is_dl:
                                    n_date_like += 1
                                ov = _parse_one_pr_ord(s_tv, fmts_t)
                                if ov is not None:
                                    ords_out.append(ov)
                                elif is_dl:
                                    # Consistent column-level parsing: if a clearly date-like cell fails this
                                    # MDY/DMY format family (e.g. `20/01/2026` under MDY), reject the whole family!
                                    return None
                            if n_date_like >= 1 and len(ords_out) >= 1:
                                return ords_out
                            return None

                        for tcol_nm, tvals in cand_date_cols.items():
                            tc_low = str(tcol_nm).lower()
                            has_study_coll = any(tok in tc_low for tok in _PR_STUDY_COLL_TOKS)
                            if any(tok in tc_low for tok in _PR_HIST_BIRTH):
                                continue
                            if any(tok in tc_low for tok in _PR_HIST_ALWAYS) and not has_study_coll:
                                continue
                            if any(tok in tc_low for tok in _PR_HIST_SOFT) and not has_study_coll:
                                continue
                            valid_interps: List[List[int]] = []
                            for fmts_cand in (_PR_DATE_FMTS_MDY, _PR_DATE_FMTS_DMY):
                                p_ords = _parse_pr_ords(tvals, fmts_cand)
                                if p_ords:
                                    valid_interps.append(p_ords)
                            if valid_interps and all(
                                sum(1 for o_v in p_ords if o_v < commit_ord) >= 1
                                for p_ords in valid_interps
                            ):
                                p0 = valid_interps[0]
                                n_pre = sum(1 for o_v in p0 if o_v < commit_ord)
                                retro_violation = True
                                checks["prereg_prospective_violation"] = (
                                    f"PROSPECTIVE_POST_PREREG violated: column {tcol_nm!r} has {n_pre}/{len(p0)} "
                                    f"unit calendar dates strictly predating commitment_receipt committed_at_utc={c_utc!r}"
                                )
                                break
                            elif not valid_interps:
                                # Fail-closed against poison-pill/mixed-format cells: if date-like cells exist
                                # and neither strict family parsed the whole column, check per-cell unambiguous dates!
                                _mixed_pre = 0
                                _mixed_tot = 0
                                for tv_m in tvals:
                                    s_m = str(tv_m).strip()
                                    if not s_m or s_m.lower() in _PR_NA:
                                        continue
                                    o_mdy = _parse_one_pr_ord(s_m, _PR_DATE_FMTS_MDY)
                                    o_dmy = _parse_one_pr_ord(s_m, _PR_DATE_FMTS_DMY)
                                    cands_m = [o for o in (o_mdy, o_dmy) if o is not None]
                                    if cands_m:
                                        _mixed_tot += 1
                                        if all(o < commit_ord for o in cands_m):
                                            _mixed_pre += 1
                                if _mixed_pre >= 1:
                                    retro_violation = True
                                    checks["prereg_prospective_violation"] = (
                                        f"PROSPECTIVE_POST_PREREG violated (mixed/malformed date column): column {tcol_nm!r} "
                                        f"has {_mixed_pre}/{_mixed_tot} dates strictly predating committed_at_utc={c_utc!r}"
                                    )
                                    break
                if retro_violation:
                    err_codes.append(ERR_PREREG_DEVIATION_DOWNGRADE)
                    ceiling = "REJECTED"
                else:
                    ceiling = "CONFIRMATORY_REPRODUCED_ON_COHORT"

        if isinstance(formalization, dict):
            _f_stmt_b = str(formalization.get("statement_representation") or "").strip()
            _f_sha_b = formalization.get("statement_canonical_sha256")
            if _f_stmt_b and _f_sha_b is not None:
                _c_stmt_b = _f_stmt_b[len("PP_ALL:"):].strip() if _f_stmt_b.startswith("PP_ALL:") else _f_stmt_b
                if str(_f_sha_b).strip() != sha256_text(_c_stmt_b):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks["formalization_binding_error"] = "Formalization statement_canonical_sha256 mismatch"
            if _f_stmt_b and "formalization_binding_error" not in checks and raw_truth is not None:
                _m_ep_pin = re.search(r"(?:ENDPOINT|OUTCOME|GENE)\s*:\s*([A-Za-z_][A-Za-z0-9_.\-]*)", _f_stmt_b, re.IGNORECASE)
                if _m_ep_pin:
                    _ep_want = _m_ep_pin.group(1).strip().lower()
                    _ep_have = {str(c).lower() for c in (raw_truth.get("endpoint_columns") or [])}
                    if _ep_have and _ep_want not in _ep_have:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["formalization_binding_error"] = (
                            f"Formalization pinned endpoint `{_m_ep_pin.group(1)}` missing from CSV endpoints {sorted(_ep_have)}"
                        )

        err_codes = unique_error_codes(err_codes)
        status = "SANDBOX_VIOLATION" if ERR_SANDBOX_VIOLATION in err_codes else ("REJECTED" if err_codes else "VERIFIED")
        if err_codes:
            ceiling = "REJECTED"
        if last_sbx is None:
            last_sbx = make_static_reject_sandbox_result(cfg, reason="; ".join(err_codes) or "no execution")

        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="bio-hierarchy-stats-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=last_sbx,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes,
            machine_checks=checks, verifier_challenge_seeds=challenge_seeds,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)


# ===========================================================================
# 5. Category 5 — B6/E6 OCI-Isolated ETL + Table-Verified Layer-B + Normative Firewall
# ===========================================================================

