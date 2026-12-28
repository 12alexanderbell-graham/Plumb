"""Empirical, engineering, economic, political, and social inquiry verifier (B6/E6).

Enforces the three-layer firewall (isolated Layer-A ETL, independent Layer-B recomputation
via `b6e6_causal.py`, and Layer-C normative value separation).
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)

from .b6e6_causal import (  # noqa: F401
    _B6E6_CANONICAL_OUTCOME_NAMES, _B6E6_EXCLUDED_OUTCOME_COLS, _csv_rows_to_bytes_generic,
    _select_b6e6_outcome_column, _validate_engineering_doc_file, _verify_b6e6_analysis_table_causal,
    resolve_causal_columns,
)

def verify_b6e6_artifact(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    stage0_receipt: Optional[Dict[str, Any]] = None,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
    prefer_oci: bool = True,
) -> Dict[str, Any]:
    """Verify B6/E6 Three-Layer Firewall with OCI-isolated Layer-A ETL & table-verified Layer-B."""
    di = artifact["domain_input"]
    cfg = SandboxConfig(cpu_limit_sec=25, wall_timeout_sec=90, memory_limit_mb=512, prefer_oci=prefer_oci)

    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=exc.message)
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="b6e6-etl-causal-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        err_codes: List[str] = []
        checks: Dict[str, Any] = {"inquiry_subdomain": di["inquiry_subdomain"], "layer_a_etl": []}
        last_sbx: Optional[SandboxResult] = None
        use_oci = prefer_oci and oci_runtime_status(cfg.oci_image)[0]

        # Layer A: OCI-isolated (or strict Seatbelt) raw -> table ETL EXCLUDING analysis_table_path!
        first_table_rel: Optional[str] = None
        for ds in di["layer_a_primary_measurements"]["datasets"]:
            tbl_rel = ds["analysis_table_path"]
            if first_table_rel is None:
                first_table_rel = tbl_rel
            tbl_p = (staged / tbl_rel).resolve()
            expected_sha = sha256_file(tbl_p)
            etl_stage = verify_and_materialize_artifact(artifact, artifact_root, exclude_paths=[tbl_rel])
            tmp_out = Path(tempfile.mkdtemp(prefix="plumb_etl_out_"))
            try:
                out_tbl = tmp_out / "reproduced_table.out"
                if use_oci:
                    sbx = run_in_oci_container(
                        ["python3", f"/work/{ds['etl_script_path']}", f"/work/{ds['raw_bytes_path']}", "/out/reproduced_table.out"],
                        ro_work_dir=etl_stage,
                        rw_out_dir=tmp_out,
                        config=cfg,
                    )
                else:
                    raw_p = (etl_stage / ds["raw_bytes_path"]).resolve()
                    etl_p = (etl_stage / ds["etl_script_path"]).resolve()
                    sbx = run_sandboxed(
                        [sys.executable, str(etl_p), str(raw_p), str(out_tbl)],
                        cwd=etl_stage,
                        config=cfg,
                        ephemeral_tmp=tmp_out,
                        allowed_ro_dirs=[etl_stage],
                    )
                last_sbx = sbx
                if sbx.escape_violations_detected:
                    err_codes.append(ERR_SANDBOX_VIOLATION)
                    break
                if sbx.exit_code != 0 or out_tbl.is_symlink() or not out_tbl.is_file():
                    err_codes.append(ERR_SANDBOX_VIOLATION if out_tbl.is_symlink() else ERR_ETL_GAP)
                    checks["layer_a_etl"].append({
                        "dataset_id": ds["dataset_id"],
                        "ok": False,
                        "isolation_mechanism": sbx.isolation_mechanism,
                        "stderr": (
                            "Symlink rejected in ETL output"
                            if out_tbl.is_symlink()
                            else ("ETL output is not a regular file" if out_tbl.exists() else sbx.stderr[-300:])
                        ),
                    })
                else:
                    # Defense-in-depth O_NOFOLLOW hash read (closes !)
                    h_repro = hashlib.sha256()
                    fd_out = os.open(str(out_tbl), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
                    try:
                        while True:
                            chunk = os.read(fd_out, 65536)
                            if not chunk:
                                break
                            h_repro.update(chunk)
                    finally:
                        os.close(fd_out)
                    repro_sha = h_repro.hexdigest()
                    ok = repro_sha == expected_sha
                    etl_raw_responsive = True
                    # Three-input raw sensitivity check:
                    # Probe 1: emptied `raw_bytes_path` (`b""`).
                    # Probe 2: non-empty value-perturbed `raw_bytes_path` (preserving CSV headers/line count & non-zero file size!).
                    # Defeats hardcoded ETL scripts that gate on `assert os.path.getsize(sys.argv[1]) > 0` before emitting a hardcoded table!
                    raw_size_bytes = (etl_stage / ds["raw_bytes_path"]).stat().st_size
                    if raw_size_bytes <= 0:
                        ok = False
                        etl_raw_responsive = False
                    if ok and raw_size_bytes > 0:
                        orig_raw_bytes = (etl_stage / ds["raw_bytes_path"]).read_bytes()

                        def _make_nonempty_perturbed_raw(rb: bytes) -> bytes:
                            try:
                                txt_r = rb.decode("utf-8")
                                lines_r = txt_r.splitlines(keepends=True)
                                if len(lines_r) >= 2:
                                    hdr_r = lines_r[0]
                                    body_r = "".join(lines_r[1:])
                                    # Perturb numeric digits in body rows (`0`->`7`, other digits `(d+3)%10` avoiding leading-zero collapse)
                                    body_p = re.sub(
                                        r"(?<![A-Za-z_])(\d)",
                                        lambda m: str(((int(m.group(1)) + 3) % 9) + 1),
                                        body_r,
                                    )
                                    if body_p != body_r:
                                        return (hdr_r + body_p).encode("utf-8")
                            except UnicodeDecodeError:
                                pass
                            ba = bytearray(rb)
                            for idx_b in range(min(len(ba), 64), len(ba)):
                                ba[idx_b] ^= 0x15
                            if bytes(ba) == rb and len(ba) > 0:
                                ba[-1] ^= 0xFF
                            return bytes(ba)

                        def _make_cell_perturbed_raw(rb: bytes) -> bytes:
                            try:
                                txt_r = rb.decode("utf-8")
                                lines_r = txt_r.splitlines(keepends=True)
                                if len(lines_r) >= 2:
                                    last_ln = lines_r[-1]
                                    eol = "\r\n" if last_ln.endswith("\r\n") else ("\n" if last_ln.endswith("\n") else "")
                                    core_ln = last_ln[: len(last_ln) - len(eol)] if eol else last_ln
                                    cells_ln = core_ln.split(",")
                                    for ci in range(len(cells_ln) - 1, -1, -1):
                                        cs = cells_ln[ci].strip()
                                        try:
                                            fv = float(cs)
                                            if cs not in ("0", "1"):
                                                cells_ln[ci] = (str(int(cs) + 1) if re.fullmatch(r"[-+]?\d+", cs) else f"{fv + 1.25:.4f}")
                                                cand_b = ("".join(lines_r[:-1]) + ",".join(cells_ln) + eol).encode("utf-8")
                                                if cand_b != rb:
                                                    return cand_b
                                        except ValueError:
                                            continue
                            except UnicodeDecodeError:
                                pass
                            return _make_nonempty_perturbed_raw(rb)

                        saw_changed_nonempty_output = False
                        probes_to_run: List[Tuple[str, bytes]] = [
                            ("empty", b""),
                            ("cell_perturbed", _make_cell_perturbed_raw(orig_raw_bytes)),
                        ]
                        val_pert_b = _make_nonempty_perturbed_raw(orig_raw_bytes)
                        if val_pert_b != probes_to_run[-1][1]:
                            probes_to_run.append(("value_perturbed", val_pert_b))
                        for _probe_lbl, _probe_bytes in probes_to_run:
                            pert_stage = verify_and_materialize_artifact(artifact, artifact_root, exclude_paths=[tbl_rel])
                            pert_out_dir = Path(tempfile.mkdtemp(prefix=f"plumb_etl_{_probe_lbl}_"))
                            try:
                                pert_raw_p = (pert_stage / ds["raw_bytes_path"]).resolve()
                                pert_raw_p.write_bytes(_probe_bytes)
                                pert_out_tbl = pert_out_dir / "reproduced_table_pert.out"
                                if use_oci:
                                    sbx_p = run_in_oci_container(
                                        ["python3", f"/work/{ds['etl_script_path']}", f"/work/{ds['raw_bytes_path']}", "/out/reproduced_table_pert.out"],
                                        ro_work_dir=pert_stage,
                                        rw_out_dir=pert_out_dir,
                                        config=cfg,
                                    )
                                else:
                                    sbx_p = run_sandboxed(
                                        [sys.executable, str((pert_stage / ds["etl_script_path"]).resolve()), str(pert_raw_p), str(pert_out_tbl)],
                                        cwd=pert_stage,
                                        config=cfg,
                                        ephemeral_tmp=pert_out_dir,
                                        allowed_ro_dirs=[pert_stage],
                                    )
                                if sbx_p.exit_code == 0 and pert_out_tbl.is_file() and not pert_out_tbl.is_symlink():
                                    pert_sha = sha256_file(pert_out_tbl)
                                    if pert_sha == expected_sha:
                                        etl_raw_responsive = False
                                        ok = False
                                        break
                                    if _probe_lbl != "empty" and pert_out_tbl.stat().st_size > 0:
                                        saw_changed_nonempty_output = True
                            finally:
                                shutil.rmtree(pert_stage, ignore_errors=True)
                                shutil.rmtree(pert_out_dir, ignore_errors=True)
                        if ok and not saw_changed_nonempty_output:
                            etl_raw_responsive = False
                            ok = False
                    if not ok:
                        err_codes.append(ERR_ETL_GAP)
                    checks["layer_a_etl"].append({
                        "dataset_id": ds["dataset_id"],
                        "ok": ok,
                        "isolation_mechanism": sbx.isolation_mechanism,
                        "expected_sha256": expected_sha,
                        "reproduced_sha256": repro_sha,
                        "analysis_table_isolated_during_etl": True,
                        "raw_bytes_responsive": etl_raw_responsive,
                    })
            finally:
                shutil.rmtree(etl_stage, ignore_errors=True)
                shutil.rmtree(tmp_out, ignore_errors=True)

        # Layer B: Domain-authentic branch checks (passing --table AND cross-checking analysis_table.csv!)
        lb = di["layer_b_analysis_branch"]
        bkind = lb["branch_kind"]
        checks["layer_b_branch_kind"] = bkind
        engine_name = "b6e6-etl-causal-verifier"
        ceiling = "DESCRIPTIVELY_MEASURED"
        tbl_cli_arg = (f"/work/{first_table_rel}" if use_oci else str((staged / first_table_rel).resolve())) if first_table_rel else ""
        tbl_env = {"OPENCLOSE_ANALYSIS_TABLE": tbl_cli_arg} if tbl_cli_arg else None
        tbl_args = ["--table", tbl_cli_arg] if tbl_cli_arg else []

        if bkind == "DESCRIPTIVE_SURVEY_MEASUREMENT":
            desc_rel = lb["weighting_and_nonresponse_script_path"]
            sbx = _run_untrusted_python(
                desc_rel, tbl_args,
                staged=staged, cfg=cfg, extra_env=tbl_env, use_oci=prefer_oci,
            )
            last_sbx = sbx
            if sbx.escape_violations_detected:
                err_codes.append(ERR_SANDBOX_VIOLATION)
            elif sbx.exit_code != 0:
                err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
            else:
                try:
                    desc_out = json.loads(s_lines[-1]) if (s_lines := sbx.stdout.strip().splitlines()) else None
                    if not isinstance(desc_out, dict):
                        raise ValueError("Descriptive script must emit a JSON object")
                except Exception as exc:
                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                    checks["descriptive_parse_error"] = str(exc)
                    desc_out = None
                if desc_out is not None:
                    checks["descriptive_output"] = desc_out
                    if first_table_rel:
                        try:
                            with (staged / first_table_rel).open("r", encoding="utf-8", newline="") as f:
                                d_reader = csv.DictReader(f)
                                d_fields = list(d_reader.fieldnames or [])
                                t_rows = list(d_reader)
                        except Exception as exc:
                            err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                            checks["descriptive_table_error"] = f"Failed reading descriptive table: {exc}"
                            d_fields, t_rows = [], []
                        if len(t_rows) < 2:
                            err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                        else:
                            raw_nr = desc_out.get("n_rows")
                            nr_ok = isinstance(raw_nr, int) and (not isinstance(raw_nr, bool)) and raw_nr == len(t_rows)
                            est_keys = [
                                k for k, v in desc_out.items()
                                if k != "n_rows" and isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(float(v))
                            ]
                            if not nr_ok:
                                err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                checks["descriptive_table_mismatch"] = (
                                    f"Descriptive script must emit exact integer n_rows={len(t_rows)} matching analysis_table.csv"
                                )
                            elif not est_keys:
                                err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                checks["descriptive_table_mismatch"] = (
                                    "Descriptive script must emit at least one finite numeric measurement estimate alongside n_rows"
                                )
                            else:
                                # Pass v8 C6 + Pass v9 H4 + Pass v10 E2/E4-FP:
                                # Separate shift-invariant dispersion/meta keys (`std_error`, `se`, `sd`, `variance`, ...)
                                # and bounded proportion/rate keys (`proportion`, `rate`, `prevalence`, ...) from location/
                                # estimate keys (including ANY custom estimate key like `survey_stat`!).
                                # 1. Range-check ALL location/custom estimate keys against table numeric column ranges (kills S8-A4!).
                                # 2. Range-check proportion/rate keys against [0, 1] (or [0, 100] for pct).
                                # 3. Never require shift-invariant `std_error` to shift by >= 10.0 on +50.0, and use binary
                                # flip perturbation for binary-proportion tables (fixes S8-POS6b FP!).
                                d_oc, d_num_cols = _select_b6e6_outcome_column(d_fields, t_rows)
                                _DESC_DISP_META_KEYS = {
                                    "std_error", "standard_error", "std_err", "stderr", "se", "sem",
                                    "sd", "std", "stdev", "std_dev", "standard_deviation",
                                    "variance", "var", "rmse", "mae", "cv", "iqr", "mad",
                                    "ci_width", "half_width", "margin_of_error", "moe", "df",
                                    "n", "count", "n_eff", "ess", "effective_sample_size",
                                    "deff", "design_effect", "r2", "r_squared", "r2_adj", "adj_r2",
                                    "p_value", "pvalue", "response_rate", "nonresponse_rate",
                                    "weight_sum", "sum_weights",
                                }
                                _DESC_PROP_KEYS = {
                                    "proportion", "prop", "rate", "prevalence", "share", "fraction",
                                    "probability", "prob", "pct", "percent", "percentage",
                                }
                                prop_keys = [k for k in est_keys if k.lower() in _DESC_PROP_KEYS]
                                loc_keys = [
                                    k for k in est_keys
                                    if k.lower() not in _DESC_DISP_META_KEYS and k.lower() not in _DESC_PROP_KEYS
                                ]
                                d_col_ranges: List[Tuple[str, float, float]] = []
                                for nc in d_num_cols:
                                    vs = [float(r[nc]) for r in t_rows]
                                    if vs:
                                        d_col_ranges.append((nc, min(vs), max(vs)))
                                range_ok = bool(loc_keys or prop_keys)
                                if not range_ok:
                                    checks["descriptive_table_mismatch"] = (
                                        "Descriptive script must emit at least one location or proportion point estimate (not dispersion/meta only)"
                                    )
                                if range_ok and d_col_ranges and loc_keys:
                                    for lk in loc_keys:
                                        lv = float(desc_out[lk])
                                        in_any = any(
                                            (lo - max(1e-6, 0.5 * (hi - lo), 0.1 * abs(lo)) <= lv <= hi + max(1e-6, 0.5 * (hi - lo), 0.1 * abs(hi)))
                                            for _, lo, hi in d_col_ranges
                                        )
                                        if not in_any:
                                            range_ok = False
                                            checks["descriptive_table_mismatch"] = (
                                                f"Descriptive estimate {lk}={lv} is inconsistent with all numeric column ranges in analysis_table.csv"
                                            )
                                            break
                                if range_ok and prop_keys:
                                    for pk in prop_keys:
                                        pv = float(desc_out[pk])
                                        hi_p = 100.0 if ("pct" in pk.lower() or "percent" in pk.lower()) else 1.0
                                        if not (-1e-6 <= pv <= hi_p + 1e-6):
                                            range_ok = False
                                            checks["descriptive_table_mismatch"] = (
                                                f"Descriptive proportion {pk}={pv} out of valid range [0, {hi_p}]"
                                            )
                                            break
                                if not range_ok:
                                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                else:
                                    row_pert = t_rows[:-1] if len(t_rows) >= 3 else (list(t_rows) + [dict(t_rows[-1])])
                                    row_pert_bytes = _csv_rows_to_bytes_generic(d_fields, row_pert)
                                    shift_targets_d = [d_oc] if d_oc else d_num_cols
                                    # Detect binary {0,1} outcome column when testing proportion-only descriptive scripts!
                                    is_binary_prop_only = False
                                    if (not loc_keys) and prop_keys and shift_targets_d:
                                        t_vals_0 = [float(r[shift_targets_d[0]]) for r in t_rows]
                                        if all(v in (0.0, 1.0) for v in t_vals_0):
                                            is_binary_prop_only = True
                                    shift_rows_d: List[Dict[str, Any]] = []
                                    if is_binary_prop_only:
                                        n_flip = max(2, int(round(0.4 * len(t_rows))))
                                        for idx_d, rr in enumerate(t_rows):
                                            nr_d = dict(rr)
                                            if idx_d < n_flip:
                                                sc_col = shift_targets_d[0]
                                                nr_d[sc_col] = "0" if float(nr_d[sc_col]) >= 0.5 else "1"
                                            shift_rows_d.append(nr_d)
                                    else:
                                        for rr in t_rows:
                                            nr_d = dict(rr)
                                            for sc_col in shift_targets_d:
                                                nr_d[sc_col] = f"{float(nr_d[sc_col]) + 50.0:.6f}"
                                            shift_rows_d.append(nr_d)
                                    shift_d_bytes = _csv_rows_to_bytes_generic(d_fields, shift_rows_d)

                                    sd_miss, sd_rows, sd_shft = _run_challenges_batch_with_same_basename(
                                        staged=staged, target_rel=first_table_rel,
                                        specs=[(desc_rel, None), (desc_rel, row_pert_bytes), (desc_rel, shift_d_bytes)],
                                        build_args=lambda p_arg: ["--table", p_arg],
                                        cfg=cfg,
                                        build_env=lambda p_arg: {"OPENCLOSE_ANALYSIS_TABLE": p_arg},
                                        use_oci=prefer_oci,
                                        max_workers=3,
                                    )
                                    if sd_miss.escape_violations_detected:
                                        err_codes.append(ERR_SANDBOX_VIOLATION)
                                    elif sd_miss.exit_code == 0:
                                        err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                        checks["descriptive_challenge_error"] = "Descriptive script succeeded when --table was absent (zero-data-read spoof rejected)"
                                    else:
                                        if any(s.escape_violations_detected for s in (sd_rows, sd_shft)):
                                            err_codes.append(ERR_SANDBOX_VIOLATION)
                                        elif sd_rows.exit_code != 0 or sd_shft.exit_code != 0:
                                            err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                            checks["descriptive_challenge_error"] = "Descriptive script failed on verifier perturbed --table"
                                        else:
                                            try:
                                                out_dr = json.loads(sd_rows.stdout.strip().splitlines()[-1])
                                                out_ds = json.loads(sd_shft.stdout.strip().splitlines()[-1])
                                                dr_nr_ok = isinstance(out_dr.get("n_rows"), int) and not isinstance(out_dr.get("n_rows"), bool) and out_dr["n_rows"] == len(row_pert)
                                                if loc_keys:
                                                    est_shifted = all(
                                                        k in out_ds and isinstance(out_ds[k], (int, float)) and not isinstance(out_ds[k], bool)
                                                        and abs(float(out_ds[k]) - float(desc_out[k])) >= 10.0
                                                        for k in loc_keys
                                                    )
                                                else:
                                                    est_shifted = bool(prop_keys) and all(
                                                        k in out_ds and isinstance(out_ds[k], (int, float)) and not isinstance(out_ds[k], bool)
                                                        and abs(float(out_ds[k]) - float(desc_out[k])) >= (5.0 if ("pct" in k.lower() or "percent" in k.lower()) else 0.05)
                                                        for k in prop_keys
                                                    )
                                                checks["descriptive_responsiveness"] = {
                                                    "missing_table_failed": True,
                                                    "row_count_responsive": dr_nr_ok,
                                                    "value_shift_responsive": est_shifted,
                                                }
                                                if not (dr_nr_ok and est_shifted):
                                                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                                    checks["descriptive_challenge_error"] = (
                                                        "Descriptive script ignored verifier perturbed --table on reported estimates (hardcoded/dummy-key spoof rejected)"
                                                    )
                                            except Exception as exc:
                                                err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                                checks["descriptive_challenge_error"] = f"Malformed descriptive challenge JSON: {exc}"
            ceiling = "DESCRIPTIVELY_MEASURED"

        elif bkind == "CAUSAL_IDENTIFICATION":
            dag_p = (staged / lb["causal_dag_or_equations_path"]).resolve()
            if not dag_p.exists() or dag_p.stat().st_size == 0 or not lb.get("untestable_identifying_assumptions"):
                err_codes.append(ERR_UNDECLARED_CAUSAL_ASSUMPTION)
            s_diag, s_mv = _run_scripts_batch(
                staged=staged,
                script_specs=[
                    (lb["design_diagnostics_script_path"], tbl_args, tbl_env),
                    (lb["multiverse_script_path"], tbl_args, tbl_env),
                ],
                cfg=cfg,
                use_oci=prefer_oci,
                max_workers=2,
            )
            last_sbx = s_mv if (s_mv.escape_violations_detected or s_mv.exit_code != 0) else s_diag
            if s_diag.escape_violations_detected or s_mv.escape_violations_detected:
                err_codes.append(ERR_SANDBOX_VIOLATION)
            elif s_diag.exit_code != 0 or s_mv.exit_code != 0:
                err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
            else:
                try:
                    d_lines = s_diag.stdout.strip().splitlines()
                    m_lines = s_mv.stdout.strip().splitlines()
                    diag_out = json.loads(d_lines[-1]) if d_lines else None
                    mv_out = json.loads(m_lines[-1]) if m_lines else None
                    if not isinstance(diag_out, dict) or not isinstance(mv_out, dict):
                        raise ValueError("Causal scripts must emit JSON objects")
                except Exception as exc:
                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                    checks["causal_parse_error"] = str(exc)
                    diag_out, mv_out = None, None
                if diag_out is not None and mv_out is not None:
                    checks["design_diagnostics"] = diag_out
                    checks["multiverse_sensitivity"] = mv_out
                    strat = str(lb.get("identification_strategy", "")).upper()
                    # Bind required diagnostic metric strictly to identification_strategy,
                    # reject JSON booleans (`isinstance(v, bool)`), and enforce valid p-value range `[0.05, 1.0]`.
                    def _strict_float(val: Any) -> float:
                        if isinstance(val, bool) or not isinstance(val, (int, float)):
                            raise ValueError(f"Expected non-boolean number, got {val!r}")
                        fv = float(val)
                        if not math.isfinite(fv):
                            raise ValueError(f"Non-finite metric {val!r}")
                        return fv

                    diag_numeric_ok = False
                    mv_ok = False
                    try:
                        if "DIFF_IN_DIFF" in strat or "EVENT_STUDY" in strat:
                            if "pretrend_f_pvalue" in diag_out:
                                pv = _strict_float(diag_out["pretrend_f_pvalue"])
                                diag_numeric_ok = 0.05 <= pv <= 1.0
                        elif "IV" in strat or "INSTRUMENT" in strat:
                            if "first_stage_f" in diag_out:
                                fstat = _strict_float(diag_out["first_stage_f"])
                                diag_numeric_ok = fstat >= 10.0
                        elif "RDD" in strat or "DISCONTINUITY" in strat:
                            if "mccrary_pvalue" in diag_out:
                                pv = _strict_float(diag_out["mccrary_pvalue"])
                                diag_numeric_ok = 0.05 <= pv <= 1.0
                        elif "RCT" in strat or "RANDOM" in strat or "MATCH" in strat:
                            if "balance_smd_max" in diag_out:
                                smd = _strict_float(diag_out["balance_smd_max"])
                                diag_numeric_ok = 0.0 <= smd <= 0.1
                        else:
                            if "pretrend_f_pvalue" in diag_out:
                                pv = _strict_float(diag_out["pretrend_f_pvalue"])
                                diag_numeric_ok = 0.05 <= pv <= 1.0
                            elif "first_stage_f" in diag_out:
                                fstat = _strict_float(diag_out["first_stage_f"])
                                diag_numeric_ok = fstat >= 10.0
                            elif "balance_smd_max" in diag_out:
                                smd = _strict_float(diag_out["balance_smd_max"])
                                diag_numeric_ok = 0.0 <= smd <= 0.1
                            elif "mccrary_pvalue" in diag_out:
                                pv = _strict_float(diag_out["mccrary_pvalue"])
                                diag_numeric_ok = 0.05 <= pv <= 1.0
                        raw_specs = mv_out.get("specifications_run", 0)
                        if isinstance(raw_specs, bool):
                            raise ValueError("Boolean specifications_run forbidden")
                        mv_specs = int(raw_specs)
                        mv_ok = mv_specs >= 2
                        if "DIFF_IN_DIFF" in strat:
                            mv_ok = mv_ok and ("att_min" in mv_out and "att_max" in mv_out)
                        if "att_min" in mv_out and "att_max" in mv_out:
                            lo_a, hi_a = _strict_float(mv_out["att_min"]), _strict_float(mv_out["att_max"])
                            mv_ok = mv_ok and lo_a <= hi_a
                    except (TypeError, ValueError) as exc:
                        checks["causal_metric_type_error"] = str(exc)
                        diag_numeric_ok = False
                        mv_ok = False
                    if (diag_out.get("diagnostics_passed") is False) or not diag_numeric_ok or not mv_ok:
                        err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                    # Independent raw-table cross-check across primary AND secondary datasets!
                    if first_table_rel:
                        # Ground conceptual DAG vocabulary strictly from authoritative Question/Formalization text
                        # and raw CSV headers (NEVER from author-controlled `json.dumps(di)` keys or `assumptions_ledger`!).
                        _ctx_stop_b6 = {
                            "the", "and", "for", "with", "from", "into", "that", "this", "have", "has", "was", "were",
                            "are", "not", "but", "can", "may", "will", "all", "any", "its", "our", "their", "been",
                            "path", "mode", "file", "data", "table", "json", "csv", "spec", "true", "false", "none",
                            "null", "type", "name", "value", "text", "id", "status", "open", "closed", "version",
                        }
                        _ctx_vocab_b6: Set[str] = set()
                        if isinstance(question, dict) and question.get("verbatim_text"):
                            _ctx_vocab_b6.update(
                                w.lower()
                                for w in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(question["verbatim_text"]))
                                if len(w) >= 2 and w.lower() not in _ctx_stop_b6
                            )
                        if isinstance(formalization, dict) and formalization.get("statement_representation"):
                            _ctx_vocab_b6.update(
                                w.lower()
                                for w in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(formalization["statement_representation"]))
                                if len(w) >= 2 and w.lower() not in _ctx_stop_b6
                            )
                        for _ds_v in (di.get("layer_a_primary_measurements") or {}).get("datasets") or []:
                            _raw_rp = _ds_v.get("raw_bytes_path")
                            if _raw_rp and (staged / _raw_rp).is_file():
                                try:
                                    with (staged / _raw_rp).open("r", encoding="utf-8", errors="ignore") as _rf_h:
                                        _r_hdr = _rf_h.readline()
                                        _ctx_vocab_b6.update(
                                            w.lower() for w in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _r_hdr)
                                            if len(w) >= 2 and w.lower() not in _ctx_stop_b6
                                        )
                                except Exception:
                                    pass
                        _req_nonempty_dag = True
                        tbl_ok, tbl_info = _verify_b6e6_analysis_table_causal(
                            (staged / first_table_rel).resolve(),
                            diag_out,
                            mv_out,
                            identification_strategy=strat,
                            dag_path=dag_p,
                            require_nonempty_dag=_req_nonempty_dag,
                            context_vocab=_ctx_vocab_b6,
                        )
                        extra_ds_checks: List[Dict[str, Any]] = []
                        for _extra_ds in (di["layer_a_primary_measurements"]["datasets"] or [])[1:]:
                            _ex_rel = _extra_ds.get("analysis_table_path")
                            if _ex_rel and _ex_rel != first_table_rel and (staged / _ex_rel).is_file():
                                _ok_ex, _inf_ex = _verify_b6e6_analysis_table_causal(
                                    (staged / _ex_rel).resolve(),
                                    diag_out,
                                    mv_out,
                                    identification_strategy=strat,
                                    dag_path=dag_p,
                                    require_nonempty_dag=_req_nonempty_dag,
                                    context_vocab=_ctx_vocab_b6,
                                )
                                extra_ds_checks.append({"dataset_id": _extra_ds.get("dataset_id"), "ok": _ok_ex, "info": _inf_ex})
                                if not _ok_ex:
                                    tbl_ok = False
                        if extra_ds_checks:
                            tbl_info = {**tbl_info, "secondary_dataset_crosschecks": extra_ds_checks}
                        checks["verifier_table_crosscheck"] = tbl_info
                        if not tbl_ok:
                            err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                        # Pass v8 C6: Perturbed-table & missing-table responsiveness challenges on BOTH
                        # `design_diagnostics_script_path` AND `multiverse_script_path` (DiD, staggered DiD, AND non-DiD IV/RDD/RCT)!
                        if tbl_ok and ERR_WEAK_DESIGN_DIAGNOSTIC not in err_codes:
                            try:
                                with (staged / first_table_rel).open("r", encoding="utf-8", newline="") as fh_c:
                                    c_reader = csv.DictReader(fh_c)
                                    c_fields = list(c_reader.fieldnames or [])
                                    c_rows = list(c_reader)
                                _dag_cm_c: Optional[Dict[str, Any]] = None
                                if dag_p is not None and dag_p.is_file():
                                    try:
                                        _dag_cm_c = json.loads(dag_p.read_text(encoding="utf-8"))
                                    except Exception:
                                        _dag_cm_c = None
                                _res_c = resolve_causal_columns(c_fields, _dag_cm_c)
                                c_trt = (_res_c.get("treatment") or None) or next((c for c in c_fields if c.lower() in ("treated", "treatment", "treat")), None)
                                c_post = (_res_c.get("post") or None) or next((c for c in c_fields if c.lower() in ("post", "after", "period_post")), None)
                                c_per = (_res_c.get("time") or None) or next((c for c in c_fields if c.lower() in ("period", "year", "time", "t", "date")), None)
                                _sel_oc, c_num_cols = _select_b6e6_outcome_column(c_fields, c_rows)
                                c_oc = (_res_c.get("outcome") or None) or _sel_oc
                                is_did_tbl = bool(c_trt and c_post and c_oc and not _res_c.get("cohort"))
                                stag_cols = _res_c if (not is_did_tbl and "DIFF_IN_DIFF" in strat) else {}
                                is_stag_did_tbl = (not is_did_tbl) and ("DIFF_IN_DIFF" in strat) and all(
                                    bool(stag_cols.get(k)) for k in ("unit", "time", "cohort", "outcome")
                                )

                                # Helper to collect ALL finite numeric columns (for strategy-specific design columns like z, d, running_var)
                                all_num_cols_c: List[str] = []
                                for c_fn in c_fields:
                                    if c_fn.lower() in ("id", "index", "idx", "row", "run", "sample", "trial") or c_fn.lower().endswith("_id"):
                                        continue
                                    try:
                                        vs_c = [float(r[c_fn]) for r in c_rows]
                                        if vs_c and all(math.isfinite(v) for v in vs_c):
                                            all_num_cols_c.append(c_fn)
                                    except Exception:
                                        continue
                                # Strategy-specific role discovery (Pass v10 E3 + E4-FP + Pass v25 S8-/2: reuse
                                # DAG/alias-resolved IV & RDD columns so perturbations match custom column names too!)
                                is_iv_strat = ("IV" in strat or "INSTRUMENT" in strat) and not is_did_tbl
                                is_rdd_strat = ("RDD" in strat or "DISCONTINUITY" in strat) and not is_did_tbl
                                is_rct_strat = ("RCT" in strat or "RANDOM" in strat or "MATCH" in strat) and not is_did_tbl

                                iv_z_col = (
                                    tbl_info.get("verifier_iv_z_col")
                                    if tbl_info.get("verifier_iv_z_col") in c_fields
                                    else next((c for c in c_fields if c.lower() in ("z", "iv", "instrument", "encouragement", "assigned", "assignment", "lottery", "draft", "quarter", "rainfall", "distance", "judge", "voucher")), None)
                                )
                                iv_d_col = (
                                    tbl_info.get("verifier_iv_d_col")
                                    if tbl_info.get("verifier_iv_d_col") in c_fields and tbl_info.get("verifier_iv_d_col") != iv_z_col
                                    else next((c for c in c_fields if c.lower() in ("d", "treated", "treatment", "treat", "endog", "endogenous", "uptake", "takeup", "received", "schooling", "education", "educ", "attendance", "enrollment", "dosage", "exposure") and c != iv_z_col), None)
                                )
                                rdd_x_col = (
                                    tbl_info.get("verifier_rdd_run_col")
                                    if tbl_info.get("verifier_rdd_run_col") in all_num_cols_c and tbl_info.get("verifier_rdd_run_col") != c_oc
                                    else next((c for c in all_num_cols_c if c.lower() in ("running_var", "running", "forcing_var", "forcing", "x", "dist", "distance", "cutoff_dist", "score", "gpa", "income", "vote_share", "test_score") and c != c_oc), None)
                                )
                                if is_rdd_strat and rdd_x_col is None:
                                    rdd_x_col = next((c for c in all_num_cols_c if c != c_oc), None)
                                rct_t_col = next((c for c in all_num_cols_c if c.lower() in ("treated", "treatment", "treat", "arm", "group", "assigned", "z", "d") and c != c_oc), None)
                                rct_cov_cols = [c for c in all_num_cols_c if c not in (c_oc, rct_t_col)]
                                y_col_non_did = c_oc if c_oc and c_oc in all_num_cols_c else (
                                    next((c for c in reversed(all_num_cols_c) if c not in (iv_z_col, iv_d_col, rdd_x_col, rct_t_col)), None)
                                )

                                # Build diagnostics perturbation table:
                                diag_pert_rows: List[Dict[str, Any]] = []
                                if is_did_tbl:
                                    pre_pers: List[str] = []
                                    if c_per:
                                        pre_pers = sorted(
                                            {str(r[c_per]) for r in c_rows if int(float(r[c_post])) == 0},
                                            key=lambda x: float(x) if re.fullmatch(r"[-+]?\d+(?:\.\d+)?", x) else 0.0,
                                        )
                                    last_pre = pre_pers[-1] if len(pre_pers) >= 2 else None
                                    for idx_r, rr in enumerate(c_rows):
                                        nr = dict(rr)
                                        if int(float(rr[c_trt])) == 1 and int(float(rr[c_post])) == 0:
                                            if last_pre is None or str(rr[c_per]) == last_pre:
                                                nr[c_oc] = f"{float(nr[c_oc]) + 30.0 + (idx_r % 3) * 2.5:.6f}"
                                        diag_pert_rows.append(nr)
                                elif is_stag_did_tbl:
                                    # Staggered DiD: preserve integer `time` and `cohort` panel structure 100% intact;
                                    # inject pre-treatment shock ONLY into `outcome` on treated pre-periods (`0 < g` and `t < g`)!
                                    sc_t, sc_g, sc_y = stag_cols["time"], stag_cols["cohort"], stag_cols["outcome"]
                                    for idx_r, rr in enumerate(c_rows):
                                        nr = dict(rr)
                                        _raw_g = str(rr.get(sc_g, "")).strip()
                                        _gv = int(float(_raw_g)) if (_raw_g and _raw_g.upper() not in ("NA", "NAN", "NONE", "NEVER")) else 0
                                        _tv = int(float(rr[sc_t]))
                                        if _gv > 0 and _tv < _gv:
                                            nr[sc_y] = f"{float(nr[sc_y]) + 30.0 + (idx_r % 3) * 2.5:.6f}"
                                        diag_pert_rows.append(nr)
                                elif is_iv_strat and iv_z_col:
                                    # Permute Z across rows (strictly preserving binary {0,1} support!) to collapse Z->D first stage!
                                    n_cr = len(c_rows)
                                    z_orig = [r[iv_z_col] for r in c_rows]
                                    best_perm = list(range(n_cr))
                                    if iv_d_col and n_cr >= 4:
                                        def _col_to_float_vec(raw_vals: List[Any]) -> List[float]:
                                            try:
                                                return [float(v) for v in raw_vals]
                                            except Exception:
                                                uniq_s = sorted({str(v) for v in raw_vals})
                                                smap = {sv: float(idx_s) for idx_s, sv in enumerate(uniq_s)}
                                                return [smap[str(v)] for v in raw_vals]

                                        z_num_vec = _col_to_float_vec(z_orig)
                                        d_arr = np.array(_col_to_float_vec([r[iv_d_col] for r in c_rows]), dtype=float)
                                        d_c = d_arr - np.mean(d_arr)
                                        best_corr = float("inf")
                                        # Pass v21 S8-FP-2: Include block-sorted & deterministic Fisher-Yates shuffles
                                        # alongside step permutations so alternating `z = 1, 0, 1, 0, ...` (even N)
                                        # always achieves near-zero `|corr(z_p, d)|` and collapses the first-stage F-stat!
                                        cand_perms_iv: List[List[int]] = []
                                        for step in (1, 2, 3, 5, 7, max(1, n_cr // 2), max(1, n_cr // 3)):
                                            cp = [(i * step + n_cr // 2) % n_cr for i in range(n_cr)]
                                            if len(set(cp)) != n_cr:
                                                cp = [(i + step) % n_cr for i in range(n_cr)]
                                            cand_perms_iv.append(cp)
                                        cand_perms_iv.append(list(reversed(range(n_cr))))
                                        # Block-sorted Z permutation (all 0s first, all 1s second -> orthogonal to alternating d!)
                                        cand_perms_iv.append(sorted(range(n_cr), key=lambda j: z_num_vec[j]))
                                        cand_perms_iv.append(sorted(range(n_cr), key=lambda j: z_num_vec[j], reverse=True))
                                        # Deterministic Fisher-Yates shuffles
                                        for sh_i in range(16):
                                            sh_p = list(range(n_cr))
                                            random.Random(20261204 + sh_i * 97).shuffle(sh_p)
                                            cand_perms_iv.append(sh_p)
                                        for cand_p in cand_perms_iv:
                                            z_p = np.array([z_num_vec[j] for j in cand_p], dtype=float)
                                            z_c = z_p - np.mean(z_p)
                                            denom = float(np.linalg.norm(z_c) * np.linalg.norm(d_c))
                                            cc = abs(float(np.dot(z_c, d_c)) / denom) if denom > 1e-12 else 0.0
                                            if cc < best_corr:
                                                best_corr = cc
                                                best_perm = cand_p
                                    else:
                                        best_perm = list(reversed(range(n_cr)))
                                    for idx_r, rr in enumerate(c_rows):
                                        nr = dict(rr)
                                        nr[iv_z_col] = z_orig[best_perm[idx_r]]
                                        diag_pert_rows.append(nr)
                                elif is_rdd_strat and rdd_x_col:
                                    # Authentic McCrary sorting/bunching inside existing bandwidth window (keeps >=3 left & right!)
                                    xs_r = [float(r[rdd_x_col]) for r in c_rows]
                                    x_lo, x_hi = min(xs_r), max(xs_r)
                                    c_cut = 0.0 if (x_lo < 0.0 < x_hi) else sorted(xs_r)[len(xs_r) // 2]
                                    x_span = max(1e-3, x_hi - x_lo)
                                    left_idxs = [i for i, xv in enumerate(xs_r) if xv < c_cut]
                                    move_count = max(1, (len(left_idxs) - 3) // 2) if len(left_idxs) > 4 else max(0, len(left_idxs) - 2)
                                    move_set = set(left_idxs[:move_count])
                                    for idx_r, rr in enumerate(c_rows):
                                        nr = dict(rr)
                                        if idx_r in move_set:
                                            nr[rdd_x_col] = f"{c_cut + (0.015 + 0.01 * (idx_r % 5)) * x_span:.6f}"
                                        diag_pert_rows.append(nr)
                                elif is_rct_strat and rct_t_col and rct_cov_cols:
                                    # Shift treated covariates cleanly without corrupting binary treatment indicator!
                                    cov_sds: Dict[str, float] = {}
                                    for cc in rct_cov_cols:
                                        vs_cc = [float(r[cc]) for r in c_rows]
                                        mc_cc = sum(vs_cc) / len(vs_cc)
                                        sd_cc = math.sqrt(sum((v - mc_cc) ** 2 for v in vs_cc) / len(vs_cc))
                                        cov_sds[cc] = max(1.0, sd_cc)
                                    for rr in c_rows:
                                        nr = dict(rr)
                                        if float(rr[rct_t_col]) >= 0.5:
                                            for cc in rct_cov_cols:
                                                nr[cc] = f"{float(nr[cc]) + 5.0 * cov_sds[cc]:.6f}"
                                        diag_pert_rows.append(nr)
                                else:
                                    n_cr = len(c_rows)
                                    for idx_r, rr in enumerate(c_rows):
                                        nr = dict(rr)
                                        for col_i, nc in enumerate(c_num_cols):
                                            rev_val = float(c_rows[n_cr - 1 - idx_r][nc])
                                            bump = (45.0 if idx_r % 2 == 0 else -35.0) * (1.0 + 0.25 * col_i)
                                            nr[nc] = f"{rev_val + bump:.6f}"
                                        diag_pert_rows.append(nr)
                                diag_pert_bytes = _csv_rows_to_bytes_generic(c_fields, diag_pert_rows)

                                # Build multiverse & invariance perturbation tables:
                                # DiD: shift treated-post `(1,1)` rows by +10.0 -> shifts ATT by +10.0
                                # Non-DiD (IV/RDD/RCT): keep instruments/treatments/running_var 100% UNTOUCHED!
                                # * Shift-invariance table (`y -> y + 100.0`): BOTH `diag.py` (first-stage/McCrary/SMD) AND
                                # `mv.py` causal contrasts MUST be invariant to a constant shift in outcome `y`!
                                # * Homogeneity/effect-injection table:
                                # IV with `iv_d_col`: `y -> 2.0 * y + 10.0 * d` -> LATE becomes `2.0 * est + 10.0`!
                                # RCT with `rct_t_col`: `y -> 2.0 * y + 10.0 * t` -> ATE becomes `2.0 * est + 10.0`!
                                # RDD / generic: `y -> 2.0 * y` -> contrast becomes `2.0 * est` (exact homogeneity)!
                                mv_pert_rows: List[Dict[str, Any]] = []
                                y_shift_bytes: Optional[bytes] = None
                                rdd_tilt_bytes: Optional[bytes] = None
                                rdd_tilt_tol: float = 0.0
                                iv_orth_bytes: Optional[bytes] = None
                                mv_expected_mode = "did"
                                mv_expected_delta = 10.0
                                if is_did_tbl:
                                    for rr in c_rows:
                                        nr = dict(rr)
                                        if int(float(rr[c_trt])) == 1 and int(float(rr[c_post])) == 1:
                                            nr[c_oc] = f"{float(nr[c_oc]) + 10.0:.6f}"
                                        mv_pert_rows.append(nr)
                                elif is_stag_did_tbl:
                                    # Staggered DiD effect injection: shift `outcome` by `+10.0` ONLY on treated post-treatment
                                    # observations (`g > 0` and `t >= g`), shifting Callaway-Sant'Anna ATT by `+10.0` while
                                    # catching scripts that ignore `cohort` and `unit`!
                                    sc_t, sc_g, sc_y = stag_cols["time"], stag_cols["cohort"], stag_cols["outcome"]
                                    for rr in c_rows:
                                        nr = dict(rr)
                                        _raw_g = str(rr.get(sc_g, "")).strip()
                                        _gv = int(float(_raw_g)) if (_raw_g and _raw_g.upper() not in ("NA", "NAN", "NONE", "NEVER")) else 0
                                        _tv = int(float(rr[sc_t]))
                                        if _gv > 0 and _tv >= _gv:
                                            nr[sc_y] = f"{float(nr[sc_y]) + 10.0:.6f}"
                                        mv_pert_rows.append(nr)
                                elif y_col_non_did:
                                    _y_vals_chk = {float(rr[y_col_non_did]) for rr in c_rows}
                                    _y_is_binary = bool(_y_vals_chk) and _y_vals_chk.issubset({0.0, 1.0})
                                    if not _y_is_binary:
                                        y_shift_rows: List[Dict[str, Any]] = []
                                        for rr in c_rows:
                                            nr_s = dict(rr)
                                            nr_s[y_col_non_did] = f"{float(nr_s[y_col_non_did]) + 100.0:.6f}"
                                            y_shift_rows.append(nr_s)
                                        y_shift_bytes = _csv_rows_to_bytes_generic(c_fields, y_shift_rows)

                                    # Pass v17 S8-Interior-supported orthogonal-endogeneity invariance challenge for IV/2SLS!
                                    # Build `w_orth` supported on interior rows `[k:-k]` (`w[:k] = w[-k:] = 0`) and strictly
                                    # orthogonal to `[1, z, X]` on `[k:-k]` (hence ALSO on the full sample AND any <=k boundary-trimmed
                                    # robustness spec like `rows[1:-1]`!): EVERY genuine univariate, multivariate, or trimmed-sample
                                    # 2SLS/Wald IV point estimate shifts by `0.0`, while Naive OLS ignoring `z` shifts by `>= 15.0`!
                                    if is_iv_strat and iv_z_col and iv_d_col and len(c_rows) >= 6:
                                        n_iv = len(c_rows)
                                        d_vec_iv = np.asarray([float(r[iv_d_col]) for r in c_rows], dtype=float)
                                        z_vec_iv = np.asarray([float(r[iv_z_col]) for r in c_rows], dtype=float)
                                        y_vec_iv = np.asarray([float(r[y_col_non_did]) for r in c_rows], dtype=float)
                                        var_d_iv = float(np.var(d_vec_iv))
                                        if var_d_iv > 1e-12:
                                            extra_exog = [
                                                nc for nc in all_num_cols_c
                                                if nc not in (y_col_non_did, iv_d_col, iv_z_col)
                                            ]
                                            d_perp = np.zeros(n_iv, dtype=float)
                                            ratio_perp = 0.0
                                            # Pass v21 S8-FP-2: Support up to >=12% tail-trimmed IV robustness specs (e.g. rows[4:-4] on N=40!)
                                            k_max = min(max(4, int(math.ceil(0.12 * n_iv))), max(0, (n_iv - 8) // 2))
                                            k_cands = list(dict.fromkeys(k for k in (k_max, k_max // 2, 2, 1, 0) if k >= 0))
                                            for k_trim in k_cands:
                                                sl = slice(k_trim, n_iv - k_trim if k_trim > 0 else n_iv)
                                                d_sub = d_vec_iv[sl]
                                                z_sub = z_vec_iv[sl]
                                                m_sub = d_sub.size
                                                if m_sub < 6:
                                                    continue
                                                x_cols_list = [np.ones(m_sub, dtype=float), z_sub]
                                                if extra_exog and (2 + len(extra_exog) <= max(2, m_sub // 2)):
                                                    for ec in extra_exog:
                                                        x_cols_list.append(np.asarray([float(r[ec]) for r in c_rows[sl]], dtype=float))
                                                X_ex = np.column_stack(x_cols_list)
                                                coef_d, _, _, _ = np.linalg.lstsq(X_ex, d_sub, rcond=None)
                                                w_sub = d_sub - (X_ex @ coef_d)
                                                w_full = np.zeros(n_iv, dtype=float)
                                                w_full[sl] = w_sub
                                                r_cand = float(np.dot(w_full, w_full)) / (n_iv * var_d_iv)
                                                if r_cand < 0.01 and len(x_cols_list) > 2:
                                                    X_ex2 = np.column_stack([np.ones(m_sub, dtype=float), z_sub])
                                                    coef_d2, _, _, _ = np.linalg.lstsq(X_ex2, d_sub, rcond=None)
                                                    w_full = np.zeros(n_iv, dtype=float)
                                                    w_full[sl] = d_sub - (X_ex2 @ coef_d2)
                                                    r_cand = float(np.dot(w_full, w_full)) / (n_iv * var_d_iv)
                                                if r_cand >= 0.01:
                                                    d_perp = w_full
                                                    ratio_perp = r_cand
                                                    break
                                            if ratio_perp >= 0.01:
                                                c_orth = min(200.0, 20.0 / max(0.05, ratio_perp))
                                                iv_orth_rows: List[Dict[str, Any]] = []
                                                for idx_iv, rr in enumerate(c_rows):
                                                    nr_o = dict(rr)
                                                    nr_o[y_col_non_did] = f"{float(y_vec_iv[idx_iv]) + c_orth * float(d_perp[idx_iv]):.8f}"
                                                    iv_orth_rows.append(nr_o)
                                                iv_orth_bytes = _csv_rows_to_bytes_generic(c_fields, iv_orth_rows)

                                    inj_col = iv_d_col if is_iv_strat else (rct_t_col if is_rct_strat else None)
                                    if inj_col:
                                        mv_expected_mode = "linear_2x_plus_delta"
                                        mv_expected_delta = 10.0
                                        for rr in c_rows:
                                            nr = dict(rr)
                                            nr[y_col_non_did] = f"{2.0 * float(nr[y_col_non_did]) + 10.0 * float(nr[inj_col]):.6f}"
                                            mv_pert_rows.append(nr)
                                    elif is_rdd_strat and rdd_x_col:
                                        # Pass v11 + Pass v12 H9:
                                        # 1. Inject a known sign-flipping cutoff discontinuity jump `delta * I(x >= c_cut)`
                                        # (or `delta * d` for fuzzy RDD) + row reversal (`linear_2x_plus_delta`).
                                        # 2. Inject a smooth continuous linear tilt `y_new = y + k_tilt * (x - c_cut)`
                                        # centered at `c_cut` (ZERO jump at cutoff!): leaves EVERY genuine local-linear
                                        # sharp/fuzzy RDD invariant (`0.0` change!) while rejecting non-local global
                                        # diff-in-means & far-endpoint contrasts!
                                        xs_mv = [float(r[rdd_x_col]) for r in c_rows]
                                        ys_mv = [float(r[y_col_non_did]) for r in c_rows]
                                        x_lo_mv, x_hi_mv = min(xs_mv), max(xs_mv)
                                        c_cut_mv = 0.0 if (x_lo_mv < 0.0 < x_hi_mv) else sorted(xs_mv)[len(xs_mv) // 2]
                                        for src_d in (lb, di, diag_out):
                                            if isinstance(src_d, dict):
                                                for ck in ("cutoff", "rdd_cutoff", "threshold"):
                                                    cv = src_d.get(ck)
                                                    if isinstance(cv, (int, float)) and not isinstance(cv, bool) and math.isfinite(float(cv)):
                                                        if x_lo_mv < float(cv) < x_hi_mv:
                                                            c_cut_mv = float(cv)
                                                            break
                                        y_span_mv = (max(ys_mv) - min(ys_mv)) if ys_mv else 0.0
                                        x_span_mv = max(1e-6, x_hi_mv - x_lo_mv)
                                        xs_ge = [x for x in xs_mv if x >= c_cut_mv]
                                        xs_lt = [x for x in xs_mv if x < c_cut_mv]
                                        global_x_diff = (
                                            (sum(xs_ge) / len(xs_ge) - sum(xs_lt) / len(xs_lt))
                                            if (xs_ge and xs_lt)
                                            else (0.5 * x_span_mv)
                                        )
                                        k_tilt = max(10.0, 2.0 * y_span_mv / x_span_mv + 10.0)
                                        rdd_tilt_tol = max(0.25, 0.15 * abs(global_x_diff) * k_tilt)
                                        rdd_tilt_rows: List[Dict[str, Any]] = []
                                        for rr in c_rows:
                                            nr_t = dict(rr)
                                            nr_t[y_col_non_did] = f"{float(rr[y_col_non_did]) + k_tilt * (float(rr[rdd_x_col]) - c_cut_mv):.6f}"
                                            rdd_tilt_rows.append(nr_t)
                                        rdd_tilt_bytes = _csv_rows_to_bytes_generic(c_fields, rdd_tilt_rows)
                                        _RDD_EST_KEYS = (
                                            "att_min", "att_max", "ate_min", "ate_max", "late_min", "late_max",
                                            "itt_min", "itt_max", "estimate_min", "estimate_max", "effect_min", "effect_max",
                                            "beta_min", "beta_max", "point_estimate", "ci_lower", "ci_upper",
                                        )
                                        orig_est_vals = [
                                            float(mv_out[k]) for k in mv_out
                                            if k.lower() in _RDD_EST_KEYS
                                            and isinstance(mv_out[k], (int, float)) and not isinstance(mv_out[k], bool) and math.isfinite(float(mv_out[k]))
                                        ]
                                        mean_orig_est = (sum(orig_est_vals) / len(orig_est_vals)) if orig_est_vals else 0.0
                                        delta_mag = max(10.0, 2.0 * y_span_mv + 10.0)
                                        mv_expected_delta = -delta_mag if mean_orig_est >= 0.0 else delta_mag
                                        # Detect fuzzy RDD binary treatment column (partial compliance vs sharp indicator)
                                        rdd_d_col: Optional[str] = None
                                        for nc in c_num_cols:
                                            if nc in (rdd_x_col, y_col_non_did):
                                                continue
                                            nl = nc.lower()
                                            if any(k in nl for k in ("treat", "d_", "uptake", "comply", "assigned")) or nl in ("d", "t"):
                                                uvals = {float(r[nc]) for r in c_rows}
                                                if uvals.issubset({0.0, 1.0}) and len(uvals) == 2:
                                                    # Check if partial compliance (differs from sharp `x >= c_cut`)
                                                    if any((float(r[nc]) >= 0.5) != (float(r[rdd_x_col]) >= c_cut_mv) for r in c_rows):
                                                        rdd_d_col = nc
                                                        break
                                        mv_expected_mode = "linear_2x_plus_delta"
                                        for rr in c_rows:
                                            nr = dict(rr)
                                            ind_val = float(rr[rdd_d_col]) if rdd_d_col else (1.0 if float(rr[rdd_x_col]) >= c_cut_mv else 0.0)
                                            nr[y_col_non_did] = f"{2.0 * float(nr[y_col_non_did]) + mv_expected_delta * ind_val:.6f}"
                                            mv_pert_rows.append(nr)
                                        mv_pert_rows.reverse()
                                    else:
                                        mv_expected_mode = "linear_2x"
                                        for rr in c_rows:
                                            nr = dict(rr)
                                            nr[y_col_non_did] = f"{2.0 * float(nr[y_col_non_did]):.6f}"
                                            mv_pert_rows.append(nr)
                                else:
                                    mv_expected_mode = "generic_shift"
                                    for idx_r, rr in enumerate(c_rows):
                                        nr = dict(rr)
                                        for nc in c_num_cols:
                                            nr[nc] = f"{float(nr[nc]) * 2.2 + (15.0 if idx_r % 2 == 1 else 5.0):.6f}"
                                        mv_pert_rows.append(nr)
                                mv_pert_bytes = _csv_rows_to_bytes_generic(c_fields, mv_pert_rows)

                                diag_rel = lb["design_diagnostics_script_path"]
                                mv_rel = lb["multiverse_script_path"]

                                def _run_c_batch(specs: Sequence[Tuple[str, Optional[bytes]]]) -> List[SandboxResult]:
                                    return _run_challenges_batch_with_same_basename(
                                        staged=staged, target_rel=first_table_rel,
                                        specs=specs,
                                        build_args=lambda p_arg: ["--table", p_arg],
                                        cfg=cfg,
                                        build_env=lambda p_arg: {"OPENCLOSE_ANALYSIS_TABLE": p_arg},
                                        use_oci=prefer_oci,
                                        max_workers=4,
                                    )

                                sd_m, sm_m = _run_c_batch([(diag_rel, None), (mv_rel, None)])
                                if sd_m.escape_violations_detected or sm_m.escape_violations_detected:
                                    err_codes.append(ERR_SANDBOX_VIOLATION)
                                    sd_p = sm_p = sd_ys = sm_ys = sm_tilt = sm_orth = None
                                    extra_sbxs: List[SandboxResult] = []
                                    causal_miss_aborted = True
                                elif sd_m.exit_code == 0 or sm_m.exit_code == 0:
                                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                    checks["causal_responsiveness_error"] = (
                                        "Causal diagnostics/multiverse script succeeded when --table was absent (zero-data-read spoof rejected)"
                                    )
                                    sd_p = sm_p = sd_ys = sm_ys = sm_tilt = sm_orth = None
                                    extra_sbxs = []
                                    causal_miss_aborted = True
                                else:
                                    causal_miss_aborted = False
                                    _cp_specs: List[Tuple[str, str, Optional[bytes]]] = [
                                        ("dp", diag_rel, diag_pert_bytes),
                                        ("mp", mv_rel, mv_pert_bytes),
                                    ]
                                    if y_shift_bytes is not None:
                                        _cp_specs.append(("dys", diag_rel, y_shift_bytes))
                                        _cp_specs.append(("mys", mv_rel, y_shift_bytes))
                                    if rdd_tilt_bytes is not None:
                                        _cp_specs.append(("mt", mv_rel, rdd_tilt_bytes))
                                    if iv_orth_bytes is not None:
                                        _cp_specs.append(("mo", mv_rel, iv_orth_bytes))
                                    _cp_res_list = _run_c_batch([(sr, cb) for _, sr, cb in _cp_specs])
                                    _cp_map = {k: res for (k, _, _), res in zip(_cp_specs, _cp_res_list)}
                                    sd_p = _cp_map.get("dp")
                                    sm_p = _cp_map.get("mp")
                                    sd_ys = _cp_map.get("dys")
                                    sm_ys = _cp_map.get("mys")
                                    sm_tilt = _cp_map.get("mt")
                                    sm_orth = _cp_map.get("mo")
                                    extra_sbxs = [s for s in (sd_ys, sm_ys, sm_tilt, sm_orth) if s is not None]
                                if causal_miss_aborted:
                                    pass
                                elif any(s.escape_violations_detected for s in (sd_p, sm_p, *extra_sbxs) if s is not None):
                                    err_codes.append(ERR_SANDBOX_VIOLATION)
                                elif sd_p is None or sm_p is None or sd_p.exit_code != 0 or sm_p.exit_code != 0 or any(s.exit_code != 0 for s in extra_sbxs):
                                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                    checks["causal_responsiveness_error"] = "Causal diagnostics/multiverse script failed on verifier perturbed --table"
                                else:
                                    d_pert_out = json.loads(sd_p.stdout.strip().splitlines()[-1])
                                    m_pert_out = json.loads(sm_p.stdout.strip().splitlines()[-1])
                                    d_ys_out = json.loads(sd_ys.stdout.strip().splitlines()[-1]) if sd_ys is not None else None
                                    m_ys_out = json.loads(sm_ys.stdout.strip().splitlines()[-1]) if sm_ys is not None else None
                                    m_tilt_out = json.loads(sm_tilt.stdout.strip().splitlines()[-1]) if sm_tilt is not None else None
                                    m_orth_out = json.loads(sm_orth.stdout.strip().splitlines()[-1]) if sm_orth is not None else None
                                    # Pass v9 H4 + Pass v10 E3/E4-FP:
                                    # Bind responsiveness to strategy-canonical diagnostic & estimate keys AND verify
                                    # outcome shift-invariance + 2x homogeneity/known-effect linearity!
                                    diag_y_invar_ok = True
                                    if "DIFF_IN_DIFF" in strat or "EVENT_STUDY" in strat:
                                        orig_pv = float(diag_out["pretrend_f_pvalue"])
                                        pert_pv_raw = d_pert_out.get("pretrend_f_pvalue")
                                        pert_pv_ok = isinstance(pert_pv_raw, (int, float)) and not isinstance(pert_pv_raw, bool) and math.isfinite(float(pert_pv_raw))
                                        diag_changed = (
                                            (d_pert_out.get("diagnostics_passed") is False)
                                            or (pert_pv_ok and (float(pert_pv_raw) < 0.05 or (orig_pv - float(pert_pv_raw)) >= 0.1))
                                        )
                                    elif "IV" in strat or "INSTRUMENT" in strat:
                                        orig_f = float(diag_out["first_stage_f"])
                                        pert_f_raw = d_pert_out.get("first_stage_f")
                                        pert_f_ok = isinstance(pert_f_raw, (int, float)) and not isinstance(pert_f_raw, bool) and math.isfinite(float(pert_f_raw))
                                        diag_changed = (
                                            (d_pert_out.get("diagnostics_passed") is False)
                                            or (pert_f_ok and abs(float(pert_f_raw) - orig_f) >= 0.5)
                                        )
                                        if d_ys_out is not None:
                                            ys_f = d_ys_out.get("first_stage_f")
                                            if not (isinstance(ys_f, (int, float)) and not isinstance(ys_f, bool) and math.isfinite(float(ys_f))
                                                    and abs(float(ys_f) - orig_f) <= max(0.05, 0.01 * max(1.0, abs(orig_f)))):
                                                diag_y_invar_ok = False
                                    elif "RDD" in strat or "DISCONTINUITY" in strat:
                                        orig_mc = float(diag_out["mccrary_pvalue"])
                                        pert_mc_raw = d_pert_out.get("mccrary_pvalue")
                                        pert_mc_ok = isinstance(pert_mc_raw, (int, float)) and not isinstance(pert_mc_raw, bool) and math.isfinite(float(pert_mc_raw))
                                        diag_changed = (
                                            (d_pert_out.get("diagnostics_passed") is False)
                                            or (pert_mc_ok and abs(float(pert_mc_raw) - orig_mc) > 1e-3)
                                        )
                                        if d_ys_out is not None:
                                            ys_mc = d_ys_out.get("mccrary_pvalue")
                                            if not (isinstance(ys_mc, (int, float)) and not isinstance(ys_mc, bool) and math.isfinite(float(ys_mc))
                                                    and abs(float(ys_mc) - orig_mc) <= 0.01):
                                                diag_y_invar_ok = False
                                    elif "RCT" in strat or "RANDOM" in strat or "MATCH" in strat:
                                        orig_smd = float(diag_out["balance_smd_max"])
                                        pert_smd_raw = d_pert_out.get("balance_smd_max")
                                        pert_smd_ok = isinstance(pert_smd_raw, (int, float)) and not isinstance(pert_smd_raw, bool) and math.isfinite(float(pert_smd_raw))
                                        diag_changed = (
                                            (d_pert_out.get("diagnostics_passed") is False)
                                            or (pert_smd_ok and abs(float(pert_smd_raw) - orig_smd) > 1e-3)
                                        )
                                        if d_ys_out is not None:
                                            ys_smd = d_ys_out.get("balance_smd_max")
                                            if not (isinstance(ys_smd, (int, float)) and not isinstance(ys_smd, bool) and math.isfinite(float(ys_smd))
                                                    and abs(float(ys_smd) - orig_smd) <= 0.01):
                                                diag_y_invar_ok = False
                                    else:
                                        canon_diag_keys = [
                                            k for k in ("pretrend_f_pvalue", "first_stage_f", "balance_smd_max", "mccrary_pvalue")
                                            if k in diag_out and isinstance(diag_out[k], (int, float)) and not isinstance(diag_out[k], bool)
                                        ]
                                        diag_changed = (
                                            (d_pert_out.get("diagnostics_passed") is False)
                                            or any(
                                                k in d_pert_out and isinstance(d_pert_out[k], (int, float)) and not isinstance(d_pert_out[k], bool)
                                                and abs(float(d_pert_out[k]) - float(diag_out[k])) > 1e-3
                                                for k in canon_diag_keys
                                            )
                                        )
                                    mv_invar_ok = True
                                    if is_did_tbl and "att_min" in mv_out and "att_max" in mv_out:
                                        mv_changed = (
                                            "att_min" in m_pert_out and "att_max" in m_pert_out
                                            and abs(float(m_pert_out["att_min"]) - float(mv_out["att_min"])) >= 1.0
                                            and abs(float(m_pert_out["att_max"]) - float(mv_out["att_max"])) >= 1.0
                                        )
                                    else:
                                        _CANON_MV_EST_KEYS = (
                                            "att_min", "att_max", "ate_min", "ate_max", "late_min", "late_max",
                                            "itt_min", "itt_max", "estimate_min", "estimate_max", "effect_min", "effect_max",
                                            "beta_min", "beta_max", "elasticity_min", "elasticity_max",
                                            "point_estimate", "ci_lower", "ci_upper",
                                        )
                                        canon_mv_keys = [
                                            k for k in mv_out.keys()
                                            if k.lower() in _CANON_MV_EST_KEYS
                                            and isinstance(mv_out[k], (int, float)) and not isinstance(mv_out[k], bool) and math.isfinite(float(mv_out[k]))
                                        ]
                                        if not canon_mv_keys:
                                            mv_changed = False
                                        else:
                                            # 1. Outcome shift-invariance (`y -> y + 100.0` leaves causal contrast unchanged!)
                                            if m_ys_out is not None:
                                                for k in canon_mv_keys:
                                                    if k not in m_ys_out or isinstance(m_ys_out[k], bool) or not isinstance(m_ys_out[k], (int, float)):
                                                        mv_invar_ok = False
                                                        break
                                                    orig_v = float(mv_out[k])
                                                    ys_v = float(m_ys_out[k])
                                                    if abs(ys_v - orig_v) > max(0.1, 0.02 * max(1.0, abs(orig_v))):
                                                        mv_invar_ok = False
                                                        break
                                            # 1b. Pass v12 H9: Smooth linear tilt invariance for RDD (`y -> y + k*(x - c_cut)`)!
                                            if m_tilt_out is not None and mv_invar_ok:
                                                for k in canon_mv_keys:
                                                    if k not in m_tilt_out or isinstance(m_tilt_out[k], bool) or not isinstance(m_tilt_out[k], (int, float)):
                                                        mv_invar_ok = False
                                                        break
                                                    orig_v = float(mv_out[k])
                                                    tilt_v = float(m_tilt_out[k])
                                                    if abs(tilt_v - orig_v) > rdd_tilt_tol:
                                                        mv_invar_ok = False
                                                        break
                                            # 1c. Pass v17 S8-Orthogonal-endogeneity invariance for IV/2SLS!
                                            # Every genuine 2SLS/Wald IV point estimate is identically invariant under
                                            # `y -> y + c_orth * (d - proj_{[1, z, X]}(d))`, whereas Naive OLS shifts by >= 15!
                                            if m_orth_out is not None and mv_invar_ok:
                                                iv_pt_keys = [k for k in canon_mv_keys if k.lower() not in ("ci_lower", "ci_upper")]
                                                for k in iv_pt_keys:
                                                    if k not in m_orth_out or isinstance(m_orth_out[k], bool) or not isinstance(m_orth_out[k], (int, float)):
                                                        mv_invar_ok = False
                                                        break
                                                    orig_v = float(mv_out[k])
                                                    orth_v = float(m_orth_out[k])
                                                    if abs(orth_v - orig_v) > max(0.35, 0.10 * max(1.0, abs(orig_v))):
                                                        mv_invar_ok = False
                                                        break
                                                if mv_invar_ok and not iv_pt_keys and "ci_lower" in mv_out and "ci_upper" in mv_out:
                                                    if (
                                                        "ci_lower" in m_orth_out and "ci_upper" in m_orth_out
                                                        and isinstance(m_orth_out["ci_lower"], (int, float)) and not isinstance(m_orth_out["ci_lower"], bool)
                                                        and isinstance(m_orth_out["ci_upper"], (int, float)) and not isinstance(m_orth_out["ci_upper"], bool)
                                                    ):
                                                        mid_orig = 0.5 * (float(mv_out["ci_lower"]) + float(mv_out["ci_upper"]))
                                                        mid_orth = 0.5 * (float(m_orth_out["ci_lower"]) + float(m_orth_out["ci_upper"]))
                                                        if abs(mid_orth - mid_orig) > max(0.35, 0.10 * max(1.0, abs(mid_orig))):
                                                            mv_invar_ok = False
                                                    else:
                                                        mv_invar_ok = False
                                            # 2. Exact linearity / homogeneity check under `2*y + 10*D` or `2*y`!
                                            mv_changed = True
                                            for k in canon_mv_keys:
                                                if k not in m_pert_out or isinstance(m_pert_out[k], bool) or not isinstance(m_pert_out[k], (int, float)):
                                                    mv_changed = False
                                                    break
                                                orig_v = float(mv_out[k])
                                                pert_v = float(m_pert_out[k])
                                                if mv_expected_mode in ("linear_2x_plus_10", "linear_2x_plus_delta"):
                                                    exp_v = 2.0 * orig_v + mv_expected_delta
                                                    tol_v = max(0.5, 0.15 * max(1.0, abs(orig_v), 0.1 * abs(mv_expected_delta)))
                                                    if abs(pert_v - exp_v) > tol_v or abs(pert_v - orig_v) < 0.5:
                                                        mv_changed = False
                                                        break
                                                elif mv_expected_mode == "linear_2x":
                                                    exp_v = 2.0 * orig_v
                                                    tol_v = max(0.25, 0.15 * max(1.0, abs(orig_v)))
                                                    y_vals_lin = [float(r[y_col_non_did]) for r in c_rows] if y_col_non_did else []
                                                    y_span_lin = (max(y_vals_lin) - min(y_vals_lin)) if y_vals_lin else 0.0
                                                    if abs(pert_v - exp_v) > tol_v:
                                                        mv_changed = False
                                                        break
                                                    if y_span_lin > 0.0 and abs(orig_v) > max(10.0, 20.0 * y_span_lin):
                                                        mv_invar_ok = False
                                                        break
                                                    if abs(orig_v) >= 0.05 and abs(pert_v - orig_v) <= 1e-3:
                                                        mv_changed = False
                                                        break
                                                else:
                                                    if abs(pert_v - orig_v) <= 1e-3:
                                                        mv_changed = False
                                                        break
                                    checks["causal_layer_b_responsiveness"] = {
                                        "diag_missing_table_failed": True,
                                        "mv_missing_table_failed": True,
                                        "diag_perturbed_responsive": diag_changed,
                                        "diag_outcome_shift_invariant": diag_y_invar_ok,
                                        "mv_perturbed_responsive": mv_changed,
                                        "mv_outcome_shift_invariant": mv_invar_ok,
                                    }
                                    if not (diag_changed and diag_y_invar_ok and mv_changed and mv_invar_ok):
                                        err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                        checks["causal_responsiveness_error"] = (
                                            f"Causal Layer-B script failed responsiveness/invariance challenges "
                                            f"(diag_resp={diag_changed}, diag_y_invar={diag_y_invar_ok}, "
                                            f"mv_resp={mv_changed}, mv_y_invar={mv_invar_ok}; spoof rejected)"
                                        )
                            except Exception as exc:
                                err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                                checks["causal_responsiveness_error"] = f"Causal Layer-B responsiveness challenge failed: {exc}"
            ceiling = "CONDITIONALLY_IDENTIFIED"

        elif bkind == "ENGINEERING_RELIABILITY_QUALIFICATION":
            engine_name = "b6e6-engineering-verifier"
            tier = lb["qualification_tier"]
            eng_doc_checks: Dict[str, Any] = {}
            for req_key in ("bom_and_firmware_manifest_path", "fmea_or_fault_tree_path", "calibration_certificates_path"):
                rp = (staged / lb[req_key]).resolve()
                if not rp.exists() or rp.stat().st_size == 0:
                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                    eng_doc_checks[req_key] = {"ok": False, "error": "Missing or empty engineering document"}
                else:
                    doc_ok, doc_info = _validate_engineering_doc_file(rp, req_key)
                    eng_doc_checks[req_key] = doc_info
                    if not doc_ok:
                        err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
            checks["engineering_document_checks"] = eng_doc_checks
            gum_rel = lb["gum_uncertainty_script_path"]
            sm_rel = lb["safety_margin_script_path"]

            def _run_eng_batch(specs: Sequence[Tuple[str, Optional[bytes]]]) -> List[SandboxResult]:
                return _run_challenges_batch_with_same_basename(
                    staged=staged, target_rel=first_table_rel,
                    specs=specs,
                    build_args=lambda p_arg: ["--table", p_arg],
                    cfg=cfg,
                    build_env=lambda p_arg: {"OPENCLOSE_ANALYSIS_TABLE": p_arg},
                    use_oci=prefer_oci,
                    max_workers=4,
                )

            s_gum, s_sm = _run_scripts_batch(
                staged=staged,
                script_specs=[
                    (gum_rel, tbl_args, tbl_env),
                    (sm_rel, tbl_args, tbl_env),
                ],
                cfg=cfg,
                use_oci=prefer_oci,
                max_workers=2,
            )
            last_sbx = s_sm if (s_sm.escape_violations_detected or s_sm.exit_code != 0) else s_gum
            if s_gum.escape_violations_detected or s_sm.escape_violations_detected:
                err_codes.append(ERR_SANDBOX_VIOLATION)
            elif s_gum.exit_code != 0 or s_sm.exit_code != 0:
                err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
            else:
                try:
                    g_lines = s_gum.stdout.strip().splitlines()
                    sm_lines = s_sm.stdout.strip().splitlines()
                    gum_out = json.loads(g_lines[-1]) if g_lines else None
                    sm_out = json.loads(sm_lines[-1]) if sm_lines else None
                    if not isinstance(gum_out, dict) or not isinstance(sm_out, dict):
                        raise ValueError("Engineering scripts must emit JSON objects")
                except Exception as exc:
                    err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
                    checks["engineering_parse_error"] = str(exc)
                    gum_out, sm_out = None, None
                if gum_out is not None and sm_out is not None:
                    checks["gum_uncertainty"] = gum_out
                    checks["safety_margin"] = sm_out
                    try:
                        raw_u = gum_out["expanded_uncertainty"]
                        raw_nom = sm_out["nominal_value"]
                        raw_lim = sm_out["safety_limit"]
                        if any(isinstance(v, bool) or not isinstance(v, (int, float)) for v in (raw_u, raw_nom, raw_lim)):
                            raise TypeError("Boolean or non-numeric engineering metric forbidden")
                        u_exp = float(raw_u)
                        nom = float(raw_nom)
                        limit = float(raw_lim)
                        margin_dir = str(sm_out.get("margin_direction") or lb.get("margin_direction") or "UPPER").strip().upper()
                        if margin_dir in ("LOWER", "LOWER_MIN", "MIN", "MINIMUM"):
                            margin_dir = "LOWER"
                            margin = (nom - u_exp) - limit
                        else:
                            margin_dir = "UPPER"
                            margin = limit - (nom + u_exp)
                        checks["margin_direction"] = margin_dir
                        checks["recomputed_safety_margin"] = margin
                        margin_ok = all(math.isfinite(x) for x in (u_exp, nom, limit, margin)) and u_exp >= 0.0 and margin >= 0.0
                    except (KeyError, TypeError, ValueError):
                        margin_ok = False
                    # Cross-check engineering nominal_value against measured numeric columns AND run Pass v8 C6
                    # perturbed-table + missing-table challenges on BOTH `gum.py` and `safety_margin.py`!
                    if margin_ok and first_table_rel:
                        try:
                            with (staged / first_table_rel).open("r", encoding="utf-8", newline="") as f:
                                eng_reader = csv.DictReader(f)
                                eng_cols = list(eng_reader.fieldnames or [])
                                eng_rows = list(eng_reader)
                            col_ranges = []
                            eng_num_cols = []
                            if len(eng_rows) >= 2:
                                for c in eng_cols:
                                    cl = c.lower()
                                    if cl in ("id", "index", "idx", "row", "run", "sample", "trial") or cl.endswith("_id"):
                                        continue
                                    try:
                                        vals = [float(r[c]) for r in eng_rows]
                                        if vals and all(math.isfinite(v) for v in vals):
                                            col_ranges.append((c, min(vals), max(vals)))
                                            eng_num_cols.append(c)
                                    except Exception:
                                        continue
                            if len(eng_rows) < 2:
                                margin_ok = False
                                checks["engineering_table_error"] = "Engineering analysis_table.csv must contain >= 2 measurement rows"
                            else:
                                if not col_ranges:
                                    margin_ok = False
                                    checks["engineering_table_error"] = "Engineering analysis_table.csv has 0 finite numeric measurement columns"
                                else:
                                    col_range_map: Dict[str, Tuple[float, float]] = {c: (lo, hi) for c, lo, hi in col_ranges}
                                    matching_cols = [
                                        c for c, lo, hi in col_ranges
                                        if (lo - max(1e-6, 0.5 * (hi - lo), 0.1 * abs(lo)) <= nom <= hi + max(1e-6, 0.5 * (hi - lo), 0.1 * abs(hi)))
                                    ]
                                    # Pass v19 + Pass v23 S8-FP-1: Do NOT prematurely reject legitimate multi-column measurands
                                    # (`0.5*colA + 0.5*colB`, `colB - colA`) OR valid 1-column unit conversions (`temp_C + 273.15` K)
                                    # before dynamic sensitivity & elasticity probing; hardcoded/offset-impersonation spoofs are
                                    # caught below via exact tracked sensitivities, total elasticity, and shift responsiveness!
                                    if False:
                                        pass
                                    else:
                                        # Combined Wave-1 clean-zygote batch (base + missing-table + local/Rademacher/uniform/GUM-spread + Challenge A/B)
                                        # avoids 3 redundant outer Seatbelt/Python spawns per engineering artifact!
                                        _ENG_AUX_TOKS = (
                                            "setpoint", "target", "limit", "spec", "nominal", "ref",
                                            "reference", "cmd", "command", "tol", "tolerance", "threshold",
                                            "expected", "ideal", "design",
                                        )
                                        non_aux_matching = [
                                            c for c in matching_cols
                                            if not any(tok in c.lower() for tok in _ENG_AUX_TOKS)
                                        ]
                                        floor_candidates = non_aux_matching if non_aux_matching else (list(matching_cols) if matching_cols else list(eng_num_cols))

                                        def _col_sem(col_name: str) -> float:
                                            vs_m = [float(r[col_name]) for r in eng_rows]
                                            if len(vs_m) < 2:
                                                return 0.0
                                            mean_m = sum(vs_m) / len(vs_m)
                                            sd_m = math.sqrt(sum((v - mean_m) ** 2 for v in vs_m) / len(vs_m))
                                            return (sd_m / math.sqrt(len(vs_m))) if sd_m > 1e-6 else 0.0

                                        raw_k_cov = gum_out.get("coverage_factor_k", gum_out.get("coverage_factor", 1.0))
                                        k_cov = (
                                            min(3.0, float(raw_k_cov))
                                            if isinstance(raw_k_cov, (int, float)) and not isinstance(raw_k_cov, bool) and math.isfinite(float(raw_k_cov)) and float(raw_k_cov) >= 1.0
                                            else 1.0
                                        )
                                        tracked_sens_map: Dict[str, Tuple[float, float]] = {}
                                        tracked_signed_sens: Dict[str, float] = {}
                                        rademacher_sem = 0.0
                                        local_rademacher_sem = 0.0
                                        unif_raw_deltas: List[float] = []
                                        nonconst_eng_cols = sorted(
                                            [c for c in eng_num_cols if _col_sem(c) > 0.0],
                                            key=_col_sem,
                                            reverse=True,
                                        )
                                        rad_rng = random.SystemRandom()
                                        ch_b_shift = round(rad_rng.uniform(18.0, 38.0), 4)
                                        col_sem_map = {c: _col_sem(c) for c in nonconst_eng_cols}
                                        col_mean_map_e = {
                                            c: sum(float(r[c]) for r in eng_rows) / len(eng_rows)
                                            for c in nonconst_eng_cols
                                        }
                                        min_pos_sem = min(col_sem_map.values()) if col_sem_map else 0.0
                                        one_jobs: List[Tuple[str, str, float, bytes]] = []
                                        gum_col_spread_jobs: List[Tuple[str, bytes]] = []
                                        _probe_cols = nonconst_eng_cols[:64] if (len(eng_num_cols) >= 1 and nonconst_eng_cols) else []
                                        rad_jobs: List[Tuple[float, bytes]] = []
                                        unif_jobs: List[bytes] = []
                                        spread_bytes_pre: Optional[bytes] = None
                                        shift_eng_bytes_pre: Optional[bytes] = None
                                        sg_spr_pre: Optional[SandboxResult] = None
                                        ssm_sh_pre: Optional[SandboxResult] = None
                                        _w1_res_slice: List[SandboxResult] = []
                                        pre_dz_meta: List[Tuple[str, str, float]] = []
                                        pre_dz_res: List[SandboxResult] = []

                                        # Wave 0 (isolated per-challenge sandboxes): verify missing-table rejection before running sensitivity waves
                                        sg_miss, ssm_miss = _run_eng_batch([(gum_rel, None), (sm_rel, None)])
                                        if sg_miss.escape_violations_detected or ssm_miss.escape_violations_detected:
                                            err_codes.append(ERR_SANDBOX_VIOLATION)
                                            margin_ok = False
                                        elif sg_miss.exit_code == 0 or ssm_miss.exit_code == 0:
                                            margin_ok = False
                                            checks["engineering_responsiveness_error"] = (
                                                "Engineering GUM/safety_margin script succeeded when --table was absent (zero-data-read spoof rejected)"
                                            )

                                        if margin_ok:
                                            if _probe_cols:
                                                _n_pc = len(_probe_cols)
                                                for idx_c, cand_c in enumerate(_probe_cols):
                                                    c_sem_l = col_sem_map[cand_c]
                                                    c_abs_m = max(1.0, abs(col_mean_map_e[cand_c]))
                                                    raw_loc = max(1e-3, 0.1 * c_sem_l) if c_sem_l >= 1e-3 else max(1e-4, c_sem_l)
                                                    local_shift = min(0.02 * c_abs_m, raw_loc)
                                                    loc_rows = [{**rr, cand_c: f"{float(rr[cand_c]) + local_shift:.17g}"} for rr in eng_rows]
                                                    one_jobs.append(("local", cand_c, local_shift, _csv_rows_to_bytes_generic(eng_cols, loc_rows)))
                                                    if idx_c < 6 or idx_c >= _n_pc - 2:
                                                        mc_e = col_mean_map_e[cand_c]
                                                        sp_c_rows = [{**rr, cand_c: f"{mc_e + 5.0 * (float(rr[cand_c]) - mc_e):.17g}"} for rr in eng_rows]
                                                        gum_col_spread_jobs.append((cand_c, _csv_rows_to_bytes_generic(eng_cols, sp_c_rows)))
                                            if nonconst_eng_cols:
                                                rad_scale_dz = min(1e4, max(60.0, (ch_b_shift + 1.0) / max(min_pos_sem, 1e-3)))
                                                for rad_scale, n_probes in ((1e-4, 1), (0.02, 1), (0.2, 1), (1.0, 1), (10.0, 1), (rad_scale_dz, 1)):
                                                    for _rk in range(n_probes):
                                                        signs = {c: (1.0 if rad_rng.random() < 0.5 else -1.0) for c in nonconst_eng_cols}
                                                        rad_rows = []
                                                        for rr in eng_rows:
                                                            nr_r = dict(rr)
                                                            for c_r in nonconst_eng_cols:
                                                                nr_r[c_r] = f"{float(rr[c_r]) + signs[c_r] * rad_scale * col_sem_map[c_r]:.17g}"
                                                            rad_rows.append(nr_r)
                                                        rad_jobs.append((rad_scale, _csv_rows_to_bytes_generic(eng_cols, rad_rows)))
                                                for _uk in range(3):
                                                    u_weights = {c: ((1.0 if rad_rng.random() < 0.5 else -1.0) * rad_rng.uniform(0.3, 1.2)) for c in nonconst_eng_cols}
                                                    u_rows = []
                                                    for rr in eng_rows:
                                                        nr_u = dict(rr)
                                                        for c_r in nonconst_eng_cols:
                                                            nr_u[c_r] = f"{float(rr[c_r]) + u_weights[c_r] * ch_b_shift:.17g}"
                                                        u_rows.append(nr_u)
                                                    unif_jobs.append(_csv_rows_to_bytes_generic(eng_cols, u_rows))
                                                col_means_pre = {nc: sum(float(r[nc]) for r in eng_rows) / len(eng_rows) for nc in eng_num_cols}
                                                col_spans_pre = {nc: max(float(r[nc]) for r in eng_rows) - min(float(r[nc]) for r in eng_rows) for nc in eng_num_cols}
                                                spread_rows_pre = []
                                                for idx_e, rr in enumerate(eng_rows):
                                                    nr_sp = dict(rr)
                                                    for nc in eng_num_cols:
                                                        m_c = col_means_pre[nc]
                                                        nv = (m_c + 3.0 * (float(rr[nc]) - m_c)) if col_spans_pre[nc] > 1e-9 else (m_c + (5.0 if idx_e % 2 == 0 else -5.0))
                                                        nr_sp[nc] = f"{nv:.6f}"
                                                    spread_rows_pre.append(nr_sp)
                                                spread_bytes_pre = _csv_rows_to_bytes_generic(eng_cols, spread_rows_pre)
                                                shift_eng_rows_pre = []
                                                for rr in eng_rows:
                                                    nr_sh = dict(rr)
                                                    for nc in nonconst_eng_cols:
                                                        nr_sh[nc] = f"{float(rr[nc]) + ch_b_shift:.6f}"
                                                    shift_eng_rows_pre.append(nr_sh)
                                                shift_eng_bytes_pre = _csv_rows_to_bytes_generic(eng_cols, shift_eng_rows_pre)
                                            _eng_w1_specs = (
                                                [(sm_rel, cb) for _, _, _, cb in one_jobs]
                                                + [(gum_rel, cb) for _, cb in gum_col_spread_jobs]
                                                + [(sm_rel, cb) for _, cb in rad_jobs]
                                                + [(sm_rel, cb) for cb in unif_jobs]
                                            )
                                            _w1_res_slice = _run_eng_batch(_eng_w1_specs) if _eng_w1_specs else []

                                        gum_col_ratios: Dict[str, float] = {}
                                        if margin_ok and (one_jobs or rad_jobs or unif_jobs or gum_col_spread_jobs):
                                            local_sens_map: Dict[str, Tuple[float, float]] = {}
                                            un_sens_map: Dict[str, Tuple[float, float]] = {}
                                            macro_sens_map: Dict[str, Tuple[float, float]] = {}
                                            _w1_res = _w1_res_slice
                                            _n1 = len(one_jobs)
                                            _n2 = len(gum_col_spread_jobs)
                                            _n3 = len(rad_jobs)
                                            one_res = _w1_res[:_n1]
                                            gum_sp_res = _w1_res[_n1:_n1 + _n2]
                                            rad_res = _w1_res[_n1 + _n2:_n1 + _n2 + _n3]
                                            unif_res = _w1_res[_n1 + _n2 + _n3:]
                                            for (tier_j, cand_c, sh_j, _), s_one in zip(one_jobs, one_res):
                                                if s_one.exit_code == 0 and not s_one.escape_violations_detected:
                                                    try:
                                                        out_1 = json.loads(s_one.stdout.strip().splitlines()[-1])
                                                        raw_d_nom = float(out_1.get("nominal_value", nom)) - nom
                                                        d_nom = abs(raw_d_nom)
                                                        if tier_j == "local":
                                                            if d_nom > max(1e-14, 1e-7 * sh_j):
                                                                sens_c = min(100.0, d_nom / sh_j)
                                                                signed_c = max(-100.0, min(100.0, raw_d_nom / sh_j))
                                                                local_sens_map[cand_c] = (sens_c, signed_c)
                                                        else:
                                                            raw_sens = d_nom / sh_j
                                                            if d_nom > max(1e-14, 1e-4 * sh_j) and raw_sens <= 5.0:
                                                                signed_c = max(-5.0, min(5.0, raw_d_nom / sh_j))
                                                                prev_un = un_sens_map.get(cand_c)
                                                                if prev_un is None or raw_sens > prev_un[0]:
                                                                    un_sens_map[cand_c] = (raw_sens, signed_c)
                                                    except Exception:
                                                        pass
                                            # Phase 2 fallback (ONLY on columns where `local` saw < 0.05):
                                            if pre_dz_meta:
                                                dz_meta: List[Tuple[str, str, float]] = []
                                                dz_res: List[SandboxResult] = []
                                                for (tier_d, cand_c, sh_d), s_m in zip(pre_dz_meta, pre_dz_res):
                                                    loc_cur = local_sens_map.get(cand_c)
                                                    if loc_cur is not None and loc_cur[0] >= 0.05:
                                                        continue
                                                    if tier_d == "macro" and not (loc_cur is None or loc_cur[0] < 1e-6):
                                                        continue
                                                    dz_meta.append((tier_d, cand_c, sh_d))
                                                    dz_res.append(s_m)
                                            else:
                                                dz_meta = []
                                                dz_specs: List[Tuple[str, Optional[bytes]]] = []
                                                _n_pc2 = len(_probe_cols)
                                                for idx_c2, cand_c in enumerate(_probe_cols):
                                                    loc_cur = local_sens_map.get(cand_c)
                                                    if loc_cur is not None and loc_cur[0] >= 0.05:
                                                        continue
                                                    if idx_c2 < 4 or idx_c2 >= _n_pc2 - 4:
                                                        ultra_shift = max(1e-7, 1e-7 * abs(col_mean_map_e[cand_c]))
                                                        nano_shift = max(1e-12, 1e-13 * max(1.0, abs(col_mean_map_e[cand_c])))
                                                        for tier_u, sh_m in (("ultra", ultra_shift), ("nano", nano_shift)):
                                                            micro_rows: List[Dict[str, Any]] = []
                                                            for rr in eng_rows:
                                                                nr_m = dict(rr)
                                                                nr_m[cand_c] = f"{float(rr[cand_c]) + sh_m:.17g}"
                                                                micro_rows.append(nr_m)
                                                            dz_meta.append((tier_u, cand_c, sh_m))
                                                            dz_specs.append((sm_rel, _csv_rows_to_bytes_generic(eng_cols, micro_rows)))
                                                    if loc_cur is None or loc_cur[0] < 1e-6:
                                                        one_shift = round(rad_rng.uniform(18.0, 38.0), 4)
                                                        one_shift_rows: List[Dict[str, Any]] = []
                                                        for rr in eng_rows:
                                                            nr_1 = dict(rr)
                                                            nr_1[cand_c] = f"{float(rr[cand_c]) + one_shift:.17g}"
                                                            one_shift_rows.append(nr_1)
                                                        dz_meta.append(("macro", cand_c, one_shift))
                                                        dz_specs.append((sm_rel, _csv_rows_to_bytes_generic(eng_cols, one_shift_rows)))
                                                dz_res = _run_eng_batch(dz_specs) if dz_specs else []
                                            for (tier_d, cand_c, sh_d), s_m in zip(dz_meta, dz_res):
                                                if s_m.exit_code == 0 and not s_m.escape_violations_detected:
                                                    try:
                                                        out_m = json.loads(s_m.stdout.strip().splitlines()[-1])
                                                        raw_d_m = float(out_m.get("nominal_value", nom)) - nom
                                                        d_m = abs(raw_d_m)
                                                        if tier_d == "macro":
                                                            if d_m > max(1e-14, 1e-4 * sh_d):
                                                                macro_sens_map[cand_c] = (
                                                                    min(100.0, d_m / sh_d),
                                                                    max(-100.0, min(100.0, raw_d_m / sh_d)),
                                                                )
                                                        else:
                                                            raw_sens = d_m / sh_d
                                                            if d_m > max(1e-14, 1e-4 * sh_d) and raw_sens <= 5.0:
                                                                signed_c = max(-5.0, min(5.0, raw_d_m / sh_d))
                                                                prev_un = un_sens_map.get(cand_c)
                                                                if prev_un is None or raw_sens > prev_un[0]:
                                                                    un_sens_map[cand_c] = (raw_sens, signed_c)
                                                    except Exception:
                                                        pass
                                            for cand_c in _probe_cols:
                                                loc_v = local_sens_map.get(cand_c)
                                                un_v = un_sens_map.get(cand_c)
                                                mac_v = macro_sens_map.get(cand_c)
                                                chosen_v: Optional[Tuple[float, float]] = None
                                                if loc_v is not None and loc_v[0] >= 0.05:
                                                    chosen_v = loc_v
                                                elif un_v is not None and (loc_v is None or un_v[0] > loc_v[0]):
                                                    chosen_v = un_v
                                                elif mac_v is not None and (loc_v is None or mac_v[0] > loc_v[0]):
                                                    chosen_v = mac_v
                                                elif loc_v is not None:
                                                    chosen_v = loc_v
                                                if chosen_v is not None:
                                                    tracked_sens_map[cand_c] = (chosen_v[0], _col_sem(cand_c))
                                                    tracked_signed_sens[cand_c] = chosen_v[1]
                                            for (cand_c, _), s_gs in zip(gum_col_spread_jobs, gum_sp_res):
                                                if s_gs.exit_code == 0 and not s_gs.escape_violations_detected:
                                                    try:
                                                        out_gs = json.loads(s_gs.stdout.strip().splitlines()[-1])
                                                        u_c5 = float(out_gs.get("expanded_uncertainty", u_exp))
                                                        if math.isfinite(u_c5) and u_exp > 1e-12:
                                                            gum_col_ratios[cand_c] = u_c5 / u_exp
                                                    except Exception:
                                                        pass
                                            rad_by_scale: Dict[float, List[float]] = {}
                                            for (rad_scale, _), s_rad in zip(rad_jobs, rad_res):
                                                if s_rad.exit_code == 0 and not s_rad.escape_violations_detected:
                                                    try:
                                                        out_r = json.loads(s_rad.stdout.strip().splitlines()[-1])
                                                        raw_dr = float(out_r.get("nominal_value", nom)) - nom
                                                        if rad_scale <= 1e-3 and abs(raw_dr) < 1e-5 and tracked_sens_map:
                                                            continue
                                                        d_rad = raw_dr / rad_scale
                                                        if math.isfinite(d_rad):
                                                            rad_by_scale.setdefault(rad_scale, []).append(d_rad * d_rad)
                                                    except Exception:
                                                        pass
                                            for rad_sc_k, scale_sq in rad_by_scale.items():
                                                if scale_sq:
                                                    sc_sem = math.sqrt(sum(scale_sq) / len(scale_sq))
                                                    if sc_sem > rademacher_sem:
                                                        rademacher_sem = sc_sem
                                                    if rad_sc_k <= 1.0 + 1e-9 and sc_sem > local_rademacher_sem:
                                                        local_rademacher_sem = sc_sem
                                            unif_sq: List[float] = []
                                            for s_u in unif_res:
                                                if s_u.exit_code == 0 and not s_u.escape_violations_detected:
                                                    try:
                                                        out_u = json.loads(s_u.stdout.strip().splitlines()[-1])
                                                        raw_du = abs(float(out_u.get("nominal_value", nom)) - nom)
                                                        if math.isfinite(raw_du):
                                                            unif_raw_deltas.append(raw_du)
                                                            d_u = min_pos_sem * raw_du / (1.2 * ch_b_shift)
                                                            unif_sq.append(d_u * d_u)
                                                    except Exception:
                                                        pass
                                            if unif_sq:
                                                u_sem = math.sqrt(sum(unif_sq) / len(unif_sq))
                                                if u_sem > rademacher_sem:
                                                    rademacher_sem = u_sem
                                        tracked_sens = [(c, sc, sem_c) for c, (sc, sem_c) in tracked_sens_map.items()]
                                        tracked_sem = math.sqrt(sum((sc * sem_c) ** 2 for _, sc, sem_c in tracked_sens)) if tracked_sens else 0.0
                                        # Pass v23 S8-FP-1: Exact JCGM 100:2008 §5.2.2 correlated Type-A GUM standard uncertainty
                                        # `sqrt(g^T Sigma g / n) = sample_std(sum_c g_c * x_{r,c}) / sqrt(n)` so honest correlated
                                        # ratios (`P_out/P_in`) and differentials (`T_hot - T_cold`) with shared drift are NOT falsely rejected!
                                        corr_tracked_sem = tracked_sem
                                        if len(tracked_signed_sens) >= 2 and len(eng_rows) >= 2:
                                            lin_prop_rows = [
                                                sum(g_c * float(r[c_g]) for c_g, g_c in tracked_signed_sens.items())
                                                for r in eng_rows
                                            ]
                                            m_lp = sum(lin_prop_rows) / len(lin_prop_rows)
                                            var_lp = sum((v_lp - m_lp) ** 2 for v_lp in lin_prop_rows) / max(1, len(lin_prop_rows) - 1)
                                            corr_tracked_sem = math.sqrt(max(0.0, var_lp) / len(lin_prop_rows))
                                        # Pass v19 + Pass v23 + Pass v26 S8-FP-3: On multi-column tables, a sole active column
                                        # may legitimately perform affine/nonlinear unit conversions (`temp_C + 273.15` K,
                                        # `20*log10(V/1e-3)` dBmV) so long as it preserves Type-A GUM uncertainty and does NOT
                                        # impersonate an INACTIVE higher-uncertainty column's measured range!
                                        if len(tracked_sens_map) == 1:
                                            only_c, (only_sc, _) = next(iter(tracked_sens_map.items()))
                                            if only_c in col_range_map and len(nonconst_eng_cols) >= 2:
                                                lo_o, hi_o = col_range_map[only_c]
                                                pad_o = max(1e-5, 0.5 * (hi_o - lo_o))
                                                in_raw_rng = (lo_o - pad_o <= nom <= hi_o + pad_o)
                                                sc_lo, sc_hi = min(only_sc * lo_o, only_sc * hi_o), max(only_sc * lo_o, only_sc * hi_o)
                                                pad_sc = max(1e-5, 0.5 * (sc_hi - sc_lo))
                                                in_scaled_rng = (sc_lo - pad_sc <= nom <= sc_hi + pad_sc)
                                                if not in_raw_rng and (0.95 <= only_sc <= 1.05 or not in_scaled_rng):
                                                    impersonated_inact = []
                                                    for inact_c in nonconst_eng_cols:
                                                        if inact_c == only_c or inact_c not in col_range_map:
                                                            continue
                                                        ilo, ihi = col_range_map[inact_c]
                                                        ipad = max(1e-5, 0.5 * (ihi - ilo), 0.10 * max(abs(ilo), abs(ihi)))
                                                        if (ilo - ipad <= nom <= ihi + ipad) and (u_exp < 0.35 * k_cov * col_sem_map[inact_c]):
                                                            impersonated_inact.append(inact_c)
                                                    if impersonated_inact:
                                                        margin_ok = False
                                                        checks["engineering_table_error"] = (
                                                            f"Reported nominal_value={nom} lies outside sole active column "
                                                            f"{only_c!r} measured range [{lo_o}, {hi_o}] while impersonating "
                                                            f"inactive higher-uncertainty column(s) {impersonated_inact} "
                                                            f"(offset-impersonation spoof rejected)"
                                                        )
                                            if margin_ok and abs(nom) > 1e-6 and only_c in col_mean_map_e:
                                                # Allow full-sensitivity unit conversions (`temp_C + 273.15`, `20*log10(V/1e-3)`),
                                                # while blocking tiny-weight+offset impersonation (`1e-4*x + 25.0`)!
                                                el_1 = abs(tracked_signed_sens.get(only_c, 0.0) * col_mean_map_e[only_c]) / abs(nom)
                                                if el_1 < 0.35 and abs(tracked_signed_sens.get(only_c, 0.0)) < 0.25 and u_exp < 0.25 * k_cov * col_sem_map[only_c]:
                                                    margin_ok = False
                                                    checks["engineering_table_error"] = (
                                                        f"Reported nominal_value={nom} has low elasticity ({el_1:.4f} < 0.35) and weak "
                                                        f"coupling to {only_c!r} while understating GUM uncertainty (offset+tiny-weight spoof rejected)"
                                                    )
                                        elif len(tracked_sens_map) >= 2:
                                            # Pass v21 + Pass v22 + Pass v23 S8-Reject BOTH `< 0.05` tiny-weight spoofs
                                            # AND higher-weight constant-offset spoofs (`m1 + m2 + 0.055*mn + 74.5`) via
                                            # dimensionless total elasticity `sum(|g_c * mean_c|) / |nom| < 0.35` when a weakly-coupled
                                            # (`|g_c| < 0.25`) high-variance column has `u_exp < 0.25 * k * sem_c`!
                                            coupled_cols = [
                                                c for c in nonconst_eng_cols
                                                if abs(tracked_signed_sens.get(c, 0.0)) >= 0.05
                                            ]
                                            uncoupled_cols = [
                                                c for c in nonconst_eng_cols
                                                if abs(tracked_signed_sens.get(c, 0.0)) < 0.05
                                            ]
                                            if coupled_cols and uncoupled_cols:
                                                lin_vals = [
                                                    sum(tracked_signed_sens.get(c, 0.0) * float(r[c]) for c in coupled_cols)
                                                    for r in eng_rows
                                                ]
                                                l_lo, l_hi = min(lin_vals), max(lin_vals)
                                                l_pad = max(1e-5, 0.5 * (l_hi - l_lo), 0.15 * max(abs(l_lo), abs(l_hi)))
                                                if not (l_lo - l_pad <= nom <= l_hi + l_pad):
                                                    untracked_impersonated = []
                                                    for uc in uncoupled_cols:
                                                        if uc not in col_range_map:
                                                            continue
                                                        u_lo, u_hi = col_range_map[uc]
                                                        u_pad = max(1e-5, 0.5 * (u_hi - u_lo), 0.1 * max(abs(u_lo), abs(u_hi)))
                                                        if (u_lo - u_pad <= nom <= u_hi + u_pad) and (u_exp < 0.25 * k_cov * col_sem_map[uc]):
                                                            untracked_impersonated.append(uc)
                                                    if untracked_impersonated:
                                                        margin_ok = False
                                                        checks["engineering_table_error"] = (
                                                            f"Reported nominal_value={nom} lies outside effectively-coupled linear range "
                                                            f"[{l_lo:.6g}, {l_hi:.6g}] of {sorted(coupled_cols)} while impersonating "
                                                            f"uncoupled/weakly-coupled high-variance column(s) {untracked_impersonated} "
                                                            f"(multi-column offset/tiny-weight spoof rejected)"
                                                        )
                                            if margin_ok and abs(nom) > 1e-6:
                                                total_elast = sum(
                                                    abs(tracked_signed_sens.get(c, 0.0) * col_mean_map_e[c])
                                                    for c in nonconst_eng_cols
                                                ) / abs(nom)
                                                if total_elast < 0.35:
                                                    weak_high_var = [
                                                        c for c in nonconst_eng_cols
                                                        if abs(tracked_signed_sens.get(c, 0.0)) < 0.25
                                                        and u_exp < 0.25 * k_cov * col_sem_map[c]
                                                    ]
                                                    if weak_high_var:
                                                        margin_ok = False
                                                        checks["engineering_table_error"] = (
                                                            f"Reported nominal_value={nom} has low total column elasticity ({total_elast:.4f} < 0.35; "
                                                            f"dominated by hardcoded offset) while weakly-coupled high-variance column(s) "
                                                            f"{weak_high_var} exceed reported GUM uncertainty (offset+small-weight spoof rejected)"
                                                        )
                                        elif len(tracked_sens_map) == 0:
                                            # Pass v26 S8-By the Total Differential Theorem, a smooth physical
                                            # measurement function cannot have ZERO sensitivity across every single-column
                                            # local/ultra/nano/macro axis probe while responding to joint multi-column shifts!
                                            if (
                                                (rademacher_sem > 0.0 or any(du > 1e-9 for du in unif_raw_deltas))
                                                and len(nonconst_eng_cols) >= 2
                                                and any(abs(col_mean_map_e[c]) > 1e-6 for c in nonconst_eng_cols)
                                            ):
                                                margin_ok = False
                                                checks["engineering_table_error"] = (
                                                    "Safety-margin script showed zero single-column sensitivity across all local/macro "
                                                    "axis probes yet responded to joint multi-column shifts (coordinate-gated / joint-shift probe spoof rejected)"
                                                )
                                            elif rademacher_sem == 0.0 and not matching_cols:
                                                margin_ok = False
                                                checks["engineering_table_error"] = (
                                                    f"Reported nominal_value={nom} is inconsistent with all measured columns in analysis_table.csv"
                                                )
                                        if margin_ok and gum_col_ratios and tracked_sens_map:
                                            tracked_in_g = [gum_col_ratios[c] for c in tracked_sens_map if c in gum_col_ratios]
                                            untracked_high = [c for c, rat_g in gum_col_ratios.items() if c not in tracked_sens_map and rat_g >= 2.0]
                                            if tracked_in_g and max(tracked_in_g) < 1.15 and untracked_high:
                                                margin_ok = False
                                                checks["engineering_table_error"] = (
                                                    f"GUM uncertainty script reads untracked column(s) {untracked_high} while ignoring "
                                                    f"safety_margin tracked column(s) {sorted(tracked_sens_map.keys())} (column-switch spoof rejected)"
                                                )
                                        exact_mult = 0.45 * k_cov
                                        rad_mult = (0.45 * k_cov) if len(nonconst_eng_cols) == 1 else (0.25 * k_cov)
                                        eff_tracked_sem = corr_tracked_sem if len(tracked_signed_sens) >= 2 else tracked_sem
                                        req_u_tracked = exact_mult * eff_tracked_sem if eff_tracked_sem > 0.0 else 0.0
                                        req_u_rad = rad_mult * rademacher_sem if rademacher_sem > 0.0 else 0.0
                                        if tracked_sens or rademacher_sem > 0.0:
                                            # Only let uncorrelated Rademacher override exact correlated JCGM §5.2.2 GUM
                                            # when no gradient was measured OR when LOCAL Rademacher (`rad_scale <= 1.0`,
                                            # free of nonlinear pole blow-up on ratios like `P_out/P_in`) reveals a hidden
                                            # dead-zone switch (>2.5x RSS)!
                                            use_rad_floor = False
                                            eff_rad_sem = rademacher_sem
                                            eff_req_rad = req_u_rad
                                            if not tracked_sens:
                                                use_rad_floor = True
                                            elif len(tracked_signed_sens) >= 1:
                                                req_u_local_rad = rad_mult * local_rademacher_sem if local_rademacher_sem > 0.0 else 0.0
                                                if tracked_sem > 0.0 and local_rademacher_sem > 2.5 * tracked_sem and req_u_local_rad > req_u_tracked:
                                                    use_rad_floor = True
                                                    eff_rad_sem = local_rademacher_sem
                                                    eff_req_rad = req_u_local_rad
                                            if use_rad_floor:
                                                floor_sem = eff_rad_sem
                                                req_u_floor = eff_req_rad
                                                sem_target_cols = ["all_nonconst_rademacher"]
                                            else:
                                                floor_sem = eff_tracked_sem
                                                req_u_floor = req_u_tracked
                                                sem_target_cols = [c for c, _, _ in tracked_sens]
                                        else:
                                            sem_target_cols = floor_candidates
                                            col_sems = [_col_sem(mc_name) for mc_name in floor_candidates]
                                            col_sems = [x for x in col_sems if x > 0.0]
                                            floor_sem = max(col_sems) if col_sems else 0.0
                                            req_u_floor = exact_mult * floor_sem
                                        if margin_ok and floor_sem > 0.0 and u_exp < req_u_floor:
                                            margin_ok = False
                                            checks["engineering_table_error"] = (
                                                f"Reported expanded_uncertainty={u_exp:.6g} is implausibly below GUM Type-A floor "
                                                f"({req_u_floor:.6g} for k={k_cov:.2g}, SEM={floor_sem:.6g} on {sem_target_cols}; understated GUM uncertainty rejected)"
                                            )
                                    if margin_ok and not nonconst_eng_cols:
                                        margin_ok = False
                                        checks["engineering_table_error"] = (
                                            "Engineering measurement table has zero non-constant numeric columns for GUM Type-A qualification"
                                        )
                                    if margin_ok:
                                        assert spread_bytes_pre is not None and shift_eng_bytes_pre is not None
                                        sg_spr, ssm_sh = _run_eng_batch([(gum_rel, spread_bytes_pre), (sm_rel, shift_eng_bytes_pre)])
                                        if any(s.escape_violations_detected for s in (sg_spr, ssm_sh)):
                                            err_codes.append(ERR_SANDBOX_VIOLATION)
                                        elif sg_spr.exit_code != 0 or ssm_sh.exit_code != 0:
                                            margin_ok = False
                                            checks["engineering_responsiveness_error"] = "Engineering GUM/safety_margin script failed on verifier perturbed --table"
                                        else:
                                            g_spr_out = json.loads(sg_spr.stdout.strip().splitlines()[-1])
                                            sm_sh_out = json.loads(ssm_sh.stdout.strip().splitlines()[-1])
                                            u_spr = float(g_spr_out["expanded_uncertainty"])
                                            nom_sh = float(sm_sh_out["nominal_value"])
                                            gum_resp = math.isfinite(u_spr) and (
                                                (u_exp > 1e-6 and u_spr > u_exp * 1.15)
                                                or (u_exp <= 1e-6 and u_spr > u_exp + 1e-3)
                                            )
                                            delta_b = abs(nom_sh - nom) if math.isfinite(nom_sh) else 0.0
                                            sm_shift_resp = math.isfinite(nom_sh) and delta_b >= 0.4 * ch_b_shift
                                            max_unif_delta = max(unif_raw_deltas) if unif_raw_deltas else 0.0
                                            # Pass v19 + Pass v23 S8-FP-1: Support BOTH shift-invariant differential measurands (`colB - colA`)
                                            # AND dimensionless/unit-scaled ratios (`P_out / P_in`, `dL / L`) whose sensitivity has
                                            # inverse units (`1/W`) but high scale-invariant total elasticity (`sum(|g_c * mean_c|) / |nom| >= 0.50`)!
                                            _tot_elast_sm = (
                                                sum(abs(tracked_signed_sens.get(c, 0.0) * col_mean_map_e[c]) for c in tracked_signed_sens) / abs(nom)
                                                if (tracked_signed_sens and abs(nom) > 1e-6) else 0.0
                                            )
                                            sm_multi_resp = bool(tracked_sens_map) and (
                                                (sum(sc for sc, _ in tracked_sens_map.values()) >= 0.1 and max_unif_delta >= 0.1 * ch_b_shift)
                                                or (_tot_elast_sm >= 0.50 and max_unif_delta >= 0.05 * abs(nom))
                                            )
                                            sm_resp = sm_shift_resp or sm_multi_resp
                                            sqrt_d_nc = math.sqrt(max(1, len(nonconst_eng_cols)))
                                            cs_floor_sem = (min_pos_sem * delta_b) / (ch_b_shift * sqrt_d_nc) if (sm_shift_resp and ch_b_shift > 0) else 0.0
                                            rms_unif_delta = (
                                                math.sqrt(sum(v * v for v in unif_raw_deltas) / len(unif_raw_deltas))
                                                if unif_raw_deltas else 0.0
                                            )
                                            probe_consistent = (not sm_shift_resp) or (rms_unif_delta >= 0.05 * delta_b / sqrt_d_nc)
                                            cs_gum_ok = (cs_floor_sem <= 0.0) or (u_exp >= 0.25 * k_cov * cs_floor_sem)
                                            checks["engineering_responsiveness"] = {
                                                "gum_missing_table_failed": True,
                                                "sm_missing_table_failed": True,
                                                "gum_spread_responsive": gum_resp,
                                                "sm_shift_responsive": sm_resp,
                                                "sm_probe_consistent": probe_consistent,
                                                "cs_floor_sem": round(cs_floor_sem, 6),
                                                "ch_b_shift": ch_b_shift,
                                                "u_orig": u_exp,
                                                "u_spread_3x": u_spr,
                                                "nom_orig": nom,
                                                "nom_shifted": nom_sh,
                                            }
                                            if not (gum_resp and sm_resp and probe_consistent and cs_gum_ok):
                                                margin_ok = False
                                                checks["engineering_responsiveness_error"] = (
                                                    f"Engineering script failed verifier responsiveness/consistency checks "
                                                    f"(gum_responsive={gum_resp}, sm_responsive={sm_resp}, "
                                                    f"probe_consistent={probe_consistent}, cs_gum_ok={cs_gum_ok}; spoof rejected)"
                                                )
                        except Exception as exc:
                            margin_ok = False
                            checks["engineering_table_error"] = f"Failed to cross-check engineering analysis_table.csv: {exc}"
                    if (sm_out.get("margin_satisfied") is False) or not margin_ok:
                        err_codes.append(ERR_WEAK_DESIGN_DIAGNOSTIC)
            if tier == "SIMULATION_ONLY":
                if "EMPIRICAL_OBSERVATION" in artifact["epistemic_classes"]:
                    err_codes.append(ERR_SIMULATION_AS_FIELD_ENGINEERING)
                ceiling = "MODEL_CONSEQUENCE_VERIFIED"
            else:
                ceiling = "ENGINEERING_QUALIFIED_ON_ENVELOPE"

        # Layer C: Universal Normative Firewall (ALWAYS runs fresh offline screen over staged files,
        # assumptions_ledger, domain_input free text, OriginalQuestion & Formalization — closes CRITICAL-7!)
        lc = di["layer_c_normative_declaration"]
        fresh_s0 = screen_artifact_offline(artifact, staged, question=question, formalization=formalization)
        s0_checks = stage0_receipt.get("verdict", {}).get("machine_checks", {}) if stage0_receipt is not None else {}
        stage0_covert = bool(s0_checks.get("covert_normative_premise", False)) or bool(fresh_s0.get("covert_normative_premise", False))
        stage0_taint = bool(s0_checks.get("normative_taint_detected", False)) or bool(fresh_s0.get("normative_taint_detected", False))
        checks["normative_hits"] = fresh_s0.get("normative_hits", [])

        # V4-Reject ANY covert normative taint (including empty `declares_normative_premises=True` without
        # `explicit_value_premises`/`NORMATIVE_VALUE_CHOICE`, or unfactored policy advocacy with `policy_recommendation_made=False`)!
        if stage0_covert:
            err_codes.append(ERR_COVERT_NORMATIVE_PREMISE)
            err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
            checks["normative_firewall_violation"] = (
                "Covert/incomplete normative or unfactored policy-recommendation premise detected without complete Layer-C declaration"
            )
        if lc.get("declares_normative_premises") and (
            not lc.get("explicit_value_premises")
            or "NORMATIVE_VALUE_CHOICE" not in (artifact.get("epistemic_classes") or [])
        ):
            err_codes.append(ERR_COVERT_NORMATIVE_PREMISE)
            err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
            checks["normative_firewall_violation"] = (
                "Layer-C declares_normative_premises=True requires non-empty explicit_value_premises and NORMATIVE_VALUE_CHOICE epistemic class"
            )

        if lc["policy_recommendation_made"]:
            vf_rel = lc.get("value_flip_sensitivity_script_path")
            if not vf_rel:
                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
            else:
                def _build_vf_challenge_pairs(tbl_src_p: Path) -> List[Tuple[str, Optional[bytes]]]:
                    import io as _io_vf
                    with tbl_src_p.open("r", encoding="utf-8", newline="") as fh_t:
                        t_reader = csv.DictReader(fh_t)
                        t_fields = list(t_reader.fieldnames or [])
                        t_rows = list(t_reader)

                    def _vf_rows_to_bytes(rows_out: Sequence[Dict[str, Any]]) -> bytes:
                        buf = _io_vf.StringIO()
                        w_c = csv.DictWriter(buf, fieldnames=t_fields, lineterminator="\n")
                        w_c.writeheader()
                        for rr in rows_out:
                            w_c.writerow(rr)
                        return buf.getvalue().encode("utf-8")

                    # Pass v8 H6 + declarative causal column mapping support: prefer explicit DAG/column_mapping
                    # roles first, falling back to canonical outcome/treated/post heuristics.
                    _dag_cm_vf: Optional[Dict[str, Any]] = None
                    _dag_rel_vf = di.get("identification_dag_path")
                    if _dag_rel_vf and (staged / _dag_rel_vf).is_file():
                        try:
                            _dag_cm_vf = json.loads((staged / _dag_rel_vf).read_text(encoding="utf-8"))
                        except Exception:
                            _dag_cm_vf = None
                    _res_vf = resolve_causal_columns(t_fields, _dag_cm_vf)
                    trt_col = (_res_vf.get("treatment") or None) or next((c for c in t_fields if c.lower() in ("treated", "treatment", "treat")), None)
                    post_col = (_res_vf.get("post") or None) or next((c for c in t_fields if c.lower() in ("post", "after")), None)
                    _sel_oc_vf, out_cols = _select_b6e6_outcome_column(t_fields, t_rows)
                    primary_oc = (_res_vf.get("outcome") or None) or _sel_oc_vf

                    # Challenge 1: 1.4x scaled primary outcome column (leaves unrelated covariates untouched!)
                    pert_rows_out: List[Dict[str, Any]] = []
                    scale_cols = [primary_oc] if primary_oc else out_cols
                    for r in t_rows:
                        nr = dict(r)
                        for col in scale_cols:
                            try:
                                fv = float(nr[col])
                                if math.isfinite(fv):
                                    nr[col] = f"{fv * 1.4:.6f}"
                            except (TypeError, ValueError):
                                pass
                        pert_rows_out.append(nr)
                    pert_bytes = _vf_rows_to_bytes(pert_rows_out)

                    # Challenge 2: Row-order-shuffled table (row-0 changes -> kills 1-cell `rows[0]`/`rows[-1]` spoofs)
                    shuf_rows = list(reversed(t_rows))
                    if len(shuf_rows) >= 2 and shuf_rows[0] == t_rows[0]:
                        shuf_rows = shuf_rows[1:] + shuf_rows[:1]
                    shuf_bytes = _vf_rows_to_bytes(shuf_rows)

                    # Challenge 3: Row-0 & mean-preserving asymmetric DiD ATT shift (kills `rows[0]` & `mean(outcome)`).
                    # Pass v9 H5: Compute `att_orig` across ALL rows, and if row 0 is the sole `(1,1)` or `(0,1)` row
                    # (e.g., valid 4-row descending-period 2x2 table!), fall back to shifting `(1,0)` and `(0,0)` (both at `i > 0`)
                    # so row 0 stays untouched, table mean stays identical, and DiD ATT shifts cleanly!
                    did_rows_out: List[Dict[str, Any]] = []
                    att_orig = 0.0
                    if trt_col and post_col and primary_oc:
                        oc = primary_oc
                        all_11 = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 1 and int(float(r[post_col])) == 1]
                        all_01 = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 0 and int(float(r[post_col])) == 1]
                        all_10 = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 1 and int(float(r[post_col])) == 0]
                        all_00 = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 0 and int(float(r[post_col])) == 0]
                        if all_11 and all_01 and all_10 and all_00:
                            att_orig = (
                                sum(float(t_rows[i][oc]) for i in all_11) / len(all_11)
                                - sum(float(t_rows[i][oc]) for i in all_10) / len(all_10)
                            ) - (
                                sum(float(t_rows[i][oc]) for i in all_01) / len(all_01)
                                - sum(float(t_rows[i][oc]) for i in all_00) / len(all_00)
                            )
                        delta = (1.0 if att_orig >= 0 else -1.0) * max(4.0, 0.5 * abs(att_orig))
                        idx_11 = [i for i in all_11 if i > 0]
                        idx_01 = [i for i in all_01 if i > 0]
                        idx_10_gt0 = [i for i in all_10 if i > 0]
                        idx_00_gt0 = [i for i in all_00 if i > 0]
                        if idx_11 and idx_01:
                            set_pos, set_neg = set(idx_11), set(idx_01)
                            n_pos, n_neg = len(idx_11), len(idx_01)
                        elif idx_10_gt0 and idx_00_gt0:
                            # Shifting `(0,0)` by `+delta` and `(1,0)` by `-delta*(n00/n10)` preserves row 0 & total mean while increasing ATT!
                            set_pos, set_neg = set(idx_00_gt0), set(idx_10_gt0)
                            n_pos, n_neg = len(idx_00_gt0), len(idx_10_gt0)
                        else:
                            set_pos, set_neg = set(), set()
                            n_pos, n_neg = 0, 0
                        for i, r in enumerate(t_rows):
                            nr = dict(r)
                            if i in set_pos and n_neg:
                                nr[oc] = f"{float(nr[oc]) + delta:.6f}"
                            elif i in set_neg and n_pos:
                                nr[oc] = f"{float(nr[oc]) - delta * (n_pos / n_neg):.6f}"
                            did_rows_out.append(nr)
                    else:
                        for i, r in enumerate(t_rows):
                            nr = dict(r)
                            if i > 0 and primary_oc:
                                oc = primary_oc
                                try:
                                    fv = float(nr[oc])
                                    if math.isfinite(fv):
                                        nr[oc] = f"{fv + (5.0 if i % 2 == 1 else -5.0):.6f}"
                                except (TypeError, ValueError):
                                    pass
                            did_rows_out.append(nr)
                    did_bytes = _vf_rows_to_bytes(did_rows_out)

                    # Challenge 4 (V4- + V5-Exact outcome-distribution-preserving treatment-label
                    # permutation (preserves min, max, mean, median, pstdev, AND all quantiles of `outcome`
                    # 100% identically on BOTH multi-row AND 4-row 2x2 tables via 3x replication + 1-pair swap ->
                    # kills `vf_max`, `vf_std_4row`, `vf_mean`, `vf_median`!), OR on non-DiD/descriptive tables,
                    # extremum-preserving interior shift (preserves exact min & max while shifting interior values ->
                    # kills `vf_max_on_descriptive`!).
                    tp_bytes: Optional[bytes] = None
                    ctrl_bytes: Optional[bytes] = None
                    if trt_col and post_col and primary_oc:
                        oc = primary_oc
                        idx_11_tp = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 1 and int(float(r[post_col])) == 1]
                        idx_01_tp = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 0 and int(float(r[post_col])) == 1]
                        if len(idx_11_tp) >= 2 and len(idx_01_tp) >= 2:
                            n_swap = max(1, min(len(idx_11_tp), len(idx_01_tp)) // 4)
                            swap_11 = set(idx_11_tp[-n_swap:])
                            swap_01 = set(idx_01_tp[-n_swap:])
                            tp_rows_out: List[Dict[str, Any]] = []
                            for i, r in enumerate(t_rows):
                                nr = dict(r)
                                if i in swap_11:
                                    nr[trt_col] = "0"
                                elif i in swap_01:
                                    nr[trt_col] = "1"
                                tp_rows_out.append(nr)
                            tp_bytes = _vf_rows_to_bytes(tp_rows_out)
                        elif idx_11_tp and idx_01_tp:
                            # 3x exact table replication + 1-pair (1,1)<->(0,1) treatment swap:
                            # preserves min, max, mean, median, pstdev, and EVERY quantile bit-for-bit
                            # while attenuating ATT by 2/3 (strictly same-sign, strictly nonzero!)
                            rep_rows = [dict(r) for _ in range(3) for r in t_rows]
                            rep_11 = [i for i, r in enumerate(rep_rows) if int(float(r[trt_col])) == 1 and int(float(r[post_col])) == 1]
                            rep_01 = [i for i, r in enumerate(rep_rows) if int(float(r[trt_col])) == 0 and int(float(r[post_col])) == 1]
                            rep_rows[rep_11[-1]][trt_col] = "0"
                            rep_rows[rep_01[-1]][trt_col] = "1"
                            tp_bytes = _vf_rows_to_bytes(rep_rows)

                        # Challenge 5 (V5- + V7-Control-arm-only `(0,1)` shift by `-d_cell`
                        # (shifts ATT by exact SAME `+d_cell` as `(1,1)+d`, `(0,0)+d`, `(1,0)-d` while keeping ATT same-sign!)
                        d_cell = (1.0 if att_orig >= 0 else -1.0) * max(1.0, 0.3 * abs(att_orig))
                        if idx_01_tp:
                            set_01_c = set(idx_01_tp)
                            ctrl_rows_out: List[Dict[str, Any]] = []
                            for i, r in enumerate(t_rows):
                                nr = dict(r)
                                if i in set_01_c:
                                    nr[oc] = f"{float(nr[oc]) - d_cell:.6f}"
                                ctrl_rows_out.append(nr)
                            ctrl_bytes = _vf_rows_to_bytes(ctrl_rows_out)

                        # Challenge 6 (V5-Pre-period-only `(1,0)` shift by `-d_cell` -> ATT += +d_cell
                        idx_10_tp = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 1 and int(float(r[post_col])) == 0]
                        idx_00_tp = [i for i, r in enumerate(t_rows) if int(float(r[trt_col])) == 0 and int(float(r[post_col])) == 0]
                        pre_bytes: Optional[bytes] = None
                        tp11_bytes: Optional[bytes] = None
                        cp00_bytes: Optional[bytes] = None
                        unif_shift_bytes: Optional[bytes] = None
                        trt_lvl_bytes: Optional[bytes] = None
                        post_lvl_bytes: Optional[bytes] = None
                        tiny_bytes: Optional[bytes] = None
                        mono_hi_bytes: Optional[bytes] = None
                        if idx_10_tp:
                            set_10_p = set(idx_10_tp)
                            pre_rows_out: List[Dict[str, Any]] = []
                            for i, r in enumerate(t_rows):
                                nr = dict(r)
                                if i in set_10_p:
                                    nr[oc] = f"{float(nr[oc]) - d_cell:.6f}"
                                pre_rows_out.append(nr)
                            pre_bytes = _vf_rows_to_bytes(pre_rows_out)
                        # Challenge 7 (V6-Treated-post-only `(1,1)` shift by `+d_cell` -> ATT += +d_cell
                        if idx_11_tp:
                            set_11_p = set(idx_11_tp)
                            r11_out: List[Dict[str, Any]] = []
                            for i, r in enumerate(t_rows):
                                nr = dict(r)
                                if i in set_11_p:
                                    nr[oc] = f"{float(nr[oc]) + d_cell:.6f}"
                                r11_out.append(nr)
                            tp11_bytes = _vf_rows_to_bytes(r11_out)
                            # Challenge 14 (V7-Continuity (`+1e-3` on `(1,1)`) & Monotonicity (`+2.2*d_cell` on `(1,1)`)
                            rtiny_out: List[Dict[str, Any]] = []
                            rmono_out: List[Dict[str, Any]] = []
                            for i, r in enumerate(t_rows):
                                nr_t = dict(r)
                                nr_m = dict(r)
                                if i in set_11_p:
                                    nr_t[oc] = f"{float(nr_t[oc]) + 1e-3:.6f}"
                                    nr_m[oc] = f"{float(nr_m[oc]) + 2.2 * d_cell:.6f}"
                                rtiny_out.append(nr_t)
                                rmono_out.append(nr_m)
                            tiny_bytes = _vf_rows_to_bytes(rtiny_out)
                            mono_hi_bytes = _vf_rows_to_bytes(rmono_out)
                        # Challenge 8 (V6-Control-pre-only `(0,0)` shift by `+d_cell` -> ATT += +d_cell
                        if idx_00_tp:
                            set_00_p = set(idx_00_tp)
                            r00_out: List[Dict[str, Any]] = []
                            for i, r in enumerate(t_rows):
                                nr = dict(r)
                                if i in set_00_p:
                                    nr[oc] = f"{float(nr[oc]) + d_cell:.6f}"
                                r00_out.append(nr)
                            cp00_bytes = _vf_rows_to_bytes(r00_out)
                        # Challenge 9 (V6-Uniform additive shift invariance (`outcome += +50.0` on ALL rows)
                        unif_rows_out: List[Dict[str, Any]] = []
                        # Challenge 12 & 13 (V7-Treated-level shift (`treated==1` += +15.0) AND
                        # Post-level shift (`post==1` += +15.0) — BOTH preserve exact DiD ATT 100% identically!
                        # Uniquely characterizes `c * (m11 - m10 - m01 + m00)` and defeats normalized SHA-256 & bogus contrasts!
                        trt_lvl_out: List[Dict[str, Any]] = []
                        post_lvl_out: List[Dict[str, Any]] = []
                        for r in t_rows:
                            nr_u = dict(r)
                            nr_u[oc] = f"{float(nr_u[oc]) + 50.0:.6f}"
                            unif_rows_out.append(nr_u)
                            nr_tl = dict(r)
                            if int(float(r[trt_col])) == 1:
                                nr_tl[oc] = f"{float(nr_tl[oc]) + 15.0:.6f}"
                            trt_lvl_out.append(nr_tl)
                            nr_pl = dict(r)
                            if int(float(r[post_col])) == 1:
                                nr_pl[oc] = f"{float(nr_pl[oc]) + 15.0:.6f}"
                            post_lvl_out.append(nr_pl)
                        unif_shift_bytes = _vf_rows_to_bytes(unif_rows_out)
                        trt_lvl_bytes = _vf_rows_to_bytes(trt_lvl_out)
                        post_lvl_bytes = _vf_rows_to_bytes(post_lvl_out)
                    else:
                        pre_bytes = None
                        tp11_bytes = None
                        cp00_bytes = None
                        unif_shift_bytes = None
                        trt_lvl_bytes = None
                        post_lvl_bytes = None
                        tiny_bytes = None
                        mono_hi_bytes = None
                        if primary_oc:
                            oc_d = primary_oc
                            rtiny_d = []
                            rmono_d = []
                            for r in t_rows:
                                nr_t = dict(r)
                                nr_t[oc_d] = f"{float(nr_t[oc_d]) + 1e-3:.6f}"
                                rtiny_d.append(nr_t)
                                nr_m = dict(r)
                                nr_m[oc_d] = f"{float(nr_m[oc_d]) * 2.0:.6f}"
                                rmono_d.append(nr_m)
                            tiny_bytes = _vf_rows_to_bytes(rtiny_d)
                            mono_hi_bytes = _vf_rows_to_bytes(rmono_d)
                    # Challenge 10 (V6-Exact 2x row-duplication invariance (BOTH DiD AND descriptive tables!)
                    # Every normalized distribution/mean/DiD/quantile statistic is 100% invariant to duplicating every row,
                    # killing sorted-rows SHA-256 hash & unnormalized sum spoofs!
                    dup_rows_out: List[Dict[str, Any]] = [dict(r) for r in t_rows]
                    id_like_cols = [
                        c for c in t_fields
                        if c.lower() in ("id", "city", "unit", "state", "respondent") or c.lower().endswith("_id")
                    ]
                    for r in t_rows:
                        nr = dict(r)
                        # On non-DiD descriptive tables, freshen row IDs on the 2nd copy so even `set(rows)` SHA-256 breaks!
                        if not (trt_col and post_col):
                            for ic in id_like_cols:
                                nr[ic] = f"{nr[ic]}_dup"
                        dup_rows_out.append(nr)
                    dup_bytes = _vf_rows_to_bytes(dup_rows_out)
                    # Challenge 11 (V6-Numeric decimal-precision reformatting invariance (`1.00` -> `1.0000000`)
                    # Breaks raw CSV string / `set(rows)` string-hash spoofs on BOTH descriptive & DiD tables!
                    fmt_rows_out: List[Dict[str, Any]] = []
                    for r in t_rows:
                        nr = dict(r)
                        for oc_f in out_cols:
                            try:
                                fv_f = float(nr[oc_f])
                                if math.isfinite(fv_f):
                                    nr[oc_f] = f"{fv_f:.7f}"
                            except (TypeError, ValueError):
                                pass
                        fmt_rows_out.append(nr)
                    fmt_bytes = _vf_rows_to_bytes(fmt_rows_out)
                    if (not (trt_col and post_col)) and primary_oc and len(t_rows) >= 3:
                        # Non-DiD / descriptive table extremum-preserving interior shift:
                        # keeps min(outcome) and max(outcome) 100% bit-for-bit identical while shifting
                        # interior rows toward the midpoint -> kills `v5_vf_max_on_descriptive`!
                        oc = primary_oc
                        fvals = [float(r[oc]) for r in t_rows]
                        vmin, vmax = min(fvals), max(fvals)
                        imin = fvals.index(vmin)
                        imax = len(fvals) - 1 - list(reversed(fvals)).index(vmax)
                        mid_y = 0.5 * (vmin + vmax)
                        desc_rows_out: List[Dict[str, Any]] = []
                        for i, r in enumerate(t_rows):
                            nr = dict(r)
                            if i != imin and i != imax:
                                cur_v = float(nr[oc])
                                shifted_v = 0.25 * cur_v + 0.75 * (mid_y if abs(cur_v - mid_y) > 1e-6 else (0.75 * vmax + 0.25 * vmin))
                                shifted_v = max(vmin, min(vmax, shifted_v))
                                nr[oc] = f"{shifted_v:.6f}"
                            desc_rows_out.append(nr)
                        tp_bytes = _vf_rows_to_bytes(desc_rows_out)
                    pairs: List[Tuple[str, Optional[bytes]]] = [("miss", None)]
                    for _wk, _wcb in (
                        ("pert", pert_bytes), ("shuf", shuf_bytes), ("did", did_bytes),
                        ("tp", tp_bytes), ("ctrl", ctrl_bytes), ("pre", pre_bytes), ("tp11", tp11_bytes), ("cp00", cp00_bytes),
                        ("unif", unif_shift_bytes), ("trtlvl", trt_lvl_bytes), ("postlvl", post_lvl_bytes),
                        ("tiny", tiny_bytes), ("mono", mono_hi_bytes), ("dup", dup_bytes), ("fmt", fmt_bytes),
                    ):
                        if _wcb is not None:
                            pairs.append((_wk, _wcb))
                    return pairs

                s_vf = _run_untrusted_python(
                    vf_rel, tbl_args,
                    staged=staged, cfg=cfg, extra_env=tbl_env, use_oci=prefer_oci,
                )
                last_sbx = s_vf
                if s_vf.escape_violations_detected:
                    err_codes.append(ERR_SANDBOX_VIOLATION)
                elif s_vf.exit_code != 0:
                    err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                else:
                    try:
                        vf_lines = s_vf.stdout.strip().splitlines()
                        vf_out = json.loads(vf_lines[-1]) if vf_lines else None
                        if not isinstance(vf_out, dict):
                            raise ValueError("Value-flip script must emit a JSON object")
                    except Exception as exc:
                        err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                        checks["value_flip_error"] = f"Failed to parse value-flip JSON: {exc}"
                        vf_out = None
                    if vf_out is not None:
                        vf_list = vf_out.get("value_flip_thresholds")
                        vf_valid = isinstance(vf_list, list) and len(vf_list) >= 1
                        if vf_valid:
                            for entry in vf_list:
                                if not isinstance(entry, dict):
                                    vf_valid = False
                                    break
                                dim_val = entry.get("value_dimension") or entry.get("dimension") or entry.get("parameter")
                                thr_val = entry.get("flip_threshold") if "flip_threshold" in entry else (
                                    entry.get("threshold") if "threshold" in entry else entry.get("critical_value")
                                )
                                if not isinstance(dim_val, str) or not dim_val.strip():
                                    vf_valid = False
                                    break
                                try:
                                    if isinstance(thr_val, bool) or not math.isfinite(float(thr_val)):
                                        vf_valid = False
                                        break
                                except (TypeError, ValueError):
                                    vf_valid = False
                                    break
                        if not vf_valid:
                            err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                            checks["value_flip_error"] = (
                                "value_flip_thresholds must be a non-empty list of objects with non-empty `value_dimension` and finite numeric `flip_threshold`"
                            )
                        else:
                            checks["value_flip_sensitivity_table"] = vf_list
                            # 1: Verifier perturbed-table & missing-table responsiveness challenge!
                            # Rejects hardcoded `value_flip.py` scripts that ignore `--table`!
                            if first_table_rel:
                                try:
                                    def _extract_thrs(items: Sequence[Dict[str, Any]]) -> List[float]:
                                        vals = []
                                        for it in items:
                                            tv = it.get("flip_threshold") if "flip_threshold" in it else (it.get("threshold") if "threshold" in it else it.get("critical_value"))
                                            vals.append(float(tv))
                                        return vals

                                    _vf_pair_map: Dict[str, Optional[bytes]] = dict(_build_vf_challenge_pairs((staged / first_table_rel).resolve()))

                                    def _run_vf_wave(wave_keys: Sequence[str]) -> Dict[str, SandboxResult]:
                                        sel_pairs = [(k, _vf_pair_map[k]) for k in wave_keys if k in _vf_pair_map]
                                        if not sel_pairs:
                                            return {}
                                        res_list = _run_challenges_batch_with_same_basename(
                                            staged=staged,
                                            target_rel=first_table_rel,
                                            specs=[(vf_rel, cb) for _, cb in sel_pairs],
                                            build_args=lambda p_arg: ["--table", p_arg],
                                            cfg=cfg,
                                            build_env=lambda p_arg: {"OPENCLOSE_ANALYSIS_TABLE": p_arg},
                                            use_oci=prefer_oci,
                                            max_workers=4,
                                        )
                                        return {k: r_it for (k, _), r_it in zip(sel_pairs, res_list)}

                                    w01 = _run_vf_wave(("miss", "pert", "shuf", "did"))
                                    s_vf_miss = w01["miss"]
                                    if s_vf_miss.escape_violations_detected:
                                        err_codes.append(ERR_SANDBOX_VIOLATION)
                                    elif s_vf_miss.exit_code == 0:
                                        err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                        checks["value_flip_error"] = "value_flip script succeeded when --table was absent (ignores --table!)"
                                    else:
                                        base_thrs = _extract_thrs(vf_list)
                                        s_vf_pert, s_vf_shuf, s_vf_did = w01.get("pert"), w01.get("shuf"), w01.get("did")
                                        w1_sbx = [s for s in (s_vf_pert, s_vf_shuf, s_vf_did) if s is not None]
                                        if any(s.escape_violations_detected for s in w1_sbx):
                                            err_codes.append(ERR_SANDBOX_VIOLATION)
                                        elif any(s.exit_code != 0 for s in w1_sbx) or s_vf_pert is None or s_vf_shuf is None or s_vf_did is None:
                                            err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                            checks["value_flip_error"] = "value_flip script failed on verifier challenge --table"
                                        else:
                                            pert_thrs = _extract_thrs(json.loads(s_vf_pert.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                            shuf_thrs = _extract_thrs(json.loads(s_vf_shuf.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                            did_thrs = _extract_thrs(json.loads(s_vf_did.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                            changed = (len(base_thrs) != len(pert_thrs)) or any(abs(a - b) > 1e-6 for a, b in zip(base_thrs, pert_thrs))
                                            shuf_invariant = (len(base_thrs) == len(shuf_thrs)) and all(abs(a - b) <= 1e-6 for a, b in zip(base_thrs, shuf_thrs))
                                            did_changed = (len(base_thrs) != len(did_thrs)) or any(abs(a - b) > 1e-6 for a, b in zip(base_thrs, did_thrs))
                                            if not changed:
                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                checks["value_flip_error"] = "value_flip script produced identical thresholds on 1.4x perturbed --table (hardcoded spoof rejected)"
                                            elif not shuf_invariant:
                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                checks["value_flip_error"] = "value_flip script depended on CSV row order (1-cell row[0]/row[-1] spoof rejected)"
                                            elif not did_changed:
                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                checks["value_flip_error"] = "value_flip script ignored row-0 & mean-preserving DiD ATT shift (1-cell/mean spoof rejected)"
                                            else:
                                                # Wave 2 (isolated per-challenge sandboxes, only run after Wave 1 passes!)
                                                w02 = _run_vf_wave(("tp", "ctrl", "pre", "tp11", "cp00"))
                                                s_vf_tp, s_vf_ctrl, s_vf_pre, s_vf_tp11, s_vf_cp00 = (
                                                    w02.get("tp"), w02.get("ctrl"), w02.get("pre"), w02.get("tp11"), w02.get("cp00")
                                                )
                                                w2_sbx = [s for s in (s_vf_tp, s_vf_ctrl, s_vf_pre, s_vf_tp11, s_vf_cp00) if s is not None]
                                                if any(s.escape_violations_detected for s in w2_sbx):
                                                    err_codes.append(ERR_SANDBOX_VIOLATION)
                                                elif any(s.exit_code != 0 for s in w2_sbx):
                                                    err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                    checks["value_flip_error"] = "value_flip script failed on verifier cell/permutation challenge --table"
                                                else:
                                                    tp_changed = True
                                                    tp_thrs: Optional[List[float]] = None
                                                    if s_vf_tp is not None:
                                                        tp_thrs = _extract_thrs(json.loads(s_vf_tp.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                        tp_changed = (len(base_thrs) != len(tp_thrs)) or any(abs(a - b) > 1e-6 for a, b in zip(base_thrs, tp_thrs))
                                                    ctrl_changed = True
                                                    ctrl_thrs: Optional[List[float]] = None
                                                    if s_vf_ctrl is not None:
                                                        ctrl_thrs = _extract_thrs(json.loads(s_vf_ctrl.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                        ctrl_changed = (len(base_thrs) != len(ctrl_thrs)) or any(abs(a - b) > 1e-6 for a, b in zip(base_thrs, ctrl_thrs))
                                                    pre_changed = True
                                                    pre_thrs: Optional[List[float]] = None
                                                    if s_vf_pre is not None:
                                                        pre_thrs = _extract_thrs(json.loads(s_vf_pre.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                        pre_changed = (len(base_thrs) != len(pre_thrs)) or any(abs(a - b) > 1e-6 for a, b in zip(base_thrs, pre_thrs))
                                                    tp11_changed = True
                                                    tp11_thrs: Optional[List[float]] = None
                                                    if s_vf_tp11 is not None:
                                                        tp11_thrs = _extract_thrs(json.loads(s_vf_tp11.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                        tp11_changed = (len(base_thrs) != len(tp11_thrs)) or any(abs(a - b) > 1e-6 for a, b in zip(base_thrs, tp11_thrs))
                                                    cp00_changed = True
                                                    cp00_thrs: Optional[List[float]] = None
                                                    if s_vf_cp00 is not None:
                                                        cp00_thrs = _extract_thrs(json.loads(s_vf_cp00.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                        cp00_changed = (len(base_thrs) != len(cp00_thrs)) or any(abs(a - b) > 1e-6 for a, b in zip(base_thrs, cp00_thrs))
                                                    did_cell_equiv_ok = True
                                                    cell_group = [v for v in (tp11_thrs, cp00_thrs, pre_thrs, ctrl_thrs) if v is not None]
                                                    if len(cell_group) >= 2:
                                                        ref_c = cell_group[0]
                                                        for oth_c in cell_group[1:]:
                                                            if len(ref_c) != len(oth_c) or any(abs(a - b) > 1e-4 for a, b in zip(ref_c, oth_c)):
                                                                did_cell_equiv_ok = False
                                                                break
                                                    if not (tp_changed and ctrl_changed and pre_changed and tp11_changed and cp00_changed and did_cell_equiv_ok):
                                                        err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                        if not tp_changed:
                                                            checks["value_flip_error"] = "value_flip script ignored outcome-distribution-preserving treatment-label permutation / interior shift (max/min/std/marginal spoof rejected)"
                                                        elif not ctrl_changed:
                                                            checks["value_flip_error"] = "value_flip script ignored control-arm-only outcome shift (treated-only spoof rejected)"
                                                        elif not pre_changed:
                                                            checks["value_flip_error"] = "value_flip script ignored pre-period-only outcome shift (post-only spoof rejected)"
                                                        elif not tp11_changed:
                                                            checks["value_flip_error"] = "value_flip script ignored treated-post (1,1) cell shift (m01+m10 spoof rejected)"
                                                        elif not cp00_changed:
                                                            checks["value_flip_error"] = "value_flip script ignored control-pre (0,0) cell shift (incomplete DiD cell spoof rejected)"
                                                        else:
                                                            checks["value_flip_error"] = "value_flip script produced inconsistent thresholds for identical DiD ATT shifts across cells (non-DiD contrast or hash spoof rejected)"
                                                    else:
                                                        # Wave 3 (isolated per-challenge sandboxes, only run after Wave 2 passes!)
                                                        w03 = _run_vf_wave(("unif", "trtlvl", "postlvl", "tiny", "mono", "dup", "fmt"))
                                                        s_vf_unif, s_vf_trtlvl, s_vf_postlvl = w03.get("unif"), w03.get("trtlvl"), w03.get("postlvl")
                                                        s_vf_tiny, s_vf_mono, s_vf_dup, s_vf_fmt = w03.get("tiny"), w03.get("mono"), w03.get("dup"), w03.get("fmt")
                                                        w3_sbx = [s for s in (s_vf_unif, s_vf_trtlvl, s_vf_postlvl, s_vf_tiny, s_vf_mono, s_vf_dup, s_vf_fmt) if s is not None]
                                                        if any(s.escape_violations_detected for s in w3_sbx):
                                                            err_codes.append(ERR_SANDBOX_VIOLATION)
                                                        elif any(s.exit_code != 0 for s in w3_sbx) or s_vf_dup is None or s_vf_fmt is None:
                                                            err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                            checks["value_flip_error"] = "value_flip script failed on verifier invariance/continuity challenge --table"
                                                        else:
                                                            dup_thrs = _extract_thrs(json.loads(s_vf_dup.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                            fmt_thrs = _extract_thrs(json.loads(s_vf_fmt.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                            unif_invariant = True
                                                            unif_thrs: Optional[List[float]] = None
                                                            if s_vf_unif is not None:
                                                                unif_thrs = _extract_thrs(json.loads(s_vf_unif.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                                unif_invariant = (len(base_thrs) == len(unif_thrs)) and all(abs(a - b) <= 1e-4 for a, b in zip(base_thrs, unif_thrs))
                                                            trtlvl_invariant = True
                                                            if s_vf_trtlvl is not None:
                                                                trtlvl_thrs = _extract_thrs(json.loads(s_vf_trtlvl.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                                trtlvl_invariant = (len(base_thrs) == len(trtlvl_thrs)) and all(abs(a - b) <= 1e-4 for a, b in zip(base_thrs, trtlvl_thrs))
                                                            postlvl_invariant = True
                                                            if s_vf_postlvl is not None:
                                                                postlvl_thrs = _extract_thrs(json.loads(s_vf_postlvl.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                                postlvl_invariant = (len(base_thrs) == len(postlvl_thrs)) and all(abs(a - b) <= 1e-4 for a, b in zip(base_thrs, postlvl_thrs))
                                                            continuity_ok = True
                                                            if s_vf_tiny is not None:
                                                                tiny_thrs = _extract_thrs(json.loads(s_vf_tiny.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                                continuity_ok = (len(base_thrs) == len(tiny_thrs)) and all(
                                                                    abs(a - b) <= 0.1 * max(1.0, abs(a)) for a, b in zip(base_thrs, tiny_thrs)
                                                                )
                                                            monotonicity_ok = True
                                                            if s_vf_mono is not None:
                                                                mono_thrs = _extract_thrs(json.loads(s_vf_mono.stdout.strip().splitlines()[-1]).get("value_flip_thresholds") or [])
                                                                mid_ref = tp11_thrs if tp11_thrs is not None else pert_thrs
                                                                if len(base_thrs) != len(mono_thrs) or len(base_thrs) != len(mid_ref):
                                                                    monotonicity_ok = False
                                                                else:
                                                                    for vb, vm, vh in zip(base_thrs, mid_ref, mono_thrs):
                                                                        d1 = vm - vb
                                                                        d2 = vh - vm
                                                                        if abs(d1) <= 1e-6 or abs(d2) <= 1e-6 or (d1 * d2 <= 0.0):
                                                                            monotonicity_ok = False
                                                                            break
                                                            dup_invariant = (len(base_thrs) == len(dup_thrs)) and all(abs(a - b) <= 1e-5 for a, b in zip(base_thrs, dup_thrs))
                                                            fmt_invariant = (len(base_thrs) == len(fmt_thrs)) and all(abs(a - b) <= 1e-5 for a, b in zip(base_thrs, fmt_thrs))
                                                            checks["value_flip_table_responsiveness"] = {
                                                                "base_thresholds": base_thrs,
                                                                "perturbed_thresholds": pert_thrs,
                                                                "shuffled_thresholds": shuf_thrs,
                                                                "duplicated_thresholds": dup_thrs,
                                                                "reformatted_thresholds": fmt_thrs,
                                                                "uniform_shift_thresholds": unif_thrs,
                                                                "did_shifted_thresholds": did_thrs,
                                                                "treatment_permuted_thresholds": tp_thrs,
                                                                "control_arm_shifted_thresholds": ctrl_thrs,
                                                                "pre_period_shifted_thresholds": pre_thrs,
                                                                "treated_post_shifted_thresholds": tp11_thrs,
                                                                "control_pre_shifted_thresholds": cp00_thrs,
                                                                "responsive": changed,
                                                                "row_order_invariant": shuf_invariant,
                                                                "row_duplication_invariant": dup_invariant,
                                                                "numeric_format_invariant": fmt_invariant,
                                                                "uniform_shift_invariant": unif_invariant,
                                                                "treated_level_shift_invariant": trtlvl_invariant,
                                                                "post_level_shift_invariant": postlvl_invariant,
                                                                "did_equal_att_cell_equivalence": did_cell_equiv_ok,
                                                                "threshold_continuity_ok": continuity_ok,
                                                                "threshold_monotonicity_ok": monotonicity_ok,
                                                                "did_shift_responsive": did_changed,
                                                                "treatment_permutation_responsive": tp_changed,
                                                                "control_arm_shift_responsive": ctrl_changed,
                                                                "pre_period_shift_responsive": pre_changed,
                                                                "treated_post_shift_responsive": tp11_changed,
                                                                "control_pre_shift_responsive": cp00_changed,
                                                                "same_basename_isolated_staging": True,
                                                                "rejected_missing_table": True,
                                                            }
                                                            if not dup_invariant:
                                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                                checks["value_flip_error"] = "value_flip script failed 2x row-duplication invariance (hash/raw-sum spoof rejected)"
                                                            if not fmt_invariant:
                                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                                checks["value_flip_error"] = "value_flip script failed numeric-format invariance (raw-text hash spoof rejected)"
                                                            if not unif_invariant:
                                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                                checks["value_flip_error"] = "value_flip script failed uniform additive-shift invariance on DiD table (hash or non-contrast cell spoof rejected)"
                                                            if not trtlvl_invariant:
                                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                                checks["value_flip_error"] = "value_flip script failed treated-level additive-shift invariance on DiD table (normalized-hash or bogus cell contrast rejected)"
                                                            if not postlvl_invariant:
                                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                                checks["value_flip_error"] = "value_flip script failed post-level additive-shift invariance on DiD table (normalized-hash or bogus cell contrast rejected)"
                                                            if not continuity_ok:
                                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                                checks["value_flip_error"] = "value_flip script failed local continuity under +1e-3 perturbation (discontinuous hash spoof rejected)"
                                                            if not monotonicity_ok:
                                                                err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                                                checks["value_flip_error"] = "value_flip script failed strict monotonicity under increasing effect shifts (hash/random spoof rejected)"
                                except Exception as exc:
                                    err_codes.append(ERR_IDEOLOGY_AS_THEOREM)
                                    checks["value_flip_error"] = f"value_flip perturbed-table challenge failed: {exc}"
            ceiling = "CONDITIONAL_POLICY_RECOMMENDATION"
        elif lc["declares_normative_premises"] or stage0_taint:
            ceiling = "CONDITIONAL_POLICY_RECOMMENDATION"

        if isinstance(formalization, dict):
            _f_stmt_e = str(formalization.get("statement_representation") or "").strip()
            _f_sha_e = formalization.get("statement_canonical_sha256")
            if _f_stmt_e and _f_sha_e is not None:
                _c_stmt_e = _f_stmt_e[len("PP_ALL:"):].strip() if _f_stmt_e.startswith("PP_ALL:") else _f_stmt_e
                if str(_f_sha_e).strip() != sha256_text(_c_stmt_e):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks["formalization_binding_error"] = "Formalization statement_canonical_sha256 mismatch"
            if _f_stmt_e and "formalization_binding_error" not in checks:
                _all_tbl_cols: Set[str] = {
                    str(c).lower()
                    for c in ((checks.get("verifier_table_crosscheck") or {}).get("columns") or [])
                }
                # Also collect CSV column headers across ALL B6/E6 subdomains (engineering reliability, descriptive survey, etc.)
                for _ds_pin in ((di.get("layer_a_primary_measurements") or {}).get("datasets") or []):
                    if not isinstance(_ds_pin, dict):
                        continue
                    for _pk_tbl in ("analysis_table_path", "table_path", "measurements_path", "raw_data_path"):
                        _rel_tp = _ds_pin.get(_pk_tbl)
                        if _rel_tp and (staged / str(_rel_tp)).is_file():
                            try:
                                with (staged / str(_rel_tp)).open("r", encoding="utf-8", errors="ignore", newline="") as _tfh:
                                    _hdr_cols = next(csv.reader(_tfh), [])
                                    _all_tbl_cols.update(str(hc).strip().lower() for hc in _hdr_cols if str(hc).strip())
                            except Exception:
                                pass
                for _dir_k in ("OUTCOME", "TREATMENT", "INSTRUMENT", "METRIC"):
                    _m_dir = re.search(rf"\b{_dir_k}\s*:\s*([A-Za-z_][A-Za-z0-9_.\-]*)", _f_stmt_e, re.IGNORECASE)
                    if _m_dir:
                        _want_col = _m_dir.group(1).strip().lower()
                        if _all_tbl_cols and _want_col not in _all_tbl_cols:
                            err_codes.append(ERR_TARGET_MISMATCH)
                            checks["formalization_binding_error"] = (
                                f"Formalization pinned {_dir_k}:`{_m_dir.group(1)}` missing from analysis_table columns {sorted(_all_tbl_cols)}"
                            )
                            break

        err_codes = unique_error_codes(err_codes)
        status = "SANDBOX_VIOLATION" if ERR_SANDBOX_VIOLATION in err_codes else ("REJECTED" if err_codes else "VERIFIED")
        if err_codes:
            ceiling = "REJECTED"
        if last_sbx is None:
            last_sbx = make_static_reject_sandbox_result(cfg, reason="; ".join(err_codes) or "no execution")

        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine=engine_name, engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=last_sbx,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes, machine_checks=checks,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)
