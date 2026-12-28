"""Chemistry simulation manifest and spectroscopy assay verifier.

Coordinates sandboxed validation of molecular geometries, quantum-chemistry manifests, and
experimental spectra using `chemistry_formats.py` and `chemistry_blank_check.py`.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)

from .chemistry_formats import (  # noqa: F401
    SpectralTrace,
    _parse_cif_float, _validate_assay_file_format, _validate_cif_file,
    _validate_irc_endpoints_file, _validate_jcamp_dx_file, _validate_qm_output_log, _validate_xyz_file,
)
from .chemistry_blank_check import (  # noqa: F401
    _DRIFT_Q_CACHE, _SAVGOL_KERNEL_CACHE, _is_affine_blank_clone,
)

def _sbx_verify_chem_manifest(payload: Dict[str, Any]) -> Dict[str, Any]:
    from plumb_engine.chem_formula import parse_chemical_formula_and_charge

    di = payload["domain_input"]
    staged = Path(payload["staged"])
    manifest_paths = set(payload["manifest_paths"])
    comp = di.get("computational_spec")
    assay = di.get("experimental_assay_spec")
    err_codes: List[str] = []
    checks: Dict[str, Any] = {}
    ceiling = "STOICHIOMETRICALLY_CONSISTENT"

    species_formulas: List[Dict[str, int]] = []
    for sp in di.get("species_registry", []):
        try:
            fc, _ = parse_chemical_formula_and_charge(sp["formula"])
            if fc:
                species_formulas.append(fc)
                fc_h: Dict[str, int] = {}
                for k_el, v_cnt in fc.items():
                    k_norm = "H" if k_el in ("D", "T") else k_el
                    fc_h[k_norm] = fc_h.get(k_norm, 0) + v_cnt
                if fc_h != fc:
                    species_formulas.append(fc_h)
        except Exception:
            pass
        if sp.get("cif_path"):
            cp = sp["cif_path"]
            if cp not in manifest_paths or not (staged / cp).exists():
                err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            else:
                ok_c, info_c = _validate_cif_file(staged / cp)
                checks[f"species_cif:{sp['species_id']}"] = info_c
                if not ok_c:
                    err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)

    def _nonempty_file(rel: Optional[str]) -> bool:
        if not rel or rel not in manifest_paths:
            return False
        p = (staged / rel).resolve()
        return p.exists() and p.is_file() and p.stat().st_size > 0

    if comp is not None:
        mf = comp["method_family"]
        checks["computational_method_family"] = mf
        if mf == "QUANTUM_MOLECULAR":
            gp = comp["initial_geometry_path"]
            xyz_atoms: Optional[List[Tuple[str, float, float, float]]] = None
            if not _nonempty_file(gp):
                err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
                checks["geometry_check"] = {"ok": False, "error": "Missing or empty initial_geometry_path"}
            else:
                ok_xyz, info_xyz = _validate_xyz_file(staged / gp, species_formulas)
                xyz_atoms = info_xyz.pop("atoms", None) if isinstance(info_xyz, dict) else None
                checks["geometry_check"] = {"ok": ok_xyz, **info_xyz}
                if not ok_xyz:
                    err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            # 3: Verify actual QM output log (SCF convergence, frequencies vs stationarity, XYZ coordinates!)
            qm_log_rel = comp.get("qm_output_log_path")
            if not _nonempty_file(qm_log_rel):
                err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
                checks["qm_log_check"] = {"ok": False, "error": "QUANTUM_MOLECULAR requires non-empty manifested qm_output_log_path"}
            else:
                ok_qm, info_qm = _validate_qm_output_log(staged / qm_log_rel, comp, xyz_atoms)
                checks["qm_log_check"] = info_qm
                if not ok_qm:
                    err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            if comp["stationarity_type"] == "TRANSITION_STATE_1_IMAG":
                irc_rel = comp.get("irc_endpoints_path")
                if not _nonempty_file(irc_rel):
                    err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
                    checks["irc_error"] = "TRANSITION_STATE_1_IMAG requires non-empty irc_endpoints_path"
                else:
                    ok_irc, info_irc = _validate_irc_endpoints_file(staged / irc_rel, xyz_atoms)
                    checks["irc_check"] = info_irc
                    if not ok_irc:
                        err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
                        checks["irc_error"] = info_irc.get("error", "Invalid IRC endpoints file")
            ceiling = "REPRODUCIBLY_COMPUTED"
        elif mf in ("MOLECULAR_DYNAMICS", "MONTE_CARLO"):
            cp = comp["initial_coords_path"]
            if not _nonempty_file(cp):
                err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            elif cp.lower().endswith(".xyz"):
                ok_xyz, info_xyz = _validate_xyz_file(staged / cp, species_formulas)
                checks["coords_check"] = {"ok": ok_xyz, **info_xyz}
                if not ok_xyz:
                    err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            if comp["ensemble"] in ("NVT", "NPT") and comp["thermostat"] == "NONE_NVE":
                err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            ceiling = "REPRODUCIBLY_COMPUTED"
        elif mf == "PERIODIC_SOLID_STATE":
            cif_p = comp["cif_path"]
            if not _nonempty_file(cif_p):
                err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            else:
                ok_cif, info_cif = _validate_cif_file(staged / cif_p)
                checks["cif_check"] = {"ok": ok_cif, **info_cif}
                if not ok_cif:
                    err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            ceiling = "REPRODUCIBLY_COMPUTED"
        elif mf == "THERMO_EOS":
            # Real thermodynamic equation-of-state verification (Ideal Gas, Van der Waals, Redlich-Kwong,
            # Soave-Redlich-Kwong, Peng-Robinson, and Virial):
            eos_model_raw = str(
                comp.get("eos_model_name") or comp.get("eos_model") or comp.get("method_name") or ""
            ).strip()
            eos_file = str(
                comp.get("state_points_path") or comp.get("eos_data_path") or comp.get("output_log_path") or ""
            ).strip()
            if not eos_file:
                cand_eos_files = [
                    mp for mp in sorted(manifest_paths)
                    if mp.lower().endswith((".csv", ".json")) and _nonempty_file(mp)
                ]
                if len(cand_eos_files) == 1:
                    eos_file = cand_eos_files[0]
            _eos_low = re.sub(r"[^a-z0-9]+", "_", eos_model_raw.lower()).strip("_")
            _EOS_ALIASES = {
                "ideal": "IDEAL_GAS", "ideal_gas": "IDEAL_GAS",
                "vdw": "VAN_DER_WAALS", "van_der_waals": "VAN_DER_WAALS",
                "rk": "REDLICH_KWONG", "redlich_kwong": "REDLICH_KWONG",
                "srk": "SOAVE_REDLICH_KWONG", "soave_redlich_kwong": "SOAVE_REDLICH_KWONG",
                "pr": "PENG_ROBINSON", "peng_robinson": "PENG_ROBINSON",
                "virial": "VIRIAL", "virial_2nd": "VIRIAL", "virial_eos": "VIRIAL",
            }
            canon_eos = _EOS_ALIASES.get(_eos_low)
            if canon_eos is None:
                for _k_al, _v_al in _EOS_ALIASES.items():
                    if len(_k_al) >= 5 and _k_al in _eos_low:
                        canon_eos = _v_al
                        break
            eos_ok = bool(canon_eos) and bool(eos_file) and _nonempty_file(eos_file)
            eos_detail: Dict[str, Any] = {
                "eos_model_name": eos_model_raw,
                "canonical_eos_family": canon_eos,
                "eos_file": eos_file,
            }
            if not canon_eos:
                eos_detail["error"] = (
                    f"Unsupported or unrecognized THERMO_EOS model {eos_model_raw!r}; "
                    "supported families: IDEAL_GAS, VAN_DER_WAALS, REDLICH_KWONG, SOAVE_REDLICH_KWONG, PENG_ROBINSON, VIRIAL"
                )
            elif eos_ok:
                try:
                    raw_eos = (staged / eos_file).read_text(encoding="utf-8", errors="replace").strip()
                    eos_params: Dict[str, Any] = dict(comp.get("eos_parameters") or {})
                    if eos_file.lower().endswith(".json"):
                        ej = json.loads(raw_eos)
                        if isinstance(ej, dict):
                            if isinstance(ej.get("eos_parameters"), dict):
                                for _pk, _pv in ej["eos_parameters"].items():
                                    eos_params.setdefault(_pk, _pv)
                            for _pk in ("Tc_K", "Pc_Pa", "omega", "a", "b", "B_m3_mol", "B", "C_m6_mol2", "C"):
                                if _pk in ej and _pk not in eos_params:
                                    eos_params[_pk] = ej[_pk]
                            pts = ej.get("state_points") or []
                        else:
                            pts = ej if isinstance(ej, list) else []
                    else:
                        import csv as _csv_eos, io as _io_eos
                        pts = list(_csv_eos.DictReader(_io_eos.StringIO(raw_eos)))
                    if not isinstance(pts, list) or len(pts) < 2:
                        eos_ok = False
                        eos_detail["error"] = "THERMO_EOS requires >= 2 state points in pinned JSON/CSV table"
                    else:
                        _R_GAS = 8.314462618

                        def _p_float(d: Dict[str, Any], *keys: str) -> Optional[float]:
                            for kk in keys:
                                if kk in d and d[kk] not in (None, ""):
                                    return float(d[kk])
                            return None

                        tc_k = _p_float(eos_params, "Tc_K", "Tc")
                        pc_pa = _p_float(eos_params, "Pc_Pa", "Pc")
                        omega_w = _p_float(eos_params, "omega", "acentric_factor") or 0.0
                        a_prm = _p_float(eos_params, "a_Pa_m6_mol2", "a")
                        b_prm = _p_float(eos_params, "b_m3_mol", "b")
                        b_vir = _p_float(eos_params, "B_m3_mol", "B")
                        c_vir = _p_float(eos_params, "C_m6_mol2", "C") or 0.0

                        # Enforce constant pure-component EOS parameters across all state-point rows
                        # (defeats per-row parameter fitting / override spoofs!).
                        _row_param_override = False
                        _param_groups = (
                            ("Tc_K", ("Tc_K", "Tc"), tc_k),
                            ("Pc_Pa", ("Pc_Pa", "Pc"), pc_pa),
                            ("omega", ("omega", "acentric_factor"), _p_float(eos_params, "omega", "acentric_factor")),
                            ("a_Pa_m6_mol2", ("a_Pa_m6_mol2", "a"), a_prm),
                            ("b_m3_mol", ("b_m3_mol", "b"), b_prm),
                            ("B_m3_mol", ("B_m3_mol", "B"), b_vir),
                            ("C_m6_mol2", ("C_m6_mol2", "C"), _p_float(eos_params, "C_m6_mol2", "C")),
                        )
                        _seen_row_prms: Dict[str, Optional[float]] = {}
                        for _pt_chk in pts:
                            if not isinstance(_pt_chk, dict):
                                continue
                            for _pname, _pkeys, _top_v in _param_groups:
                                _rv = _p_float(_pt_chk, *_pkeys)
                                if _rv is None:
                                    continue
                                if not math.isfinite(_rv):
                                    _row_param_override = True
                                    break
                                if _top_v is not None and abs(_rv - _top_v) > 1e-9 * max(1.0, abs(_top_v)):
                                    _row_param_override = True
                                    break
                                if _pname in _seen_row_prms and _seen_row_prms[_pname] is not None:
                                    _prev_v = _seen_row_prms[_pname]
                                    if abs(_rv - _prev_v) > 1e-9 * max(1.0, abs(_prev_v)):
                                        _row_param_override = True
                                        break
                                else:
                                    _seen_row_prms[_pname] = _rv
                            if _row_param_override:
                                break
                        # Promote consistent single-valued row parameters to table-wide constants
                        if tc_k is None and "Tc_K" in _seen_row_prms:
                            tc_k = _seen_row_prms["Tc_K"]
                        if pc_pa is None and "Pc_Pa" in _seen_row_prms:
                            pc_pa = _seen_row_prms["Pc_Pa"]
                        if _p_float(eos_params, "omega", "acentric_factor") is None and "omega" in _seen_row_prms and _seen_row_prms["omega"] is not None:
                            omega_w = _seen_row_prms["omega"]
                        if a_prm is None and "a_Pa_m6_mol2" in _seen_row_prms:
                            a_prm = _seen_row_prms["a_Pa_m6_mol2"]
                        if b_prm is None and "b_m3_mol" in _seen_row_prms:
                            b_prm = _seen_row_prms["b_m3_mol"]
                        if b_vir is None and "B_m3_mol" in _seen_row_prms:
                            b_vir = _seen_row_prms["B_m3_mol"]
                        if _p_float(eos_params, "C_m6_mol2", "C") is None and "C_m6_mol2" in _seen_row_prms and _seen_row_prms["C_m6_mol2"] is not None:
                            c_vir = _seen_row_prms["C_m6_mol2"]

                        def _eval_eos_pressure(t_val: float, vm_val: float, row_d: Dict[str, Any]) -> Optional[float]:
                            _tc = tc_k
                            _pc = pc_pa
                            _om = omega_w
                            _ap = a_prm
                            _bp = b_prm
                            if canon_eos == "IDEAL_GAS":
                                return (_R_GAS * t_val) / vm_val
                            if canon_eos == "VAN_DER_WAALS":
                                if _ap is None or _bp is None:
                                    if _tc is None or _pc is None or _tc <= 0 or _pc <= 0:
                                        return None
                                    _ap = 27.0 * (_R_GAS ** 2) * (_tc ** 2) / (64.0 * _pc)
                                    _bp = (_R_GAS * _tc) / (8.0 * _pc)
                                if vm_val <= _bp:
                                    return None
                                return (_R_GAS * t_val) / (vm_val - _bp) - _ap / (vm_val ** 2)
                            if canon_eos == "REDLICH_KWONG":
                                if _ap is None or _bp is None:
                                    if _tc is None or _pc is None or _tc <= 0 or _pc <= 0:
                                        return None
                                    _ap = 0.42748 * (_R_GAS ** 2) * (_tc ** 2.5) / _pc
                                    _bp = 0.08664 * _R_GAS * _tc / _pc
                                if vm_val <= _bp:
                                    return None
                                return (_R_GAS * t_val) / (vm_val - _bp) - _ap / (math.sqrt(t_val) * vm_val * (vm_val + _bp))
                            if canon_eos == "SOAVE_REDLICH_KWONG":
                                if _ap is not None and _bp is not None and (_tc is None or _tc <= 0):
                                    if vm_val <= _bp:
                                        return None
                                    return (_R_GAS * t_val) / (vm_val - _bp) - _ap / (vm_val * (vm_val + _bp))
                                if _tc is None or _tc <= 0:
                                    return None
                                if _ap is None or _bp is None:
                                    if _pc is None or _pc <= 0:
                                        return None
                                    _ap = 0.42748 * (_R_GAS ** 2) * (_tc ** 2) / _pc
                                    _bp = 0.08664 * _R_GAS * _tc / _pc
                                if vm_val <= _bp:
                                    return None
                                _m_srk = 0.480 + 1.574 * _om - 0.176 * (_om ** 2)
                                _alpha = (1.0 + _m_srk * (1.0 - math.sqrt(t_val / _tc))) ** 2
                                return (_R_GAS * t_val) / (vm_val - _bp) - (_ap * _alpha) / (vm_val * (vm_val + _bp))
                            if canon_eos == "PENG_ROBINSON":
                                if _ap is not None and _bp is not None and (_tc is None or _tc <= 0):
                                    if vm_val <= _bp:
                                        return None
                                    return (_R_GAS * t_val) / (vm_val - _bp) - _ap / (vm_val * (vm_val + _bp) + _bp * (vm_val - _bp))
                                if _tc is None or _tc <= 0:
                                    return None
                                if _ap is None or _bp is None:
                                    if _pc is None or _pc <= 0:
                                        return None
                                    _ap = 0.45724 * (_R_GAS ** 2) * (_tc ** 2) / _pc
                                    _bp = 0.07780 * _R_GAS * _tc / _pc
                                if vm_val <= _bp:
                                    return None
                                _kap = 0.37464 + 1.54226 * _om - 0.26992 * (_om ** 2)
                                _alpha = (1.0 + _kap * (1.0 - math.sqrt(t_val / _tc))) ** 2
                                return (_R_GAS * t_val) / (vm_val - _bp) - (_ap * _alpha) / (vm_val * (vm_val + _bp) + _bp * (vm_val - _bp))
                            if canon_eos == "VIRIAL":
                                _bv = b_vir
                                _cv = c_vir
                                if _bv is None:
                                    return None
                                _z_v = 1.0 + (_bv / vm_val) + ((_cv or 0.0) / (vm_val ** 2))
                                return (_z_v * _R_GAS * t_val) / vm_val
                            return None

                        if _row_param_override:
                            eos_ok = False
                            eos_detail["error"] = (
                                "THERMO_EOS per-row parameter override rejected "
                                "(pure-component EOS parameters Tc/Pc/omega/a/b/B/C must be constant across all state points)"
                            )
                        else:
                            bad_pts = 0
                            eos_mismatch_pts = 0
                            stability_violations = 0
                            max_rel_p_err = 0.0
                            iso_buckets: Dict[float, List[Tuple[float, float]]] = {}
                            for pt in pts:
                                if not isinstance(pt, dict):
                                    bad_pts += 1
                                    continue
                                t_k = float(pt.get("T_K", pt.get("T", -1)))
                                p_pa = float(pt.get("P_Pa", pt.get("P", -1)))
                                z_val = pt.get("Z", pt.get("compressibility"))
                                vm_val = pt.get("Vm_m3_mol", pt.get("Vm", pt.get("molar_volume")))
                                if not (math.isfinite(t_k) and t_k > 0.0 and math.isfinite(p_pa) and p_pa > 0.0):
                                    bad_pts += 1
                                    continue
                                if vm_val in (None, ""):
                                    bad_pts += 1
                                    continue
                                vmv = float(vm_val)
                                if not (math.isfinite(vmv) and vmv > 0.0):
                                    bad_pts += 1
                                    continue
                                iso_buckets.setdefault(round(t_k, 4), []).append((vmv, p_pa))
                                z_calc = (p_pa * vmv) / (_R_GAS * t_k)
                                if z_val not in (None, ""):
                                    zv = float(z_val)
                                    if not (math.isfinite(zv) and 0.0 < zv < 50.0) or abs(zv - z_calc) / max(1e-9, abs(z_calc)) > 0.02:
                                        bad_pts += 1
                                        continue
                                p_eos = _eval_eos_pressure(t_k, vmv, pt)
                                if p_eos is None or not math.isfinite(p_eos) or p_eos <= 0.0:
                                    eos_mismatch_pts += 1
                                    continue
                                rel_p = abs(p_pa - p_eos) / max(1e-9, abs(p_eos))
                                max_rel_p_err = max(max_rel_p_err, rel_p)
                                if rel_p > 0.02:
                                    eos_mismatch_pts += 1
                                # Local isothermal mechanical stability check `(dP/dVm)_T < 0` directly from the EOS
                                # (defeats T-jitter evasion like 250.0001 K vs 250.0002 K inside the spinodal region!).
                                eps_vm = max(1e-12, abs(vmv) * 1e-5)
                                p_lo = _eval_eos_pressure(t_k, vmv - eps_vm, pt)
                                p_hi = _eval_eos_pressure(t_k, vmv + eps_vm, pt)
                                if p_lo is not None and p_hi is not None and math.isfinite(p_lo) and math.isfinite(p_hi):
                                    if p_hi >= p_lo:
                                        stability_violations += 1
                            for _tk, vp_list in iso_buckets.items():
                                if len(vp_list) >= 2:
                                    vp_sorted = sorted(vp_list, key=lambda x: x[0])
                                    for idx_vp in range(len(vp_sorted) - 1):
                                        v1, p1 = vp_sorted[idx_vp]
                                        v2, p2 = vp_sorted[idx_vp + 1]
                                        if (v2 - v1) > 1e-12 and p2 >= p1:
                                            stability_violations += 1
                            if bad_pts > 0 or eos_mismatch_pts > 0 or stability_violations > 0:
                                eos_ok = False
                                eos_detail["error"] = (
                                    f"THERMO_EOS rejected (bad_pts={bad_pts}, eos_equation_mismatches={eos_mismatch_pts}, "
                                    f"isothermal_dP_dVm_stability_violations={stability_violations}; "
                                    f"require T>0 K, P>0 Pa, Vm>0 m^3/mol, {canon_eos} P(T,Vm) within 2%, and (dP/dVm)_T < 0)"
                                )
                            else:
                                eos_detail["state_points_verified"] = len(pts)
                                eos_detail["max_relative_eos_pressure_error"] = round(max_rel_p_err, 6)
                                eos_detail["isothermal_stability_checked"] = sum(1 for v in iso_buckets.values() if len(v) >= 2)
                except Exception as exc_eos:
                    eos_ok = False
                    eos_detail["error"] = f"THERMO_EOS data parse error: {exc_eos}"
            else:
                eos_detail["error"] = "THERMO_EOS requires recognized eos_model_name and pinned non-empty state_points_path/CSV/JSON file"
            checks["thermo_eos_check"] = {"ok": eos_ok, **eos_detail}
            if not eos_ok:
                err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
            ceiling = "REPRODUCIBLY_COMPUTED"

    if comp is None and assay is None:
        err_codes.append(ERR_UNPINNED_CHEMISTRY_MANIFEST)
        checks["empty_chemistry_manifest_error"] = (
            "chem-manifest-verifier requires at least one of computational_spec or experimental_assay_spec (both were None)"
        )

    if assay is not None:
        raw_checks = []
        provenance_ok = True
        for rf in assay["raw_instrument_files"]:
            fp = rf["file_path"]
            bp = rf["blank_file_path"]
            fmt = rf["format"]
            ok_files = _nonempty_file(fp) and _nonempty_file(bp) and (fp != bp)
            detail: Dict[str, Any] = {}
            if ok_files and sha256_file(staged / fp) == sha256_file(staged / bp):
                ok_files = False
                detail["error"] = "Sample file and blank file have identical SHA-256"
            if ok_files:
                ok_s, info_s = _validate_assay_file_format(staged / fp, fmt)
                ok_b, info_b = _validate_assay_file_format(staged / bp, fmt)
                if not ok_s:
                    ok_files = False
                    detail["sample_error"] = info_s.get("error", "invalid sample format")
                if not ok_b:
                    ok_files = False
                    detail["blank_error"] = info_b.get("error", "invalid blank format")
                if ok_s and isinstance(info_s.get("spectral_trace"), dict):
                    detail["sample_spectral_trace"] = info_s["spectral_trace"]
                if ok_b and isinstance(info_b.get("spectral_trace"), dict):
                    detail["blank_spectral_trace"] = info_b["spectral_trace"]
                if ok_s and ok_b and isinstance(info_s.get("xy"), list) and isinstance(info_b.get("xy"), list) and len(info_s["xy"]) >= 3 and len(info_b["xy"]) >= 3:
                    try:
                        _tr_s = SpectralTrace([p[0] for p in info_s["xy"]], [p[1] for p in info_s["xy"]], source_format=fmt)
                        _tr_b = SpectralTrace([p[0] for p in info_b["xy"]], [p[1] for p in info_b["xy"]], source_format=fmt)
                        detail["blank_sample_spectral_cosine"] = round(_tr_s.cosine_similarity(_tr_b), 6)
                    except Exception:
                        pass
                if ok_s and ok_b and fmt == "JCAMP-DX":
                    # Pass v15 S6-1: Sort BOTH sample & blank by X ascending and interpolate blank onto the
                    # overlapping X-axis so reversed-X & flat-baseline-padding spoofs are ALWAYS caught!
                    xy_s = sorted(info_s["xy"], key=lambda p: p[0])
                    xy_b = sorted(info_b["xy"], key=lambda p: p[0])
                    xs_s = [x for x, _ in xy_s]
                    ys_s = [y for _, y in xy_s]
                    xs_b = [x for x, _ in xy_b]
                    yb_b = [y for _, y in xy_b]
                    x_lo = max(xs_s[0], xs_b[0])
                    x_hi = min(xs_s[-1], xs_b[-1])
                    x_overlap = x_lo <= x_hi
                    detail["sample_n_points"] = info_s["n_points"]
                    detail["blank_n_points"] = info_b["n_points"]
                    if not x_overlap:
                        ok_files = False
                        detail["error"] = "JCAMP-DX sample and blank X-axes do not overlap"
                    else:
                        ov_idx = [i for i, xv in enumerate(xs_s) if x_lo - 1e-9 <= xv <= x_hi + 1e-9]
                        non_ov_ys = [ys_s[i] for i in range(len(ys_s)) if i not in set(ov_idx)]
                        if len(ov_idx) >= 3:
                            xs_ov = np.asarray([xs_s[i] for i in ov_idx], dtype=float)
                            ys_ov = np.asarray([ys_s[i] for i in ov_idx], dtype=float)
                            yb_ov = np.interp(xs_ov, np.asarray(xs_b, dtype=float), np.asarray(yb_b, dtype=float))
                        else:
                            n_cmp = min(len(ys_s), len(yb_b))
                            ys_ov = np.asarray(ys_s[:n_cmp], dtype=float)
                            yb_ov = np.asarray(yb_b[:n_cmp], dtype=float)
                        max_diff = float(np.max(np.abs(ys_ov - yb_ov))) if ys_ov.size else 0.0
                        scale_y = max(1.0, float(np.max(np.abs(np.concatenate([ys_ov, yb_ov]))))) if ys_ov.size else 1.0
                        rel_diff = max_diff / scale_y
                        detail["max_signal_minus_blank"] = max_diff
                        detail["relative_signal_diff"] = rel_diff
                        # Pass v16 S6-N1 + Pass v17 S6-Non-overlapping extension outside blank X-range counts as
                        # an analyte peak ONLY when it is substantive (>= max(16, 50% of overlap) points AND real
                        # peak amplitude > 35% of blank/overlap ptp), defeating 6-point appended wiggle spoofs!
                        non_ov_has_peak = False
                        min_nov_pts = max(16, int(0.50 * len(ys_ov)))
                        if len(non_ov_ys) >= min_nov_pts:
                            arr_nov = np.asarray(non_ov_ys, dtype=float)
                            ptp_nov = float(np.ptp(arr_nov))
                            ptp_ref = max(float(np.ptp(ys_ov)), float(np.ptp(yb_ov)), 1e-6)
                            if float(np.std(arr_nov)) > 0.25 * max(float(np.std(ys_ov)), 1e-6) and ptp_nov > 0.35 * ptp_ref:
                                d_nov = [float(dv) for dv in np.diff(arr_nov) if abs(float(dv)) > 1e-12]
                                if d_nov and not (all(dv > 0.0 for dv in d_nov) or all(dv < 0.0 for dv in d_nov)):
                                    is_nov_ramp, _ = _is_affine_blank_clone(
                                        non_ov_ys,
                                        np.arange(len(non_ov_ys), dtype=float).tolist(),
                                        r2_thresh=0.9995,
                                        resid_thresh=0.01,
                                        allow_shift=False,
                                        linear_only=True,
                                    )
                                    if not is_nov_ramp:
                                        non_ov_has_peak = True
                        if (max_diff <= 1e-4 or rel_diff <= 1e-4) and not non_ov_has_peak:
                            ok_files = False
                            detail["error"] = "JCAMP-DX sample spectrum has negligible signal difference from blank"
                        else:
                            is_aff, aff_info = _is_affine_blank_clone(ys_ov.tolist(), yb_ov.tolist())
                            # Pass v18 S6-ALSO check raw index-ordered Y-vectors directly (defeats pure X-axis
                            # shift like `xs + 250.0` where overlapping X-range was empty or mismatched!)
                            if not is_aff:
                                is_aff_raw, aff_raw_info = _is_affine_blank_clone(ys_s, yb_b)
                                if is_aff_raw:
                                    is_aff = True
                                    aff_info = {**aff_raw_info, "raw_y_xshift_clone": True}
                            if aff_info:
                                detail.update(aff_info)
                            if is_aff and (not non_ov_has_peak or aff_info.get("raw_y_xshift_clone")):
                                ok_files = False
                                detail["error"] = "JCAMP-DX sample spectrum is a pure affine/shifted scaling/offset clone of blank (zero analyte peaks)"
                elif ok_s and ok_b and fmt == "CSV":
                    vs = info_s.get("numeric_vals", [])
                    vb = info_b.get("numeric_vals", [])
                    rs_list = info_s.get("numeric_rows", [])
                    rb_list = info_b.get("numeric_rows", [])
                    hdr_s = info_s.get("numeric_headers", [])
                    hdr_b = info_b.get("numeric_headers", [])
                    rs_u = set(rs_list)
                    rb_u = set(rb_list)
                    n_cmp = min(len(vs), len(vb))
                    max_diff = max((abs(vs[i] - vb[i]) for i in range(n_cmp)), default=0.0)
                    detail["max_csv_signal_diff"] = max_diff
                    if (len(vs) == len(vb) and max_diff <= 1e-6) or (rs_u and rb_u and (rs_u.issubset(rb_u) or rb_u.issubset(rs_u))):
                        ok_files = False
                        detail["error"] = "CSV assay sample has identical (or duplicated-row subset) numeric values to blank"
                    elif rs_list and rb_list:
                        # Pass v15 S6-1 + Pass v16 S6-N3..N6 + Pass v18 S6-Normalize ragged CSV rows to
                        # modal row width (defeating 1 extra ragged cell on row 0 skipping the entire clone check!),
                        # detect X-axis column, exclude aux headers, and cross-check ALL sample vs blank signal columns!
                        from collections import Counter as _CsvRowCtr
                        n_cols_s = _CsvRowCtr(len(r) for r in rs_list).most_common(1)[0][0]
                        n_cols_b = _CsvRowCtr(len(r) for r in rb_list).most_common(1)[0][0]
                        rs_list = [r[:n_cols_s] for r in rs_list if len(r) >= n_cols_s]
                        rb_list = [r[:n_cols_b] for r in rb_list if len(r) >= n_cols_b]
                        if n_cols_s >= 1 and n_cols_b >= 1 and len(rs_list) >= 4 and len(rb_list) >= 4:
                            _AXIS_TOKS = frozenset({
                                "wavenumber", "wavelength", "ppm", "mz", "rt", "time", "nm", "cm",
                                "theta", "2theta", "shift", "freq", "frequency", "x", "retention",
                            })
                            _AUX_ONLY_TOKS = frozenset({
                                "aux", "jitter", "noise", "temp", "temperature", "flag", "index", "id",
                                "status", "run", "scan", "cycle", "batch", "pressure", "humidity",
                            })
                            _SIG_TOKS = frozenset({
                                "intensity", "signal", "absorbance", "abs", "counts", "cps", "response",
                                "area", "peak", "transmittance", "flux", "height", "y", "value", "val",
                            })

                            def _csv_hdr_toks(h_str: str) -> Set[str]:
                                return {w for w in re.split(r"[^a-z0-9]+", h_str.lower()) if w}

                            def _is_strictly_mono_col(rows_m: Sequence[Tuple[float, ...]], ci: int) -> bool:
                                if len(rows_m) < 4:
                                    return False
                                vals_c = [r[ci] for r in rows_m]
                                diffs_c = [vals_c[i + 1] - vals_c[i] for i in range(len(vals_c) - 1)]
                                return all(d > 0.0 for d in diffs_c) or all(d < 0.0 for d in diffs_c)

                            def _detect_axis_col(rows_m: Sequence[Tuple[float, ...]], hdrs_m: Sequence[str], n_c: int) -> Optional[int]:
                                if n_c < 2:
                                    return None
                                for ci in range(n_c):
                                    h_i = hdrs_m[ci].lower() if ci < len(hdrs_m) else ""
                                    toks_i = _csv_hdr_toks(h_i)
                                    if "m/z" in h_i or bool(toks_i & _AXIS_TOKS):
                                        return ci
                                for ci in range(n_c):
                                    if _is_strictly_mono_col(rows_m, ci):
                                        return ci
                                return 0

                            def _detect_sig_cols(hdrs_m: Sequence[str], n_c: int, axis_ci: Optional[int]) -> List[int]:
                                non_aux_non_axis: List[int] = []
                                explicit_sig: List[int] = []
                                for ci in range(n_c):
                                    if ci == axis_ci:
                                        continue
                                    h_i = hdrs_m[ci].lower() if ci < len(hdrs_m) else ""
                                    toks_i = _csv_hdr_toks(h_i)
                                    if "m/z" in h_i or bool(toks_i & _AXIS_TOKS) or bool(toks_i & _AUX_ONLY_TOKS):
                                        continue
                                    non_aux_non_axis.append(ci)
                                    if bool(toks_i & _SIG_TOKS):
                                        explicit_sig.append(ci)
                                if explicit_sig:
                                    return explicit_sig
                                if non_aux_non_axis:
                                    return non_aux_non_axis
                                return [ci for ci in range(n_c) if ci != axis_ci]

                            x_col_s = _detect_axis_col(rs_list, hdr_s, n_cols_s)
                            x_col_b = _detect_axis_col(rb_list, hdr_b, n_cols_b)
                            rs_ord = sorted(rs_list, key=lambda r: r[x_col_s]) if x_col_s is not None else rs_list
                            rb_ord = sorted(rb_list, key=lambda r: r[x_col_b]) if x_col_b is not None else rb_list
                            s_sig_idxs = _detect_sig_cols(hdr_s, n_cols_s, x_col_s)
                            b_sig_idxs = _detect_sig_cols(hdr_b, n_cols_b, x_col_b)

                            # Pass v17 S6-Reject if ANY sample signal column is an affine/shifted clone of ANY
                            # blank signal column (prevents a 2nd dummy `absorbance` column from masking a cloned `intensity` column!).
                            has_indep_csv_sig = False
                            any_cloned_csv_sig = False
                            for si in s_sig_idxs:
                                c_s_full = [r[si] for r in rs_ord]
                                # Flat or pure linear ramp sample column never counts as independent analyte signal
                                if float(np.std(np.asarray(c_s_full, dtype=float))) <= 1e-12:
                                    continue
                                is_ramp_cs, _ = _is_affine_blank_clone(
                                    c_s_full, np.arange(len(c_s_full), dtype=float).tolist(),
                                    r2_thresh=0.99995, resid_thresh=0.005, allow_shift=False, linear_only=True,
                                )
                                if is_ramp_cs:
                                    continue
                                cloned_from_any_b = False
                                for bi in b_sig_idxs:
                                    c_s = list(c_s_full)
                                    c_b_raw = [r[bi] for r in rb_ord]
                                    c_b = list(c_b_raw)
                                    if x_col_s is not None and x_col_b is not None and len(rs_ord) >= 4 and len(rb_ord) >= 4:
                                        xs_c = np.asarray([r[x_col_s] for r in rs_ord], dtype=float)
                                        xb_c = np.asarray([r[x_col_b] for r in rb_ord], dtype=float)
                                        if xs_c[-1] > xs_c[0] and xb_c[-1] > xb_c[0]:
                                            x_lo_c = max(float(xs_c[0]), float(xb_c[0]))
                                            x_hi_c = min(float(xs_c[-1]), float(xb_c[-1]))
                                            ov_c = [i for i, xv in enumerate(xs_c) if x_lo_c - 1e-9 <= xv <= x_hi_c + 1e-9]
                                            if len(ov_c) >= 4:
                                                c_s = [c_s[i] for i in ov_c]
                                                c_b = np.interp(xs_c[ov_c], xb_c, np.asarray(c_b_raw, dtype=float)).tolist()
                                    is_c_aff, c_info = _is_affine_blank_clone(c_s, c_b)
                                    if not is_c_aff:
                                        is_c_aff_raw, c_info_raw = _is_affine_blank_clone(c_s_full, c_b_raw)
                                        if is_c_aff_raw:
                                            is_c_aff = True
                                            c_info = {**c_info_raw, "raw_y_csv_clone": True}
                                    if c_info:
                                        detail.update(c_info)
                                    if is_c_aff:
                                        cloned_from_any_b = True
                                        any_cloned_csv_sig = True
                                        break
                                if not cloned_from_any_b:
                                    has_indep_csv_sig = True
                            if not s_sig_idxs or not has_indep_csv_sig or any_cloned_csv_sig:
                                ok_files = False
                                detail["error"] = "CSV assay sample signal column(s) contain pure affine/shifted clones of blank (zero independent analyte peaks)"
                elif ok_s and ok_b and fmt == "mzML":
                    bh_s = info_s.get("binary_hashes") or []
                    bh_b = info_b.get("binary_hashes") or []
                    ba_s = info_s.get("binary_arrays") or []
                    ba_b = info_b.get("binary_arrays") or []
                    bk_s = info_s.get("binary_kinds") or ["unknown"] * len(ba_s)
                    bk_b = info_b.get("binary_kinds") or ["unknown"] * len(ba_b)

                    def _is_trivial_ramp_or_const(vec: Sequence[float]) -> bool:
                        if len(vec) < 4:
                            return True
                        arr = np.asarray(vec, dtype=float)
                        if float(np.std(arr)) <= 1e-12:
                            return True
                        idx_v = np.arange(len(vec), dtype=float)
                        is_r, _ = _is_affine_blank_clone(
                            arr.tolist(), idx_v.tolist(), r2_thresh=0.99995, resid_thresh=0.005, allow_shift=False, linear_only=True,
                        )
                        return is_r

                    if info_s.get("norm_xml_sha256") == info_b.get("norm_xml_sha256"):
                        ok_files = False
                        detail["error"] = "mzML sample XML payload is identical to blank after comment/whitespace normalization"
                    elif not bh_s or not bh_b:
                        ok_files = False
                        detail["error"] = "mzML sample or blank lacks non-empty <binary> spectral data arrays"
                    elif bh_s == bh_b or set(bh_s).issubset(set(bh_b)) or set(bh_b).issubset(set(bh_s)):
                        ok_files = False
                        detail["error"] = "mzML sample <binary> spectral data payloads are identical/subset of blank (attribute-only or duplicate-spectrum spoof rejected)"
                    elif info_s.get("duplicate_intensity_in_spectrum"):
                        ok_files = False
                        detail["error"] = "mzML sample contains duplicate intensity arrays within a single spectrum"
                    elif not ba_s or not ba_b:
                        ok_files = False
                        detail["error"] = "mzML sample or blank contains zero decodable numeric <binary> spectral arrays (fail-closed)"
                    else:
                        # Pass v15 S6-1: Compare tagged intensity arrays directly (defeating extra dummy
                        # `<binaryDataArray>` injections!) AND require >=1 genuine non-ramp, non-blank-cloned signal array!
                        int_s = [a for a, k in zip(ba_s, bk_s) if k == "intensity"]
                        int_b = [a for a, k in zip(ba_b, bk_b) if k == "intensity"]
                        if int_s and int_b:
                            all_int_cloned = True
                            for a_s in int_s:
                                matched_clone = False
                                for a_b in int_b:
                                    is_a, a_info = _is_affine_blank_clone(a_s, a_b)
                                    if is_a:
                                        matched_clone = True
                                        if a_info:
                                            detail.update(a_info)
                                        break
                                if not matched_clone and not _is_trivial_ramp_or_const(a_s):
                                    all_int_cloned = False
                                    break
                            if all_int_cloned:
                                ok_files = False
                                detail["error"] = "mzML sample intensity array(s) are pure affine scaling/offset clones of blank (zero analyte peaks)"
                        else:
                            # Bare `<binary>` or untagged arrays: require >=1 non-axis, non-monotonic, non-ramp
                            # sample array not affine-cloned from any blank array (closes Pass v16 S6-N8 nonlinear m/z)!
                            has_independent_signal = False
                            for a_s, k_s in zip(ba_s, bk_s):
                                if k_s in ("mz", "time") or _is_trivial_ramp_or_const(a_s):
                                    continue
                                arr_mz_s = np.asarray(a_s, dtype=float)
                                d_mz = np.diff(arr_mz_s)
                                if d_mz.size > 0 and (bool(np.all(d_mz >= -1e-12)) or bool(np.all(d_mz <= 1e-12))):
                                    continue
                                cloned_any = False
                                for a_b in ba_b:
                                    is_a, a_info = _is_affine_blank_clone(a_s, a_b)
                                    if is_a:
                                        cloned_any = True
                                        if a_info:
                                            detail.update(a_info)
                                        break
                                if not cloned_any:
                                    has_independent_signal = True
                                    break
                            if not has_independent_signal:
                                ok_files = False
                                detail["error"] = "mzML sample <binary> arrays are pure affine scaling/offset clones of blank (zero analyte peaks)"
                elif ok_s and ok_b and fmt == "RAW_FID_ZIP":
                    zh_s = info_s.get("zip_member_hashes") or []
                    zh_b = info_b.get("zip_member_hashes") or []
                    ms_s = info_s.get("member_streams") or []
                    ms_b = info_b.get("member_streams") or []
                    if zh_s and zh_b and (zh_s == zh_b or set(zh_s).issubset(set(zh_b)) or set(zh_b).issubset(set(zh_s))):
                        ok_files = False
                        detail["error"] = "RAW_FID_ZIP sample decompressed member contents are identical/subset of blank (ZIP metadata/comment spoof rejected)"
                    elif not ms_s or not ms_b:
                        ok_files = False
                        detail["error"] = "RAW_FID_ZIP sample or blank contains zero decodable numeric FID streams (fail-closed)"
                    else:
                        # Pass v15 S6-1 + Pass v21 S6-FP-2: Compare decoded candidate dtypes (`f64`, `f32`, `i32`, `i16`,
                        # `text_nums`) across sample & blank members WITHOUT O(24x24) misaligned X-stretch blowup, AND
                        # skip identical NMR parameter text files (`acqus`/`procs`/etc.) when BOTH ZIPs have binary FIDs!
                        def _parse_fid_tag(tag_s: str) -> Tuple[str, str, int]:
                            if tag_s == "text_nums":
                                return "text_nums", "", 0
                            base_t = tag_s[:-7] if tag_s.endswith("_active") else tag_s
                            off_i = 0
                            m_off = re.search(r"_off(\d+)$", base_t)
                            if m_off:
                                off_i = int(m_off.group(1))
                                base_t = base_t[: m_off.start()]
                            parts_t = base_t.split("_")
                            dt_t = parts_t[0] if parts_t else base_t
                            en_t = parts_t[1] if len(parts_t) > 1 else ""
                            return dt_t, en_t, off_i

                        _pair_clone_cache: Dict[Tuple[str, str], Tuple[bool, str, str, Dict[str, Any]]] = {}

                        def _member_pair_cloned(st_s: Dict[str, Any], st_b: Dict[str, Any]) -> Tuple[bool, str, str, Dict[str, Any]]:
                            ck = (st_s["name"], st_b["name"])
                            if ck in _pair_clone_cache:
                                return _pair_clone_cache[ck]
                            for s_tag, s_vals in st_s.get("cands", ()):
                                s_dt, s_en, s_off = _parse_fid_tag(s_tag)
                                for b_tag, b_vals in st_b.get("cands", ()):
                                    b_dt, b_en, b_off = _parse_fid_tag(b_tag)
                                    # Skip incoherent misaligned cross-dtype/cross-offset decodings (e.g. `i16_be_off1` vs `i32_le_off3`)
                                    if s_off > 0 and b_off > 0:
                                        if not (s_dt == b_dt and s_en == b_en and s_off == b_off):
                                            continue
                                        use_stretch = False
                                    elif s_off > 0 or b_off > 0:
                                        if not (s_dt == b_dt and s_en == b_en):
                                            continue
                                        use_stretch = True
                                    else:
                                        # Both aligned (`off == 0`): allow X-stretch on same dtype or float/i32/text cross-dtype
                                        use_stretch = (s_dt == b_dt and s_en == b_en) or (
                                            s_dt in ("f64", "f32", "i32", "text_nums")
                                            and b_dt in ("f64", "f32", "i32", "text_nums")
                                            and (s_en == b_en or not s_en or not b_en)
                                        )
                                    is_fa, fa_info = _is_affine_blank_clone(
                                        s_vals,
                                        b_vals,
                                        r2_thresh=0.9999,
                                        resid_thresh=0.005,
                                        allow_stretch=use_stretch,
                                    )
                                    if is_fa:
                                        res_c = (True, s_tag, b_tag, fa_info)
                                        _pair_clone_cache[ck] = res_c
                                        return res_c
                            res_f = (False, "", "", {})
                            _pair_clone_cache[ck] = res_f
                            return res_f

                        has_bin_both = (
                            any(not st.get("is_text_only", False) for st in ms_s)
                            and any(not st.get("is_text_only", False) for st in ms_b)
                        )
                        matched_clone_hit = False
                        for st_s in ms_s:
                            if has_bin_both and st_s.get("is_param_meta", False):
                                continue
                            for st_b in ms_b:
                                if has_bin_both and st_b.get("is_param_meta", False):
                                    continue
                                same_name = (st_s["name"] == st_b["name"] or st_s["base"] == st_b["base"])
                                both_bin = (not st_s.get("is_text_only", False)) and (not st_b.get("is_text_only", False))
                                if same_name or both_bin:
                                    is_fa, s_tag, b_tag, fa_info = _member_pair_cloned(st_s, st_b)
                                    if is_fa:
                                        matched_clone_hit = True
                                        detail.update(fa_info)
                                        detail["error"] = (
                                            f"RAW_FID_ZIP sample member `{st_s['name']}` ({s_tag}) is a pure affine "
                                            f"scaling/offset clone of blank `{st_b['name']}` ({b_tag})"
                                        )
                                        break
                            if matched_clone_hit:
                                break
                        if matched_clone_hit:
                            ok_files = False
                        else:
                            # Also reject if ZERO primary sample numeric members contain non-cloned, non-ramp signal!
                            # Prefer binary FID members when present so decoy text/parameter files cannot satisfy independence.
                            bin_ms_s = [st_s for st_s in ms_s if not st_s.get("is_text_only", False)]
                            non_meta_ms_s = [st_s for st_s in ms_s if not st_s.get("is_param_meta", False)]
                            check_ms_s = bin_ms_s if bin_ms_s else non_meta_ms_s
                            has_indep_fid = False
                            for st_s in check_ms_s:
                                # A member counts as independent iff it has a non-flat, non-ramp stream AND none of its
                                # candidate decodings is an affine clone of any non-meta blank member's candidate decoding.
                                if any(
                                    _member_pair_cloned(st_s, st_b)[0]
                                    for st_b in ms_b
                                    if not (has_bin_both and st_b.get("is_param_meta", False))
                                ):
                                    continue
                                for _, s_vals in st_s.get("cands", ()):
                                    arr_fs = np.asarray(s_vals, dtype=float)
                                    if float(np.std(arr_fs)) <= 1e-12:
                                        continue
                                    is_ramp_f, _ = _is_affine_blank_clone(
                                        s_vals,
                                        np.arange(len(s_vals), dtype=float).tolist(),
                                        r2_thresh=0.99995,
                                        resid_thresh=0.005,
                                        allow_shift=False,
                                        linear_only=True,
                                    )
                                    if not is_ramp_f:
                                        has_indep_fid = True
                                        break
                                if has_indep_fid:
                                    break
                            if not has_indep_fid:
                                ok_files = False
                                detail["error"] = "RAW_FID_ZIP sample has zero independent non-blank-cloned FID numeric payloads"
            if rf["modality"] == "SC_XRD":
                cc_p = rf.get("checkcif_report_path")
                if not _nonempty_file(cc_p):
                    ok_files = False
                    detail["checkcif_error"] = "Missing checkCIF report"
                else:
                    cc_txt = (staged / cc_p).read_text(encoding="utf-8", errors="ignore")
                    if not re.search(r"(?i)(?:alert\s+level|plat\d+|checkcif)", cc_txt):
                        ok_files = False
                        detail["checkcif_error"] = "checkCIF report lacks standard Alert level / PLAT entries"
            if not ok_files:
                provenance_ok = False
                err_codes.append(ERR_UNPROVENANCED_SPECTRUM)
            raw_checks.append({"modality": rf["modality"], "format": fmt, "file_path": fp, "provenance_ok": ok_files, **detail})
        checks["assay_files"] = raw_checks
        ceiling = "ASSAY_PROVENANCED" if provenance_ok else "PROVENANCE_INCOMPLETE"

    return {"error_codes": unique_error_codes(err_codes), "checks": checks, "ceiling": ceiling}


def verify_chemistry_manifest_and_assay(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Verify Chemistry manifest (.xyz/.cif) & assay (.jdx/.cif/CSV/mzML) provenance INSIDE OS sandbox."""
    cfg = SandboxConfig(cpu_limit_sec=45, wall_timeout_sec=60, memory_limit_mb=512)
    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=exc.message)
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="chem-manifest-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        manifest_paths = [f["path"] for f in artifact["artifact_manifest"]["files"]]
        sbx, out = _run_internal_sandboxed(
            "_sbx_verify_chem_manifest",
            {"domain_input": artifact["domain_input"], "staged": str(staged.resolve()), "manifest_paths": manifest_paths},
            cwd=staged, cfg=cfg,
        )
        if sbx.escape_violations_detected or not out:
            ec = [ERR_SANDBOX_VIOLATION if sbx.escape_violations_detected else ERR_UNPINNED_CHEMISTRY_MANIFEST]
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="chem-manifest-verifier", engine_version="2.1.0",
                engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx,
                status="SANDBOX_VIOLATION" if sbx.escape_violations_detected else "REJECTED",
                epistemic_ceiling="REJECTED", error_codes=ec,
                machine_checks={"stderr_tail": sbx.stderr[-300:]},
            )
        err_codes = list(out["error_codes"])
        checks_out = dict(out["checks"])
        if isinstance(formalization, dict):
            _f_stmt_c = str(formalization.get("statement_representation") or "").strip()
            _f_sha_c = formalization.get("statement_canonical_sha256")
            if _f_stmt_c and _f_sha_c is not None:
                _c_stmt_c = _f_stmt_c[len("PP_ALL:"):].strip() if _f_stmt_c.startswith("PP_ALL:") else _f_stmt_c
                if str(_f_sha_c).strip() != sha256_text(_c_stmt_c):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks_out["formalization_binding_error"] = "Formalization statement_canonical_sha256 mismatch"
            if _f_stmt_c and "formalization_binding_error" not in checks_out:
                from plumb_engine.chem_formula import parse_chemical_formula_and_charge as _parse_cf_c

                from plumb_engine.chem_formula import parse_chemical_formula_charge_and_isotopes as _parse_cf_iso_c

                def _norm_csig(ft: str) -> Optional[Tuple[Any, ...]]:
                    try:
                        fc, _, niso = _parse_cf_iso_c(ft)
                    except Exception:
                        return None
                    if not fc:
                        return None
                    nfc = dict(fc)
                    for _ds in ("D", "T"):
                        if _ds in nfc:
                            _c = int(nfc.pop(_ds))
                            nfc["H"] = nfc.get("H", 0) + _c
                    return (tuple(sorted(nfc.items())), tuple(sorted((k, v) for k, v in niso.items() if v > 0)))

                _QC_NON_FORMULA_TOKENS_C = {
                    "CCSD(T)", "CCSD", "CISD", "CC2", "CC3", "MP2", "MP3", "MP4",
                    "B3LYP", "BP86", "B3PW91", "B97", "PW91", "PBE", "PBE0", "TPSS", "BLYP", "OLYP", "M06", "M062X", "M06L", "MN15",
                    "RHF", "UHF", "ROHF", "DFT", "SCF", "CASPT2", "CASSCF", "TDDFT", "MRCI", "GGA", "LDA",
                    "C1", "C2", "C3", "C4", "C6", "C2v", "C3v", "C4v", "C2h", "C3h", "Cs", "Ci", "Cn",
                    "D3", "D3BJ", "D4", "D2h", "D3h", "D4h", "D6h", "D2d", "D3d", "Td", "Oh", "Ih",
                    "S0", "S1", "S2", "S3", "S4", "S5", "S6", "T0", "T1", "T2",
                }
                _pin_csigs: Set[Tuple[Any, ...]] = set()
                for _m_tokc in re.finditer(r"(?:\[\d+[A-Z][a-z]?\]\d*|[A-Z][a-z]?\d*|\([A-Za-z0-9\[\]]+\)\d*)+", _f_stmt_c):
                    _tok = _m_tokc.group(0)
                    if len(_tok) < 2 or len(_tok) > 32 or _tok in _QC_NON_FORMULA_TOKENS_C:
                        continue
                    _before_cc = _f_stmt_c[max(0, _m_tokc.start() - 8) : _m_tokc.start()]
                    _after_cc = _f_stmt_c[_m_tokc.end() : _m_tokc.end() + 24]
                    if re.match(r"^(?:-D\d(?:BJ)?)?/(?:def2|6-31|3-21|cc-pV|aug-cc|STO-|LANL|TZVP|DZP|SVP)", _after_cc, re.I):
                        continue
                    if _tok == "D2" and (_before_cc.endswith("-") or re.search(r"(?i)\b(?:symmetry|point\s+group|dispersion)\b", _f_stmt_c[max(0, _m_tokc.start() - 24) : _m_tokc.end() + 24])):
                        continue
                    if _tok == "HF" and (_after_cc.startswith("/") or re.search(r"(?i)\b(?:hartree|fock|level|theory|method|basis|functional)\b", _f_stmt_c[max(0, _m_tokc.start() - 24) : _m_tokc.end() + 24])):
                        continue
                    if not (("[" in _tok and "]" in _tok) or any(ch.isdigit() for ch in _tok) or sum(1 for ch in _tok if ch.isupper()) >= 2):
                        continue
                    if _tok.isalpha() and _tok.isupper() and _tok not in {"CO", "NO", "HF", "HI", "HD", "HT", "DT", "HDO", "HTO", "HCN", "KOH", "OH", "CN", "SO"}:
                        continue
                    _s = _norm_csig(_tok)
                    if _s is not None:
                        _pin_csigs.add(_s)
                # Bind strictly to canonical species identities with non-zero net stoichiometric participation
                # (blocking duplicate-species_id identical-InChIKey spectators AND safe against den==0!).
                _di_c = artifact.get("domain_input") or {}
                _sid_to_ckey_c: Dict[str, Any] = {}
                for _sp_kc in (_di_c.get("species_registry") or []):
                    if isinstance(_sp_kc, dict) and _sp_kc.get("species_id"):
                        _sid_kc = str(_sp_kc["species_id"])
                        _ik_kc = str(_sp_kc.get("inchikey") or "").strip().upper()
                        _smi_kc = str(_sp_kc.get("canonical_smiles") or "").strip()
                        if _ik_kc:
                            _sid_to_ckey_c[_sid_kc] = ("IK", _ik_kc)
                        elif _smi_kc:
                            try:
                                from engines._symbolic.chem_stoich import parse_smiles_with_rdkit as _ps_c
                                _, _, _, _rik_c, _csmi_c = _ps_c(_smi_kc)
                                _sid_to_ckey_c[_sid_kc] = ("IK", _rik_c) if _rik_c else ("SMI", _csmi_c)
                            except Exception:
                                _sid_to_ckey_c[_sid_kc] = ("SMI", _smi_kc)
                        else:
                            _fs_kc = _norm_csig(str(_sp_kc.get("formula") or ""))
                            _sid_to_ckey_c[_sid_kc] = ("F", _fs_kc, int(_sp_kc.get("formal_charge") or 0)) if _fs_kc else ("ID", _sid_kc)
                _active_ckeys_c: Set[Any] = set()
                for _rxn_c in (_di_c.get("reactions") or []):
                    if isinstance(_rxn_c, dict):
                        _net_cc: Dict[Any, Fraction] = {}
                        for _side_c, _sgn_c in (("reactants", -1), ("products", 1)):
                            for _term_c in (_rxn_c.get(_side_c) or []):
                                if isinstance(_term_c, dict) and _term_c.get("species_id"):
                                    _sid_c = str(_term_c["species_id"])
                                    _ck_c = _sid_to_ckey_c.get(_sid_c, ("ID", _sid_c))
                                    _co = _term_c.get("coeff")
                                    try:
                                        if isinstance(_co, dict) and "num" in _co and "den" in _co:
                                            _cvc = Fraction(int(_co["num"]), int(_co["den"]))
                                        else:
                                            _cvc = Fraction(str(_co or 1))
                                    except (ValueError, ZeroDivisionError, TypeError):
                                        continue
                                    _net_cc[_ck_c] = _net_cc.get(_ck_c, Fraction(0)) + _sgn_c * _cvc
                        for _ck_c, _nvc in _net_cc.items():
                            if _nvc != 0:
                                _active_ckeys_c.add(_ck_c)
                _geom_el_tup: Optional[Tuple[Tuple[str, int], ...]] = None
                if not _active_ckeys_c:
                    for _gk in ("geometry_check", "coords_check"):
                        _gc = checks_out.get(_gk)
                        if isinstance(_gc, dict) and _gc.get("ok"):
                            _gels = _gc.get("elements") or _gc.get("element_counts")
                            if isinstance(_gels, dict) and _gels:
                                _gnorm: Dict[str, int] = {}
                                for _ek, _ev in _gels.items():
                                    _ekn = "H" if str(_ek) in ("D", "T") else str(_ek)
                                    _gnorm[_ekn] = _gnorm.get(_ekn, 0) + int(_ev)
                                _geom_el_tup = tuple(sorted(_gnorm.items()))
                                break
                _decl_csigs: Set[Tuple[Any, ...]] = set()
                for _sp_c in (_di_c.get("species_registry") or []):
                    if isinstance(_sp_c, dict) and _sp_c.get("formula"):
                        _sid_sc = str(_sp_c.get("species_id") or "")
                        _ck_sc = _sid_to_ckey_c.get(_sid_sc, ("ID", _sid_sc))
                        if _active_ckeys_c and _ck_sc not in _active_ckeys_c:
                            continue
                        _ds = _norm_csig(str(_sp_c["formula"]))
                        if _ds is not None:
                            if _geom_el_tup is not None and _ds[0] != _geom_el_tup:
                                continue
                            _decl_csigs.add(_ds)
                if _pin_csigs and (_decl_csigs or _geom_el_tup is not None):
                    _ubiq_c = {((("O", 2),), ()), ((("H", 2),), ()), ((("H", 2), ("O", 1)), ()), ((("N", 2),), ())}
                    _req_c = (_pin_csigs - _ubiq_c) or _pin_csigs
                    if not (_req_c <= _decl_csigs):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks_out["formalization_binding_error"] = "Formalization target formulas are not fully covered by active artifact species"
        err_codes = unique_error_codes(err_codes)
        ceiling = out["ceiling"]
        status = "REJECTED" if err_codes else "VERIFIED"
        if err_codes and ceiling != "PROVENANCE_INCOMPLETE":
            ceiling = "REJECTED"
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="chem-manifest-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes,
            machine_checks=checks_out,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)


# ===========================================================================
# 4. Biology Raw-CSV Verifier-Computed Pseudobulk/Permutation + Signed Commitments
# ===========================================================================

