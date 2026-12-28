"""RDKit molecular identity and exact positive rational stoichiometry verifier.

Validates canonical SMILES, InChIKeys, isotopic formulas, and exact atom/charge balance
across reactants and products using RDKit and exact rational arithmetic.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import _is_strict_int, _run_internal_sandboxed
from plumb_engine.chem_formula import (
    _NONMETAL_POLYATOMIC_ION_ELS,
    _VALID_CHEMICAL_ELEMENTS,
    parse_chemical_formula_and_charge,
    parse_chemical_formula_charge_and_isotopes,
)

def parse_smiles_with_rdkit(smiles: str) -> Tuple[Dict[str, int], int, Dict[str, int], Optional[str], str]:
    """Real RDKit SMILES parser + sanitization + InChIKey generator.

    - Enforces full chemical valence, aromaticity, ring closure, and bracket syntax via `Chem.MolFromSmiles(..., sanitize=True)`.
    - Rejects impossible valences (e.g. hexavalent carbon `C(C)(C)(C)(C)(C)C`), handles heteroaromatics (`c1ccsc1` -> C4H4S),
      atom-mapped SMILES (`[CH4:1]`), isotopes (`[13CH4]`, `[2H]O[2H]`), and multi-component ions.
    - Computes canonical InChIKey via `rdkit.Chem.inchi.MolToInchiKey` for bidirectional identity verification.
    """
    from rdkit import Chem, RDLogger  # type: ignore
    from rdkit.Chem import inchi as rd_inchi  # type: ignore

    RDLogger.DisableLog("rdApp.*")
    s = smiles.strip()
    if not s:
        raise ValueError("Empty SMILES string")
    mol = Chem.MolFromSmiles(s, sanitize=True)
    if mol is None:
        raise ValueError(f"RDKit rejected invalid or chemically impossible SMILES: {smiles!r}")

    mol_h = Chem.AddHs(mol)
    counts: Dict[str, int] = {}
    isotopes: Dict[str, int] = {}
    for atom in mol_h.GetAtoms():
        sym = atom.GetSymbol()
        counts[sym] = counts.get(sym, 0) + 1
        iso = int(atom.GetIsotope())
        if iso > 0:
            iso_key = f"{iso}{sym}"
            isotopes[iso_key] = isotopes.get(iso_key, 0) + 1

    total_charge = int(Chem.GetFormalCharge(mol))
    canonical_smi = str(Chem.MolToSmiles(mol, canonical=True))
    computed_ik: Optional[str] = None
    try:
        ik = rd_inchi.MolToInchiKey(mol)
        if ik and len(ik) == 27:
            computed_ik = ik.upper()
    except Exception:
        computed_ik = None

    return counts, total_charge, isotopes, computed_ik, canonical_smi


def parse_smiles_formula_and_charge(smiles: str) -> Tuple[Dict[str, int], int, Dict[str, int]]:
    """RDKit-backed SMILES -> (element_counts, formal_charge, isotope_counts)."""
    counts, total_charge, isotopes, _ik, _can = parse_smiles_with_rdkit(smiles)
    return counts, total_charge, isotopes


def _sbx_verify_chemistry_stoich(payload: Dict[str, Any]) -> Dict[str, Any]:
    import rdkit  # type: ignore

    di = payload["domain_input"]
    err_codes: List[str] = []
    species_map: Dict[str, Dict[str, Any]] = {}
    identity_reports: List[Dict[str, Any]] = []

    if not di.get("species_registry"):
        err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
    for sp_item in di.get("species_registry", []):
        sid = sp_item["species_id"]
        try:
            f_counts, f_chg = parse_chemical_formula_and_charge(sp_item["formula"])
        except Exception as exc:
            err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
            identity_reports.append({"species_id": sid, "ok": False, "error": str(exc)})
            continue

        if f_chg is not None and f_chg != int(sp_item["formal_charge"]):
            err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
            identity_reports.append({"species_id": sid, "ok": False, "error": f"Formula charge suffix {f_chg} != formal_charge {sp_item['formal_charge']}"})
            continue

        # Pass v24 S6-Enforce quantum-mechanical electron-parity / spin-multiplicity consistency
        # (`(Z_total - formal_charge + spin_multiplicity) % 2 == 1` and `1 <= spin_multiplicity <= n_electrons + 1`)!
        spin_mult_raw = sp_item.get("spin_multiplicity")
        if spin_mult_raw is not None:
            if not _is_strict_int(spin_mult_raw) or int(spin_mult_raw) < 1:
                err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                identity_reports.append({"species_id": sid, "ok": False, "error": f"Invalid spin_multiplicity {spin_mult_raw!r} (must be integer >= 1)"})
                continue
            spin_mult = int(spin_mult_raw)
            from rdkit import Chem as _ChemSpin  # type: ignore
            _pt_spin = _ChemSpin.GetPeriodicTable()
            _z_total = 0
            _z_ok = True
            for _el_sym, _el_cnt in f_counts.items():
                if _el_sym in ("D", "T"):
                    _z_el = 1
                else:
                    try:
                        _z_el = int(_pt_spin.GetAtomicNumber(_el_sym))
                    except Exception:
                        _z_el = 0
                if _z_el <= 0:
                    _z_ok = False
                    break
                _z_total += _z_el * int(_el_cnt)
            if _z_ok:
                _n_elec = _z_total - int(sp_item["formal_charge"])
                if _n_elec < 0 or spin_mult > _n_elec + 1 or ((_n_elec + spin_mult) % 2 != 1):
                    err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                    identity_reports.append({
                        "species_id": sid,
                        "ok": False,
                        "error": (
                            f"Impossible spin_multiplicity={spin_mult} for {sp_item['formula']!r} "
                            f"(formal_charge={sp_item['formal_charge']}, n_electrons={_n_elec}; "
                            "quantum parity requires (n_electrons + spin_multiplicity) odd and 1 <= spin_multiplicity <= n_electrons + 1)"
                        ),
                    })
                    continue

        try:
            f_counts_chk, _, parsed_iso_all = parse_chemical_formula_charge_and_isotopes(str(sp_item.get("formula") or ""))
        except Exception as exc_iso:
            err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
            identity_reports.append({
                "species_id": sid,
                "ok": False,
                "error": f"Invalid isotopic formula {sp_item.get('formula')!r}: {exc_iso}",
            })
            continue
        norm_f_counts = dict(f_counts)
        norm_decl_iso: Dict[str, int] = {}
        for raw_ik, raw_iv in sp_item["isotope_counts"].items():
            ik_str = str(raw_ik).strip()
            m_dt_key = re.fullmatch(r"(\d+)([A-Z][a-z]?)", ik_str)
            if m_dt_key and m_dt_key.group(2) in ("D", "T"):
                ik_str = f"{m_dt_key.group(1)}H"
            norm_decl_iso[ik_str] = norm_decl_iso.get(ik_str, 0) + int(raw_iv)
        # Extract ALL formula-implied isotopes (D, T, [2H], [3H], [13C], [18O], etc.) including nested/adduct multipliers!
        for iso_sym in ("D", "T"):
            if iso_sym in norm_f_counts:
                cnt_dt = int(norm_f_counts.pop(iso_sym))
                norm_f_counts["H"] = int(norm_f_counts.get("H", 0)) + cnt_dt
        formula_implied_iso: Dict[str, int] = dict(parsed_iso_all)
        iso_formula_conflict = False
        for iso_key, cnt_imp in formula_implied_iso.items():
            if iso_key in norm_decl_iso:
                if int(norm_decl_iso[iso_key]) != cnt_imp:
                    err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                    identity_reports.append({
                        "species_id": sid,
                        "ok": False,
                        "error": (
                            f"Formula {sp_item['formula']!r} specifies {cnt_imp}x {iso_key} "
                            f"but isotope_counts declared {norm_decl_iso[iso_key]}"
                        ),
                    })
                    iso_formula_conflict = True
                    break
            else:
                norm_decl_iso[iso_key] = cnt_imp
        if iso_formula_conflict:
            continue

        # Validate isotope_counts against normalized elemental counts on ALL representations
        # (including PERIODIC_CRYSTAL_CIF and POLYMER_OR_NONSTOICH!)
        iso_by_el: Dict[str, int] = {}
        iso_valid = True
        for iso_k, iso_cnt in norm_decl_iso.items():
            m_iso = re.fullmatch(r"(\d+)([A-Z][a-z]?)", str(iso_k))
            if not m_iso or int(iso_cnt) < 0 or int(m_iso.group(1)) <= 0:
                err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                identity_reports.append({"species_id": sid, "ok": False, "error": f"Invalid isotope tag or count {iso_k!r}: {iso_cnt}"})
                iso_valid = False
                break
            el_base = m_iso.group(2)
            if el_base in ("D", "T"):
                el_base = "H"
            iso_by_el[el_base] = iso_by_el.get(el_base, 0) + int(iso_cnt)
        if not iso_valid:
            continue
        for el_base, iso_sum in iso_by_el.items():
            if iso_sum > int(norm_f_counts.get(el_base, 0)):
                err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                identity_reports.append({
                    "species_id": sid,
                    "ok": False,
                    "error": f"Declared isotope_counts sum ({iso_sum} for {el_base}) exceeds formula atom count ({norm_f_counts.get(el_base, 0)})",
                })
                iso_valid = False
                break
        if not iso_valid:
            continue

        smiles = sp_item.get("canonical_smiles")
        computed_ik: Optional[str] = None
        if sp_item["representation_kind"] == "MOLECULAR_INCHI_SMILES" and not smiles:
            err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
            identity_reports.append({"species_id": sid, "ok": False, "error": "MOLECULAR_INCHI_SMILES missing canonical_smiles"})
            continue
        if smiles:
            # Always verify canonical_smiles via RDKit whenever present (normalizing D/T isotopes to H + 2H/3H!)
            try:
                s_counts, s_chg, s_iso, computed_ik, _can = parse_smiles_with_rdkit(smiles)
                if s_counts != norm_f_counts:
                    err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                    identity_reports.append({"species_id": sid, "ok": False, "error": f"RDKit SMILES formula {s_counts} != declared formula {norm_f_counts}"})
                    continue
                if s_chg != int(sp_item["formal_charge"]):
                    err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                    identity_reports.append({"species_id": sid, "ok": False, "error": f"RDKit SMILES charge {s_chg} != declared {sp_item['formal_charge']}"})
                    continue
                if s_iso != norm_decl_iso:
                    err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                    identity_reports.append({"species_id": sid, "ok": False, "error": f"RDKit SMILES isotopes {s_iso} != declared isotope_counts {norm_decl_iso}"})
                    continue
                decl_ik = (sp_item.get("inchikey") or "").strip().upper()
                if decl_ik:
                    if not computed_ik:
                        err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                        identity_reports.append({"species_id": sid, "ok": False, "error": "RDKit could not compute InChIKey to cross-check declared inchikey"})
                        continue
                    if computed_ik != decl_ik:
                        err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                        identity_reports.append({"species_id": sid, "ok": False, "error": f"RDKit InChIKey {computed_ik} != declared inchikey {decl_ik}"})
                        continue
            except Exception as exc:
                err_codes.append(ERR_CHEMICAL_IDENTITY_MISMATCH)
                identity_reports.append({"species_id": sid, "ok": False, "error": str(exc)})
                continue

        clean_iso_map = {k: v for k, v in norm_decl_iso.items() if v > 0}
        if computed_ik:
            canon_identity_key: Tuple[Any, ...] = ("IK", computed_ik, int(sp_item["formal_charge"]))
        else:
            canon_identity_key = (
                "NO_IK",
                sp_item["representation_kind"],
                str(sp_item.get("cif_path") or "").strip(),
                str(sp_item.get("polymer_repeat_unit_smiles") or "").strip(),
                tuple(sorted(norm_f_counts.items())),
                tuple(sorted(clean_iso_map.items())),
                int(sp_item["formal_charge"]),
            )
        species_map[sid] = {
            "elements": norm_f_counts,
            "isotopes": clean_iso_map,
            "charge": int(sp_item["formal_charge"]),
            "kind": sp_item["representation_kind"],
            "canonical_key": canon_identity_key,
        }
        rep_entry: Dict[str, Any] = {"species_id": sid, "ok": True, "elements": norm_f_counts, "charge": sp_item["formal_charge"]}
        if computed_ik:
            rep_entry["rdkit_inchikey"] = computed_ik
        identity_reports.append(rep_entry)

    rxn_reports: List[Dict[str, Any]] = []
    for rxn in di.get("reactions", []):
        rid = rxn["reaction_id"]
        el_bal: Dict[str, Fraction] = {}
        iso_bal: Dict[str, Fraction] = {}
        chg_bal = Fraction(0)
        ok = True
        issues: List[str] = []

        net_species: Dict[Any, Fraction] = {}
        for sign, side in ((-1, rxn["reactants"]), (+1, rxn["products"])):
            for term in side:
                sid = term["species_id"]
                if sid not in species_map:
                    ok = False
                    issues.append(f"Unknown species_id `{sid}`")
                    continue
                num = term["coeff"]["num"]
                den = term["coeff"]["den"]
                if not (_is_strict_int(num) and _is_strict_int(den)) or num <= 0 or den <= 0:
                    ok = False
                    issues.append(f"Stoichiometric coefficient for `{sid}` must be strictly positive rational")
                    continue
                coeff = Fraction(num, den) * sign
                sp_d = species_map[sid]
                ckey = sp_d["canonical_key"]
                net_species[ckey] = net_species.get(ckey, Fraction(0)) + coeff
                for el, cnt in sp_d["elements"].items():
                    el_bal[el] = el_bal.get(el, Fraction(0)) + coeff * cnt
                for iso, cnt in sp_d["isotopes"].items():
                    iso_bal[iso] = iso_bal.get(iso, Fraction(0)) + coeff * cnt
                chg_bal += coeff * sp_d["charge"]

        if ok and all(v == 0 for v in net_species.values()):
            ok = False
            issues.append("Tautological identity reaction (net stoichiometric change is identically zero for all canonical species)")

        bad_el = {el: str(v) for el, v in el_bal.items() if v != 0}
        bad_iso = {iso: str(v) for iso, v in iso_bal.items() if v != 0}
        if bad_el:
            ok = False
            issues.append(f"Elemental imbalance A*nu != 0: {bad_el}")
        if bad_iso:
            ok = False
            issues.append(f"Isotope imbalance I*nu != 0: {bad_iso}")
        if chg_bal != 0:
            ok = False
            issues.append(f"Charge imbalance q^T*nu = {chg_bal} != 0")

        if not ok:
            err_codes.append(ERR_STOICHIOMETRY_IMBALANCE)
        rxn_reports.append({"reaction_id": rid, "ok": ok, "issues": issues})

    return {
        "rdkit_version": str(getattr(rdkit, "__version__", "unknown")),
        "error_codes": unique_error_codes(err_codes),
        "species_identity_checks": identity_reports,
        "reaction_stoichiometry_checks": rxn_reports,
    }


def verify_chemistry_identity_and_stoichiometry(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Run `chem-identity-stoich-verifier` backed by real RDKit inside OS sandbox."""
    cfg = SandboxConfig(cpu_limit_sec=25, wall_timeout_sec=40, memory_limit_mb=512)
    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=exc.message)
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="chem-identity-stoich-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        di = artifact["domain_input"]
        sbx, out = _run_internal_sandboxed(
            "_sbx_verify_chemistry_stoich",
            {"domain_input": di},
            cwd=staged, cfg=cfg,
        )
        if sbx.escape_violations_detected or not out:
            err_codes = [ERR_SANDBOX_VIOLATION if sbx.escape_violations_detected else ERR_CHEMICAL_IDENTITY_MISMATCH]
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="chem-identity-stoich-verifier", engine_version="2.1.0",
                engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx,
                status="SANDBOX_VIOLATION" if sbx.escape_violations_detected else "REJECTED",
                epistemic_ceiling="REJECTED", error_codes=err_codes,
                machine_checks={"stderr_tail": sbx.stderr[-300:]},
            )

        err_codes = list(out["error_codes"])
        empty_rxn_reason: Optional[str] = None
        if not di.get("reactions") and di.get("computational_spec") is None and di.get("experimental_assay_spec") is None:
            err_codes.append(ERR_STOICHIOMETRY_IMBALANCE)
            empty_rxn_reason = (
                "Pure stoichiometry artifact (computational_spec=None, experimental_assay_spec=None) "
                "cannot declare empty reactions: [] (fail-closed)"
            )
        formalization_binding_error: Optional[str] = None
        if isinstance(formalization, dict):
            _f_stmt = str(formalization.get("statement_representation") or "").strip()
            _f_sha = formalization.get("statement_canonical_sha256")
            if _f_stmt and _f_sha is not None:
                _c_stmt = _f_stmt[len("PP_ALL:"):].strip() if _f_stmt.startswith("PP_ALL:") else _f_stmt
                if str(_f_sha).strip() != sha256_text(_c_stmt):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    formalization_binding_error = "Formalization statement_canonical_sha256 mismatch"
            if _f_stmt and formalization_binding_error is None:
                # Extract explicit chemical formulas (including bracketed isotopes `[2H]2O`, `([13C]O2)2` and `D2O`/`HDO`/`CO`/`NO`)
                def _norm_formula_sig(f_txt: str) -> Optional[Tuple[Tuple[Tuple[str, int], ...], Tuple[Tuple[str, int], ...]]]:
                    try:
                        fc, _, niso = parse_chemical_formula_charge_and_isotopes(f_txt)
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

                # Exclude quantum-chemistry method/basis/dispersion/symmetry/electronic-state acronyms (`CCSD(T)`, `BP86`, `B3PW91`, `CC2`, `D4`, `C1`, `C2v`, `HF/6-31G`, `S1`, etc.)
                _QC_NON_FORMULA_TOKENS = {
                    "CCSD(T)", "CCSD", "CISD", "CC2", "CC3", "MP2", "MP3", "MP4",
                    "B3LYP", "BP86", "B3PW91", "B97", "PW91", "PBE", "PBE0", "TPSS", "BLYP", "OLYP", "M06", "M062X", "M06L", "MN15",
                    "RHF", "UHF", "ROHF", "DFT", "SCF", "CASPT2", "CASSCF", "TDDFT", "MRCI", "GGA", "LDA",
                    "C1", "C2", "C3", "C4", "C6", "C2v", "C3v", "C4v", "C2h", "C3h", "Cs", "Ci", "Cn",
                    "D3", "D3BJ", "D4", "D2h", "D3h", "D4h", "D6h", "D2d", "D3d", "Td", "Oh", "Ih",
                    "S0", "S1", "S2", "S3", "S4", "S5", "S6", "T0", "T1", "T2",
                }
                _pin_sigs: Set[Tuple[Any, ...]] = set()
                _pin_raw: List[str] = []
                for _m_tok in re.finditer(r"(?:\[\d+[A-Z][a-z]?\]\d*|[A-Z][a-z]?\d*|\([A-Za-z0-9\[\]]+\)\d*)+", _f_stmt):
                    _tok = _m_tok.group(0)
                    if len(_tok) < 2 or len(_tok) > 32 or _tok in _QC_NON_FORMULA_TOKENS:
                        continue
                    # Skip quantum-chem method/basis/dispersion strings like `HF/6-31G`, `B97-D3/def2-TZVP`, `MP2/cc-pVDZ`
                    _before_seg = _f_stmt[max(0, _m_tok.start() - 8) : _m_tok.start()]
                    _after_seg = _f_stmt[_m_tok.end() : _m_tok.end() + 24]
                    if re.match(r"^(?:-D\d(?:BJ)?)?/(?:def2|6-31|3-21|cc-pV|aug-cc|STO-|LANL|TZVP|DZP|SVP)", _after_seg, re.I):
                        continue
                    if _tok == "D2" and (_before_seg.endswith("-") or re.search(r"(?i)\b(?:symmetry|point\s+group|dispersion)\b", _f_stmt[max(0, _m_tok.start() - 24) : _m_tok.end() + 24])):
                        continue
                    if _tok == "HF" and (_after_seg.startswith("/") or re.search(r"(?i)\b(?:hartree|fock|level|theory|method|basis|functional)\b", _f_stmt[max(0, _m_tok.start() - 24) : _m_tok.end() + 24])):
                        continue
                    _has_br_iso = "[" in _tok and "]" in _tok
                    _has_digit = any(ch.isdigit() for ch in _tok)
                    _upper_cnt = sum(1 for ch in _tok if ch.isupper())
                    if not (_has_br_iso or _has_digit or _upper_cnt >= 2):
                        continue
                    if _tok.isalpha() and _tok.isupper() and _tok not in {"CO", "NO", "HF", "HI", "HD", "HT", "DT", "HDO", "HTO", "HCN", "KOH", "OH", "CN", "SO"}:
                        continue
                    _sig = _norm_formula_sig(_tok)
                    if _sig is not None:
                        _pin_sigs.add(_sig)
                        _pin_raw.append(_tok)
                # Map each species_id to its canonical identity (RDKit InChIKey when available, else formula+charge)
                # so duplicate-species_id identical-InChIKey spectators (`caff_in` -> `caff_out`) cancel to net 0!
                _sid_to_ckey: Dict[str, Any] = {}
                for _ic in (out.get("species_identity_checks") or []):
                    if isinstance(_ic, dict) and _ic.get("species_id"):
                        _ik_v = _ic.get("rdkit_inchikey")
                        if _ik_v:
                            _sid_to_ckey[str(_ic["species_id"])] = ("IK", str(_ik_v).upper())
                for _sp_k in (di.get("species_registry") or []):
                    if isinstance(_sp_k, dict) and _sp_k.get("species_id"):
                        _sid_k = str(_sp_k["species_id"])
                        if _sid_k not in _sid_to_ckey:
                            _ik_sp = str(_sp_k.get("inchikey") or "").strip().upper()
                            if _ik_sp:
                                _sid_to_ckey[_sid_k] = ("IK", _ik_sp)
                            else:
                                _fs_k = _norm_formula_sig(str(_sp_k.get("formula") or ""))
                                _sid_to_ckey[_sid_k] = ("F", _fs_k, int(_sp_k.get("formal_charge") or 0)) if _fs_k else ("ID", _sid_k)
                _active_ckeys: Set[Any] = set()
                for _rxn_b in (di.get("reactions") or []):
                    if isinstance(_rxn_b, dict):
                        _net_c: Dict[Any, Fraction] = {}
                        for _side_b, _sgn in (("reactants", -1), ("products", 1)):
                            for _term_b in (_rxn_b.get(_side_b) or []):
                                if isinstance(_term_b, dict) and _term_b.get("species_id"):
                                    _sid_b = str(_term_b["species_id"])
                                    _ck_b = _sid_to_ckey.get(_sid_b, ("ID", _sid_b))
                                    _coeff_o = _term_b.get("coeff")
                                    try:
                                        if isinstance(_coeff_o, dict) and "num" in _coeff_o and "den" in _coeff_o:
                                            _cv = Fraction(int(_coeff_o["num"]), int(_coeff_o["den"]))
                                        else:
                                            _cv = Fraction(str(_coeff_o or 1))
                                    except (ValueError, ZeroDivisionError, TypeError):
                                        continue
                                    _net_c[_ck_b] = _net_c.get(_ck_b, Fraction(0)) + _sgn * _cv
                        for _ck_b, _nv in _net_c.items():
                            if _nv != 0:
                                _active_ckeys.add(_ck_b)
                _decl_sigs: Set[Tuple[Any, ...]] = set()
                for _sp_d in (di.get("species_registry") or []):
                    if isinstance(_sp_d, dict) and _sp_d.get("formula"):
                        _sid_d = str(_sp_d.get("species_id") or "")
                        _ck_d = _sid_to_ckey.get(_sid_d, ("ID", _sid_d))
                        if _active_ckeys and _ck_d not in _active_ckeys:
                            continue
                        _dsig = _norm_formula_sig(str(_sp_d["formula"]))
                        if _dsig is not None:
                            _decl_sigs.add(_dsig)
                if _pin_sigs and _decl_sigs:
                    _ubiq = {((("O", 2),), ()), ((("H", 2),), ()), ((("H", 2), ("O", 1)), ()), ((("N", 2),), ())}
                    _non_ubiq_pins = _pin_sigs - _ubiq
                    _req_pins = _non_ubiq_pins if _non_ubiq_pins else _pin_sigs
                    if not (_req_pins <= _decl_sigs):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        formalization_binding_error = (
                            f"Formalization target formulas {_pin_raw[:6]} are not fully covered by active reaction species"
                        )
        err_codes = unique_error_codes(err_codes)
        status = "REJECTED" if err_codes else "VERIFIED"
        ceiling = "REJECTED" if err_codes else "STOICHIOMETRICALLY_CONSISTENT"
        mc: Dict[str, Any] = {
            "rdkit_version": out.get("rdkit_version"),
            "species_identity_checks": out["species_identity_checks"],
            "reaction_stoichiometry_checks": out["reaction_stoichiometry_checks"],
        }
        if empty_rxn_reason:
            mc["empty_reactions_rejected"] = empty_rxn_reason
        if formalization_binding_error:
            mc["formalization_binding_error"] = formalization_binding_error
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="chem-identity-stoich-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes,
            machine_checks=mc,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)
