"""Zero-dependency chemical formula and ionic charge parser.

Parses molecular formulas (including nested parentheses, isotopes, and polyatomic ions) into exact atom-count and charge dictionaries for stoichiometry conservation checks.
"""
from __future__ import annotations

import re
from typing import Dict, List, Optional, Set, Tuple

_VALID_CHEMICAL_ELEMENTS: Set[str] = {
    "H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne", "Na", "Mg", "Al", "Si", "P", "S", "Cl", "Ar",
    "K", "Ca", "Sc", "Ti", "V", "Cr", "Mn", "Fe", "Co", "Ni", "Cu", "Zn", "Ga", "Ge", "As", "Se", "Br", "Kr",
    "Rb", "Sr", "Y", "Zr", "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "Cd", "In", "Sn", "Sb", "Te", "I", "Xe",
    "Cs", "Ba", "La", "Ce", "Pr", "Nd", "Pm", "Sm", "Eu", "Gd", "Tb", "Dy", "Ho", "Er", "Tm", "Yb", "Lu",
    "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt", "Au", "Hg", "Tl", "Pb", "Bi", "Po", "At", "Rn",
    "Fr", "Ra", "Ac", "Th", "Pa", "U", "Np", "Pu", "Am", "Cm", "Bk", "Cf", "Es", "Fm", "Md", "No", "Lr",
    "Rf", "Db", "Sg", "Bh", "Hs", "Mt", "Ds", "Rg", "Cn", "Nh", "Fl", "Mc", "Lv", "Ts", "Og",
    "D", "T",
}

_NONMETAL_POLYATOMIC_ION_ELS: Set[str] = {
    "H", "C", "N", "O", "F", "P", "S", "Cl", "Se", "Br", "I", "He", "Ne", "Ar", "Kr", "Xe", "Rn", "D", "T",
}


def parse_chemical_formula_charge_and_isotopes(
    formula: str,
) -> Tuple[Dict[str, int], Optional[int], Dict[str, int]]:
    """Parse chemical formula, optional explicit trailing charge suffix, AND exact scaled isotope counts
    (respecting nested group multipliers `([13C]O2)2` and hydrate/adduct multipliers `2[13C]O2`, and rejecting
    contradictory isotope tags like `[3D]` or `[2T]` — closes Subsystem 4 Hole #5!)."""
    f = formula.strip()
    if not f:
        raise ValueError(f"Empty chemical formula {formula!r}")
    if f in ("e-", "e^-"):
        return {}, -1, {}

    def _strip_charge_suffix(part_s: str) -> Tuple[str, Optional[int]]:
        ps = part_s.strip()
        if not ps:
            raise ValueError(f"Empty component in chemical formula {formula!r}")
        if ps in ("e-", "e^-"):
            return "", -1
        m_caret = re.search(r"\^(\d*)([+-])$", ps)
        m_sign_num = re.search(r"([+-])(\d+)$", ps)
        m_bracket_ion = re.search(r"\](\d+)([+-])$", ps)
        # Do NOT misparse isotope-bracketed polyatomic ions like `[2H]2+` (D2+) or `[18O]2-`
        # as coordination complexes `[Fe(CN)6]4-`!
        if m_bracket_ion and re.search(r"\[\d+[A-Z][a-z]?\]\d+[+-]$", ps):
            m_bracket_ion = None
        m_single_ion = re.match(r"^([A-Z][a-z]?)(\d+)([+-])$", ps)
        if m_caret:
            mag = int(m_caret.group(1)) if m_caret.group(1) else 1
            if mag <= 0:
                raise ValueError(f"Non-positive explicit charge magnitude in formula {formula!r}")
            return ps[: m_caret.start()], (mag if m_caret.group(2) == "+" else -mag)
        if m_sign_num:
            mag = int(m_sign_num.group(2))
            if mag <= 0:
                raise ValueError(f"Non-positive explicit charge magnitude in formula {formula!r}")
            return ps[: m_sign_num.start()], (mag if m_sign_num.group(1) == "+" else -mag)
        if m_bracket_ion:
            # Pass v19 S6- + Pass v20 S6-Standard IUPAC bracketed complex ion charge suffix `[Fe(CN)6]4-`, `[Fe(CN)6]3-·2H2O`
            mag = int(m_bracket_ion.group(1))
            if mag <= 0:
                raise ValueError(f"Non-positive explicit charge magnitude in formula {formula!r}")
            return ps[: m_bracket_ion.start() + 1], (mag if m_bracket_ion.group(2) == "+" else -mag)
        if m_single_ion and m_single_ion.group(3) == "+" and m_single_ion.group(1) not in _NONMETAL_POLYATOMIC_ION_ELS:
            mag = int(m_single_ion.group(2))
            if mag <= 0:
                raise ValueError(f"Non-positive explicit charge magnitude in formula {formula!r}")
            return m_single_ion.group(1), mag
        if ps.endswith(("+", "-")):
            return ps[:-1], (1 if ps[-1] == "+" else -1)
        return ps, None

    def _parse_component(comp: str) -> Tuple[Dict[str, int], Optional[int], Dict[str, int]]:
        if not comp:
            raise ValueError(f"Empty component in chemical formula {formula!r}")
        comp_mult = 1
        m_lead = re.match(r"^(\d+)(.+)$", comp)
        if m_lead:
            comp_mult = int(m_lead.group(1))
            if comp_mult <= 0:
                raise ValueError(f"Non-positive hydrate/adduct stoichiometric multiplier in {formula!r}")
            comp = m_lead.group(2)
        comp, comp_charge = _strip_charge_suffix(comp)
        if not comp:
            if comp_charge is not None:
                return {}, comp_charge * comp_mult, {}
            raise ValueError(f"Empty chemical formula body in {formula!r}")
        stack: List[Tuple[str, Dict[str, int], Dict[str, int]]] = [("", {}, {})]
        i, n = 0, len(comp)
        while i < n:
            ch = comp[i]
            if ch == "[":
                m_iso_br = re.match(r"\[(\d+)([A-Z][a-z]?)\](\d*)", comp[i:])
                if m_iso_br:
                    mass_num = int(m_iso_br.group(1))
                    el_raw = m_iso_br.group(2)
                    if mass_num <= 0 or el_raw not in _VALID_CHEMICAL_ELEMENTS:
                        raise ValueError(f"Invalid isotope-bracketed atom {m_iso_br.group(0)!r} in formula {formula!r}")
                    cnt_iso = int(m_iso_br.group(3)) if m_iso_br.group(3) else 1
                    if m_iso_br.group(3) and cnt_iso <= 0:
                        raise ValueError(f"Non-positive isotope stoichiometric count in formula {formula!r}")
                    if el_raw == "D" and mass_num != 2:
                        raise ValueError(f"Contradictory deuterium mass number {m_iso_br.group(0)!r} in formula {formula!r}")
                    if el_raw == "T" and mass_num != 3:
                        raise ValueError(f"Contradictory tritium mass number {m_iso_br.group(0)!r} in formula {formula!r}")
                    if el_raw in ("H", "D") and mass_num == 2:
                        el_key = "D"
                        iso_key_s = "2H"
                    elif el_raw in ("H", "T") and mass_num == 3:
                        el_key = "T"
                        iso_key_s = "3H"
                    else:
                        el_key = el_raw
                        iso_key_s = f"{mass_num}{el_raw}"
                    stack[-1][1][el_key] = stack[-1][1].get(el_key, 0) + cnt_iso
                    stack[-1][2][iso_key_s] = stack[-1][2].get(iso_key_s, 0) + cnt_iso
                    i += len(m_iso_br.group(0))
                    continue
            if ch in ("(", "["):
                stack.append((ch, {}, {}))
                i += 1
            elif ch in (")", "]"):
                expected_open = "(" if ch == ")" else "["
                if len(stack) < 2 or stack[-1][0] != expected_open:
                    raise ValueError(f"Unbalanced {ch!r} in chemical formula {formula!r}")
                i += 1
                m = re.match(r"\d+", comp[i:])
                mult = int(m.group(0)) if m else 1
                if m:
                    if mult <= 0:
                        raise ValueError(f"Non-positive group stoichiometric multiplier in chemical formula {formula!r}")
                    i += len(m.group(0))
                _, group, grp_iso = stack.pop()
                if not group:
                    raise ValueError(f"Empty grouped expression in chemical formula {formula!r}")
                for el, cnt in group.items():
                    stack[-1][1][el] = stack[-1][1].get(el, 0) + cnt * mult
                for ik, icnt in grp_iso.items():
                    stack[-1][2][ik] = stack[-1][2].get(ik, 0) + icnt * mult
            elif ch.isupper():
                m = re.match(r"([A-Z][a-z]?)(\d*)", comp[i:])
                assert m is not None
                el = m.group(1)
                if el not in _VALID_CHEMICAL_ELEMENTS:
                    raise ValueError(f"Unknown chemical element symbol {el!r} in formula {formula!r}")
                cnt = int(m.group(2)) if m.group(2) else 1
                if m.group(2) and cnt <= 0:
                    raise ValueError(f"Non-positive stoichiometric count {m.group(2)!r} for {el!r} in formula {formula!r}")
                stack[-1][1][el] = stack[-1][1].get(el, 0) + cnt
                if el == "D":
                    stack[-1][2]["2H"] = stack[-1][2].get("2H", 0) + cnt
                elif el == "T":
                    stack[-1][2]["3H"] = stack[-1][2].get("3H", 0) + cnt
                i += len(m.group(0))
            else:
                raise ValueError(f"Invalid token {ch!r} in chemical formula {formula!r}")
        if len(stack) != 1:
            raise ValueError(f"Unbalanced brackets/parentheses in chemical formula {formula!r}")
        if not stack[0][1]:
            raise ValueError(f"No valid chemical elements in formula {formula!r}")
        scaled_charge = (comp_charge * comp_mult) if comp_charge is not None else None
        if comp_mult != 1:
            return (
                {el: cnt * comp_mult for el, cnt in stack[0][1].items()},
                scaled_charge,
                {ik: icnt * comp_mult for ik, icnt in stack[0][2].items()},
            )
        return stack[0][1], scaled_charge, stack[0][2]

    parts: List[str] = []
    cur_buf: List[str] = []
    depth_br = 0
    for ch in f:
        if ch in ("(", "["):
            depth_br += 1
            cur_buf.append(ch)
        elif ch in (")", "]"):
            depth_br = max(0, depth_br - 1)
            cur_buf.append(ch)
        elif depth_br == 0 and ch in ("*", "·", "•", "."):
            parts.append("".join(cur_buf).strip())
            cur_buf = []
        else:
            cur_buf.append(ch)
    parts.append("".join(cur_buf).strip())
    total_counts: Dict[str, int] = {}
    total_isotopes: Dict[str, int] = {}
    explicit_charge: Optional[int] = None
    for part in parts:
        c_map, c_chg, c_iso = _parse_component(part)
        for el, cnt in c_map.items():
            total_counts[el] = total_counts.get(el, 0) + cnt
        for ik, icnt in c_iso.items():
            total_isotopes[ik] = total_isotopes.get(ik, 0) + icnt
        if c_chg is not None:
            explicit_charge = (explicit_charge or 0) + c_chg
    if not total_counts:
        raise ValueError(f"No valid chemical elements in formula {formula!r}")
    return total_counts, explicit_charge, total_isotopes


def parse_chemical_formula_and_charge(formula: str) -> Tuple[Dict[str, int], Optional[int]]:
    """Parse chemical formula & optional explicit trailing charge suffix
    (supports `Fe^2+`, `Fe2+`, `Fe+2`, `SO4^2-`, `SO4-2`, `NH4+`, `OH-`, `e-`, AND polyatomic anions
    `O2-` superoxide, `N3-` azide, `I3-` triiodide without misparsing count as charge — closes F-13!)."""
    counts, charge, _ = parse_chemical_formula_charge_and_isotopes(formula)
    return counts, charge
