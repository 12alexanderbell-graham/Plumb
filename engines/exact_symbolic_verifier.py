"""Plumb Engine 2 — Exact SAT/SMT, symbolic algebra, physics symmetry, and RDKit chemistry verifier.

This module is the single public entry point for Plumb's exact symbolic and computational
verifiers. The full implementations live in focused submodules under `engines/_symbolic/`
(`common.py`, `sat_sos.py`, `physics_sym.py`, and `chem_stoich.py`) and are re-exported here
so all existing callers work unchanged.
"""
from __future__ import annotations

from ._symbolic.common import *  # noqa: F401,F403
from ._symbolic.common import (  # noqa: F401
    ENGINE_SHA, PLUMB_ROOT, _is_strict_int, _run_internal_sandboxed, _run_untrusted_python,
)
from ._symbolic.sat_sos import (  # noqa: F401
    _check_formalization_poly_binding, _parse_exact_rational, _sbx_verify_cas_identity,
    _sbx_verify_sat, _sbx_verify_sos, parse_dimacs_cnf, parse_real_polynomial_ast,
    verify_exact_sos_ldlt, verify_lrat_proof, verify_math_1b_artifact, verify_sat_assignment_witness,
)
from ._symbolic.physics_sym import (  # noqa: F401
    AngleVec, CONST_SI_DIMS, DimVec, SI_BASES, ZERO_ANG, ZERO_DIM,
    _ANGLE_TAG_MAP, _SAFE_INVARIANT_FUNCS, _ang_add, _ang_fmt, _ang_from_tag,
    _ang_scale, _ang_sub, _dim_add, _dim_fmt, _dim_from_dict, _dim_scale, _dim_sub,
    _eval_dim_expr, _eval_invariant_ast, _extract_rational_const, _is_zero_literal,
    _parse_and_validate_invariant_ast, _parse_physics_sympy_ast,
    _sbx_verify_physics_dims, _sbx_verify_physics_ode_lie_derivative, _verify_natural_unit_reduction,
    verify_physics_dimensions_and_symmetries,
)
from ._symbolic.chem_stoich import (  # noqa: F401
    _NONMETAL_POLYATOMIC_ION_ELS, _VALID_CHEMICAL_ELEMENTS,
    _sbx_verify_chemistry_stoich, parse_chemical_formula_and_charge,
    parse_smiles_formula_and_charge, parse_smiles_with_rdkit,
    verify_chemistry_identity_and_stoichiometry,
)
