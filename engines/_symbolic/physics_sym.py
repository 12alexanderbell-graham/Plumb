"""Exact rational SI dimensional analysis, angle algebra, and ODE symmetry verifier.

Checks exact 7-vector SI dimensions and (rad, sr) angle exponents, natural-unit reductions,
and symbolic Lie-derivative conservation laws alongside two-run initial-condition scaling tests.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import _is_strict_int, _run_internal_sandboxed, _run_untrusted_python

SI_BASES = ("L", "M", "T", "I", "Theta", "N", "J")
DimVec = Tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]
ZERO_DIM: DimVec = tuple(Fraction(0) for _ in SI_BASES)  # type: ignore

# Exact rational angle dimension vector: (rad_exponent, sr_exponent).
AngleVec = Tuple[Fraction, Fraction]
ZERO_ANG: AngleVec = (Fraction(0), Fraction(0))

_ANGLE_TAG_MAP: Dict[str, AngleVec] = {
    "NONE": (Fraction(0), Fraction(0)),
    "RAD": (Fraction(1), Fraction(0)),
    "PER_RAD": (Fraction(-1), Fraction(0)),
    "SR": (Fraction(0), Fraction(1)),
}


def _ang_from_tag(tag: str) -> AngleVec:
    if tag not in _ANGLE_TAG_MAP:
        raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: unknown angle_tag {tag!r}")
    return _ANGLE_TAG_MAP[tag]


def _ang_add(a: AngleVec, b: AngleVec) -> AngleVec:
    return (a[0] + b[0], a[1] + b[1])


def _ang_sub(a: AngleVec, b: AngleVec) -> AngleVec:
    return (a[0] - b[0], a[1] - b[1])


def _ang_scale(a: AngleVec, f: Fraction) -> AngleVec:
    return (a[0] * f, a[1] * f)


def _ang_fmt(a: AngleVec) -> str:
    if a == ZERO_ANG:
        return "NONE"
    parts = []
    if a[0] != 0:
        parts.append("RAD" if a[0] == 1 else ("PER_RAD" if a[0] == -1 else f"RAD^{a[0]}"))
    if a[1] != 0:
        parts.append("SR" if a[1] == 1 else f"SR^{a[1]}")
    return " ".join(parts)

CONST_SI_DIMS: Dict[str, DimVec] = {
    "c": (Fraction(1), Fraction(0), Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "hbar": (Fraction(2), Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "h": (Fraction(2), Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "G": (Fraction(3), Fraction(-1), Fraction(-2), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "k_B": (Fraction(2), Fraction(1), Fraction(-2), Fraction(0), Fraction(-1), Fraction(0), Fraction(0)),
    "e_charge": (Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
    "m_e": (Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "m_p": (Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "eps_0": (Fraction(-3), Fraction(-1), Fraction(4), Fraction(2), Fraction(0), Fraction(0), Fraction(0)),
    "mu_0": (Fraction(1), Fraction(1), Fraction(-2), Fraction(-2), Fraction(0), Fraction(0), Fraction(0)),
    "N_A": (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(0)),
    "R_gas": (Fraction(2), Fraction(1), Fraction(-2), Fraction(0), Fraction(-1), Fraction(-1), Fraction(0)),
    "sigma_SB": (Fraction(0), Fraction(1), Fraction(-3), Fraction(0), Fraction(-4), Fraction(0), Fraction(0)),
    "g_0": (Fraction(1), Fraction(0), Fraction(-2), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
}


class _SymbolicExponentRequired(Exception):
    """Raised when an equation uses a dimensionless symbolic exponent (e.g. `P * V**gamma`) on a dimensionful base."""


def _dim_from_dict(d: Dict[str, Dict[str, int]]) -> DimVec:
    return tuple(Fraction(int(d[b]["num"]), int(d[b]["den"])) for b in SI_BASES)  # type: ignore


def _dim_add(a: DimVec, b: DimVec) -> DimVec:
    return tuple(x + y for x, y in zip(a, b))  # type: ignore


def _dim_sub(a: DimVec, b: DimVec) -> DimVec:
    return tuple(x - y for x, y in zip(a, b))  # type: ignore


def _dim_scale(a: DimVec, f: Fraction) -> DimVec:
    return tuple(x * f for x in a)  # type: ignore


def _dim_fmt(a: DimVec) -> str:
    parts = [f"{b}^{v}" for b, v in zip(SI_BASES, a) if v != 0]
    return " ".join(parts) if parts else "1"


def _extract_rational_const(node: ast.AST) -> Optional[Fraction]:
    if isinstance(node, ast.Constant) and _is_strict_int(node.value):
        return Fraction(node.value, 1)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        v = _extract_rational_const(node.operand)
        return -v if v is not None else None
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        l = _extract_rational_const(node.left)
        r = _extract_rational_const(node.right)
        if l is not None and r is not None and r != 0:
            return l / r
    return None


def _is_zero_literal(node: ast.AST) -> bool:
    """True iff `node` is an exact additive-identity literal `0` (or `0.0`, `+0`, `-0`), NOT `bool`."""
    if isinstance(node, ast.Constant):
        return (not isinstance(node.value, bool)) and isinstance(node.value, (int, float)) and node.value == 0
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _is_zero_literal(node.operand)
    return False


def _eval_dim_expr(
    node: ast.AST,
    sym_table: Dict[str, Tuple[DimVec, AngleVec, Tuple[int, int, str]]],
) -> Tuple[DimVec, AngleVec, Tuple[int, int, str]]:
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool):
            raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: boolean constant forbidden in physics equation")
        if isinstance(node.value, (int, float)):
            return ZERO_DIM, ZERO_ANG, (0, 0, "NONE")
        raise ValueError(f"Unsupported constant {node.value!r}")

    if isinstance(node, ast.Name):
        if node.id in sym_table:
            return sym_table[node.id]
        if node.id in ("pi", "e"):
            return ZERO_DIM, ZERO_ANG, (0, 0, "NONE")
        raise ValueError(f"Undeclared physical quantity `{node.id}`")

    if isinstance(node, ast.UnaryOp):
        d, ang, tr = _eval_dim_expr(node.operand, sym_table)
        if isinstance(node.op, (ast.UAdd, ast.USub)):
            return d, ang, tr
        raise ValueError(f"Unsupported unary op {type(node.op).__name__}")

    if isinstance(node, ast.BinOp):
        ld, la, lt = _eval_dim_expr(node.left, sym_table)
        rd, ra, rt = _eval_dim_expr(node.right, sym_table)
        if isinstance(node.op, (ast.Add, ast.Sub)):
            # Literal `0` is the additive identity for any physical dimension/angle/tensor rank (closes 
            if _is_zero_literal(node.left):
                return rd, ra, rt
            if _is_zero_literal(node.right):
                return ld, la, lt
            if ld != rd:
                raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: cannot add/subtract [{_dim_fmt(ld)}] and [{_dim_fmt(rd)}]")
            if la != ra:
                raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: angle-dimension mismatch {_ang_fmt(la)} vs {_ang_fmt(ra)}")
            if lt != rt:
                raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: tensor rank/signature mismatch {lt} vs {rt}")
            return ld, la, lt
        if isinstance(node.op, ast.Mult):
            ang = _ang_add(la, ra)
            sig = lt[2] if lt[2] != "NONE" else rt[2]
            if lt[2] != "NONE" and rt[2] != "NONE" and lt[2] != rt[2]:
                raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: metric signature mismatch {lt[2]} vs {rt[2]}")
            return _dim_add(ld, rd), ang, (lt[0] + rt[0], lt[1] + rt[1], sig)
        if isinstance(node.op, ast.Div):
            if _is_zero_literal(node.right):
                raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: division by literal zero in physics equation")
            ang = _ang_sub(la, ra)
            if rt[0] != 0 or rt[1] != 0:
                raise ValueError("ERR_TENSOR_OR_UNIT_DROP: cannot divide by non-scalar tensor")
            return _dim_sub(ld, rd), ang, lt
        if isinstance(node.op, ast.Pow):
            if lt[0] != 0 or lt[1] != 0:
                raise ValueError("ERR_TENSOR_OR_UNIT_DROP: cannot raise non-scalar tensor to a power without contraction")
            if rd != ZERO_DIM or ra != ZERO_ANG:
                raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: exponent must be dimensionless and angle-free")
            if rt[0] != 0 or rt[1] != 0:
                raise ValueError("ERR_TENSOR_OR_UNIT_DROP: exponent must be scalar")
            exp_val = _extract_rational_const(node.right)
            if exp_val is None:
                if ld == ZERO_DIM and la == ZERO_ANG:
                    return ZERO_DIM, ZERO_ANG, (0, 0, lt[2])
                raise _SymbolicExponentRequired()
            new_ang = _ang_scale(la, exp_val)
            if la != ZERO_ANG and (new_ang[0].denominator != 1 or new_ang[1].denominator != 1):
                raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: fractional angle exponent {_ang_fmt(new_ang)}")
            return _dim_scale(ld, exp_val), new_ang, (0, 0, lt[2])
        raise ValueError(f"Unsupported binary op {type(node.op).__name__}")

    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        fn = node.func.id
        args = [_eval_dim_expr(a, sym_table) for a in node.args]
        if fn == "sqrt" and len(args) == 1:
            d, ang, tr = args[0]
            if tr[0] != 0 or tr[1] != 0:
                raise ValueError("ERR_TENSOR_OR_UNIT_DROP: cannot take sqrt of non-scalar tensor")
            new_ang = _ang_scale(ang, Fraction(1, 2))
            if new_ang[0].denominator != 1 or new_ang[1].denominator != 1:
                raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: cannot take sqrt of angle dimension {_ang_fmt(ang)}")
            return _dim_scale(d, Fraction(1, 2)), new_ang, (0, 0, tr[2])
        if fn in ("abs", "Abs") and len(args) == 1:
            d, ang, tr = args[0]
            return d, ang, tr
        if fn in ("hypot", "min", "max", "Min", "Max") and len(args) >= 2:
            # Pass v15 S5-2 + Pass v16 S5-FP1: Treat literal `0` as dimensionally polymorphic in `hypot`/`min`/`max`
            # (e.g. `max(0, E - m*c**2) <= E` and `hypot(0, E) == Abs(E)` in SI)!
            is_zero_arg = [_is_zero_literal(a) for a in node.args]
            first_nz = next((i for i, z in enumerate(is_zero_arg) if not z), 0)
            d0, ang0, tr0 = args[first_nz]
            if tr0[0] != 0 or tr0[1] != 0:
                raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: `{fn}` requires scalar arguments")
            for idx_a, (di, angi, tri) in enumerate(args):
                if idx_a == first_nz:
                    continue
                if fn in ("hypot", "min", "max", "Min", "Max") and is_zero_arg[idx_a]:
                    continue
                if di != d0:
                    raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: `{fn}` arguments have mismatched dimensions [{_dim_fmt(d0)}] vs [{_dim_fmt(di)}]")
                if angi != ang0:
                    raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: `{fn}` arguments have mismatched angle dimensions {_ang_fmt(ang0)} vs {_ang_fmt(angi)}")
                if tri != tr0:
                    raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: `{fn}` tensor rank/signature mismatch {tr0} vs {tri}")
            return d0, ang0, tr0
        if fn in ("exp", "log", "ln", "sin", "cos", "tan", "sinh", "cosh", "tanh") and len(args) == 1:
            d, ang, tr = args[0]
            if d != ZERO_DIM or tr[:2] != (0, 0):
                raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: transcendental `{fn}` requires dimensionless scalar")
            if fn in ("sin", "cos", "tan"):
                if ang[1] != 0 or ang[0] not in (Fraction(0), Fraction(1)):
                    raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: trig `{fn}` requires angle dimension NONE or RAD, got {_ang_fmt(ang)}")
            elif ang != ZERO_ANG:
                raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: `{fn}` requires angle-free argument, got {_ang_fmt(ang)}")
            return ZERO_DIM, ZERO_ANG, (0, 0, tr[2])
        if fn == "contract" and len(args) == 1:
            d, ang, (cu, cv, sig) = args[0]
            if cu < 1 or cv < 1:
                raise ValueError("ERR_TENSOR_OR_UNIT_DROP: tensor contraction requires >=1 contravariant and >=1 covariant index")
            return d, ang, (cu - 1, cv - 1, sig)
        raise ValueError(f"Unsupported function `{fn}` in physics dimensional AST")

    raise ValueError(f"Unsupported AST node {type(node).__name__}")


def _parse_physics_sympy_ast(node: ast.AST, allowed: Dict[str, sp.Symbol]) -> sp.Expr:
    """Safe AST-to-SymPy parser for physics expressions (supports sqrt, division, trig, rational powers; ZERO `sympify`)."""
    import sympy as sp
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool):
            raise ValueError("Boolean constant forbidden in physics expression")
        if isinstance(node.value, int):
            return sp.Integer(node.value)
        if isinstance(node.value, float):
            return sp.Rational(str(node.value))
        raise ValueError(f"Unsupported constant {node.value!r}")
    if isinstance(node, ast.Name):
        if node.id in allowed:
            return allowed[node.id]
        if node.id == "pi":
            return sp.pi
        if node.id == "e":
            return sp.E
        raise ValueError(f"Undeclared physics symbol `{node.id}`")
    if isinstance(node, ast.UnaryOp):
        v = _parse_physics_sympy_ast(node.operand, allowed)
        if isinstance(node.op, ast.UAdd):
            return v
        if isinstance(node.op, ast.USub):
            return -v
        raise ValueError(f"Unsupported unary op {type(node.op).__name__}")
    if isinstance(node, ast.BinOp):
        l = _parse_physics_sympy_ast(node.left, allowed)
        r = _parse_physics_sympy_ast(node.right, allowed)
        if isinstance(node.op, ast.Add):
            return l + r
        if isinstance(node.op, ast.Sub):
            return l - r
        if isinstance(node.op, ast.Mult):
            return l * r
        if isinstance(node.op, ast.Div):
            if r == 0:
                raise ValueError("Zero denominator in physics expression")
            return l / r
        if isinstance(node.op, ast.Pow):
            return l ** r
        raise ValueError(f"Unsupported binary op {type(node.op).__name__}")
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        fn = node.func.id
        if len(node.args) == 1:
            a0 = _parse_physics_sympy_ast(node.args[0], allowed)
            fn_map = {
                "abs": sp.Abs, "Abs": sp.Abs,
                "sqrt": sp.sqrt, "exp": sp.exp, "log": sp.log, "ln": sp.log,
                "sin": sp.sin, "cos": sp.cos, "tan": sp.tan,
                "sinh": sp.sinh, "cosh": sp.cosh, "tanh": sp.tanh,
                "contract": sp.Function("contract"),
            }
            if fn in fn_map:
                return fn_map[fn](a0)
        elif len(node.args) == 2 and fn == "hypot":
            a0 = _parse_physics_sympy_ast(node.args[0], allowed)
            a1 = _parse_physics_sympy_ast(node.args[1], allowed)
            return sp.sqrt(a0 ** 2 + a1 ** 2)
        elif len(node.args) >= 2 and fn in ("min", "max", "Min", "Max"):
            parsed_args = [_parse_physics_sympy_ast(a, allowed) for a in node.args]
            return sp.Min(*parsed_args) if fn in ("min", "Min") else sp.Max(*parsed_args)
        raise ValueError(f"Unsupported physics function `{fn}`")
    raise ValueError(f"Unsupported AST node {type(node).__name__} in physics expression")


def _verify_natural_unit_reduction(orig_expr: str, restored_expr: str, base_system: str, syms: Sequence[str]) -> bool:
    """Verify algebraically (including sqrt, division, trig, and inequalities!) that setting c=1 (and hbar=1)
    in `restored_expr` recovers `orig_expr` (closes H1 & F-12!)."""
    import sympy as sp
    o_tree = ast.parse(orig_expr.strip(), mode="eval").body
    r_tree = ast.parse(restored_expr.strip(), mode="eval").body
    if not (
        isinstance(o_tree, ast.Compare) and len(o_tree.ops) == 1 and len(o_tree.comparators) == 1
        and isinstance(r_tree, ast.Compare) and len(r_tree.ops) == 1 and len(r_tree.comparators) == 1
    ):
        return False
    if type(o_tree.ops[0]) is not type(r_tree.ops[0]):
        return False
    pos_consts = {"c", "hbar", "G", "k_B"}
    allowed = {
        s: sp.Symbol(s, real=True, positive=True) if s in pos_consts else sp.Symbol(s, real=True)
        for s in set(syms) | pos_consts
    }
    o_diff = _parse_physics_sympy_ast(o_tree.left, allowed) - _parse_physics_sympy_ast(o_tree.comparators[0], allowed)
    r_diff = _parse_physics_sympy_ast(r_tree.left, allowed) - _parse_physics_sympy_ast(r_tree.comparators[0], allowed)
    subs = {allowed["c"]: sp.Integer(1)}
    if base_system == "NATURAL_HBAR_C_EQ_1":
        subs[allowed["hbar"]] = sp.Integer(1)
    reduced = r_diff.subs(subs)
    if sp.simplify(reduced - o_diff) == 0:
        return True
    if isinstance(o_tree.ops[0], ast.Eq) and sp.simplify(reduced + o_diff) == 0:
        return True
    return False


def _eval_dim_expr_symbolic(
    node: ast.AST,
    sym_table: Dict[str, Tuple[DimVec, AngleVec, Tuple[int, int, str]]],
) -> Tuple[Tuple[Any, ...], Tuple[Any, Any], Tuple[int, int, str]]:
    """Exact symbolic SI dimension evaluator supporting dimensionless symbolic exponents (e.g. `P * V**gamma`)."""
    import sympy as sp

    zero_d = tuple(sp.Integer(0) for _ in SI_BASES)
    zero_a = (sp.Integer(0), sp.Integer(0))
    all_declared_syms = {
        name: sp.Symbol(name, real=True)
        for name in sym_table.keys()
    }

    def _to_sp_dim(dv: DimVec) -> Tuple[Any, ...]:
        return tuple(sp.Rational(x.numerator, x.denominator) for x in dv)

    def _to_sp_ang(av: AngleVec) -> Tuple[Any, Any]:
        return (sp.Rational(av[0].numerator, av[0].denominator), sp.Rational(av[1].numerator, av[1].denominator))

    def _same_vec(a: Tuple[Any, ...], b: Tuple[Any, ...]) -> bool:
        return all(sp.simplify(x - y) == 0 for x, y in zip(a, b))

    def _eval(n: ast.AST) -> Tuple[Tuple[Any, ...], Tuple[Any, Any], Tuple[int, int, str]]:
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool):
                raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: boolean constant forbidden in physics equation")
            if isinstance(n.value, (int, float)):
                return zero_d, zero_a, (0, 0, "NONE")
            raise ValueError(f"Unsupported constant {n.value!r}")
        if isinstance(n, ast.Name):
            if n.id in sym_table:
                dv, av, tr = sym_table[n.id]
                return _to_sp_dim(dv), _to_sp_ang(av), tr
            if n.id in ("pi", "e"):
                return zero_d, zero_a, (0, 0, "NONE")
            raise ValueError(f"Undeclared physical quantity `{n.id}`")
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, (ast.UAdd, ast.USub)):
                return _eval(n.operand)
            raise ValueError(f"Unsupported unary op {type(n.op).__name__}")
        if isinstance(n, ast.BinOp):
            ld, la, lt = _eval(n.left)
            rd, ra, rt = _eval(n.right)
            if isinstance(n.op, (ast.Add, ast.Sub)):
                if _is_zero_literal(n.left):
                    return rd, ra, rt
                if _is_zero_literal(n.right):
                    return ld, la, lt
                if not _same_vec(ld, rd) or not _same_vec(la, ra):
                    raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: mismatched symbolic dimensions in addition/subtraction")
                if lt != rt:
                    raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: tensor rank/signature mismatch {lt} vs {rt}")
                return ld, la, lt
            if isinstance(n.op, ast.Mult):
                sig = lt[2] if lt[2] != "NONE" else rt[2]
                if lt[2] != "NONE" and rt[2] != "NONE" and lt[2] != rt[2]:
                    raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: metric signature mismatch {lt[2]} vs {rt[2]}")
                return tuple(sp.simplify(a + b) for a, b in zip(ld, rd)), (sp.simplify(la[0] + ra[0]), sp.simplify(la[1] + ra[1])), (lt[0] + rt[0], lt[1] + rt[1], sig)
            if isinstance(n.op, ast.Div):
                if _is_zero_literal(n.right):
                    raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: division by literal zero in physics equation")
                if rt[0] != 0 or rt[1] != 0:
                    raise ValueError("ERR_TENSOR_OR_UNIT_DROP: cannot divide by non-scalar tensor")
                return tuple(sp.simplify(a - b) for a, b in zip(ld, rd)), (sp.simplify(la[0] - ra[0]), sp.simplify(la[1] - ra[1])), lt
            if isinstance(n.op, ast.Pow):
                if lt[0] != 0 or lt[1] != 0:
                    raise ValueError("ERR_TENSOR_OR_UNIT_DROP: cannot raise non-scalar tensor to a power without contraction")
                if not _same_vec(rd, zero_d) or not _same_vec(ra, zero_a):
                    raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: exponent must be dimensionless and angle-free")
                if rt[0] != 0 or rt[1] != 0:
                    raise ValueError("ERR_TENSOR_OR_UNIT_DROP: exponent must be scalar")
                # Dimensionlessness of `n.right` is ALREADY verified above (`rd == zero_d`, `ra == zero_a`, scalar),
                # so ratios of dimensionful quantities like `c_p / c_v` are valid symbolic exponents!
                exp_sym = _parse_physics_sympy_ast(n.right, all_declared_syms)
                if not _same_vec(la, zero_a) and not exp_sym.is_integer:
                    raise ValueError("ERR_DIMENSIONAL_INCONSISTENCY: symbolic non-integer exponent on angle-dimensioned quantity")
                return tuple(sp.simplify(a * exp_sym) for a in ld), (sp.simplify(la[0] * exp_sym), sp.simplify(la[1] * exp_sym)), (0, 0, lt[2])
            raise ValueError(f"Unsupported binary op {type(n.op).__name__}")
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            fn = n.func.id
            args = [_eval(a) for a in n.args]
            if fn == "sqrt" and len(args) == 1:
                d, ang, tr = args[0]
                if tr[:2] != (0, 0):
                    raise ValueError("ERR_TENSOR_OR_UNIT_DROP: cannot take sqrt of non-scalar tensor")
                half_a0, half_a1 = sp.simplify(ang[0] / 2), sp.simplify(ang[1] / 2)
                if not _same_vec(ang, zero_a) and (not half_a0.is_integer or not half_a1.is_integer):
                    raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: cannot take sqrt of angle dimension {ang}")
                return tuple(sp.simplify(a / 2) for a in d), (half_a0, half_a1), (0, 0, tr[2])
            if fn in ("abs", "Abs") and len(args) == 1:
                return args[0]
            if fn in ("hypot", "min", "max", "Min", "Max") and len(args) >= 2:
                is_zero_arg = [_is_zero_literal(a) for a in n.args]
                first_nz = next((i for i, z in enumerate(is_zero_arg) if not z), 0)
                d0, ang0, tr0 = args[first_nz]
                if tr0[:2] != (0, 0):
                    raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: `{fn}` requires scalar arguments")
                for idx_a, (di_a, angi_a, tri_a) in enumerate(args):
                    if idx_a == first_nz or is_zero_arg[idx_a]:
                        continue
                    if not _same_vec(di_a, d0):
                        raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: `{fn}` arguments have mismatched dimensions")
                    if not _same_vec(angi_a, ang0):
                        raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: `{fn}` arguments have mismatched angle dimensions")
                    if tri_a != tr0:
                        raise ValueError(f"ERR_TENSOR_OR_UNIT_DROP: `{fn}` tensor rank/signature mismatch {tr0} vs {tri_a}")
                return d0, ang0, tr0
            if fn in ("exp", "log", "ln", "sin", "cos", "tan", "sinh", "cosh", "tanh") and len(args) == 1:
                d, ang, tr = args[0]
                if not _same_vec(d, zero_d) or tr[:2] != (0, 0):
                    raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: transcendental `{fn}` requires dimensionless scalar")
                if fn in ("sin", "cos", "tan"):
                    if sp.simplify(ang[1]) != 0 or sp.simplify(ang[0]) not in (sp.Integer(0), sp.Integer(1)):
                        raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: trig `{fn}` requires angle dimension NONE or RAD, got {ang}")
                elif not _same_vec(ang, zero_a):
                    raise ValueError(f"ERR_DIMENSIONAL_INCONSISTENCY: `{fn}` requires angle-free argument")
                return zero_d, zero_a, (0, 0, tr[2])
            if fn == "contract" and len(args) == 1:
                d, ang, (cu, cv, sig) = args[0]
                if cu < 1 or cv < 1:
                    raise ValueError("ERR_TENSOR_OR_UNIT_DROP: tensor contraction requires >=1 contravariant and >=1 covariant index")
                return d, ang, (cu - 1, cv - 1, sig)
            raise ValueError(f"Unsupported function `{fn}` in symbolic physics dimensional AST")
        raise ValueError(f"Unsupported AST node {type(n).__name__}")

    return _eval(node)


def _sbx_verify_physics_dims(payload: Dict[str, Any]) -> Dict[str, Any]:
    di = payload["domain_input"]
    restoration_map = payload["restoration_map"]
    unit_sys = di["physical_regime"]["unit_system"]
    err_codes: List[str] = []
    eq_reports: List[Dict[str, Any]] = []
    sym_table: Dict[str, Tuple[DimVec, AngleVec, Tuple[int, int, str]]] = {}

    for cname, cdim in CONST_SI_DIMS.items():
        sym_table[cname] = (cdim, ZERO_ANG, (0, 0, "NONE"))

    _nat_base = str(unit_sys.get("base_system") or "SI")
    _locked_consts = set(CONST_SI_DIMS.keys()) | {"pi"}
    for q in di["quantities"]:
        q_sym = q["symbol"]
        tr = q["tensor_rank"]
        q_dim = _dim_from_dict(q["si_exponents"])
        q_ang = _ang_from_tag(q["angle_tag"])
        q_tr = (int(tr["contravariant"]), int(tr["covariant"]), str(tr["metric_signature"]))
        if q_sym in _locked_consts:
            _exp_cdim = ZERO_DIM if q_sym == "pi" else CONST_SI_DIMS[q_sym]
            if (q_dim, q_ang, q_tr[0], q_tr[1]) != (_exp_cdim, ZERO_ANG, 0, 0):
                err_codes.append(ERR_DIMENSIONAL_INCONSISTENCY)
                eq_reports.append({
                    "equation_id": f"const_override:{q_sym}",
                    "ok": False,
                    "error": (
                        f"Reserved physical/mathematical constant {q_sym!r} cannot override canonical SI dimensions "
                        f"{[str(x) for x in _exp_cdim]} (unit_system={_nat_base})"
                    ),
                })
            continue
        sym_table[q_sym] = (q_dim, q_ang, q_tr)

    q_syms = [q["symbol"] for q in di["quantities"]]
    for eq in di["equations"]:
        eq_id = eq["equation_id"]
        orig_str = eq["ast_or_expr"]
        expr_str = restoration_map.get(eq_id, orig_str)
        if unit_sys["base_system"] in ("NATURAL_C_EQ_1", "NATURAL_HBAR_C_EQ_1"):
            if eq_id not in restoration_map:
                err_codes.append(ERR_TENSOR_OR_UNIT_DROP)
                eq_reports.append({"equation_id": eq_id, "ok": False, "error": "Missing SI restoration entry"})
                continue
            try:
                if not _verify_natural_unit_reduction(orig_str, expr_str, unit_sys["base_system"], q_syms):
                    err_codes.append(ERR_TENSOR_OR_UNIT_DROP)
                    eq_reports.append({"equation_id": eq_id, "ok": False, "error": "Restored SI equation does NOT reduce to natural-unit equation when c=1/hbar=1"})
                    continue
            except Exception as exc:
                err_codes.append(ERR_TENSOR_OR_UNIT_DROP)
                eq_reports.append({"equation_id": eq_id, "ok": False, "error": f"Natural-unit reduction check error: {exc}"})
                continue

        try:
            tree = ast.parse(expr_str, mode="eval").body
            if not (isinstance(tree, ast.Compare) and len(tree.ops) == 1 and len(tree.comparators) == 1):
                err_codes.append(ERR_DIMENSIONAL_INCONSISTENCY)
                eq_reports.append({"equation_id": eq_id, "ok": False, "error": "Equation must be a binary comparison (==, <=, <, >=, >)"})
                continue
            try:
                ld, la, lt = _eval_dim_expr(tree.left, sym_table)
                rd, ra, rt = _eval_dim_expr(tree.comparators[0], sym_table)
                if _is_zero_literal(tree.left):
                    ld, la, lt = rd, ra, rt
                elif _is_zero_literal(tree.comparators[0]):
                    rd, ra, rt = ld, la, lt
                if ld != rd or la != ra:
                    err_codes.append(ERR_DIMENSIONAL_INCONSISTENCY)
                    eq_reports.append({"equation_id": eq_id, "ok": False, "lhs_dim": _dim_fmt(ld), "rhs_dim": _dim_fmt(rd), "lhs_angle": _ang_fmt(la), "rhs_angle": _ang_fmt(ra)})
                elif lt != rt:
                    err_codes.append(ERR_TENSOR_OR_UNIT_DROP)
                    eq_reports.append({"equation_id": eq_id, "ok": False, "lhs_tensor": lt, "rhs_tensor": rt})
                else:
                    eq_reports.append({"equation_id": eq_id, "ok": True, "dim": _dim_fmt(ld), "angle": _ang_fmt(la), "tensor": lt})
            except _SymbolicExponentRequired:
                import sympy as sp
                sld, sla, slt = _eval_dim_expr_symbolic(tree.left, sym_table)
                srd, sra, srt = _eval_dim_expr_symbolic(tree.comparators[0], sym_table)
                if _is_zero_literal(tree.left):
                    sld, sla, slt = srd, sra, srt
                elif _is_zero_literal(tree.comparators[0]):
                    srd, sra, srt = sld, sla, slt
                dim_ok = all(sp.simplify(a - b) == 0 for a, b in zip(sld, srd))
                ang_ok = all(sp.simplify(a - b) == 0 for a, b in zip(sla, sra))
                if not dim_ok or not ang_ok:
                    err_codes.append(ERR_DIMENSIONAL_INCONSISTENCY)
                    eq_reports.append({"equation_id": eq_id, "ok": False, "lhs_dim": [str(x) for x in sld], "rhs_dim": [str(x) for x in srd]})
                elif slt != srt:
                    err_codes.append(ERR_TENSOR_OR_UNIT_DROP)
                    eq_reports.append({"equation_id": eq_id, "ok": False, "lhs_tensor": slt, "rhs_tensor": srt})
                else:
                    eq_reports.append({"equation_id": eq_id, "ok": True, "dim": [str(x) for x in sld], "symbolic_exponent": True, "tensor": slt})
        except Exception as exc:
            msg = str(exc)
            err_codes.append(ERR_TENSOR_OR_UNIT_DROP if ERR_TENSOR_OR_UNIT_DROP in msg else ERR_DIMENSIONAL_INCONSISTENCY)
            eq_reports.append({"equation_id": eq_id, "ok": False, "error": msg})
    return {"error_codes": unique_error_codes(err_codes), "equation_checks": eq_reports}


_SAFE_INVARIANT_FUNCS = {
    "abs": abs,
    "sqrt": math.sqrt,
    "sin": math.sin,
    "cos": math.cos,
    "tan": math.tan,
    "exp": math.exp,
    "log": math.log,
    "hypot": math.hypot,
}
_SAFE_INVARIANT_CONSTS = {
    "pi": math.pi,
    "e": math.e,
}


def _parse_and_validate_invariant_ast(expr: str) -> Tuple[ast.Expression, Set[str]]:
    """Parse an algebraic invariant expression with ZERO `eval()`/`sympify()` and collect referenced state vars."""
    if not isinstance(expr, str) or not expr.strip() or len(expr) > 512:
        raise ValueError("invariant_expr must be a non-empty formula string (<= 512 chars)")
    tree = ast.parse(expr.strip(), mode="eval")
    used_vars: Set[str] = set()

    def _check(node: ast.AST) -> None:
        if isinstance(node, ast.Expression):
            _check(node.body)
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
                raise ValueError(f"Unsupported constant in invariant_expr: {node.value!r}")
            if not math.isfinite(float(node.value)):
                raise ValueError("Non-finite constant in invariant_expr")
        elif isinstance(node, ast.Name):
            if node.id not in _SAFE_INVARIANT_CONSTS:
                used_vars.add(node.id)
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            _check(node.operand)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.Pow)):
            _check(node.left)
            _check(node.right)
        elif isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.func.id not in _SAFE_INVARIANT_FUNCS:
                raise ValueError("Disallowed function call in invariant_expr")
            if node.keywords:
                raise ValueError("Keyword arguments not allowed in invariant_expr")
            for arg in node.args:
                _check(arg)
        else:
            raise ValueError(f"Disallowed AST construct in invariant_expr: {type(node).__name__}")

    _check(tree)
    return tree, used_vars


def _eval_invariant_ast(node: ast.AST, state: Dict[str, float]) -> float:
    if isinstance(node, ast.Expression):
        return _eval_invariant_ast(node.body, state)
    if isinstance(node, ast.Constant):
        return float(node.value)
    if isinstance(node, ast.Name):
        if node.id in state:
            return state[node.id]
        if node.id in _SAFE_INVARIANT_CONSTS:
            return _SAFE_INVARIANT_CONSTS[node.id]
        raise ValueError(f"Unknown variable {node.id!r} in invariant_expr")
    if isinstance(node, ast.UnaryOp):
        v = _eval_invariant_ast(node.operand, state)
        return +v if isinstance(node.op, ast.UAdd) else -v
    if isinstance(node, ast.BinOp):
        l = _eval_invariant_ast(node.left, state)
        r = _eval_invariant_ast(node.right, state)
        if isinstance(node.op, ast.Add):
            res = l + r
        elif isinstance(node.op, ast.Sub):
            res = l - r
        elif isinstance(node.op, ast.Mult):
            res = l * r
        elif isinstance(node.op, ast.Div):
            res = l / r
        elif isinstance(node.op, ast.Pow):
            if abs(r) > 16:
                raise ValueError(f"Exponent {r} exceeds safe bound 16 in invariant_expr")
            res = l ** r
        else:
            raise ValueError("Unsupported binary op")
        if not math.isfinite(res):
            raise ValueError("Non-finite invariant evaluation")
        return float(res)
    if isinstance(node, ast.Call):
        fn = _SAFE_INVARIANT_FUNCS[node.func.id]  # type: ignore[union-attr]
        args = [_eval_invariant_ast(a, state) for a in node.args]
        res = float(fn(*args))
        if not math.isfinite(res):
            raise ValueError("Non-finite invariant function result")
        return res
    raise ValueError(f"Unsupported AST node {type(node).__name__}")


def _sbx_verify_physics_ode_lie_derivative(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Prove via exact SymPy differentiation (ZERO `sympify`/`eval`) that:
    1. Declared `ode_rhs` has non-trivial off-diagonal Jacobian coupling among variables in `invariant_expr`
       (eliminating trivial linear/constant spoofs like `x'=1, y'=-1` with `I = x + y`).
    2. Exact Lie derivative dI/dt = dI/dt_explicit + sum_i (dI/dq_i) * f_i(q) identically vanishes (`== 0`).
    """
    import sympy as sp
    inv_expr = str(payload["invariant_expr"])
    ode_rhs: Dict[str, str] = dict(payload["ode_rhs"])
    used_vars = sorted(str(v) for v in payload["used_vars"])
    state_vars = sorted(ode_rhs.keys())
    allowed: Dict[str, sp.Symbol] = {v: sp.Symbol(v, real=True) for v in state_vars}
    allowed["t"] = sp.Symbol("t", real=True)
    try:
        inv_sym = _parse_physics_sympy_ast(ast.parse(inv_expr.strip(), mode="eval").body, allowed)
        rhs_syms: Dict[str, sp.Expr] = {}
        for v in state_vars:
            rhs_syms[v] = _parse_physics_sympy_ast(ast.parse(ode_rhs[v].strip(), mode="eval").body, allowed)

        # Require genuine dynamical off-diagonal Jacobian coupling among variables appearing in invariant_expr
        has_offdiag_coupling = False
        for vi in used_vars:
            if vi not in rhs_syms:
                continue
            for vj in used_vars:
                if vi == vj or vj not in allowed:
                    continue
                if sp.simplify(sp.diff(rhs_syms[vi], allowed[vj])) != 0:
                    has_offdiag_coupling = True
                    break
            if has_offdiag_coupling:
                break

        lie = sp.diff(inv_sym, allowed["t"])
        for v in state_vars:
            lie = lie + sp.diff(inv_sym, allowed[v]) * rhs_syms[v]
        lie_simp = sp.simplify(lie)
        lie_is_zero = bool(lie_simp == 0)
        return {
            "ok": bool(has_offdiag_coupling and lie_is_zero),
            "has_offdiag_coupling": has_offdiag_coupling,
            "lie_is_zero": lie_is_zero,
            "lie_derivative": str(lie_simp),
        }
    except Exception as exc:
        return {"ok": False, "error": str(exc)}


def verify_physics_dimensions_and_symmetries(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
    prefer_oci: bool = True,
) -> Dict[str, Any]:
    """Run `physics-dim-sym-verifier` with rational angle algebra, exact ODE Lie-derivative proof,
    midpoint trajectory-ODE consistency, and 3-scale + dual-`dt` challenges (closes MAJOR-6 & NEW-HIGH-3)."""
    _ = question
    di = artifact["domain_input"]
    unit_sys = di["physical_regime"]["unit_system"]
    cfg = SandboxConfig(cpu_limit_sec=20, wall_timeout_sec=30, memory_limit_mb=512, prefer_oci=prefer_oci)

    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=exc.message)
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="physics-dim-sym-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        err_codes: List[str] = []
        restoration_map: Dict[str, str] = {}
        si_restoration_error: Optional[str] = None
        if unit_sys["base_system"] in ("NATURAL_C_EQ_1", "NATURAL_HBAR_C_EQ_1"):
            rm_path = unit_sys.get("si_restoration_map_path")
            if not rm_path or not (staged / rm_path).exists():
                err_codes.append(ERR_TENSOR_OR_UNIT_DROP)
            else:
                try:
                    parsed_rm = json.loads((staged / rm_path).read_text(encoding="utf-8"))
                    if not isinstance(parsed_rm, dict) or not all(
                        isinstance(k, str) and isinstance(v, str) for k, v in parsed_rm.items()
                    ):
                        raise ValueError("SI restoration map must be a JSON object mapping equation_id -> expression")
                    restoration_map = parsed_rm
                except (json.JSONDecodeError, UnicodeDecodeError, ValueError, TypeError, OSError) as exc:
                    err_codes.append(ERR_TENSOR_OR_UNIT_DROP)
                    si_restoration_error = f"Malformed SI restoration map JSON: {exc}"

        # Run SI dimensional + exact rational angle + natural-unit reduction verification INSIDE sandbox
        sbx_last, dim_out = _run_internal_sandboxed(
            "_sbx_verify_physics_dims",
            {"domain_input": di, "restoration_map": restoration_map},
            cwd=staged, cfg=cfg,
        )
        eq_reports: List[Dict[str, Any]] = []
        if sbx_last.escape_violations_detected:
            err_codes.append(ERR_SANDBOX_VIOLATION)
        elif not dim_out:
            err_codes.append(ERR_DIMENSIONAL_INCONSISTENCY)
        else:
            err_codes.extend(dim_out["error_codes"])
            eq_reports = dim_out["equation_checks"]

        # Run declared symmetry & conservation checks under 3 verifier-generated cryptographically
        # randomized IC scales AND dual `--dt` step refinement (`0.005`, `0.005`, `0.0025`), proving:
        # 1. Exact SymPy Lie derivative L_f(I) == 0 + non-trivial off-diagonal Jacobian coupling of `ode_rhs`
        # 2. Midpoint ODE integration residual across every step of `trajectory` (kills analytic fake kinematics)
        # 3. Genuine `--dt` timestep refinement responsiveness AND 3-scale `--ic-scale` responsiveness
        # (defeats `[1,1,1]`, `[sc,sc,sc]`, `x+y=sc`, and hardcoded `cos(0.3*k)` spoofs — closes MAJOR-6 & NEW-!).
        sym_reports: List[Dict[str, Any]] = []
        s1 = round(1.15 + secrets.randbelow(700_000) / 1_000_000.0, 6)
        s2 = round(2.15 + secrets.randbelow(800_000) / 1_000_000.0, 6)
        challenge_scales = ("1.0", f"{s1:.6f}", f"{s2:.6f}")
        challenge_dts = ("0.005", "0.005", "0.0025")

        for prop in di.get("declared_symmetries_and_physicality", []):
            rel_sp = prop["check_script_path"]
            run_series: List[List[float]] = []
            run_drifts: List[float] = []
            run_init_states: List[Dict[str, float]] = []
            run_exprs: List[str] = []
            run_odes: List[Dict[str, str]] = []
            run_used_vars: List[Set[str]] = []
            run_var_deltas: List[Dict[str, float]] = []
            run_med_dts: List[float] = []
            run_max_ode_res: List[float] = []
            failed_msg: Optional[str] = None
            sbx_viol = False

            from engines.empirical_interval_verifier import _run_scripts_batch as _run_sym_batch

            sym_sbxs = _run_sym_batch(
                staged=staged,
                script_specs=[
                    (rel_sp, ["--ic-scale", sc, "--dt", dt_str], {"OPENCLOSE_IC_SCALE": sc, "OPENCLOSE_DT": dt_str})
                    for sc, dt_str in zip(challenge_scales, challenge_dts)
                ],
                cfg=cfg,
                use_oci=prefer_oci,
                max_workers=2,
            )
            for (sc, dt_str), sbx in zip(zip(challenge_scales, challenge_dts), sym_sbxs):
                dt_expected = float(dt_str)
                sbx_last = sbx
                if sbx.escape_violations_detected:
                    sbx_viol = True
                    err_codes.append(ERR_SANDBOX_VIOLATION)
                    failed_msg = "SANDBOX_VIOLATION"
                    break
                if sbx.exit_code != 0:
                    failed_msg = f"exit={sbx.exit_code} stderr={sbx.stderr[-250:]}"
                    break
                try:
                    lines = sbx.stdout.strip().splitlines()
                    if not lines:
                        raise ValueError("Symmetry script emitted empty stdout")
                    out = json.loads(lines[-1])
                    if not isinstance(out, dict):
                        raise ValueError("Symmetry script must emit a JSON object")
                    if "dt" in out:
                        rep_dt = out["dt"]
                        if isinstance(rep_dt, bool) or not isinstance(rep_dt, (int, float)) or abs(float(rep_dt) - dt_expected) > 1e-9:
                            raise ValueError(f"Reported dt={rep_dt!r} != verifier challenge --dt={dt_expected}")
                    raw_traj = out.get("trajectory")
                    inv_expr = out.get("invariant_expr")
                    raw_ode = out.get("ode_rhs")
                    if not isinstance(raw_ode, dict) or len(raw_ode) < 2:
                        raise ValueError(
                            "Symmetry script must declare `ode_rhs` (dict mapping >= 2 state variables to ODE RHS expressions)"
                        )
                    ode_norm: Dict[str, str] = {}
                    for k_var, rhs_expr in raw_ode.items():
                        if not isinstance(k_var, str) or not k_var.isidentifier() or k_var == "t":
                            raise ValueError(f"Invalid state variable {k_var!r} in ode_rhs")
                        if not isinstance(rhs_expr, str) or not rhs_expr.strip():
                            raise ValueError(f"ode_rhs[{k_var!r}] must be a non-empty formula string")
                        ode_norm[k_var] = rhs_expr.strip()
                    ode_vars = set(ode_norm.keys())
                    rhs_trees: Dict[str, ast.Expression] = {}
                    for k_var, rhs_expr in ode_norm.items():
                        r_tree, r_vars = _parse_and_validate_invariant_ast(rhs_expr)
                        extra_r = sorted(r_vars - (ode_vars | {"t"}))
                        if extra_r:
                            raise ValueError(f"ode_rhs[{k_var!r}] references undeclared variables: {extra_r}")
                        rhs_trees[k_var] = r_tree

                    # Bind reported `ode_rhs` symbolically against any pinned ODE equations in `domain_input`
                    # (blocks toy harmonic-oscillator substitution spoofs!)
                    pinned_ode: Dict[str, str] = {}
                    if isinstance(prop.get("expected_ode_rhs"), dict):
                        pinned_ode.update({str(k): str(v) for k, v in prop["expected_ode_rhs"].items()})
                    elif isinstance(di.get("expected_ode_rhs"), dict):
                        pinned_ode.update({str(k): str(v) for k, v in di["expected_ode_rhs"].items()})
                    for eq_it in (di.get("equations") or []):
                        eq_s = str((eq_it or {}).get("ast_or_expr") or "").strip()
                        m_ode_eq = re.match(r"^(?:d([A-Za-z_][A-Za-z0-9_]*)_dt|dot_([A-Za-z_][A-Za-z0-9_]*))\s*==\s*(.+)$", eq_s)
                        if m_ode_eq:
                            v_lhs = m_ode_eq.group(1) or m_ode_eq.group(2)
                            pinned_ode.setdefault(v_lhs, m_ode_eq.group(3).strip())
                    if pinned_ode:
                        import sympy as _sp_bind
                        q_names = {str(q_it["symbol"]) for q_it in (di.get("quantities") or []) if isinstance(q_it, dict) and q_it.get("symbol")}
                        all_sym_names = set(ode_norm.keys()) | set(pinned_ode.keys()) | q_names | {"t"}
                        sym_allowed = {v: _sp_bind.Symbol(v, real=True) for v in all_sym_names}
                        state_syms = {sym_allowed[v] for v in ode_norm.keys()}
                        if set(ode_norm.keys()) != set(pinned_ode.keys()):
                            raise ValueError(f"Reported ode_rhs variables {sorted(ode_norm.keys())} != pinned domain_input ODE variables {sorted(pinned_ode.keys())}")
                        _parsed_ode_pairs = []
                        _all_extra_params = set()
                        for p_var, p_rhs in pinned_ode.items():
                            rep_sym = _parse_physics_sympy_ast(ast.parse(ode_norm[p_var], mode="eval").body, sym_allowed)
                            pin_sym = _parse_physics_sympy_ast(ast.parse(p_rhs, mode="eval").body, sym_allowed)
                            req_state_deps = pin_sym.free_symbols & state_syms
                            rep_state_deps = rep_sym.free_symbols & state_syms
                            if req_state_deps != rep_state_deps:
                                raise ValueError(
                                    f"Reported ode_rhs[{p_var!r}] state dependencies {sorted(str(s) for s in rep_state_deps)} "
                                    f"contradict pinned domain_input equation dependencies {sorted(str(s) for s in req_state_deps)}"
                                )
                            extra_params = pin_sym.free_symbols - (state_syms | {sym_allowed["t"]})
                            if not extra_params:
                                if _sp_bind.simplify(rep_sym - pin_sym) != 0:
                                    raise ValueError(
                                        f"Reported ode_rhs[{p_var!r}]={ode_norm[p_var]!r} contradicts pinned domain_input equation {p_rhs!r}"
                                    )
                            elif (rep_sym.free_symbols & extra_params) == extra_params:
                                if _sp_bind.simplify(rep_sym - pin_sym) != 0:
                                    raise ValueError(
                                        f"Reported ode_rhs[{p_var!r}]={ode_norm[p_var]!r} contradicts pinned parametric equation {p_rhs!r}"
                                    )
                            else:
                                _all_extra_params |= extra_params
                                _parsed_ode_pairs.append((p_var, p_rhs, pin_sym, rep_sym))
                        if _parsed_ode_pairs:
                            # Joint coupled-ODE parameter solve: shared physical parameters (`omega`, `k`, `m`) MUST take
                            # the SAME consistent value across ALL coupled ODE equations simultaneously!
                            _st_list = sorted(state_syms | {sym_allowed["t"]}, key=str)
                            _param_list = sorted(_all_extra_params, key=str)
                            _primes_p = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
                            _n_pts = max(6, 2 * len(_param_list) + 2)
                            _eqs_spec = []
                            for _pv_j, _pr_j, _ps_j, _rs_j in _parsed_ode_pairs:
                                for _pidx in range(_n_pts):
                                    _pt = {
                                        _s: _sp_bind.Rational(
                                            ((_pidx + 1) * _primes_p[_j % len(_primes_p)] + (_pidx * _pidx) * (_j + 1) + 3),
                                            5 + (_j % 3) * 2,
                                        )
                                        for _j, _s in enumerate(_st_list)
                                    }
                                    _eqs_spec.append(_sp_bind.simplify(_ps_j.subs(_pt) - _rs_j.subs(_pt)))
                            _sols = _sp_bind.solve(_eqs_spec, _param_list, dict=True)
                            if not _sols:
                                raise ValueError(
                                    f"Reported coupled ode_rhs {ode_norm!r} has no shared parameter assignment matching pinned ODE {pinned_ode!r}"
                                )
                            _q_guards = {
                                str(q_it["symbol"]): str(q_it.get("domain_guard") or "")
                                for q_it in (di.get("quantities") or [])
                                if isinstance(q_it, dict) and q_it.get("symbol")
                            }
                            _sign_ok = False
                            for _sol_d in _sols:
                                _free_p = set(_param_list) - set(_sol_d.keys())
                                _base_sub = {fp: _sp_bind.Integer(1) for fp in _free_p}
                                _full_sub = {
                                    _prm: _sp_bind.simplify(_sol_d.get(_prm, _prm).subs(_base_sub))
                                    for _prm in _param_list
                                }
                                if any(_sp_bind.simplify(_ps_j.subs(_full_sub) - _rs_j) != 0 for _, _, _ps_j, _rs_j in _parsed_ode_pairs):
                                    continue
                                _this_ok = True
                                for _prm in _param_list:
                                    _val = _full_sub[_prm]
                                    if not _val.is_real:
                                        _this_ok = False
                                        break
                                    _g_txt = _q_guards.get(str(_prm), "")
                                    _allow_neg = ("<" in _g_txt) and not (">" in _g_txt or ">=" in _g_txt)
                                    if not _allow_neg and bool(_val <= 0):
                                        _this_ok = False
                                        break
                                if _this_ok:
                                    _sign_ok = True
                                    break
                            if not _sign_ok:
                                raise ValueError(
                                    f"Reported coupled ode_rhs {ode_norm!r} violates global symbolic equivalence or parameter sign constraints of {pinned_ode!r}"
                                )

                    if not isinstance(raw_traj, list) or len(raw_traj) < 10:
                        raise ValueError(
                            "Symmetry script must emit evolving state `trajectory` (>= 10 time-indexed state dicts) "
                            "alongside `ode_rhs` and `invariant_expr`"
                        )
                    inv_tree, used_vars = _parse_and_validate_invariant_ast(inv_expr)
                    if len(used_vars) < 2:
                        raise ValueError(
                            f"invariant_expr must combine >= 2 dynamical state variables (found {sorted(used_vars)})"
                        )
                    if not used_vars.issubset(ode_vars):
                        raise ValueError(
                            f"invariant_expr variables {sorted(used_vars - ode_vars)} are missing from ode_rhs"
                        )

                    # Parse and validate full time-indexed trajectory state dicts
                    traj: List[Dict[str, float]] = []
                    expected_keys: Optional[Set[str]] = None
                    for idx, st_raw in enumerate(raw_traj):
                        if not isinstance(st_raw, dict) or not st_raw:
                            raise ValueError(f"trajectory[{idx}] must be a non-empty state dict")
                        kset = set(st_raw.keys())
                        if expected_keys is None:
                            expected_keys = kset
                        elif kset != expected_keys:
                            raise ValueError(f"trajectory[{idx}] keys {sorted(kset)} != initial keys {sorted(expected_keys)}")
                        st_num: Dict[str, float] = {}
                        for k, v in st_raw.items():
                            if isinstance(v, bool) or not isinstance(v, (int, float)):
                                raise ValueError(f"trajectory[{idx}][{k!r}] must be numeric")
                            fv = float(v)
                            if not math.isfinite(fv):
                                raise ValueError(f"Non-finite state value in trajectory[{idx}][{k!r}]")
                            st_num[k] = fv
                        traj.append(st_num)

                    req_traj_keys = ode_vars | {"t"}
                    missing_keys = sorted(req_traj_keys - (expected_keys or set()))
                    if missing_keys:
                        raise ValueError(f"trajectory missing required keys (time 't' + ode_rhs vars): {missing_keys}")

                    t_span = traj[-1]["t"] - traj[0]["t"]
                    if not math.isfinite(t_span) or t_span < 0.5 - 1e-9:
                        raise ValueError(f"Trajectory integration span T={t_span:.4g} < 0.5 (too short for dynamical check)")

                    # Anti-static / anti-decoy check: EVERY variable referenced in invariant_expr MUST genuinely evolve!
                    var_deltas: Dict[str, float] = {}
                    var_scales: Dict[str, float] = {}
                    for vname in sorted(ode_vars):
                        col = [st[vname] for st in traj]
                        v_delta = max(col) - min(col)
                        var_scales[vname] = max(1.0, v_delta, max(abs(x) for x in col))
                        if vname in used_vars:
                            var_deltas[vname] = v_delta
                            if not math.isfinite(v_delta) or v_delta <= 1e-6:
                                raise ValueError(
                                    f"Variable {vname!r} in invariant_expr did not evolve dynamically along trajectory "
                                    f"(range={v_delta:.3e} <= 1e-6; frozen/decoy state spoof rejected)"
                                )

                    # Trajectory-vs-ODE 4th-order RK4 (4 substeps per interval) consistency check across EVERY
                    # consecutive step! Achieves O((dt/4)^4) accuracy so genuine nonlinear/stiff RK4 trajectories
                    # (e.g. Duffing oscillator q'' + q + 20 q^3 = 0 downsampled at dt=0.05) pass cleanly with 0 FP
                    # while forged or mismatched-ODE trajectories still fail by O(1) residuals!
                    dt_steps: List[float] = []
                    max_rel_ode_res = 0.0
                    ode_var_list = sorted(rhs_trees.keys())

                    def _eval_ode_vec(st_dict: Dict[str, float]) -> Dict[str, float]:
                        return {vn: _eval_invariant_ast(rhs_trees[vn], st_dict) for vn in ode_var_list}

                    for k in range(len(traj) - 1):
                        dt_k = traj[k + 1]["t"] - traj[k]["t"]
                        if not math.isfinite(dt_k) or dt_k <= 1e-9 or dt_k > 0.25 + 1e-9:
                            raise ValueError(
                                f"Invalid trajectory step dt={dt_k:.6g} at index {k} (must satisfy 0 < dt <= 0.25)"
                            )
                        dt_steps.append(dt_k)
                        # Integrate declared `ode_rhs` from `traj[k]` over `dt_k` using 4 RK4 substeps
                        n_sub = 4
                        h_sub = dt_k / float(n_sub)
                        cur_st = {key: float(traj[k][key]) for key in (expected_keys or set())}
                        rk4_ok = True
                        for _sub in range(n_sub):
                            try:
                                k1 = _eval_ode_vec(cur_st)
                                st2 = dict(cur_st)
                                st2["t"] = cur_st["t"] + 0.5 * h_sub
                                for vn in ode_var_list:
                                    st2[vn] = cur_st[vn] + 0.5 * h_sub * k1[vn]
                                k2 = _eval_ode_vec(st2)
                                st3 = dict(cur_st)
                                st3["t"] = cur_st["t"] + 0.5 * h_sub
                                for vn in ode_var_list:
                                    st3[vn] = cur_st[vn] + 0.5 * h_sub * k2[vn]
                                k3 = _eval_ode_vec(st3)
                                st4 = dict(cur_st)
                                st4["t"] = cur_st["t"] + h_sub
                                for vn in ode_var_list:
                                    st4[vn] = cur_st[vn] + h_sub * k3[vn]
                                k4 = _eval_ode_vec(st4)
                                nxt_st = dict(cur_st)
                                nxt_st["t"] = cur_st["t"] + h_sub
                                for vn in ode_var_list:
                                    nv = cur_st[vn] + (h_sub / 6.0) * (k1[vn] + 2.0 * k2[vn] + 2.0 * k3[vn] + k4[vn])
                                    if not math.isfinite(nv):
                                        rk4_ok = False
                                        break
                                    nxt_st[vn] = nv
                                if not rk4_ok:
                                    break
                                cur_st = nxt_st
                            except Exception:
                                rk4_ok = False
                                break
                        if not rk4_ok:
                            raise ValueError(
                                f"Declared ode_rhs produced non-finite RK4 integration state at step {k}"
                            )
                        step_tol = max(1e-3, 10.0 * dt_k * dt_k)
                        for vname in ode_var_list:
                            fd_deriv = (traj[k + 1][vname] - traj[k][vname]) / dt_k
                            rk4_deriv = (cur_st[vname] - traj[k][vname]) / dt_k
                            denom = max(1.0, abs(rk4_deriv), var_scales[vname])
                            rel_res = abs(fd_deriv - rk4_deriv) / denom
                            if rel_res > max_rel_ode_res:
                                max_rel_ode_res = rel_res
                            if rel_res > step_tol:
                                raise ValueError(
                                    f"Trajectory violates declared ode_rhs[{vname!r}] at step {k}: "
                                    f"fd={fd_deriv:.6g} vs rk4_deriv={rk4_deriv:.6g} (rel_res={rel_res:.3e} > {step_tol:.3e})"
                                )
                    dt_steps_sorted = sorted(dt_steps)
                    med_dt = dt_steps_sorted[len(dt_steps_sorted) // 2]

                    # Verifier independently evaluates `invariant_expr` at every trajectory step
                    vals = [_eval_invariant_ast(inv_tree, st) for st in traj]
                    drift = max(abs(x - vals[0]) for x in vals)

                    # Cross-check optional author-reported `conserved_values` and `max_drift`
                    if "conserved_values" in out:
                        raw_series = out["conserved_values"]
                        if not isinstance(raw_series, list) or len(raw_series) != len(vals):
                            raise ValueError("Reported conserved_values length contradicts trajectory length")
                        for k, rv in enumerate(raw_series):
                            fv = float(rv)
                            if not math.isfinite(fv) or abs(fv - vals[k]) > 1e-9:
                                raise ValueError(
                                    f"Reported conserved_values[{k}]={fv} contradicts verifier-recomputed "
                                    f"invariant_expr={vals[k]}"
                                )
                    if "max_drift" in out:
                        rep_drift = float(out["max_drift"])
                        if not math.isfinite(rep_drift) or abs(rep_drift - drift) > 1e-9:
                            raise ValueError(f"Reported max_drift={rep_drift} contradicts recomputed trajectory drift={drift}")

                    run_series.append(vals)
                    run_drifts.append(drift)
                    run_init_states.append({v: traj[0][v] for v in ode_vars})
                    run_exprs.append(inv_expr.strip())
                    run_odes.append(ode_norm)
                    run_used_vars.append(used_vars)
                    run_var_deltas.append(var_deltas)
                    run_med_dts.append(med_dt)
                    run_max_ode_res.append(max_rel_ode_res)
                except Exception as exc:
                    failed_msg = str(exc)
                    break

            if sbx_viol:
                sym_reports.append({"property_kind": prop["property_kind"], "ok": False, "error": "SANDBOX_VIOLATION"})
                continue
            if failed_msg is not None or len(run_series) != len(challenge_scales):
                err_codes.append(ERR_CONSERVATION_OR_SYMMETRY_VIOLATION)
                sym_reports.append({"property_kind": prop["property_kind"], "ok": False, "error": failed_msg or "incomplete challenge runs"})
                continue

            tol = float(prop["tolerance"])
            expr_consistent = (len(set(run_exprs)) == 1) and all(od == run_odes[0] for od in run_odes)
            # Verify --dt refinement actually refined trajectory step spacing in run 2 (0.0025 vs 0.005)
            # AND strictly reduced ODE midpoint residual when base residual > 1e-4 (closes LIVE-!
            dt_responsive = (
                run_med_dts[0] > 0
                and (0.25 * run_med_dts[0] <= run_med_dts[2] <= 0.75 * run_med_dts[0])
            )
            ode_converges_with_dt = (run_max_ode_res[0] <= 1e-4) or (run_max_ode_res[2] <= 0.6 * run_max_ode_res[0])
            # Exact SymPy Lie-derivative & off-diagonal Jacobian coupling proof inside sandbox!
            sbx_lie, lie_out = _run_internal_sandboxed(
                "_sbx_verify_physics_ode_lie_derivative",
                {
                    "invariant_expr": run_exprs[0],
                    "ode_rhs": run_odes[0],
                    "used_vars": sorted(run_used_vars[0]),
                },
                cwd=staged,
                cfg=cfg,
            )
            if sbx_lie.escape_violations_detected:
                err_codes.append(ERR_SANDBOX_VIOLATION)
                sym_reports.append({"property_kind": prop["property_kind"], "ok": False, "error": "SANDBOX_VIOLATION"})
                continue
            lie_ok = bool(lie_out and lie_out.get("ok") is True)

            # Verify initial state vector genuinely responds across all 3 randomized IC scales
            init_keys = sorted(run_init_states[0].keys())
            init_deltas_ok = (
                all(set(st.keys()) == set(init_keys) for st in run_init_states)
                and max(abs(run_init_states[1][k] - run_init_states[0][k]) for k in init_keys) > 1e-6
                and max(abs(run_init_states[2][k] - run_init_states[1][k]) for k in init_keys) > 1e-6
                and max(abs(run_init_states[2][k] - run_init_states[0][k]) for k in init_keys) > 1e-6
            )
            # Verify invariant values respond distinctly across all 3 randomized scales
            i0, i1, i2 = run_series[0][0], run_series[1][0], run_series[2][0]
            pair_diffs = (abs(i1 - i0), abs(i2 - i1), abs(i2 - i0))
            ic_response = min(pair_diffs)
            drifts_ok = all(math.isfinite(d) and 0.0 <= d <= tol for d in run_drifts)
            responsive_ok = (
                expr_consistent
                and dt_responsive
                and ode_converges_with_dt
                and lie_ok
                and init_deltas_ok
                and all(math.isfinite(d) and d > 1e-9 for d in pair_diffs)
            )
            # Bind EVERY `ode_rhs` variable to the artifact's declared physics specification (`quantities`, `equations`,
            # `domain_of_validity_guards`, or an active CONVERGENT_FLOATING_POINT numerical replication observable set)
            # so a partial 1-variable overlap spoof (`{"x": "v_fake", "v_fake": "-x"}`) cannot smuggle an unbound toy ODE!
            declared_phys_syms: Set[str] = {str(q["symbol"]) for q in di.get("quantities", []) if isinstance(q, dict) and q.get("symbol")}
            for _eq in di.get("equations", []):
                try:
                    _et = ast.parse(str(_eq.get("ast_or_expr", "")), mode="eval")
                    for _nd in ast.walk(_et):
                        if isinstance(_nd, ast.Name):
                            declared_phys_syms.add(_nd.id)
                except Exception:
                    pass
            for _grd in ((di.get("physical_regime") or {}).get("domain_of_validity_guards") or []):
                try:
                    _gt = ast.parse(str(_grd), mode="eval")
                    for _nd in ast.walk(_gt):
                        if isinstance(_nd, ast.Name):
                            declared_phys_syms.add(_nd.id)
                except Exception:
                    for _tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(_grd)):
                        declared_phys_syms.add(_tok)
            _nspec = di.get("numerical_spec") or {}
            _rproto = _nspec.get("replication_protocol") if isinstance(_nspec, dict) else None
            _used_obs_source = False
            if (
                isinstance(_nspec, dict)
                and _nspec.get("mode") == "CONVERGENT_FLOATING_POINT"
                and isinstance(_rproto, dict)
                and isinstance(_rproto.get("observables"), list)
            ):
                for _raw_obs in _rproto.get("observables", []):
                    _os = str(_raw_obs).strip()
                    if _os:
                        declared_phys_syms.add(_os)
                        _used_obs_source = True
                        if "_" in _os:
                            declared_phys_syms.add(_os.split("_", 1)[0])
            ode_var_set = set(run_odes[0].keys())
            ode_bound_to_declared = bool(ode_var_set) and ode_var_set.issubset(declared_phys_syms)
            ode_binding_source = (
                ("DECLARED_PHYSICS_AND_REPLICATION_OBSERVABLES" if _used_obs_source else "DECLARED_QUANTITIES_OR_EQUATIONS")
                if ode_bound_to_declared
                else "UNBOUND"
            )

            expected_ode = prop.get("expected_ode_rhs")
            expected_ode_ok = True
            if isinstance(expected_ode, dict) and expected_ode:
                expected_ode_ok = (set(expected_ode.keys()) == ode_var_set) and (not failed_msg)

            ok = drifts_ok and responsive_ok and ode_bound_to_declared and expected_ode_ok
            if not ok:
                err_codes.append(ERR_CONSERVATION_OR_SYMMETRY_VIOLATION)
            sym_reports.append(
                {
                    "property_kind": prop["property_kind"],
                    "ok": ok,
                    "challenge_scales": list(challenge_scales),
                    "challenge_dts": list(challenge_dts),
                    "invariant_expr": run_exprs[0],
                    "ode_rhs": run_odes[0],
                    "ode_bound_to_declared_physics": ode_bound_to_declared,
                    "ode_binding_source": ode_binding_source,
                    "expected_ode_rhs_matched": expected_ode_ok,
                    "lie_derivative_proof": lie_out or {"ok": False},
                    "median_trajectory_dts": run_med_dts,
                    "dt_responsive": dt_responsive,
                    "ode_residual_converges_with_dt": ode_converges_with_dt,
                    "max_midpoint_ode_residuals": run_max_ode_res,
                    "recomputed_max_drifts": run_drifts,
                    "recomputed_initial_invariants": [i0, i1, i2],
                    "ic_perturbation_response_min": ic_response,
                    "initial_state_responsive": init_deltas_ok,
                    "dynamical_var_deltas_base": run_var_deltas[0],
                    "responsive_to_ic_challenge": responsive_ok,
                    "n_points": len(run_series[0]),
                    "tolerance": tol,
                }
            )

        formalization_binding_error: Optional[str] = None
        if isinstance(formalization, dict):
            f_stmt = str(formalization.get("statement_representation") or "").strip()
            f_sha = formalization.get("statement_canonical_sha256")
            if f_stmt and f_sha is not None:
                c_stmt = f_stmt[len("PP_ALL:") :].strip() if f_stmt.startswith("PP_ALL:") else f_stmt
                if str(f_sha).strip() != sha256_text(c_stmt):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    formalization_binding_error = "Formalization statement_canonical_sha256 mismatch"
            if f_stmt and formalization_binding_error is None:
                decl_syms = set((di.get("symbols") or {}).keys())
                for q_obj in (di.get("quantities") or []):
                    if isinstance(q_obj, dict) and q_obj.get("symbol"):
                        decl_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(q_obj["symbol"])))
                for eq_obj in (di.get("equations") or []):
                    if isinstance(eq_obj, dict):
                        for side_k in ("ast_or_expr", "lhs_expr", "rhs_expr", "expression"):
                            decl_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(eq_obj.get(side_k) or "")))
                for inv_obj in (di.get("claimed_invariants") or []):
                    if isinstance(inv_obj, dict):
                        decl_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(inv_obj.get("invariant_expr") or "")))
                for sym_obj in (di.get("declared_symmetries_and_physicality") or []):
                    if isinstance(sym_obj, dict):
                        for sk_s in ("invariant_expr", "expression", "description", "symmetry_name"):
                            decl_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(sym_obj.get(sk_s) or "")))
                m_pin_eq = re.search(r"(?:EQUATION|INVARIANT|FORMULA)\s*:\s*([^\n;]+)", f_stmt, re.IGNORECASE)
                if m_pin_eq:
                    _pin_raw_eq = m_pin_eq.group(1).strip()
                    _math_builtins = {"sin", "cos", "tan", "exp", "log", "sqrt", "pi", "abs", "Rational"}
                    pin_syms = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _pin_raw_eq)) - _math_builtins
                    # Require pinned equation/formula/invariant to actually match a verified equation or invariant
                    # in `di["equations"]` / `di["claimed_invariants"]` / `di["declared_symmetries_and_physicality"]`
                    # (never satisfied by merely declaring unused symbols in `quantities` or prose `description`!).
                    _eq_expr_pool: List[str] = []
                    for _eo in (di.get("equations") or []):
                        if isinstance(_eo, dict):
                            for _sk in ("ast_or_expr", "expression"):
                                if _eo.get(_sk):
                                    _eq_expr_pool.append(str(_eo[_sk]).strip())
                            if _eo.get("lhs_expr") and _eo.get("rhs_expr"):
                                _eq_expr_pool.append(f"{_eo['lhs_expr']} == {_eo['rhs_expr']}")
                    for _io in (di.get("claimed_invariants") or []):
                        if isinstance(_io, dict) and _io.get("invariant_expr"):
                            _eq_expr_pool.append(str(_io["invariant_expr"]).strip())
                    for _so in (di.get("declared_symmetries_and_physicality") or []):
                        if isinstance(_so, dict):
                            for _sk2 in ("invariant_expr", "expression"):
                                if _so.get(_sk2):
                                    _eq_expr_pool.append(str(_so[_sk2]).strip())
                    _eq_pool_syms: Set[str] = set()
                    for _ep_s in _eq_expr_pool:
                        _eq_pool_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _ep_s))
                    if pin_syms and not (pin_syms <= _eq_pool_syms):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        formalization_binding_error = (
                            f"Pinned Formalization symbols {sorted(pin_syms - _eq_pool_syms)} missing from verified artifact equations/invariants"
                        )
                    elif _eq_expr_pool and re.search(r"(==|>=|<=|>|<|=)", _pin_raw_eq):
                        # Symbolic exact equation AND directional inequality match via strict AST-to-SymPy parser!
                        def _split_rel_expr(raw_rel: str) -> Optional[Tuple[str, str, str]]:
                            norm_r = re.sub(r"(?<![=!<>])=(?!=)", "==", raw_rel.replace("^", "**")).strip()
                            for op_s in ("==", ">=", "<=", ">", "<"):
                                if op_s in norm_r:
                                    parts = norm_r.split(op_s, 1)
                                    if len(parts) == 2 and parts[0].strip() and parts[1].strip():
                                        return parts[0].strip(), op_s, parts[1].strip()
                            return None

                        _p_rel = _split_rel_expr(_pin_raw_eq)
                        if _p_rel is None:
                            err_codes.append(ERR_TARGET_MISMATCH)
                            formalization_binding_error = (
                                f"Pinned Formalization relation `{_pin_raw_eq}` could not be parsed cleanly"
                            )
                        else:
                            try:
                                import sympy as _sp_feq
                                _all_feq_syms = {
                                    nm: _sp_feq.Symbol(nm, real=True)
                                    for nm in (pin_syms | _eq_pool_syms | set(CONST_SI_DIMS.keys()))
                                }
                                _p_lhs_s, _p_op_s, _p_rhs_s = _p_rel
                                _p_l_e = _parse_physics_sympy_ast(ast.parse(_p_lhs_s, mode="eval").body, _all_feq_syms)
                                _p_r_e = _parse_physics_sympy_ast(ast.parse(_p_rhs_s, mode="eval").body, _all_feq_syms)
                                # Normalize inequalities into canonical `expr >= 0` or `expr > 0`
                                if _p_op_s == "<=":
                                    _p_canon_op, _p_diff = ">=", _p_r_e - _p_l_e
                                elif _p_op_s == "<":
                                    _p_canon_op, _p_diff = ">", _p_r_e - _p_l_e
                                else:
                                    _p_canon_op, _p_diff = _p_op_s, _p_l_e - _p_r_e

                                _eq_matched_sym = False
                                for _cand_eq in _eq_expr_pool:
                                    _c_rel = _split_rel_expr(_cand_eq)
                                    if _c_rel is None:
                                        continue
                                    _c_lhs_s, _c_op_s, _c_rhs_s = _c_rel
                                    try:
                                        _c_l_e = _parse_physics_sympy_ast(ast.parse(_c_lhs_s, mode="eval").body, _all_feq_syms)
                                        _c_r_e = _parse_physics_sympy_ast(ast.parse(_c_rhs_s, mode="eval").body, _all_feq_syms)
                                        if _c_op_s == "<=":
                                            _c_canon_op, _c_diff = ">=", _c_r_e - _c_l_e
                                        elif _c_op_s == "<":
                                            _c_canon_op, _c_diff = ">", _c_r_e - _c_l_e
                                        else:
                                            _c_canon_op, _c_diff = _c_op_s, _c_l_e - _c_r_e

                                        if _p_canon_op == "==":
                                            if _c_canon_op == "==" and (_sp_feq.simplify(_p_diff - _c_diff) == 0 or _sp_feq.simplify(_p_diff + _c_diff) == 0):
                                                _eq_matched_sym = True
                                                break
                                        elif _p_canon_op == ">=":
                                            if _c_canon_op in (">=", ">") and _sp_feq.simplify(_p_diff - _c_diff) == 0:
                                                _eq_matched_sym = True
                                                break
                                        elif _p_canon_op == ">":
                                            if _c_canon_op == ">" and _sp_feq.simplify(_p_diff - _c_diff) == 0:
                                                _eq_matched_sym = True
                                                break
                                    except Exception:
                                        continue
                                if not _eq_matched_sym:
                                    err_codes.append(ERR_TARGET_MISMATCH)
                                    formalization_binding_error = (
                                        f"Pinned Formalization relation `{_pin_raw_eq}` does not symbolically match any verified relation in artifact"
                                    )
                            except Exception as _exc_feq:
                                err_codes.append(ERR_TARGET_MISMATCH)
                                formalization_binding_error = (
                                    f"Pinned Formalization relation `{_pin_raw_eq}` could not be symbolically parsed/matched: {_exc_feq}"
                                )
                elif decl_syms:
                    _di_sym_words = {
                        w.lower()
                        for w in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", json.dumps(di, default=str))
                        if len(w) >= 2
                    }
                    _st_ps_toks = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", f_stmt))
                    _stop_ps = {
                        "the", "and", "for", "with", "from", "into", "that", "this", "prove",
                        "show", "verify", "compute", "find", "under", "over", "using", "model",
                        "system", "equation", "physics", "symbolic", "dimensional", "invariant",
                    }
                    if not (_st_ps_toks & decl_syms) and not (({w.lower() for w in _st_ps_toks} - _stop_ps) & _di_sym_words):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        formalization_binding_error = (
                            "Formalization shares zero physical quantities, equations, or domain anchors with artifact"
                        )

        err_codes = unique_error_codes(err_codes)
        status = "SANDBOX_VIOLATION" if ERR_SANDBOX_VIOLATION in err_codes else ("REJECTED" if err_codes else "VERIFIED")
        ceiling = "REJECTED" if err_codes else "MODEL_CONSEQUENCE_VERIFIED"

        machine_checks: Dict[str, Any] = {
            "unit_system": unit_sys["base_system"],
            "si_restoration_applied": bool(restoration_map),
            "verifier_challenge_scales": list(challenge_scales),
            "equation_checks": eq_reports,
            "symmetry_checks": sym_reports,
        }
        if si_restoration_error:
            machine_checks["si_restoration_error"] = si_restoration_error
        if formalization_binding_error:
            machine_checks["formalization_binding_error"] = formalization_binding_error

        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="physics-dim-sym-verifier", engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_last,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes,
            machine_checks=machine_checks,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)


# ===========================================================================
# 4. Chemistry Identity (Real RDKit + InChIKey) & Exact Rational Stoichiometry Verifier
# ===========================================================================


from plumb_engine.chem_formula import (
    _NONMETAL_POLYATOMIC_ION_ELS,
    _VALID_CHEMICAL_ELEMENTS,
    parse_chemical_formula_and_charge,
)


