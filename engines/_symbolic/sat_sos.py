"""Exact SAT/LRAT proof checking, rational sum-of-squares (SOS), and CAS identity verifier.

Verifies DIMACS CNF assignments, runs compiled C `lrat-check` UNSAT certificates, checks
exact rational LDL^T sum-of-squares decompositions without `sympy.sympify`, and checks
symbolic algebraic identities inside an isolated sandbox.
"""
from __future__ import annotations

from .common import *  # noqa: F401,F403
from .common import _is_strict_int, _run_internal_sandboxed, _run_untrusted_python

def parse_dimacs_cnf(text: str) -> Tuple[int, Dict[int, Tuple[int, ...]]]:
    """Strictly parse DIMACS CNF into `(num_vars, {1-based clause_id: tuple_of_lits})`.

    Fails closed on SATLIB `%` truncation markers, duplicate `p cnf` headers, non-integer tokens,
    unterminated clauses, out-of-range variable indices, empty CNFs, or header clause-count mismatch.
    """
    clauses: Dict[int, Tuple[int, ...]] = {}
    header_vars: Optional[int] = None
    header_clauses: Optional[int] = None
    saw_header = False
    cid = 1
    buf: List[int] = []
    for raw in (text or "").splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if "%" in line:
            raise ValueError("SATLIB `%` marker forbidden in strict DIMACS CNF")
        if line.startswith("p ") or line == "p":
            if saw_header:
                raise ValueError("Duplicate `p cnf` header in DIMACS CNF")
            parts = line.split()
            if len(parts) != 4 or parts[1] != "cnf":
                raise ValueError(f"Malformed DIMACS header: {line!r}")
            header_vars = int(parts[2])
            header_clauses = int(parts[3])
            if header_vars < 0 or header_clauses <= 0:
                raise ValueError(f"Invalid DIMACS header bounds: vars={header_vars}, clauses={header_clauses}")
            saw_header = True
            continue
        if not saw_header:
            raise ValueError("Clause literals encountered before `p cnf` header")
        for tok in line.split():
            lit = int(tok)
            if lit == 0:
                clauses[cid] = tuple(buf)
                cid += 1
                buf = []
            else:
                if header_vars is not None and abs(lit) > header_vars:
                    raise ValueError(f"Literal {lit} exceeds declared DIMACS variable count {header_vars}")
                buf.append(lit)
    if not saw_header or header_clauses is None or header_vars is None:
        raise ValueError("Missing `p cnf` header in DIMACS CNF")
    if buf:
        raise ValueError("Unterminated DIMACS CNF clause missing trailing `0`")
    if not clauses or len(clauses) != header_clauses:
        raise ValueError(f"DIMACS CNF declared {header_clauses} clauses but parsed {len(clauses)}")
    return header_vars, clauses


def verify_sat_assignment_witness(cnf_text: str, assignment_text: str) -> Tuple[bool, str]:
    try:
        num_vars, clauses = parse_dimacs_cnf(cnf_text)
    except ValueError as exc:
        return False, f"Malformed DIMACS CNF: {exc}"
    if not clauses:
        return False, "Empty DIMACS CNF (0 clauses) rejected fail-closed"
    true_lits: Set[int] = set()
    for raw in (assignment_text or "").splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("v "):
            line = line[2:]
        for tok in line.split():
            try:
                lit = int(tok)
            except ValueError:
                return False, f"Non-integer token {tok!r} in SAT assignment witness"
            if lit == 0:
                continue
            if abs(lit) > num_vars:
                return False, f"SAT witness literal {lit} exceeds declared variable count {num_vars}"
            if -lit in true_lits:
                return False, f"Contradictory SAT assignment assigns both {lit} and {-lit}"
            true_lits.add(lit)
    for cid, cl in clauses.items():
        if not any(l in true_lits for l in cl):
            return False, f"Clause {cid} {cl} unsatisfied by witness assignment"
    return True, f"Verified SAT assignment satisfies all {len(clauses)} clauses"


def _is_lrat_stdout_verified(exit_code: int, stdout: str, expected_clauses: Optional[int] = None) -> bool:
    """Strictly verify compiled C `lrat-check` output without substring spoofing or clause-count desync."""
    if exit_code != 0:
        return False
    lines = [ln.strip() for ln in (stdout or "").splitlines() if ln.strip()]
    if not lines:
        return False
    has_verdict = any(ln == "s VERIFIED" for ln in lines)
    has_error = any(
        ln.startswith("c ERROR") or ln in ("c NOT VERIFIED", "s NOT VERIFIED") or "NOT VERIFIED" in ln
        for ln in lines
    )
    if not has_verdict or has_error:
        return False
    parsed_lines = [ln for ln in lines if ln.startswith("c parsed a formula with ")]
    if not parsed_lines:
        return False
    m = re.search(r"c parsed a formula with\s+(\d+)\s+variables and\s+(\d+)\s+clauses", parsed_lines[-1])
    if not m or int(m.group(2)) <= 0:
        return False
    if expected_clauses is not None and int(m.group(2)) != expected_clauses:
        return False
    return True


def _is_drat_stdout_verified(exit_code: int, stdout: str) -> bool:
    """Strictly verify compiled C `drat-trim` output line-by-line."""
    if exit_code != 0:
        return False
    lines = [ln.strip() for ln in (stdout or "").replace("\r", "\n").splitlines() if ln.strip()]
    if not lines:
        return False
    has_verdict = any(ln == "s VERIFIED" for ln in lines)
    has_error = any(
        ln in ("s NOT VERIFIED", "s MEMORY ALLOCATION ERROR", "s DERIVATION")
        or "NOT VERIFIED" in ln
        or ln.lower().startswith("c error")
        or "wrong binary prefix" in ln.lower()
        for ln in lines
    )
    return bool(has_verdict and not has_error)


def verify_lrat_proof(cnf_text: str, lrat_text: str, *, prefer_oci: bool = False) -> Tuple[bool, str, int]:
    """Run the compiled C `lrat-check` binary (Marijn Heule's full RUP + RAT verifier) inside the
    strict zero-network OS sandbox. Refuses silent fallback to RUP-only loops."""
    lrat_bin = find_pinned_tool_binary("lrat-check")
    if lrat_bin is None or not lrat_bin.exists():
        raise RuntimeError(
            "Compiled C `lrat-check` binary not found under .tools/lrat-check or PATH "
            "(refusing to misbrand a RUP-only Python loop as `lrat-check`)"
        )
    steps = sum(1 for ln in (lrat_text or "").splitlines() if ln.strip() and not ln.strip().startswith("c"))
    try:
        _, parsed_clauses = parse_dimacs_cnf(cnf_text or "")
    except ValueError as exc:
        return False, f"Compiled C lrat-check REJECTED malformed DIMACS CNF: {exc}", steps
    if not parsed_clauses or steps <= 0:
        return False, "Compiled C lrat-check REJECTED: empty CNF or empty LRAT proof", steps
    cfg = SandboxConfig(cpu_limit_sec=15, wall_timeout_sec=25, memory_limit_mb=512, prefer_oci=prefer_oci)
    with tempfile.TemporaryDirectory(prefix="plumb_lrat_") as td:
        tdp = Path(td)
        cnf_p = tdp / "inst.cnf"
        lrat_p = tdp / "proof.lrat"
        cnf_p.write_text(cnf_text, encoding="utf-8")
        lrat_p.write_text(lrat_text, encoding="utf-8")
        sbx = run_sandboxed([str(lrat_bin), str(cnf_p), str(lrat_p)], cwd=tdp, config=cfg)
        combined = (sbx.stdout + "\n" + sbx.stderr).strip()
        if sbx.escape_violations_detected:
            return False, f"Sandbox violation during lrat-check: {sbx.escape_violations_detected}", steps
        if _is_lrat_stdout_verified(sbx.exit_code, sbx.stdout, expected_clauses=len(parsed_clauses)):
            return True, f"Compiled C lrat-check VERIFIED ({steps} proof lines)", steps
        tail = combined.splitlines()[-3:] if combined else [f"exit={sbx.exit_code}"]
        return False, f"Compiled C lrat-check REJECTED: {' | '.join(tail)}", steps


def _sbx_verify_sat(payload: Dict[str, Any]) -> Dict[str, Any]:
    ok, msg = verify_sat_assignment_witness(payload["cnf"], payload["assignment"])
    return {"ok": ok, "message": msg}


# ===========================================================================
# 2. Safe AST Real-Polynomial Parser & Exact Rational SOS LDL^T / CAS Verifier
# (ZERO `sympy.sympify` -> closes C1 RCE & `-x^2` complex-monomial exploit!)
# ===========================================================================

def parse_real_polynomial_ast(expr_str: str, allowed_vars: Dict[str, sp.Symbol]) -> sp.Expr:
    """Strictly parse a real polynomial over `allowed_vars` with exact rational coefficients ONLY.

    Rejects:
    - Arbitrary Python calls (`__import__`, `eval`, `sqrt`, `I`, `sin`, etc.) -> C1 RCE & non-real SOS impossible!
    - Binary float literals (`0.5`) or booleans (`True`) -> ERR_FLOAT_AS_EXACT!
    - Negative or non-integer exponents -> real polynomial ring Q[x_1, ..., x_n] strictly enforced!
    """
    if not isinstance(expr_str, str) or not expr_str.strip():
        raise ValueError("Empty polynomial expression")
    import sympy as sp
    try:
        tree = ast.parse(expr_str.strip(), mode="eval").body
    except SyntaxError as exc:
        raise ValueError(f"Invalid polynomial syntax: {exc}") from exc

    def _eval(node: ast.AST) -> sp.Expr:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                raise ValueError("ERR_FLOAT_AS_EXACT: boolean constant forbidden in polynomial")
            if isinstance(node.value, float):
                raise ValueError("ERR_FLOAT_AS_EXACT: binary float literal forbidden in exact rational polynomial")
            if isinstance(node.value, int):
                return sp.Integer(node.value)
            raise ValueError(f"Forbidden constant type {type(node.value).__name__} in polynomial")
        if isinstance(node, ast.Name):
            if node.id in allowed_vars:
                return allowed_vars[node.id]
            raise ValueError(f"Forbidden/undeclared symbol `{node.id}` (complex `I` and functions disallowed in real SOS)")
        if isinstance(node, ast.UnaryOp):
            v = _eval(node.operand)
            if isinstance(node.op, ast.UAdd):
                return v
            if isinstance(node.op, ast.USub):
                return -v
            raise ValueError(f"Forbidden unary operator {type(node.op).__name__}")
        if isinstance(node, ast.BinOp):
            l = _eval(node.left)
            r = _eval(node.right)
            if isinstance(node.op, ast.Add):
                return l + r
            if isinstance(node.op, ast.Sub):
                return l - r
            if isinstance(node.op, ast.Mult):
                return l * r
            if isinstance(node.op, ast.Div):
                # Allow exact rational scalar denominators ONLY (no rational function cancellation x/x!)
                if not r.is_Number or r == 0:
                    raise ValueError("ERR_UNSOUND_CAS_SIMPLIFICATION: non-constant or zero denominator forbidden in polynomial")
                return l / r
            if isinstance(node.op, ast.Pow):
                if not r.is_Integer or int(r) < 0 or int(r) > 64:
                    raise ValueError(f"Polynomial exponent must be a non-negative integer <= 64, got {r}")
                return l ** int(r)
            raise ValueError(f"Forbidden binary operator {type(node.op).__name__}")
        raise ValueError(f"Forbidden AST node {type(node).__name__} in polynomial (calls/attributes/comprehensions banned)")

    return sp.expand(_eval(tree))


def _parse_exact_rational(val: Any) -> sp.Rational:
    import sympy as sp
    if isinstance(val, bool) or isinstance(val, float):
        raise ValueError("ERR_FLOAT_AS_EXACT: float/bool forbidden in exact rational SOS matrix")
    if isinstance(val, int):
        return sp.Rational(val, 1)
    if isinstance(val, dict) and set(val.keys()) == {"num", "den"}:
        if not (_is_strict_int(val["num"]) and _is_strict_int(val["den"])) or val["den"] < 1:
            raise ValueError("ERR_FLOAT_AS_EXACT: invalid rational object")
        return sp.Rational(val["num"], val["den"])
    if isinstance(val, str):
        s = val.strip()
        if not re.fullmatch(r"-?\d+(?:/\d+)?", s):
            raise ValueError(f"ERR_FLOAT_AS_EXACT: rational string must be integer or p/q, got {val!r}")
        if "/" in s:
            p, q = s.split("/", 1)
            if int(q) < 1:
                raise ValueError("Invalid denominator <= 0")
            return sp.Rational(int(p), int(q))
        return sp.Rational(int(s), 1)
    raise ValueError(f"Unsupported rational entry: {val!r}")


def verify_exact_sos_ldlt(cert_data: Dict[str, Any], *, expected_instance_poly: Optional[str] = None) -> Tuple[bool, str, Dict[str, Any]]:
    """Verify exact real rational Sum-of-Squares certificate: P(x) == v(x)^T L D L^T v(x) with D >= 0."""
    import sympy as sp
    try:
        var_names = cert_data["variables"]
        if not isinstance(var_names, list) or not var_names or not all(isinstance(v, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", v) for v in var_names):
            return False, "Invalid variable list in SOS certificate", {"error_code": ERR_INVALID_PROOF_CERTIFICATE}
        local_dict = {v: sp.Symbol(v, real=True) for v in var_names}

        poly_expr = parse_real_polynomial_ast(cert_data["polynomial"], local_dict)
        if expected_instance_poly is not None:
            inst_expr = parse_real_polynomial_ast(expected_instance_poly, local_dict)
            if sp.expand(poly_expr - inst_expr) != 0:
                return False, "SOS certificate polynomial does NOT match problem_instance_path!", {
                    "error_code": ERR_UNVERIFIED_INSTANCE_ENCODING,
                }

        monomials = [parse_real_polynomial_ast(str(m), local_dict) for m in cert_data["monomial_basis"]]
        k = len(monomials)
        if k == 0:
            return False, "Empty monomial_basis in SOS certificate (k == 0)", {"error_code": ERR_INVALID_PROOF_CERTIFICATE}
        L_raw = cert_data["L_rational"]
        D_raw = cert_data["D_rational"]
        if len(L_raw) != k or any(len(row) != k for row in L_raw) or len(D_raw) != k:
            return False, "Dimension mismatch between monomial_basis, L_rational, and D_rational", {"error_code": ERR_INVALID_PROOF_CERTIFICATE}

        L = sp.Matrix([[_parse_exact_rational(L_raw[i][j]) for j in range(k)] for i in range(k)])
        D_vals = [_parse_exact_rational(d) for d in D_raw]
    except Exception as exc:
        msg = str(exc)
        ec = ERR_FLOAT_AS_EXACT if ERR_FLOAT_AS_EXACT in msg else (ERR_UNSOUND_CAS_SIMPLIFICATION if ERR_UNSOUND_CAS_SIMPLIFICATION in msg else ERR_INVALID_PROOF_CERTIFICATE)
        return False, msg, {"error_code": ec}

    for i in range(k):
        if L[i, i] != 1:
            return False, f"L[{i},{i}] != 1 (must be unit lower-triangular)", {"error_code": ERR_INVALID_PROOF_CERTIFICATE}
        for j in range(i + 1, k):
            if L[i, j] != 0:
                return False, f"L[{i},{j}] != 0 (not lower-triangular)", {"error_code": ERR_INVALID_PROOF_CERTIFICATE}
        if D_vals[i] < 0:
            return False, f"D[{i}] = {D_vals[i]} < 0 (not positive semidefinite!)", {"error_code": ERR_INVALID_PROOF_CERTIFICATE}

    D = sp.diag(*D_vals)
    v = sp.Matrix(monomials)
    Q = L * D * L.T
    reconstructed = sp.expand((v.T * Q * v)[0])
    residual = sp.expand(poly_expr - reconstructed)
    if residual != 0:
        return False, f"Non-zero polynomial residual in SOS LDL^T check: {residual}", {
            "error_code": ERR_INVALID_PROOF_CERTIFICATE, "residual": str(residual),
        }

    return True, "Exact real-rational SOS LDL^T identity verified with zero symbolic residual and D >= 0", {
        "basis_size": k, "D_min": str(min(D_vals)), "residual": "0",
    }


def _check_formalization_poly_binding(
    fmt: str,
    inst_text: str,
    var_names: Sequence[str],
    formalization_stmt: Optional[str],
    formalization_sha: Optional[str],
) -> Tuple[bool, str]:
    """T2-20261205R2-CRIT-5 + T2-20261205R3-CRIT-1: Mechanically bind verified `problem_instance_path`
    to `Formalization.statement_representation` via SymPy AST AND verify canonical SHA-256 integrity.
    NEVER trusts a detached `statement_canonical_sha256` over free-form prose."""
    import sympy as sp
    inst_clean = inst_text.strip()
    stmt = str(formalization_stmt or "").strip()
    if not stmt:
        return False, "Formalization missing statement_representation binding to verified problem_instance_path"
    canon_stmt = stmt[len("PP_ALL:") :].strip() if stmt.startswith("PP_ALL:") else stmt
    expected_fsha = sha256_text(canon_stmt)
    if formalization_sha is not None and str(formalization_sha).strip() != expected_fsha:
        return (
            False,
            f"Formalization statement_canonical_sha256 ({str(formalization_sha).strip()[:12]}) "
            f"does not match canonical hash of statement_representation ({expected_fsha[:12]})",
        )
    try:
        local_dict = {v: sp.Symbol(v, real=True) for v in var_names}
        if fmt == "EXACT_SOS_LDLT_CERT":
            s = stmt
            for pref in ("POLY_NONNEG:", "SOS_NONNEG:"):
                if s.startswith(pref):
                    s = s[len(pref) :].strip()
            s = re.sub(r"\s*(?:>=|≥)\s*0\s*$", "", s).strip()
            s = s.replace("^", "**")
            f_poly = parse_real_polynomial_ast(s, local_dict)
            i_poly = parse_real_polynomial_ast(inst_clean.replace("^", "**"), local_dict)
            if sp.expand(f_poly - i_poly) == 0:
                return True, "exact_symbolic_polynomial_match"
            return False, f"Formalization statement {stmt!r} does not symbolically match SOS problem_instance_path {inst_clean!r}"
        if fmt == "CAS_EXACT_WITNESS":
            s = stmt
            for pref in ("CAS_IDENTITY:", "EXACT_IDENTITY:"):
                if s.startswith(pref):
                    s = s[len(pref) :].strip()
            s = s.replace("^", "**")
            if "==" in s:
                fl_s, fr_s = s.split("==", 1)
            elif "=" in s and not any(op in s for op in (">=", "<=", "!=")):
                fl_s, fr_s = s.split("=", 1)
            else:
                return False, f"Formalization statement {stmt!r} must pin an explicit `lhs == rhs` equation matching problem_instance_path"
            if "==" not in inst_clean:
                return False, "CAS problem_instance_path missing `==`"
            il_s, ir_s = inst_clean.replace("^", "**").split("==", 1)
            fl = parse_real_polynomial_ast(fl_s, local_dict)
            fr = parse_real_polynomial_ast(fr_s, local_dict)
            il = parse_real_polynomial_ast(il_s, local_dict)
            ir = parse_real_polynomial_ast(ir_s, local_dict)
            same_dir = (sp.expand(fl - il) == 0 and sp.expand(fr - ir) == 0)
            flip_dir = (sp.expand(fl - ir) == 0 and sp.expand(fr - il) == 0)
            if same_dir or flip_dir:
                return True, "exact_symbolic_identity_match"
            return False, f"Formalization statement {stmt!r} does not match CAS problem_instance_path {inst_clean!r}"
    except Exception as exc:
        return False, f"Formalization statement {stmt!r} failed canonical algebraic binding against {inst_clean!r}: {exc}"
    return False, f"Unsupported symbolic binding format {fmt!r}"


def _sbx_verify_sos(payload: Dict[str, Any]) -> Dict[str, Any]:
    ok, msg, det = verify_exact_sos_ldlt(payload["cert"], expected_instance_poly=payload.get("instance_poly"))
    bound_ok = False
    bound_msg = ""
    if ok and payload.get("require_formalization_binding"):
        bound_ok, bound_msg = _check_formalization_poly_binding(
            "EXACT_SOS_LDLT_CERT",
            str(payload.get("instance_poly") or ""),
            list(payload["cert"].get("variables") or []),
            payload.get("formalization_stmt"),
            payload.get("formalization_sha"),
        )
        if not bound_ok:
            return {
                "ok": False,
                "message": bound_msg,
                "details": {**det, "error_code": ERR_TARGET_MISMATCH, "formalization_instance_bound": False},
            }
    return {"ok": ok, "message": msg, "details": {**det, "formalization_instance_bound": bound_ok, "formalization_binding_mode": bound_msg}}


def _sbx_verify_cas_identity(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Trusted verifier-side exact polynomial identity checker (replaces author-printed stdout!)."""
    import sympy as sp
    cert = payload["cert"]
    inst_text = payload["instance_text"].strip()
    try:
        var_names = cert["variables"]
        local_dict = {v: sp.Symbol(v, real=True) for v in var_names}
        lhs = parse_real_polynomial_ast(cert["lhs"], local_dict)
        rhs = parse_real_polynomial_ast(cert["rhs"], local_dict)
        # Mandatory binding to problem_instance_path (`lhs == rhs`) — never skip if `==` absent!
        if "==" not in inst_text:
            return {
                "ok": False,
                "error_code": ERR_UNVERIFIED_INSTANCE_ENCODING,
                "message": "CAS problem_instance_path must declare explicit `lhs == rhs` target equation",
            }
        i_l, i_r = inst_text.split("==", 1)
        inst_lhs = parse_real_polynomial_ast(i_l, local_dict)
        inst_rhs = parse_real_polynomial_ast(i_r, local_dict)
        if sp.expand(lhs - inst_lhs) != 0 or sp.expand(rhs - inst_rhs) != 0:
            return {"ok": False, "error_code": ERR_UNVERIFIED_INSTANCE_ENCODING, "message": "CAS identity detached from problem_instance_path"}
        diff = sp.expand(lhs - rhs)
        if diff != 0:
            return {"ok": False, "error_code": ERR_UNSOUND_CAS_SIMPLIFICATION, "message": f"Non-zero symbolic difference: {diff}"}
        bound_ok = False
        bound_msg = ""
        if payload.get("require_formalization_binding"):
            bound_ok, bound_msg = _check_formalization_poly_binding(
                "CAS_EXACT_WITNESS",
                inst_text,
                list(var_names),
                payload.get("formalization_stmt"),
                payload.get("formalization_sha"),
            )
            if not bound_ok:
                return {
                    "ok": False,
                    "error_code": ERR_TARGET_MISMATCH,
                    "message": bound_msg,
                    "formalization_instance_bound": False,
                }
        return {
            "ok": True,
            "message": "Exact algebraic identity verified (lhs - rhs == 0)",
            "formalization_instance_bound": bound_ok,
            "formalization_binding_mode": bound_msg,
        }
    except Exception as exc:
        msg = str(exc)
        ec = ERR_FLOAT_AS_EXACT if ERR_FLOAT_AS_EXACT in msg else ERR_UNSOUND_CAS_SIMPLIFICATION
        return {"ok": False, "error_code": ec, "message": msg}


def verify_math_1b_artifact(
    *,
    keypair: Ed25519Keypair,
    question: Dict[str, Any],
    formalization: Dict[str, Any],
    artifact: Dict[str, Any],
    artifact_root: Path,
    verified_bridge_ids: Sequence[str] = (),
    prefer_oci: bool = True,
) -> Dict[str, Any]:
    """Verify MATH_CS_1B exact computational certificate inside OCI/OS sandbox (C1, C2, C5, H1, M3, MAJOR-1, MAJOR-4 hardened)."""
    di = artifact["domain_input"]
    fmt = di["certificate_format"]
    if fmt == "INTERVAL_ARB_CERT":
        from engines.empirical_interval_verifier import verify_interval_enclosure
        return verify_interval_enclosure(
            keypair=keypair,
            artifact=artifact,
            artifact_root=artifact_root,
            certificate_rel_path=str(di.get("certificate_path") or ""),
            question=question,
            formalization=formalization,
            verified_bridge_ids=verified_bridge_ids,
            prefer_oci=prefer_oci,
        )
    pol = di["claim_polarity"]
    cfg = SandboxConfig(cpu_limit_sec=20, wall_timeout_sec=30, memory_limit_mb=1024, prefer_oci=prefer_oci)
    engine_name = "lrat-check" if fmt in ("LRAT", "DRAT", "SAT_ASSIGNMENT_WITNESS") else "sympy-exact-verifier"

    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=f"Manifest integrity rejection: {exc.message}")
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine=engine_name, engine_version="2.1.0",
            engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        err_codes: List[str] = []
        checks: Dict[str, Any] = {"certificate_format": fmt, "claim_polarity": pol}

        inst_path = (staged / di["problem_instance_path"]).resolve()
        cert_path = (staged / di["certificate_path"]).resolve()
        inst_text = inst_path.read_text(encoding="utf-8").strip()

        # Step 1: Verify instance-encoder provenance inside OCI container (or strict OS sandbox fallback) —
        # EXCLUDE problem_instance_path and certificate_path so encoders cannot trivially copy inst.txt!
        enc = di["encoder_provenance"]
        enc1_rel = enc["encoder_code_path"]
        enc1_path = (staged / enc1_rel).resolve()
        enc_staged = verify_and_materialize_artifact(
            artifact, artifact_root, exclude_paths=[di["problem_instance_path"], di["certificate_path"]]
        )
        try:
            sbx_last = _run_untrusted_python(enc1_rel, [], staged=enc_staged, cfg=cfg, use_oci=prefer_oci)
            if sbx_last.escape_violations_detected:
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine=engine_name, engine_version="2.1.0",
                    engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx_last,
                    status="SANDBOX_VIOLATION", epistemic_ceiling="REJECTED",
                    error_codes=[ERR_SANDBOX_VIOLATION], machine_checks={"phase": "encoder_1"},
                )
            if sbx_last.exit_code != 0 or sbx_last.stdout.strip() != inst_text:
                err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                checks["encoder_1_error"] = "Encoder 1 failed or output != problem_instance_path"

            if enc["mode"] == "DUAL_INDEPENDENT_ENCODER":
                enc2_rel = enc.get("second_encoder_code_path")
                if not enc2_rel:
                    err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                else:
                    from engines.empirical_interval_verifier import _semantic_python_ast_sha256

                    enc2_path = (staged / enc2_rel).resolve()
                    ast1_sha = _semantic_python_ast_sha256(enc1_path.read_text(encoding="utf-8"))
                    ast2_sha = _semantic_python_ast_sha256(enc2_path.read_text(encoding="utf-8"))
                    if sha256_file(enc1_path) == sha256_file(enc2_path) or ast1_sha == ast2_sha:
                        err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                        checks["dual_encoder_error"] = (
                            "Dual independent encoders have identical file or semantic AST fingerprint (not codebase-distinct!)"
                        )
                    else:
                        sbx2 = _run_untrusted_python(enc2_rel, [], staged=enc_staged, cfg=cfg, use_oci=prefer_oci)
                        sbx_last = sbx2
                        if sbx2.escape_violations_detected:
                            return emit_signed_receipt(
                                keypair=keypair, artifact=artifact, engine=engine_name, engine_version="2.1.0",
                                engine_binary_sha256=ENGINE_SHA, sandbox_result=sbx2,
                                status="SANDBOX_VIOLATION", epistemic_ceiling="REJECTED",
                                error_codes=[ERR_SANDBOX_VIOLATION], machine_checks={"phase": "encoder_2"},
                            )
                        if sbx2.exit_code != 0 or sbx2.stdout.strip() != inst_text:
                            err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                            checks["encoder_2_mismatch"] = "Second independent encoder disagreed with problem_instance_path"
        finally:
            shutil.rmtree(enc_staged, ignore_errors=True)

        # Step 2: Finite -> Universal bridge check (shared quantifier detector — closes M3, Pass v8 M1 & Pass v11 !)
        dspec = di["domain_spec"]
        _FINITE_ONLY_1B_FORMATS = {"LRAT", "DRAT", "SAT_ASSIGNMENT_WITNESS", "INTERVAL_ARB_CERT"}
        if fmt in _FINITE_ONLY_1B_FORMATS and dspec["kind"] != "FINITE_ENUMERABLE":
            err_codes.append(ERR_FINITE_BRIDGE_GAP)
            err_codes.append(ERR_FINITE_TO_UNIVERSAL_LAUNDERING)
            checks["bridge_gap"] = (
                f"Inherently finite certificate_format={fmt!r} cannot declare domain_spec.kind={dspec['kind']!r} "
                "(must be FINITE_ENUMERABLE with a verified MATH_CS_1A bridge for universal claims)"
            )
        if dspec["kind"] == "FINITE_ENUMERABLE" or fmt in _FINITE_ONLY_1B_FORMATS:
            from plumb_engine.models import check_finite_1b_universal_guard
            if artifact["closure_role"] in ("FULL_TARGET", "COUNTEREXAMPLE"):
                ok_bridge, bridge_msg = check_finite_1b_universal_guard(
                    question=question,
                    formalization=formalization,
                    artifact=artifact,
                    verified_bridge_ids=verified_bridge_ids,
                    allow_compact_real_box=(fmt == "INTERVAL_ARB_CERT"),
                    at_closure=False,
                )
                if not ok_bridge:
                    err_codes.append(ERR_FINITE_BRIDGE_GAP)
                    err_codes.append(ERR_FINITE_TO_UNIVERSAL_LAUNDERING)
                    checks["bridge_gap"] = bridge_msg

        # Step 3: Certificate verification INSIDE the OS/OCI sandbox using REAL compiled binaries!
        engine_bin_sha = ENGINE_SHA
        inst_sha = sha256_text(inst_text.strip())
        checks["verified_instance_sha256"] = inst_sha
        form_repr_1b = str((formalization or {}).get("statement_representation") or "").strip()
        form_sha_1b = (formalization or {}).get("statement_canonical_sha256")
        if isinstance(formalization, dict) and form_repr_1b:
            _canon_1b = form_repr_1b[len("PP_ALL:"):].strip() if form_repr_1b.startswith("PP_ALL:") else form_repr_1b
            _exp_sha_1b = sha256_text(_canon_1b)
            if form_sha_1b is not None and str(form_sha_1b).strip() != _exp_sha_1b:
                err_codes.append(ERR_TARGET_MISMATCH)
                checks["formalization_sha_mismatch"] = (
                    f"Formalization statement_canonical_sha256 ({str(form_sha_1b)[:12]}) != {_exp_sha_1b[:12]}"
                )

        parsed_nvars = 0
        parsed_clauses: Dict[int, Tuple[int, ...]] = {}
        cnf_parse_err: Optional[str] = None
        if fmt in ("LRAT", "DRAT", "SAT_ASSIGNMENT_WITNESS"):
            try:
                parsed_nvars, parsed_clauses = parse_dimacs_cnf(inst_text)
                checks["cnf_num_vars"] = parsed_nvars
                checks["cnf_num_clauses"] = len(parsed_clauses)
            except ValueError as exc_cnf:
                cnf_parse_err = str(exc_cnf)
                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                checks["cnf_parse_error"] = cnf_parse_err

            if not form_repr_1b:
                err_codes.append(ERR_TARGET_MISMATCH)
                checks["cnf_pin_mismatch"] = "Missing Formalization.statement_representation for SAT/UNSAT certificate"
            else:
                if "CNF_SHA256:" in form_repr_1b:
                    _m_sha = re.search(r"CNF_SHA256:\s*([0-9a-fA-F]{64})", form_repr_1b)
                    pinned_cnf_sha = (_m_sha.group(1).lower() if _m_sha else form_repr_1b.split("CNF_SHA256:", 1)[1].strip().lower())
                    raw_inst_sha = sha256_file(inst_path)
                    if pinned_cnf_sha not in (inst_sha, raw_inst_sha):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"CNF SHA-256 {inst_sha[:12]} (raw {raw_inst_sha[:12]}) != pinned Formalization {pinned_cnf_sha[:12]}"
                    else:
                        checks["formalization_instance_bound"] = True
                _cls_vals = list(parsed_clauses.values()) if isinstance(parsed_clauses, dict) else list(parsed_clauses)
                _m_php = re.search(r"\bPHP\(\s*(\d+)\s*,\s*(\d+)\s*\)", form_repr_1b, re.IGNORECASE)
                if _m_php and cnf_parse_err is None:
                    _p_n, _h_n = int(_m_php.group(1)), int(_m_php.group(2))
                    _exp_v = _p_n * _h_n
                    _exp_c = _p_n + _h_n * (_p_n * (_p_n - 1) // 2)
                    if (parsed_nvars, len(_cls_vals)) != (_exp_v, _exp_c):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = (
                            f"CNF shape ({parsed_nvars} vars, {len(_cls_vals)} clauses) != PHP({_p_n},{_h_n}) ({_exp_v} vars, {_exp_c} clauses)"
                        )
                    else:
                        # Structural isomorphism verification of canonical PHP(p_n, h_n):
                        # 1) All clauses non-tautological & pairwise distinct;
                        # 2) Exactly p_n positive clauses of width h_n partitioning {1..p_n*h_n};
                        # 3) Exactly h_n * C(p_n, 2) binary negative clauses forming h_n transversal p_n-cliques!
                        _php_ok = True
                        _php_why = ""
                        _norm_cls: List[FrozenSet[int]] = []
                        for _cl in _cls_vals:
                            _s_cl = frozenset(_cl)
                            if any(-_lit in _s_cl for _lit in _s_cl):
                                _php_ok = False
                                _php_why = "PHP CNF contains tautological clause"
                                break
                            _norm_cls.append(_s_cl)
                        if _php_ok and len(set(_norm_cls)) != _exp_c:
                            _php_ok = False
                            _php_why = "PHP CNF contains duplicate padded clauses"
                        if _php_ok and _p_n >= 2 and _h_n >= 1:
                            _pos_cls = [c for c in _norm_cls if len(c) == _h_n and all(l > 0 for l in c)]
                            _neg_cls = [c for c in _norm_cls if len(c) == 2 and all(l < 0 for l in c)]
                            _all_vars = set().union(*_pos_cls) if _pos_cls else set()
                            if (
                                len(_pos_cls) != _p_n
                                or len(_neg_cls) != _h_n * (_p_n * (_p_n - 1) // 2)
                                or _all_vars != set(range(1, _exp_v + 1))
                                or sum(len(c) for c in _pos_cls) != _exp_v
                            ):
                                _php_ok = False
                                _php_why = f"CNF positive/negative clause partition does not match canonical PHP({_p_n},{_h_n})"
                            else:
                                _var_to_pig: Dict[int, int] = {}
                                for _pi, _pc_s in enumerate(_pos_cls):
                                    for _v in _pc_s:
                                        _var_to_pig[_v] = _pi
                                _neg_adj: Dict[int, Set[int]] = {v: set() for v in range(1, _exp_v + 1)}
                                for _nc_s in _neg_cls:
                                    _u_n, _v_n = (-l for l in _nc_s)
                                    if _var_to_pig.get(_u_n) == _var_to_pig.get(_v_n):
                                        _php_ok = False
                                        _php_why = "PHP negative conflict clause links two holes of the same pigeon"
                                        break
                                    _neg_adj[_u_n].add(_v_n)
                                    _neg_adj[_v_n].add(_u_n)
                                if _php_ok:
                                    _visited_v: Set[int] = set()
                                    _comp_cnt = 0
                                    for _v0 in range(1, _exp_v + 1):
                                        if _v0 in _visited_v:
                                            continue
                                        _comp = {_v0} | _neg_adj[_v0]
                                        if len(_comp) != _p_n or any((_neg_adj[_vc] | {_vc}) != _comp for _vc in _comp):
                                            _php_ok = False
                                            _php_why = f"PHP hole conflict graph is not {_h_n} disjoint K_{_p_n} cliques"
                                            break
                                        if len({_var_to_pig[_vc] for _vc in _comp}) != _p_n:
                                            _php_ok = False
                                            _php_why = "PHP hole clique does not span all pigeons"
                                            break
                                        _visited_v.update(_comp)
                                        _comp_cnt += 1
                                    if _php_ok and _comp_cnt != _h_n:
                                        _php_ok = False
                                        _php_why = f"PHP hole clique count {_comp_cnt} != {_h_n}"
                        if not _php_ok:
                            err_codes.append(ERR_TARGET_MISMATCH)
                            checks["cnf_pin_mismatch"] = _php_why
                        else:
                            checks["formalization_instance_bound"] = True
                def _has_trivial_padding_unsat(cls_list: Sequence[Sequence[int]], n_vars_c: int) -> bool:
                    if n_vars_c < 4:
                        return False
                    unit_lits = {cl[0] for cl in cls_list if len(cl) == 1}
                    if any(-u in unit_lits for u in unit_lits):
                        return True
                    # Also reject 2-var 4-clause embedded trivial contradiction padded out to >= 4 vars
                    cl_sets = {s for cl in cls_list if len(cl) == 2 and len(s := frozenset(cl)) == 2}
                    for c2 in cl_sets:
                        l1, l2 = tuple(c2)
                        if (
                            frozenset((l1, -l2)) in cl_sets
                            and frozenset((-l1, l2)) in cl_sets
                            and frozenset((-l1, -l2)) in cl_sets
                        ):
                            return True
                    return False

                _m_nvar = re.search(r"\b(\d+)\s*-\s*var(?:iable)?s?\s+CNF\b|CNF_VARS:\s*(\d+)", form_repr_1b, re.IGNORECASE)
                if _m_nvar and cnf_parse_err is None:
                    _ev = int(_m_nvar.group(1) or _m_nvar.group(2))
                    _active_vars = {abs(lit) for cl in _cls_vals for lit in cl}
                    if parsed_nvars != _ev:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"CNF num_vars={parsed_nvars} != Formalization pinned vars={_ev}"
                    elif "CNF_SHA256:" not in form_repr_1b and any(any(-l in set(cl) for l in cl) for cl in _cls_vals):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = "Unpinned CNF contains tautological variable-padding clauses (use CNF_SHA256:<hex>)"
                    elif "CNF_SHA256:" not in form_repr_1b and len({frozenset(cl) for cl in _cls_vals}) < len(_cls_vals):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = "Unpinned CNF contains duplicate clause-padding lines (use CNF_SHA256:<hex>)"
                    elif "CNF_SHA256:" not in form_repr_1b and len(_active_vars) < _ev:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"Unpinned {_ev}-var CNF only references {len(_active_vars)} active variables (padded header rejected)"
                    elif "CNF_SHA256:" not in form_repr_1b and _has_trivial_padding_unsat(_cls_vals, parsed_nvars):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = "Unpinned dimension-only CNF uses trivial unit/2-var contradiction padding (pin exact instance with CNF_SHA256:<hex>)"
                    elif "CNF_SHA256:" not in form_repr_1b and artifact.get("closure_role") in ("FULL_TARGET", "COUNTEREXAMPLE") and not _m_php:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"{artifact.get('closure_role')} CNF closure requires exact CNF_SHA256:<hex> or structural PHP(n,k) pin (dimension-only pin rejected)"
                    else:
                        checks["formalization_instance_bound"] = True
                _m_ncls = re.search(r"\b(\d+)\s*-\s*clauses?\s+CNF\b|CNF_CLAUSES:\s*(\d+)", form_repr_1b, re.IGNORECASE)
                if _m_ncls and cnf_parse_err is None:
                    _ec = int(_m_ncls.group(1) or _m_ncls.group(2))
                    if len(_cls_vals) != _ec:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"CNF num_clauses={len(_cls_vals)} != Formalization pinned clauses={_ec}"
                    elif "CNF_SHA256:" not in form_repr_1b and len({frozenset(cl) for cl in _cls_vals}) < _ec:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = "Unpinned CNF contains duplicate clause-padding lines (use CNF_SHA256:<hex>)"
                    elif "CNF_SHA256:" not in form_repr_1b and any(any(-l in set(cl) for l in cl) for cl in _cls_vals):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = "Unpinned CNF contains tautological padding clauses (use CNF_SHA256:<hex>)"
                    elif "CNF_SHA256:" not in form_repr_1b and _has_trivial_padding_unsat(_cls_vals, parsed_nvars):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = "Unpinned dimension-only CNF uses trivial unit/2-var contradiction padding (pin exact instance with CNF_SHA256:<hex>)"
                    elif "CNF_SHA256:" not in form_repr_1b and artifact.get("closure_role") in ("FULL_TARGET", "COUNTEREXAMPLE") and not _m_php:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"{artifact.get('closure_role')} CNF closure requires exact CNF_SHA256:<hex> or structural PHP(n,k) pin (dimension-only pin rejected)"
                    else:
                        checks["formalization_instance_bound"] = True
                _m_pcnf = re.search(r"\bp\s+cnf\s+(\d+)\s+(\d+)\b", form_repr_1b, re.IGNORECASE)
                if _m_pcnf and cnf_parse_err is None:
                    _pv, _pc = int(_m_pcnf.group(1)), int(_m_pcnf.group(2))
                    _active_pcnf = {abs(lit) for cl in _cls_vals for lit in cl}
                    if (parsed_nvars, len(_cls_vals)) != (_pv, _pc):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"CNF header ({parsed_nvars}, {len(_cls_vals)}) != Formalization p cnf {_pv} {_pc}"
                    elif "CNF_SHA256:" not in form_repr_1b and (
                        len({frozenset(cl) for cl in _cls_vals}) < _pc
                        or any(any(-l in set(cl) for l in cl) for cl in _cls_vals)
                        or len(_active_pcnf) < _pv
                        or _has_trivial_padding_unsat(_cls_vals, parsed_nvars)
                    ):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = "Unpinned `p cnf V C` contains duplicate/tautological/trivial-padding clauses (use CNF_SHA256:<hex>)"
                    elif "CNF_SHA256:" not in form_repr_1b and artifact.get("closure_role") in ("FULL_TARGET", "COUNTEREXAMPLE") and not _m_php:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        checks["cnf_pin_mismatch"] = f"{artifact.get('closure_role')} CNF closure requires exact CNF_SHA256:<hex> or structural PHP(n,k) pin (dimension-only pin rejected)"
                    else:
                        checks["formalization_instance_bound"] = True
                if cnf_parse_err is None and not checks.get("formalization_instance_bound"):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks.setdefault(
                        "cnf_pin_mismatch",
                        "Formalization.statement_representation does not bind CNF instance "
                        "(require CNF_SHA256:<hex>, PHP(n,k), <N>-var CNF / CNF_VARS:<N>, <M>-clause CNF / CNF_CLAUSES:<M>, or p cnf <V> <C>)",
                    )
                if pol == "UNSAT_VALIDITY" and re.search(r"\b(?:is\s+SAT|SATISFIABLE)\b", form_repr_1b, re.IGNORECASE) and not re.search(r"\bUNSAT", form_repr_1b, re.IGNORECASE):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks["polarity_mismatch"] = "UNSAT_VALIDITY contradicts SATISFIABLE Formalization"
                if pol == "SAT_EXISTENCE" and re.search(r"\bUNSAT(?:ISFIABLE)?\b", form_repr_1b, re.IGNORECASE):
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks["polarity_mismatch"] = "SAT_ASSIGNMENT_WITNESS contradicts UNSAT Formalization"

        if fmt == "LRAT":
            if pol != "UNSAT_VALIDITY":
                err_codes.append(ERR_TARGET_MISMATCH)
                err_codes.append(ERR_UNCHECKED_SOLVER_VERDICT)
            if cnf_parse_err is not None or not parsed_clauses:
                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                checks["lrat_message"] = cnf_parse_err or "Empty CNF (0 clauses) rejected fail-closed"
            else:
                lrat_bin = find_pinned_tool_binary("lrat-check")
                if lrat_bin is None:
                    err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                    checks["lrat_message"] = "Compiled C `lrat-check` binary missing under .tools/lrat-check"
                else:
                    engine_bin_sha = sha256_file(lrat_bin)
                    sbx_c = run_sandboxed([str(lrat_bin), str(inst_path), str(cert_path)], cwd=staged, config=cfg)
                    sbx_last = sbx_c
                    if sbx_c.escape_violations_detected:
                        err_codes.append(ERR_SANDBOX_VIOLATION)
                    elif not _is_lrat_stdout_verified(sbx_c.exit_code, sbx_c.stdout, expected_clauses=len(parsed_clauses)):
                        err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                        checks["lrat_message"] = (sbx_c.stdout + "\n" + sbx_c.stderr).strip()[-300:]
                    else:
                        steps_n = sum(1 for ln in cert_path.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.strip().startswith("c"))
                        checks["lrat_ok"] = True
                        checks["lrat_binary"] = str(lrat_bin.name)
                        checks["lrat_binary_sha256"] = engine_bin_sha
                        checks["lrat_steps"] = steps_n
                        checks["lrat_message"] = "Compiled C lrat-check VERIFIED (RUP+RAT)"
                        z3_bin = find_tool_binary("z3")
                        if z3_bin and len(parsed_clauses) <= 250:
                            z3_sbx = run_sandboxed([str(z3_bin), "-dimacs", str(inst_path)], cwd=staged, config=cfg)
                            z3_out = z3_sbx.stdout.strip()
                            checks["z3_corroboration"] = z3_out or ("timeout" if z3_sbx.timed_out else "unknown")
                            z3_lines = {ln.strip() for ln in z3_out.splitlines() if ln.strip()}
                            if "sat" in z3_lines or "s SATISFIABLE" in z3_lines:
                                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
        elif fmt == "DRAT":
            if pol != "UNSAT_VALIDITY":
                err_codes.append(ERR_TARGET_MISMATCH)
                err_codes.append(ERR_UNCHECKED_SOLVER_VERDICT)
            drat_bin = find_pinned_tool_binary("drat-trim")
            if cnf_parse_err is not None or not parsed_clauses:
                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                checks["drat_message"] = cnf_parse_err or "Empty CNF (0 clauses) rejected fail-closed"
            elif drat_bin is None:
                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                checks["drat_message"] = "DRAT verifier binary (`drat-trim`) not installed; submit LRAT certificate"
            else:
                engine_bin_sha = sha256_file(drat_bin)
                sbx_c = run_sandboxed([str(drat_bin), str(inst_path), str(cert_path)], cwd=staged, config=cfg)
                sbx_last = sbx_c
                if sbx_c.escape_violations_detected:
                    err_codes.append(ERR_SANDBOX_VIOLATION)
                elif not _is_drat_stdout_verified(sbx_c.exit_code, sbx_c.stdout):
                    err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                    checks["drat_message"] = (sbx_c.stdout + "\n" + sbx_c.stderr).strip()[-300:]
                else:
                    checks["drat_ok"] = True
                    checks["drat_binary"] = str(drat_bin.name)
                    checks["drat_binary_sha256"] = engine_bin_sha
                    z3_bin = find_tool_binary("z3")
                    if z3_bin and len(parsed_clauses) <= 250:
                        z3_sbx = run_sandboxed([str(z3_bin), "-dimacs", str(inst_path)], cwd=staged, config=cfg)
                        z3_out = z3_sbx.stdout.strip()
                        checks["z3_corroboration"] = z3_out or ("timeout" if z3_sbx.timed_out else "unknown")
                        z3_lines = {ln.strip() for ln in z3_out.splitlines() if ln.strip()}
                        if "sat" in z3_lines or "s SATISFIABLE" in z3_lines:
                            err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
        elif fmt == "SAT_ASSIGNMENT_WITNESS":
            # V7-A SAT witness can ONLY certify `SAT_EXISTENCE` (NEVER `UNSAT_VALIDITY`!)
            if pol != "SAT_EXISTENCE":
                err_codes.append(ERR_TARGET_MISMATCH)
                checks["polarity_mismatch"] = f"SAT_ASSIGNMENT_WITNESS requires claim_polarity=='SAT_EXISTENCE' (got {pol!r})"
            if cnf_parse_err is not None or not parsed_clauses:
                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                checks["sat_witness_message"] = cnf_parse_err or "Empty CNF (0 clauses) rejected fail-closed"
            else:
                sbx_c, out = _run_internal_sandboxed(
                    "_sbx_verify_sat",
                    {"cnf": inst_text, "assignment": cert_path.read_text(encoding="utf-8")},
                    cwd=staged, cfg=cfg,
                )
                sbx_last = sbx_c
                if not out or not out.get("ok"):
                    err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                    checks["sat_witness_message"] = (out or {}).get("message", sbx_c.stderr[-300:])
                else:
                    checks["sat_witness_ok"] = True
        elif fmt == "EXACT_SOS_LDLT_CERT":
            # V7-SOS certificate requires
            # `EXACT_ALGEBRAIC_IDENTITY` (or `RIGOROUS_INTERVAL_BOUND`), mechanical Formalization AST binding,
            # AND cannot launder unbounded open conjectures or universal number-theoretic claims without a 1A bridge!
            if pol not in ("EXACT_ALGEBRAIC_IDENTITY", "RIGOROUS_INTERVAL_BOUND"):
                err_codes.append(ERR_TARGET_MISMATCH)
                checks["polarity_mismatch"] = f"EXACT_SOS_LDLT_CERT incompatible with claim_polarity={pol!r}"
            checks["verified_instance_sha256"] = sha256_text(inst_text.strip())
            from plumb_engine.models import has_unbridged_non_polynomial_universal_claim
            if artifact["closure_role"] in ("FULL_TARGET", "COUNTEREXAMPLE") and not (dspec.get("bridge_artifact_id") and dspec.get("bridge_artifact_id") in set(verified_bridge_ids or ())):
                qf_text = str((question or {}).get("verbatim_text") or "") + " " + str((formalization or {}).get("statement_representation") or "")
                if has_unbridged_non_polynomial_universal_claim(qf_text):
                    err_codes.append(ERR_FINITE_TO_UNIVERSAL_LAUNDERING)
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks["named_conjecture_laundering"] = "Unbridged MATH_CS_1B EXACT_SOS_LDLT_CERT cannot close unbounded open conjecture or universal number-theoretic claim without verified MATH_CS_1A bridge"
            try:
                cert_json = json.loads(cert_path.read_text(encoding="utf-8"))
                if not isinstance(cert_json, dict):
                    raise ValueError("SOS certificate JSON must be an object")
            except (json.JSONDecodeError, UnicodeDecodeError, ValueError, TypeError, OSError) as exc:
                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                checks["sos_message"] = f"Malformed SOS certificate JSON: {exc}"
            else:
                sbx_c, out = _run_internal_sandboxed(
                    "_sbx_verify_sos",
                    {
                        "cert": cert_json,
                        "instance_poly": inst_text,
                        "require_formalization_binding": True,
                        "formalization_stmt": (formalization or {}).get("statement_representation"),
                        "formalization_sha": (formalization or {}).get("statement_canonical_sha256"),
                    },
                    cwd=staged, cfg=cfg,
                )
                sbx_last = sbx_c
                if sbx_c.escape_violations_detected:
                    err_codes.append(ERR_SANDBOX_VIOLATION)
                elif not out or not out.get("ok"):
                    det = (out or {}).get("details", {})
                    err_codes.append(det.get("error_code", ERR_INVALID_PROOF_CERTIFICATE))
                    checks["sos_message"] = (out or {}).get("message", sbx_c.stderr[-300:])
                    checks["formalization_instance_bound"] = bool(det.get("formalization_instance_bound", False))
                else:
                    checks["sos_ok"] = True
                    checks["sos_message"] = out["message"]
                    checks["sos_details"] = out["details"]
                    checks["formalization_instance_bound"] = bool(out["details"].get("formalization_instance_bound", False))
        elif fmt == "CAS_EXACT_WITNESS":
            if pol not in ("EXACT_ALGEBRAIC_IDENTITY", "RIGOROUS_INTERVAL_BOUND"):
                err_codes.append(ERR_TARGET_MISMATCH)
                checks["polarity_mismatch"] = f"CAS_EXACT_WITNESS incompatible with claim_polarity={pol!r}"
            checks["verified_instance_sha256"] = sha256_text(inst_text.strip())
            from plumb_engine.models import has_unbridged_non_polynomial_universal_claim
            if artifact["closure_role"] in ("FULL_TARGET", "COUNTEREXAMPLE") and not (dspec.get("bridge_artifact_id") and dspec.get("bridge_artifact_id") in set(verified_bridge_ids or ())):
                qf_text = str((question or {}).get("verbatim_text") or "") + " " + str((formalization or {}).get("statement_representation") or "")
                if has_unbridged_non_polynomial_universal_claim(qf_text):
                    err_codes.append(ERR_FINITE_TO_UNIVERSAL_LAUNDERING)
                    err_codes.append(ERR_TARGET_MISMATCH)
                    checks["named_conjecture_laundering"] = "Unbridged MATH_CS_1B CAS_EXACT_WITNESS cannot close unbounded open conjecture or universal number-theoretic claim without verified MATH_CS_1A bridge"
            try:
                cert_json = json.loads(cert_path.read_text(encoding="utf-8"))
                if not isinstance(cert_json, dict):
                    raise ValueError("CAS witness JSON must be an object")
            except (json.JSONDecodeError, UnicodeDecodeError, ValueError, TypeError, OSError) as exc:
                err_codes.append(ERR_INVALID_PROOF_CERTIFICATE)
                checks["cas_message"] = f"Malformed CAS witness JSON: {exc}"
            else:
                sbx_c, out = _run_internal_sandboxed(
                    "_sbx_verify_cas_identity",
                    {
                        "cert": cert_json,
                        "instance_text": inst_text,
                        "require_formalization_binding": True,
                        "formalization_stmt": (formalization or {}).get("statement_representation"),
                        "formalization_sha": (formalization or {}).get("statement_canonical_sha256"),
                    },
                    cwd=staged, cfg=cfg,
                )
                sbx_last = sbx_c
                if sbx_c.escape_violations_detected:
                    err_codes.append(ERR_SANDBOX_VIOLATION)
                elif not out or not out.get("ok"):
                    err_codes.append((out or {}).get("error_code", ERR_UNSOUND_CAS_SIMPLIFICATION))
                    checks["cas_message"] = (out or {}).get("message", sbx_c.stderr[-300:])
                    checks["formalization_instance_bound"] = bool((out or {}).get("formalization_instance_bound", False))
                else:
                    checks["cas_ok"] = True
                    checks["cas_message"] = out["message"]
                    checks["formalization_instance_bound"] = bool(out.get("formalization_instance_bound", False))
        else:
            err_codes.append(ERR_UNCHECKED_SOLVER_VERDICT)

        err_codes = unique_error_codes(err_codes)
        status = "SANDBOX_VIOLATION" if ERR_SANDBOX_VIOLATION in err_codes else ("REJECTED" if err_codes else "VERIFIED")
        ceiling = "REJECTED" if err_codes else "EXACTLY_CERTIFIED_ON_DOMAIN"

        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine=engine_name, engine_version="2.1.0",
            engine_binary_sha256=engine_bin_sha, sandbox_result=sbx_last,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes, machine_checks=checks,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)


# ===========================================================================
# 3. Physics Rational SI Dimensional, Angle, Tensor & Natural-Unit Verifier
# ===========================================================================

SI_BASES = ("L", "M", "T", "I", "Theta", "N", "J")
DimVec = Tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]
ZERO_DIM: DimVec = tuple(Fraction(0) for _ in SI_BASES)  # type: ignore

# Exact rational angle dimension vector: (rad_exponent, sr_exponent).
# Eliminates string-tag collapse bugs like `RAD * RAD -> RAD`!
AngleVec = Tuple[Fraction, Fraction]
ZERO_ANG: AngleVec = (Fraction(0), Fraction(0))
