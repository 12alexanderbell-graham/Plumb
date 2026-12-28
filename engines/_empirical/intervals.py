"""Certified outward-rounded interval arithmetic verifier (`arb-interval-verifier`).

Runs the C `flint.arb` library (`python-flint`) inside an isolated container or macOS Seatbelt
sandbox to check rigorous numerical enclosures and bind the exact compiled C library hash
into the signed execution receipt.
"""
from __future__ import annotations

from fractions import Fraction
from .common import *  # noqa: F401,F403
from .common import (
    _VALID_ELEMENTS, _cf_eiv, _dc_replace, _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed, _run_scripts_batch, _run_untrusted_python,
    _semantic_python_ast_sha256, _wasserstein_1d, _is_strict_int,
)

_OCI_ARB_SCRIPT = r'''
import ast, hashlib, json, sys
from pathlib import Path
import flint
import flint.types.arb as _arb_mod
from flint import arb, fmpq, ctx

_ARB_BINARY_SHA256 = hashlib.sha256(Path(_arb_mod.__file__).resolve().read_bytes()).hexdigest()

def _is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)

def _str_scalar_to_arb(tok):
    t = tok.strip()
    if not t:
        raise ValueError("ERR_INDETERMINATE_ENCLOSURE: empty interval token")
    if "/" in t and "+/-" not in t and "[" not in t and "]" not in t:
        parts = t.split("/", 1)
        try:
            num_i = int(parts[0].strip())
            den_i = int(parts[1].strip())
        except ValueError:
            raise ValueError(f"ERR_FLOAT_AS_EXACT: invalid rational string {tok!r}")
        if den_i == 0:
            raise ValueError("ERR_INDETERMINATE_ENCLOSURE: division by zero in rational string")
        if den_i < 0:
            num_i, den_i = -num_i, -den_i
        return arb(fmpq(num_i, den_i))
    return arb(t)

def _parse_ball(spec):
    if isinstance(spec, bool) or isinstance(spec, float):
        raise ValueError("ERR_FLOAT_AS_EXACT: binary float/bool cannot be coerced to exact Arb ball")
    if _is_int(spec):
        return arb(spec)
    if isinstance(spec, str):
        s = spec.strip()
        if not s:
            raise ValueError("ERR_INDETERMINATE_ENCLOSURE: empty interval string")
        inner = s[1:-1].strip() if (s.startswith("[") and s.endswith("]")) else s
        if "+/-" in inner:
            c_part, r_part = inner.split("+/-", 1)
            c_b = _str_scalar_to_arb(c_part)
            r_b = _str_scalar_to_arb(r_part)
            if not (c_b.is_finite() and r_b.is_finite()) or bool(r_b < 0):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: invalid or negative-radius ball string")
            b = arb.union(c_b - r_b, c_b + r_b)
        else:
            b = _str_scalar_to_arb(inner)
        if not b.is_finite():
            raise ValueError("ERR_INDETERMINATE_ENCLOSURE: non-finite string interval")
        return b
    if isinstance(spec, dict):
        if "num" in spec and "den" in spec:
            if not (_is_int(spec["num"]) and _is_int(spec["den"])):
                raise ValueError("ERR_FLOAT_AS_EXACT: rational num/den must be exact integers")
            num_d, den_d = int(spec["num"]), int(spec["den"])
            if den_d == 0:
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: rational denominator cannot be zero")
            if den_d < 0:
                num_d, den_d = -num_d, -den_d
            return arb(fmpq(num_d, den_d))
        if "lo" in spec and "hi" in spec:
            lo = _parse_ball(spec["lo"])
            hi = _parse_ball(spec["hi"])
            if bool(lo > hi):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: inverted interval lo > hi")
            return arb.union(lo, hi)
    raise ValueError(f"Unsupported exact interval specification: {spec!r}")

def _eval_arb(node, env):
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool) or isinstance(node.value, float):
            raise ValueError("ERR_FLOAT_AS_EXACT: binary float/bool literal in Arb expression")
        if _is_int(node.value):
            return arb(node.value)
        raise ValueError(f"Unsupported constant {node.value!r}")
    if isinstance(node, ast.Name):
        if node.id == "pi":
            return arb.pi()
        if node.id == "e":
            return arb(1).exp()
        if node.id in env:
            return env[node.id]
        raise ValueError(f"Unknown interval variable {node.id!r}")
    if isinstance(node, ast.UnaryOp):
        v = _eval_arb(node.operand, env)
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return v
        raise ValueError("Unsupported unary op")
    if isinstance(node, ast.BinOp):
        l = _eval_arb(node.left, env)
        r = _eval_arb(node.right, env)
        if isinstance(node.op, ast.Add):
            res = l + r
        elif isinstance(node.op, ast.Sub):
            res = l - r
        elif isinstance(node.op, ast.Mult):
            res = l * r
        elif isinstance(node.op, ast.Div):
            if 0 in r:
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: division by Arb ball containing 0")
            res = l / r
        elif isinstance(node.op, ast.Pow):
            if not (r.is_finite() and bool(r <= 1000) and bool(r >= -1000)):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: exponent magnitude exceeds safe bound 1000")
            res = l ** r
        else:
            raise ValueError("Unsupported binary op")
        if not res.is_finite():
            raise ValueError("ERR_INDETERMINATE_ENCLOSURE: non-finite Arb result")
        return res
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        fn = node.func.id
        args = [_eval_arb(a, env) for a in node.args]
        if len(args) != 1:
            raise ValueError(f"Interval function `{fn}` takes 1 argument")
        a0 = args[0]
        if fn == "sqrt":
            if not bool(a0 >= 0):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: sqrt argument ball not provably >= 0")
            res = a0.sqrt()
        elif fn == "log":
            if not bool(a0 > 0):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: log argument ball not provably > 0")
            res = a0.log()
        elif fn == "log10":
            if not bool(a0 > 0):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: log10 argument ball not provably > 0")
            res = a0.log() / arb(10).log()
        elif fn == "log2":
            if not bool(a0 > 0):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: log2 argument ball not provably > 0")
            res = a0.log() / arb(2).log()
        elif fn == "exp":
            res = a0.exp()
        elif fn == "sin":
            res = a0.sin()
        elif fn == "cos":
            res = a0.cos()
        elif fn == "tan":
            res = a0.tan()
        elif fn == "asin":
            if not (bool(a0 >= -1) and bool(a0 <= 1)):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: asin argument ball not provably in [-1, 1]")
            res = a0.asin()
        elif fn == "acos":
            if not (bool(a0 >= -1) and bool(a0 <= 1)):
                raise ValueError("ERR_INDETERMINATE_ENCLOSURE: acos argument ball not provably in [-1, 1]")
            res = a0.acos()
        elif fn == "atan":
            res = a0.atan()
        elif fn == "sinh":
            res = a0.sinh()
        elif fn == "cosh":
            res = a0.cosh()
        elif fn == "tanh":
            res = a0.tanh()
        elif fn == "abs":
            res = abs(a0)
        elif fn == "cbrt":
            # Exact odd-root monotonicity over Arb balls (handles negative and zero-straddling balls,
            # whereas python-flint's `arb(-8).root(3)` returns NaN).
            if bool(a0 > 0):
                res = a0.root(3)
            elif bool(a0 < 0):
                res = -((-a0).root(3))
            elif bool(a0 == 0):
                res = arb(0)
            else:
                lo_b = arb(a0.lower())
                hi_b = arb(a0.upper())
                c_lo = -((-lo_b).root(3)) if bool(lo_b < 0) else (lo_b.root(3) if bool(lo_b > 0) else arb(0))
                c_hi = hi_b.root(3) if bool(hi_b > 0) else (-((-hi_b).root(3)) if bool(hi_b < 0) else arb(0))
                res = c_lo.union(c_hi)
        else:
            raise ValueError(f"Unsupported interval function {fn!r}")
        if not res.is_finite():
            raise ValueError("ERR_INDETERMINATE_ENCLOSURE: non-finite Arb transcendental result")
        return res
    raise ValueError(f"Unsupported AST node {type(node).__name__}")

payload = json.loads(sys.stdin.read())
cert = payload["cert"]
_raw_dps = cert.get("precision_dps")
dps = max(30, min(int(50 if _raw_dps is None else _raw_dps), 200))
ctx.dps = dps
err_codes = []
checks = {
    "arb_backend": "python-flint-C-Arb",
    "flint_version": str(getattr(flint, "__version__", "unknown")),
    "arb_binary_sha256": _ARB_BINARY_SHA256,
    "precision_dps": dps,
    "claims": [],
}
claims_list = cert.get("claims")
if not isinstance(claims_list, list) or len(claims_list) < 1:
    print(json.dumps({"error_codes": ["ERR_INDETERMINATE_ENCLOSURE"], "checks": {"error": "Interval certificate must declare >= 1 claim"}}))
    sys.exit(0)
try:
    _RESERVED_IV_CONSTS = {"pi", "e", "inf", "nan", "oo"}
    for _vk_chk in cert.get("variables", {}).keys():
        if str(_vk_chk).strip() in _RESERVED_IV_CONSTS:
            raise ValueError(f"ERR_INDETERMINATE_ENCLOSURE: reserved mathematical constant {_vk_chk!r} cannot be shadowed in variables")
    env = {k: _parse_ball(v) for k, v in cert.get("variables", {}).items()}
    for claim in claims_list:
        cid = claim["claim_id"]
        rel = claim["relation"]
        val = _eval_arb(ast.parse(claim["expression"], mode="eval").body, env)
        ok = False
        if rel == "GT_ZERO":
            ok = bool(val > 0)
        elif rel == "GE_ZERO":
            ok = bool(val >= 0)
        elif rel == "LT_ZERO":
            ok = bool(val < 0)
        elif rel == "LE_ZERO":
            ok = bool(val <= 0)
        elif rel == "IN_INTERVAL":
            t_lo = _parse_ball(claim["target_lo"])
            t_hi = _parse_ball(claim["target_hi"])
            # Rigorous Arb universal inequality: forall x in val, y in t_lo, z in t_hi: y <= x <= z
            ok = bool(val >= t_lo and val <= t_hi)
        if not ok:
            err_codes.append("ERR_INDETERMINATE_ENCLOSURE")
        checks["claims"].append({
            "claim_id": cid,
            "relation": rel,
            "arb_ball": str(val),
            "enclosure_lo": str(val.lower()),
            "enclosure_hi": str(val.upper()),
            "ok": ok,
        })
except Exception as exc:
    msg = str(exc)
    err_codes.append("ERR_FLOAT_AS_EXACT" if "ERR_FLOAT_AS_EXACT" in msg else "ERR_INDETERMINATE_ENCLOSURE")
    checks["error"] = msg
print(json.dumps({"error_codes": list(dict.fromkeys(err_codes)), "checks": checks}, sort_keys=True))
'''


def _flint_binary_sha256() -> str:
    try:
        import flint.types.arb as arb_mod  # type: ignore
        p = Path(arb_mod.__file__).resolve()
        if p.exists():
            return sha256_file(p)
    except Exception:
        pass
    return ENGINE_SHA


def _sbx_verify_interval(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Run real `flint.arb` evaluator (used in Seatbelt fallback when OCI is unavailable)."""
    ns: Dict[str, Any] = {}
    import io
    old_stdin, old_stdout = sys.stdin, sys.stdout
    buf_out = io.StringIO()
    sys.stdin = io.StringIO(json.dumps(payload))
    sys.stdout = buf_out
    try:
        try:
            exec(compile(_OCI_ARB_SCRIPT, "<flint_arb_verifier>", "exec"), ns)
        except SystemExit:
            pass
    finally:
        sys.stdin, sys.stdout = old_stdin, old_stdout
    lines = [ln for ln in buf_out.getvalue().splitlines() if ln.strip().startswith("{")]
    return json.loads(lines[-1])


def _canon_interval_exact_val(val: Any) -> Any:
    """Canonicalize an exact rational/integer/interval bound spec from JSON using `fractions.Fraction`,
    rejecting floats and booleans (used to bind `problem_instance_path` <-> `certificate_path` — Pass v8 C3!)."""
    if isinstance(val, bool) or isinstance(val, float) or val is None:
        raise ValueError(f"Non-exact bound value {val!r}")
    if isinstance(val, int):
        return ("exact", Fraction(val, 1))
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError("Empty bound string")
        inner = s[1:-1].strip() if (s.startswith("[") and s.endswith("]")) else s
        if "+/-" in inner:
            c_part, r_part = inner.split("+/-", 1)
            center_f = Fraction(c_part.strip())
            rad_f = Fraction(r_part.strip())
            if rad_f < 0:
                raise ValueError(f"Negative ball radius in {val!r}")
            return ("ball", center_f, rad_f)
        return ("exact", Fraction(inner))
    if isinstance(val, dict):
        if "num" in val and "den" in val:
            num, den = val["num"], val["den"]
            if isinstance(num, bool) or isinstance(den, bool) or not isinstance(num, int) or not isinstance(den, int) or den == 0:
                raise ValueError(f"Invalid rational dict {val!r}")
            return ("exact", Fraction(num, den))
        if "lo" in val and "hi" in val:
            return ("interval", _canon_interval_exact_val(val["lo"]), _canon_interval_exact_val(val["hi"]))
    raise ValueError(f"Unsupported exact bound specification {val!r}")


def _verify_interval_instance_matches_cert(inst_json: Any, cert_json: Any) -> Tuple[bool, str]:
    """Bind `MATH_CS_1B INTERVAL_ARB_CERT` `problem_instance_path` (`inst.json`) strictly against
    `certificate_path` (`cert.json`) on ALL variables and ALL claims (closes Pass v8 C3!)."""
    if not isinstance(inst_json, dict) or not isinstance(cert_json, dict):
        return False, "Both problem_instance_path and certificate_path must be JSON objects"
    inst_vars = inst_json.get("variables")
    cert_vars = cert_json.get("variables")
    if not isinstance(inst_vars, dict) or not inst_vars or not isinstance(cert_vars, dict):
        return False, "problem_instance_path must declare non-empty `variables` dict matching certificate_path"
    if set(inst_vars.keys()) != set(cert_vars.keys()):
        return False, f"Variable sets differ between instance {sorted(inst_vars.keys())} and certificate {sorted(cert_vars.keys())}"
    _reserved_iv_c = {"pi", "e", "inf", "nan", "oo"}
    for _rk in sorted(set(inst_vars.keys()) | set(cert_vars.keys())):
        if str(_rk).strip() in _reserved_iv_c:
            return False, f"Reserved mathematical constant {_rk!r} cannot be shadowed in interval variables"
    try:
        for k in inst_vars:
            if _canon_interval_exact_val(inst_vars[k]) != _canon_interval_exact_val(cert_vars[k]):
                return False, f"Variable {k!r} value in instance ({inst_vars[k]!r}) != certificate ({cert_vars[k]!r})"
    except ValueError as exc:
        return False, f"Invalid variable bound encoding: {exc}"

    inst_claims = inst_json.get("claims")
    cert_claims = cert_json.get("claims")
    if not isinstance(inst_claims, list) or not inst_claims or not isinstance(cert_claims, list):
        return False, "problem_instance_path must declare non-empty `claims` list matching certificate_path"
    if len(inst_claims) != len(cert_claims):
        return False, f"Claim count mismatch between instance ({len(inst_claims)}) and certificate ({len(cert_claims)})"
    for idx, (ic, cc) in enumerate(zip(inst_claims, cert_claims)):
        if not isinstance(ic, dict) or not isinstance(cc, dict):
            return False, f"Claim {idx} must be a JSON object in both instance and certificate"
        i_expr = re.sub(r"\s+", "", str(ic.get("expression") or ""))
        c_expr = re.sub(r"\s+", "", str(cc.get("expression") or ""))
        if not i_expr or i_expr != c_expr:
            return False, f"Claim {idx} expression mismatch: instance={ic.get('expression')!r} vs cert={cc.get('expression')!r}"
        i_rel = str(ic.get("relation") or "").strip()
        c_rel = str(cc.get("relation") or "").strip()
        if not i_rel or i_rel != c_rel:
            return False, f"Claim {idx} relation mismatch: instance={i_rel!r} vs cert={c_rel!r}"
        for bkey in ("target_lo", "target_hi", "target"):
            if (bkey in ic) != (bkey in cc):
                return False, f"Claim {idx} presence mismatch for {bkey!r}"
            if bkey in ic:
                try:
                    if _canon_interval_exact_val(ic[bkey]) != _canon_interval_exact_val(cc[bkey]):
                        return False, f"Claim {idx} {bkey} mismatch: instance={ic[bkey]!r} vs cert={cc[bkey]!r}"
                except ValueError as exc:
                    return False, f"Claim {idx} invalid {bkey}: {exc}"
    return True, "ok"


def verify_interval_enclosure(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    certificate_rel_path: str,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
    verified_bridge_ids: Sequence[str] = (),
    prefer_oci: bool = True,
) -> Dict[str, Any]:
    """Verify outward-rounded ball certificate with REAL C-library FLINT/Arb inside OCI or strict Seatbelt."""
    cfg = SandboxConfig(cpu_limit_sec=15, wall_timeout_sec=60, memory_limit_mb=512, prefer_oci=prefer_oci)
    arb_bin_sha = _flint_binary_sha256()
    # V5- + V6-Gate `arb-interval-verifier` strictly to MATH_CS_1B (`INTERVAL_ARB_CERT`)
    # and PHYSICS (`RIGOROUS_ENCLOSURE` / declared `enclosure_certificate_path`) AND bind `certificate_rel_path`
    # to the artifact's declared certificate path (closes decoy-certificate emission)!
    sub_env = artifact.get("sub_envelope")
    di_arb = artifact.get("domain_input") or {}
    if sub_env not in ("MATH_CS_1B", "PHYSICS"):
        sbx_cat = make_static_reject_sandbox_result(
            cfg,
            reason=f"arb-interval-verifier only valid for MATH_CS_1B/PHYSICS artifacts (got {sub_env!r})",
        )
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
            engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_cat,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[ERR_TARGET_MISMATCH],
            machine_checks={"phase": "envelope_gate", "sub_envelope": sub_env},
        )
    try:
        staged = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx_e = make_static_reject_sandbox_result(cfg, reason=exc.message)
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
            engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_e,
            status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    try:
        manifest_paths = {e["path"] for e in artifact["artifact_manifest"]["files"]}
        cert_p = (staged / certificate_rel_path).resolve()
        try:
            cert_p.relative_to(staged.resolve())
            inside_staged = True
        except ValueError:
            inside_staged = False
        if certificate_rel_path not in manifest_paths or not inside_staged or not cert_p.exists():
            sbx_m = make_static_reject_sandbox_result(cfg, reason=f"Certificate unmanifested or missing: {certificate_rel_path}")
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_m,
                status="REJECTED", epistemic_ceiling="REJECTED",
                error_codes=[ERR_HASH_MISMATCH if (certificate_rel_path not in manifest_paths or not inside_staged) else ERR_INDETERMINATE_ENCLOSURE],
                machine_checks={"error": f"Certificate path unmanifested or outside staged sandbox: {certificate_rel_path}"},
            )

        # V6- + V7-Bind `certificate_rel_path` & mode/format/polarity strictly to artifact's declared spec!
        bind_err: Optional[str] = None
        pre_err_codes: List[str] = []
        extra_checks: Dict[str, Any] = {}
        if sub_env == "MATH_CS_1B":
            fmt_1b = di_arb.get("certificate_format")
            pol_1b = di_arb.get("claim_polarity")
            decl_p = di_arb.get("certificate_path")
            if fmt_1b != "INTERVAL_ARB_CERT":
                bind_err = f"MATH_CS_1B artifact requires certificate_format=='INTERVAL_ARB_CERT' for arb-interval-verifier (got {fmt_1b!r})"
            elif decl_p != certificate_rel_path:
                bind_err = f"certificate_rel_path={certificate_rel_path!r} does not match declared domain_input.certificate_path={decl_p!r}"
            elif pol_1b != "RIGOROUS_INTERVAL_BOUND":
                bind_err = f"MATH_CS_1B INTERVAL_ARB_CERT requires claim_polarity=='RIGOROUS_INTERVAL_BOUND' (got {pol_1b!r})"
        elif sub_env == "PHYSICS":
            nspec_arb = di_arb.get("numerical_spec") or {}
            nmode_arb = nspec_arb.get("mode")
            decl_p = nspec_arb.get("enclosure_certificate_path")
            if nmode_arb not in ("RIGOROUS_ENCLOSURE", "CONVERGENT_FLOATING_POINT"):
                bind_err = f"PHYSICS artifact numerical_spec.mode={nmode_arb!r} does not declare a rigorous or supplementary interval enclosure"
            elif not isinstance(decl_p, str) or not decl_p.strip() or decl_p != certificate_rel_path:
                bind_err = f"certificate_rel_path={certificate_rel_path!r} does not match declared numerical_spec.enclosure_certificate_path={decl_p!r}"
        if bind_err is not None:
            sbx_bind = make_static_reject_sandbox_result(cfg, reason=bind_err)
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_bind,
                status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[ERR_TARGET_MISMATCH],
                machine_checks={"phase": "certificate_binding_gate", "certificate_path": certificate_rel_path, "error": bind_err},
            )

        # Parse certificate JSON early so static MATH_CS_1B binding/bridge gates fail closed
        # BEFORE executing untrusted encoder scripts or spawning FLINT/Arb subprocesses!
        try:
            cert_json = json.loads(cert_p.read_text(encoding="utf-8"))
            if not isinstance(cert_json, dict):
                raise ValueError("Interval enclosure certificate must be a JSON object")
        except (json.JSONDecodeError, UnicodeDecodeError, ValueError, TypeError, OSError) as exc:
            sbx_bad = make_static_reject_sandbox_result(cfg, reason=f"Malformed interval certificate JSON: {exc}")
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_bad,
                status="REJECTED", epistemic_ceiling="REJECTED",
                error_codes=[ERR_INDETERMINATE_ENCLOSURE],
                machine_checks={"error": f"Malformed interval certificate JSON: {exc}"},
            )

        # Reject vacuous pure-constant rational claims (`{"expression": "1", "relation": "GT_ZERO"}`)
        # that contain zero variable symbols and zero transcendental constants/functions!
        _cert_claims_list = [cl for cl in (cert_json.get("claims") or []) if isinstance(cl, dict)]
        for _cl_chk in _cert_claims_list:
            _ex_s = str(_cl_chk.get("expression") or "").strip()
            if _ex_s:
                try:
                    _ex_t = ast.parse(_ex_s, mode="eval")
                    _has_sym_or_fn = any(isinstance(_nd, (ast.Name, ast.Call)) for _nd in ast.walk(_ex_t))
                except SyntaxError:
                    _has_sym_or_fn = True  # handled by sandbox AST validator with ERR_INDETERMINATE_ENCLOSURE
                if not _has_sym_or_fn:
                    pre_err_codes.append(ERR_TARGET_MISMATCH)
                    extra_checks["error"] = f"Vacuous constant-literal interval claim `{_ex_s}` rejected"
                    break

        def _iv_spec_to_bounds(val: Any) -> Optional[Tuple[Fraction, Fraction]]:
            if isinstance(val, int) and not isinstance(val, bool):
                vf = Fraction(val)
                return (vf, vf)
            if isinstance(val, float) and not isinstance(val, bool):
                if not math.isfinite(val):
                    return None
                vf = Fraction(str(val))
                return (vf, vf)
            if isinstance(val, dict):
                if "num" in val and "den" in val and int(val["den"]) != 0:
                    vf = Fraction(int(val["num"]), int(val["den"]))
                    return (vf, vf)
                if "lo" in val and "hi" in val:
                    blo = _iv_spec_to_bounds(val["lo"])
                    bhi = _iv_spec_to_bounds(val["hi"])
                    if blo is not None and bhi is not None:
                        return (min(blo[0], bhi[0]), max(blo[1], bhi[1]))
                    return None
                if "mid" in val:
                    bm = _iv_spec_to_bounds(val["mid"])
                    br = _iv_spec_to_bounds(val.get("rad", 0))
                    if bm is not None and br is not None:
                        rad_abs = max(abs(br[0]), abs(br[1]))
                        return (bm[0] - rad_abs, bm[1] + rad_abs)
                    return None
                return None
            if isinstance(val, str):
                s_iv = val.strip()
                if s_iv.startswith("[") and s_iv.endswith("]") and "+/-" in s_iv:
                    s_iv = s_iv[1:-1].strip()
                if "+/-" in s_iv:
                    m_part, r_part = s_iv.split("+/-", 1)
                    bm = _iv_spec_to_bounds(m_part.strip())
                    br = _iv_spec_to_bounds(r_part.strip())
                    if bm is not None and br is not None:
                        rad_abs = max(abs(br[0]), abs(br[1]))
                        return (bm[0] - rad_abs, bm[1] + rad_abs)
                    return None
                if "," in s_iv and s_iv.startswith("[") and s_iv.endswith("]"):
                    lo_s, hi_s = s_iv[1:-1].split(",", 1)
                    blo = _iv_spec_to_bounds(lo_s.strip())
                    bhi = _iv_spec_to_bounds(hi_s.strip())
                    if blo is not None and bhi is not None:
                        return (min(blo[0], bhi[0]), max(blo[1], bhi[1]))
                    return None
                try:
                    vf = Fraction(s_iv)
                    return (vf, vf)
                except Exception:
                    return None
            return None

        def _iv_rat_to_frac(val: Any) -> Optional[Fraction]:
            b_iv = _iv_spec_to_bounds(val)
            if b_iv is None:
                return None
            return (b_iv[0] + b_iv[1]) / 2

        def _iv_lo_frac(val: Any) -> Optional[Fraction]:
            b_iv = _iv_spec_to_bounds(val)
            return b_iv[0] if b_iv is not None else None

        def _iv_hi_frac(val: Any) -> Optional[Fraction]:
            b_iv = _iv_spec_to_bounds(val)
            return b_iv[1] if b_iv is not None else None

        # Bind Formalization expression, inequality polarity (`< 0`, `<= 0`, `> 0`, `>= 0`, `in [lo, hi]`),
        # interval bounds, and domain box (`INTERVAL_BOX:`) + canonical SHA-256!
        if isinstance(formalization, dict):
            _stmt_raw = str(formalization.get("statement_representation") or "").strip()
            _fsha_raw = formalization.get("statement_canonical_sha256")
            if _stmt_raw and _fsha_raw is not None:
                _canon_iv = _stmt_raw[len("PP_ALL:"):].strip() if _stmt_raw.startswith("PP_ALL:") else _stmt_raw
                _exp_iv_sha = sha256_text(_canon_iv)
                if str(_fsha_raw).strip() != _exp_iv_sha:
                    sbx_sha = make_static_reject_sandbox_result(cfg, reason="Formalization statement_canonical_sha256 mismatch")
                    return emit_signed_receipt(
                        keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                        engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_sha,
                        status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[ERR_TARGET_MISMATCH],
                        machine_checks={**extra_checks, "error": "Formalization statement_canonical_sha256 mismatch"},
                    )
            # Parse ONLY the cryptographically hashed `statement_representation` (NEVER unhashed `notes`!)
            # so an attacker cannot sneak `INTERVAL_EXPR:` into unhashed `notes` to skip domain-box/quantifier checks.
            _f_txt = _stmt_raw or "\n".join(
                str(formalization.get(k) or "")
                for k in ("formal_statement", "statement", "target_statement", "lean_statement")
            )
            _pin_fail_reason: Optional[str] = None

            def _iv_rat_to_frac_ws(raw_s: str) -> Optional[Fraction]:
                return _iv_rat_to_frac(re.sub(r"\s+", "", str(raw_s or "")))

            _m_iv_rel_dir = re.search(r"(?i)INTERVAL_RELATION\s*:\s*(GT_ZERO|GE_ZERO|LT_ZERO|LE_ZERO|IN_INTERVAL)\b", _f_txt)
            _pinned_rel: Optional[str] = _m_iv_rel_dir.group(1).upper() if _m_iv_rel_dir else None
            _pinned_bounds: Optional[Tuple[Fraction, Fraction]] = None
            _m_iv_bnds = re.search(r"(?i)INTERVAL_BOUNDS\s*:\s*\[\s*([^\],]+?)\s*,\s*([^\]]+?)\s*\]", _f_txt)
            if _m_iv_bnds:
                _blo = _iv_rat_to_frac_ws(_m_iv_bnds.group(1))
                _bhi = _iv_rat_to_frac_ws(_m_iv_bnds.group(2))
                if _blo is not None and _bhi is not None:
                    _pinned_bounds = (_blo, _bhi)

            # Check optional `INTERVAL_BOX: x in [a, b]` against `cert_json["variables"]`
            for _m_box in re.finditer(r"(?i)INTERVAL_BOX\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:in|=)\s*\[\s*([^\],]+?)\s*,\s*([^\]]+?)\s*\]", _f_txt):
                _bvar = _m_box.group(1)
                _box_lo = _iv_rat_to_frac_ws(_m_box.group(2))
                _box_hi = _iv_rat_to_frac_ws(_m_box.group(3))
                _vmap = cert_json.get("variables") or {}
                if _bvar not in _vmap:
                    _pin_fail_reason = f"Certificate variables missing Formalization pinned box variable `{_bvar}`"
                    break
                _vspec = _vmap[_bvar]
                _bpair = _iv_spec_to_bounds(_vspec)
                _clo = _bpair[0] if _bpair is not None else None
                _chi = _bpair[1] if _bpair is not None else None
                if _clo is None or _chi is None or _box_lo is None or _box_hi is None:
                    _pin_fail_reason = f"Unparseable box bounds for `{_bvar}`"
                    break
                # Certified box must cover the Formalization's required box `[box_lo, box_hi]` with ZERO slack!
                if _clo > _box_lo or _chi < _box_hi:
                    _pin_fail_reason = (
                        f"Certificate domain [{_clo}, {_chi}] for `{_bvar}` does not cover Formalization box [{_box_lo}, {_box_hi}]"
                    )
                    break

            _m_iv_expr = re.search(r"(?i)(?:INTERVAL_EXPR|INTERVAL_CLAIM|EXPECTED_CLAIM_EXPRESSION)\s*:\s*([^\n]+)", _f_txt)
            if _m_iv_expr and _pin_fail_reason is None:
                _raw_pin = _m_iv_expr.group(1).strip()
                # Extract trailing inequality / interval membership if written inline (e.g. `f(x) < 0` or `f(x) in [a, b]`)
                _m_in_inline = re.match(r"^(.*?)\s+in\s+\[\s*([^\],\s]+)\s*,\s*([^\]\s]+)\s*\]\s*$", _raw_pin, re.IGNORECASE)
                _m_cmp_inline = re.match(r"^(.*?)\s*(<=|>=|<|>|≤|≥)\s*0\s*$", _raw_pin)
                if _m_in_inline:
                    _raw_pin = _m_in_inline.group(1).strip()
                    _pinned_rel = _pinned_rel or "IN_INTERVAL"
                    _blo = _iv_rat_to_frac(_m_in_inline.group(2))
                    _bhi = _iv_rat_to_frac(_m_in_inline.group(3))
                    if _blo is not None and _bhi is not None and _pinned_bounds is None:
                        _pinned_bounds = (_blo, _bhi)
                elif _m_cmp_inline:
                    _raw_pin = _m_cmp_inline.group(1).strip()
                    _op = _m_cmp_inline.group(2)
                    _op_map = {">": "GT_ZERO", ">=": "GE_ZERO", "≥": "GE_ZERO", "<": "LT_ZERO", "<=": "LE_ZERO", "≤": "LE_ZERO"}
                    _pinned_rel = _pinned_rel or _op_map[_op]

                _pinned_expr = re.sub(r"\s+", "", _raw_pin.replace("^", "**"))
                extra_checks["formalization_interval_expr_pinned"] = _pinned_expr
                if _pinned_rel:
                    extra_checks["formalization_interval_relation_pinned"] = _pinned_rel
                _matched_claims = [
                    cl for cl in _cert_claims_list
                    if re.sub(r"\s+", "", str(cl.get("expression") or "").replace("^", "**")) == _pinned_expr
                ]
                if not _matched_claims:
                    _cert_exprs = [re.sub(r"\s+", "", str(cl.get("expression") or "")) for cl in _cert_claims_list]
                    _pin_fail_reason = f"Interval certificate claims {_cert_exprs!r} do not match Formalization pinned expression {_pinned_expr!r}"
                elif _pinned_rel is not None:
                    _compat: Dict[str, Set[str]] = {
                        "GT_ZERO": {"GT_ZERO"},
                        "GE_ZERO": {"GE_ZERO", "GT_ZERO"},
                        "LT_ZERO": {"LT_ZERO"},
                        "LE_ZERO": {"LE_ZERO", "LT_ZERO"},
                        "IN_INTERVAL": {"IN_INTERVAL"},
                    }
                    _rel_matches = [cl for cl in _matched_claims if str(cl.get("relation") or "") in _compat.get(_pinned_rel, {_pinned_rel})]
                    if not _rel_matches:
                        _got_rels = [cl.get("relation") for cl in _matched_claims]
                        _pin_fail_reason = (
                            f"Interval certificate relation {_got_rels!r} contradicts Formalization inequality polarity {_pinned_rel!r} for {_pinned_expr!r}"
                        )
                    elif _pinned_bounds is not None and _pinned_rel == "IN_INTERVAL":
                        _pb_lo, _pb_hi = _pinned_bounds
                        _bnd_ok = False
                        for _clm in _rel_matches:
                            _tlo = _iv_lo_frac(_clm.get("target_lo"))
                            _thi = _iv_hi_frac(_clm.get("target_hi"))
                            if _tlo is not None and _thi is not None and _tlo >= _pb_lo and _thi <= _pb_hi:
                                _bnd_ok = True
                                break
                        if not _bnd_ok:
                            _pin_fail_reason = f"Certificate IN_INTERVAL bounds are not enclosed within Formalization bounds [{_pb_lo}, {_pb_hi}]"

            # ALWAYS enforce quantified box coverage (INCLUDING multi-variable shared quantifiers like
            # `for all x in [0, 1] and y in [0, 1]` and `for all x, y in [0, 1]` AND `finite_bound_spec.bound_expression`!)
            # AND unbounded-quantifier rejection on `_stmt_raw`, even when `INTERVAL_EXPR:` is present!
            _qbox_item_pat = r"[A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*\s*(?:∈|\bin\b)\s*\[[^\]]+\]"
            _qbox_re = re.compile(
                rf"(?i)(?:∀|\bforall\b|\bfor\s+all\b)\s+({_qbox_item_pat}(?:\s*(?:,|\band\b|&|∧)\s*{_qbox_item_pat})*)"
            )
            _qbox_single_re = re.compile(
                r"(?i)([A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*)\s*(?:∈|\bin\b)\s*\[([^\]]+)\]"
            )
            if _pin_fail_reason is None and (_stmt_raw or isinstance(formalization, dict)):
                _vmap_q = cert_json.get("variables") or {}
                _qbox_binder_chunks: List[str] = [m_qb.group(1) for m_qb in _qbox_re.finditer(_stmt_raw)]
                _fbs_iv = (formalization.get("finite_bound_spec") or {}) if isinstance(formalization, dict) else {}
                if str(_fbs_iv.get("bound_kind") or "").upper() == "COMPACT_INTERVAL_BOX":
                    _be_iv = str(_fbs_iv.get("bound_expression") or "").strip()
                    if _be_iv:
                        _qbox_binder_chunks.append(_be_iv)
                for _qb_chunk in _qbox_binder_chunks:
                    for _m_sb in _qbox_single_re.finditer(_qb_chunk):
                        _qb_vars = [v.strip() for v in _m_sb.group(1).split(",") if v.strip()]
                        _qb_parts = _m_sb.group(2).split(",")
                        if len(_qb_parts) != 2:
                            _pin_fail_reason = f"Malformed quantified box [{_m_sb.group(2)}] for `{_m_sb.group(1)}`"
                            break
                        _qb_lo = _iv_rat_to_frac_ws(_qb_parts[0])
                        _qb_hi = _iv_rat_to_frac_ws(_qb_parts[1])
                        for _qb_var in _qb_vars:
                            if _qb_var not in _vmap_q:
                                _pin_fail_reason = f"Certificate variables missing quantified box variable `{_qb_var}`"
                                break
                            _qv_spec = _vmap_q[_qb_var]
                            _qbpair = _iv_spec_to_bounds(_qv_spec)
                            _qclo = _qbpair[0] if _qbpair is not None else None
                            _qchi = _qbpair[1] if _qbpair is not None else None
                            if _qclo is None or _qchi is None or _qb_lo is None or _qb_hi is None or _qb_lo > _qb_hi:
                                _pin_fail_reason = f"Unparseable quantified box bounds for `{_qb_var}`"
                                break
                            if _qclo > _qb_lo or _qchi < _qb_hi:
                                _pin_fail_reason = (
                                    f"Certificate domain [{_qclo}, {_qchi}] for `{_qb_var}` does not cover quantified box [{_qb_lo}, {_qb_hi}]"
                                )
                                break
                        if _pin_fail_reason is not None:
                            break
                    if _pin_fail_reason is not None:
                        break
                _dom_spec_iv = (artifact.get("domain_input") or {}).get("domain_spec") or {}
                _br_id_iv = str(_dom_spec_iv.get("bridge_artifact_id") or "").strip() if isinstance(_dom_spec_iv, dict) else ""
                _has_verified_bridge_iv = bool(_br_id_iv and verified_bridge_ids is not None and _br_id_iv in set(verified_bridge_ids))
                if _pin_fail_reason is None and _stmt_raw and not _has_verified_bridge_iv:
                    _stmt_no_qbox = _qbox_re.sub("", _stmt_raw)
                    if (
                        re.search(r"(?i)\b(?:for\s+all|forall)\b|∀", _stmt_no_qbox)
                        or re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\s*(?:∈|\\in|\bin\b)\s*(?:R|ℝ|N|ℕ|Z|ℤ|Q|ℚ|C|ℂ)(?![A-Za-z0-9_])", _stmt_no_qbox)
                    ):
                        _pin_fail_reason = (
                            "Unbounded universal quantifier in Formalization cannot be certified by a finite compact interval box"
                        )

            # Also check unprefixed mathematical interval / inequality statements in `statement_representation`
            _bound_by_nat = False
            if _pin_fail_reason is None and _stmt_raw and not _m_iv_expr:
                # Strip ONLY compact bracketed box quantifiers (single OR multi-variable `for all x in [a, b] and y in [c, d]`,
                # `for all x, y in [a, b]` already verified above by `_qbox_re`!).
                _body_stmt = _stmt_raw.strip()
                _qbox_lead_re = re.compile(
                    rf"(?i)^\s*(?:for\s+all|forall|∀)\s+{_qbox_item_pat}(?:\s*(?:,|\band\b|&|∧)\s*{_qbox_item_pat})*\s*[,.:;]?\s*"
                )
                _qbox_trail_re = re.compile(
                    rf"(?i)[,.;]?\s*(?:for\s+all|forall|∀)\s+{_qbox_item_pat}(?:\s*(?:,|\band\b|&|∧)\s*{_qbox_item_pat})*\s*\.?$"
                )
                for _ in range(6):
                    _prev_b = _body_stmt
                    _body_stmt = _qbox_lead_re.sub("", _body_stmt).strip()
                    _body_stmt = _qbox_trail_re.sub("", _body_stmt).strip()
                    if _body_stmt == _prev_b:
                        break
                _body_stmt = _body_stmt.rstrip(".").strip()
                if not _has_verified_bridge_iv and re.search(r"(?i)\b(?:for\s+all|forall)\b|∀", _body_stmt):
                    _pin_fail_reason = (
                        "Unbounded universal quantifier in Formalization cannot be certified by a finite compact interval box"
                    )
                def _safe_ast_to_sympy(expr_txt: str) -> Any:
                    """Strict zero-eval AST-to-SymPy parser (bans sympify/eval/dunder RCE completely)."""
                    import sympy as _sp_iv
                    if not expr_txt or len(expr_txt) > 512:
                        raise ValueError("Expression empty or too long")
                    tree_s = ast.parse(expr_txt, mode="eval")
                    if sum(1 for _ in ast.walk(tree_s)) > 256:
                        raise ValueError("Expression AST too large")
                    _fn_map = {
                        "exp": _sp_iv.exp,
                        "sin": _sp_iv.sin,
                        "cos": _sp_iv.cos,
                        "tan": _sp_iv.tan,
                        "log": _sp_iv.log,
                        "sqrt": _sp_iv.sqrt,
                        "abs": _sp_iv.Abs,
                    }
                    def _conv(nd: ast.AST) -> Any:
                        if isinstance(nd, ast.Expression):
                            return _conv(nd.body)
                        if isinstance(nd, ast.Constant):
                            if isinstance(nd.value, bool):
                                raise ValueError("Booleans forbidden")
                            if isinstance(nd.value, int):
                                return _sp_iv.Integer(nd.value)
                            if isinstance(nd.value, float) and math.isfinite(nd.value):
                                return _sp_iv.Rational(str(nd.value))
                            raise ValueError("Unsupported constant")
                        if isinstance(nd, ast.Name):
                            if nd.id.startswith("_"):
                                raise ValueError("Dunder/private identifier forbidden")
                            if nd.id == "pi":
                                return _sp_iv.pi
                            return _sp_iv.Symbol(nd.id, real=True)
                        if isinstance(nd, ast.UnaryOp):
                            op_v = _conv(nd.operand)
                            if isinstance(nd.op, ast.UAdd):
                                return op_v
                            if isinstance(nd.op, ast.USub):
                                return -op_v
                            raise ValueError("Unsupported unary op")
                        if isinstance(nd, ast.BinOp):
                            lv, rv = _conv(nd.left), _conv(nd.right)
                            if isinstance(nd.op, ast.Add):
                                return lv + rv
                            if isinstance(nd.op, ast.Sub):
                                return lv - rv
                            if isinstance(nd.op, ast.Mult):
                                return lv * rv
                            if isinstance(nd.op, ast.Div):
                                return lv / rv
                            if isinstance(nd.op, ast.Pow):
                                if isinstance(nd.right, ast.Constant) and isinstance(nd.right.value, int) and abs(nd.right.value) > 64:
                                    raise ValueError("Exponent magnitude > 64")
                                return lv ** rv
                            raise ValueError("Unsupported binary op")
                        if isinstance(nd, ast.Call):
                            if not isinstance(nd.func, ast.Name) or nd.func.id not in _fn_map or nd.keywords or len(nd.args) != 1:
                                raise ValueError("Unsupported function call")
                            return _fn_map[nd.func.id](_conv(nd.args[0]))
                        raise ValueError(f"Unsupported AST node {type(nd).__name__}")
                    return _conv(tree_s)

                _body_expr_stmt = re.sub(
                    r"^(?:(?:forall|for\s+all|∀)\s+[^,:]+[,:]\s*)+",
                    "",
                    _body_stmt,
                    flags=re.IGNORECASE,
                ).strip()
                _m_nat_in = re.match(
                    r"^(.+?)\s+(?:in|∈)\s*\[\s*([-+]?\d+(?:\.\d+)?(?:/\d+)?)\s*,\s*([-+]?\d+(?:\.\d+)?(?:/\d+)?)\s*\]$",
                    _body_expr_stmt,
                    re.IGNORECASE,
                )
                if _m_nat_in and _pin_fail_reason is None:
                    _bound_by_nat = True
                    _nat_in_lhs = re.sub(r"\s+", "", _m_nat_in.group(1).strip().replace("^", "**"))
                    _nlo = _iv_rat_to_frac(_m_nat_in.group(2))
                    _nhi = _iv_rat_to_frac(_m_nat_in.group(3))
                    if _nlo is not None and _nhi is not None:
                        _in_claims = [cl for cl in _cert_claims_list if cl.get("relation") == "IN_INTERVAL"]
                        if not _in_claims:
                            _pin_fail_reason = f"Formalization specifies interval enclosure [{_nlo}, {_nhi}] but certificate has no IN_INTERVAL claim"
                        else:
                            def _expr_matches_nat_lhs(ce_raw: str) -> bool:
                                _ce_n = re.sub(r"\s+", "", str(ce_raw or "").replace("^", "**"))
                                if _ce_n == _nat_in_lhs:
                                    return True
                                try:
                                    import sympy as _sp_iv
                                    _e1 = _safe_ast_to_sympy(_ce_n)
                                    _e2 = _safe_ast_to_sympy(_nat_in_lhs)
                                    return bool(_sp_iv.simplify(_e1 - _e2) == 0)
                                except Exception:
                                    return False

                            _lhs_in_claims = [cl for cl in _in_claims if _expr_matches_nat_lhs(str(cl.get("expression") or ""))]
                            if not _lhs_in_claims:
                                _pin_fail_reason = (
                                    f"Certificate IN_INTERVAL expressions do not match Formalization target LHS `{_m_nat_in.group(1).strip()}`"
                                )
                            else:
                                _any_enclosed = any(
                                    (_iv_lo_frac(cl.get("target_lo")) is not None)
                                    and (_iv_hi_frac(cl.get("target_hi")) is not None)
                                    and (_iv_lo_frac(cl.get("target_lo")) >= _nlo)  # type: ignore[operator]
                                    and (_iv_hi_frac(cl.get("target_hi")) <= _nhi)  # type: ignore[operator]
                                    for cl in _lhs_in_claims
                                )
                                if not _any_enclosed:
                                    _pin_fail_reason = f"Certificate IN_INTERVAL bounds exceed Formalization target interval [{_nlo}, {_nhi}]"
                _m_nat_cmp = re.match(r"^(.+?)\s*(<=|>=|<|>|≤|≥)\s*(.+)$", _body_stmt) if not _m_nat_in else None
                if _m_nat_cmp and _pin_fail_reason is None:
                    _bound_by_nat = True
                    _lhs_expr = re.sub(r"\s+", "", _m_nat_cmp.group(1).replace("^", "**"))
                    _rhs_raw_s = _m_nat_cmp.group(3).strip()
                    _rhs_expr = re.sub(r"\s+", "", _rhs_raw_s.replace("^", "**"))
                    _nat_op = {">": "GT_ZERO", ">=": "GE_ZERO", "≥": "GE_ZERO", "<": "LT_ZERO", "<=": "LE_ZERO", "≤": "LE_ZERO"}[_m_nat_cmp.group(2)]
                    _flip_op = {"GT_ZERO": "LT_ZERO", "GE_ZERO": "LE_ZERO", "LT_ZERO": "GT_ZERO", "LE_ZERO": "GE_ZERO"}[_nat_op]
                    _compat_map = {
                        "GT_ZERO": {"GT_ZERO"},
                        "GE_ZERO": {"GE_ZERO", "GT_ZERO"},
                        "LT_ZERO": {"LT_ZERO"},
                        "LE_ZERO": {"LE_ZERO", "LT_ZERO"},
                    }
                    # Parenthesized exact syntactic forms ONLY (never unparenthesized `-{lhs}` or `{lhs}-{rhs}` which flip signs!)
                    # PLUS exact zero-eval AST-to-SymPy algebraic equivalence `ce == lhs - rhs` or `ce == rhs - lhs`!
                    if _rhs_expr == "0":
                        _fwd_forms = {_lhs_expr, f"({_lhs_expr})"}
                        _rev_forms: Set[str] = {f"-({_lhs_expr})"}
                    else:
                        _fwd_forms = {f"({_lhs_expr})-({_rhs_expr})"}
                        _rev_forms = {f"({_rhs_expr})-({_lhs_expr})"}
                    _lhs_sym_cmp = None
                    _rhs_sym_cmp = None
                    try:
                        _lhs_sym_cmp = _safe_ast_to_sympy(_lhs_expr)
                        _rhs_sym_cmp = _safe_ast_to_sympy(_rhs_expr)
                    except Exception:
                        _lhs_sym_cmp = None
                        _rhs_sym_cmp = None
                    _matched_any_ineq = False
                    _expr_seen = False
                    for cl in _cert_claims_list:
                        _ce = re.sub(r"\s+", "", str(cl.get("expression") or "").replace("^", "**"))
                        _cr = str(cl.get("relation") or "")
                        _is_fwd = _ce in _fwd_forms
                        _is_rev = _ce in _rev_forms
                        _is_lhs_eq = (_ce == _lhs_expr)
                        if not (_is_fwd or _is_rev or _is_lhs_eq) and _lhs_sym_cmp is not None and _rhs_sym_cmp is not None:
                            try:
                                import sympy as _sp_cmp
                                _ce_sym = _safe_ast_to_sympy(_ce)
                                if _sp_cmp.simplify(_ce_sym - (_lhs_sym_cmp - _rhs_sym_cmp)) == 0:
                                    _is_fwd = True
                                elif _sp_cmp.simplify(_ce_sym - (_rhs_sym_cmp - _lhs_sym_cmp)) == 0:
                                    _is_rev = True
                                elif _cr == "IN_INTERVAL" and _sp_cmp.simplify(_ce_sym - _lhs_sym_cmp) == 0:
                                    _is_lhs_eq = True
                            except Exception:
                                pass
                        if _is_fwd:
                            _expr_seen = True
                            if _cr in _compat_map[_nat_op]:
                                _matched_any_ineq = True
                                break
                        elif _is_rev:
                            _expr_seen = True
                            if _cr in _compat_map[_flip_op]:
                                _matched_any_ineq = True
                                break
                        elif _is_lhs_eq and _cr == "IN_INTERVAL":
                            _rhs_num = _iv_rat_to_frac(_rhs_raw_s)
                            _tlo_c = _iv_lo_frac(cl.get("target_lo"))
                            _thi_c = _iv_hi_frac(cl.get("target_hi"))
                            if _rhs_num is not None and _tlo_c is not None and _thi_c is not None:
                                _expr_seen = True
                                if (
                                    (_nat_op == "GT_ZERO" and _tlo_c > _rhs_num)
                                    or (_nat_op == "GE_ZERO" and _tlo_c >= _rhs_num)
                                    or (_nat_op == "LT_ZERO" and _thi_c < _rhs_num)
                                    or (_nat_op == "LE_ZERO" and _thi_c <= _rhs_num)
                                ):
                                    _matched_any_ineq = True
                                    break
                    if not _expr_seen:
                        _pin_fail_reason = f"Certificate expressions do not match Formalization inequality `{_body_stmt}`"
                    elif not _matched_any_ineq:
                        _pin_fail_reason = f"Certificate relation contradicts Formalization inequality polarity `{_body_stmt}`"

                if _pin_fail_reason is None and not _bound_by_nat:
                    if sub_env == "MATH_CS_1B":
                        _br_id_iv = (di_arb.get("domain_spec") or {}).get("bridge_artifact_id")
                        _has_verified_1a_bridge = bool(_br_id_iv and _br_id_iv in set(verified_bridge_ids or ()))
                        if not _has_verified_1a_bridge:
                            _pin_fail_reason = (
                                f"MATH_CS_1B INTERVAL_ARB_CERT Formalization `{_stmt_raw}` does not bind an interval "
                                "enclosure (`... in [lo, hi]`) or inequality (`LHS op RHS`)"
                            )
                    elif sub_env == "PHYSICS" and _stmt_raw:
                        # Bind PHYSICS interval enclosure variables, claim IDs, & expressions to Formalization / Question / PhysicsDomainInput!
                        _iv_builtins = {"sin", "cos", "tan", "exp", "log", "sqrt", "pi", "e", "abs"}
                        _cert_syms: Set[str] = set((cert_json.get("variables") or {}).keys())
                        _cert_cids: Set[str] = set()
                        for _cl_p in _cert_claims_list:
                            _cert_syms.update(
                                re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(_cl_p.get("expression") or ""))
                            )
                            for _cid_tok in re.findall(r"[A-Za-z]{4,}", str(_cl_p.get("claim_id") or "")):
                                _cert_cids.add(_cid_tok.lower())
                        _cert_syms -= _iv_builtins
                        _decl_phys_syms: Set[str] = set()
                        for _q_p in (di_arb.get("quantities") or []):
                            if isinstance(_q_p, dict) and _q_p.get("symbol"):
                                _decl_phys_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(_q_p["symbol"])))
                        for _eq_p in (di_arb.get("equations") or []):
                            if isinstance(_eq_p, dict) and _eq_p.get("ast_or_expr"):
                                _decl_phys_syms.update(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", str(_eq_p["ast_or_expr"])))
                        _q_verb = str((question or {}).get("verbatim_text") or "")
                        _q_syms = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _q_verb)) - _iv_builtins
                        _stmt_syms = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", _stmt_raw)) - _iv_builtins
                        _PHYS_GENERIC_STOPWORDS = {
                            "unit", "units", "system", "base", "epistemic", "scope", "bound", "bounds",
                            "rigorous", "enclosure", "check", "claim", "value", "values", "result", "verify",
                            "exact", "proof", "true", "false", "none", "null", "mode", "regime", "physical",
                        }
                        _pr_obj = di_arb.get("physical_regime")
                        _pr_vals_str = (
                            " ".join(str(v) for v in _pr_obj.values() if isinstance(v, (str, int, float)))
                            if isinstance(_pr_obj, dict)
                            else ""
                        )
                        _target_vocab_syms = _decl_phys_syms | _stmt_syms | _q_syms
                        _target_vocab_words = {
                            w.lower()
                            for w in (_stmt_syms | _q_syms | set(re.findall(r"[A-Za-z]{4,}", _pr_vals_str)))
                            if len(w) >= 4 and w.lower() not in _PHYS_GENERIC_STOPWORDS
                        }
                        _cert_cids_clean = {w for w in _cert_cids if w not in _PHYS_GENERIC_STOPWORDS}
                        _has_sym_binding = bool(_cert_syms & _target_vocab_syms)
                        _has_cid_binding = bool(_cert_cids_clean & _target_vocab_words)
                        # Reject zero-variable constant decoys (`pi - 3 > 0`, `exp(1) - 2 > 0`, `e - 2 > 0`, `sin(1) > 0`)
                        # unless the claim expression actually appears in / binds to declared equations or formalization!
                        if not _cert_syms and not (cert_json.get("variables") or {}):
                            _stmt_low_p = (_stmt_raw + " " + _q_verb).lower()
                            _eq_low_p = " ".join(str(_eq.get("ast_or_expr") or "") for _eq in (di_arb.get("equations") or []) if isinstance(_eq, dict)).lower()
                            _const_expr_all = " ".join(str(_cl_p.get("expression") or "") for _cl_p in _cert_claims_list).lower()
                            _has_expr_const_match = any(
                                tok_c in (_stmt_low_p + " " + _eq_low_p)
                                for tok_c in re.findall(r"\b(?:pi|exp|sin|cos|tan|log|sqrt|e)\b", _const_expr_all)
                            )
                            if not _has_expr_const_match or not _has_cid_binding:
                                _pin_fail_reason = (
                                    f"PHYSICS interval certificate contains zero-variable constant claims unbound to Formalization `{_stmt_raw}`"
                                )
                        elif not _has_sym_binding:
                            _pin_fail_reason = (
                                f"PHYSICS interval certificate symbols {sorted(_cert_syms)} are unbound to Formalization `{_stmt_raw}` and declared physics quantities {sorted(_decl_phys_syms)}"
                            )

            if _pin_fail_reason is not None:
                pre_err_codes.append(ERR_TARGET_MISMATCH)
                extra_checks["error"] = _pin_fail_reason

        # For MATH_CS_1B INTERVAL_ARB_CERT, enforce static universal-bridge and
        # instance<->certificate binding first (fail-closed before running untrusted code),
        # then verify encoder provenance execution.
        inst_json_parsed: Any = None
        if sub_env == "MATH_CS_1B":
            from plumb_engine.models import is_universal_claim_text
            dspec_arb = di_arb.get("domain_spec") or {}
            extra_checks["claim_polarity"] = di_arb.get("claim_polarity")
            extra_checks["domain_kind"] = dspec_arb.get("kind")
            # Pass v11 INTERVAL_ARB_CERT is inherently a finite ball/box enclosure and can NEVER
            # bypass finite->universal bridge enforcement by declaring domain_spec.kind == "INFINITE_SYMBOLIC"!
            if dspec_arb.get("kind") != "FINITE_ENUMERABLE":
                pre_err_codes.append(ERR_FINITE_BRIDGE_GAP)
                pre_err_codes.append(ERR_FINITE_TO_UNIVERSAL_LAUNDERING)
                extra_checks["bridge_gap"] = (
                    f"MATH_CS_1B INTERVAL_ARB_CERT cannot declare domain_spec.kind={dspec_arb.get('kind')!r} "
                    "(must be FINITE_ENUMERABLE with a verified MATH_CS_1A bridge for universal claims)"
                )
            if artifact.get("closure_role") in ("FULL_TARGET", "COUNTEREXAMPLE"):
                if question is None:
                    # Pass v8 C4: NEVER skip universal-bridge enforcement when question=None!
                    pre_err_codes.append(ERR_FINITE_BRIDGE_GAP)
                    pre_err_codes.append(ERR_FINITE_TO_UNIVERSAL_LAUNDERING)
                    extra_checks["bridge_gap"] = (
                        "MATH_CS_1B FINITE_ENUMERABLE FULL_TARGET interval verification requires explicit `question` object (fail-closed)"
                    )
                else:
                    from plumb_engine.models import check_finite_1b_universal_guard
                    ok_arb_br, msg_arb_br = check_finite_1b_universal_guard(
                        question=question,
                        formalization=formalization,
                        artifact=artifact,
                        verified_bridge_ids=verified_bridge_ids,
                        allow_compact_real_box=True,
                        at_closure=False,
                    )
                    if not ok_arb_br:
                        pre_err_codes.append(ERR_FINITE_BRIDGE_GAP)
                        pre_err_codes.append(ERR_FINITE_TO_UNIVERSAL_LAUNDERING)
                        extra_checks["bridge_gap"] = msg_arb_br

            inst_rel = di_arb.get("problem_instance_path")
            enc_spec = di_arb.get("encoder_provenance") or {}
            enc1_rel = enc_spec.get("encoder_code_path")
            inst_text: Optional[str] = None
            if not inst_rel or inst_rel not in manifest_paths or not enc1_rel or enc1_rel not in manifest_paths:
                pre_err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                extra_checks["encoder_verified"] = False
                extra_checks["encoder_error"] = "problem_instance_path or encoder_code_path missing from manifest"
            else:
                inst_p = (staged / inst_rel).resolve()
                inst_text = inst_p.read_text(encoding="utf-8").strip()
                try:
                    inst_json_parsed = json.loads(inst_text)
                except (json.JSONDecodeError, ValueError) as exc:
                    inst_json_parsed = None
                    pre_err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                    extra_checks["instance_parse_error"] = f"problem_instance_path must be valid JSON matching certificate schema: {exc}"
                else:
                    bind_ok, bind_msg = _verify_interval_instance_matches_cert(inst_json_parsed, cert_json)
                    extra_checks["instance_cert_binding_ok"] = bind_ok
                    if not bind_ok:
                        pre_err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                        pre_err_codes.append(ERR_TARGET_MISMATCH)
                        extra_checks["instance_cert_binding_error"] = bind_msg

            if pre_err_codes:
                sbx_pre = make_static_reject_sandbox_result(
                    cfg,
                    reason=str(extra_checks.get("bridge_gap") or extra_checks.get("instance_cert_binding_error") or extra_checks.get("encoder_error") or "MATH_CS_1B precheck rejected"),
                )
                extra_checks["certificate_path"] = certificate_rel_path
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                    engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_pre,
                    status="REJECTED", epistemic_ceiling="REJECTED",
                    error_codes=unique_error_codes(pre_err_codes),
                    machine_checks=extra_checks,
                )

            assert inst_rel is not None and enc1_rel is not None and inst_text is not None
            enc1_p = (staged / enc1_rel).resolve()
            enc_staged_iv = verify_and_materialize_artifact(
                artifact, artifact_root, exclude_paths=[inst_rel, certificate_rel_path]
            )
            try:
                sbx_e1 = _run_untrusted_python(enc1_rel, [], staged=enc_staged_iv, cfg=cfg, use_oci=prefer_oci)
                if sbx_e1.escape_violations_detected:
                    return emit_signed_receipt(
                        keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                        engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_e1,
                        status="SANDBOX_VIOLATION", epistemic_ceiling="REJECTED",
                        error_codes=[ERR_SANDBOX_VIOLATION],
                        machine_checks={"phase": "encoder_1", "certificate_path": certificate_rel_path, "encoder_verified": False},
                    )
                enc_ok = sbx_e1.exit_code == 0 and sbx_e1.stdout.strip() == inst_text
                if not enc_ok:
                    pre_err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                    extra_checks["encoder_1_error"] = "Encoder 1 failed or stdout != problem_instance_path"
                elif enc_spec.get("mode") == "DUAL_INDEPENDENT_ENCODER":
                    enc2_rel = enc_spec.get("second_encoder_code_path")
                    if not enc2_rel or enc2_rel not in manifest_paths:
                        enc_ok = False
                        pre_err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                        extra_checks["dual_encoder_error"] = "DUAL_INDEPENDENT_ENCODER missing second_encoder_code_path"
                    else:
                        enc2_p = (staged / enc2_rel).resolve()
                        if sha256_file(enc1_p) == sha256_file(enc2_p) or _semantic_python_ast_sha256(enc1_p.read_text(encoding="utf-8")) == _semantic_python_ast_sha256(enc2_p.read_text(encoding="utf-8")):
                            enc_ok = False
                            pre_err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                            extra_checks["dual_encoder_error"] = "Dual independent encoders have identical file or semantic AST fingerprint"
                        else:
                            sbx_e2 = _run_untrusted_python(enc2_rel, [], staged=enc_staged_iv, cfg=cfg, use_oci=prefer_oci)
                            if sbx_e2.escape_violations_detected:
                                return emit_signed_receipt(
                                    keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                                    engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_e2,
                                    status="SANDBOX_VIOLATION", epistemic_ceiling="REJECTED",
                                    error_codes=[ERR_SANDBOX_VIOLATION],
                                    machine_checks={"phase": "encoder_2", "certificate_path": certificate_rel_path, "encoder_verified": False},
                                )
                            if sbx_e2.exit_code != 0 or sbx_e2.stdout.strip() != inst_text:
                                enc_ok = False
                                pre_err_codes.append(ERR_UNVERIFIED_INSTANCE_ENCODING)
                                extra_checks["encoder_2_mismatch"] = "Second independent encoder disagreed with problem_instance_path"
            finally:
                shutil.rmtree(enc_staged_iv, ignore_errors=True)
            extra_checks["encoder_verified"] = bool(enc_ok)
            if pre_err_codes:
                extra_checks["certificate_path"] = certificate_rel_path
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                    engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_e1,
                    status="REJECTED", epistemic_ceiling="REJECTED",
                    error_codes=unique_error_codes(pre_err_codes),
                    machine_checks=extra_checks,
                )
        elif pre_err_codes:
            sbx_pre_other = make_static_reject_sandbox_result(
                cfg,
                reason=str(extra_checks.get("error") or "Interval precheck rejected"),
            )
            extra_checks["certificate_path"] = certificate_rel_path
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                engine_binary_sha256=arb_bin_sha, sandbox_result=sbx_pre_other,
                status="REJECTED", epistemic_ceiling="REJECTED",
                error_codes=unique_error_codes(pre_err_codes),
                machine_checks=extra_checks,
            )
        out: Optional[Dict[str, Any]] = None
        if prefer_oci and oci_runtime_status(cfg.oci_image)[0]:
            sbx = run_in_oci_container(
                ["python3", "-c", _OCI_ARB_SCRIPT],
                ro_work_dir=staged,
                config=cfg,
                stdin_text=json.dumps({"cert": cert_json}),
            )
            if sbx.exit_code == 0 and not sbx.escape_violations_detected:
                lines = [ln for ln in sbx.stdout.splitlines() if ln.strip().startswith("{")]
                if lines:
                    try:
                        parsed_out = json.loads(lines[-1])
                        if isinstance(parsed_out, dict):
                            out = parsed_out
                    except (json.JSONDecodeError, ValueError):
                        out = None
        else:
            sbx, out = _run_internal_sandboxed("_sbx_verify_interval", {"cert": cert_json}, cwd=staged, cfg=cfg)

        if sbx.escape_violations_detected or not out:
            ec = [ERR_SANDBOX_VIOLATION if sbx.escape_violations_detected else ERR_INDETERMINATE_ENCLOSURE]
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
                engine_binary_sha256=arb_bin_sha, sandbox_result=sbx,
                status="SANDBOX_VIOLATION" if sbx.escape_violations_detected else "REJECTED",
                epistemic_ceiling="REJECTED", error_codes=ec,
                machine_checks={"stderr_tail": sbx.stderr[-300:]},
            )

        err_codes = unique_error_codes(list(pre_err_codes) + list(out["error_codes"]))
        status = "REJECTED" if err_codes else "VERIFIED"
        ceiling = "REJECTED" if err_codes else "EXACTLY_CERTIFIED_ON_DOMAIN"
        exec_arb_sha = str((out.get("checks") or {}).get("arb_binary_sha256") or arb_bin_sha)
        out_checks = dict(out.get("checks") or {})
        out_checks.update(extra_checks)
        out_checks["certificate_path"] = certificate_rel_path
        return emit_signed_receipt(
            keypair=keypair, artifact=artifact, engine="arb-interval-verifier", engine_version="2.1.0",
            engine_binary_sha256=exec_arb_sha, sandbox_result=sbx,
            status=status, epistemic_ceiling=ceiling, error_codes=err_codes,
            machine_checks=out_checks,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)


# ===========================================================================
# 2. Physics Convergence (Verifier-Driven 2-Run MMS Challenge) & Dead-Code-Immune Replication
# ===========================================================================

