"""Plumb Engine 1 — Three-kernel Lean 4.35 formal proof verification engine.

Pre-screens Lean files against meta-code and axiom escapes, compiles them inside a read-only sandbox against Mathlib, runs independent `leanchecker` and Rust `nanoda` replays plus `PlumbInspect` non-vacuity and target-hash checks, and emits signed receipts.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import tempfile
import unicodedata
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from plumb_engine.crypto import Ed25519Keypair, sha256_file, sha256_text
from plumb_engine.errors import (
    ERR_HASH_MISMATCH,
    ERR_HOMOGLYPH_OR_NOTATION_SPOOF,
    ERR_IMPORT_NOT_FOUND,
    ERR_JUNK_VALUE_EXPLOIT,
    ERR_META_ELAB_ESCAPE,
    ERR_NARROWED_TARGET,
    ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS,
    ERR_SANDBOX_VIOLATION,
    ERR_SORRY_OR_AXIOM,
    ERR_TARGET_MISMATCH,
    ERR_TIMEOUT,
    ERR_TOOLCHAIN_MISMATCH,
    ERR_UNTRUSTED_BUILD_ARTIFACT,
    ERR_VACUOUS_PREMISE,
    VerificationError,
    unique_error_codes,
)
from plumb_engine.models import (
    compute_formalization_canonical_sha256,
    verify_and_materialize_artifact,
)
from plumb_engine.provenance import find_pinned_tool_binary, find_tool_binary, sha256_file_stat_cached
from plumb_engine.receipts import emit_signed_receipt
from plumb_engine.sandbox import (
    SandboxConfig,
    SandboxResult,
    make_static_reject_sandbox_result,
    oci_runtime_status,
    run_sandboxed,
)

PLUMB_ROOT = Path(__file__).resolve().parents[1]
KERNEL_TCB_LEAN = PLUMB_ROOT / "lean_v2" / "PlumbKernelTcb.lean"
INSPECT_LEAN = PLUMB_ROOT / "lean_v2" / "PlumbInspect.lean"
CST_GATE_LEAN = PLUMB_ROOT / "lean_v2" / "PlumbCstGate.lean"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_OCI_LEAN_CACHE: Dict[str, bool] = {}


_OCI_LEAN_PATH_CACHE: Dict[str, str] = {}


def _get_oci_image_lean_path(image: str) -> str:
    """Return the baked-in `ENV LEAN_PATH` of the configured OCI image so `-e LEAN_PATH=...` never clobbers Mathlib/Aesop."""
    if image in _OCI_LEAN_PATH_CACHE:
        return _OCI_LEAN_PATH_CACHE[image]
    import subprocess as _sp_lp
    val = ""
    try:
        proc = _sp_lp.run(
            ["docker", "image", "inspect", "--format", "{{range .Config.Env}}{{println .}}{{end}}", image],
            capture_output=True,
            text=True,
            timeout=5,
        )
        if proc.returncode == 0:
            for ln in proc.stdout.splitlines():
                if ln.startswith("LEAN_PATH="):
                    val = ln[len("LEAN_PATH="):].strip()
                    break
    except Exception:
        val = ""
    _OCI_LEAN_PATH_CACHE[image] = val
    return val


def _make_oci_lean_path(prefix: str, image: str) -> str:
    base = _get_oci_image_lean_path(image)
    return f"{prefix}:{base}" if base else prefix


def _oci_image_has_linux_lean(image: str) -> bool:
    """Verify whether the configured OCI container image ships a complete Linux Lean 4.35 + Plumb kernel toolchain."""
    if image in _OCI_LEAN_CACHE:
        return _OCI_LEAN_CACHE[image]
    if not oci_runtime_status(image)[0]:
        _OCI_LEAN_CACHE[image] = False
        return False
    import subprocess as _sp_oci
    try:
        proc = _sp_oci.run(
            [
                "docker", "run", "--rm", "--network=none", "--entrypoint", "/bin/sh", image, "-c",
                "command -v lean && command -v leanchecker && command -v plumb_cst_gate "
                "&& command -v plumb_kernel_tcb && command -v plumb_inspect "
                "&& command -v exportshard && command -v nanoda_bin",
            ],
            capture_output=True,
            text=True,
            timeout=10,
        )
        ok = proc.returncode == 0
    except Exception:
        ok = False
    _OCI_LEAN_CACHE[image] = ok
    return ok


def _resolve_verified_tool_binary(name: str) -> Path:
    """Resolve a mandatory tool binary via module-global `find_tool_binary` (preserving adversarial
    monkeypatch hooks) while enforcing `.bin.sha256` sidecar verification whenever inside `.tools/`."""
    p = find_tool_binary(name)
    if p is None or not Path(p).is_file():
        raise VerificationError(
            ERR_TOOLCHAIN_MISMATCH,
            f"Mandatory pinned verifier binary `{name}` not found or invalid",
        )
    rp = Path(p).resolve()
    tools_dir = (PLUMB_ROOT / ".tools").resolve()
    try:
        rp.relative_to(tools_dir)
        in_tools = True
    except ValueError:
        in_tools = False
    if in_tools:
        # Cached by (path, dev, ino, size, mtime_ns) in provenance.sha256_file_stat_cached (~0.02ms hit)
        from plumb_engine.provenance import verify_pinned_binary_sha256
        verify_pinned_binary_sha256(rp, require_sidecar=True)
    return rp


def _resolve_lean_tool_cmd(lean_bin: str, src_path: Path, bin_name: str) -> Tuple[List[str], List[Path]]:
    """Resolve precompiled `.tools/<bin_name>` ONLY when BOTH `.src.sha256` AND `.bin.sha256` sidecars
    exist and match fail-closed. Refuses any silent fallback to unpinned `lean --run`."""
    _ = lean_bin
    from plumb_engine.provenance import sha256_file_stat_cached

    bin_p = PLUMB_ROOT / ".tools" / bin_name
    sha_p = PLUMB_ROOT / ".tools" / f"{bin_name}.src.sha256"
    bin_sha_p = PLUMB_ROOT / ".tools" / f"{bin_name}.bin.sha256"
    if not (bin_p.exists() and bin_p.is_file() and os.access(bin_p, os.X_OK) and sha_p.is_file() and bin_sha_p.is_file()):
        raise VerificationError(
            ERR_TOOLCHAIN_MISMATCH,
            f"Precompiled Lean tool {bin_p} missing or lacks executable bit / .src.sha256 / .bin.sha256 sidecars (refusing unpinned `lean --run` fallback)",
        )
    expected_src = sha_p.read_text(encoding="utf-8").strip().split()[0].lower()
    expected_bin = bin_sha_p.read_text(encoding="utf-8").strip().split()[0].lower()
    if expected_src != sha256_file_stat_cached(src_path).lower() or expected_bin != sha256_file_stat_cached(bin_p).lower():
        raise VerificationError(
            ERR_TOOLCHAIN_MISMATCH,
            f"Precompiled Lean tool {bin_p} failed .src.sha256/.bin.sha256 integrity verification",
        )
    return [str(bin_p.resolve())], [bin_p.parent.resolve()]


def _discover_lake_lean_paths(lake_root: Path) -> Tuple[List[Path], List[Path]]:
    """Discover compiled `.olean` search directories from a Lake workspace (`.lake/build/lib/lean`
    and `.lake/packages/*/.lake/build/lib/lean`) for real Mathlib & `Checked` verification."""
    env_lake = os.environ.get("OPENCLOSE_PLUMB_LAKE_DIR", "").strip()
    if env_lake:
        cand_env = Path(env_lake).resolve()
        has_manifest = (cand_env / "lake-manifest.json").is_file() or (cand_env.parent / "lake-manifest.json").is_file()
        lake_dir = cand_env if (cand_env.exists() and has_manifest) else (lake_root / ".lake")
    else:
        lake_dir = lake_root / ".lake"
    if not lake_dir.exists():
        return [], []
    lean_paths: List[Path] = []
    main_lib = lake_dir / "build" / "lib" / "lean"
    if main_lib.exists():
        lean_paths.append(main_lib.resolve())
    pkgs_dir = lake_dir / "packages"
    if pkgs_dir.exists():
        for pkg in sorted(pkgs_dir.iterdir()):
            cand = pkg / ".lake" / "build" / "lib" / "lean"
            if cand.exists():
                lean_paths.append(cand.resolve())
    # Detect macOS iCloud-evicted (SF_DATALESS) Mathlib .olean files early so callers get a clear warning
    try:
        _SF_DATALESS = 0x40000000
        ml_olean_root = lake_dir / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib"
        if ml_olean_root.is_dir():
            for _probe_rel in ("Algebra/Order/Floor/Defs.olean", "Analysis/Real/Sqrt.olean", "Tactic/Ring.olean"):
                _pp = ml_olean_root / _probe_rel
                if _pp.exists() and (getattr(os.lstat(_pp), "st_flags", 0) & _SF_DATALESS):
                    import sys as _sys_dl
                    print(
                        f"[plumb WARNING] iCloud-evicted (SF_DATALESS) Mathlib .olean detected under {lake_dir}; "
                        f"point OPENCLOSE_PLUMB_LAKE_DIR or .lake to a local non-iCloud cache to avoid sandbox timeouts.",
                        file=_sys_dl.stderr,
                    )
                    break
    except Exception:
        pass
    return lean_paths, ([lake_dir.resolve()] if lean_paths else [])
FORBIDDEN_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"})

BIDI_AND_INVISIBLE_CODEPOINTS = frozenset({
    0x00A0, 0x034F, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2060, 0xFEFF,
    0x202A, 0x202B, 0x202C, 0x202D, 0x202E,
    0x2066, 0x2067, 0x2068, 0x2069,
})


from plumb_engine.lean_lexer import (
    strip_lean_comments_and_strings,
    strip_lean_comments_and_strings_variants,
)


_CONFUSABLE_HOMOGLYPH_CODEPOINTS = frozenset({
    0x0131,  # Latin small letter dotless i (`ı`)
    0x0237,  # Latin small letter dotless j (`ȷ`)
    0x017F,  # Latin small letter long s (`ſ`)
    0x0261,  # Latin small letter script g (`ɡ`)
    0x026A,  # Latin letter small capital I (`ɪ`)
    0x0299,  # Latin letter small capital B (`ʙ`)
    0x029C,  # Latin letter small capital H (`ʜ`)
    0x029F,  # Latin letter small capital L (`ʟ`)
    0x0274,  # Latin letter small capital N (`ɴ`)
    0x0280,  # Latin letter small capital R (`ʀ`)
    0x028F,  # Latin letter small capital Y (`ʏ`)
    0x0196,  # Latin capital letter iota (`Ɩ`)
    0x01C0,  # Latin letter dental click (`ǀ`)
    0x212A,  # Kelvin sign (`K` confusable with `K`)
    0x212B,  # Angstrom sign (`Å`)
})

# Standard Mathlib math symbols (blackboard/fraktur/script/variant Greek) used legitimately in Lean 4 Mathlib proofs.
_ALLOWED_MATHLIB_UNICODE = frozenset({
    0x2113,  # `ℓ` (Mathlib L^p / length / linear forms)
    0x1D55C,  # `𝕜` (Mathlib RCLike / NormedField base field)
    0x1D53D,  # `𝔽` (Mathlib finite field)
    0x1D7D9,  # `𝟙` (Mathlib CategoryTheory identity morphism)
    0x1D52D,  # `𝔭` (Mathlib prime ideal)
    0x1D52E,  # `𝔮` (Mathlib prime ideal)
    0x1D52A,  # `𝔪` (Mathlib maximal ideal)
    0x03D5,  # `ϕ` (`\phi` Mathlib morphism)
    0x03F5,  # `ϵ` (`\eps` Mathlib analysis)
})


def check_homoglyphs_and_bidi(src: str) -> List[str]:
    """Detect Unicode bidi/invisible chars (even inside comments) and confusable homoglyph identifiers
    in stripped Lean code while preserving legitimate Mathlib Unicode (`ℓ`, `𝕜`, `𝟙`, `𝔽`, `𝔭`, `ϕ`, `ϵ`,
    `α..ω`, `Γ..Ω`, `ℕℤℚℝℂ`, operators, subscripts) and non-ASCII human names inside comments."""
    issues: List[str] = []
    # Trojan-Source bidi & invisible control codepoints are forbidden EVERYWHERE (including comments/strings).
    for ch in src:
        cp = ord(ch)
        if cp in BIDI_AND_INVISIBLE_CODEPOINTS:
            issues.append(f"Forbidden Unicode control/invisible codepoint U+{cp:04X}")
            break

    # Strip Lean comments & string literals before checking code identifiers for confusable homoglyphs
    # (so citing e.g. Russian/Greek authors in comments never triggers a false positive).
    code_only = strip_lean_comments_and_strings(src)
    for ch in code_only:
        cp = ord(ch)
        if cp in _ALLOWED_MATHLIB_UNICODE:
            continue
        if 0x1D400 <= cp <= 0x1D7FF:
            issues.append(f"Forbidden Mathematical Alphanumeric homoglyph U+{cp:04X}")
            break
        if 0xFF01 <= cp <= 0xFF5E:
            issues.append(f"Forbidden Fullwidth ASCII homoglyph U+{cp:04X}")
            break
        if cp in _CONFUSABLE_HOMOGLYPH_CODEPOINTS or (0x1D00 <= cp <= 0x1D25) or (0xA720 <= cp <= 0xA7FF):
            issues.append(f"Forbidden confusable Latin/IPA homoglyph U+{cp:04X}")
            break
        if (0x0530 <= cp <= 0x058F) or (0x13A0 <= cp <= 0x13FF):
            issues.append(f"Forbidden non-Latin confusable script codepoint U+{cp:04X}")
            break
    for tok in re.findall(r"[^\s()\[\]{}:,;.=<>+\-*/'\"`]+", code_only):
        scripts = set()
        for ch in tok:
            if ord(ch) in _ALLOWED_MATHLIB_UNICODE:
                continue
            if ch.isalpha():
                name = unicodedata.name(ch, "")
                if "LATIN" in name:
                    scripts.add("LATIN")
                elif "CYRILLIC" in name:
                    scripts.add("CYRILLIC")
                elif "GREEK" in name and ch not in "αβγδεζηθικλμνξπρστυφχψωϕϵΓΔΘΛΞΠΣΦΨΩ":
                    scripts.add("GREEK_LOOKALIKE")
        if "CYRILLIC" in scripts:
            issues.append(f"Cyrillic homoglyph identifier detected: {tok!r}")
        elif "LATIN" in scripts and "GREEK_LOOKALIKE" in scripts:
            issues.append(f"Mixed-script homoglyph identifier detected: {tok!r}")
    return issues


_EXTERNAL_LEAN_LIB_ROOTS = frozenset({
    "Init", "Std", "Lean", "Lake", "System", "Batteries", "Mathlib",
    "Checked", "Aesop", "Qq", "ProofWidgets", "Plausible",
    "ImportGraph", "LeanSearchClient", "Cli",
})


_LEAN_MOD_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")


def _validate_local_lean_modules(lean_rels: Sequence[str]) -> Tuple[List[str], List[str]]:
    """Shared pre-build module validator (CRIT-09): catches reserved external library root
    shadowing (e.g. `Init.lean`), invalid CLI-flag/non-identifier module stems (e.g. `--target.lean`),
    AND case-insensitive path collisions (e.g. `Foo.lean` vs `foo.lean`) before any Lean compilation runs."""
    local_mod_names = sorted({
        rel[:-5].replace("/", ".") for rel in lean_rels if rel.endswith(".lean")
    })
    shadowing_mods = [m for m in local_mod_names if m.split(".", 1)[0] in _EXTERNAL_LEAN_LIB_ROOTS]
    seen_lower: Dict[str, str] = {}
    collision_errors: List[str] = []
    for rel in lean_rels:
        if not rel.endswith(".lean"):
            continue
        stem_parts = Path(rel).with_suffix("").parts
        if not stem_parts or any(not _LEAN_MOD_SEG_RE.match(seg) for seg in stem_parts):
            collision_errors.append(
                f"Invalid Lean module path segment(s) in {rel!r} (must match ^[A-Za-z_][A-Za-z0-9_']*$)"
            )
        norm_key = Path(rel).with_suffix("").as_posix().lower()
        prev = seen_lower.get(norm_key)
        if prev is not None and prev != rel:
            collision_errors.append(
                f"Case-insensitive Lean module collision: {prev!r} vs {rel!r}"
            )
        else:
            seen_lower[norm_key] = rel
    return shadowing_mods, collision_errors

_ALLOWED_MATHLIB_SUBTREE_PREFIXES = (
    "Mathlib.Algebra",
    "Mathlib.AlgebraicGeometry",
    "Mathlib.AlgebraicTopology",
    "Mathlib.Analysis",
    "Mathlib.Basic",
    "Mathlib.CategoryTheory",
    "Mathlib.Combinatorics",
    "Mathlib.Computability",
    "Mathlib.Condensed",
    "Mathlib.Control",
    "Mathlib.Data",
    "Mathlib.Dynamics",
    "Mathlib.FieldTheory",
    "Mathlib.Geometry",
    "Mathlib.GroupTheory",
    "Mathlib.InformationTheory",
    "Mathlib.LinearAlgebra",
    "Mathlib.Logic",
    "Mathlib.MeasureTheory",
    "Mathlib.ModelTheory",
    "Mathlib.NumberTheory",
    "Mathlib.Order",
    "Mathlib.Probability",
    "Mathlib.RepresentationTheory",
    "Mathlib.RingTheory",
    "Mathlib.SetTheory",
    "Mathlib.Topology",
)

_ALLOWED_MATHLIB_TACTIC_PREFIXES = (
    "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Positivity", "Mathlib.Tactic.FieldSimp", "Mathlib.Tactic.LinearCombination",
    "Mathlib.Tactic.Nlinarith", "Mathlib.Tactic.Polyrith", "Mathlib.Tactic.Abel",
    "Mathlib.Tactic.Group", "Mathlib.Tactic.NoncommRing", "Mathlib.Tactic.IntervalCases",
    "Mathlib.Tactic.FinCases", "Mathlib.Tactic.FunProp", "Mathlib.Tactic.Continuity",
    "Mathlib.Tactic.Measurability", "Mathlib.Tactic.Bound", "Mathlib.Tactic.GCongr",
    "Mathlib.Tactic.PushNeg", "Mathlib.Tactic.Contrapose", "Mathlib.Tactic.ByContra",
    "Mathlib.Tactic.Tauto", "Mathlib.Tactic.Cases", "Mathlib.Tactic.Choose",
    "Mathlib.Tactic.Obtain", "Mathlib.Tactic.Rcases", "Mathlib.Tactic.Rintro",
    "Mathlib.Tactic.Use", "Mathlib.Tactic.Peel", "Mathlib.Tactic.Congr",
    "Mathlib.Tactic.Convert", "Mathlib.Tactic.Ext", "Mathlib.Tactic.Finiteness",
    "Mathlib.Tactic.NormCast", "Mathlib.Tactic.ModCases", "Mathlib.Tactic.Zify",
    "Mathlib.Tactic.Qify", "Mathlib.Tactic.Rify", "Mathlib.Tactic.Lift",
    "Mathlib.Tactic.SwapVar", "Mathlib.Tactic.WLOG", "Mathlib.Tactic.ClearExclamation",
    "Mathlib.Tactic.SimpRw", "Mathlib.Tactic.Set", "Mathlib.Tactic.Have",
    "Mathlib.Tactic.GeneralizeProofs", "Mathlib.Tactic.SplitIfs", "Mathlib.Tactic.CasesM",
    "Mathlib.Tactic.Simps", "Mathlib.Tactic.Monotonicity", "Mathlib.Tactic.Order",
    "Mathlib.Tactic.CC", "Mathlib.Tactic.ITauto", "Mathlib.Tactic.Sat",
    "Mathlib.Tactic.ApplyFun", "Mathlib.Tactic.CancelDenoms", "Mathlib.Tactic.Nontriviality",
    "Mathlib.Tactic.Generalize", "Mathlib.Tactic.ByCases",
)


def is_allowed_pure_math_import(mod: str, local_module_names: Sequence[str] = ()) -> bool:
    """T2-20261205R3-CRIT-2 + R3-MIN-1: Strict pure-math import ALLOWLIST matching PlumbCstGate/PlumbInspect."""
    s = str(mod or "").strip()
    if not s:
        return False
    def _mp(p: str) -> bool:
        return s == p or s.startswith(p + ".")
    if s == "Init":
        return True
    if s.startswith("Init."):
        return not (_mp("Init.System") or s.startswith("Init.Data.IO") or _mp("Init.Internal"))
    if any(_mp(p) for p in ("Std.Data", "Std.Sat", "Std.Classes", "Std.Tactic")):
        return True
    if any(_mp(p) for p in ("Batteries.Data", "Batteries.Classes", "Batteries.Logic")):
        return True
    if any(_mp(p) for p in _ALLOWED_MATHLIB_SUBTREE_PREFIXES):
        return True
    if any(_mp(p) for p in _ALLOWED_MATHLIB_TACTIC_PREFIXES):
        return True
    if s.startswith("Checked.") and not _mp("Checked.Trust.NonVacuity"):
        return True
    root = s.split(".", 1)[0]
    if root not in _EXTERNAL_LEAN_LIB_ROOTS:
        if not local_module_names or s in set(local_module_names):
            return True
    return False


_FORBIDDEN_ATTR_TOKEN_RE = re.compile(
    r"\b(?:init|extern|export|implemented_by|csimp|app_unexpander|delab|formatter|parenthesizer|builtin_init|simproc|dsimproc|simproc_decl|dsimproc_decl|builtin_simproc|builtin_dsimproc|sevalproc|builtin_sevalproc|seval|cbv|elab_as_elim|_guil_)\b"
)


def _extract_attr_blocks(clean_src: str) -> List[str]:
    """Extract balanced `[...]` attribute blocks for BOTH `@[...]` and `attribute[...]` / `attribute [...]`
    (closes LIVE-CRIT-1: handles zero whitespace `attribute[local csimp]` AND nested brackets `[simp [f], csimp]`)."""
    blocks: List[str] = []
    n = len(clean_src)
    for m in re.finditer(r"(?:@|\battribute\s*)\[", clean_src):
        start = m.end()
        depth = 1
        i = start
        while i < n and depth > 0:
            ch = clean_src[i]
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
            i += 1
        blocks.append(clean_src[start : i - 1 if depth == 0 else n])
    return blocks


def pre_elaboration_gate(
    src: str,
    *,
    permitted_custom_axioms: Sequence[str] = (),
    local_module_names: Sequence[str] = (),
) -> Tuple[List[str], List[str]]:
    """Run static pre-elaboration security & soundness checks BEFORE Lean ever touches untrusted code."""
    codes: List[str] = []
    reasons: List[str] = []

    homo = check_homoglyphs_and_bidi(src)
    if homo:
        codes.append(ERR_HOMOGLYPH_OR_NOTATION_SPOOF)
        reasons.extend(homo)

    variants = strip_lean_comments_and_strings_variants(src)

    # 1. Forbidden meta/elaborator/IO/compiler/notation escapes (C4 Exploit 2 + F6-H1 + F6-H2 + CRITICAL-2 + LIVE- + R3- hardened)
    meta_patterns = [
        (r"\brun_(?:cmd|elab|meta|tac)\b", "run_cmd/run_elab/run_meta/run_tac metaprogramming forbidden in untrusted proofs"),
        (r"\b(?:by_elab|byElab|conv_elab|elab_as_elim)\b", "by_elab/conv_elab/elab_as_elim compile-time TermElabM metaprogramming forbidden in untrusted proofs"),
        (r"\b(?:plausible|Plausible|ProofWidgets|Qq|notation3|register_tactic_tag|register_error_explanation|partial_fixpoint)\b|(?:mk_rpc_widget|compile_def|compile_inductive)%", "compile-time eval/widget/plausible/notation3/partial_fixpoint forbidden in untrusted proofs"),
        (r"\b(?:open|export)\s+private\b", "open private / export private forbidden in untrusted proofs"),
        (r"^\s*module\b|(?:^|[;\n])\s*(?:public\s+|private\s+)?meta\s+(?:def|theorem|lemma|abbrev|structure|inductive|class|instance|axiom|section|namespace|import|mutual|opaque|partial|unsafe)\b", "Lean 4.35 module / meta modifier forbidden in untrusted proofs"),
        (r"(?:^|[;\n])\s*(?:(?:local|scoped|private|protected)\s+)*(?:elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b", "custom syntax/macro/elab forbidden"),
        (r"(?:^|[;\n])\s*(?:(?:private|protected)\s+)*(?:notation|infix|infixl|infixr|prefix|postfix)\b", "unscoped global notation/infix forbidden (use `local` or `scoped` notation instead)"),
        (r"\b(?:builtin_)?(?:d)?(?:simproc|sevalproc)(?:_decl)?\b|simproc_pattern%", "simproc/dsimproc/sevalproc metaprogramming forbidden in untrusted proofs"),
        (r"\b(?:modifyEnv|addDeclWithoutChecking|addAndCompile)\b", "environment mutation forbidden"),
        (r"(?:@\[|\battribute\s*\[)[^\]]*\b(?:init|extern|export|implemented_by|csimp|app_unexpander|delab|formatter|parenthesizer|builtin_init|simproc|dsimproc|sevalproc|builtin_sevalproc|seval|cbv|elab_as_elim|_guil_)\b", "unsafe attribute forbidden"),
        (r"\b(?:builtin_)?initialize\b", "module initializer forbidden"),
        (r"#(?:eval|reduce|guard|guard_expr|guard_msgs|guard_panic)\b", "#eval/#reduce/#guard execution forbidden"),
        (r"\binclude_str\b", "include_str compile-time file inclusion forbidden"),
        (r"^\s*prelude\b", "prelude override forbidden in untrusted proofs"),
        (r"\b(?:dbg_trace|println!|eprintln!)\b", "debug/IO print macro forbidden"),
        (r"\bSystem\.(?:FilePath|Platform|IO|Process|Uri)\b", "System host API forbidden in untrusted proofs"),
        (r"\b(?:Std\.(?:Time|Net|Sync|Internal\.(?:IO|Async|UV))|TermElabM|TacticM|MetaM|CoreM|CommandElabM|MacroM)\b", "host-IO/meta monad API forbidden in untrusted proofs"),
        (r"\b(?:IO\.|IO\b|BaseIO\b|EIO\b)", "IO monad forbidden in proofs"),
        (r"(?:^|[;\n])\s*(?:(?:private|protected|noncomputable|local|scoped|public)\s+)*(?:unsafe|partial|opaque)\b", "unsafe/partial/opaque declaration forbidden in proofs"),
        (r"\bset_option\s+debug\.", "debug.* kernel/elaborator option forbidden"),
        (r"\bnative_decide\b", "native_decide (Lean.ofReduceBool/trustCompiler) forbidden"),
        (r"\b(?:ofReduceBool|ofReduceNat|trustCompiler)\b", "compiler-trust axiom reference forbidden"),
    ]
    # CRITICAL-4: Only TYPED permitted custom axioms (`Name : <canonical_type>`) are eligible; untyped entries are rejected!
    permitted_names = {
        p.split(":", 1)[0].strip()
        for p in permitted_custom_axioms
        if ":" in p and p.split(":", 1)[0].strip() and p.split(":", 1)[1].strip()
    }
    for clean in variants:
        # Strict pure-math import ALLOWLIST check on every `import <mod>` directive + R3-!
        for m_imp in re.finditer(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)", clean, flags=re.M):
            imp_mod = m_imp.group(1).strip()
            if not is_allowed_pure_math_import(imp_mod, local_module_names=local_module_names):
                codes.append(ERR_META_ELAB_ESCAPE)
                msg_i = f"Import `{imp_mod}` rejected by strict pure-math import allowlist"
                if msg_i not in reasons:
                    reasons.append(msg_i)
        for pat, msg in meta_patterns:
            if re.search(pat, clean, flags=re.M):
                if "native_decide" in pat or "ofReduceBool" in pat:
                    codes.append(ERR_SORRY_OR_AXIOM)
                else:
                    codes.append(ERR_META_ELAB_ESCAPE)
                if msg not in reasons:
                    reasons.append(msg)
        for attr_body in _extract_attr_blocks(clean):
            if _FORBIDDEN_ATTR_TOKEN_RE.search(attr_body):
                codes.append(ERR_META_ELAB_ESCAPE)
                msg_a = "unsafe attribute forbidden"
                if msg_a not in reasons:
                    reasons.append(msg_a)

        # 2. Sorry / admit / unauthorized axioms
        if re.search(r"\b(?:sorry|admit|sorryAx)\b", clean):
            codes.append(ERR_SORRY_OR_AXIOM)
            msg_s = "Found forbidden `sorry` / `admit` in proof source"
            if msg_s not in reasons:
                reasons.append(msg_s)

        # Parse permitted custom axiom names (allowing qualified FQN `Foo.bar` inside `namespace Foo` to pass pre-gate
        # and then undergo strict FQN + canonical type checking in PlumbInspect!)
        for m in re.finditer(r"\baxiom\s+([^\s:({\[\]]+)", clean):
            ax_name = m.group(1)
            if ax_name not in permitted_names and not any(pn.endswith("." + ax_name) for pn in permitted_names):
                codes.append(ERR_SORRY_OR_AXIOM)
                msg_a = f"Unauthorized custom axiom `{ax_name}` not in OriginalQuestion.explicit_permitted_custom_axioms"
                if msg_a not in reasons:
                    reasons.append(msg_a)

        # 3. Direct junk-value checks (Pass v18 S1-FP-1: never match decimal literals like `/ 0.5`!)
        if re.search(r"/\s*0(?![0-9.])\b", clean):
            codes.append(ERR_JUNK_VALUE_EXPLOIT)
            msg_j = "Literal division by zero `/ 0` exploiting total-function junk value"
            if msg_j not in reasons:
                reasons.append(msg_j)

    return unique_error_codes(codes), reasons


def _find_lean_bin(name: str, toolchain: Optional[str] = None) -> str:
    if toolchain:
        tc_dir = toolchain.replace("/", "--").replace(":", "---")
        tc_bin = Path.home() / ".elan" / "toolchains" / tc_dir / "bin" / name
        if tc_bin.exists():
            return str(tc_bin)
    elan_bin = Path.home() / ".elan" / "bin" / name
    if elan_bin.exists():
        return str(elan_bin)
    found = shutil.which(name)
    if found:
        return found
    raise FileNotFoundError(f"Lean binary `{name}` not found in ~/.elan/bin or PATH")


def _extract_declared_lean_rels(artifact: Dict[str, Any]) -> Tuple[List[str], List[str]]:
    errors: List[str] = []
    lean_rels: List[str] = []
    for entry in artifact["artifact_manifest"]["files"]:
        rel = entry["path"]
        low = rel.lower()
        if low.endswith("lakefile.lean") or low.endswith(".olean") or low.endswith(".ilean") or low.endswith(".vo"):
            errors.append(f"Untrusted build artifact `{rel}` rejected (declarative locked TOML + source only)")
        if rel.endswith(".lean"):
            lean_rels.append(rel)
    return lean_rels, errors


def _toposort_lean_rels(
    staged_dir: Path,
    lean_rels: List[str],
    primary_rel: Optional[str] = None,
) -> List[str]:
    """Topologically sort local `.lean` files by `import` dependencies (helpers first, primary last)."""
    if len(lean_rels) <= 1:
        return list(lean_rels)
    mod_to_rel: Dict[str, str] = {
        ".".join(Path(rel).with_suffix("").parts): rel for rel in lean_rels
    }
    deps: Dict[str, List[str]] = {rel: [] for rel in lean_rels}
    for rel in lean_rels:
        p = staged_dir / rel
        if not p.is_file():
            continue
        clean = strip_lean_comments_and_strings(p.read_text(encoding="utf-8", errors="replace"))
        for m in re.finditer(
            r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)",
            clean,
            flags=re.M,
        ):
            dep_rel = mod_to_rel.get(m.group(1).strip())
            if dep_rel and dep_rel != rel and dep_rel not in deps[rel]:
                deps[rel].append(dep_rel)

    ordered: List[str] = []
    visiting: set = set()
    visited: set = set()

    def _visit(rel: str) -> None:
        if rel in visited or rel in visiting:
            return
        visiting.add(rel)
        for d in deps.get(rel, []):
            _visit(d)
        visiting.discard(rel)
        visited.add(rel)
        ordered.append(rel)

    non_primary = [r for r in lean_rels if r != primary_rel]
    for r in non_primary:
        _visit(r)
    if primary_rel and primary_rel in lean_rels:
        _visit(primary_rel)
    return ordered


def _is_private_lean_fqn(name: str) -> bool:
    return name.startswith("_private.") or "._private." in name


def _match_declaration(decl_map: Dict[str, Any], target_name: str, module_name: str) -> Optional[Tuple[str, Dict[str, Any]]]:
    # Pass v21 S1-Never match `private` Lean declarations (`_private.<Mod>.0.<name>`) as public targets!
    if target_name in decl_map and not _is_private_lean_fqn(target_name):
        return target_name, decl_map[target_name]
    prefixed = f"{module_name}.{target_name}"
    if prefixed in decl_map and not _is_private_lean_fqn(prefixed):
        return prefixed, decl_map[prefixed]
    # Strict unambiguous public suffix match only!
    suffix_hits = [
        (k, v) for k, v in decl_map.items()
        if (not _is_private_lean_fqn(k)) and k.endswith("." + target_name)
    ]
    if len(suffix_hits) == 1:
        return suffix_hits[0]
    return None


def verify_lean_artifact(
    *,
    keypair: Ed25519Keypair,
    question: Dict[str, Any],
    formalization: Dict[str, Any],
    artifact: Dict[str, Any],
    artifact_root: Path,
    expected_canonical_type: Optional[str] = None,
    require_exact_target_match: bool = True,
    sandbox_config: Optional[SandboxConfig] = None,
    skip_pre_elab_for_kernel_test: bool = False,
    eager_third_kernel_for_test: bool = False,
    lean_verification_mode: str = "STRICT_STATIC_SANDBOX",
    allow_airgapped_seatbelt_for_host_lean: bool = False,
    _reuse_inproc_tcb_bundle: Optional[Dict[str, Any]] = None,
    extra_lean_paths: Optional[Sequence[Path | str]] = None,
) -> Dict[str, Any]:
    """Execute full zero-trust Lean 4.35 verification and return an Ed25519-signed ExecutionReceipt.

    Verification modes:
    - `STRICT_STATIC_SANDBOX` (default): enforces full static pre-elaboration + CST import allowlist
      before compiling and running the 3-kernel boundary (`lean4` + `PlumbInspect` + `leanchecker` + `nanoda`).
    - `AIRGAPPED_OCI_KERNEL`: allows full `import Mathlib`, `import Aesop`, `import Std` (pure math)
      inside an air-gapped zero-network read-only sandbox while still blocking `Lean`/`Lake`/`System`/`IO`
      escapes and enforcing 100% soundness at the elaborated 3-kernel boundary (`lean4` + `PlumbInspect`
      + `leanchecker` + `nanoda`). Fails closed if air-gapped isolation is unavailable.
    """
    v_mode = str(lean_verification_mode or "STRICT_STATIC_SANDBOX").strip().upper()
    if v_mode not in ("STRICT_STATIC_SANDBOX", "AIRGAPPED_OCI_KERNEL"):
        raise ValueError(f"Unsupported lean_verification_mode: {lean_verification_mode!r}")
    cfg = sandbox_config or SandboxConfig(
        cpu_limit_sec=30,
        wall_timeout_sec=45,
        memory_limit_mb=2048,
        allow_lean_toolchain=True,
        lean_toolchain="leanprover/lean4:v4.35.0",
    )
    use_oci_lean = False
    if v_mode == "AIRGAPPED_OCI_KERNEL":
        import platform as _plat
        from dataclasses import replace as _dc_replace
        has_oci_lean = bool((cfg.prefer_oci or cfg.require_oci) and _oci_image_has_linux_lean(cfg.oci_image))
        has_seatbelt_airgap = bool(
            allow_airgapped_seatbelt_for_host_lean
            and not cfg.require_oci
            and (
                (_plat.system() == "Darwin" and Path("/usr/bin/sandbox-exec").exists())
                or (_plat.system() == "Linux" and shutil.which("bwrap"))
            )
        )
        if not (has_oci_lean or has_seatbelt_airgap):
            sbx = make_static_reject_sandbox_result(
                cfg,
                reason="AIRGAPPED_OCI_KERNEL requires a Linux Lean 4.35 OCI image (prefer_oci=True) or explicit allow_airgapped_seatbelt_for_host_lean=True under zero-network OS Seatbelt/bwrap",
            )
            return emit_signed_receipt(
                keypair=keypair,
                artifact=artifact,
                engine="lean4-kernel",
                engine_version="4.35.0",
                engine_binary_sha256=sha256_file_stat_cached(Path(__file__).resolve()),
                sandbox_result=sbx,
                status="REJECTED",
                epistemic_ceiling="REJECTED",
                error_codes=[ERR_SANDBOX_VIOLATION],
                machine_checks={"phase": "airgap_mode_guard", "lean_verification_mode": v_mode},
            )
        if has_oci_lean:
            use_oci_lean = True
            cfg = _dc_replace(cfg, prefer_oci=True, require_oci=True, allow_lean_toolchain=False)
        else:
            cfg = _dc_replace(cfg, allow_lean_toolchain=True, prefer_oci=False, require_oci=False)
    domain_input = artifact.get("domain_input") if isinstance(artifact, dict) and isinstance(artifact.get("domain_input"), dict) else {}
    raw_permitted = list(question.get("explicit_permitted_custom_axioms", []))
    untyped_permitted = [
        p for p in raw_permitted
        if ":" not in p or not p.split(":", 1)[0].strip() or not p.split(":", 1)[1].strip()
    ]
    permitted_custom_types = {
        p.split(":", 1)[0].strip(): (
            p.split(":", 1)[1].strip()[len("PP_ALL:") :].strip()
            if p.split(":", 1)[1].strip().startswith("PP_ALL:")
            else p.split(":", 1)[1].strip()
        )
        for p in raw_permitted
        if ":" in p and p.split(":", 1)[0].strip() and p.split(":", 1)[1].strip()
    }
    permitted_custom_names = set(permitted_custom_types.keys())
    allowed_axioms = set(STANDARD_AXIOMS) | permitted_custom_names
    if domain_input.get("requested_axiom_profile") == "CONSTRUCTIVE":
        allowed_axioms = set(permitted_custom_names)

    lean_bin = "lean" if use_oci_lean else _find_lean_bin("lean", cfg.lean_toolchain)
    leanchecker_bin = "leanchecker" if use_oci_lean else _find_lean_bin("leanchecker", cfg.lean_toolchain)
    _lean_bin_p = Path(lean_bin)
    _lc_bin_p = Path(leanchecker_bin)
    if not use_oci_lean and _lean_bin_p.is_file() and _lc_bin_p.is_file():
        engine_bin_sha = sha256_text(
            f"lean_verifier:{sha256_file_stat_cached(Path(__file__).resolve())}|lean:{sha256_file_stat_cached(_lean_bin_p)}|leanchecker:{sha256_file_stat_cached(_lc_bin_p)}"
        )
    elif not use_oci_lean and _lean_bin_p.is_file():
        engine_bin_sha = sha256_file_stat_cached(_lean_bin_p)
    else:
        engine_bin_sha = sha256_file_stat_cached(Path(__file__).resolve())

    # Step 0: Enforce 100% disk-vs-manifest SHA-256 & materialize isolated workspace (closes C2!)
    try:
        staged_dir = verify_and_materialize_artifact(artifact, artifact_root)
    except VerificationError as exc:
        sbx = make_static_reject_sandbox_result(cfg, reason=f"Manifest integrity rejection: {exc.message}")
        return emit_signed_receipt(
            keypair=keypair,
            artifact=artifact,
            engine="lean4-kernel",
            engine_version="4.35.0",
            engine_binary_sha256=engine_bin_sha,
            sandbox_result=sbx,
            status="REJECTED",
            epistemic_ceiling="REJECTED",
            error_codes=[exc.code],
            machine_checks={"phase": "manifest_integrity", "error": exc.message},
        )

    build_out_dir = Path(tempfile.mkdtemp(prefix="plumb_lean_build_"))
    check_tmp = Path(tempfile.mkdtemp(prefix="plumb_lean_chk_"))
    os.chmod(build_out_dir, 0o700)
    os.chmod(check_tmp, 0o700)
    try:
        # Step 1: Build hygiene check + FULL_TARGET declaration_role spoof check (closes C4 Exploit 3!)
        lean_rels, hygiene_errs = _extract_declared_lean_rels(artifact)
        if artifact["closure_role"] == "FULL_TARGET":
            roles = {t["declaration_role"] for t in domain_input["target_declarations"]}
            if not (roles & {"MAIN_CLAIM", "IMPOSSIBILITY_REFUTATION"}):
                hygiene_errs.append(
                    "FULL_TARGET artifact must declare >= 1 MAIN_CLAIM or IMPOSSIBILITY_REFUTATION target "
                    "(cannot spoof closure via DEFINITION_PIN/COUNTEREXAMPLE/HELPER_SUBLEMMA)"
                )

        if hygiene_errs or not lean_rels:
            sbx = make_static_reject_sandbox_result(cfg, reason="Hygiene check rejected untrusted build artifact")
            return emit_signed_receipt(
                keypair=keypair,
                artifact=artifact,
                engine="lean4-kernel",
                engine_version="4.35.0",
                engine_binary_sha256=engine_bin_sha,
                sandbox_result=sbx,
                status="REJECTED",
                epistemic_ceiling="REJECTED",
                error_codes=[ERR_UNTRUSTED_BUILD_ARTIFACT],
                machine_checks={"hygiene_errors": hygiene_errs or ["No .lean proof source files in manifest"]},
            )

        # Determine primary proof file and topologically sort local Lean modules (helpers first, primary last)
        primary_rel = None
        for entry in artifact["artifact_manifest"]["files"]:
            if entry["path"].endswith(".lean") and entry["role"] == "proof" and primary_rel is None:
                primary_rel = entry["path"]
        if primary_rel is None:
            primary_rel = lean_rels[-1]
        lean_rels = _toposort_lean_rels(staged_dir, lean_rels, primary_rel=primary_rel)

        # Step 2: Pre-elaboration gate over ALL staged Lean files (strip comments BEFORE detecting lake imports — closes !)
        local_mod_names = sorted({
            rel[:-5].replace("/", ".") for rel in lean_rels if rel.endswith(".lean")
        })
        shadowing_mods, collision_errors = _validate_local_lean_modules(lean_rels)
        if shadowing_mods or collision_errors:
            reasons_pre: List[str] = []
            if shadowing_mods:
                reasons_pre.append(f"Local module shadows reserved external root: {shadowing_mods}")
            reasons_pre.extend(collision_errors)
            sbx = make_static_reject_sandbox_result(cfg, reason="; ".join(reasons_pre))
            return emit_signed_receipt(
                keypair=keypair,
                artifact=artifact,
                engine="lean4-kernel",
                engine_version="4.35.0",
                engine_binary_sha256=engine_bin_sha,
                sandbox_result=sbx,
                status="REJECTED",
                epistemic_ceiling="REJECTED",
                error_codes=[ERR_META_ELAB_ESCAPE],
                machine_checks={"phase": "pre_elaboration_gate", "reasons": reasons_pre},
            )
        needs_lake_libs = False
        for rel in lean_rels:
            src_txt = (staged_dir / rel).read_text(encoding="utf-8", errors="replace")
            clean_import_src = strip_lean_comments_and_strings(src_txt)
            if re.search(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(?:Mathlib|Checked|Batteries|Aesop|Std)\b", clean_import_src, flags=re.M):
                needs_lake_libs = True

        # Build LEAN_PATH & read-only Lake library allowlist when Mathlib/Checked imports are present
        lake_paths: List[Path] = []
        lake_ro_dirs: List[Path] = []
        if needs_lake_libs:
            lake_paths, lake_ro_dirs = _discover_lake_lean_paths(PLUMB_ROOT)
        for raw_ep in (extra_lean_paths or ()):
            ep_p = Path(raw_ep).resolve()
            if ep_p.is_dir():
                if ep_p not in lake_paths:
                    lake_paths.append(ep_p)
                if ep_p not in lake_ro_dirs:
                    lake_ro_dirs.append(ep_p)

        # Mathlib/Checked imports load thousands of `.olean` modules across compile,
        # leanchecker, exportshard/nanoda, and PlumbInspect; bump default budgets only
        # when lake_libs are needed and caller did not pin an explicit sandbox_config.
        step_cfg = (
            SandboxConfig(
                cpu_limit_sec=max(cfg.cpu_limit_sec, 90),
                wall_timeout_sec=max(cfg.wall_timeout_sec, 120),
                memory_limit_mb=max(cfg.memory_limit_mb, 4096),
                pids_limit=cfg.pids_limit,
                disk_quota_mb=cfg.disk_quota_mb,
                allow_lean_toolchain=cfg.allow_lean_toolchain,
                lean_toolchain=cfg.lean_toolchain,
                extra_readonly_paths=cfg.extra_readonly_paths,
                oci_image=cfg.oci_image,
                prefer_oci=cfg.prefer_oci,
                require_oci=cfg.require_oci,
                allow_uname_hostname=cfg.allow_uname_hostname,
            )
            if (needs_lake_libs and sandbox_config is None)
            else cfg
        )

        # Validate optional in-process TCB bundle from `inspect_lean_targets(..., prepin_only=True, _keep_inproc_tcb_bundle=True)`.
        # Fail-closed on ANY mismatch in mode, binary path, permitted axioms, lean files, lake paths,
        # disk `.lean` SHA-256s, or `.olean` SHA-256s; when valid, skip redundant CST + `lean -o` compile
        # (and `PlumbKernelTcb` if all requested targets/witnesses are already present) while ALWAYS running
        # `PlumbInspect`, `leanchecker`, and `exportshard` + `nanoda_bin` fresh!
        _reused_bundle: Optional[Dict[str, Any]] = None
        if (
            isinstance(_reuse_inproc_tcb_bundle, dict)
            and not use_oci_lean
            and not skip_pre_elab_for_kernel_test
        ):
            try:
                _b = _reuse_inproc_tcb_bundle
                _b_merged = Path(str(_b.get("merged_olean_dir") or ""))
                _b_fshas = _b.get("file_sha256s")
                _b_oshas = _b.get("olean_sha256s")
                if (
                    _b.get("v_mode") == v_mode
                    and _b.get("lean_bin") == str(lean_bin)
                    and not bool(_b.get("has_sorry_warning"))
                    and list(_b.get("permitted_names") or []) == sorted(permitted_custom_names)
                    and list(_b.get("lean_rels") or []) == list(lean_rels)
                    and list(_b.get("lake_paths") or []) == [str(p) for p in lake_paths]
                    and isinstance(_b.get("compile_sbx"), SandboxResult)
                    and isinstance(_b.get("tcb_sbx"), SandboxResult)
                    and isinstance(_b.get("tcb_report"), dict)
                    and _b_merged.is_dir()
                    and isinstance(_b_fshas, dict)
                    and isinstance(_b_oshas, dict)
                    and bool(_b_oshas)
                    and set(_b_fshas.keys()) == set(lean_rels)
                    and all(sha256_file(staged_dir / rel) == _b_fshas[rel] for rel in lean_rels)
                ):
                    _cur_oleans = {
                        o.relative_to(_b_merged).as_posix(): sha256_file(o)
                        for o in sorted(_b_merged.rglob("*.olean"))
                    }
                    if _cur_oleans == _b_oshas:
                        _reused_bundle = _b
            except Exception:
                _reused_bundle = None

        cst_has_safe_local_notation = False
        if _reused_bundle is None and not skip_pre_elab_for_kernel_test and v_mode == "STRICT_STATIC_SANDBOX":
            all_static_codes: List[str] = []
            all_static_reasons: List[str] = []
            for rel in lean_rels:
                src = (staged_dir / rel).read_text(encoding="utf-8", errors="replace")
                c, r = pre_elaboration_gate(src, permitted_custom_axioms=raw_permitted, local_module_names=local_mod_names)
                all_static_codes.extend(c)
                all_static_reasons.extend(r)

            if all_static_codes:
                sbx = make_static_reject_sandbox_result(cfg, reason=f"Pre-elaboration gate rejected: {all_static_reasons[:3]}")
                return emit_signed_receipt(
                    keypair=keypair,
                    artifact=artifact,
                    engine="lean4-kernel",
                    engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha,
                    sandbox_result=sbx,
                    status="REJECTED",
                    epistemic_ceiling="REJECTED",
                    error_codes=unique_error_codes(all_static_codes),
                    machine_checks={"phase": "pre_elaboration_gate", "reasons": all_static_reasons, "exact_target_match_enforced": bool(require_exact_target_match)},
                )

            # Step 2b 2): Real Lean 4.35 CST Pre-Elaboration Parser Gate (`PlumbCstGate.lean`)
            # Runs Lean's OWN parser with ZERO elaboration / ZERO `#eval` / ZERO `run_cmd` execution inside sandbox!
            permitted_names_cst = sorted({
                p.split(":", 1)[0].strip()
                for p in raw_permitted
                if ":" in p and p.split(":", 1)[0].strip() and p.split(":", 1)[1].strip()
            })
            cst_base_cmd, cst_ro_dirs = _resolve_lean_tool_cmd(lean_bin, CST_GATE_LEAN, "plumb_cst_gate")
            cst_file_paths = [(staged_dir / rel).resolve() for rel in lean_rels]
            cst_lp_str = ":".join(str(p) for p in lake_paths) if lake_paths else None
            from engines._lean_cst_pool import run_warm_cst_gate as _run_warm_cst

            _warm_cst = _run_warm_cst(
                cst_base_cmd=cst_base_cmd,
                files=cst_file_paths,
                permitted_axioms=permitted_names_cst,
                local_mods=local_mod_names,
                check_axioms_mode=False,
                full_mathlib_mode=False,
                ro_dirs=[*cst_ro_dirs, *lake_ro_dirs],
                lean_path=cst_lp_str,
                lean_bin=lean_bin,
                config=step_cfg,
            )
            if _warm_cst is not None:
                cst_sbx, _ = _warm_cst
            else:
                cst_cmd = list(cst_base_cmd)
                for p_ax in permitted_names_cst:
                    cst_cmd.extend(["--permitted-axiom", p_ax])
                for lmod in local_mod_names:
                    cst_cmd.extend(["--local-mod", lmod])
                cst_cmd.append("--")
                for fp_c in cst_file_paths:
                    cst_cmd.append(str(fp_c))
                cst_env = {"LEAN_PATH": cst_lp_str} if cst_lp_str else None
                cst_sbx = run_sandboxed(
                    cst_cmd,
                    cwd=staged_dir,
                    config=step_cfg,
                    ephemeral_tmp=check_tmp,
                    allowed_ro_dirs=[staged_dir, *cst_ro_dirs, *lake_ro_dirs],
                    extra_env=cst_env,
                )
            cst_codes: List[str] = []
            cst_reasons: List[str] = []
            if cst_sbx.timed_out:
                cst_codes.append(ERR_TIMEOUT)
                cst_reasons.append("Lean CST pre-elaboration parser timed out")
            elif cst_sbx.escape_violations_detected:
                cst_codes.append(ERR_SANDBOX_VIOLATION)
                cst_reasons.append("Sandbox violation during Lean CST pre-elaboration parsing")
            else:
                try:
                    cst_lines = [ln for ln in cst_sbx.stdout.splitlines() if ln.strip()]
                    cst_json = json.loads(cst_lines[-1]) if cst_lines else None
                    if not isinstance(cst_json, dict) or not isinstance(cst_json.get("files"), list):
                        raise ValueError("Invalid PlumbCstGate JSON output")
                except Exception as exc:
                    cst_codes.append(ERR_META_ELAB_ESCAPE)
                    cst_reasons.append(f"Lean CST gate failed closed: {exc} (rc={cst_sbx.exit_code}, stderr={cst_sbx.stderr[-250:]})")
                else:
                    for fobj in cst_json["files"]:
                        if fobj.get("has_safe_local_notation"):
                            cst_has_safe_local_notation = True
                        if fobj.get("meta_violations") or fobj.get("parse_errors"):
                            _mvs = list(fobj.get("meta_violations") or [])
                            _pes = list(fobj.get("parse_errors") or [])
                            _all_cst_e = _mvs + _pes
                            _is_missing_olean = bool(_all_cst_e) and all(
                                ("cst_import_load_error" in str(x) or "unknown module prefix" in str(x).lower() or ("object file" in str(x).lower() and "does not exist" in str(x).lower()))
                                for x in _all_cst_e
                            )
                            cst_codes.append(ERR_IMPORT_NOT_FOUND if _is_missing_olean else ERR_META_ELAB_ESCAPE)
                            cst_reasons.extend(_mvs)
                            cst_reasons.extend(_pes)
                        if fobj.get("sorry_violations"):
                            cst_codes.append(ERR_SORRY_OR_AXIOM)
                            cst_reasons.extend(fobj.get("sorry_violations") or [])
                        if fobj.get("junk_violations"):
                            cst_codes.append(ERR_JUNK_VALUE_EXPLOIT)
                            cst_reasons.extend(fobj.get("junk_violations") or [])
                    if not cst_json.get("ok") and not cst_codes:
                        cst_codes.append(ERR_META_ELAB_ESCAPE)
                        cst_reasons.append("Lean CST gate returned ok=false")

            if cst_codes:
                return emit_signed_receipt(
                    keypair=keypair,
                    artifact=artifact,
                    engine="lean4-kernel",
                    engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha,
                    sandbox_result=cst_sbx,
                    status="SANDBOX_VIOLATION" if ERR_SANDBOX_VIOLATION in cst_codes else ("TIMEOUT" if ERR_TIMEOUT in cst_codes else "REJECTED"),
                    epistemic_ceiling="REJECTED",
                    error_codes=unique_error_codes(cst_codes),
                    machine_checks={
                        "phase": "lean_cst_pre_elab_gate",
                        "reasons": cst_reasons,
                        "exit_code": cst_sbx.exit_code,
                        "timed_out": cst_sbx.timed_out,
                        "cpu_rlimit_exceeded": cst_sbx.cpu_rlimit_exceeded,
                        "escape_violations_detected": list(cst_sbx.escape_violations_detected),
                        "exact_target_match_enforced": bool(require_exact_target_match),
                    },
                )

        if _reused_bundle is None and not skip_pre_elab_for_kernel_test and v_mode == "AIRGAPPED_OCI_KERNEL":
            # Air-gapped kernel mode allows full `import Mathlib`, `Aesop`, `Std`, and standard Mathlib notation,
            # while enforcing homoglyph/bidi checks AND zero-elaboration `PlumbCstGate --full-mathlib-mode`
            # BEFORE elaboration so `unsafe`, `@[extern]`, `@[implemented_by]`, `@[csimp]`, `#eval`, `run_cmd`,
            # `by_elab`, `sorry`, `native_decide`, unauthorized `axiom`, and `Lean`/`Lake`/`System`/`IO` never execute!
            airgap_homo: List[str] = []
            airgap_bad: List[str] = []
            for rel in lean_rels:
                raw_s = (staged_dir / rel).read_text(encoding="utf-8", errors="replace")
                airgap_homo.extend(check_homoglyphs_and_bidi(raw_s))
                clean_s = strip_lean_comments_and_strings(raw_s)
                for m_imp in re.finditer(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", clean_s, flags=re.M):
                    mod = m_imp.group(1)
                    if (
                        mod.split(".")[0] in ("Lean", "Lake", "System", "ProofWidgets", "Plausible", "Qq")
                        or mod.startswith(("Init.System", "Init.Data.IO", "Init.Internal"))
                        or mod == "Std"
                        or (
                            mod.startswith("Std.")
                            and not any(
                                mod == p or mod.startswith(p + ".")
                                for p in ("Std.Data", "Std.Sat", "Std.Classes", "Std.Tactic", "Std.Do", "Std.WP")
                            )
                        )
                        or mod == "Mathlib.Tactic.RunCmd" or mod.startswith("Mathlib.Tactic.RunCmd.")
                        or mod == "Mathlib.Tactic.Eval" or mod.startswith("Mathlib.Tactic.Eval.")
                        or mod == "Mathlib.Tactic.Widget" or mod.startswith("Mathlib.Tactic.Widget.")
                        or mod == "Batteries.Tactic.OpenPrivate" or mod.startswith("Batteries.Tactic.OpenPrivate.")
                        or mod == "Batteries.Tactic.Lint" or mod.startswith("Batteries.Tactic.Lint.")
                        or mod == "Batteries.CodeAction" or mod.startswith("Batteries.CodeAction.")
                    ):
                        airgap_bad.append(f"Forbidden system/compiler/IO import in AIRGAPPED_OCI_KERNEL mode: {mod}")
                if re.search(
                    r"(?:^|[\s(\[{;,])(?:#eval|#reduce|sudo_set_option|run_cmd|run_elab|by_elab|initialize|builtin_initialize|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b"
                    r"|(?<![A-Za-z0-9_])eval%(?![A-Za-z0-9_])"
                    r"|debug\.skipKernelTC|debug\.byAsSorry|debug\.proofAsSorry|debug\.terminalTacticsAsSorry",
                    clean_s,
                ):
                    airgap_bad.append(f"Forbidden compile-time meta execution command or unsafe kernel option in {rel}")
            if airgap_homo or airgap_bad:
                ec_ag: List[str] = []
                if airgap_homo:
                    ec_ag.append(ERR_HOMOGLYPH_OR_NOTATION_SPOOF)
                if airgap_bad:
                    ec_ag.append(ERR_META_ELAB_ESCAPE)
                sbx = make_static_reject_sandbox_result(cfg, reason="; ".join((airgap_homo + airgap_bad)[:3]))
                return emit_signed_receipt(
                    keypair=keypair,
                    artifact=artifact,
                    engine="lean4-kernel",
                    engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha,
                    sandbox_result=sbx,
                    status="REJECTED",
                    epistemic_ceiling="REJECTED",
                    error_codes=unique_error_codes(ec_ag),
                    machine_checks={"phase": "airgap_import_guard", "lean_verification_mode": v_mode, "reasons": airgap_homo + airgap_bad},
                )

            permitted_names_ag = sorted({
                p.split(":", 1)[0].strip()
                for p in raw_permitted
                if ":" in p and p.split(":", 1)[0].strip() and p.split(":", 1)[1].strip()
            })
            if use_oci_lean:
                cst_ag_base, cst_ag_ro = ["plumb_cst_gate"], []
            else:
                cst_ag_base, cst_ag_ro = _resolve_lean_tool_cmd(lean_bin, CST_GATE_LEAN, "plumb_cst_gate")
            cst_ag_lp_str = None if use_oci_lean else (":".join(str(p) for p in lake_paths) if lake_paths else None)
            _warm_ag = None
            if not use_oci_lean:
                from engines._lean_cst_pool import run_warm_cst_gate as _run_warm_cst_ag

                _warm_ag = _run_warm_cst_ag(
                    cst_base_cmd=cst_ag_base,
                    files=[(staged_dir / rel).resolve() for rel in lean_rels],
                    permitted_axioms=permitted_names_ag,
                    local_mods=local_mod_names,
                    check_axioms_mode=False,
                    full_mathlib_mode=True,
                    ro_dirs=[*cst_ag_ro, *lake_ro_dirs],
                    lean_path=cst_ag_lp_str,
                    lean_bin=lean_bin,
                    config=step_cfg,
                )
            if _warm_ag is not None:
                cst_ag_sbx, _ = _warm_ag
            else:
                cst_ag_cmd = [*cst_ag_base, "--full-mathlib-mode"]
                for p_ax in permitted_names_ag:
                    cst_ag_cmd.extend(["--permitted-axiom", p_ax])
                for lmod in local_mod_names:
                    cst_ag_cmd.extend(["--local-mod", lmod])
                cst_ag_cmd.append("--")
                for rel in lean_rels:
                    cst_ag_cmd.append(f"/work/{rel}" if use_oci_lean else str((staged_dir / rel).resolve()))
                cst_ag_env = {"LEAN_PATH": cst_ag_lp_str} if cst_ag_lp_str else None
                cst_ag_sbx = run_sandboxed(
                    cst_ag_cmd,
                    cwd=staged_dir,
                    config=step_cfg,
                    ephemeral_tmp=None if use_oci_lean else check_tmp,
                    allowed_ro_dirs=None if use_oci_lean else [staged_dir, *cst_ag_ro, *lake_ro_dirs],
                    extra_env=cst_ag_env,
                )
            ag_codes: List[str] = []
            ag_reasons: List[str] = []
            if cst_ag_sbx.timed_out:
                ag_codes.append(ERR_TIMEOUT)
                ag_reasons.append("Lean CST gate timed out in AIRGAPPED_OCI_KERNEL mode")
            elif cst_ag_sbx.escape_violations_detected:
                ag_codes.append(ERR_SANDBOX_VIOLATION)
                ag_reasons.append("Sandbox violation during AIRGAPPED_OCI_KERNEL CST parsing")
            else:
                try:
                    ag_lines = [ln for ln in cst_ag_sbx.stdout.splitlines() if ln.strip()]
                    ag_json = json.loads(ag_lines[-1]) if ag_lines else None
                    if not isinstance(ag_json, dict) or not isinstance(ag_json.get("files"), list):
                        raise ValueError("Invalid PlumbCstGate JSON output")
                except Exception as exc:
                    ag_codes.append(ERR_META_ELAB_ESCAPE)
                    ag_reasons.append(f"Lean CST gate failed closed in AIRGAPPED_OCI_KERNEL mode: {exc}")
                else:
                    for fobj in ag_json["files"]:
                        if fobj.get("meta_violations"):
                            ag_codes.append(ERR_META_ELAB_ESCAPE)
                            ag_reasons.extend(fobj.get("meta_violations") or [])
                        if fobj.get("sorry_violations"):
                            ag_codes.append(ERR_SORRY_OR_AXIOM)
                            ag_reasons.extend(fobj.get("sorry_violations") or [])
                        if fobj.get("junk_violations"):
                            ag_codes.append(ERR_JUNK_VALUE_EXPLOIT)
                            ag_reasons.extend(fobj.get("junk_violations") or [])
            if ag_codes:
                return emit_signed_receipt(
                    keypair=keypair,
                    artifact=artifact,
                    engine="lean4-kernel",
                    engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha,
                    sandbox_result=cst_ag_sbx,
                    status="SANDBOX_VIOLATION" if ERR_SANDBOX_VIOLATION in ag_codes else ("TIMEOUT" if ERR_TIMEOUT in ag_codes else "REJECTED"),
                    epistemic_ceiling="REJECTED",
                    error_codes=unique_error_codes(ag_codes),
                    machine_checks={"phase": "airgap_cst_pre_elab_gate", "lean_verification_mode": v_mode, "reasons": ag_reasons},
                )

        # Step 3: Compile ALL Lean files inside strict (deny default) zero-network OS sandbox.
        # Keep `staged_dir` AND previously compiled `.olean` dirs strictly READ-ONLY during each compile step!
        ordered_leans = list(lean_rels)
        compiled_mods: List[str] = []
        merged_olean_dir = build_out_dir / "merged"
        merged_olean_dir.mkdir(parents=True, exist_ok=True)
        os.chmod(merged_olean_dir, 0o700)
        merged_seen_lower: set[str] = set()
        compile_sbx: Optional[SandboxResult] = None

        if _reused_bundle is not None:
            _src_merged = Path(str(_reused_bundle["merged_olean_dir"]))
            for _rel_o in sorted(_reused_bundle["olean_sha256s"].keys()):
                _src_o = _src_merged / _rel_o
                _dst_o = merged_olean_dir / _rel_o
                _dst_o.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(_src_o, _dst_o)
            compiled_mods = list(_reused_bundle["compiled_mods"])
            compile_sbx = _reused_bundle["compile_sbx"]
        else:
          for idx, rel in enumerate(ordered_leans):
            stem = Path(rel).with_suffix("")
            mod_name = ".".join(stem.parts)
            compiled_mods.append(mod_name)
            step_dir = build_out_dir / f"m{idx}"
            step_dir.mkdir(parents=True, exist_ok=True)
            os.chmod(step_dir, 0o700)
            out_o = step_dir / stem.with_suffix(".olean")
            out_o.parent.mkdir(parents=True, exist_ok=True)
            if use_oci_lean:
                # Copy previously compiled local `.olean` files into staged_dir so the container `/work`
                # sees local imports cleanly without host-only bind mounts (`allowed_ro_dirs=()`).
                for prev_o in merged_olean_dir.rglob("*.olean"):
                    rel_po = prev_o.relative_to(merged_olean_dir)
                    dst_po = staged_dir / rel_po
                    if not dst_po.exists():
                        dst_po.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(prev_o, dst_po)
                step_lean_path = _make_oci_lean_path("/work:/out", step_cfg.oci_image)
                _lean_cmd = [lean_bin]
                _lean_threads = os.environ.get("OPENCLOSE_LEAN_THREADS", "").strip()
                if _lean_threads.isdigit() and int(_lean_threads) >= 1:
                    _lean_cmd.extend(["-j", _lean_threads])
                _lean_cmd.extend(["-o", f"/out/{stem.with_suffix('.olean').as_posix()}", f"/work/{rel}"])
                _compile_ro_dirs: Sequence[Path] = ()
            else:
                step_lean_path = ":".join(
                    [str(merged_olean_dir), str(step_dir), str(staged_dir)] + [str(p) for p in lake_paths]
                )
                _lean_threads = os.environ.get("OPENCLOSE_LEAN_THREADS", "").strip()
                _lean_cmd = [lean_bin]
                if _lean_threads.isdigit() and int(_lean_threads) >= 1:
                    _lean_cmd.extend(["-j", _lean_threads])
                _lean_cmd.extend(["-o", str(out_o), str(staged_dir / rel)])
                _compile_ro_dirs = [staged_dir, merged_olean_dir, *lake_ro_dirs]
            compile_sbx = run_sandboxed(
                _lean_cmd,
                cwd=staged_dir,
                config=step_cfg,
                ephemeral_tmp=step_dir,
                allowed_ro_dirs=_compile_ro_dirs,
                extra_env={"LEAN_PATH": step_lean_path},
            )
            # Verify step_dir produced ONLY its single expected `.olean` file (zero cross-module shadowing!)
            produced_files = [p.resolve() for p in step_dir.rglob("*") if p.is_file() or p.is_symlink()]
            unexpected_files = [p for p in produced_files if p != out_o.resolve()]
            if unexpected_files:
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine="lean4-kernel", engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha, sandbox_result=compile_sbx,
                    status="SANDBOX_VIOLATION", epistemic_ceiling="REJECTED", error_codes=[ERR_SANDBOX_VIOLATION],
                    machine_checks={"phase": "lean_compile_unexpected_output", "file": rel, "unexpected": [str(u.name) for u in unexpected_files]},
                )
            if out_o.is_file():
                rel_o_key = stem.with_suffix(".olean").as_posix().lower()
                merged_o = merged_olean_dir / stem.with_suffix(".olean")
                if rel_o_key in merged_seen_lower or merged_o.exists():
                    return emit_signed_receipt(
                        keypair=keypair, artifact=artifact, engine="lean4-kernel", engine_version="4.35.0",
                        engine_binary_sha256=engine_bin_sha, sandbox_result=compile_sbx,
                        status="REJECTED", epistemic_ceiling="REJECTED", error_codes=[ERR_META_ELAB_ESCAPE],
                        machine_checks={"phase": "lean_compile_module_collision", "file": rel, "olean": str(stem.with_suffix(".olean"))},
                    )
                merged_seen_lower.add(rel_o_key)
                merged_o.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(out_o, merged_o)
            if compile_sbx.timed_out:
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine="lean4-kernel", engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha, sandbox_result=compile_sbx,
                    status="TIMEOUT", epistemic_ceiling="REJECTED", error_codes=[ERR_TIMEOUT],
                    machine_checks={
                        "phase": "lean_compile",
                        "file": rel,
                        "exit_code": compile_sbx.exit_code,
                        "timed_out": compile_sbx.timed_out,
                        "cpu_rlimit_exceeded": compile_sbx.cpu_rlimit_exceeded,
                        "escape_violations_detected": list(compile_sbx.escape_violations_detected),
                    },
                )
            if compile_sbx.escape_violations_detected:
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine="lean4-kernel", engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha, sandbox_result=compile_sbx,
                    status="SANDBOX_VIOLATION", epistemic_ceiling="REJECTED", error_codes=[ERR_SANDBOX_VIOLATION],
                    machine_checks={
                        "phase": "lean_compile",
                        "file": rel,
                        "exit_code": compile_sbx.exit_code,
                        "timed_out": compile_sbx.timed_out,
                        "cpu_rlimit_exceeded": compile_sbx.cpu_rlimit_exceeded,
                        "escape_violations_detected": list(compile_sbx.escape_violations_detected),
                        "stderr_tail": compile_sbx.stderr[-400:],
                    },
                )
            if compile_sbx.exit_code != 0 or "declaration uses 'sorry'" in compile_sbx.stdout + compile_sbx.stderr:
                err_c = [ERR_SORRY_OR_AXIOM] if "sorry" in (compile_sbx.stdout + compile_sbx.stderr) else [ERR_TARGET_MISMATCH]
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine="lean4-kernel", engine_version="4.35.0",
                    engine_binary_sha256=engine_bin_sha, sandbox_result=compile_sbx,
                    status="REJECTED", epistemic_ceiling="REJECTED", error_codes=err_c,
                    machine_checks={
                        "phase": "lean_compile", "file": rel,
                        "stdout_tail": compile_sbx.stdout[-500:], "stderr_tail": compile_sbx.stderr[-500:],
                    },
                )

        assert compile_sbx is not None
        primary_mod = compiled_mods[-1]
        lean_path_str = ":".join(
            [str(merged_olean_dir), str(staged_dir)] + [str(p) for p in lake_paths]
        )
        readonly_check_dirs = [staged_dir, merged_olean_dir, *lake_ro_dirs]

        # Step 4: Independent 2nd (`leanchecker`) & 3rd (`exportshard` + Rust `nanoda_bin`) kernel replays.
        # Soundness invariant: ALL 3 kernels (`lean`, `leanchecker`, `nanoda_bin`) MUST pass unconditionally
        # before ANY `VERIFIED` receipt is EVER emitted (including Mathlib/Checked builds — closes H-01, 4!).
        # For normal builds (`skip_pre_elab_for_kernel_test=False`), run fast `PlumbInspect` (`trustLevel := 0`)
        # first so semantically-rejected artifacts (vacuity/div0/unused-hyp/target-mismatch) fail closed immediately,
        # then run `leanchecker` and `exportshard + nanoda_bin` concurrently before emitting any `VERIFIED` receipt!
        # For direct kernel tests (`skip_pre_elab_for_kernel_test=True`), run both eagerly right after `lean` compile.
        lc_sbx: Optional[SandboxResult] = None
        leanchecker_passed: bool = False
        nanoda_passed: bool = False
        nanoda_skipped_reason: Optional[str] = None
        try:
            if use_oci_lean:
                nanoda_bin_p = Path("nanoda_bin")
                exportshard_p = Path("exportshard")
            else:
                nanoda_bin_p = find_pinned_tool_binary("nanoda_bin")
                exportshard_p = find_pinned_tool_binary("exportshard")
        except VerificationError as exc_nd_pin:
            sbx_missing = make_static_reject_sandbox_result(
                cfg,
                reason=f"Independent 3rd kernel toolchain (`nanoda_bin` / `exportshard`) failed SHA-256 verification: {exc_nd_pin.message}",
            )
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="nanoda", engine_version="8de7e0c4",
                engine_binary_sha256=engine_bin_sha, sandbox_result=sbx_missing,
                status="REJECTED", epistemic_ceiling="REJECTED",
                error_codes=[ERR_TOOLCHAIN_MISMATCH],
                machine_checks={"phase": "nanoda_toolchain_required", "nanoda_passed": False, "error": exc_nd_pin.message},
            )
        has_heavy_compiler_import = any(
            re.search(
                r"^\s*(?:public\s+|private\s+|meta\s+)?import\s+(?:Lean|Lake)(?:\b|\.)",
                (staged_dir / rel).read_text(encoding="utf-8", errors="replace"),
                re.MULTILINE,
            )
            for rel in lean_rels
        )
        heavy_nanoda_env = needs_lake_libs or has_heavy_compiler_import
        nanoda_cfg = SandboxConfig(
            cpu_limit_sec=max(step_cfg.cpu_limit_sec, 90 if heavy_nanoda_env else step_cfg.cpu_limit_sec),
            wall_timeout_sec=max(step_cfg.wall_timeout_sec, 120 if heavy_nanoda_env else step_cfg.wall_timeout_sec),
            memory_limit_mb=max(step_cfg.memory_limit_mb, 4096 if heavy_nanoda_env else step_cfg.memory_limit_mb),
            pids_limit=step_cfg.pids_limit,
            disk_quota_mb=step_cfg.disk_quota_mb,
            allow_lean_toolchain=step_cfg.allow_lean_toolchain,
            lean_toolchain=step_cfg.lean_toolchain,
            extra_readonly_paths=step_cfg.extra_readonly_paths,
            oci_image=step_cfg.oci_image,
            prefer_oci=step_cfg.prefer_oci,
            require_oci=step_cfg.require_oci,
            allow_uname_hostname=step_cfg.allow_uname_hostname,
        )

        def _run_leanchecker_second_kernel() -> Tuple[Optional[SandboxResult], Optional[Dict[str, Any]]]:
            lc_tmp = check_tmp / "lc_tmp"
            lc_tmp.mkdir(parents=True, exist_ok=True)
            if use_oci_lean:
                for prev_o in merged_olean_dir.rglob("*.olean"):
                    rel_po = prev_o.relative_to(merged_olean_dir)
                    dst_po = staged_dir / rel_po
                    if not dst_po.exists():
                        dst_po.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(prev_o, dst_po)
            last_lc: Optional[SandboxResult] = None
            for m in compiled_mods:
                cur_lc = run_sandboxed(
                    [leanchecker_bin, m],
                    cwd=staged_dir,
                    config=step_cfg,
                    ephemeral_tmp=lc_tmp,
                    allowed_ro_dirs=() if use_oci_lean else readonly_check_dirs,
                    extra_env={"LEAN_PATH": _make_oci_lean_path("/work", step_cfg.oci_image) if use_oci_lean else lean_path_str},
                )
                last_lc = cur_lc
                if cur_lc.timed_out or cur_lc.exit_code != 0 or cur_lc.escape_violations_detected:
                    return last_lc, emit_signed_receipt(
                        keypair=keypair, artifact=artifact, engine="lean4checker", engine_version="4.35.0",
                        engine_binary_sha256=engine_bin_sha, sandbox_result=cur_lc,
                        status="SANDBOX_VIOLATION" if cur_lc.escape_violations_detected else ("TIMEOUT" if cur_lc.timed_out else "REJECTED"),
                        epistemic_ceiling="REJECTED",
                        error_codes=[ERR_SANDBOX_VIOLATION if cur_lc.escape_violations_detected else (ERR_TIMEOUT if cur_lc.timed_out else ERR_SORRY_OR_AXIOM)],
                        machine_checks={
                            "phase": "leanchecker_replay",
                            "module": m,
                            "exit_code": cur_lc.exit_code,
                            "timed_out": cur_lc.timed_out,
                            "cpu_rlimit_exceeded": cur_lc.cpu_rlimit_exceeded,
                            "escape_violations_detected": list(cur_lc.escape_violations_detected),
                            "stdout_tail": cur_lc.stdout[-400:],
                            "stderr_tail": cur_lc.stderr[-400:],
                        },
                    )
            return last_lc, None

        nanoda_decls_checked: int = 0
        nanoda_elapsed_sec: float = 0.0
        nanoda_modules_checked: List[str] = []

        # Compute minimal local DAG sinks + target-defining modules across compiled modules:
        # `ShardMain.lean:74-105` (`emitShard`) recursively exports the full proof + type DAG
        # (`type.getUsedConstants` + `value.getUsedConstants`) across ALL imported modules regardless
        # of root namespace, so exporting every true local DAG sink covers every constant transitively
        # used by any sink module, while `extra_target_mods` ensures any target declared directly in
        # an imported helper module (even if unreferenced by a sink) is also exported and checked.
        local_mod_set = set(compiled_mods)
        locally_imported_mods: Set[str] = set()
        for rel in lean_rels:
            importer_mod = rel[:-5].replace("/", ".") if rel.endswith(".lean") else ""
            stxt = strip_lean_comments_and_strings((staged_dir / rel).read_text(encoding="utf-8", errors="replace"))
            for m_imp in re.finditer(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", stxt, re.M):
                iname = m_imp.group(1)
                if iname in local_mod_set and iname != importer_mod:
                    locally_imported_mods.add(iname)
        nanoda_sink_set: Set[str] = {m for m in compiled_mods if m not in locally_imported_mods}
        if not nanoda_sink_set and compiled_mods:
            nanoda_sink_set = set(compiled_mods)
        extra_target_mods: Set[str] = set()

        def _run_nanoda_third_kernel(mods_override: Optional[List[str]] = None) -> Optional[Dict[str, Any]]:
            nonlocal nanoda_decls_checked, nanoda_elapsed_sec, nanoda_modules_checked
            import time as _t_nd
            nd_t0 = _t_nd.monotonic()
            nd_tmp = check_tmp / "nd_tmp"
            nd_tmp.mkdir(parents=True, exist_ok=True)
            if use_oci_lean:
                for prev_o in merged_olean_dir.rglob("*.olean"):
                    rel_po = prev_o.relative_to(merged_olean_dir)
                    dst_po = staged_dir / rel_po
                    if not dst_po.exists():
                        dst_po.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(prev_o, dst_po)
            exportshard_sha = engine_bin_sha if use_oci_lean else sha256_file_stat_cached(exportshard_p)
            nanoda_bin_sha = engine_bin_sha if use_oci_lean else sha256_file_stat_cached(nanoda_bin_p)
            last_nd_sbx: Optional[SandboxResult] = None
            eff_nanoda_mods = list(mods_override) if mods_override is not None else ([m for m in compiled_mods if m in nanoda_sink_set or m in extra_target_mods] or list(compiled_mods))
            for mod_idx, m in enumerate(eff_nanoda_mods):
                assumed_arg = f"/out/_nanoda_assumed_{mod_idx}.txt" if use_oci_lean else str(nd_tmp / f"_nanoda_assumed_{mod_idx}.txt")
                exp_sbx = run_sandboxed(
                    [str(exportshard_p), m, "0", "1", assumed_arg],
                    cwd=staged_dir if use_oci_lean else nd_tmp,
                    config=nanoda_cfg,
                    ephemeral_tmp=nd_tmp,
                    allowed_ro_dirs=() if use_oci_lean else readonly_check_dirs,
                    extra_env={"LEAN_PATH": _make_oci_lean_path("/work", step_cfg.oci_image) if use_oci_lean else lean_path_str},
                )
                last_nd_sbx = exp_sbx
                if exp_sbx.timed_out or exp_sbx.exit_code != 0 or exp_sbx.escape_violations_detected or not exp_sbx.stdout.strip():
                    return emit_signed_receipt(
                        keypair=keypair, artifact=artifact, engine="nanoda", engine_version="5a9a355d",
                        engine_binary_sha256=exportshard_sha, sandbox_result=exp_sbx,
                        status="SANDBOX_VIOLATION" if exp_sbx.escape_violations_detected else ("TIMEOUT" if exp_sbx.timed_out else "REJECTED"),
                        epistemic_ceiling="REJECTED",
                        error_codes=[ERR_SANDBOX_VIOLATION if exp_sbx.escape_violations_detected else (ERR_TIMEOUT if exp_sbx.timed_out else ERR_SORRY_OR_AXIOM)],
                        machine_checks={
                            "phase": "exportshard_fail_closed",
                            "module": m,
                            "exit_code": exp_sbx.exit_code,
                            "timed_out": exp_sbx.timed_out,
                            "cpu_rlimit_exceeded": exp_sbx.cpu_rlimit_exceeded,
                            "escape_violations_detected": list(exp_sbx.escape_violations_detected),
                            "stderr_tail": exp_sbx.stderr[-400:],
                        },
                    )
                exp_file = nd_tmp / f"_nanoda_export_{mod_idx}.txt"
                exp_file.write_text(exp_sbx.stdout, encoding="utf-8")
                _nd_threads = 1 if os.environ.get("OPENCLOSE_LEAN_THREADS", "").strip() == "1" else 2
                ncfg = {
                    "export_file_path": f"/work/{exp_file.name}" if use_oci_lean else str(exp_file),
                    "use_stdin": False,
                    "permitted_axioms": sorted(allowed_axioms),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                    "num_threads": _nd_threads,
                }
                ncfg_p = nd_tmp / f"_nanoda_cfg_{mod_idx}.json"
                ncfg_p.write_text(json.dumps(ncfg), encoding="utf-8")
                nd_sbx = run_sandboxed(
                    [str(nanoda_bin_p), f"/work/{ncfg_p.name}" if use_oci_lean else str(ncfg_p)],
                    cwd=nd_tmp,
                    config=nanoda_cfg,
                    ephemeral_tmp=nd_tmp,
                )
                last_nd_sbx = nd_sbx
                if nd_sbx.timed_out or nd_sbx.exit_code != 0 or nd_sbx.escape_violations_detected:
                    return emit_signed_receipt(
                        keypair=keypair, artifact=artifact, engine="nanoda", engine_version="8de7e0c4",
                        engine_binary_sha256=nanoda_bin_sha, sandbox_result=nd_sbx,
                        status="SANDBOX_VIOLATION" if nd_sbx.escape_violations_detected else ("TIMEOUT" if nd_sbx.timed_out else "REJECTED"),
                        epistemic_ceiling="REJECTED",
                        error_codes=[ERR_SANDBOX_VIOLATION if nd_sbx.escape_violations_detected else (ERR_TIMEOUT if nd_sbx.timed_out else ERR_SORRY_OR_AXIOM)],
                        machine_checks={
                            "phase": "nanoda_independent_kernel",
                            "module": m,
                            "exit_code": nd_sbx.exit_code,
                            "timed_out": nd_sbx.timed_out,
                            "cpu_rlimit_exceeded": nd_sbx.cpu_rlimit_exceeded,
                            "escape_violations_detected": list(nd_sbx.escape_violations_detected),
                            "stdout_tail": nd_sbx.stdout[-400:],
                            "stderr_tail": nd_sbx.stderr[-400:],
                        },
                    )
                nanoda_modules_checked.append(m)
                m_cnt = re.search(r"(\d+)\s+(?:declar|constant)", nd_sbx.stdout + " " + nd_sbx.stderr, re.I)
                if m_cnt and int(m_cnt.group(1)) > 0:
                    nanoda_decls_checked += int(m_cnt.group(1))
                else:
                    # Count Lean 4.35 NDJSON exported constant declarations (`{"in": ...}` / `#DEF` / `#THM`)
                    nanoda_decls_checked += sum(
                        1 for ln in exp_sbx.stdout.splitlines()
                        if ln.startswith(("#DEF", "#THM", "#AX", "#IND", "#QUOT"))
                        or (ln.startswith("{") and ('"in":' in ln or '"ax":' in ln or '"ind":' in ln or '"quot":' in ln))
                    )
            if nanoda_decls_checked <= 0 and domain_input.get("target_declarations"):
                sbx_z = last_nd_sbx or make_static_reject_sandbox_result(cfg, reason="nanoda checked 0 declarations")
                return emit_signed_receipt(
                    keypair=keypair, artifact=artifact, engine="nanoda", engine_version="8de7e0c4",
                    engine_binary_sha256=nanoda_bin_sha, sandbox_result=sbx_z,
                    status="REJECTED", epistemic_ceiling="REJECTED",
                    error_codes=[ERR_UNTRUSTED_BUILD_ARTIFACT],
                    machine_checks={
                        "phase": "nanoda_zero_declarations_fail_closed",
                        "modules": nanoda_modules_checked,
                        "nanoda_decls_checked": nanoda_decls_checked,
                    },
                )
            nanoda_elapsed_sec = round(_t_nd.monotonic() - nd_t0, 3)
            return None

        if skip_pre_elab_for_kernel_test and eager_third_kernel_for_test:
            if not heavy_nanoda_env:
                import concurrent.futures as _cf_k23_skip
                with _cf_k23_skip.ThreadPoolExecutor(max_workers=2) as _k23_skip_pool:
                    _f_lc_s = _k23_skip_pool.submit(_run_leanchecker_second_kernel)
                    _f_nd_s = _k23_skip_pool.submit(_run_nanoda_third_kernel)
                    lc_sbx, lc_fail = _f_lc_s.result()
                    nd_fail = _f_nd_s.result()
                if lc_fail is not None:
                    return lc_fail
                leanchecker_passed = True
                if nd_fail is not None:
                    return nd_fail
                nanoda_passed = True
            else:
                lc_sbx, lc_fail = _run_leanchecker_second_kernel()
                if lc_fail is not None:
                    return lc_fail
                leanchecker_passed = True

        # Step 5a (Authoritative Soundness TCB): Zero-unsafe ~260-LOC `PlumbKernelTcb` (`trustLevel := 0`,
        # `loadExts := false`, 0 `unsafe`, 0 `unsafeCast`, 0 `enableInitializersExecution`) extracts
        # authoritative kernel types, axioms, `.olean` imports/extensions, and closure Merkle hashes.
        # Pass `<PrimaryModule>` FIRST (`modNames.headD`) followed by helper modules!
        ordered_inspect_mods = [primary_mod] + [m for m in compiled_mods if m != primary_mod]
        insp_scope_args: List[str] = []
        if v_mode == "AIRGAPPED_OCI_KERNEL":
            insp_scope_args.append("--allow-full-mathlib")
        if cst_has_safe_local_notation and not skip_pre_elab_for_kernel_test:
            insp_scope_args.append("--allow-local-notation")
        for _td in domain_input.get("target_declarations", []):
            _tfqn = str(_td.get("fully_qualified_name") or "").strip()
            if _tfqn:
                insp_scope_args.extend(["--target", _tfqn])
        for _nvw in domain_input.get("non_vacuity_witnesses", []):
            _wdecl = str(_nvw.get("witness_declaration") or "").strip()
            if _wdecl:
                insp_scope_args.extend(["--witness", _wdecl])
        for _ncw in domain_input.get("necessity_witnesses", []):
            _wdecl = str(_ncw.get("witness_declaration") or "").strip()
            if _wdecl:
                insp_scope_args.extend(["--witness", _wdecl])

        if use_oci_lean:
            for prev_o in merged_olean_dir.rglob("*.olean"):
                rel_po = prev_o.relative_to(merged_olean_dir)
                dst_po = staged_dir / rel_po
                if not dst_po.exists():
                    dst_po.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(prev_o, dst_po)
            tcb_base_cmd, tcb_ro_dirs = ["plumb_kernel_tcb"], []
            insp_base_cmd, insp_ro_dirs = ["plumb_inspect"], []
        else:
            tcb_base_cmd, tcb_ro_dirs = _resolve_lean_tool_cmd(lean_bin, KERNEL_TCB_LEAN, "plumb_kernel_tcb")
            insp_base_cmd, insp_ro_dirs = _resolve_lean_tool_cmd(lean_bin, INSPECT_LEAN, "plumb_inspect")

        # Run independent `PlumbKernelTcb` (authoritative TCB) and `PlumbInspect` (vacuity/necessity linter)
        # concurrently in a 2-way wave (benchmarks show 2-way avoids Mathlib `.olean` memory-bandwidth
        # thrashing vs 4-way on laptops, cutting wall time by ~10s!).
        # When `_reused_bundle` already ran `PlumbKernelTcb` over these exact verified `.olean` files
        # and contains every requested target + witness declaration with zero meta_code_violations,
        # reuse `tcb_sbx`/`tcb_report` and run only `PlumbInspect`!
        _can_reuse_tcb = False
        if _reused_bundle is not None:
            _b_tcb_rep = _reused_bundle.get("tcb_report") or {}
            _b_tcb_decls = _b_tcb_rep.get("declarations") or {}
            if not _b_tcb_rep.get("meta_code_violations") and isinstance(_b_tcb_decls, dict):
                _needed_names = [
                    str(_td.get("fully_qualified_name") or "").strip()
                    for _td in domain_input.get("target_declarations", [])
                    if str(_td.get("fully_qualified_name") or "").strip()
                ] + [
                    str(_w.get("witness_declaration") or "").strip()
                    for _w in (list(domain_input.get("non_vacuity_witnesses", [])) + list(domain_input.get("necessity_witnesses", [])))
                    if str(_w.get("witness_declaration") or "").strip()
                ]
                if all(_match_declaration(_b_tcb_decls, _nn, primary_mod) is not None for _nn in _needed_names):
                    _can_reuse_tcb = True

        tcb_tmp = check_tmp / "tcb_tmp"
        insp_tmp = check_tmp / "insp_tmp"
        tcb_tmp.mkdir(parents=True, exist_ok=True)
        insp_tmp.mkdir(parents=True, exist_ok=True)
        _eff_lp_tcb_insp = _make_oci_lean_path("/work", step_cfg.oci_image) if use_oci_lean else lean_path_str

        if _can_reuse_tcb and _reused_bundle is not None:
            tcb_sbx = _reused_bundle["tcb_sbx"]
            insp_sbx = run_sandboxed(
                [*insp_base_cmd, *insp_scope_args, "--", *ordered_inspect_mods],
                cwd=staged_dir,
                config=step_cfg,
                ephemeral_tmp=insp_tmp,
                allowed_ro_dirs=() if use_oci_lean else [INSPECT_LEAN.parent, *insp_ro_dirs, *readonly_check_dirs],
                extra_env={"LEAN_PATH": _eff_lp_tcb_insp},
            )
        else:
            import concurrent.futures as _cf_ti
            with _cf_ti.ThreadPoolExecutor(max_workers=2) as _ti_pool:
                _f_tcb = _ti_pool.submit(
                    run_sandboxed,
                    [*tcb_base_cmd, *insp_scope_args, "--", *ordered_inspect_mods],
                    cwd=staged_dir,
                    config=step_cfg,
                    ephemeral_tmp=tcb_tmp,
                    allowed_ro_dirs=() if use_oci_lean else [KERNEL_TCB_LEAN.parent, *tcb_ro_dirs, *readonly_check_dirs],
                    extra_env={"LEAN_PATH": _eff_lp_tcb_insp},
                )
                _f_insp = _ti_pool.submit(
                    run_sandboxed,
                    [*insp_base_cmd, *insp_scope_args, "--", *ordered_inspect_mods],
                    cwd=staged_dir,
                    config=step_cfg,
                    ephemeral_tmp=insp_tmp,
                    allowed_ro_dirs=() if use_oci_lean else [INSPECT_LEAN.parent, *insp_ro_dirs, *readonly_check_dirs],
                    extra_env={"LEAN_PATH": _eff_lp_tcb_insp},
                )
                tcb_sbx = _f_tcb.result()
                insp_sbx = _f_insp.result()

        if tcb_sbx.timed_out or tcb_sbx.exit_code != 0 or tcb_sbx.escape_violations_detected:
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="lean4-kernel-tcb", engine_version="4.35.0",
                engine_binary_sha256=engine_bin_sha, sandbox_result=tcb_sbx,
                status="SANDBOX_VIOLATION" if tcb_sbx.escape_violations_detected else ("TIMEOUT" if tcb_sbx.timed_out else "REJECTED"),
                epistemic_ceiling="REJECTED",
                error_codes=[ERR_SANDBOX_VIOLATION if tcb_sbx.escape_violations_detected else (ERR_TIMEOUT if tcb_sbx.timed_out else ERR_META_ELAB_ESCAPE)],
                machine_checks={
                    "phase": "plumb_kernel_tcb",
                    "exit_code": tcb_sbx.exit_code,
                    "timed_out": tcb_sbx.timed_out,
                    "stderr_tail": tcb_sbx.stderr[-500:],
                    "stdout_tail": tcb_sbx.stdout[-500:],
                },
            )
        tcb_lines = [ln for ln in tcb_sbx.stdout.splitlines() if ln.strip().startswith("{")]
        try:
            if not tcb_lines:
                raise ValueError("PlumbKernelTcb emitted no JSON report")
            tcb_report = json.loads(tcb_lines[-1])
            if not isinstance(tcb_report, dict):
                raise ValueError("PlumbKernelTcb JSON report is not an object")
        except (json.JSONDecodeError, ValueError, TypeError) as exc:
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="lean4-kernel-tcb", engine_version="4.35.0",
                engine_binary_sha256=engine_bin_sha, sandbox_result=tcb_sbx,
                status="REJECTED", epistemic_ceiling="REJECTED",
                error_codes=[ERR_META_ELAB_ESCAPE],
                machine_checks={"phase": "plumb_kernel_tcb_json", "error": f"Malformed PlumbKernelTcb JSON: {exc}"},
            )

        # Step 5b (Non-TCB Defense-in-Depth Vacuity & Necessity Linter): `PlumbInspect` can add rejections
        # (vacuity, unused hypothesis, junk division by zero) but NEVER override `PlumbKernelTcb` kernel facts!
        if insp_sbx.timed_out or insp_sbx.exit_code != 0 or insp_sbx.escape_violations_detected:
            _insp_err_low = f"{insp_sbx.stderr}\n{insp_sbx.stdout}".lower()
            _is_internal_timeout = (
                insp_sbx.timed_out
                or "maximum number of heartbeats" in _insp_err_low
                or "(deterministic) timeout" in _insp_err_low
                or "maximum recursion depth" in _insp_err_low
            )
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="lean4-trust-analyzer", engine_version="4.35.0",
                engine_binary_sha256=engine_bin_sha, sandbox_result=insp_sbx,
                status="SANDBOX_VIOLATION" if insp_sbx.escape_violations_detected else ("TIMEOUT" if _is_internal_timeout else "REJECTED"),
                epistemic_ceiling="REJECTED",
                error_codes=[ERR_SANDBOX_VIOLATION if insp_sbx.escape_violations_detected else (ERR_TIMEOUT if _is_internal_timeout else ERR_META_ELAB_ESCAPE)],
                machine_checks={
                    "phase": "plumb_inspect",
                    "exit_code": insp_sbx.exit_code,
                    "timed_out": insp_sbx.timed_out,
                    "inspect_internal_timeout": _is_internal_timeout,
                    "cpu_rlimit_exceeded": insp_sbx.cpu_rlimit_exceeded,
                    "escape_violations_detected": list(insp_sbx.escape_violations_detected),
                    "stderr_tail": insp_sbx.stderr[-500:],
                    "stdout_tail": insp_sbx.stdout[-500:],
                },
            )

        json_lines = [ln for ln in insp_sbx.stdout.splitlines() if ln.strip().startswith("{")]
        try:
            if not json_lines:
                raise ValueError("PlumbInspect emitted no JSON report")
            lint_report = json.loads(json_lines[-1])
            if not isinstance(lint_report, dict):
                raise ValueError("PlumbInspect JSON report is not an object")
        except (json.JSONDecodeError, ValueError, TypeError) as exc:
            return emit_signed_receipt(
                keypair=keypair, artifact=artifact, engine="lean4-trust-analyzer", engine_version="4.35.0",
                engine_binary_sha256=engine_bin_sha, sandbox_result=insp_sbx,
                status="REJECTED", epistemic_ceiling="REJECTED",
                error_codes=[ERR_META_ELAB_ESCAPE],
                machine_checks={
                    "phase": "plumb_inspect_json",
                    "error": f"Malformed PlumbInspect JSON output: {exc}",
                    "stdout_tail": insp_sbx.stdout[-500:],
                    "stderr_tail": insp_sbx.stderr[-500:],
                },
            )

        # Merge authoritative `tcb_report` with non-TCB `lint_report` (fail-closed on any kernel mismatch!)
        tcb_decls = dict(tcb_report.get("declarations") or {})
        lint_decls = dict(lint_report.get("declarations") or {})
        merged_decls: Dict[str, Any] = {}
        tcb_mismatch_errors: List[str] = []
        _req_target_names = {
            str(_td.get("fully_qualified_name") or "").strip()
            for _td in domain_input.get("target_declarations", [])
            if str(_td.get("fully_qualified_name") or "").strip()
        }
        for d_k, tcb_d in tcb_decls.items():
            lint_d = lint_decls.get(d_k) or {}
            if not lint_d:
                if d_k in _req_target_names:
                    tcb_mismatch_errors.append(f"PlumbInspect missing target declaration `{d_k}` present in PlumbKernelTcb")
            else:
                if (
                    lint_d.get("pp_type") != tcb_d.get("pp_type")
                    or sorted(lint_d.get("axioms") or []) != sorted(tcb_d.get("axioms") or [])
                    or lint_d.get("transitive_closure_sha256") != tcb_d.get("transitive_closure_sha256")
                    or bool(lint_d.get("is_prop")) != bool(tcb_d.get("is_prop"))
                ):
                    tcb_mismatch_errors.append(f"PlumbKernelTcb vs PlumbInspect mismatch on `{d_k}`")
                if (bool(tcb_d.get("is_prop")) or tcb_d.get("kind") == "theorem") and d_k in _req_target_names and not (lint_d.get("non_vacuity") or {}):
                    tcb_mismatch_errors.append(f"PlumbInspect omitted non_vacuity audit on proof target `{d_k}`")
            merged_decls[d_k] = {
                **tcb_d,
                "junk_div_by_zero": bool(lint_d.get("junk_div_by_zero", False)),
                "non_vacuity": lint_d.get("non_vacuity") or {},
                "necessity_audit": lint_d.get("necessity_audit") or {},
            }
        # NEVER merge declarations missing from zero-unsafe `PlumbKernelTcb` (`tcb_decls`) —
        # `PlumbInspect` is strictly non-TCB and can only add rejections, never supply kernel/axiom facts!
        merged_viols = list(tcb_report.get("meta_code_violations") or [])
        for lv in (lint_report.get("meta_code_violations") or []):
            if lv not in merged_viols:
                merged_viols.append(lv)
        for mm_err in tcb_mismatch_errors:
            merged_viols.append({"tcb_mismatch": mm_err})
        report = {
            "tcb_version": tcb_report.get("tcb_version", "PlumbKernelTcb-v1-zero-unsafe"),
            "modules": tcb_report.get("modules") or ordered_inspect_mods,
            "meta_code_violations": merged_viols,
            "declaration_canonical_sha256": {
                **(lint_report.get("declaration_canonical_sha256") or {}),
                **(tcb_report.get("declaration_canonical_sha256") or {}),
            },
            "declarations": merged_decls,
        }

        err_codes: List[str] = []
        findings: List[str] = []
        used_custom_axioms: List[str] = []
        decl_hashes: Dict[str, str] = {}
        target_summaries: Dict[str, Any] = {}

        if untyped_permitted:
            err_codes.append(ERR_SORRY_OR_AXIOM)
            findings.append(
                f"Untyped permitted custom axiom(s) {untyped_permitted} rejected fail-closed: "
                "every entry in explicit_permitted_custom_axioms MUST pin exact canonical type (`Name : <pp.all type>`)"
            )

        # PlumbKernelTcb and PlumbInspect already receive `--allow-full-mathlib` in AIRGAPPED_OCI_KERNEL mode
        # and enforce the exact dangerous-module exclusions (`Mathlib.Tactic.{RunCmd,Eval,Widget}`,
        # `Batteries.{Tactic.OpenPrivate,Tactic.Lint,CodeAction}`, `Std.{Time,Net,Sync,Internal}`).
        # Never strip TCB `forbidden_import` rejections post-hoc!
        raw_meta_viols = list(report.get("meta_code_violations") or [])
        if raw_meta_viols:
            err_codes.append(ERR_META_ELAB_ESCAPE)
            findings.append(f"Unfolded meta/IO/unsafe/compiler-attribute violations across modules {compiled_mods}: {raw_meta_viols}")

        decls = report.get("declarations", {})
        for h_name, h_val in (report.get("declaration_canonical_sha256") or {}).items():
            if isinstance(h_val, str) and h_val:
                decl_hashes[h_name] = h_val
        expected_closure_raw = formalization.get("expected_transitive_closure_sha256")
        verified_local_axioms: Set[str] = set()
        for dname, dinfo in decls.items():
            decl_hashes[dname] = dinfo.get("canonical_sha256") or sha256_text(dinfo.get("canonical_repr", ""))
            # Validate ANY locally declared axiom strictly by exact fully-qualified name AND pinned canonical type (closes , NEW-L5, CRITICAL-4, !)
            if dinfo.get("kind") == "axiom":
                if dname not in permitted_custom_types:
                    err_codes.append(ERR_SORRY_OR_AXIOM)
                    findings.append(f"Unauthorized or untyped locally declared custom axiom `{dname}` not pinned with canonical type in explicit_permitted_custom_axioms")
                else:
                    if dinfo["pp_type"].strip() == "False":
                        err_codes.append(ERR_SORRY_OR_AXIOM)
                        findings.append(f"Custom axiom `{dname}` asserts `False` directly")
                    elif dinfo["pp_type"].strip() != permitted_custom_types[dname]:
                        err_codes.append(ERR_SORRY_OR_AXIOM)
                        findings.append(f"Permitted custom axiom `{dname}` type does not match pinned specification")
                    elif dinfo.get("local_type_deps"):
                        ax_csha = dinfo.get("transitive_closure_sha256") or sha256_text(dinfo.get("transitive_statement_closure", ""))
                        exp_ax_csha = expected_closure_raw.get(dname) if isinstance(expected_closure_raw, dict) else None
                        if dinfo.get("closure_fuel_exceeded") or exp_ax_csha is None or ax_csha != exp_ax_csha:
                            err_codes.append(ERR_SORRY_OR_AXIOM)
                            findings.append(
                                f"Permitted custom axiom `{dname}` references unpinned local definitions {dinfo['local_type_deps']}"
                            )
                        else:
                            verified_local_axioms.add(dname)
                    else:
                        verified_local_axioms.add(dname)

        expected_targets_list = formalization.get("expected_target_declarations")
        matched_expected_targets: Set[str] = set()
        if require_exact_target_match:
            if not expected_targets_list:
                err_codes.append(ERR_TARGET_MISMATCH)
                findings.append(
                    "require_exact_target_match=True requires formalization.expected_target_declarations to pin exact target FQNs"
                )

        declared_nv = {w["target_declaration"]: w["witness_declaration"] for w in domain_input.get("non_vacuity_witnesses", [])}
        declared_nec: Dict[str, List[Dict[str, Any]]] = {}
        for nw in domain_input.get("necessity_witnesses", []):
            declared_nec.setdefault(nw["target_declaration"], []).append(nw)

        seen_resolved_roles: Dict[str, str] = {}
        for target in domain_input["target_declarations"]:
            tname = target["fully_qualified_name"]
            trole = target["declaration_role"]
            matched = _match_declaration(decls, tname, primary_mod)
            if matched is None:
                err_codes.append(ERR_TARGET_MISMATCH)
                findings.append(f"Target declaration `{tname}` not found (or ambiguous) in compiled modules {compiled_mods}")
                continue

            full_name, info = matched
            prev_role = seen_resolved_roles.get(full_name)
            if prev_role is not None and prev_role != trole:
                err_codes.append(ERR_TARGET_MISMATCH)
                findings.append(
                    f"Target declaration `{full_name}` assigned conflicting declaration_roles `{prev_role}` vs `{trole}` via alias `{tname}`"
                )
            else:
                seen_resolved_roles[full_name] = trole
            axioms = list(info.get("axioms", []))
            bad_ax = [a for a in axioms if a in FORBIDDEN_AXIOMS or a not in allowed_axioms]
            if bad_ax:
                err_codes.append(ERR_SORRY_OR_AXIOM)
                findings.append(f"Target `{full_name}` uses forbidden/unauthorized axioms: {bad_ax}")
            for a in axioms:
                if a in permitted_custom_names and a not in STANDARD_AXIOMS:
                    used_custom_axioms.append(a)
                    # defense-in-depth: fail closed if a used custom axiom was not type-verified locally!
                    if a not in verified_local_axioms:
                        err_codes.append(ERR_SORRY_OR_AXIOM)
                        findings.append(
                            f"Target `{full_name}` uses custom axiom `{a}` which was NOT found and type-verified among local declarations"
                        )

            if info.get("junk_div_by_zero"):
                err_codes.append(ERR_JUNK_VALUE_EXPLOIT)
                findings.append(
                    f"Target `{full_name}` performs division/modulo/inverse by provably zero denominator (junk-value exploit)"
                )

            # Non-vacuity check across ALL theorem and Prop-proof targets regardless of declaration_role (closes Pass v10 L4!)
            # Only genuine non-Prop data/predicate definitions tagged DEFINITION_PIN skip proof vacuity/necessity audits.
            is_proof_decl = (info.get("kind") == "theorem") or bool(info.get("is_prop", False))
            is_non_thm_def_pin = (trole == "DEFINITION_PIN" and not is_proof_decl)
            if trole == "DEFINITION_PIN" and is_proof_decl:
                err_codes.append(ERR_TARGET_MISMATCH)
                findings.append(
                    f"Target `{full_name}` is a Prop proof declaration and cannot spoof declaration_role='DEFINITION_PIN'"
                )
            nv = info.get("non_vacuity", {})
            raw_vac_flags = list(nv.get("vacuous_pattern_flags", []))
            # Legitimate IMPOSSIBILITY_REFUTATION / COUNTEREXAMPLE may state `¬ ∃ ...`; MAIN_CLAIM may not!
            eff_vac_flags = [
                flg for flg in raw_vac_flags
                if not (trole in ("IMPOSSIBILITY_REFUTATION", "COUNTEREXAMPLE") and flg == "negated_exists_refutation")
            ]
            if not is_non_thm_def_pin:
                if eff_vac_flags:
                    err_codes.append(ERR_VACUOUS_PREMISE)
                    findings.append(f"Vacuity trap detected in `{full_name}`: {eff_vac_flags}")
                if nv.get("needs_witness"):
                    matched_wits = set(nv.get("matched_witnesses", []))
                    declared_wit = declared_nv.get(tname) or declared_nv.get(full_name)
                    wit_ok = False
                    matched_wit_info: Optional[Dict[str, Any]] = None
                    matched_wit_full: Optional[str] = None
                    # 1. Kernel-checked automatic bounded witness discharged directly by PlumbInspect
                    if bool(nv.get("auto_witness_discharged")) or "<auto_kernel_witness>" in matched_wits:
                        wit_ok = True
                    # 2. Helper sublemmas (`HELPER_SUBLEMMA` + `SUBLEMMA_ONLY`, mechanically blocked from
                    # closing parent questions!) may state conditional necessary properties on open existence
                    # problems (e.g. `IsConway99 G -> P G`) when ZERO vacuous contradiction flags are present.
                    elif (
                        trole == "HELPER_SUBLEMMA"
                        and str(artifact.get("closure_role") or "") == "SUBLEMMA_ONLY"
                        and not eff_vac_flags
                    ):
                        wit_ok = True
                        nv["helper_sublemma_unwitnessed"] = True
                    elif declared_wit:
                        mw = _match_declaration(tcb_decls, declared_wit, primary_mod)
                        if mw is not None:
                            w_full, w_tcb_info = mw
                            w_bad_ax = [a for a in w_tcb_info.get("axioms", []) if a in FORBIDDEN_AXIOMS or a not in allowed_axioms]
                            if not w_bad_ax and w_full in matched_wits:
                                wit_ok = True
                                matched_wit_info = w_tcb_info
                                matched_wit_full = w_full
                    elif matched_wits:
                        for mw_name in matched_wits:
                            if mw_name not in tcb_decls:
                                continue
                            w_tcb_info = tcb_decls[mw_name]
                            w_bad_ax = [a for a in w_tcb_info.get("axioms", []) if a in FORBIDDEN_AXIOMS or a not in allowed_axioms]
                            if not w_bad_ax:
                                wit_ok = True
                                matched_wit_info = w_tcb_info
                                matched_wit_full = mw_name
                                break
                    if wit_ok and matched_wit_info is not None:
                        _nv_wmod = str(matched_wit_info.get("module") or "").strip()
                        if _nv_wmod in local_mod_set:
                            extra_target_mods.add(_nv_wmod)
                        for wa in matched_wit_info.get("axioms", []):
                            if wa in permitted_custom_names and wa not in STANDARD_AXIOMS:
                                used_custom_axioms.append(wa)
                                if wa not in verified_local_axioms:
                                    err_codes.append(ERR_SORRY_OR_AXIOM)
                                    findings.append(
                                        f"Non-vacuity witness `{matched_wit_full}` uses custom axiom `{wa}` which was NOT found and type-verified among local declarations"
                                    )
                    if not wit_ok:
                        err_codes.append(ERR_VACUOUS_PREMISE)
                        req_sig = str(
                            nv.get("obligation_repr")
                            or nv.get("required_witness_type")
                            or nv.get("witness_signature")
                            or ""
                        ).strip()
                        sig_hint = f"; expected witness signature: `{req_sig}`" if req_sig else ""
                        findings.append(
                            f"Conditional theorem `{full_name}` requires verified non-vacuity witness (declared={declared_wit!r}{sig_hint})"
                        )

            # Necessity, shape hazards, and declared necessity_witnesses verification across ALL theorem targets (closes C4 & Pass v10 L4!)
            nec = info.get("necessity_audit", {})
            unused = list(nec.get("unused_hypotheses", []))
            raw_hazards = list(nec.get("shape_hazards", []))
            _nv_satisfied = (not nv.get("needs_witness")) or bool(
                nv.get("auto_witness_discharged")
                or "<auto_kernel_witness>" in set(nv.get("matched_witnesses", []))
                or (not eff_vac_flags and ERR_VACUOUS_PREMISE not in err_codes)
            )
            _is_helper_sublemma = (
                trole == "HELPER_SUBLEMMA"
                and str(artifact.get("closure_role") or "") == "SUBLEMMA_ONLY"
                and not eff_vac_flags
            )
            hazards: List[str] = []
            for _hz in raw_hazards:
                if _hz == "fact_instance_binder" and _nv_satisfied and not unused and not eff_vac_flags:
                    continue
                if str(_hz).startswith("bundled_prop_hypothesis:") and _is_helper_sublemma and not unused:
                    continue
                hazards.append(_hz)
            if not is_non_thm_def_pin:
                if unused:
                    err_codes.append(ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS)
                    findings.append(f"Unused/decoy hypothesis indices in `{full_name}` (after beta+zeta+iota+delta reduction): {unused}")
                if hazards:
                    err_codes.append(ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS)
                    findings.append(f"Necessity shape hazards in `{full_name}`: {hazards}")

            # Verify every declared necessity_witness against kernel-computed obligations
            hyp_matches = {
                int(m["hypothesis_index"]): m
                for m in nec.get("hypothesis_witness_matches", [])
            }
            for nw in declared_nec.get(tname, []) + declared_nec.get(full_name, []):
                hi = int(nw["hypothesis_index"])
                wdecl = nw["witness_declaration"]
                wkind = nw["kind"]
                mw = _match_declaration(decls, wdecl, primary_mod)
                if mw is None or hi not in hyp_matches:
                    err_codes.append(ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS)
                    findings.append(f"Declared necessity witness `{wdecl}` for hyp {hi} of `{full_name}` missing or invalid")
                    continue
                w_full, w_info = mw
                _nec_wmod = str(w_info.get("module") or "").strip()
                if _nec_wmod in local_mod_set:
                    extra_target_mods.add(_nec_wmod)
                if any(a in FORBIDDEN_AXIOMS or a not in allowed_axioms for a in w_info.get("axioms", [])):
                    err_codes.append(ERR_SORRY_OR_AXIOM)
                    findings.append(f"Necessity witness `{w_full}` uses forbidden axioms")
                for wa in w_info.get("axioms", []):
                    if wa in permitted_custom_names and wa not in STANDARD_AXIOMS:
                        used_custom_axioms.append(wa)
                        if wa not in verified_local_axioms:
                            err_codes.append(ERR_SORRY_OR_AXIOM)
                            findings.append(
                                f"Necessity witness `{w_full}` uses custom axiom `{wa}` which was NOT found and type-verified among local declarations"
                            )
                hm = hyp_matches[hi]
                if wkind == "NEEDED_COUNTERMODEL" and w_full not in hm["matched_needed_countermodels"]:
                    err_codes.append(ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS)
                    findings.append(f"Witness `{w_full}` does not match kernel necessity countermodel for hyp {hi}")
                elif wkind == "REDUNDANT_DROPPED" and w_full not in hm["matched_redundant_dropped"]:
                    err_codes.append(ERR_REDUNDANT_OR_UNUSED_HYPOTHESIS)
                    findings.append(f"Witness `{w_full}` does not match kernel dropped obligation for hyp {hi}")

            # Strict statement canonical + transitive local-def closure + exact target FQN check (closes CRITICAL-3 & !)
            pp_ty = info["pp_type"]
            stmt_sha = sha256_text(pp_ty.strip())
            local_type_deps = list(info.get("local_type_deps", []))
            raw_closure_str = info.get("transitive_statement_closure", "")
            closure_fuel_exceeded = bool(info.get("closure_fuel_exceeded", False)) or ("ERR_CLOSURE_FUEL_EXCEEDED" in raw_closure_str)
            if closure_fuel_exceeded:
                err_codes.append(ERR_NARROWED_TARGET)
                findings.append(f"Target `{full_name}` local definition closure exceeded traversal fuel (fail-closed)")
            closure_sha = info.get("transitive_closure_sha256") or sha256_text(raw_closure_str or info.get("canonical_repr", ""))
            if expected_canonical_type is not None:
                if pp_ty.strip() != expected_canonical_type.strip():
                    err_codes.append(ERR_NARROWED_TARGET)
                    findings.append(
                        f"Target `{full_name}` canonical pp.all type differs from expected target statement"
                    )
            if require_exact_target_match:
                art_closure_role = str(artifact.get("closure_role") or "FULL_TARGET").strip()
                is_root_closure_artifact = art_closure_role in ("FULL_TARGET", "COUNTEREXAMPLE")
                is_primary_target_role = trole in ("MAIN_CLAIM", "IMPOSSIBILITY_REFUTATION", "COUNTEREXAMPLE") or (
                    not is_root_closure_artifact and trole == "HELPER_SUBLEMMA"
                )
                is_pinned_expected_name = bool(expected_targets_list and (tname in expected_targets_list or full_name in expected_targets_list))
                must_check_pp_all = is_primary_target_role or (
                    is_pinned_expected_name and (len(expected_targets_list) == 1 or trole != "DEFINITION_PIN")
                )
                if expected_targets_list:
                    if is_pinned_expected_name and (is_primary_target_role or (trole == "DEFINITION_PIN" and len(expected_targets_list) > 1)):
                        if tname in expected_targets_list:
                            matched_expected_targets.add(tname)
                        if full_name in expected_targets_list:
                            matched_expected_targets.add(full_name)
                    elif is_pinned_expected_name and not is_primary_target_role:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        findings.append(
                            f"Pinned Formalization target `{full_name}` cannot be downgraded to non-primary declaration_role={trole!r}"
                        )
                    elif is_primary_target_role:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        findings.append(
                            f"Target `{full_name}` (declared as `{tname}`, role={trole}) is not in pinned formalization.expected_target_declarations {expected_targets_list}"
                        )
                if must_check_pp_all:
                    stmt_repr_raw = str(formalization.get("statement_representation") or "").strip()
                    expected_sha = str(formalization.get("statement_canonical_sha256") or "").strip()
                    computed_form_sha = compute_formalization_canonical_sha256(stmt_repr_raw)
                    if expected_sha != computed_form_sha:
                        err_codes.append(ERR_TARGET_MISMATCH)
                        err_codes.append(ERR_NARROWED_TARGET)
                        findings.append(
                            f"Formalization statement_canonical_sha256 ({expected_sha[:12]}) does not match "
                            f"canonical hash of statement_representation ({computed_form_sha[:12]})"
                        )
                    if not stmt_repr_raw.startswith("PP_ALL:"):
                        err_codes.append(ERR_TARGET_MISMATCH)
                        err_codes.append(ERR_NARROWED_TARGET)
                        findings.append(
                            f"Target `{full_name}` requires formalization.statement_representation starting with 'PP_ALL:' "
                            "when require_exact_target_match=True (detached statement_canonical_sha256 over prose is forbidden)"
                        )
                    else:
                        expected_pp = stmt_repr_raw[len("PP_ALL:") :].strip()
                        if not expected_pp or pp_ty.strip() != expected_pp:
                            err_codes.append(ERR_NARROWED_TARGET)
                            findings.append(f"Target `{full_name}` pp.all type mismatch against Formalization PP_ALL statement")
                        if expected_sha != sha256_text(expected_pp):
                            err_codes.append(ERR_TARGET_MISMATCH)
                            findings.append(f"Target `{full_name}` Formalization statement_canonical_sha256 does not equal sha256(PP_ALL)")
                        if expected_canonical_type is not None and expected_canonical_type.strip() != expected_pp:
                            err_codes.append(ERR_TARGET_MISMATCH)
                            findings.append(f"Target `{full_name}` explicit expected_canonical_type differs from Formalization PP_ALL statement")
                exp_csha: Optional[str] = None
                if isinstance(expected_closure_raw, dict):
                    exp_csha = expected_closure_raw.get(tname) or expected_closure_raw.get(full_name)
                elif isinstance(expected_closure_raw, str):
                    exp_csha = expected_closure_raw
                if exp_csha is not None:
                    if closure_sha != exp_csha:
                        err_codes.append(ERR_NARROWED_TARGET)
                        findings.append(
                            f"Target `{full_name}` transitive local definition closure SHA-256 mismatch "
                            f"(compiled={closure_sha[:12]}, expected={exp_csha[:12]})"
                        )
                elif local_type_deps:
                    err_codes.append(ERR_NARROWED_TARGET)
                    findings.append(
                        f"Target `{full_name}` references unpinned local definitions {local_type_deps}; "
                        "must pin formalization.expected_transitive_closure_sha256 to prevent silent definition weakening"
                    )

            t_mod = str(info.get("module") or "").strip()
            if t_mod in local_mod_set:
                extra_target_mods.add(t_mod)
            target_summaries[full_name] = {
                "kind": info["kind"],
                "axioms": axioms,
                "canonical_sha256": decl_hashes[full_name],
                "transitive_closure_sha256": closure_sha,
                "local_type_deps": local_type_deps,
                "pp_type": pp_ty,
                "pp_type_sha256": stmt_sha,
                "junk_div_by_zero": bool(info.get("junk_div_by_zero")),
                "non_vacuity": nv,
                "necessity_audit": nec,
            }

        pp_roles: Dict[str, Set[str]] = {}
        for fqn, tsum in target_summaries.items():
            pp_norm = str(tsum.get("pp_type") or "").strip()
            r = seen_resolved_roles.get(fqn)
            if pp_norm and r:
                pp_roles.setdefault(pp_norm, set()).add(r)
        for _pp_norm, roles_set in pp_roles.items():
            if "MAIN_CLAIM" in roles_set and (roles_set & {"COUNTEREXAMPLE", "IMPOSSIBILITY_REFUTATION"}):
                err_codes.append(ERR_TARGET_MISMATCH)
                findings.append(
                    f"Conflicting positive/refutation declaration_roles {sorted(roles_set)} for identical target statement"
                )

        if require_exact_target_match and expected_targets_list:
            missing_expected = [et for et in expected_targets_list if et not in matched_expected_targets]
            if missing_expected:
                err_codes.append(ERR_TARGET_MISMATCH)
                findings.append(
                    f"Pinned formalization.expected_target_declarations missing from verified targets: {missing_expected}"
                )

        err_codes = unique_error_codes(err_codes)
        if not err_codes and (not leanchecker_passed or not nanoda_passed):
            # Unconditional 2nd (`leanchecker`) & 3rd (`exportshard` + Rust `nanoda_bin`) kernel replays:
            # MUST BOTH pass unconditionally before ANY `VERIFIED` receipt is EVER emitted!
            import concurrent.futures as _cf_k23
            if (not leanchecker_passed) and (not nanoda_passed):
                with _cf_k23.ThreadPoolExecutor(max_workers=2) as _k23_pool:
                    _f_lc = _k23_pool.submit(_run_leanchecker_second_kernel)
                    _f_nd = _k23_pool.submit(_run_nanoda_third_kernel)
                    lc_sbx, lc_fail = _f_lc.result()
                    nd_fail = _f_nd.result()
                if lc_fail is not None and lc_fail["verdict"]["status"] == "SANDBOX_VIOLATION":
                    return lc_fail
                if nd_fail is not None and nd_fail["verdict"]["status"] == "SANDBOX_VIOLATION":
                    return nd_fail
                if lc_fail is not None:
                    return lc_fail
                if nd_fail is not None:
                    return nd_fail
                leanchecker_passed = True
                nanoda_passed = True
            else:
                if not leanchecker_passed:
                    lc_sbx, lc_fail = _run_leanchecker_second_kernel()
                    if lc_fail is not None:
                        return lc_fail
                    leanchecker_passed = True
                if not nanoda_passed:
                    nd_fail = _run_nanoda_third_kernel()
                    if nd_fail is not None:
                        return nd_fail
                    nanoda_passed = True
        if err_codes:
            status = "REJECTED"
            ceiling = "REJECTED"
            if not nanoda_passed and nanoda_skipped_reason is None:
                nanoda_skipped_reason = "rejected_by_plumb_inspect_before_deferred_kernels"
        elif used_custom_axioms:
            status = "VERIFIED"
            ceiling = "CONDITIONALLY_PROVED_ASSUMING_AXIOMS"
        else:
            status = "VERIFIED"
            ceiling = "FORMALLY_PROVED"

        return emit_signed_receipt(
            keypair=keypair,
            artifact=artifact,
            engine="lean4-kernel",
            engine_version="4.35.0",
            engine_binary_sha256=engine_bin_sha,
            sandbox_result=insp_sbx,
            status=status,
            epistemic_ceiling=ceiling,
            error_codes=err_codes,
            machine_checks={
                "lean_compile_exit": compile_sbx.exit_code,
                "leanchecker_exit": lc_sbx.exit_code if lc_sbx is not None else None,
                "leanchecker_passed": bool(leanchecker_passed and lc_sbx is not None and lc_sbx.exit_code == 0),
                "nanoda_passed": nanoda_passed,
                "nanoda_decls_checked": nanoda_decls_checked,
                "nanoda_elapsed_sec": nanoda_elapsed_sec,
                "nanoda_modules_checked": nanoda_modules_checked,
                "nanoda_skipped_reason": nanoda_skipped_reason,
                "lean_verification_mode": v_mode,
                "soundness_tcb": "PlumbKernelTcb-v1-zero-unsafe",
                "plumb_kernel_tcb_exit": tcb_sbx.exit_code,
                "primary_module": primary_mod,
                "ordered_inspect_modules": ordered_inspect_mods,
                "lake_libs_enabled": needs_lake_libs,
                "plumb_inspect_exit": insp_sbx.exit_code,
                "exact_target_match_enforced": bool(require_exact_target_match),
                "verified_target_declarations": sorted(target_summaries.keys()),
                "verified_transitive_closure_sha256": {
                    k: v["transitive_closure_sha256"] for k, v in target_summaries.items()
                },
                "modules": compiled_mods,
                "declaration_canonical_sha256": decl_hashes,
                "targets": target_summaries,
                "used_custom_axioms": sorted(set(used_custom_axioms)),
                "findings": findings,
            },
        )
    except VerificationError as exc_ve:
        sbx_ve = make_static_reject_sandbox_result(cfg, reason=f"Verifier toolchain/integrity rejection: {exc_ve.message}")
        return emit_signed_receipt(
            keypair=keypair,
            artifact=artifact,
            engine="lean4-kernel",
            engine_version="4.35.0",
            engine_binary_sha256=engine_bin_sha,
            sandbox_result=sbx_ve,
            status="REJECTED",
            epistemic_ceiling="REJECTED",
            error_codes=[exc_ve.code],
            machine_checks={"phase": "toolchain_integrity_fail_closed", "error": exc_ve.message},
        )
    finally:
        shutil.rmtree(staged_dir, ignore_errors=True)
        shutil.rmtree(build_out_dir, ignore_errors=True)
        shutil.rmtree(check_tmp, ignore_errors=True)


def get_lean_environment_info(toolchain: str = "leanprover/lean4:v4.35.0") -> Dict[str, Any]:
    """Resolve Lean 4.35 toolchain binaries and Mathlib/Checked LEAN_PATH without relying on caller PATH."""
    lean_bin = _find_lean_bin("lean", toolchain)
    lake_bin = _find_lean_bin("lake", toolchain)
    leanchecker_bin = _find_lean_bin("leanchecker", toolchain)
    nanoda_bin = find_tool_binary("nanoda_bin")
    exportshard_bin = find_tool_binary("exportshard")
    plumb_kernel_tcb_bin = find_tool_binary("plumb_kernel_tcb")
    plumb_inspect_bin = find_tool_binary("plumb_inspect")
    plumb_cst_gate_bin = find_tool_binary("plumb_cst_gate")
    lake_paths, lake_ro_dirs = _discover_lake_lean_paths(PLUMB_ROOT)
    return {
        "toolchain": toolchain,
        "plumb_root": str(PLUMB_ROOT),
        "lean_bin": lean_bin,
        "lake_bin": lake_bin,
        "leanchecker_bin": leanchecker_bin,
        "nanoda_bin": str(nanoda_bin) if nanoda_bin else None,
        "exportshard_bin": str(exportshard_bin) if exportshard_bin else None,
        "plumb_kernel_tcb_bin": str(plumb_kernel_tcb_bin) if plumb_kernel_tcb_bin else None,
        "plumb_inspect_bin": str(plumb_inspect_bin) if plumb_inspect_bin else None,
        "plumb_cst_gate_bin": str(plumb_cst_gate_bin) if plumb_cst_gate_bin else None,
        "lean_path": ":".join(str(p) for p in lake_paths),
        "lean_path_entries": [str(p) for p in lake_paths],
        "lake_ro_dirs": [str(p) for p in lake_ro_dirs],
    }


def inspect_lean_targets(
    lean_files: Sequence[str],
    artifact_root: Path,
    target_declarations: Optional[Sequence[str]] = None,
    permitted_custom_axioms: Sequence[str] = (),
    sandbox_config: Optional[SandboxConfig] = None,
    *,
    prepin_only: bool = False,
    skip_extra_kernels_for_scratch: bool = False,
    _keep_inproc_tcb_bundle: bool = False,
    extra_lean_paths: Optional[Sequence[Path | str]] = None,
    lean_verification_mode: str = "STRICT_STATIC_SANDBOX",
    allow_airgapped_seatbelt_for_host_lean: bool = False,
) -> Dict[str, Any]:
    """Single-compile 3-kernel target extractor (`INT-2`): runs `pre_elaboration_gate` + `PlumbCstGate` +
    `lean -o` + `leanchecker` + `exportshard`/`nanoda_bin` + zero-unsafe `PlumbKernelTcb` + `PlumbInspect`
    and returns exact `PP_ALL:` statement strings, `statement_canonical_sha256`, `transitive_closure_sha256`,
    `local_type_deps`, axioms, and vacuity/necessity diagnostics for populating strict `Formalization` records."""
    import stat as _stat_ilt
    import time as _time

    t0 = _time.monotonic()
    v_mode_insp = str(lean_verification_mode or "STRICT_STATIC_SANDBOX").strip().upper()
    if v_mode_insp not in ("STRICT_STATIC_SANDBOX", "AIRGAPPED_OCI_KERNEL"):
        raise ValueError(f"Unsupported lean_verification_mode: {lean_verification_mode!r}")
    cfg = sandbox_config or SandboxConfig(cpu_limit_sec=90, memory_limit_mb=4096, wall_timeout_sec=120, allow_lean_toolchain=True)
    root = Path(artifact_root).resolve()
    raw_rels = [str(f).replace("\\", "/") for f in lean_files]
    if not raw_rels:
        raise ValueError("inspect_lean_targets requires at least one .lean file")

    staged_dir = Path(tempfile.mkdtemp(prefix="plumb_inspect_stage_"))
    build_out_dir = Path(tempfile.mkdtemp(prefix="plumb_inspect_olean_"))
    check_tmp = Path(tempfile.mkdtemp(prefix="plumb_inspect_chk_"))
    os.chmod(staged_dir, 0o700)
    os.chmod(build_out_dir, 0o700)
    os.chmod(check_tmp, 0o700)
    keep_dirs = False

    try:
        o_nofollow = getattr(os, "O_NOFOLLOW", 0)
        o_dir = getattr(os, "O_DIRECTORY", 0)
        o_nonblock = getattr(os, "O_NONBLOCK", 0)
        lean_rels: List[str] = []
        for rel in raw_rels:
            rel_parts = Path(rel).parts
            if rel.startswith("/") or not rel_parts or any(p in ("", ".", "..") for p in rel_parts):
                raise ValueError(f"Illegal Lean relative path {rel!r} (must be normalized relative path under artifact_root)")
            cur_fd = os.open(str(root), os.O_RDONLY | o_dir | o_nofollow)
            try:
                for comp in rel_parts[:-1]:
                    nxt_fd = os.open(comp, os.O_RDONLY | o_dir | o_nofollow, dir_fd=cur_fd)
                    os.close(cur_fd)
                    cur_fd = nxt_fd
                src_fd = os.open(rel_parts[-1], os.O_RDONLY | o_nofollow | o_nonblock, dir_fd=cur_fd)
            except OSError as exc:
                raise ValueError(f"Lean file {rel!r} missing or traverses symlink under artifact_root {root}") from exc
            finally:
                os.close(cur_fd)
            try:
                st_fd = os.fstat(src_fd)
                if not _stat_ilt.S_ISREG(st_fd.st_mode):
                    raise ValueError(f"Lean file {rel!r} is not a regular file")
                rel_norm = "/".join(rel_parts)
                dst_p = staged_dir / rel_norm
                dst_p.parent.mkdir(parents=True, exist_ok=True)
                with os.fdopen(os.dup(src_fd), "rb") as rf, open(dst_p, "wb") as wf:
                    while True:
                        chunk = rf.read(65536)
                        if not chunk:
                            break
                        wf.write(chunk)
                lean_rels.append(rel_norm)
            finally:
                os.close(src_fd)

        lean_bin = _find_lean_bin("lean", cfg.lean_toolchain)
        needs_lake_libs = False
        for rel in lean_rels:
            src_txt = (staged_dir / rel).read_text(encoding="utf-8", errors="replace")
            clean_import_src = strip_lean_comments_and_strings(src_txt)
            if re.search(
                r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(?:Mathlib|Checked|Batteries|Aesop|Std)\b",
                clean_import_src,
                re.MULTILINE,
            ):
                needs_lake_libs = True
        lake_paths, lake_ro_dirs = _discover_lake_lean_paths(PLUMB_ROOT) if needs_lake_libs else ([], [])
        for raw_ep in (extra_lean_paths or ()):
            ep_p = Path(raw_ep).resolve()
            if ep_p.is_dir():
                if ep_p not in lake_paths:
                    lake_paths.append(ep_p)
                if ep_p not in lake_ro_dirs:
                    lake_ro_dirs.append(ep_p)
        import dataclasses as _dc_insp
        step_cfg = _dc_insp.replace(
            cfg,
            cpu_limit_sec=max(cfg.cpu_limit_sec, 90 if needs_lake_libs else cfg.cpu_limit_sec),
            wall_timeout_sec=max(cfg.wall_timeout_sec, 120 if needs_lake_libs else cfg.wall_timeout_sec),
            memory_limit_mb=max(cfg.memory_limit_mb, 4096 if needs_lake_libs else cfg.memory_limit_mb),
            allow_lean_toolchain=True,
        )
        lean_rels = _toposort_lean_rels(staged_dir, lean_rels, primary_rel=(lean_rels[-1] if lean_rels else None))
        local_mod_names = [".".join(Path(rel).with_suffix("").parts) for rel in lean_rels]
        shadowing_mods, collision_errors = _validate_local_lean_modules(lean_rels)
        if shadowing_mods or collision_errors:
            reasons_pre: List[str] = []
            if shadowing_mods:
                reasons_pre.append(f"Local module shadows reserved external root: {shadowing_mods}")
            reasons_pre.extend(collision_errors)
            return {
                "ok": False,
                "phase": "pre_elaboration_gate",
                "reasons": reasons_pre,
                "elapsed_sec": round(_time.monotonic() - t0, 3),
            }

        # 0. Static pre-elaboration gate (homoglyph/bidi + typed custom axioms + airgap isolation + meta/IO/sorry screen)
        raw_permitted_insp = list(permitted_custom_axioms or [])
        static_reasons: List[str] = []
        permitted_names_insp_set: Set[str] = set()
        for p in raw_permitted_insp:
            ps = str(p or "").strip()
            if not ps:
                continue
            if ":" not in ps:
                static_reasons.append(f"Untyped permitted_custom_axiom rejected (must declare `Name : Type`): {ps!r}")
                continue
            permitted_names_insp_set.add(ps.split(":", 1)[0].strip())
        permitted_names_insp = sorted(permitted_names_insp_set)
        if cfg.require_oci:
            static_reasons.append(
                "OCI_REQUIRED_UNAVAILABLE: inspect_lean_targets runs host Seatbelt/bwrap and cannot satisfy require_oci=True; use verify_lean_artifact(..., lean_verification_mode='AIRGAPPED_OCI_KERNEL') for container-isolated Lean verification"
            )
        if v_mode_insp == "AIRGAPPED_OCI_KERNEL":
            import platform as _plat_i
            has_seatbelt_airgap_i = bool(
                allow_airgapped_seatbelt_for_host_lean
                and not cfg.require_oci
                and (
                    (_plat_i.system() == "Darwin" and Path("/usr/bin/sandbox-exec").exists())
                    or (_plat_i.system() == "Linux" and shutil.which("bwrap"))
                )
            )
            if not has_seatbelt_airgap_i:
                static_reasons.append(
                    "AIRGAPPED_OCI_KERNEL mode in inspect_lean_targets executes on the host and requires explicit allow_airgapped_seatbelt_for_host_lean=True under zero-network OS Seatbelt/bwrap (never silently bypasses OCI)"
                )
        for rel in lean_rels:
            raw_src = (staged_dir / rel).read_text(encoding="utf-8", errors="replace")
            _hb_hits = check_homoglyphs_and_bidi(raw_src)
            if _hb_hits:
                static_reasons.extend([f"{rel}: {h}" for h in _hb_hits])
            if v_mode_insp == "STRICT_STATIC_SANDBOX":
                _sc, _sr = pre_elaboration_gate(
                    raw_src,
                    permitted_custom_axioms=raw_permitted_insp,
                    local_module_names=local_mod_names,
                )
                if _sc:
                    static_reasons.extend(_sr)
        if static_reasons:
            return {
                "ok": False,
                "phase": "pre_elaboration_gate",
                "reasons": static_reasons,
                "elapsed_sec": round(_time.monotonic() - t0, 3),
            }

        # 1. Pre-elaboration CST gate (uses warm Seatbelt-confined server pool when eligible)
        cst_base_cmd, cst_ro_dirs = _resolve_lean_tool_cmd(lean_bin, CST_GATE_LEAN, "plumb_cst_gate")
        cst_insp_files = [(staged_dir / rel).resolve() for rel in lean_rels]
        cst_insp_lp = ":".join(str(p) for p in lake_paths) if lake_paths else None
        from engines._lean_cst_pool import run_warm_cst_gate as _run_warm_cst_insp

        _warm_insp = _run_warm_cst_insp(
            cst_base_cmd=cst_base_cmd,
            files=cst_insp_files,
            permitted_axioms=permitted_names_insp,
            local_mods=local_mod_names,
            check_axioms_mode=False,
            full_mathlib_mode=(v_mode_insp == "AIRGAPPED_OCI_KERNEL"),
            ro_dirs=[*cst_ro_dirs, *lake_ro_dirs],
            lean_path=cst_insp_lp,
            lean_bin=lean_bin,
            config=step_cfg,
        )
        if _warm_insp is not None:
            cst_sbx, _ = _warm_insp
        else:
            cst_cmd = list(cst_base_cmd)
            if v_mode_insp == "AIRGAPPED_OCI_KERNEL":
                cst_cmd.append("--full-mathlib-mode")
            for p_ax in permitted_names_insp:
                cst_cmd.extend(["--permitted-axiom", p_ax])
            for lmod in local_mod_names:
                cst_cmd.extend(["--local-mod", lmod])
            cst_cmd.append("--")
            for fp_ci in cst_insp_files:
                cst_cmd.append(str(fp_ci))
            cst_env = {"LEAN_PATH": cst_insp_lp} if cst_insp_lp else None
            cst_sbx = run_sandboxed(
                cst_cmd, cwd=staged_dir, config=step_cfg, ephemeral_tmp=check_tmp,
                allowed_ro_dirs=[staged_dir, *cst_ro_dirs, *lake_ro_dirs], extra_env=cst_env,
            )
        if cst_sbx.timed_out or cst_sbx.escape_violations_detected:
            timeout_reason = (
                "PlumbCstGate timed out (check for iCloud-evicted SF_DATALESS Mathlib .olean files or increase wall_timeout_sec)"
                if cst_sbx.timed_out
                else f"PlumbCstGate sandbox violation: {list(cst_sbx.escape_violations_detected)}"
            )
            return {
                "ok": False,
                "phase": "lean_cst_pre_elab_gate",
                "exit_code": cst_sbx.exit_code,
                "timed_out": cst_sbx.timed_out,
                "cpu_rlimit_exceeded": cst_sbx.cpu_rlimit_exceeded,
                "escape_violations_detected": list(cst_sbx.escape_violations_detected),
                "reasons": [timeout_reason],
                "cst_report": None,
                "stderr_tail": cst_sbx.stderr[-500:],
                "elapsed_sec": round(_time.monotonic() - t0, 3),
            }
        cst_json = None
        cst_parse_err = None
        try:
            cst_lines = [ln for ln in cst_sbx.stdout.splitlines() if ln.strip()]
            cst_json = json.loads(cst_lines[-1]) if cst_lines else None
            if not isinstance(cst_json, dict) or not isinstance(cst_json.get("files"), list):
                raise ValueError("Invalid PlumbCstGate JSON output")
        except Exception as exc:
            cst_parse_err = str(exc)
        cst_reasons: List[str] = []
        insp_has_safe_local_notation = False
        if isinstance(cst_json, dict) and isinstance(cst_json.get("files"), list):
            for fobj in cst_json["files"]:
                if fobj.get("has_safe_local_notation"):
                    insp_has_safe_local_notation = True
                cst_reasons.extend(fobj.get("meta_violations") or [])
                cst_reasons.extend(fobj.get("parse_errors") or [])
                cst_reasons.extend(fobj.get("sorry_violations") or [])
                cst_reasons.extend(fobj.get("junk_violations") or [])
        if cst_sbx.timed_out or cst_sbx.escape_violations_detected or cst_parse_err or cst_reasons:
            return {
                "ok": False,
                "phase": "lean_cst_pre_elab_gate",
                "exit_code": cst_sbx.exit_code,
                "timed_out": cst_sbx.timed_out,
                "cpu_rlimit_exceeded": cst_sbx.cpu_rlimit_exceeded,
                "escape_violations_detected": list(cst_sbx.escape_violations_detected),
                "reasons": cst_reasons or ([cst_parse_err] if cst_parse_err else []),
                "cst_report": cst_json,
                "stderr_tail": cst_sbx.stderr[-500:],
                "elapsed_sec": round(_time.monotonic() - t0, 3),
            }

        # 2. Single Lean compile (merge verified `.olean` outputs into one read-only package tree for m-06 multi-dir packages)
        compiled_mods: List[str] = []
        merged_olean_dir = build_out_dir / "merged"
        merged_olean_dir.mkdir(parents=True, exist_ok=True)
        os.chmod(merged_olean_dir, 0o700)
        merged_seen_lower: set[str] = set()
        compile_sbx: Optional[SandboxResult] = None
        any_sorry_warning: bool = False
        any_unexpected_output: bool = False
        for idx, rel in enumerate(lean_rels):
            stem = Path(rel).with_suffix("")
            mod_name = ".".join(stem.parts)
            compiled_mods.append(mod_name)
            step_dir = build_out_dir / f"m{idx}"
            step_dir.mkdir(parents=True, exist_ok=True)
            os.chmod(step_dir, 0o700)
            out_o = step_dir / stem.with_suffix(".olean")
            out_o.parent.mkdir(parents=True, exist_ok=True)
            step_lean_path = ":".join(
                [str(merged_olean_dir), str(step_dir), str(staged_dir)] + [str(p) for p in lake_paths]
            )
            compile_sbx = run_sandboxed(
                [lean_bin, "-o", str(out_o), str(staged_dir / rel)],
                cwd=staged_dir, config=step_cfg, ephemeral_tmp=step_dir,
                allowed_ro_dirs=[staged_dir, merged_olean_dir, *lake_ro_dirs],
                extra_env={"LEAN_PATH": step_lean_path},
            )
            produced_files_i = [p.resolve() for p in step_dir.rglob("*") if p.is_file() or p.is_symlink()]
            if any(p != out_o.resolve() for p in produced_files_i):
                any_unexpected_output = True
            if "declaration uses 'sorry'" in (compile_sbx.stdout + compile_sbx.stderr):
                any_sorry_warning = True
            if compile_sbx.timed_out or compile_sbx.escape_violations_detected or compile_sbx.exit_code != 0:
                return {
                    "ok": False,
                    "phase": "lean_compile",
                    "file": rel,
                    "exit_code": compile_sbx.exit_code,
                    "timed_out": compile_sbx.timed_out,
                    "cpu_rlimit_exceeded": compile_sbx.cpu_rlimit_exceeded,
                    "escape_violations_detected": list(compile_sbx.escape_violations_detected),
                    "stdout_tail": compile_sbx.stdout[-500:],
                    "stderr_tail": compile_sbx.stderr[-500:],
                    "elapsed_sec": round(_time.monotonic() - t0, 3),
                }
            if out_o.is_file():
                rel_o_key = stem.with_suffix(".olean").as_posix().lower()
                merged_o = merged_olean_dir / stem.with_suffix(".olean")
                if rel_o_key in merged_seen_lower or merged_o.exists():
                    return {
                        "ok": False,
                        "phase": "lean_compile_module_collision",
                        "file": rel,
                        "reasons": [f"Case-insensitive .olean collision: {stem.with_suffix('.olean')}"],
                        "elapsed_sec": round(_time.monotonic() - t0, 3),
                    }
                merged_seen_lower.add(rel_o_key)
                merged_o.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(out_o, merged_o)

        # 3. Run independent 2nd kernel (`leanchecker`), 3rd kernel (`exportshard` + `nanoda_bin`),
        #    authoritative zero-unsafe `PlumbKernelTcb`, and `PlumbInspect` CONCURRENTLY over immutable `.olean`s!
        leanchecker_bin = _find_lean_bin("leanchecker", cfg.lean_toolchain)
        lean_path_str = ":".join(
            [str(merged_olean_dir), str(staged_dir)] + [str(p) for p in lake_paths]
        )
        readonly_check_dirs = [staged_dir, merged_olean_dir, *lake_ro_dirs]
        run_extra_kernels = not (bool(prepin_only) or bool(skip_extra_kernels_for_scratch))
        primary_mod = compiled_mods[-1]
        ordered_inspect_mods = [primary_mod] + [m for m in compiled_mods if m != primary_mod]
        scope_args: List[str] = []
        for tq in (target_declarations or []):
            tqs = str(tq).strip()
            if tqs:
                scope_args.extend(["--target", tqs])
        if v_mode_insp == "AIRGAPPED_OCI_KERNEL":
            scope_args = ["--allow-full-mathlib", *scope_args]
        if insp_has_safe_local_notation:
            scope_args = ["--allow-local-notation", *scope_args]

        def _insp_run_lc() -> Optional[Dict[str, Any]]:
            lc_tmp = check_tmp / "lc_tmp"
            lc_tmp.mkdir(parents=True, exist_ok=True)
            for m in compiled_mods:
                cur_lc = run_sandboxed(
                    [leanchecker_bin, m],
                    cwd=staged_dir, config=step_cfg, ephemeral_tmp=lc_tmp,
                    allowed_ro_dirs=readonly_check_dirs,
                    extra_env={"LEAN_PATH": lean_path_str},
                )
                if cur_lc.timed_out or cur_lc.exit_code != 0 or cur_lc.escape_violations_detected:
                    return {
                        "ok": False,
                        "phase": "leanchecker_replay",
                        "module": m,
                        "exit_code": cur_lc.exit_code,
                        "timed_out": cur_lc.timed_out,
                        "stderr_tail": cur_lc.stderr[-500:],
                        "elapsed_sec": round(_time.monotonic() - t0, 3),
                    }
            return None

        def _insp_run_nanoda() -> Optional[Dict[str, Any]]:
            nanoda_bin_i = find_pinned_tool_binary("nanoda_bin")
            exportshard_i = find_pinned_tool_binary("exportshard")
            local_mod_set_i = set(compiled_mods)
            locally_imported_i: Set[str] = set()
            extra_target_mods_i: Set[str] = set()
            req_target_names_i = [str(t).strip() for t in (target_declarations or []) if str(t).strip()]
            for rel in lean_rels:
                imp_mod_i = ".".join(Path(rel).with_suffix("").parts)
                stxt_i = strip_lean_comments_and_strings((staged_dir / rel).read_text(encoding="utf-8", errors="replace"))
                for m_imp in re.finditer(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", stxt_i, re.M):
                    iname = m_imp.group(1)
                    if iname in local_mod_set_i and iname != imp_mod_i:
                        locally_imported_i.add(iname)
                for _treq in req_target_names_i:
                    _tshort = _treq.rsplit(".", 1)[-1]
                    if (
                        _treq == imp_mod_i
                        or _treq.startswith(imp_mod_i + ".")
                        or re.search(rf"(?<![A-Za-z0-9_']){re.escape(_tshort)}(?![A-Za-z0-9_'])", stxt_i)
                    ):
                        extra_target_mods_i.add(imp_mod_i)
            if not req_target_names_i or len(compiled_mods) <= 8:
                nanoda_mods_i = list(compiled_mods)
            else:
                nanoda_mods_i = [m for m in compiled_mods if m not in locally_imported_i or m in extra_target_mods_i] or list(compiled_mods)
            nanoda_cfg_i = _dc_insp.replace(
                step_cfg,
                cpu_limit_sec=max(step_cfg.cpu_limit_sec, 90 if needs_lake_libs else step_cfg.cpu_limit_sec),
                wall_timeout_sec=max(step_cfg.wall_timeout_sec, 120 if needs_lake_libs else step_cfg.wall_timeout_sec),
                memory_limit_mb=max(step_cfg.memory_limit_mb, 4096 if needs_lake_libs else step_cfg.memory_limit_mb),
                allow_lean_toolchain=True,
            )
            nd_tmp_i = check_tmp / "nd_tmp"
            nd_tmp_i.mkdir(parents=True, exist_ok=True)
            allowed_ax_i = sorted(set(STANDARD_AXIOMS) | set(permitted_names_insp))
            for idx_nd, m_nd in enumerate(nanoda_mods_i):
                exp_sbx_i = run_sandboxed(
                    [str(exportshard_i), m_nd, "0", "1", str(nd_tmp_i / f"_assumed_{idx_nd}.txt")],
                    cwd=nd_tmp_i, config=nanoda_cfg_i, ephemeral_tmp=nd_tmp_i,
                    allowed_ro_dirs=readonly_check_dirs, extra_env={"LEAN_PATH": lean_path_str},
                )
                if exp_sbx_i.timed_out or exp_sbx_i.exit_code != 0 or exp_sbx_i.escape_violations_detected or not exp_sbx_i.stdout.strip():
                    return {
                        "ok": False, "phase": "exportshard_fail_closed", "module": m_nd,
                        "exit_code": exp_sbx_i.exit_code, "stderr_tail": exp_sbx_i.stderr[-500:],
                        "elapsed_sec": round(_time.monotonic() - t0, 3),
                    }
                exp_f_i = nd_tmp_i / f"_export_{idx_nd}.txt"
                exp_f_i.write_text(exp_sbx_i.stdout, encoding="utf-8")
                ncfg_f_i = nd_tmp_i / f"_ncfg_{idx_nd}.json"
                ncfg_f_i.write_text(json.dumps({
                    "export_file_path": str(exp_f_i), "use_stdin": False,
                    "permitted_axioms": allowed_ax_i, "unpermitted_axiom_hard_error": True,
                    "nat_extension": True, "string_extension": True, "print_success_message": True, "num_threads": 2,
                }), encoding="utf-8")
                nd_sbx_i = run_sandboxed([str(nanoda_bin_i), str(ncfg_f_i)], cwd=nd_tmp_i, config=nanoda_cfg_i, ephemeral_tmp=nd_tmp_i)
                if nd_sbx_i.timed_out or nd_sbx_i.exit_code != 0 or nd_sbx_i.escape_violations_detected:
                    return {
                        "ok": False, "phase": "nanoda_independent_kernel", "module": m_nd,
                        "exit_code": nd_sbx_i.exit_code, "stderr_tail": nd_sbx_i.stderr[-500:],
                        "elapsed_sec": round(_time.monotonic() - t0, 3),
                    }
            return None

        tcb_base_cmd, tcb_ro_dirs = _resolve_lean_tool_cmd(lean_bin, KERNEL_TCB_LEAN, "plumb_kernel_tcb")
        tcb_tmp_i = check_tmp / "tcb_tmp"
        tcb_tmp_i.mkdir(parents=True, exist_ok=True)
        insp_tmp_i = check_tmp / "insp_tmp"
        insp_tmp_i.mkdir(parents=True, exist_ok=True)
        insp_base_cmd_i, insp_ro_dirs_i = (
            _resolve_lean_tool_cmd(lean_bin, INSPECT_LEAN, "plumb_inspect") if not prepin_only else ([], [])
        )

        import concurrent.futures as _cf_insp4
        with _cf_insp4.ThreadPoolExecutor(max_workers=4) as _insp4_pool:
            _f_lc_i = _insp4_pool.submit(_insp_run_lc) if run_extra_kernels else None
            _f_nd_i = _insp4_pool.submit(_insp_run_nanoda) if run_extra_kernels else None
            _f_tcb_i = _insp4_pool.submit(
                run_sandboxed,
                [*tcb_base_cmd, *scope_args, "--", *ordered_inspect_mods],
                cwd=staged_dir, config=step_cfg, ephemeral_tmp=tcb_tmp_i,
                allowed_ro_dirs=[KERNEL_TCB_LEAN.parent, *tcb_ro_dirs, *readonly_check_dirs],
                extra_env={"LEAN_PATH": lean_path_str},
            )
            _f_insp_i = (
                _insp4_pool.submit(
                    run_sandboxed,
                    [*insp_base_cmd_i, *scope_args, "--", *ordered_inspect_mods],
                    cwd=staged_dir, config=step_cfg, ephemeral_tmp=insp_tmp_i,
                    allowed_ro_dirs=[INSPECT_LEAN.parent, *insp_ro_dirs_i, *readonly_check_dirs],
                    extra_env={"LEAN_PATH": lean_path_str},
                )
                if not prepin_only
                else None
            )
            lc_err_i = _f_lc_i.result() if _f_lc_i is not None else None
            nd_err_i = _f_nd_i.result() if _f_nd_i is not None else None
            tcb_sbx = _f_tcb_i.result()
            insp_sbx = _f_insp_i.result() if _f_insp_i is not None else None

        if lc_err_i is not None:
            return lc_err_i
        if nd_err_i is not None:
            return nd_err_i
        if tcb_sbx.timed_out or tcb_sbx.escape_violations_detected or tcb_sbx.exit_code != 0:
            return {
                "ok": False,
                "phase": "plumb_kernel_tcb",
                "exit_code": tcb_sbx.exit_code,
                "timed_out": tcb_sbx.timed_out,
                "stderr_tail": tcb_sbx.stderr[-500:],
                "elapsed_sec": round(_time.monotonic() - t0, 3),
            }
        tcb_lines = [ln for ln in tcb_sbx.stdout.splitlines() if ln.strip().startswith("{")]
        if not tcb_lines:
            return {
                "ok": False, "phase": "plumb_kernel_tcb_json",
                "error": "PlumbKernelTcb emitted no JSON report",
                "elapsed_sec": round(_time.monotonic() - t0, 3),
            }
        tcb_report = json.loads(tcb_lines[-1])

        lint_report: Dict[str, Any] = {"declarations": {}, "meta_code_violations": []}
        if not prepin_only and insp_sbx is not None:
            if insp_sbx.timed_out or insp_sbx.escape_violations_detected or insp_sbx.exit_code != 0:
                return {
                    "ok": False,
                    "phase": "plumb_inspect",
                    "exit_code": insp_sbx.exit_code,
                    "timed_out": insp_sbx.timed_out,
                    "cpu_rlimit_exceeded": insp_sbx.cpu_rlimit_exceeded,
                    "escape_violations_detected": list(insp_sbx.escape_violations_detected),
                    "stdout_tail": insp_sbx.stdout[-500:],
                    "stderr_tail": insp_sbx.stderr[-500:],
                    "elapsed_sec": round(_time.monotonic() - t0, 3),
                }

            json_lines = [ln for ln in insp_sbx.stdout.splitlines() if ln.strip().startswith("{")]
            if not json_lines:
                return {
                    "ok": False, "phase": "plumb_inspect_json",
                    "error": "PlumbInspect emitted no JSON report",
                    "elapsed_sec": round(_time.monotonic() - t0, 3),
                }
            lint_report = json.loads(json_lines[-1])
        tcb_decls = dict(tcb_report.get("declarations") or {})
        lint_decls = dict(lint_report.get("declarations") or {})
        decls: Dict[str, Any] = {}
        tcb_mismatches_i: List[str] = []
        for d_k, tcb_d in tcb_decls.items():
            lint_d = lint_decls.get(d_k) or {}
            if lint_d and (
                lint_d.get("pp_type") != tcb_d.get("pp_type")
                or sorted(lint_d.get("axioms") or []) != sorted(tcb_d.get("axioms") or [])
                or lint_d.get("transitive_closure_sha256") != tcb_d.get("transitive_closure_sha256")
            ):
                tcb_mismatches_i.append(f"PlumbKernelTcb vs PlumbInspect mismatch on `{d_k}`")
            decls[d_k] = {
                **tcb_d,
                "junk_div_by_zero": bool(lint_d.get("junk_div_by_zero", False)),
                "non_vacuity": lint_d.get("non_vacuity") or {},
                "necessity_audit": lint_d.get("necessity_audit") or {},
            }
        merged_viols = list(tcb_report.get("meta_code_violations") or [])
        for lv in (lint_report.get("meta_code_violations") or []):
            if lv not in merged_viols:
                merged_viols.append(lv)
        for mm_i in tcb_mismatches_i:
            merged_viols.append({"tcb_mismatch": mm_i})
        report = {"meta_code_violations": merged_viols, "declarations": decls}

        out_targets: Dict[str, Any] = {}
        query_list = list(target_declarations or [])
        if query_list:
            for tname in query_list:
                matched = _match_declaration(decls, tname, primary_mod)
                if matched is None:
                    return {
                        "ok": False,
                        "phase": "target_resolution",
                        "error": f"Target declaration {tname!r} not found in modules {compiled_mods}",
                        "available_declarations": sorted(decls.keys()),
                        "elapsed_sec": round(_time.monotonic() - t0, 3),
                    }
                full_name, info = matched
                pp_ty = info["pp_type"].strip()
                stmt_repr = f"PP_ALL:{pp_ty}"
                out_targets[full_name] = {
                    "kind": info["kind"],
                    "is_prop": info.get("is_prop", False),
                    "pp_type": pp_ty,
                    "pp_all_type": pp_ty,
                    "statement_representation": stmt_repr,
                    "statement_canonical_sha256": compute_formalization_canonical_sha256(stmt_repr),
                    "canonical_sha256": info.get("canonical_sha256") or sha256_text(info.get("canonical_repr", "")),
                    "transitive_closure_sha256": info.get("transitive_closure_sha256") or sha256_text(info.get("transitive_statement_closure", "")),
                    "closure_fuel_exceeded": bool(info.get("closure_fuel_exceeded", False)),
                    "local_type_deps": list(info.get("local_type_deps", [])),
                    "axioms": list(info.get("axioms", [])),
                    "junk_div_by_zero": bool(info.get("junk_div_by_zero", False)),
                    "non_vacuity": info.get("non_vacuity", {}),
                    "necessity_audit": info.get("necessity_audit", {}),
                }
        else:
            for full_name, info in decls.items():
                pp_ty = info["pp_type"].strip()
                stmt_repr = f"PP_ALL:{pp_ty}"
                out_targets[full_name] = {
                    "kind": info["kind"],
                    "is_prop": info.get("is_prop", False),
                    "pp_type": pp_ty,
                    "pp_all_type": pp_ty,
                    "statement_representation": stmt_repr,
                    "statement_canonical_sha256": compute_formalization_canonical_sha256(stmt_repr),
                    "canonical_sha256": info.get("canonical_sha256") or sha256_text(info.get("canonical_repr", "")),
                    "transitive_closure_sha256": info.get("transitive_closure_sha256") or sha256_text(info.get("transitive_statement_closure", "")),
                    "closure_fuel_exceeded": bool(info.get("closure_fuel_exceeded", False)),
                    "local_type_deps": list(info.get("local_type_deps", [])),
                    "axioms": list(info.get("axioms", [])),
                    "junk_div_by_zero": bool(info.get("junk_div_by_zero", False)),
                    "non_vacuity": info.get("non_vacuity", {}),
                    "necessity_audit": info.get("necessity_audit", {}),
                }

        is_ok_final = not bool(report.get("meta_code_violations"))
        res_payload: Dict[str, Any] = {
            "ok": is_ok_final,
            "soundness_tcb_verified": run_extra_kernels,
            "second_kernel_leanchecker": run_extra_kernels,
            "third_kernel_nanoda": run_extra_kernels,
            "prepin_only": bool(prepin_only),
            "primary_module": primary_mod,
            "modules": compiled_mods,
            "ordered_inspect_modules": ordered_inspect_mods,
            "meta_code_violations": report.get("meta_code_violations", []),
            "targets": out_targets,
            "elapsed_sec": round(_time.monotonic() - t0, 3),
        }
        # When `_keep_inproc_tcb_bundle=True` and inspection succeeded cleanly, keep staged/build
        # directories with SHA-256 hashes of every `.lean` and `.olean` file so an immediate in-process
        # `verify_lean_artifact(..., _reuse_inproc_tcb_bundle=...)` skips redundant CST + compile + TCB
        # while still re-checking every hash and running PlumbInspect + leanchecker + nanoda fresh.
        if (
            _keep_inproc_tcb_bundle
            and is_ok_final
            and compile_sbx is not None
            and not any_sorry_warning
            and not any_unexpected_output
        ):
            file_sha256s = {rel: sha256_file(staged_dir / rel) for rel in lean_rels}
            olean_sha256s = {
                o.relative_to(merged_olean_dir).as_posix(): sha256_file(o)
                for o in sorted(merged_olean_dir.rglob("*.olean"))
            }
            if olean_sha256s:
                keep_dirs = True
                res_payload["_inproc_tcb_bundle"] = {
                    "staged_dir": str(staged_dir),
                    "build_out_dir": str(build_out_dir),
                    "merged_olean_dir": str(merged_olean_dir),
                    "lean_rels": list(lean_rels),
                    "compiled_mods": list(compiled_mods),
                    "primary_mod": primary_mod,
                    "ordered_inspect_mods": list(ordered_inspect_mods),
                    "file_sha256s": file_sha256s,
                    "olean_sha256s": olean_sha256s,
                    "v_mode": v_mode_insp,
                    "permitted_names": list(permitted_names_insp),
                    "lean_bin": str(lean_bin),
                    "compile_sbx": compile_sbx,
                    "tcb_sbx": tcb_sbx,
                    "tcb_report": tcb_report,
                    "needs_lake_libs": bool(needs_lake_libs),
                    "lake_paths": [str(p) for p in lake_paths],
                    "lake_ro_dirs": [str(p) for p in lake_ro_dirs],
                    "has_sorry_warning": bool(any_sorry_warning),
                }
        return res_payload
    except VerificationError as exc_ve_i:
        return {
            "ok": False,
            "phase": "toolchain_integrity_fail_closed",
            "error": exc_ve_i.message,
            "elapsed_sec": round(_time.monotonic() - t0, 3),
        }
    finally:
        if not keep_dirs:
            shutil.rmtree(staged_dir, ignore_errors=True)
            shutil.rmtree(build_out_dir, ignore_errors=True)
        shutil.rmtree(check_tmp, ignore_errors=True)
