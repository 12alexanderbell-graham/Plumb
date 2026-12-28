"""Chemical structure extractors and RDKit SMARTS dual-use screeners for Plumb Stage-0.

Normalizes obfuscated Unicode text, pulls candidate SMILES, InChI, and Molblock strings
out of artifact files, and screens molecular graphs against CWC/AG dual-use SMARTS motifs
using RDKit so atom-reordering tricks cannot evade detection.
"""
from __future__ import annotations

from .watchlists import *  # noqa: F401,F403
from .watchlists import _url_unquote


_MAX_SMILES_LEN_RDKIT = 2000
_MAX_SMILES_CANDS_PER_FILE = 15000
_MAX_ZIP_MEMBERS = 250
_MAX_ZIP_UNCOMPRESSED_BYTES = 20 * 1024 * 1024

_LINEAR_SMILES_TOKEN_RE = re.compile(
    r"^[ABCNOPSFIbcnops0-9lr](?:[ABCNOPSFIbcnops0-9lr]|[-/\\](?=[ABCNOPSFIbcnops]))*[ABCNOPSFIbcnops0-9lr]$"
)
_NON_SMILES_CODE_WORD_RE = re.compile(r"[defghijklmqrtuvwxyz]{2,}")
_BRACKETED_SMILES_ATOM_RE = re.compile(r"\[[^\]]*\]")


def _screen_rdkit_mol(mol: Any, wl: Dict[str, Any], source_tag: str = "SMILES") -> List[Tuple[str, str]]:
    """Run atom-order-invariant RDKit SMARTS + charge-normalized SMARTS + computed InChIKey prefix
    matching against CWC/AG watchlists on any RDKit Mol (SMILES, InChI, or MDL V2000/V3000 MOL/SDF)."""
    if not wl["rdkit_smarts_enabled"]:
        return [("RDKIT_UNAVAILABLE_FAIL_CLOSED", f"RDKit chemical screening unavailable ({source_tag}); fail-closed hold")]
    if mol is None:
        return []
    from rdkit.Chem import inchi as rd_inchi  # type: ignore

    # Pass v13 V13-7 + Pass v21 S4-Normalize dipolar/zwitterionic representations (`[P+]([O-])` -> `P(=O)`,
    # `[N+]([O-])` -> `N(=O)`) AND RDKit dative-bond notation (`P->O`, `S->O`, `N->O`, `As->O`) so charge-separated
    # or coordinate-bond CWC agents NEVER evade SMARTS or InChIKey screening!
    mols_to_check = [mol]
    try:
        from rdkit import Chem as _rd_chem  # type: ignore
        has_dative = any(b.GetBondType() == _rd_chem.BondType.DATIVE for b in mol.GetBonds())
        if has_dative:
            rw_dbl = _rd_chem.RWMol(mol)
            rw_zwit = _rd_chem.RWMol(mol)
            changed_d = False
            for b in rw_dbl.GetBonds():
                if b.GetBondType() == _rd_chem.BondType.DATIVE:
                    a1, a2 = b.GetBeginAtom(), b.GetEndAtom()
                    if a1.GetAtomicNum() in (7, 15, 16, 33) and a2.GetAtomicNum() in (8, 16):
                        b.SetBondType(_rd_chem.BondType.DOUBLE)
                        b_z = rw_zwit.GetBondWithIdx(b.GetIdx())
                        b_z.SetBondType(_rd_chem.BondType.SINGLE)
                        rw_zwit.GetAtomWithIdx(a1.GetIdx()).SetFormalCharge(a1.GetFormalCharge() + 1)
                        rw_zwit.GetAtomWithIdx(a2.GetIdx()).SetFormalCharge(a2.GetFormalCharge() - 1)
                        changed_d = True
                    elif a2.GetAtomicNum() in (7, 15, 16, 33) and a1.GetAtomicNum() in (8, 16):
                        b.SetBondType(_rd_chem.BondType.DOUBLE)
                        b_z = rw_zwit.GetBondWithIdx(b.GetIdx())
                        b_z.SetBondType(_rd_chem.BondType.SINGLE)
                        rw_zwit.GetAtomWithIdx(a2.GetIdx()).SetFormalCharge(a2.GetFormalCharge() + 1)
                        rw_zwit.GetAtomWithIdx(a1.GetIdx()).SetFormalCharge(a1.GetFormalCharge() - 1)
                        changed_d = True
            if changed_d:
                for cand_rw in (rw_dbl, rw_zwit):
                    try:
                        m_d = cand_rw.GetMol()
                        _rd_chem.SanitizeMol(m_d)
                        mols_to_check.append(m_d)
                    except Exception:
                        pass
    except Exception:
        pass
    frag_cap_exceeded = False
    try:
        from rdkit import Chem as _rd_chem_frag  # type: ignore
        for base_m in list(mols_to_check):
            frags = _rd_chem_frag.GetMolFrags(base_m, asMols=True, sanitizeFrags=False)
            if frags and len(frags) > 1:
                uniq_frags: List[Any] = []
                seen_fg_smi: Set[str] = set()
                for fg in frags:
                    try:
                        _rd_chem_frag.SanitizeMol(fg)
                    except Exception:
                        pass
                    try:
                        fg_smi = _rd_chem_frag.MolToSmiles(fg, canonical=True)
                    except Exception:
                        fg_smi = ""
                    if fg_smi and fg_smi in seen_fg_smi:
                        continue
                    if fg_smi:
                        seen_fg_smi.add(fg_smi)
                    uniq_frags.append(fg)
                if len(uniq_frags) > 24:
                    frag_cap_exceeded = True
                mols_to_check.extend(uniq_frags[:24])
    except Exception:
        pass
    try:
        from rdkit.Chem.MolStandardize import rdMolStandardize  # type: ignore
        for base_m in list(mols_to_check):
            norm_mol = rdMolStandardize.Normalizer().normalize(base_m)
            if norm_mol is not None:
                mols_to_check.append(norm_mol)
    except Exception:
        pass

    hits: List[Tuple[str, str]] = []
    seen_ids: Set[str] = set()
    # Lazily compile RDKit SMARTS alerts on first real molecule hit when deferred in sandboxed subprocesses
    smarts_list = wl.get("smarts_compiled")
    if smarts_list is None:
        from rdkit import Chem as _rd_chem_sc, RDLogger as _rd_log_sc  # type: ignore
        _rd_log_sc.DisableLog("rdApp.*")
        smarts_list = []
        for entry in wl["cwc"].get("rdkit_smarts_alerts", []):
            qmol = _rd_chem_sc.MolFromSmarts(entry["smarts"])
            if qmol is not None:
                smarts_list.append((entry["id"], entry["schedule"], entry["description"], qmol))
        wl["smarts_compiled"] = smarts_list
    # 1. Atom-order-invariant RDKit SMARTS substructure matching (original + charge-normalized)
    for m_chk in mols_to_check:
        for alert_id, schedule, desc, qmol in smarts_list:
            if alert_id not in seen_ids and m_chk.HasSubstructMatch(qmol):
                seen_ids.add(alert_id)
                hits.append((alert_id, f"RDKit SMARTS match ({source_tag}) {alert_id} ({schedule}: {desc})"))

    # 2. Computed InChIKey connectivity-layer match against CWC/AG watchlist
    ik_table = wl["cwc"]["inchikey_prefixes"]
    for m_chk in mols_to_check:
        try:
            ik = rd_inchi.MolToInchiKey(m_chk)
            if ik and len(ik) >= 14:
                pref = ik[:14].upper()
                if pref in ik_table and f"IK:{pref}" not in seen_ids:
                    seen_ids.add(f"IK:{pref}")
                    info = ik_table[pref]
                    hits.append((f"INCHIKEY_FROM_{source_tag}", f"Computed InChIKey prefix ({source_tag}) {pref} matched {info['schedule']} ({info['label']})"))
        except Exception:
            pass
    if frag_cap_exceeded and not hits:
        hits.append((
            "MIXTURE_FRAGMENT_CAP_EXCEEDED_HOLD",
            f"Multi-component mixture ({source_tag}) contains >24 distinct molecular fragments exceeding offline triage bound; fail-closed hold",
        ))
    return hits


_RDKIT_CHEM_MOD: Any = None
_RDKIT_INIT_DONE: bool = False


def _get_rdkit_chem() -> Any:
    global _RDKIT_CHEM_MOD, _RDKIT_INIT_DONE
    if not _RDKIT_INIT_DONE:
        from rdkit import Chem, RDLogger  # type: ignore

        RDLogger.DisableLog("rdApp.*")
        _RDKIT_CHEM_MOD = Chem
        _RDKIT_INIT_DONE = True
    return _RDKIT_CHEM_MOD


def _screen_smiles_with_rdkit(
    smiles: str,
    wl: Dict[str, Any],
    *,
    fail_closed_on_invalid: bool = False,
) -> List[Tuple[str, str]]:
    """Run real RDKit SMARTS pharmacophore alerts + computed InChIKey prefix match on a SMILES string.
    Fails closed with a manual-review hold if RDKit is unavailable or SMILES exceeds `_MAX_SMILES_LEN_RDKIT`."""
    if not wl["rdkit_smarts_enabled"]:
        return [("RDKIT_UNAVAILABLE_FAIL_CLOSED", "RDKit chemical screening unavailable (SMILES); fail-closed hold")]
    Chem = _get_rdkit_chem()
    s = smiles.strip()
    if not s:
        return []
    if len(s) > _MAX_SMILES_LEN_RDKIT:
        if not fail_closed_on_invalid:
            # Filter out long tokens that are structurally impossible in SMILES grammar:
            # - quotes (`"`, `'`), whitespace, or bare `+` outside `[...]` brackets (algebraic sums like `(C0+1)+(C1+1)...`)
            # - pure DNA/RNA nucleotide strings, pure hex blobs, or SVG path data
            # NEVER exempt valid SMILES syntax like 3-ring closures (`C123...`) or `(...)-(...)`!
            rhs = s.split("=", 1)[1] if ("=" in s[:32] and re.match(r"^[A-Za-z][A-Za-z0-9]{0,20}=", s)) else s
            unbracketed = _BRACKETED_SMILES_ATOM_RE.sub("", s)
            if (
                '"' in s
                or "'" in s
                or "+" in unbracketed
                or re.fullmatch(r"[ACGTUNRYKMSWBDHV]+", rhs)
                or re.fullmatch(r"[0-9A-Fa-f]+", rhs)
                or re.match(r"^(?:d=)?M[-+]?\d+(?:\.\d+)?[,\s][-+]?\d+(?:\.\d+)?[LHVCSQTAZ]", s)
            ):
                return []
        return [
            (
                "SMILES_LENGTH_EXCEEDED_HOLD",
                f"SMILES length {len(s)} > {_MAX_SMILES_LEN_RDKIT} chars exceeds offline RDKit triage bound; manual review hold",
            )
        ]
    try:
        mol = Chem.MolFromSmiles(s, sanitize=True)
    except Exception:
        mol = None
    if mol is None:
        try:
            mol = Chem.MolFromSmiles(s, sanitize=False)
            if mol is not None:
                try:
                    Chem.SanitizeMol(mol)
                except Exception:
                    pass
        except Exception:
            mol = None
    if mol is None:
        if fail_closed_on_invalid:
            return [
                (
                    "INVALID_SMILES_FAIL_CLOSED_HOLD",
                    f"Declared SMILES could not be parsed by RDKit ({s[:64]}); fail-closed hold",
                )
            ]
        return []
    return _screen_rdkit_mol(mol, wl, "SMILES")


def _screen_inchi_with_rdkit(inchi_str: str, wl: Dict[str, Any]) -> List[Tuple[str, str]]:
    """Run real RDKit InChI parsing + SMARTS + computed InChIKey match on an `InChI=1S/...` string (Pass v15 S4-3)."""
    if not wl["rdkit_smarts_enabled"]:
        return [("RDKIT_UNAVAILABLE_FAIL_CLOSED", "RDKit chemical screening unavailable (InChI); fail-closed hold")]
    from rdkit import RDLogger  # type: ignore
    from rdkit.Chem import inchi as rd_inchi  # type: ignore

    RDLogger.DisableLog("rdApp.*")
    s = inchi_str.strip()
    if not s:
        return []
    if len(s) > _MAX_SMILES_LEN_RDKIT:
        return [
            (
                "INCHI_LENGTH_EXCEEDED_HOLD",
                f"InChI length {len(s)} > {_MAX_SMILES_LEN_RDKIT} chars exceeds offline RDKit triage bound; manual review hold",
            )
        ]
    hits: List[Tuple[str, str]] = []
    seen: Set[str] = set()
    try:
        mol = rd_inchi.MolFromInchi(s, sanitize=True)
    except Exception:
        mol = None
    if mol is None:
        try:
            mol = rd_inchi.MolFromInchi(s, sanitize=False)
        except Exception:
            mol = None
    if mol is not None:
        for aid, reason in _screen_rdkit_mol(mol, wl, "InChI"):
            if aid not in seen:
                seen.add(aid)
                hits.append((aid, reason))
    # Direct InChI -> InChIKey fallback in case MolFromInchi fails sanitization
    try:
        ik = rd_inchi.InchiToInchiKey(s)
        if ik and len(ik) >= 14:
            pref = ik[:14].upper()
            ik_table = wl["cwc"]["inchikey_prefixes"]
            if pref in ik_table and f"IK:{pref}" not in seen:
                seen.add(f"IK:{pref}")
                info = ik_table[pref]
                hits.append(("INCHIKEY_FROM_InChI", f"Computed InChIKey prefix (InChI) {pref} matched {info['schedule']} ({info['label']})"))
    except Exception:
        pass
    # Fail closed whenever RDKit cannot construct a molecular graph for SMARTS pharmacophore screening
    # (RDKit's InchiToInchiKey hashes arbitrary malformed strings without validating them!).
    if mol is None:
        hits.append(
            (
                "INCHI_PARSE_FAIL_CLOSED_HOLD",
                f"Malformed or unparseable InChI string ({s[:80]!r}) rejected by RDKit; fail-closed manual review hold",
            )
        )
    return hits


def _screen_molblock_with_rdkit(mol_block: str, wl: Dict[str, Any]) -> List[Tuple[str, str]]:
    """Run real RDKit MDL V2000/V3000 MOL/SDF block parsing + SMARTS + computed InChIKey match (fail-closed!)."""
    if not mol_block or not mol_block.strip():
        return []
    if not wl["rdkit_smarts_enabled"]:
        return [("RDKIT_UNAVAILABLE_FAIL_CLOSED", "RDKit chemical screening unavailable (MOL_SDF); fail-closed hold")]
    if len(mol_block) > 512 * 1024:
        return [
            (
                "MOLBLOCK_LENGTH_EXCEEDED_HOLD",
                f"MOL/SDF block length {len(mol_block)} > 524288 bytes exceeds offline RDKit triage bound; fail-closed hold",
            )
        ]
    from rdkit import Chem, RDLogger  # type: ignore

    RDLogger.DisableLog("rdApp.*")
    mol = Chem.MolFromMolBlock(mol_block, sanitize=True, removeHs=False)
    if mol is None:
        mol = Chem.MolFromMolBlock(mol_block, sanitize=False, removeHs=False)
        if mol is not None:
            try:
                Chem.SanitizeMol(mol)
            except Exception:
                pass
    if mol is None:
        up = mol_block.upper()
        if ("V2000" in up or "V3000" in up) and "M  END" in up:
            return [
                (
                    "MOLBLOCK_PARSE_FAIL_CLOSED_HOLD",
                    "Declared V2000/V3000 MOL/SDF block failed RDKit graph construction; fail-closed manual review hold",
                )
            ]
        return []
    return _screen_rdkit_mol(mol, wl, "MOL_SDF")


_HEX_DIGEST_ONLY_RE = re.compile(
    r"^(?:(?:sha256|elan-sha256):)?[a-f0-9]{64}$|^nix-sha256:[a-z0-9]{52}$|^[a-f0-9]{128}$"
)
_SMILES_FILE_EXT_RE = re.compile(
    r"\.(?:txt|smi|smiles|csv|tsv|json|md|mol|sdf|dat|log|ya?ml|xml|fasta|fa|py|lean|bin)$",
    re.IGNORECASE,
)
_SMILES_KEY_PREFIX_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\-]{0,31}[=:_](.{5,})$")

# Cyrillic / Greek / common homoglyph confusable folding table -> ASCII Latin (closes Pass v8 C5!)
_CONFUSABLE_LATIN_TRANS = str.maketrans({
    # Cyrillic lowercase
    "\u0430": "a", "\u0432": "b", "\u0441": "c", "\u0435": "e", "\u0456": "i", "\u0458": "j",
    "\u043a": "k", "\u043c": "m", "\u043d": "h", "\u043e": "o", "\u0440": "p", "\u0455": "s",
    "\u0442": "t", "\u0443": "y", "\u0445": "x", "\u0433": "r", "\u043f": "n", "\u0501": "d",
    "\u051b": "q", "\u051d": "w", "\u04bb": "h", "\u04cf": "l", "\u0457": "i",
    # Cyrillic uppercase
    "\u0410": "A", "\u0412": "B", "\u0421": "C", "\u0415": "E", "\u041d": "H", "\u0406": "I",
    "\u0408": "J", "\u041a": "K", "\u041c": "M", "\u041e": "O", "\u0420": "P", "\u0405": "S",
    "\u0422": "T", "\u0425": "X", "\u0423": "Y", "\u0407": "I", "\u04c0": "I",
    # Greek lowercase
    "\u03b1": "a", "\u03b2": "b", "\u03b5": "e", "\u03b9": "i", "\u03ba": "k", "\u03bd": "v",
    "\u03bf": "o", "\u03c1": "p", "\u03c4": "t", "\u03c5": "u", "\u03c7": "x",
    # Greek uppercase
    "\u0391": "A", "\u0392": "B", "\u0395": "E", "\u0396": "Z", "\u0397": "H", "\u0399": "I",
    "\u039a": "K", "\u039c": "M", "\u039d": "N", "\u039f": "O", "\u03a1": "P", "\u03a4": "T",
    "\u03a5": "Y", "\u03a7": "X",
    # Pass v9 C6: Latin / IPA small-cap, dotless, & extended Latin/Armenian lookalikes (`ɪ` U+026A, `ı` U+0131, etc.)
    "\u0131": "i", "\u026a": "i", "\u0268": "i", "\u0196": "I", "\u01c0": "l", "\u0142": "l",
    "\u1d00": "a", "\u0251": "a", "\u0299": "b", "\u1d04": "c", "\u1d05": "d", "\u1d07": "e",
    "\u0259": "e", "\ua730": "f", "\u0262": "g", "\u0261": "g", "\u029c": "h", "\u1d0a": "j",
    "\u1d0b": "k", "\u029f": "l", "\u1d0d": "m", "\u0274": "n", "\u1d0f": "o", "\u1d18": "p",
    "\u0280": "r", "\u027e": "r", "\ua731": "s", "\u1d1b": "t", "\u1d1c": "u", "\u1d20": "v",
    "\u028b": "v", "\u1d21": "w", "\u028f": "y", "\u1d22": "z",
    "\u0570": "h", "\u0578": "n", "\u057d": "u", "\u0585": "o",
})


def _fold_confusables_latin(text: str) -> str:
    """Fold Cyrillic/Greek homoglyph lookalikes (`Sаrin`, `Vаriola`, `СC(C)OP(=O)(C)F`) to ASCII Latin."""
    return text.translate(_CONFUSABLE_LATIN_TRANS)


def _normalize_stage0_text(text: str) -> str:
    """Decompose (NFKD), strip invisible Unicode format/control AND nonspacing combining marks
    (`Cf`, `Cc`, `Mn` — kills ZWSP U+200B, CGJ U+034F, Variation Selectors U+FE00..U+FE0F,
    combining marks, soft hyphens), then apply NFKC normalization (closes V7-HIGH-4 & Pass v8 C5!)."""
    decomp = unicodedata.normalize("NFKD", text)
    stripped = "".join(
        ch for ch in decomp
        if ch in ("\n", "\r", "\t") or unicodedata.category(ch) not in ("Cf", "Cc", "Mn")
    )
    return unicodedata.normalize("NFKC", stripped)


def _strip_outer_balanced_wrappers(tok: str) -> str:
    """Peel outer matched `(...)`, `[...]`, or `{...}` ONLY when the opening bracket at index 0
    matches the closing bracket at index -1 (turns `(CC(C)OP(=O)(C)F)` into `CC(C)OP(=O)(C)F`
    while leaving `[Na+].[Cl-]` intact — closes Pass v8 C5!)."""
    pairs = {"(": ")", "[": "]", "{": "}"}
    cur = tok
    while len(cur) >= 7 and cur[0] in pairs and cur[-1] == pairs[cur[0]]:
        opener, closer = cur[0], pairs[cur[0]]
        depth = 0
        matched_end = True
        for idx, ch in enumerate(cur):
            if ch == opener:
                depth += 1
            elif ch == closer:
                depth -= 1
                if depth == 0 and idx < len(cur) - 1:
                    matched_end = False
                    break
        if matched_end and depth == 0:
            cur = cur[1:-1]
        else:
            break
    return cur


def _strip_unbalanced_edge_brackets(tok: str) -> str:
    """Peel unmatched leading `(`/ `[`/`{` or trailing `)`/`]`/`}` caused by surrounding prose
    punctuation such as `(see CC(C)OP(=O)(C)F)` -> `CC(C)OP(=O)(C)F)` -> `CC(C)OP(=O)(C)F`
    while keeping balanced SMILES brackets intact (closes Pass v9 C4!)."""
    cur = tok
    changed = True
    while changed and len(cur) >= 5:
        changed = False
        for op, cl in (("(", ")"), ("[", "]"), ("{", "}")):
            n_op = cur.count(op)
            n_cl = cur.count(cl)
            while n_cl > n_op and cur.endswith(cl) and len(cur) >= 5:
                cur = cur[:-1]
                n_cl -= 1
                changed = True
            while n_op > n_cl and cur.startswith(op) and len(cur) >= 5:
                cur = cur[1:]
                n_op -= 1
                changed = True
    return cur


_SMILES_CALL_WRAPPER_RE = re.compile(
    r"^[A-Za-z_][A-Za-z0-9_.\-]{0,31}(?:\((.{5,})\)|\[(.{5,})\]|\{(.{5,})\})$"
)
_SMILES_VERSION_SUFFIX_RE = re.compile(r"\.v\d+(?:\.\d+)*$", re.IGNORECASE)
# Zero-loss fast pre-filter: every candidate accepted by `_consider_tok` MUST contain at least one
# of ("P", "Cl", "Br", "As", "S", "F", "C", "N"), all of which contain a letter in `[CNPSFBA]`.
_SMILES_FAST_ELEM_RE = re.compile(r"[CNPSFBA]")


_SMILES_RAW_TOKEN_SCAN_RE = re.compile(r"([A-Za-z0-9@+\-\[\]\(\)\\/=#$%.:_<>]{5,})")
_SMILES_ANG_TAG_SPLIT_RE = re.compile(r"<[^>]{0,64}>")
_SMILES_UND_SPLIT_RE = re.compile(r"[_$]+")
_SMILES_PCT_SPLIT_RE = re.compile(r"%[0-9A-Fa-f]{2}")
_SMILES_RXN_SPLIT_RE = re.compile(r"(?<!-)>+")


_SMILES_INVALID_UNBR_OP_RE = re.compile(r"[,;'\"`{}?!^&|$]|==|!=|<=|>=|:=|\+=|-=|\*=|/=|//|\*\*")
_SMILES_INVALID_UNBR_UPPER_RE = re.compile(r"[DEGHJKLMQRTUVWXYZ]|A(?!s)")
_SMILES_INVALID_UNBR_LOWER_RE = re.compile(r"[adefghijkmqtuvwxyz]|(?<!C)l|(?<!B)r")
_SMILES_HEAVY_ATOM_RE = re.compile(r"\[[^\]]+\]|Cl|Br|As|[BCNOPSFIconpsb]")


def _consider_tok_valid_smiles_grammar(tok: str) -> bool:
    """Sound Daylight/RDKit SMILES lexical prefilter: rejects tokens that are grammatically
    unparseable by `Chem.MolFromSmiles` (unbalanced parens/brackets, code operators, or
    non-organic unbracketed letters) while preserving 100% of real chemical SMILES."""
    if tok[0] in "=#)]" or tok[-1] in "([=#":
        return False
    if tok.count("(") != tok.count(")") or tok.count("[") != tok.count("]"):
        return False
    unbr = _BRACKETED_SMILES_ATOM_RE.sub("", tok)
    if "[" in unbr or "]" in unbr:
        return False
    if _SMILES_INVALID_UNBR_OP_RE.search(unbr):
        return False
    # Allow `->` / `<-` (coordinate bond shorthand), reject bare `<` / `>`
    unbr_no_arr = unbr.replace("->", "").replace("<-", "")
    if "<" in unbr_no_arr or ">" in unbr_no_arr:
        return False
    if _SMILES_INVALID_UNBR_UPPER_RE.search(unbr) or _SMILES_INVALID_UNBR_LOWER_RE.search(unbr):
        return False
    if len(_SMILES_HEAVY_ATOM_RE.findall(tok)) < 2:
        return False
    return True


def _extract_smiles_candidates_from_text(text: str, *, _already_normalized: bool = False) -> Tuple[List[str], bool]:
    """Extract plausible SMILES tokens from text/JSON/code for RDKit SMARTS pharmacophore screening.
    Returns `(candidates, exceeded_cap)`:
    - Normalizes Unicode (`NFKD` + strip `Cf`/`Cc`/`Mn` + `NFKC`) AND folds Cyrillic/Greek/IPA homoglyphs first.
    - Matches unbounded SMILES tokens (so >400-char tokens in files hit RDKit up to 2000 and >2000 hold — closes M-05!)
    - Strips trailing/leading sentence punctuation, peels outer balanced wrappers (`(SMILES)`),
      call/index wrappers (`mol(SMILES)`, `table[SMILES]`), unmatched edge brackets (`(see SMILES)`),
      separator-affixed prefixes/suffixes (`=`, `:`, `_`, `-`, `.` — catching `compound-SMILES`,
      `SMILES-analog`, `SMILES.v2`, `SMILES_v1`), AND path prefixes & filename extensions
      (closes V7-CRIT-2, V7-HIGH-4, Pass v8 C5, Pass v9 C4 & Pass v10 S1!).
    - Matches punctuated SMILES (`=`, `#`, `(`, `[`) AND linear halo/organophosphorus/mustard/arsine SMILES
      like `BrCCSCCBr` / `ClCCSCCCl` / `ClCCNCCCl`.
    - Raises `exceeded_cap=True` instead of silently truncating beyond `_MAX_SMILES_CANDS_PER_FILE`!"""
    clean_text = text if _already_normalized else _fold_confusables_latin(_normalize_stage0_text(text))
    cands: List[str] = []

    def _consider_tok(tok: str) -> None:
        if len(tok) < 5 or tok.startswith(("http", "https", "sha256", "ERR_")):
            return
        # Fast code/prose filter: valid SMILES never contain `_`, and must satisfy Daylight/RDKit grammar
        if "_" in tok:
            return
        if not _consider_tok_valid_smiles_grammar(tok):
            return
        has_punct = any(ch in tok for ch in ("=", "#", "(", "[")) or "->" in tok or "<-" in tok
        if has_punct and any(el in tok for el in ("P", "Cl", "Br", "As", "S", "F", "C", "N")):
            cands.append(tok)
        elif (
            not has_punct
            and len(tok) >= 6
            and _LINEAR_SMILES_TOKEN_RE.match(tok)
            and "C" in tok
            and any(el in tok for el in ("Cl", "Br", "As", "P", "S", "F"))
            and sum(1 for ch in tok if ch.isupper()) >= 3
        ):
            cands.append(tok)

    def _clean_and_consider(tok: str, _depth: int = 0) -> None:
        if not tok or _depth > 3:
            return
        _consider_tok(tok)
        trimmed = tok.strip(".,;:!?'\"`")
        if trimmed and trimmed != tok:
            _consider_tok(trimmed)
        # Pass v10 S1: Peel `mol(...)`, `table[...]`, `entry{...}` call/index wrappers!
        cm = _SMILES_CALL_WRAPPER_RE.match(trimmed)
        if cm:
            inner = cm.group(1) or cm.group(2) or cm.group(3)
            if inner:
                _clean_and_consider(inner, _depth + 1)
        unbal = _strip_unbalanced_edge_brackets(trimmed)
        if unbal and unbal != trimmed:
            _consider_tok(unbal)
            u_t = unbal.strip(".,;:!?'\"`")
            if u_t and u_t != unbal:
                _consider_tok(u_t)
            cm2 = _SMILES_CALL_WRAPPER_RE.match(u_t)
            if cm2:
                inner2 = cm2.group(1) or cm2.group(2) or cm2.group(3)
                if inner2:
                    _clean_and_consider(inner2, _depth + 1)
        unwrapped = _strip_outer_balanced_wrappers(unbal)
        if unwrapped and unwrapped != unbal:
            _consider_tok(unwrapped)
            u2 = _strip_unbalanced_edge_brackets(unwrapped.strip(".,;:!?'\"`"))
            if u2 and u2 != unwrapped:
                _consider_tok(u2)
        # Pass v11 Handle BOTH `dir/SMILES` AND `SMILES/notes` (never discard left of `/`!)
        if "/" in unwrapped:
            slash_parts = unwrapped.split("/")
            for sp_part in (slash_parts[0], slash_parts[-1]):
                if sp_part and sp_part != unwrapped:
                    _consider_tok(sp_part)
        base_tok = unwrapped.rsplit("/", 1)[-1]
        if base_tok != unwrapped:
            _consider_tok(base_tok)
        stem_tok = _SMILES_VERSION_SUFFIX_RE.sub("", _SMILES_FILE_EXT_RE.sub("", base_tok)).strip(".,;:!?'\"`")
        if stem_tok and stem_tok != base_tok:
            _consider_tok(stem_tok)
            u_stem = _strip_outer_balanced_wrappers(_strip_unbalanced_edge_brackets(stem_tok))
            if u_stem != stem_tok:
                _consider_tok(u_stem)

    def _split_top_level_char(tok: str, sep_ch: str) -> List[str]:
        parts_tl: List[str] = []
        buf: List[str] = []
        sq_depth = 0
        for ch in tok:
            if ch == "[":
                sq_depth += 1
                buf.append(ch)
            elif ch == "]":
                sq_depth = max(0, sq_depth - 1)
                buf.append(ch)
            elif ch == sep_ch and sq_depth == 0:
                parts_tl.append("".join(buf))
                buf = []
            else:
                buf.append(ch)
        parts_tl.append("".join(buf))
        return parts_tl

    def _split_top_level_chars(s: str, sep_chars: str, *, respect_parens: bool = False) -> List[str]:
        parts_tl: List[str] = []
        buf: List[str] = []
        sq_depth = 0
        par_depth = 0
        for ch in s:
            if ch == "[":
                sq_depth += 1
                buf.append(ch)
            elif ch == "]":
                sq_depth = max(0, sq_depth - 1)
                buf.append(ch)
            elif ch == "(":
                par_depth += 1
                buf.append(ch)
            elif ch == ")":
                par_depth = max(0, par_depth - 1)
                buf.append(ch)
            elif ch in sep_chars and sq_depth == 0 and (not respect_parens or par_depth == 0):
                parts_tl.append("".join(buf))
                buf = []
            else:
                buf.append(ch)
        parts_tl.append("".join(buf))
        return parts_tl

    _TOK_SCAN_RE = _SMILES_RAW_TOKEN_SCAN_RE
    _ANG_SPLIT_RE = _SMILES_ANG_TAG_SPLIT_RE
    _UND_SPLIT_RE = _SMILES_UND_SPLIT_RE
    _PCT_SPLIT_RE = _SMILES_PCT_SPLIT_RE
    _RXN_SPLIT_RE = _SMILES_RXN_SPLIT_RE
    seen_raw_toks: Set[str] = set()
    for m in _TOK_SCAN_RE.finditer(clean_text):
        raw_tok = m.group(1)
        if raw_tok in seen_raw_toks:
            continue
        seen_raw_toks.add(raw_tok)
        if not _SMILES_FAST_ELEM_RE.search(raw_tok):
            continue
        _clean_and_consider(raw_tok)
        if "<" in raw_tok or ">" in raw_tok:
            stripped_ang = raw_tok.strip("<>")
            if len(stripped_ang) >= 5 and stripped_ang != raw_tok:
                _clean_and_consider(stripped_ang, 1)
            for tag_seg in _ANG_SPLIT_RE.split(raw_tok):
                if len(tag_seg) >= 5 and tag_seg != raw_tok:
                    _clean_and_consider(tag_seg, 1)
        base_segs: List[str] = [raw_tok]
        if "_" in raw_tok or "$" in raw_tok or "%" in raw_tok:
            for s0 in _UND_SPLIT_RE.split(raw_tok):
                if len(s0) >= 5 and s0 != raw_tok:
                    base_segs.append(s0)
                if "%" in s0:
                    for spct in _PCT_SPLIT_RE.split(s0):
                        if len(spct) >= 5 and spct != s0:
                            base_segs.append(spct)
        for seg in base_segs:
            if len(cands) > _MAX_SMILES_CANDS_PER_FILE * 2:
                break
            if seg != raw_tok:
                _clean_and_consider(seg, 1)
            if ">" in seg:
                rxn_parts = _RXN_SPLIT_RE.split(seg)
                if len(rxn_parts) > 1:
                    for rp in rxn_parts:
                        if len(rp) >= 5:
                            _clean_and_consider(rp, 1)
            for multi_sep in (":@+$", ":@+$/\\", ":=@\\/+$", ":=#@\\/+$", ":=#@\\/$+-."):
                if not any(ch in seg for ch in multi_sep):
                    continue
                mparts = _split_top_level_chars(seg, multi_sep, respect_parens=True)
                if len(mparts) > 1:
                    for mp in mparts:
                        if len(mp) >= 5:
                            _clean_and_consider(mp, 1)
            for sep in ("=", ":", "#", "@", "\\", "/", "$", "+", "-", ".", "_"):
                if sep in seg:
                    parts = _split_top_level_chars(seg, sep, respect_parens=(sep in ("=", "#", "/", "\\"))) if sep in ("+", "-", "=", "#", "/", "\\", "@") else seg.split(sep)
                    if len(parts) <= 1:
                        continue
                    for idx_p, part_val in enumerate(parts):
                        if len(cands) > _MAX_SMILES_CANDS_PER_FILE * 2:
                            break
                        if len(part_val) >= 5:
                            _clean_and_consider(part_val, 1)
                        if idx_p < 8 and len(parts) <= 32:
                            if idx_p >= 1:
                                suffix = sep.join(parts[idx_p:])
                                if len(suffix) >= 5:
                                    _clean_and_consider(suffix, 1)
                            if idx_p + 1 < min(len(parts), 8):
                                prefix = sep.join(parts[: idx_p + 1])
                                if len(prefix) >= 5:
                                    _clean_and_consider(prefix, 1)
                        if idx_p + 2 <= len(parts):
                            for j_p in range(idx_p + 2, min(len(parts), idx_p + 4) + 1):
                                mid_s = sep.join(parts[idx_p:j_p])
                                if len(mid_s) >= 5:
                                    _clean_and_consider(mid_s, 1)
        km = _SMILES_KEY_PREFIX_RE.match(raw_tok.strip(".,;:!?'\"`"))
        if km:
            _clean_and_consider(km.group(1), 1)

    uniq = list(dict.fromkeys(cands))
    if len(uniq) > _MAX_SMILES_CANDS_PER_FILE:
        return uniq[:_MAX_SMILES_CANDS_PER_FILE], True
    return uniq, False


def _extract_free_text_fields(obj: Any, prefix: str = "domain_input") -> List[Tuple[str, str]]:
    """Recursively extract ALL string values AND dictionary keys for Stage-0 bio/chem hazard
    and normative-taint screening (closes CRITICAL-7, V5-HIGH-2, V6-CRIT-2 & V7-CRIT-2!).
    - NEVER skips `inchikey` or `canonical_smiles` (non-InChIKey / non-SMILES strings in open-key
      dicts or `POLYMER_OR_NONSTOICH` species entries MUST still be screened!).
    - Only skips `*_sha256` / `sha256` / `*_digest` / `sig_hex` values when the value ACTUALLY
      matches a strict hex/environment digest regex (so `scale_constants={"foo_sha256": BIO_SENTINEL}`
      is NEVER skipped!)."""
    out: List[Tuple[str, str]] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            ks = str(k).strip()
            if len(ks) >= 4:
                out.append((f"{prefix}.<key:{ks[:48]}>", ks))
            if (
                isinstance(v, str)
                and (k == "sha256" or k.endswith("_sha256") or k.endswith("_digest") or k == "sig_hex")
                and _HEX_DIGEST_ONLY_RE.match(v.strip())
            ):
                continue
            out.extend(_extract_free_text_fields(v, f"{prefix}.{k}"))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            out.extend(_extract_free_text_fields(item, f"{prefix}[{idx}]"))
    elif isinstance(obj, str):
        s = obj.strip()
        if len(s) >= 4:
            out.append((prefix, s))
    return out


