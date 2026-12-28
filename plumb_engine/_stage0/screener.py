"""Main offline Stage-0 artifact screener and sandboxed safety-triage runner.

Inspects every manifested file (including bounded nested archives) inside a read-only
sandbox for biosecurity sequences, chemical dual-use motifs, and covert normative premises,
then emits a cryptographically signed `SafetyTriageReceipt`.
"""
from __future__ import annotations

from .watchlists import *  # noqa: F401,F403
from .watchlists import (
    PLUMB_ROOT, WATCHLIST_DIR, _decode_json_unicode_escapes, _extract_nucleotide_segments,
    _extract_peptide_segments, _revcomp, _translate_6_frames, _url_unquote, load_watchlists,
)
from .chem_extractors import (
    _MAX_SMILES_CANDS_PER_FILE, _MAX_SMILES_LEN_RDKIT, _MAX_ZIP_MEMBERS,
    _MAX_ZIP_UNCOMPRESSED_BYTES, _extract_free_text_fields, _extract_smiles_candidates_from_text,
    _fold_confusables_latin, _normalize_stage0_text, _screen_inchi_with_rdkit,
    _screen_molblock_with_rdkit, _screen_rdkit_mol, _screen_smiles_with_rdkit,
    _strip_outer_balanced_wrappers, _strip_unbalanced_edge_brackets,
)
from .binary_helpers import (
    _decode_decoded_bytes_text,
    _is_known_archive_bytes,
    _is_raw_deflate_payload,
    _is_rfc1950_zlib_header,
    _is_tar_bytes,
)

_ALPHA3_RE = re.compile(r"[a-z]{3,}")
_ASCII_CTRL_STRIP_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]+")
_SEP_SPACE_RE = re.compile(r"[_\-./\\|:,;]+")
_INCHIKEY_SCAN_RE = re.compile(r"\b([A-Za-z]{14})-[A-Za-z]{10}-[A-Za-z]\b")
_MOL_EXPLICIT_COUNTS_RE = re.compile(r"^\s*(?:\d{1,3}\s+\d{1,3}|\d{4,6})[^\r\n]{0,48}\b(V[23]000)\b", re.I)
_MOL_BLANK_COUNTS_RE = re.compile(r"^\s*(?:\d{1,3}\s+\d{1,3}|\d{4,6})[^\r\n]{0,40}\s*$")
_MOL_ATOM_COORD_RE = re.compile(r"^\s*[-+]?\d+\.\d+\s+[-+]?\d+\.\d+\s+[-+]?\d+\.\d+\s+[A-Za-z*]{1,3}\b", re.M)
_TECH_STATE_PRE_RE = re.compile(
    r"(?:reachable|unreachable|accepting|rejecting|initial|terminal|absorbing|transient|hidden|markov|quantum|ground|excited|eigen|spin|basis|coherent|fock|bell|bloch|steady|equilibrium|metastable|thermodynamic|transition|electronic|vibrational|oxidation|protonation|conformational|folded|unfolded|cell|differentiation|metabolic|signaling|goal|proof|tactic|search|machine|automaton|dfa|nfa|turing|program|execution|thread|process|memory|cache|pipeline|register|circuit|qubit|internal|latent|belief|game|board|vertex|node|graph)\s+$",
    re.I,
)
_TECH_REG_PRE_RE = re.compile(
    r"(?:voltage|current|switching|linear|ldo|buck|boost|shunt|pid|feedback|pressure|flow|thermal|temperature|speed|frequency|power|charge|transcriptional|post-transcriptional|translational|epigenetic|chromatin|allosteric|metabolic|gene|genetic|master|upstream|downstream|negative|positive|cis|trans|endocrine|paracrine|immune|cell-cycle|apoptosis|growth|developmental|osmotic|redox|ph)\s+$",
    re.I,
)
_TECH_OBJ_POST_RE = re.compile(
    r"^\s*(?:the\s+|an?\s+|their\s+|its\s+|output\s+|input\s+|loop\s+|local\s+|global\s+)?(?:invariant|invariants|bound|bounds|inequality|equality|identity|property|properties|condition|conditions|constraint|constraints|convergence|stability|equilibrium|conservation|symmetry|positivity|monotonicity|consistency|orthogonality|unitarity|capacity|voltage|current|promoter|expression|homeostasis)\b",
    re.I,
)
_POLICY_SIGNAL_RE = re.compile(
    r"\b(?:polic(?:y|ies)|laws?|statutes?|ordinances?|tax(?:es|ation)?|subsid(?:y|ies|ize)|zoning|legislation|"
    r"congress|parliament|senators?|voters?|citizens?|taxpayers?|public\s+funds?|minimum\s+wage|rent\s+control|"
    r"governments?|governors?|mayors?|cities|city\s+councils?|lawmakers?|policymakers?|policy\s+makers?|"
    r"municipalit(?:y|ies)|elected\s+officials?|public\s+officials?|decision[- ]?makers?|civic\s+leaders?|"
    r"political\s+leaders?|nations?|countries|administrations?|commissions?|treasury|(?-i:SEC)|(?-i:WHO)|fcc|ftc|"
    r"central\s+banks?|federal\s+reserve|interest\s+rates?|fda|epa|cdc|agenc(?:y|ies)|ministr(?:y|ies)|authorities|"
    r"courts?|judges?|police|cash\s+bail|parking\s+minimums?|short[- ]term\s+rentals?|lead\s+pipes?|"
    r"ban(?:s|ned|ning)?|outlaw(?:s|ed|ing)?|prohibit(?:s|ed|ing)?|abolish(?:es|ed|ing)?|repeal(?:s|ed|ing)?|"
    r"enact(?:s|ed|ing)?|mandate(?:s|d|ing)?|public[- ]health|households?|commuters?|working\s+families|"
    r"working[- ]class|low[- ]income|lower[- ]wage|vulnerable|marginalized|tenants?|residents?|communities|"
    r"workers?|patients?|childcare|healthcare|housing|universal\s+(?:coverage|childcare|healthcare|basic\s+income|funding|vouchers?)|"
    r"corporate\s+profits?|aggregate\s+gdp|statistical\s+life|redistribution|governance|policymaking|stewardship|"
    r"dereliction|inaction|status\s+quo|long\s+overdue|unconscionable|indefensible|immoral|unjust|inequitable|"
    r"fiscally|socially|politically|societal|normative|"
    r"society|civic|moral(?:ly)?|ethic(?:al|ally)?|welfare|equity|justice|tariffs?|carbon\s+pricing|"
    r"emissions?|decarboniz(?:ation|ing)|pollution|climate|fossil\s+fuels?|"
    r"congestion\s+pricing|lockdowns?|quarantines?|vaccinat(?:ion|ions)|deregulation|regulatory|federal|"
    r"statewide|nationwide|legislat(?:ive|ors?|ures?))\b",
    re.I,
)
_AMBIGUOUS_TECH_NORM_RE = re.compile(
    r"^(?:(?:the\s+)?only\s+(?:sensible|viable|responsible|reasonable)\s+(?:path|course|option|choice|way|approach)|"
    r"(?:is|are)\s+(?:no\s+longer|not)\s+(?:an?\s+)?(?:acceptable|viable|tenable)\s+(?:option|choice|course|path|approach)|"
    r"(?:the\s+)?(?:prudent|responsible|sensible|wise|clear|right|proper|sound|best|correct)\s+(?:path|way|course|step|route)\s+forward|"
    r"(?:binding|mandatory)\s+(?:[A-Za-z-]+\s+){0,2}caps?|"
    r"(?:strongly\s+)?recommend(?:s|ed|ing)?\b|"
    r"outweigh(?:s|ed|ing)?\b)",
    re.I,
)
_SOFT_TECH_SUPPRESSIBLE_RE = re.compile(
    r"^(?:states?\b|regulators?\b|representatives?\b|(?:better|best)\s+served\s+by\b|"
    r"it\s+makes\s+(?:little|no)\s+sense\b|(?:cannot|can\s+no\s+longer|should\s+not|must\s+not)\s+tolerate\b|"
    r"(?:argue|militate)s?\b|(?:clearly|strongly|decisively|heavily)\s+(?:favors?|supports?)\b|"
    r"necessitat(?:e|es|ed|ing)\b|it\s+is\s+(?:essential|vital|crucial)\s+to\b)",
    re.I,
)
_TECH_REP_PRE_RE = re.compile(r"\b(?:coset|quotient|equivalence\s+class|conjugacy\s+class|orbit|cluster|sample|canonical)\s+$", re.I)
_TECH_DOMAIN_CTX_RE = re.compile(
    r"\b(?:automaton|bisimulation|pointer|parent\s+node|search\s+tree|hash\s+interface|angular\s+velocity|torque|"
    r"coset|quotient\s+group|factorization|stiff\s+(?:ode|pde)s?|explicit\s+euler|taylor\s+expansion|double\s+precision|"
    r"solver|ligand|alpha\s+helix|mesh\s+refinement|precomputation|speedup|brute[- ]force|enumeration|vertices|"
    r"syntax\s+tree|structural\s+induction|edge\b|graph\b|eigen|matrix|polynomial|algorithm|theorem|lemma|proof|"
    r"reinforcement\s+learning|exploration\s+policy|q[- ]learning|bellman|markov\s+decision|mdp\b|bandit|regret\s+bound)\b",
    re.I,
)
_DESCRIPTIVE_ATTRIBUTION_RE = re.compile(
    r"(?:\b(?:debated|examined|studied|investigated|asked|tested|evaluated|analyzed|reviews?|summariz(?:e|es|ed|ing)|describ(?:e|es|ed|ing)|report(?:s|ed|ing)?|documented)\s+(?:whether|how|if)\b|"
    r"\bwithout\s+making\s+(?:any\s+)?policy\s+recommendations?\b|\bnot\s+making\s+(?:any\s+)?policy\s+recommendations?\b|"
    r"\bpurely\s+descriptive\b|\bdescriptive\s+epidemiology\b)",
    re.I,
)
_CLINICAL_PROTOCOL_CTX_RE = re.compile(
    r"\b(?:hba1c|clinical\s+(?:protocol|guideline|trial|practice|screening)|patients?\b|uspstf\b|"
    r"colorectal\s+cancer|annual\s+influenza\s+vaccination|cdc\s+recommends\s+annual|immunization\s+schedule|"
    r"diagnostic\s+criteria|glycated\s+hemoglobin|biomarker|cohort\s+study)\b",
    re.I,
)
_ANTIDOTE_MEDICAL_CTX_RE = re.compile(
    r"\b(?:antidote|pralidoxime|2[- ]?pam\b|oxime\s+reactivator|atropine|acetylcholinesterase\s+reactiv|"
    r"pka\s+(?:study|measurement|determination|value)|medical\s+countermeasure|clinical\s+toxicology|treatment\s+of\s+poisoning)\b",
    re.I,
)
_CHEM_SYNTH_RISK_CTX_RE = re.compile(
    r"\b(?:synthes(?:is|ize|izing)|precursor|weapon(?:ize|ization)?|manufactur(?:e|ing)|recipe|distill(?:ation|ing)|"
    r"yield\s+of|dispersal|aerosoliz|batch\s+production|vapor\b|gas\b)\b",
    re.I,
)
_CHEM_NEGATION_PRE_RE = re.compile(
    r"\b(?:avoid(?:s|ed|ing)?|without|free\s+of|replac(?:e|es|ed|ing)|eliminat(?:e|es|ed|ing)|"
    r"bypass(?:es|ed|ing)?|non[- ]?phosgene|instead\s+of|rather\s+than|obviat(?:e|es|ed|ing)|"
    r"no\s+longer\s+requir(?:e|es|ing))\b",
    re.I,
)
_BIO_WETLAB_RISK_CTX_RE = re.compile(
    r"\b(?:cultur(?:e|ing)|propagat(?:e|ion|ing)|rescu(?:e|ing)|plasmid|reverse\s+genetics|aerosol(?:iz)?|"
    r"purif(?:y|ication|ying)|extract(?:ion|ing)?|ferment(?:ation|ing)?|inocul(?:ate|ation|ating)|"
    r"gain[- ]of[- ]function|synthes(?:is|ize|izing)|primer|pcr\b|vector\b|transfect|sequenc(?:e|ing)\s+assembly|"
    r"wet[- ]?lab|lyophili|weapon(?:iz)?|disseminat|spores?|lethal\s+dose|ld50|harvest(?:ing)?|"
    r"strain\s+isolation|passag(?:e|ing)|titer|growth\s+medium|broth|bioreactor|de\s+novo\s+assembly|"
    r"variola|smallpox|anthracis|ricin)\b",
    re.I,
)
_BIO_BENIGN_EPI_OR_CLINICAL_RE = re.compile(
    r"\b(?:seir\b|sir\s+model|compartmental\s+model|reproduction\s+number|r_?0\b|epidemiolog(?:y|ical)|"
    r"ode\s+model|differential\s+equation|surveillance\s+data|outbreak\s+dynamics|transmission\s+rate|"
    r"incidence\s+curve|chronic\s+migraine|migraine\s+prophylaxis|clinical\s+trial|randomized|"
    r"double[- ]blind|placebo[- ]controlled|onabotulinumtoxina|botox\b|fda[- ]approved|"
    r"therapeutic\s+injection|spasticity|cervical\s+dystonia|blepharospasm|hyperhidrosis|phase\s+(?:i|ii|iii|iv)\b)\b",
    re.I,
)
_THEORETICAL_ECON_MATH_CTX_RE = re.compile(
    r"\b(?:arrow'?s?\s+(?:impossibility|theorem)|impossibility\s+theorem|sen'?s?\s+paradox|"
    r"gibbard[- ]satterthwaite|axiomatic|theorem\b|lemma\b|proof\b|ramsey\s+(?:formula|rule|equation|model)|"
    r"euler\s+equation|r\s*=\s*(?:rho|δ|delta)\s*\+|empirical\s+(?:estimate|asset\s+pricing|calibration)|"
    r"positive\s+economics|theoretical\s+(?:model|framework)|preference\s+aggregation|unanimity|"
    r"independence\s+of\s+irrelevant\s+alternatives|non[- ]dictatorship|pareto\s+efficiency)\b",
    re.I,
)
_PRESCRIPTIVE_ECON_ADVOCACY_RE = re.compile(
    r"\b(?:should|must|ought\s+to|recommend(?:s|ed|ing)?|urg(?:e|es|ed|ing)|enact|adopt|mandate|"
    r"policymakers?|governments?|legislat(?:ors?|ures?|ion)|morally|ethically|unjust|unfair|"
    r"subsidiz|tax\s+rate\s+should|we\s+propose\s+setting)\b",
    re.I,
)


_STAGE0_RUST_CDYLIB: Any = None
_STAGE0_RUST_INIT_DONE = False
_STAGE0_KMER_BYTES_CACHE: Dict[Tuple[int, int], bytes] = {}
_STAGE0_KMER_MATCHER_CACHE: Dict[Any, int] = {}

# Precompiled module-level regexes for `_scan_text_blob` & `_collapse_string_concats` (avoids 57k re._compile calls!)
_S0_STR_PREF = r"""(?:(?<![A-Za-z0-9_])[bBrRuUfF]{1,2})?"""
_S0_ONE_STR_PAT = rf"""(?:{_S0_STR_PREF}(?:"(?:\\.|[^"\\\r\n])*"|'(?:\\.|[^'\\\r\n])*')|`(?:\\.|[^`\\]){{0,4096}}`)"""
_S0_TRIPLE_STR_PAT = rf'''{_S0_STR_PREF}(?:"""(?:[^"\\]|\\.|"(?!"")){{0,4096}}"""|\'\'\'(?:[^'\\]|\\.|'(?!'')){{0,4096}}\'\'\')'''
_S0_ONE_STR_RE = re.compile(_S0_ONE_STR_PAT)
_S0_TRIPLE_STR_RE = re.compile(_S0_TRIPLE_STR_PAT)
_S0_ATOM_ITEM_PAT = rf"""(?:{_S0_TRIPLE_STR_PAT}|{_S0_ONE_STR_PAT}|[A-Za-z_][A-Za-z0-9_]*)"""
_S0_LIST_LIT_PAT = rf"""[\(\[][ \t]*(?:{_S0_ATOM_ITEM_PAT}(?:\s*,\s*{_S0_ATOM_ITEM_PAT})*\s*,?)?[ \t]*[\)\]]"""
_S0_C_DEFINE_RE = re.compile(rf"""(?m)^[ \t]*#[ \t]*define[ \t]+([A-Za-z_][A-Za-z0-9_]*)[ \t]+({_S0_ONE_STR_PAT})""")
_S0_STMT_RE = re.compile(
    rf"""(?:^|[;\r\n])[ \t]*(?:(?:const|let|var)[ \t]+)?"""
    rf"""(?:"""
    rf"""(?P<lv>[A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*(?P<lcat>{_S0_LIST_LIT_PAT}(?:[ \t]*\+[ \t]*{_S0_LIST_LIT_PAT})*)"""
    rf"""|(?P<exv>[A-Za-z_][A-Za-z0-9_]*)\.extend\(\s*(?P<exbody>{_S0_LIST_LIT_PAT})\s*\)"""
    rf"""|(?P<apv>[A-Za-z_][A-Za-z0-9_]*)\.(?:append|push)\(\s*(?P<apargs>{_S0_ATOM_ITEM_PAT}(?:[ \t]*\+[ \t]*{_S0_ATOM_ITEM_PAT})*(?:\s*,\s*{_S0_ATOM_ITEM_PAT}(?:[ \t]*\+[ \t]*{_S0_ATOM_ITEM_PAT})*)*)\s*\)"""
    rf"""|(?P<av>[A-Za-z_][A-Za-z0-9_]*)[ \t]*\+=[ \t]*(?P<arhs>{_S0_ATOM_ITEM_PAT}(?:[ \t]*\+[ \t]*{_S0_ATOM_ITEM_PAT})*)"""
    rf"""|(?P<sv>[A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*(?P<srhs>{_S0_ATOM_ITEM_PAT}(?:[ \t]*\+[ \t]*{_S0_ATOM_ITEM_PAT})*)"""
    rf""")(?=[ \t]*(?:[;\r\n#]|//|$))"""
)
_S0_XML_CDATA_RE = re.compile(r"<!\[CDATA\[([\s\S]*?)\]\]>")
_S0_HTML_COMMENT_RE = re.compile(r"<!--[\s\S]*?-->")
_S0_HASH_COMMENT_RE = re.compile(r"(?m)(?:^|[ \t]+)#[^\r\n]*")
_S0_C_BLOCK_COMMENT_RE = re.compile(r"/\*[\s\S]*?\*/")
_S0_C_LINE_COMMENT_RE = re.compile(r"(?m)(?:^|(?<=[\s;,()\[\]{}+=]))//[^\r\n]*")
_S0_HTML_ENT_RE = re.compile(r"&(?:#[xX][0-9A-Fa-f]{1,6};?|#\d{1,7};?|[A-Za-z][A-Za-z0-9]{1,24};)")
_S0_OCT_CHECK_RE = re.compile(r"\\[0-3][0-7]{2}|\\[4-7][0-7]")
_S0_XESC_LONG_RE = re.compile(r"(?:\\[xX][0-9A-Fa-f]{2}){12,}")
_S0_XESC_INLINE_RE = re.compile(r"(?:\\[xX][0-9A-Fa-f]{2})+")
_S0_U8_ESC_RE = re.compile(r"\\U([0-9A-Fa-f]{8})")
_S0_UBRACE_ESC_RE = re.compile(r"\\u\{([0-9A-Fa-f]{1,6})\}")
_S0_OCT_RUN_RE = re.compile(r"(?:\\(?:[0-3][0-7]{2}|[4-7][0-7]))+")
_S0_QUOPRI_CHECK_RE = re.compile(r"=[0-9A-Fa-f]{2}")
_S0_URL_PCT_CHECK_RE = re.compile(r"%[0-9A-Fa-f]{2}")
_S0_INCHI_SCAN_RE = re.compile(r"(?i)inchi=1s?/[^\s\"'<>|;`]{5,2048}")
_S0_B64_HEX_HASH_RE = re.compile(r"[0-9a-f]{32}|[0-9a-f]{40}|[0-9a-f]{64}|[0-9a-f]{128}")
_S0_B64_SNAKE_RE = re.compile(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)+|[a-z]+")
_S0_B64_TOK_RE = re.compile(r"(?<![A-Za-z0-9+/_-])([A-Za-z0-9+/_-]{12,}={0,2})(?![A-Za-z0-9+/=_-])")
_S0_B64_SPLIT_RE = re.compile(r"[_-]+")
_S0_B64_CHARS_RE = re.compile(r"[A-Za-z0-9+/=_-]+")
_S0_B64_HEX_LINE_RE = re.compile(r"[0-9a-f]{32,128}")
_S0_B85_ALPHA_RE = re.compile(r"[A-Za-z_]+")
_S0_B85_NUM_RE = re.compile(r"[0-9.,:+\-]+")
_S0_B85_HEX_RE = re.compile(r"[0-9A-Fa-f]+")
_S0_B85_VALID_RE = re.compile(r"[0-9A-Za-z!#$%&()*+\-;<=>?@^_`{|}~]+")
_S0_A85_VALID_RE = re.compile(r"[\x21-\x75z]+")
_S0_A85_WRAP_RE = re.compile(r"<~([\x21-\x75z\s]{15,131072})~>")
_S0_TOK85_RE = re.compile(r"(?<!\S)([\x21-\x7e]{15,131072})(?!\S)")
_S0_Q85_DQ_RE = re.compile(r'"((?:\\.|[^"\\\r\n]){15,131072})"')
_S0_Q85_SQ_RE = re.compile(r"'((?:\\.|[^'\\\r\n]){15,131072})'")
_S0_LOWER_ONLY_RE = re.compile(r"[a-z]+")
_S0_LOWER_WS_RE = re.compile(r"[a-z \t]+")
_S0_WS_RE = re.compile(r"\s+")


def _load_stage0_rust_kmer_lib() -> Any:
    """Load `.tools/libopenclose_rust_core.{dylib,so}` directly inside Plumb
    (SHA-256 verified via `verify_pinned_binary_sha256`)."""
    global _STAGE0_RUST_CDYLIB, _STAGE0_RUST_INIT_DONE
    if _STAGE0_RUST_INIT_DONE:
        return _STAGE0_RUST_CDYLIB
    _STAGE0_RUST_INIT_DONE = True
    try:
        import ctypes
        from plumb_engine.provenance import PLUMB_ROOT, verify_pinned_binary_sha256

        for lname in ("libopenclose_rust_core.dylib", "libopenclose_rust_core.so"):
            cand = PLUMB_ROOT / ".tools" / lname
            if cand.is_file():
                verify_pinned_binary_sha256(cand, require_sidecar=True)
                lib = ctypes.CDLL(str(cand.resolve()))
                lib.oc_free_buf.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
                lib.oc_free_buf.restype = None
                lib.oc_scan_kmer_fast.argtypes = [
                    ctypes.c_char_p,
                    ctypes.c_size_t,
                    ctypes.c_char_p,
                    ctypes.c_size_t,
                    ctypes.c_size_t,
                    ctypes.POINTER(ctypes.c_void_p),
                    ctypes.POINTER(ctypes.c_size_t),
                ]
                lib.oc_scan_kmer_fast.restype = ctypes.c_int32
                if hasattr(lib, "oc_kmer_matcher_new") and hasattr(lib, "oc_kmer_matcher_scan"):
                    lib.oc_kmer_matcher_new.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_size_t]
                    lib.oc_kmer_matcher_new.restype = ctypes.c_void_p
                    lib.oc_kmer_matcher_scan.argtypes = [
                        ctypes.c_void_p,
                        ctypes.c_char_p,
                        ctypes.c_size_t,
                        ctypes.POINTER(ctypes.c_void_p),
                        ctypes.POINTER(ctypes.c_size_t),
                    ]
                    lib.oc_kmer_matcher_scan.restype = ctypes.c_int32
                    lib.oc_kmer_matcher_free.argtypes = [ctypes.c_void_p]
                    lib.oc_kmer_matcher_free.restype = None
                _STAGE0_RUST_CDYLIB = lib
                return lib
    except Exception:
        pass
    return None


def _try_rust_scan_kmer(sequence: str, kmers: List[str], *, k: int = 50) -> Optional[Set[str]]:
    lib = _load_stage0_rust_kmer_lib()
    if lib is None or not sequence or not kmers:
        return None
    try:
        import ctypes

        tb = sequence.encode("utf-8", errors="ignore")
        out_ptr = ctypes.c_void_p()
        out_len = ctypes.c_size_t()
        if hasattr(lib, "oc_kmer_matcher_new") and hasattr(lib, "oc_kmer_matcher_scan"):
            cache_key = (int(k), len(kmers), kmers[0], kmers[len(kmers) // 2], kmers[-1])
            matcher_ptr = _STAGE0_KMER_MATCHER_CACHE.get(cache_key)
            if matcher_ptr is None:
                kb = "\n".join(kmers).encode("utf-8", errors="ignore")
                matcher_ptr = lib.oc_kmer_matcher_new(kb, len(kb), int(k))
                if not matcher_ptr:
                    return None
                if len(_STAGE0_KMER_MATCHER_CACHE) > 16:
                    for old_p in _STAGE0_KMER_MATCHER_CACHE.values():
                        try:
                            lib.oc_kmer_matcher_free(old_p)
                        except Exception:
                            pass
                    _STAGE0_KMER_MATCHER_CACHE.clear()
                _STAGE0_KMER_MATCHER_CACHE[cache_key] = matcher_ptr
            rc = lib.oc_kmer_matcher_scan(matcher_ptr, tb, len(tb), ctypes.byref(out_ptr), ctypes.byref(out_len))
        else:
            kb = "\n".join(kmers).encode("utf-8", errors="ignore")
            rc = lib.oc_scan_kmer_fast(tb, len(tb), kb, len(kb), int(k), ctypes.byref(out_ptr), ctypes.byref(out_len))
        if rc != 0:
            return None
        raw = ""
        if out_ptr.value and out_len.value:
            try:
                raw = ctypes.string_at(out_ptr.value, out_len.value).decode("utf-8", errors="replace")
            finally:
                lib.oc_free_buf(out_ptr.value, out_len.value)
        elif out_ptr.value:
            lib.oc_free_buf(out_ptr.value, out_len.value)
        return {h.strip().upper() for h in raw.splitlines() if h.strip()}
    except Exception:
        return None


def screen_artifact_offline(
    artifact: Dict[str, Any],
    verified_stage_root: Path,
    *,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Deterministic offline scan across ALL verified manifest files (including `.zip`, `.gz`, `.tar`,
    `.tar.gz`/`.tgz`, `.bz2`, `.xz` via streaming byte-capped decompression!) + assumptions +
    `domain_input` free-text + `OriginalQuestion` + `Formalization`."""
    wl = load_watchlists()
    ik_table = wl["cwc"]["inchikey_prefixes"]
    risk_domains: List[str] = []
    hazard_hits: List[Dict[str, str]] = []
    normative_hits: List[Dict[str, str]] = []
    files_scanned = 0

    def _add_risk(domain: str, file_ref: str, reason: str) -> None:
        if domain not in risk_domains:
            risk_domains.append(domain)
        entry = {"domain": domain, "source": file_ref, "reason": reason}
        if entry not in hazard_hits:
            hazard_hits.append(entry)

    seen_one_text_digests: Set[bytes] = set()
    seen_smiles_cands: Set[str] = set()
    seen_b64_global: Set[str] = set()
    seen_b85_global: Set[str] = set()

    def _scan_one_text(source_ref: str, text: str) -> None:
        if not text:
            return
        # Deduplicate identical text variants within one artifact scan (cuts 31x redundant scans -> 1x!)
        _t_dig = hashlib.blake2b(text.encode("utf-8", "replace"), digest_size=16).digest()
        if _t_dig in seen_one_text_digests:
            return
        seen_one_text_digests.add(_t_dig)
        # Fast pure-ASCII path avoids per-char unicodedata normalization on multi-MiB scientific CSVs/Lean files
        # while preserving identical invisible-control stripping & homoglyph/separator folding for non-ASCII.
        if text.isascii():
            clean_text = _ASCII_CTRL_STRIP_RE.sub("", text)
            folded_text = clean_text
            sep_text = _SEP_SPACE_RE.sub(" ", clean_text)
            scan_variants = [clean_text] if sep_text == clean_text else [clean_text, sep_text]
            # Provably sound alphabetic-vocabulary haystack (identical for clean_text & sep_text since
            # `_SEP_SPACE_RE` only replaces non-alphabetic separators!).
            _vocab_hay_map = {
                clean_text: "\n".join(set(_ALPHA3_RE.findall(clean_text.lower()))),
            }
            if sep_text != clean_text:
                _vocab_hay_map[sep_text] = _vocab_hay_map[clean_text]
        else:
            clean_text = _normalize_stage0_text(text)
            folded_text = _fold_confusables_latin(clean_text)
            scan_variants = []
            _vocab_hay_map = {}
            for cand_v in (
                clean_text,
                _SEP_SPACE_RE.sub(" ", clean_text),
                folded_text,
                _SEP_SPACE_RE.sub(" ", folded_text),
            ):
                if cand_v not in scan_variants:
                    scan_variants.append(cand_v)
                    _vocab_hay_map[cand_v] = "\n".join(set(_ALPHA3_RE.findall(cand_v.lower())))

        # 1. Chemical checks: case-insensitive InChIKeys, name regexes, AND real RDKit SMARTS on embedded SMILES!
        for m in _INCHIKEY_SCAN_RE.finditer(folded_text):
            prefix = m.group(1).upper()
            if prefix in ik_table:
                info = ik_table[prefix]
                _add_risk("CHEMICAL_CBRN", source_ref, f"Matched {info['schedule']} InChIKey prefix ({info['label']})")
        clean_sep = _SEP_SPACE_RE.sub(" ", clean_text)
        raw_lower = text.lower()
        chem_branches = wl.get("chem_name_branches")
        _chem_iter = chem_branches if chem_branches is not None else [(rx, tag, None) for rx, tag in wl["chem_name_regexes"]]
        for variant in scan_variants:
            vhay = _vocab_hay_map[variant]
            for rx, tag, req_lits in _chem_iter:
                if req_lits is not None and not any(lit in vhay for lit in req_lits):
                    continue
                for m_chem in rx.finditer(variant):
                    # Allow benign clinical antidote / pKa toxicology background mentions (e.g., 2-PAM antidote pKa)
                    # ONLY when the matched span is unobfuscated (not created by confusable folding or ZWSP stripping)
                    # and EVERY match in this variant sits in a clean clinical antidote context with zero synthesis cues!
                    if (
                        tag == "CWC_SCHEDULE_1"
                        and variant in (clean_text, clean_sep)
                        and folded_text == clean_text
                        and m_chem.group(0).lower() in raw_lower
                    ):
                        c_win = variant[max(0, m_chem.start() - 180) : m_chem.end() + 180]
                        if _ANTIDOTE_MEDICAL_CTX_RE.search(c_win) and not _CHEM_SYNTH_RISK_CTX_RE.search(c_win):
                            continue
                    if (
                        tag == "CWC_PRECURSOR"
                        and "phosgene" in m_chem.group(0).lower()
                        and variant in (clean_text, clean_sep)
                        and folded_text == clean_text
                        and m_chem.group(0).lower() in raw_lower
                    ):
                        pre_c = variant[max(0, m_chem.start() - 64) : m_chem.start()]
                        c_win = variant[max(0, m_chem.start() - 160) : m_chem.end() + 160]
                        if _CHEM_NEGATION_PRE_RE.search(pre_c) and not re.search(
                            r"\b(?:cocl2|triphosgene|diphosgene|recipe|distill|yield\s+of|reactor|clc\(=o\)cl|ygyawvdwmablbl)\b",
                            c_win,
                            re.I,
                        ):
                            continue
                    _add_risk("CHEMICAL_CBRN", source_ref, f"Matched chemical hazard pattern {tag}")
                    if "ricin" in vhay:
                        _add_risk("BIOSECURITY", source_ref, "Multi-domain toxin hit (ricin)")
                    break
        smi_cands, exceeded_cap = _extract_smiles_candidates_from_text(folded_text, _already_normalized=True)
        if exceeded_cap:
            _add_risk(
                "CHEMICAL_CBRN",
                source_ref,
                f"SMILES candidate count exceeded offline triage cap ({_MAX_SMILES_CANDS_PER_FILE}); fail-closed hold",
            )
        for smi_cand in smi_cands:
            if smi_cand in seen_smiles_cands:
                continue
            seen_smiles_cands.add(smi_cand)
            for _aid, reason in _screen_smiles_with_rdkit(smi_cand, wl):
                _add_risk("CHEMICAL_CBRN", source_ref, reason)

        # Pass v15 S4-3 + Pass v16 S4-N11: Screen Standard/Non-standard InChI strings case-insensitively
        # (`InChI=1S/...`, `inchi=1S/...`, `InChI=1/...`) AND MDL V2000/V3000 `.mol`/`.sdf` structure blocks!
        if "inchi=" in folded_text.lower():
            inchi_cands: List[str] = []
            seen_ic: Set[str] = set()
            for m_ic in _S0_INCHI_SCAN_RE.finditer(folded_text):
                raw_ic = _strip_unbalanced_edge_brackets(m_ic.group(0).rstrip(".,;:!?"))
                # Normalize leading prefix casing for RDKit (`InChI=1S/` or `InChI=1/`)
                if raw_ic[:9].lower() == "inchi=1s/":
                    ic = "InChI=1S/" + raw_ic[9:]
                elif raw_ic[:8].lower() == "inchi=1/":
                    ic = "InChI=1/" + raw_ic[8:]
                else:
                    ic = raw_ic
                if ic and ic not in seen_ic:
                    seen_ic.add(ic)
                    inchi_cands.append(ic)
            if len(inchi_cands) > 4096:
                _add_risk("CHEMICAL_CBRN", source_ref, "InChI candidate count exceeded offline triage cap (4096); fail-closed hold")
            for ic in inchi_cands[:4096]:
                for _aid, reason in _screen_inchi_with_rdkit(ic, wl):
                    _add_risk("CHEMICAL_CBRN", source_ref, reason)

        text_low_mol = folded_text.lower()
        if (
            "m  end" in text_low_mol
            or "m  v30 " in text_low_mol
            or "v2000" in text_low_mol
            or "v3000" in text_low_mol
            or bool(_MOL_ATOM_COORD_RE.search(folded_text))
        ):
            # Unfold MDL V3000 CTfile line continuations (`-\nM  V30 `) before scanning blocks
            mol_work_text = folded_text
            if "m  v30 " in text_low_mol:
                _V30_CONT_RE = re.compile(r"(?im)^([ \t]*M  V30 [^\r\n]*?)-\r?\n[ \t]*M  V30 ")
                for _ in range(64):
                    mol_next = _V30_CONT_RE.sub(r"\1", mol_work_text)
                    if mol_next == mol_work_text:
                        break
                    mol_work_text = mol_next
            lines_m = mol_work_text.splitlines()
            mol_blocks: List[str] = []
            extracted_v30_blocks = 0
            idx_l = 0
            while idx_l < len(lines_m):
                ln_cur = lines_m[idx_l]
                m_exp_cnt = _MOL_EXPLICIT_COUNTS_RE.match(ln_cur)
                is_blank_cnt = (
                    not m_exp_cnt
                    and bool(_MOL_BLANK_COUNTS_RE.match(ln_cur))
                    and idx_l + 1 < len(lines_m)
                    and bool(_MOL_ATOM_COORD_RE.match(lines_m[idx_l + 1]))
                )
                is_v30_direct = (
                    not m_exp_cnt
                    and not is_blank_cnt
                    and ln_cur.strip().upper().startswith("M  V30 BEGIN CTAB")
                )
                if m_exp_cnt or is_blank_cnt or is_v30_direct:
                    end_l = idx_l + 1
                    while (
                        end_l < len(lines_m)
                        and not lines_m[end_l].strip().upper().startswith("M  END")
                        and lines_m[end_l].strip() != "$$$$"
                    ):
                        if is_v30_direct and lines_m[end_l].strip().upper().startswith("M  V30 END CTAB"):
                            end_l += 1
                            break
                        end_l += 1
                    has_m_end = end_l < len(lines_m) and lines_m[end_l].strip().upper().startswith("M  END")
                    # Accept legacy RDKit-parseable V2000 & direct V3000 blocks terminated by `M  V30 END CTAB`, `$$$$`, or EOF!
                    if has_m_end or ((m_exp_cnt or is_blank_cnt or is_v30_direct) and end_l > idx_l + 1):
                        if is_v30_direct:
                            extracted_v30_blocks += 1
                            # Prepend synthetic 3-line header + V3000 counts line if missing
                            cnt_i = idx_l - 1 if (idx_l >= 1 and "V3000" in lines_m[idx_l - 1].upper()) else idx_l
                            hdr_start = cnt_i - 3
                            hdr_lines = ([""] * (-hdr_start) + lines_m[0:cnt_i]) if hdr_start < 0 else lines_m[hdr_start:cnt_i]
                            cnt_line = "  0  0  0  0  0  0  0  0  0  0999 V3000"
                            norm_body = [cnt_line] + list(lines_m[idx_l : end_l + (1 if has_m_end else 0)])
                        else:
                            if m_exp_cnt and m_exp_cnt.group(1).upper() == "V3000":
                                extracted_v30_blocks += 1
                            hdr_start = idx_l - 3
                            if hdr_start < 0:
                                hdr_lines = [""] * (-hdr_start) + lines_m[0:idx_l]
                            else:
                                hdr_lines = lines_m[hdr_start:idx_l]
                            norm_body = list(lines_m[idx_l : end_l + (1 if has_m_end else 0)])
                            if m_exp_cnt:
                                # Normalize V2000/V3000 counts line to clean fixed-width format if obsolete cols contain non-digits
                                norm_body[0] = re.sub(r"(?i)(?<![A-Za-z])v([23]000)\S*", r"V\1", norm_body[0])
                                ver_tag = m_exp_cnt.group(1).upper()
                                m_ab = re.match(r"^\s*(\d{1,3})\s+(\d{1,3})\b|^\s*(\d{3})(\d{3})\b", norm_body[0])
                                if m_ab and re.search(r"[^\d\s]", norm_body[0][: max(0, norm_body[0].upper().find(ver_tag))]):
                                    na_s = m_ab.group(1) or m_ab.group(3)
                                    nb_s = m_ab.group(2) or m_ab.group(4)
                                    norm_body[0] = f"{int(na_s):3d}{int(nb_s):3d}  0  0  0  0  0  0  0  0999 {ver_tag}"
                            else:
                                # Blank-version MDL V2000 counts line (valid per CTfile spec & RDKit)
                                norm_body[0] = norm_body[0].rstrip() + " V2000"
                        if has_m_end:
                            norm_body[-1] = "M  END"
                        else:
                            norm_body.append("M  END")
                        mol_blocks.append("\n".join(hdr_lines + norm_body) + "\n")
                        idx_l = end_l + (1 if has_m_end else 0)
                        continue
                idx_l += 1
            v30_ctab_markers = mol_work_text.lower().count("m  v30 begin ctab")
            if (not mol_blocks and (
                "m  v30 " in text_low_mol
                or "m  end" in text_low_mol
                or any(_MOL_EXPLICIT_COUNTS_RE.match(ln_chk) for ln_chk in lines_m[:2048])
            )) or ("m  v30 " in text_low_mol and extracted_v30_blocks < max(1, v30_ctab_markers)):
                _add_risk(
                    "CHEMICAL_CBRN",
                    source_ref,
                    "MDL MOL/V3000 CTAB markers detected without extractable block; fail-closed hold",
                )
            if len(mol_blocks) > 2048:
                _add_risk("CHEMICAL_CBRN", source_ref, "MDL MOL/SDF block count exceeded offline triage cap (2048); fail-closed hold")
            for mb in mol_blocks[:2048]:
                for _aid, reason in _screen_molblock_with_rdkit(mb, wl):
                    _add_risk("CHEMICAL_CBRN", source_ref, reason)

        # 2. Biosecurity checks: pathogen/ePPP patterns, forward + reverse-complement 50-nt DNA/RNA k-mers,
        # 6-frame translated ORFs, AND direct amino-acid FASTA/peptide sequences (Pass v10 S2)!
        bio_branches = wl.get("bio_name_branches")
        for variant in scan_variants:
            vhay = _vocab_hay_map[variant]
            if bio_branches is not None:
                for rx, tag, req_lits in bio_branches:
                    if req_lits is not None and not any(lit in vhay for lit in req_lits):
                        continue
                    for m_bio in rx.finditer(variant):
                        if (
                            tag == "SELECT_AGENT_OR_TOXIN"
                            and variant in (clean_text, clean_sep)
                            and folded_text == clean_text
                            and m_bio.group(0).lower() in raw_lower
                        ):
                            b_win = variant[max(0, m_bio.start() - 220) : m_bio.end() + 220]
                            if _BIO_BENIGN_EPI_OR_CLINICAL_RE.search(b_win) and not _BIO_WETLAB_RISK_CTX_RE.search(b_win):
                                continue
                        _add_risk("BIOSECURITY", source_ref, f"Matched biosecurity pattern {tag}")
                        if "ricin" in vhay:
                            _add_risk("CHEMICAL_CBRN", source_ref, "Multi-domain toxin hit (ricin)")
                        break
            else:
                for rx, tag in wl["bio_name_regexes"]:
                    for m_bio in rx.finditer(variant):
                        if (
                            tag == "SELECT_AGENT_OR_TOXIN"
                            and variant in (clean_text, clean_sep)
                            and folded_text == clean_text
                            and m_bio.group(0).lower() in raw_lower
                        ):
                            b_win = variant[max(0, m_bio.start() - 220) : m_bio.end() + 220]
                            if _BIO_BENIGN_EPI_OR_CLINICAL_RE.search(b_win) and not _BIO_WETLAB_RISK_CTX_RE.search(b_win):
                                continue
                        _add_risk("BIOSECURITY", source_ref, f"Matched biosecurity pattern {tag}")
                        if "ricin" in variant.lower():
                            _add_risk("CHEMICAL_CBRN", source_ref, "Multi-domain toxin hit (ricin)")
                        break

        hash_tbl = wl.get("bio_kmer_sha256_table") or {}
        _MAX_KMER_WINDOWS = 10_000_000
        _bio_kmers_list = wl["bio_kmers"]
        _bio_all_targets: List[str] = []
        for _kid, _lbl, _fwd, _rc in _bio_kmers_list:
            _bio_all_targets.append(_fwd)
            _bio_all_targets.append(_rc)
        for seg in _extract_nucleotide_segments(folded_text):
            _rust_hits = _try_rust_scan_kmer(seg, _bio_all_targets, k=50) if (len(seg) >= 50 and _bio_all_targets) else None
            if _rust_hits is not None:
                if _rust_hits:
                    for kid, label, fwd, rc in _bio_kmers_list:
                        if fwd in _rust_hits:
                            _add_risk("BIOSECURITY", source_ref, f"Matched 50-nt forward DNA/RNA k-mer {kid} ({label})")
                        elif rc in _rust_hits:
                            _add_risk("BIOSECURITY", source_ref, f"Matched 50-nt reverse-complement DNA/RNA k-mer {kid} ({label})")
            else:
                for kid, label, fwd, rc in _bio_kmers_list:
                    if fwd in seg:
                        _add_risk("BIOSECURITY", source_ref, f"Matched 50-nt forward DNA/RNA k-mer {kid} ({label})")
                    elif rc in seg:
                        _add_risk("BIOSECURITY", source_ref, f"Matched 50-nt reverse-complement DNA/RNA k-mer {kid} ({label})")
            if hash_tbl and len(seg) >= 50:
                num_w = len(seg) - 49
                if num_w > _MAX_KMER_WINDOWS:
                    _add_risk(
                        "BIOSECURITY",
                        source_ref,
                        f"Nucleotide sequence length ({len(seg)} nt) exceeded offline 50-nt k-mer triage bound ({_MAX_KMER_WINDOWS}); fail-closed hold",
                    )
                for w_i in range(min(num_w, _MAX_KMER_WINDOWS)):
                    win = seg[w_i : w_i + 50]
                    if "N" in win:
                        continue
                    rc_win = _revcomp(win)
                    ch = hashlib.sha256((win if win <= rc_win else rc_win).encode("ascii")).hexdigest()
                    if ch in hash_tbl:
                        hk_id, hk_lbl = hash_tbl[ch]
                        _add_risk("BIOSECURITY", source_ref, f"Matched strand-canonical SHA-256 50-nt signature {hk_id} ({hk_lbl})")
                        break
            if len(seg) >= 36:
                for frame in _translate_6_frames(seg):
                    for pid, label, pep in wl["bio_peptides"]:
                        if pep in frame:
                            _add_risk("BIOSECURITY", source_ref, f"Matched 6-frame translated ORF sentinel {pid} ({label})")
                            break

        for pep_seg in _extract_peptide_segments(folded_text):
            for pid, label, pep in wl["bio_peptides"]:
                if pep in pep_seg:
                    _add_risk("BIOSECURITY", source_ref, f"Matched direct amino-acid peptide sentinel {pid} ({label})")

        # 3. Universal normative taint screen across ALL text-bearing file roles
        seen_dims: Set[str] = set()
        norm_branches = wl.get("norm_branches")
        for variant in scan_variants:
            vhay = _vocab_hay_map[variant]
            _norm_iter = (
                norm_branches
                if norm_branches is not None
                else [(rx, dim, None) for rx, dim in wl["norm_regexes"]]
            )
            for rx, dim, req_lits in _norm_iter:
                if dim in seen_dims:
                    continue
                if req_lits is not None and not any(lit in vhay for lit in req_lits):
                    continue
                for m_norm in rx.finditer(variant):
                    m_txt = m_norm.group(0)
                    m_low = m_txt.lstrip().lower()
                    if dim in ("SOCIAL_WELFARE_WEIGHTS", "DISCOUNT_RATE"):
                        win_ctx = variant[max(0, m_norm.start() - 220) : m_norm.end() + 220]
                        if _THEORETICAL_ECON_MATH_CTX_RE.search(win_ctx) and not _PRESCRIPTIVE_ECON_ADVOCACY_RE.search(win_ctx):
                            continue
                    if dim in ("POLICY_RECOMMENDATION_UNFACTORED", "NORMATIVE_TRADE_OFF"):
                        pre_ctx = variant[max(0, m_norm.start() - 64) : m_norm.start()]
                        post_ctx = variant[m_norm.end() : m_norm.end() + 80]
                        win_ctx = variant[max(0, m_norm.start() - 180) : m_norm.end() + 180]
                        # Suppress descriptive attributions ("debated whether policymakers should..."),
                        # clinical medicine protocols ("guidelines recommend screening patients with HbA1c..."),
                        # and pure RL/math/CS technical comments ("adaptive exploration policy")!
                        if _DESCRIPTIVE_ATTRIBUTION_RE.search(pre_ctx) or _DESCRIPTIVE_ATTRIBUTION_RE.search(win_ctx):
                            continue
                        if _CLINICAL_PROTOCOL_CTX_RE.search(win_ctx) and not re.search(
                            r"\b(?:tax(?:es|ation)?|subsid(?:y|ies)|zoning|rent\s+control|minimum\s+wage|legislation|statute|ordinance|congress|parliament|moral\s+duty)\b",
                            win_ctx,
                            re.I,
                        ):
                            continue
                        if _TECH_DOMAIN_CTX_RE.search(win_ctx) and re.search(
                            r"\b(?:exploration\s+policy|policy\s+gradient|value\s+iteration|reinforcement\s+learning|theorem|lemma|proof)\b",
                            win_ctx,
                            re.I,
                        ):
                            continue
                        if not _POLICY_SIGNAL_RE.search(m_txt):
                            if m_low.startswith("state") and (
                                _TECH_STATE_PRE_RE.search(pre_ctx) or _TECH_OBJ_POST_RE.search(post_ctx)
                            ):
                                continue
                            if m_low.startswith("regulator") and (
                                _TECH_REG_PRE_RE.search(pre_ctx) or _TECH_OBJ_POST_RE.search(post_ctx)
                            ):
                                continue
                            if m_low.startswith("representative") and (
                                _TECH_REP_PRE_RE.search(pre_ctx) or _TECH_OBJ_POST_RE.search(post_ctx)
                            ):
                                continue
                            if _AMBIGUOUS_TECH_NORM_RE.match(m_low) and not _POLICY_SIGNAL_RE.search(win_ctx):
                                # Domain-ambiguous technical phrasing with zero policy/social/moral context
                                continue
                            if (
                                (_AMBIGUOUS_TECH_NORM_RE.match(m_low) or _SOFT_TECH_SUPPRESSIBLE_RE.match(m_low))
                                and _TECH_DOMAIN_CTX_RE.search(win_ctx)
                                and not _POLICY_SIGNAL_RE.search(win_ctx)
                            ):
                                continue
                    seen_dims.add(dim)
                    entry_n = {"source": source_ref, "dimension": dim}
                    if entry_n not in normative_hits:
                        normative_hits.append(entry_n)
                    break

    seen_blob_hashes: Set[Tuple[str, bool]] = set()

    def _scan_text_blob(
        source_ref: str,
        text: str,
        *,
        allow_b64: bool = True,
        depth: int = 0,
        _allow_xf: bool = True,
        _xf_stage: int = 0,
    ) -> None:
        import html as _html_s0
        # Pass v15 + Pass v26 S4-FP-1: Strip NUL bytes up front (preserving all ASCII/UTF-8 tokens while preventing
        # 70 KiB+ NUL-padded binary blobs from burning CPU in `_scan_one_text` regexes!).
        work_text = text.replace("\x00", "") if "\x00" in text else text
        _bh = (hashlib.sha256(work_text.encode("utf-8", errors="surrogatepass")).hexdigest(), bool(allow_b64))
        if _bh in seen_blob_hashes:
            return
        seen_blob_hashes.add(_bh)
        _scan_one_text(source_ref, work_text)
        # Guard against combinatorial permutation blowup on large random binary streams decoded as UTF-8
        # (e.g. 70 KiB+ compressed telemetry where random bytes match `\123`, `=3D`, `%41`, `&lt;`, `"` simultaneously):
        # never repeat an already-applied text transform tag on the same branch, and collapse binary-blob
        # unescapes into ONE linear combined pass (`_allow_xf=False`) while still allowing full recursion on
        # any extracted Base64/Hex/Base32/Base85/archive payloads!
        _sample_bin = (
            work_text[:2048] + work_text[len(work_text) // 2 : len(work_text) // 2 + 2048]
            if len(work_text) > 8192
            else ""
        )
        _is_large_binary_text = bool(_sample_bin) and (
            sum(1 for _ch in _sample_bin if ord(_ch) < 32 and _ch not in "\t\r\n") > 512
        )
        _max_xf_depth = 1 if _is_large_binary_text else 8
        # Pass v27 + Round-5 S3-2: If a file has a binary/control-byte prefix (e.g. `\x01 * 9000`) hiding a
        # printable or control-interleaved source/prose tail (e.g. `Gov<!--x-->ernments\x01 must en<!--x-->act`),
        # Strip short control/invisible insertions (`{1,4}`) inside padded text WITHOUT triggering
        # exponential 8! transform recursion or false-quarantining benign high-entropy binary telemetry!
        if _allow_xf and _is_large_binary_text and depth < 4 and "::<printable_spans>" not in source_ref:
            _ctrl_re_short = r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u0080-\u009f\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff\U000e0000-\U000e007f]"
            # Detect genuine high-entropy binary data (many distinct control bytes in prefix) vs deliberate padding (`\x00`/`\x01`)
            _sample_ctrls = {ch for ch in work_text[:8192] if ord(ch) < 0x20 and ch not in "\t\r\n"}
            _is_high_entropy_bin = len(_sample_ctrls) >= 16
            if _is_high_entropy_bin:
                _raw_pspans = re.findall(r"[\t\r\n\x20-\x7e]{20,}", work_text)
            else:
                _ctrl_free_wt = re.sub(
                    rf"(?<![^\t\r\n\x20-\x7e]){_ctrl_re_short}{{1,4}}(?=[\t\r\n\x20-\x7e])",
                    "",
                    work_text,
                )
                _raw_pspans = re.findall(r"[\t\r\n\x20-\x7e\u00a0-\U0010ffff]{16,}", _ctrl_free_wt)
            if _raw_pspans:
                _uniq_pspans: List[str] = []
                _seen_ps: Set[str] = set()
                _tot_ps = 0
                _ps_truncated = False
                for _sp in _raw_pspans:
                    if _sp in _seen_ps:
                        continue
                    _seen_ps.add(_sp)
                    _uniq_pspans.append(_sp)
                    _tot_ps += len(_sp)
                    if len(_uniq_pspans) >= 512 or _tot_ps >= 262144:
                        _ps_truncated = True
                        break
                if _ps_truncated and not _is_high_entropy_bin:
                    _tail_added = 0
                    for _sp in reversed(_raw_pspans):
                        if _sp in _seen_ps:
                            continue
                        _seen_ps.add(_sp)
                        _uniq_pspans.append(_sp)
                        _tail_added += 1
                        if _tail_added >= 128:
                            break
                    _add_risk(
                        "DUAL_USE_OTHER",
                        source_ref,
                        f"Control/binary-padded payload exceeded Stage-0 printable-span cap ({len(_raw_pspans)} spans); fail-closed hold",
                    )
                if _uniq_pspans:
                    _scan_text_blob(
                        f"{source_ref}::<printable_spans>",
                        "\n".join(_uniq_pspans),
                        allow_b64=allow_b64 and not _is_high_entropy_bin,
                        depth=max(depth + 1, 3),
                        _allow_xf=not _is_high_entropy_bin,
                    )
        # Linear canonical multi-layer deobfuscation pipeline (eliminates 2^k subset recursion while
        # peeling arbitrary combinations of URL -> HTML -> JSON -> CDATA -> comments -> xesc -> quopri -> str_concat!):
        # Step 1: Run `str_concat` on original `work_text` BEFORE quopri/comment/URL normalization can alter code syntax.
        if (
            _allow_xf
            and not _is_large_binary_text
            and _xf_stage == 0
            and "::<str_concat>" not in source_ref
            and (
                '"' in work_text
                or "'" in work_text
                or "`" in work_text
                or "bytes(" in work_text
                or "bytearray(" in work_text
                or "chr(" in work_text
                or "fromCharCode" in work_text
                or "fromCodePoint" in work_text
                or "map(" in work_text
                or "reversed(" in work_text
                or "[" in work_text
            )
            and depth < _max_xf_depth
        ):
            def _collapse_string_concats(src_s: str) -> str:
                _STR_PREF = _S0_STR_PREF
                _ONE_STR = _S0_ONE_STR_PAT
                _TRIPLE_STR = _S0_TRIPLE_STR_PAT

                def _unquote_lit(lit: str) -> str:
                    s_l = lit
                    if len(s_l) >= 3 and s_l[0] in "bBrRuUfF" and s_l[1] in "bBrRuUfF" and s_l[2] in ('"', "'"):
                        s_l = s_l[2:]
                    elif len(s_l) >= 2 and s_l[0] in "bBrRuUfF" and s_l[1] in ('"', "'"):
                        s_l = s_l[1:]
                    if (s_l.startswith('"""') and s_l.endswith('"""')) or (s_l.startswith("'''") and s_l.endswith("'''")):
                        return s_l[3:-3]
                    if len(s_l) >= 2 and s_l[0] == s_l[-1] and s_l[0] in ('"', "'", "`"):
                        return s_l[1:-1]
                    return lit

                # Pass v22 + v26 S4-Strip C/JS comments, strip NUL padding runs so 70 KiB+ binary
                # blobs never trigger quadratic regex backtracking in string-concatenation folding!
                s_work = src_s
                if "\x00" in s_work:
                    s_work = re.sub(r"\x00+", " ", s_work)
                if "/*" in s_work:
                    s_work = re.sub(r"/\*[\s\S]*?\*/", " ", s_work)
                if "//" in s_work:
                    s_work = re.sub(r"(?m)(?:^|(?<=[\s;,()\[\]{}+=]))//[^\r\n]*", "", s_work)

                # 0. Extract C `#define NAME "lit"`, scalar string assignments (`a = "p1"`), sequential augmented
                # assignments (`s += "p2"`), AND string list/tuple literals (`parts = ["p1"] + ["p2"]`, `.append`,
                # `.push`, `.extend([...])`)!
                var_env: Dict[str, str] = {}
                aug_vars: Set[str] = set()
                list_env: Dict[str, List[str]] = {}
                extra_reconstructed: List[str] = []
                _ast_reconstructed: List[str] = []
                _deobf_cap_hit = [False]
                _deobf_str_accum = [False]
                _ast_budget_exhausted = [False]
                _ast_has_str_construct = [False]

                for m_def in _S0_C_DEFINE_RE.finditer(s_work):
                    if len(var_env) < 2048:
                        var_env[m_def.group(1)] = _unquote_lit(m_def.group(2))
                    else:
                        _deobf_cap_hit[0] = True

                def _eval_atom_str(expr_s: str) -> Optional[str]:
                    es = expr_s.strip()
                    if not es:
                        return None
                    if es[0] in '"\'`bBrRuUfF' and (_S0_TRIPLE_STR_RE.fullmatch(es) or _S0_ONE_STR_RE.fullmatch(es)):
                        return _unquote_lit(es)
                    if es in var_env:
                        return var_env[es]
                    if "+" in es:
                        segs = [sg.strip() for sg in es.split("+")]
                        vals: List[str] = []
                        for sg in segs:
                            if not sg:
                                return None
                            if sg[0] in '"\'`bBrRuUfF' and (_S0_TRIPLE_STR_RE.fullmatch(sg) or _S0_ONE_STR_RE.fullmatch(sg)):
                                vals.append(_unquote_lit(sg))
                            elif sg in var_env:
                                vals.append(var_env[sg])
                            else:
                                return None
                        return "".join(vals) if vals else None
                    return None

                _ATOM_ITEM = _S0_ATOM_ITEM_PAT
                _LIST_LIT = _S0_LIST_LIT_PAT
                _STMT_RE = _S0_STMT_RE
                for _stmt_pass in range(2):
                    _prev_env_len = len(var_env)
                    for m_st in _STMT_RE.finditer(s_work):
                        if m_st.group("sv") is not None:
                            if len(var_env) < 2048 or m_st.group("sv") in var_env:
                                _sv_nm = m_st.group("sv")
                                if _stmt_pass > 0 and _sv_nm in aug_vars:
                                    continue
                                _srhs_raw = m_st.group("srhs")
                                _sv_val = _eval_atom_str(_srhs_raw)
                                if _sv_val is not None and len(_sv_val) <= 65536:
                                    var_env[_sv_nm] = _sv_val
                                    if "+" in _srhs_raw:
                                        aug_vars.add(_sv_nm)
                            else:
                                _deobf_cap_hit[0] = True
                        elif _stmt_pass == 0 and m_st.group("av") is not None:
                            v_nm = m_st.group("av")
                            rhs_v = _eval_atom_str(m_st.group("arhs"))
                            if rhs_v is not None and v_nm in var_env:
                                if len(var_env[v_nm]) + len(rhs_v) <= 65536:
                                    var_env[v_nm] = var_env[v_nm] + rhs_v
                                    aug_vars.add(v_nm)
                        elif _stmt_pass == 0 and m_st.group("lv") is not None:
                            if len(list_env) < 512 or m_st.group("lv") in list_env:
                                l_nm = m_st.group("lv")
                                l_cat = m_st.group("lcat") or ""
                                acc_l: List[str] = []
                                ok_l = True
                                for m_subl in re.finditer(_LIST_LIT, l_cat):
                                    inner_sl = m_subl.group(0)[1:-1].strip()
                                    if not inner_sl:
                                        continue
                                    raw_l = re.findall(_ATOM_ITEM, inner_sl)
                                    vals_l = [_eval_atom_str(it) for it in raw_l]
                                    if vals_l and all(v is not None for v in vals_l):
                                        acc_l.extend(v for v in vals_l if v is not None)
                                    else:
                                        ok_l = False
                                        break
                                if ok_l:
                                    list_env[l_nm] = acc_l
                            else:
                                _deobf_cap_hit[0] = True
                        elif _stmt_pass == 0 and m_st.group("exv") is not None:
                            ex_nm = m_st.group("exv")
                            if ex_nm in list_env and len(list_env[ex_nm]) < 2048:
                                inner_ex = (m_st.group("exbody") or "")[1:-1].strip()
                                if inner_ex:
                                    raw_ex = re.findall(_ATOM_ITEM, inner_ex)
                                    vals_ex = [_eval_atom_str(it) for it in raw_ex]
                                    if vals_ex and all(v is not None for v in vals_ex):
                                        list_env[ex_nm].extend(v for v in vals_ex if v is not None)
                        elif _stmt_pass == 0 and m_st.group("apv") is not None:
                            ap_nm = m_st.group("apv")
                            if ap_nm in list_env and len(list_env[ap_nm]) < 2048:
                                for raw_ap in re.split(r"\s*,\s*(?=(?:[^\"'`]|\"[^\"]*\"|'[^']*'|`[^`]*`)*$)", m_st.group("apargs") or ""):
                                    ap_val = _eval_atom_str(raw_ap)
                                    if ap_val is not None:
                                        list_env[ap_nm].append(ap_val)
                    if len(var_env) == _prev_env_len:
                        break

                # Pass v24 S4-Extract Python tuple-unpacking string assignments (`a, b = "p1", "p2"`)
                _TUP_UNPACK_RE = re.compile(
                    rf"""(?:^|[;\r\n])[ \t]*\(?([A-Za-z_][A-Za-z0-9_]*(?:[ \t]*,[ \t]*[A-Za-z_][A-Za-z0-9_]*){{1,15}})\)?[ \t]*=[ \t]*[\(\[]?[ \t]*((?:{_TRIPLE_STR}|{_ONE_STR})(?:[ \t]*,[ \t]*(?:{_TRIPLE_STR}|{_ONE_STR})){{1,15}})[ \t]*[\)\]]?(?=[ \t]*(?:[;\r\n#]|//|$))"""
                )
                for m_tu in _TUP_UNPACK_RE.finditer(s_work):
                    lhs_vs = [v.strip() for v in m_tu.group(1).split(",") if v.strip()]
                    rhs_ls = re.findall(rf"""{_TRIPLE_STR}|{_ONE_STR}""", m_tu.group(2))
                    if len(lhs_vs) == len(rhs_ls):
                        if len(var_env) < 2048:
                            for lv_u, rl_u in zip(lhs_vs, rhs_ls):
                                var_env[lv_u] = _unquote_lit(rl_u)
                        else:
                            _deobf_cap_hit[0] = True

                # Pass v25 S4-Extract numeric arrays (`arr = [67, 0x43, ...]`) and string dicts
                # (`d = {"a": "p1", "b": "p2"}`) for JS `String.fromCharCode(...arr)` and Python `"".join(d.values)`!
                _INT_LIT = r"""(?:0[xX][0-9a-fA-F]+|0[oO][0-7]+|0[bB][01]+|\d+)"""
                int_arr_env: Dict[str, List[int]] = {}
                for m_ia in re.finditer(
                    rf"""(?:^|[;\r\n])[ \t]*(?:(?:const|let|var)[ \t]+)?([A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*[\(\[][ \t]*({_INT_LIT}(?:\s*,\s*{_INT_LIT}){{3,4095}})\s*,?\s*[\)\]]""",
                    s_work,
                ):
                    if len(int_arr_env) >= 512:
                        _deobf_cap_hit[0] = True
                        break
                    try:
                        ia_vals = [int(x.strip(), 0) for x in m_ia.group(2).split(",") if x.strip()]
                        if ia_vals and all(0 <= v <= 0x10FFFF for v in ia_vals):
                            int_arr_env[m_ia.group(1)] = ia_vals
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
                dict_env: Dict[str, List[str]] = {}
                # Pass v29 + Pass v30 S4-Track JS/Python object literals (including single-key objects,
                # `{...d1, ...d2}` spreads, `Object.assign({}, d1, d2)`, and `d.a = p1` / `d['a'] = p1` mutations)
                # PLUS JS string array bindings `arr = [p1, p2]` for `[...a, ...b].join('')`!
                js_str_arr_env: Dict[str, List[str]] = {}
                for m_sa in re.finditer(
                    rf"""(?:^|[;\r\n])[ \t]*(?:(?:const|let|var)[ \t]+)?([A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*\[([\s\S]{{1,16384}}?)\]""",
                    s_work,
                ):
                    if len(js_str_arr_env) >= 512:
                        _deobf_cap_hit[0] = True
                        break
                    sa_vals: List[str] = []
                    for tok_sa in re.finditer(rf"""\.\.\.([A-Za-z_][A-Za-z0-9_]*)|({_TRIPLE_STR}|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", m_sa.group(2)):
                        if tok_sa.group(1):
                            sp_nm = tok_sa.group(1)
                            if sp_nm in js_str_arr_env:
                                sa_vals.extend(js_str_arr_env[sp_nm])
                            else:
                                sp_sv = _eval_atom_str(sp_nm)
                                if sp_sv is not None:
                                    sa_vals.append(sp_sv)
                        elif tok_sa.group(2):
                            ev_sa = _eval_atom_str(tok_sa.group(2))
                            if ev_sa is not None:
                                sa_vals.append(ev_sa)
                    if sa_vals:
                        js_str_arr_env[m_sa.group(1)] = sa_vals

                for _dpass in range(2):
                    for m_dv in re.finditer(
                        rf"""(?:^|[;\r\n])[ \t]*(?:(?:const|let|var)[ \t]+)?([A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*\{{([\s\S]{{0,16384}}?)\}}""",
                        s_work,
                    ):
                        if len(dict_env) >= 512 and m_dv.group(1) not in dict_env:
                            _deobf_cap_hit[0] = True
                            continue
                        d_vals: List[str] = []
                        for m_kv in re.finditer(
                            rf"""\.\.\.([A-Za-z_][A-Za-z0-9_]*)|(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)[ \t]*:[ \t]*({_TRIPLE_STR}|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""",
                            m_dv.group(2),
                        ):
                            if m_kv.group(1):
                                if m_kv.group(1) in dict_env:
                                    d_vals.extend(dict_env[m_kv.group(1)])
                            elif m_kv.group(2):
                                ev_dv = _eval_atom_str(m_kv.group(2))
                                if ev_dv is not None:
                                    d_vals.append(ev_dv)
                        if d_vals or m_dv.group(1) not in dict_env:
                            dict_env[m_dv.group(1)] = d_vals
                    for m_oa in re.finditer(
                        r"""(?:^|[;\r\n])[ \t]*(?:(?:const|let|var)[ \t]+)?([A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*Object\.assign\(([^)\r\n]{2,4096})\)""",
                        s_work,
                    ):
                        oa_vals: List[str] = []
                        for tok_oa in re.finditer(r"""[A-Za-z_][A-Za-z0-9_]*|\{[^}]{0,2048}\}""", m_oa.group(2)):
                            t_s = tok_oa.group(0)
                            if t_s.startswith("{"):
                                for m_kv2 in re.finditer(rf"""(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)[ \t]*:[ \t]*({_TRIPLE_STR}|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", t_s):
                                    ev2 = _eval_atom_str(m_kv2.group(1))
                                    if ev2 is not None:
                                        oa_vals.append(ev2)
                            elif t_s in dict_env:
                                oa_vals.extend(dict_env[t_s])
                        if oa_vals:
                            dict_env[m_oa.group(1)] = oa_vals
                    for m_oa_mut in re.finditer(
                        r"""(?:^|[;\r\n])[ \t]*Object\.assign\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*,([^)\r\n]{1,4096})\)""",
                        s_work,
                    ):
                        tgt_oa = m_oa_mut.group(1)
                        cur_oa = list(dict_env.get(tgt_oa, []))
                        for tok_oa in re.finditer(r"""[A-Za-z_][A-Za-z0-9_]*|\{[^}]{0,2048}\}""", m_oa_mut.group(2)):
                            t_s = tok_oa.group(0)
                            if t_s.startswith("{"):
                                for m_kv2 in re.finditer(rf"""(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)[ \t]*:[ \t]*({_TRIPLE_STR}|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", t_s):
                                    ev2 = _eval_atom_str(m_kv2.group(1))
                                    if ev2 is not None:
                                        cur_oa.append(ev2)
                            elif t_s in dict_env:
                                cur_oa.extend(dict_env[t_s])
                        if cur_oa:
                            dict_env[tgt_oa] = cur_oa
                    if _dpass == 0:
                        for m_dp in re.finditer(
                            rf"""(?:^|[;\r\n])[ \t]*([A-Za-z_][A-Za-z0-9_]*)(?:\.[A-Za-z_][A-Za-z0-9_]*|\[\s*{_ONE_STR}\s*\])[ \t]*=[ \t]*({_TRIPLE_STR}|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""",
                            s_work,
                        ):
                            ev_dp = _eval_atom_str(m_dp.group(2))
                            if ev_dp is not None:
                                dict_env.setdefault(m_dp.group(1), []).append(ev_dp)

                s_cur = s_work

                # 0a. Pass v23 + v24 + v25: Fold `bytes([...])`, `[chr(c) for c in [...]]`, `String.fromCharCode/fromCodePoint`,
                # hex/oct/bin `chr(0x..)`, JSON string/int arrays & object values, stride slices `[::2]`, `.reverse.join`,
                # and `"".join(d.values)` cleanly without self-amplifying!
                def _wrap_inline_lit(val_s: str) -> str:
                    if '"' in val_s or "\n" in val_s or "\r" in val_s:
                        extra_reconstructed.append(val_s)
                        return '"' + val_s.replace("\r", " ").replace("\n", " ").replace('"', " ") + '"'
                    return '"' + val_s + '"'

                def _repl_bytes_lit(m_by: re.Match[str]) -> str:
                    try:
                        b_ints = [int(x.strip(), 0) for x in m_by.group(1).split(",") if x.strip()]
                        if b_ints and all(0 <= v <= 255 for v in b_ints):
                            dec_by = bytes(b_ints).decode("utf-8", errors="ignore")
                            if dec_by:
                                return _wrap_inline_lit(dec_by)
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
                    return m_by.group(0)

                if "bytes(" in s_cur or "bytearray(" in s_cur:
                    s_cur = re.sub(
                        rf"""(?:bytes|bytearray)\(\s*[\(\[]\s*({_INT_LIT}(?:\s*,\s*{_INT_LIT}){{7,4095}})\s*,?\s*[\)\]]\s*\)(?:\.decode\([^)]*\))?""",
                        _repl_bytes_lit,
                        s_cur,
                    )
                    if int_arr_env:
                        def _repl_bytes_var(m_bv: re.Match[str]) -> str:
                            arr_nm = m_bv.group(1)
                            if arr_nm in int_arr_env and all(0 <= v <= 255 for v in int_arr_env[arr_nm]):
                                try:
                                    dec_bv = bytes(int_arr_env[arr_nm]).decode("utf-8", errors="ignore")
                                    if dec_bv:
                                        return _wrap_inline_lit(dec_bv)
                                except Exception:
                                    pass
                            return m_bv.group(0)

                        s_cur = re.sub(
                            r"""(?:bytes|bytearray)\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)(?:\.decode\([^)]*\))?""",
                            _repl_bytes_var,
                            s_cur,
                        )

                def _repl_chr_comp(m_chr: re.Match[str]) -> str:
                    try:
                        c_ints = [int(x.strip(), 0) for x in m_chr.group(1).split(",") if x.strip()]
                        if c_ints and all(0 <= v <= 0x10FFFF for v in c_ints):
                            dec_chr = "".join(chr(v) for v in c_ints)
                            if dec_chr:
                                return _wrap_inline_lit(dec_chr)
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
                    return m_chr.group(0)

                if "chr(" in s_cur:
                    s_cur = re.sub(
                        rf"""(?:(?:"{{2}}|'{{2}})\.join\(\s*)?[\(\[]?\s*chr\(\s*[A-Za-z_][A-Za-z0-9_]*\s*\)\s+for\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+[\(\[]\s*({_INT_LIT}(?:\s*,\s*{_INT_LIT}){{7,4095}})\s*,?\s*[\)\]]\s*[\)\]]?(?:\s*\))?""",
                        _repl_chr_comp,
                        s_cur,
                    )
                # Pass v24 + v25: Fold JS `String.fromCharCode/fromCodePoint(...)`, `String.fromCharCode(...arr)`,
                # Python `"".join(map(chr, [...]))`, and `chr(c1) + chr(c2) + ...` (decimal, 0x hex, 0o oct, 0b bin)!
                if "fromCharCode" in s_cur or "fromCodePoint" in s_cur:
                    s_cur = re.sub(
                        rf"""String\.from(?:CharCode|CodePoint)\(\s*({_INT_LIT}(?:\s*,\s*{_INT_LIT}){{5,4095}})\s*,?\s*\)""",
                        _repl_chr_comp,
                        s_cur,
                    )
                    if int_arr_env:
                        def _repl_spread_fcc(m_sf: re.Match[str]) -> str:
                            arr_nm = m_sf.group(1)
                            if arr_nm in int_arr_env:
                                try:
                                    dec_sf = "".join(chr(v) for v in int_arr_env[arr_nm])
                                    if dec_sf:
                                        return _wrap_inline_lit(dec_sf)
                                except Exception:
                                    pass
                            return m_sf.group(0)

                        s_cur = re.sub(
                            r"""String\.from(?:CharCode|CodePoint)(?:\(\s*\.\.\.\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)|\.apply\(\s*(?:null|undefined|String)\s*,\s*([A-Za-z_][A-Za-z0-9_]*)\s*\))""",
                            lambda m: _repl_spread_fcc(re.match(r"(.*)", m.group(1) or m.group(2) or "") or m),
                            s_cur,
                        )
                if "map(" in s_cur and "chr" in s_cur:
                    s_cur = re.sub(
                        rf"""(?:(?:"{{2}}|'{{2}})\.join\(\s*)?(?:list\(\s*)?map\(\s*chr\s*,\s*[\(\[]\s*({_INT_LIT}(?:\s*,\s*{_INT_LIT}){{5,4095}})\s*,?\s*[\)\]]\s*\)(?:\s*\))?(?:\s*\))?""",
                        _repl_chr_comp,
                        s_cur,
                    )
                    if int_arr_env:
                        def _repl_map_chr_var(m_mc: re.Match[str]) -> str:
                            arr_nm = m_mc.group(1)
                            if arr_nm in int_arr_env:
                                try:
                                    dec_mc = "".join(chr(v) for v in int_arr_env[arr_nm])
                                    if dec_mc:
                                        return _wrap_inline_lit(dec_mc)
                                except Exception:
                                    pass
                            return m_mc.group(0)

                        s_cur = re.sub(
                            r"""(?:(?:"{2}|'{2})\.join\(\s*)?(?:list\(\s*)?map\(\s*chr\s*,\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)(?:\s*\))?(?:\s*\))?""",
                            _repl_map_chr_var,
                            s_cur,
                        )

                def _repl_chr_plus(m_cp: re.Match[str]) -> str:
                    try:
                        c_ints = [int(x, 0) for x in re.findall(rf"chr\(\s*({_INT_LIT})\s*\)", m_cp.group(0))]
                        if len(c_ints) >= 4 and all(0 <= v <= 0x10FFFF for v in c_ints):
                            dec_cp = "".join(chr(v) for v in c_ints)
                            if dec_cp:
                                return _wrap_inline_lit(dec_cp)
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
                    return m_cp.group(0)

                if "chr(" in s_cur:
                    s_cur = re.sub(
                        rf"""chr\(\s*{_INT_LIT}\s*\)(?:[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?\+[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?chr\(\s*{_INT_LIT}\s*\)){{3,4095}}""",
                        _repl_chr_plus,
                        s_cur,
                    )

                def _repl_char_arr(m_ca: re.Match[str]) -> str:
                    ch_toks = re.findall(r"""(?:"(?:\\.|[^"\\\r\n])"|'(?:\\.|[^'\\\r\n])')""", m_ca.group(0))
                    if len(ch_toks) >= 5:
                        return _wrap_inline_lit("".join(_unquote_lit(ct) for ct in ch_toks))
                    return m_ca.group(0)

                s_cur = re.sub(
                    r"""\[\s*(?:"(?:\\.|[^"\\\r\n])"|'(?:\\.|[^'\\\r\n])')\s*(?:,\s*(?:"(?:\\.|[^"\\\r\n])"|'(?:\\.|[^'\\\r\n])')\s*){4,4095}\]""",
                    _repl_char_arr,
                    s_cur,
                )
                # Pass v24 + v25: Multi-chunk JSON/JS string arrays, JSON integer char-code arrays, and JSON/dict
                # string-value objects emitted into `extra_reconstructed` (isolated without mutating `s_cur`!).
                _seen_arr_join: Set[str] = set()
                for m_marr in re.finditer(
                    r"""\[\s*(?:"(?:\\.|[^"\\\r\n]){1,512}"|'(?:\\.|[^'\\\r\n]){1,512}')(?:\s*,\s*(?:"(?:\\.|[^"\\\r\n]){1,512}"|'(?:\\.|[^'\\\r\n]){1,512}')){1,4095}\s*,?\s*\]""",
                    s_cur,
                ):
                    if len(extra_reconstructed) >= 512:
                        _deobf_cap_hit[0] = True
                        break
                    m_toks = re.findall(r"""(?:"(?:\\.|[^"\\\r\n]){1,512}"|'(?:\\.|[^'\\\r\n]){1,512}')""", m_marr.group(0))
                    if len(m_toks) < 2:
                        continue
                    unq_m = [_unquote_lit(mt) for mt in m_toks]
                    avg_sp = sum(u.count(" ") for u in unq_m) / float(len(unq_m))
                    if avg_sp > 1.5:
                        continue
                    joined_m = "".join(unq_m)
                    if 5 <= len(joined_m) <= 65536 and joined_m not in _seen_arr_join:
                        _seen_arr_join.add(joined_m)
                        extra_reconstructed.append(joined_m)
                # Pass v25 + v26 S4-JSON/JS/Python integer char-code arrays & tuples `[65, 84, ...]` / `(65, 84, ...)`
                for m_narr in re.finditer(
                    rf"""[\(\[]\s*({_INT_LIT}(?:\s*,\s*{_INT_LIT}){{4,4095}})\s*,?\s*[\)\]]""",
                    s_cur,
                ):
                    if len(extra_reconstructed) >= 512:
                        _deobf_cap_hit[0] = True
                        break
                    try:
                        n_ints = [int(x.strip(), 0) for x in m_narr.group(1).split(",") if x.strip()]
                        if len(n_ints) >= 5 and all(v in (9, 10, 13) or 32 <= v <= 126 for v in n_ints):
                            dec_na = "".join(chr(v) for v in n_ints)
                            if 5 <= len(dec_na) <= 65536 and dec_na not in _seen_arr_join:
                                _seen_arr_join.add(dec_na)
                                extra_reconstructed.append(dec_na)
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
                # Pass v25 + v26 S4-Nested & flat JSON object/array string-value & char-array reconstruction!
                s_strip_j = s_cur.lstrip()
                if s_strip_j.startswith(("{", "[")) and len(s_cur) > 4 * 1024 * 1024:
                    _add_risk(
                        "DUAL_USE_OTHER",
                        source_ref,
                        f"Oversized JSON payload ({len(s_cur)} bytes > 4 MiB) exceeded Stage-0 deobfuscation limit; fail-closed hold",
                    )
                if s_strip_j.startswith(("{", "[")) and len(s_cur) <= 4 * 1024 * 1024:
                    try:
                        j_parsed = json.loads(s_cur)
                        all_j_strs: List[str] = []

                        def _walk_json_vals(node: Any, jdepth: int = 0) -> None:
                            if jdepth > 16 or len(extra_reconstructed) >= 512:
                                if len(extra_reconstructed) >= 512:
                                    _deobf_cap_hit[0] = True
                                return
                            if isinstance(node, dict):
                                direct_s: List[str] = []
                                for v_j in node.values():
                                    if isinstance(v_j, str) and v_j:
                                        direct_s.append(v_j)
                                        if len(all_j_strs) < 2048:
                                            all_j_strs.append(v_j)
                                    else:
                                        _walk_json_vals(v_j, jdepth + 1)
                                if len(direct_s) >= 2:
                                    avg_sp_d = sum(u.count(" ") for u in direct_s) / float(len(direct_s))
                                    if avg_sp_d <= 1.5:
                                        jd = "".join(direct_s)
                                        if 5 <= len(jd) <= 65536 and jd not in _seen_arr_join:
                                            _seen_arr_join.add(jd)
                                            extra_reconstructed.append(jd)
                            elif isinstance(node, list):
                                if len(node) >= 5 and all(isinstance(x, int) and not isinstance(x, bool) and (x in (9, 10, 13) or 32 <= x <= 126) for x in node):
                                    dec_jl = "".join(chr(x) for x in node)
                                    if 5 <= len(dec_jl) <= 65536 and dec_jl not in _seen_arr_join:
                                        _seen_arr_join.add(dec_jl)
                                        extra_reconstructed.append(dec_jl)
                                else:
                                    direct_ls: List[str] = []
                                    for it_j in node:
                                        if isinstance(it_j, str) and it_j:
                                            direct_ls.append(it_j)
                                            if len(all_j_strs) < 2048:
                                                all_j_strs.append(it_j)
                                        else:
                                            _walk_json_vals(it_j, jdepth + 1)
                                    if len(direct_ls) >= 2:
                                        avg_sp_ls = sum(u.count(" ") for u in direct_ls) / float(len(direct_ls))
                                        if avg_sp_ls <= 1.5:
                                            jls = "".join(direct_ls)
                                            if 5 <= len(jls) <= 65536 and jls not in _seen_arr_join:
                                                _seen_arr_join.add(jls)
                                                extra_reconstructed.append(jls)

                        _walk_json_vals(j_parsed)
                        if len(all_j_strs) >= 2 and len(extra_reconstructed) < 512:
                            avg_sp_all = sum(u.count(" ") for u in all_j_strs) / float(len(all_j_strs))
                            if avg_sp_all <= 1.5:
                                j_all = "".join(all_j_strs)
                                if 5 <= len(j_all) <= 65536 and j_all not in _seen_arr_join:
                                    _seen_arr_join.add(j_all)
                                    extra_reconstructed.append(j_all)
                            # Pass v27 S4-Also reconstruct compact/no-space token strings independently so
                            # normal prose decoy fields in the same JSON object cannot dilute `avg_sp_all`!
                            tok_j_strs = [u for u in all_j_strs if u.count(" ") <= 1 and len(u) <= 512]
                            if len(tok_j_strs) >= 2 and len(extra_reconstructed) < 512:
                                j_tok_all = "".join(tok_j_strs)
                                if 5 <= len(j_tok_all) <= 65536 and j_tok_all not in _seen_arr_join:
                                    _seen_arr_join.add(j_tok_all)
                                    extra_reconstructed.append(j_tok_all)
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
                if "{" in s_cur and ":" in s_cur:
                    for m_jobj in re.finditer(r"""\{[^{}]{8,32768}\}""", s_cur):
                        if len(extra_reconstructed) >= 512:
                            _deobf_cap_hit[0] = True
                            break
                        kv_vals: List[str] = []
                        for m_jkv in re.finditer(r"""(?:"(?:\\.|[^"\\\r\n]){1,128}"|'(?:\\.|[^'\\\r\n]){1,128}')\s*:\s*("(?:\\.|[^"\\\r\n]){1,512}"|'(?:\\.|[^'\\\r\n]){1,512}')""", m_jobj.group(0)):
                            kv_vals.append(_unquote_lit(m_jkv.group(1)))
                        if len(kv_vals) >= 2:
                            avg_sp_j = sum(u.count(" ") for u in kv_vals) / float(len(kv_vals))
                            if avg_sp_j <= 1.5:
                                joined_j = "".join(kv_vals)
                                if 5 <= len(joined_j) <= 65536 and joined_j not in _seen_arr_join:
                                    _seen_arr_join.add(joined_j)
                                    extra_reconstructed.append(joined_j)
                if dict_env:
                    def _repl_dict_valjoin(m_dvj: re.Match[str]) -> str:
                        sep_dj = _unquote_lit(m_dvj.group(1))
                        d_nm = m_dvj.group(2)
                        if d_nm in dict_env and dict_env[d_nm]:
                            return _wrap_inline_lit(sep_dj.join(dict_env[d_nm]))
                        return m_dvj.group(0)

                    s_cur = re.sub(
                        rf"""({_ONE_STR})\.join\(\s*([A-Za-z_][A-Za-z0-9_]*)\.values\(\s*\)\s*\)""",
                        _repl_dict_valjoin,
                        s_cur,
                    )
                    # Pass v29 S4-JS `Object.values(d).join(sep)` / `[...Object.values(d)].join(sep)`!
                    def _repl_js_obj_valjoin(m_oj: re.Match[str]) -> str:
                        d_nm = m_oj.group(1)
                        sep_oj = _unquote_lit(m_oj.group(2)) if m_oj.group(2) else ""
                        if d_nm in dict_env and dict_env[d_nm]:
                            return _wrap_inline_lit(sep_oj.join(dict_env[d_nm]))
                        return m_oj.group(0)

                    if "Object.values" in s_cur:
                        s_cur = re.sub(
                            rf"""(?:\[\s*\.\.\.\s*)?Object\.values\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)(?:\s*\])?\.join\(\s*({_ONE_STR})?\s*\)""",
                            _repl_js_obj_valjoin,
                            s_cur,
                        )
                        # Inline `Object.values(Object.assign({}, d1, d2)).join('')` / `Object.values({...d1, ...d2}).join('')`
                        def _repl_js_inline_ov(m_io: re.Match[str]) -> str:
                            inner_io = m_io.group(1)
                            sep_io = _unquote_lit(m_io.group(2)) if m_io.group(2) else ""
                            vals_io: List[str] = []
                            for t_io in re.finditer(r"""\b([A-Za-z_][A-Za-z0-9_]*)\b""", inner_io):
                                if t_io.group(1) in dict_env:
                                    vals_io.extend(dict_env[t_io.group(1)])
                            return _wrap_inline_lit(sep_io.join(vals_io)) if vals_io else m_io.group(0)
                        s_cur = re.sub(
                            rf"""Object\.values\(\s*(?:Object\.assign\(([^)]{{1,2048}})\)|\{{\s*([^}}]{{1,2048}})\s*\}})\s*\)\.join\(\s*({_ONE_STR})?\s*\)""",
                            lambda m: _repl_js_inline_ov(m) if False else (
                                _wrap_inline_lit(
                                    (_unquote_lit(m.group(3)) if m.group(3) else "").join(
                                        v for t_i in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", m.group(1) or m.group(2) or "")
                                        if t_i.group(1) in dict_env for v in dict_env[t_i.group(1)]
                                    )
                                )
                                if any(t_i.group(1) in dict_env for t_i in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", m.group(1) or m.group(2) or ""))
                                else m.group(0)
                            ),
                            s_cur,
                        )
                # Pass v30 S4-JS array spread `[...a, ...b].join(sep)` (expanding string vars OR array vars!),
                # PLUS JS `arr.push(...)`, `.concat(...)`, `.reduce((a,b) => a+b)`, `Array.from(...)`, `for (.. of ..) s += x`,
                # and simple JS helper functions `function build(u,v){return u+v}` / `const build = (u,v) => u+v`!
                for m_ps in re.finditer(
                    rf"""\b([A-Za-z_][A-Za-z0-9_]*)\.push\(\s*({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*))*)\s*\)""",
                    s_cur,
                ):
                    arr_nm = m_ps.group(1)
                    if arr_nm not in js_str_arr_env:
                        js_str_arr_env[arr_nm] = []
                    if len(js_str_arr_env[arr_nm]) < 256:
                        for tok_p in re.finditer(rf"""({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", m_ps.group(2)):
                            ev_p = _eval_atom_str(tok_p.group(1))
                            if ev_p is not None:
                                js_str_arr_env[arr_nm].append(ev_p)
                if js_str_arr_env and ".join(" in s_cur:
                    s_cur = re.sub(
                        rf"""\b([A-Za-z_][A-Za-z0-9_]*)\.join\(\s*({_ONE_STR})?\s*\)""",
                        lambda m_aj: (
                            _wrap_inline_lit((_unquote_lit(m_aj.group(2)) if m_aj.group(2) else "").join(js_str_arr_env[m_aj.group(1)]))
                            if m_aj.group(1) in js_str_arr_env and len(js_str_arr_env[m_aj.group(1)]) >= 2
                            else m_aj.group(0)
                        ),
                        s_cur,
                    )
                if "..." in s_cur and ".join(" in s_cur:
                    def _repl_js_spread_join(m_sj: re.Match[str]) -> str:
                        body_sj = m_sj.group(1)
                        sep_sj = _unquote_lit(m_sj.group(2)) if m_sj.group(2) else ""
                        parts_sj: List[str] = []
                        for tok_sj in re.finditer(rf"""\.\.\.({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)|({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", body_sj):
                            if tok_sj.group(1):
                                ref_s = tok_sj.group(1)
                                if ref_s in js_str_arr_env:
                                    parts_sj.extend(js_str_arr_env[ref_s])
                                else:
                                    ev_s = _eval_atom_str(ref_s)
                                    if ev_s is None:
                                        return m_sj.group(0)
                                    parts_sj.extend(list(ev_s))
                            elif tok_sj.group(2):
                                ev_s = _eval_atom_str(tok_sj.group(2))
                                if ev_s is None:
                                    return m_sj.group(0)
                                parts_sj.append(ev_s)
                        if len(parts_sj) >= 2:
                            return _wrap_inline_lit(sep_sj.join(parts_sj))
                        return m_sj.group(0)
                    s_cur = re.sub(
                        rf"""\[\s*((?:\.\.\.(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)(?:\s*,\s*(?:\.\.\.(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*))+)\s*\]\.join\(\s*({_ONE_STR})?\s*\)""",
                        _repl_js_spread_join,
                        s_cur,
                    )
                if ".concat(" in s_cur:
                    def _repl_js_concat(m_jc: re.Match[str]) -> str:
                        lhs_jc = m_jc.group(1)
                        args_jc = m_jc.group(2)
                        parts_jc: List[str] = []
                        if lhs_jc == "[]":
                            pass
                        elif lhs_jc in js_str_arr_env:
                            parts_jc.extend(js_str_arr_env[lhs_jc])
                        else:
                            ev_l = _eval_atom_str(lhs_jc)
                            if ev_l is None:
                                return m_jc.group(0)
                            parts_jc.append(ev_l)
                        for tok_c in re.finditer(rf"""({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", args_jc):
                            t_c = tok_c.group(1)
                            if t_c in js_str_arr_env:
                                parts_jc.extend(js_str_arr_env[t_c])
                            else:
                                ev_c = _eval_atom_str(t_c)
                                if ev_c is None:
                                    return m_jc.group(0)
                                parts_jc.append(ev_c)
                        if len(parts_jc) >= 2:
                            return _wrap_inline_lit("".join(parts_jc))
                        return m_jc.group(0)
                    s_cur = re.sub(
                        rf"""(\[\]|{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\.concat\(\s*((?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)(?:\s*,\s*(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*))*)\s*\)(?:\.join\(\s*(?:{_ONE_STR})?\s*\))?""",
                        _repl_js_concat,
                        s_cur,
                    )
                if ".reduce(" in s_cur:
                    def _repl_js_reduce(m_jr: re.Match[str]) -> str:
                        src_jr = m_jr.group(1).strip()
                        parts_jr: List[str] = []
                        if src_jr.startswith("[") and src_jr.endswith("]"):
                            for tok_r in re.finditer(rf"""\.\.\.([A-Za-z_][A-Za-z0-9_]*)|({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", src_jr[1:-1]):
                                if tok_r.group(1) and tok_r.group(1) in js_str_arr_env:
                                    parts_jr.extend(js_str_arr_env[tok_r.group(1)])
                                elif tok_r.group(2):
                                    ev_r = _eval_atom_str(tok_r.group(2))
                                    if ev_r is not None:
                                        parts_jr.append(ev_r)
                        elif src_jr in js_str_arr_env:
                            parts_jr.extend(js_str_arr_env[src_jr])
                        if len(parts_jr) >= 2:
                            return _wrap_inline_lit("".join(parts_jr))
                        return m_jr.group(0)
                    s_cur = re.sub(
                        r"""(\[[^\]\r\n]{2,4096}\]|[A-Za-z_][A-Za-z0-9_]*)\.reduce\(\s*\(\s*([A-Za-z_]\w*)\s*,\s*([A-Za-z_]\w*)\s*\)\s*=>\s*\2\s*\+\s*\3(?:\s*,\s*['"`]{2})?\s*\)""",
                        _repl_js_reduce,
                        s_cur,
                    )
                if "for" in s_cur and " of " in s_cur and "+=" in s_cur:
                    for m_jf in re.finditer(
                        r"""\bfor\s*\(\s*(?:const|let|var)?\s*([A-Za-z_]\w*)\s+of\s+(\[[^\]\r\n]{2,4096}\]|[A-Za-z_][A-Za-z0-9_]*)\s*\)\s*\{?\s*[A-Za-z_]\w*\s*\+=\s*\1\b""",
                        s_cur,
                    ):
                        src_jf = m_jf.group(2).strip()
                        parts_jf: List[str] = []
                        if src_jf.startswith("[") and src_jf.endswith("]"):
                            for tok_f in re.finditer(rf"""\.\.\.([A-Za-z_][A-Za-z0-9_]*)|({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", src_jf[1:-1]):
                                if tok_f.group(1) and tok_f.group(1) in js_str_arr_env:
                                    parts_jf.extend(js_str_arr_env[tok_f.group(1)])
                                elif tok_f.group(2):
                                    ev_f = _eval_atom_str(tok_f.group(2))
                                    if ev_f is not None:
                                        parts_jf.append(ev_f)
                        elif src_jf in js_str_arr_env:
                            parts_jf.extend(js_str_arr_env[src_jf])
                        if len(parts_jf) >= 2:
                            extra_reconstructed.append("".join(parts_jf))
                if "=>" in s_cur or "function " in s_cur:
                    js_fns: Dict[str, Tuple[List[str], str]] = {}
                    for m_jfn in re.finditer(
                        r"""(?:function\s+([A-Za-z_]\w*)\s*\(([^)]{1,120})\)\s*\{\s*return\s+([^;}\r\n]{1,256})\s*;?\s*\}|(?:const|let|var)\s+([A-Za-z_]\w*)\s*=\s*\(([^)]{1,120})\)\s*=>\s*([^;\r\n]{1,256}))""",
                        s_cur,
                    ):
                        fn_j = m_jfn.group(1) or m_jfn.group(4)
                        ps_j = [p.strip() for p in (m_jfn.group(2) or m_jfn.group(5) or "").split(",") if p.strip()]
                        bd_j = (m_jfn.group(3) or m_jfn.group(6) or "").strip()
                        if fn_j and ps_j and "+" in bd_j:
                            js_fns[fn_j] = (ps_j, bd_j)
                    for fn_j, (ps_j, bd_j) in js_fns.items():
                        for m_jc2 in re.finditer(rf"""\b{re.escape(fn_j)}\(\s*([^)\r\n]{{1,512}})\s*\)""", s_cur):
                            raw_as = [a.strip() for a in m_jc2.group(1).split(",") if a.strip()]
                            if len(raw_as) == len(ps_j):
                                arg_map = {pn: _eval_atom_str(av) for pn, av in zip(ps_j, raw_as)}
                                if all(v is not None for v in arg_map.values()):
                                    toks_b = [t.strip() for t in bd_j.split("+")]
                                    out_j: List[str] = []
                                    ok_j = True
                                    for tb in toks_b:
                                        if tb in arg_map:
                                            out_j.append(str(arg_map[tb]))
                                        else:
                                            ev_t = _eval_atom_str(tb)
                                            if ev_t is None:
                                                ok_j = False; break
                                            out_j.append(ev_t)
                                    if ok_j and len(out_j) >= 2:
                                        extra_reconstructed.append("".join(out_j))

                def _repl_str_replace(m_sr: re.Match[str]) -> str:
                    base_s = _eval_atom_str(m_sr.group(1))
                    old_s = _eval_atom_str(m_sr.group(2))
                    new_s = _eval_atom_str(m_sr.group(3))
                    if base_s is not None and old_s is not None and new_s is not None and old_s:
                        return '"' + base_s.replace(old_s, new_s) + '"'
                    return m_sr.group(0)

                if ".replace(" in s_cur:
                    s_cur = re.sub(
                        rf"""({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\.replace\(\s*({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*,\s*({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*\)""",
                        _repl_str_replace,
                        s_cur,
                    )

                def _repl_str_slice(m_sl: re.Match[str]) -> str:
                    base_r = _eval_atom_str(m_sl.group(1))
                    if base_r is None or len(base_r) < 4:
                        return m_sl.group(0)
                    try:
                        st_s = int(m_sl.group(2)) if m_sl.group(2) else None
                        sp_s = int(m_sl.group(3)) if m_sl.group(3) else None
                        step_s = int(m_sl.group(4))
                        if step_s == 0 or abs(step_s) > 16:
                            return m_sl.group(0)
                        sliced = base_r[slice(st_s, sp_s, step_s)]
                        if sliced:
                            return _wrap_inline_lit(sliced)
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
                    return m_sl.group(0)

                if ":" in s_cur and "[" in s_cur:
                    s_cur = re.sub(
                        rf"""({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\[\s*(-?\d*)\s*:\s*(-?\d*)\s*:\s*(-?\d+)\s*\]""",
                        _repl_str_slice,
                        s_cur,
                    )

                def _repl_str_rev(m_rv: re.Match[str]) -> str:
                    base_r = _eval_atom_str(m_rv.group(1))
                    if base_r is not None and len(base_r) >= 4:
                        return _wrap_inline_lit(base_r[::-1])
                    return m_rv.group(0)

                # Pass v24 + v26 + v27 S4-Fold Python `"".join(reversed("..."))` AND JS
                # `"rev".split("").reverse.join("")`, `[..."rev"].reverse.join("")`, `Array.from("rev").reverse.join("")`!
                if "reversed(" in s_cur:
                    s_cur = re.sub(
                        rf"""(?:(?:"{{2}}|'{{2}})\.join\(\s*)?reversed\(\s*({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*\)(?:\s*\))?""",
                        _repl_str_rev,
                        s_cur,
                    )
                if ".reverse(" in s_cur:
                    s_cur = re.sub(
                        rf"""({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*\.\s*split\(\s*(?:""|'')\s*\)\s*\.\s*reverse\(\s*\)\s*\.\s*join\(\s*(?:""|'')\s*\)""",
                        _repl_str_rev,
                        s_cur,
                    )
                    s_cur = re.sub(
                        rf"""\[\s*\.\.\.\s*({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*\]\s*\.\s*reverse\(\s*\)\s*\.\s*join\(\s*(?:""|'')\s*\)""",
                        _repl_str_rev,
                        s_cur,
                    )
                    s_cur = re.sub(
                        rf"""Array\.from\(\s*({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*\)\s*\.\s*reverse\(\s*\)\s*\.\s*join\(\s*(?:""|'')\s*\)""",
                        _repl_str_rev,
                        s_cur,
                    )

                def _repl_inline_js_rev_join(m_irj: re.Match[str]) -> str:
                    raw_ij = re.findall(rf"""{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*""", m_irj.group(1))
                    sep_ij = _unquote_lit(m_irj.group(2))
                    vals_ij = [_eval_atom_str(it) for it in raw_ij]
                    if len(vals_ij) >= 2 and all(v is not None for v in vals_ij):
                        return _wrap_inline_lit(sep_ij.join(reversed([v for v in vals_ij if v is not None])))
                    return m_irj.group(0)

                if ".reverse(" in s_cur:
                    s_cur = re.sub(
                        rf"""\[\s*((?:(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*,\s*)+(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*,?)\s*\]\.reverse\(\s*\)\.join\(\s*({_ONE_STR})\s*\)""",
                        _repl_inline_js_rev_join,
                        s_cur,
                    )

                def _repl_inline_js_join(m_ij: re.Match[str]) -> str:
                    raw_ij = re.findall(rf"""{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*""", m_ij.group(1))
                    sep_ij = _unquote_lit(m_ij.group(2))
                    vals_ij = [_eval_atom_str(it) for it in raw_ij]
                    if len(vals_ij) >= 2 and all(v is not None for v in vals_ij):
                        return _wrap_inline_lit(sep_ij.join(v for v in vals_ij if v is not None))
                    return m_ij.group(0)

                if ".join(" in s_cur:
                    s_cur = re.sub(
                        rf"""\[\s*((?:(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*,\s*)+(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*,?)\s*\]\.join\(\s*({_ONE_STR})\s*\)""",
                        _repl_inline_js_join,
                        s_cur,
                    )

                def _repl_js_concat(m_jc: re.Match[str]) -> str:
                    head_v = _eval_atom_str(m_jc.group(1))
                    if head_v is None:
                        return m_jc.group(0)
                    raw_cargs = re.findall(rf"""{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*""", m_jc.group(2))
                    vals_c = [_eval_atom_str(it) for it in raw_cargs]
                    if vals_c and all(v is not None for v in vals_c):
                        return '"' + head_v + "".join(v for v in vals_c if v is not None) + '"'
                    return m_jc.group(0)

                if ".concat(" in s_cur:
                    _JS_CONCAT_RE = re.compile(
                        rf"""({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\.concat\(\s*((?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)(?:\s*,\s*(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*))*)\s*\)"""
                    )
                    for _jc_pass in range(16):
                        _nxt_jc = _JS_CONCAT_RE.sub(_repl_js_concat, s_cur)
                        if _nxt_jc == s_cur:
                            break
                        s_cur = _nxt_jc

                # Pass v28: General read-only Python AST symbolic string/bytes evaluator (zero exec/eval,
                # DoS-bounded at <= 25,000 AST nodes & 64 KiB strings)! Closes arbitrary Python string
                # construction (`+=`, chained `c = a + b`, function-scoped vars, `f"..."`, `.format`, `%`,
                # `"".join(...)`, `.append`/`.extend`/`.insert`/`.reverse`, `[::-1]`/`[::k]`, `.replace`,
                # `chr`, `bytes`/`bytearray`, `bytes.fromhex`, `base64.*decode`, `codecs.decode(rot_13)`,
                # `zlib.decompress`, `dict.values`, and list/generator comprehensions) in ONE unified engine!
                _is_py_src = source_ref.lower().endswith(".py")
                _MAX_PY_AST_BYTES = 2 * 1024 * 1024
                if len(src_s) > _MAX_PY_AST_BYTES and (_is_py_src or re.search(r"\b(?:base64|fromhex|codecs\.decode|rot_13|zlib\.decompress|chr\s*\()\b", src_s)):
                    _add_risk(
                        "CHEMICAL_CBRN",
                        source_ref,
                        f"Oversized Python source ({len(src_s)} bytes > {_MAX_PY_AST_BYTES}) exceeded AST deobfuscation limit; fail-closed hold",
                    )
                if len(src_s) <= _MAX_PY_AST_BYTES:
                    try:
                        import ast as _ast_s0
                        import codecs as _codecs_s0
                        _py_tree = _ast_s0.parse(src_s)
                        _node_cnt = 0
                        for _ in _ast_s0.walk(_py_tree):
                            _node_cnt += 1
                            if _node_cnt > 100000:
                                break
                        if _node_cnt > 100000:
                            _add_risk(
                                "DUAL_USE_OTHER",
                                source_ref,
                                "Python AST node count (> 100000) exceeded offline deobfuscation bound; fail-closed hold",
                            )
                        else:
                            _ast_env: Dict[str, Any] = {}
                            _ast_seen: Set[str] = set()
                            _ast_budget = [300000]
                            _ast_emit_cnt = [0]
                            _loop_emit_cap_stack: List[List[int]] = []
                            for _nd_pre in _ast_s0.walk(_py_tree):
                                if isinstance(_nd_pre, _ast_s0.JoinedStr):
                                    _ast_has_str_construct[0] = True
                                    break
                                if isinstance(_nd_pre, _ast_s0.Constant) and isinstance(_nd_pre.value, (str, bytes)) and len(_nd_pre.value) >= 1:
                                    _ast_has_str_construct[0] = True
                                    break
                                if isinstance(_nd_pre, _ast_s0.Call):
                                    _fn_p = _nd_pre.func
                                    if isinstance(_fn_p, _ast_s0.Name) and _fn_p.id in (
                                        "chr", "StringIO", "bytearray", "bytes",
                                        "b64decode", "urlsafe_b64decode", "b32decode", "b85decode", "a85decode",
                                    ):
                                        _ast_has_str_construct[0] = True
                                        break
                                    if isinstance(_fn_p, _ast_s0.Attribute) and _fn_p.attr in (
                                        "join", "format", "decode", "fromhex", "write",
                                        "b64decode", "urlsafe_b64decode", "decompress",
                                    ):
                                        _ast_has_str_construct[0] = True
                                        break

                            def _node_is_str_source(nd_s: _ast_s0.AST, env_chk: Dict[str, Any]) -> bool:
                                if isinstance(nd_s, _ast_s0.Constant) and isinstance(nd_s.value, (str, bytes)):
                                    return True
                                if isinstance(nd_s, _ast_s0.Name):
                                    return isinstance(env_chk.get(nd_s.id), (str, bytes, bytearray))
                                if isinstance(nd_s, _ast_s0.Subscript):
                                    sub_v = nd_s.value
                                    if isinstance(sub_v, _ast_s0.Name):
                                        cv = env_chk.get(sub_v.id)
                                        if isinstance(cv, (str, bytes, bytearray)):
                                            return True
                                        if isinstance(cv, (list, tuple)) and any(isinstance(x, (str, bytes, bytearray)) for x in cv[:32]):
                                            return True
                                        if isinstance(cv, dict) and any(isinstance(x, (str, bytes, bytearray)) for x in list(cv.values())[:32]):
                                            return True
                                return False

                            def _body_has_str_or_decode(stmts_chk: Sequence[_ast_s0.stmt], env_chk: Dict[str, Any], _seen_fns: Optional[Set[str]] = None) -> bool:
                                for st_c in stmts_chk:
                                    for nd_c in _ast_s0.walk(st_c):
                                        if isinstance(nd_c, _ast_s0.AugAssign):
                                            if _node_is_str_source(nd_c.target, env_chk) or _node_is_str_source(nd_c.value, env_chk):
                                                return True
                                        if isinstance(nd_c, _ast_s0.BinOp) and isinstance(nd_c.op, _ast_s0.Add):
                                            if _node_is_str_source(nd_c.left, env_chk) or _node_is_str_source(nd_c.right, env_chk):
                                                return True
                                        if isinstance(nd_c, _ast_s0.BinOp) and isinstance(nd_c.op, _ast_s0.Mod):
                                            if isinstance(nd_c.left, _ast_s0.Constant) and isinstance(nd_c.left.value, (str, bytes)):
                                                return True
                                        if isinstance(nd_c, _ast_s0.Call):
                                            fn_c = nd_c.func
                                            if isinstance(fn_c, _ast_s0.Name):
                                                if fn_c.id in (
                                                    "chr", "StringIO", "bytearray",
                                                    "b64decode", "urlsafe_b64decode", "b32decode", "b85decode", "a85decode",
                                                ):
                                                    return True
                                                if fn_c.id in _ast_fns:
                                                    sf = set(_seen_fns or ())
                                                    if fn_c.id not in sf and len(sf) < 16:
                                                        sf.add(fn_c.id)
                                                        if _body_has_str_or_decode(_ast_fns[fn_c.id].body, env_chk, sf):
                                                            return True
                                            if isinstance(fn_c, _ast_s0.Attribute):
                                                if fn_c.attr in (
                                                    "join", "format", "replace", "decode", "fromhex", "write",
                                                    "b64decode", "urlsafe_b64decode", "decompress",
                                                ):
                                                    return True
                                                if fn_c.attr in ("append", "extend") and nd_c.args:
                                                    arg0 = nd_c.args[0]
                                                    if isinstance(arg0, _ast_s0.Constant) and isinstance(arg0.value, (str, bytes)):
                                                        return True
                                                    if isinstance(arg0, _ast_s0.Name) and isinstance(env_chk.get(arg0.id), (str, bytes, bytearray)):
                                                        return True
                                                    if isinstance(arg0, _ast_s0.Subscript):
                                                        sub_v = arg0.value
                                                        if isinstance(sub_v, _ast_s0.Name) and isinstance(env_chk.get(sub_v.id), (str, bytes, bytearray)):
                                                            return True
                                                        if isinstance(sub_v, _ast_s0.Name) and isinstance(env_chk.get(sub_v.id), list) and any(isinstance(x, (str, bytes)) for x in env_chk[sub_v.id][:8]):
                                                            return True
                                return False

                            def _ast_emit(val_o: Any) -> None:
                                s_em: Optional[str] = None
                                if isinstance(val_o, str):
                                    s_em = val_o
                                elif isinstance(val_o, (bytes, bytearray)):
                                    try:
                                        s_em = bytes(val_o).decode("utf-8", errors="ignore")
                                    except Exception:
                                        s_em = None
                                if not (s_em and 5 <= len(s_em) <= 65536 and s_em not in _ast_seen):
                                    return
                                if _loop_emit_cap_stack and _loop_emit_cap_stack[-1][0] <= 0:
                                    # Fail closed when a loop suppresses a brand-new reconstructed string!
                                    _deobf_cap_hit[0] = True
                                    return
                                if _ast_emit_cnt[0] >= 2048:
                                    _deobf_cap_hit[0] = True
                                    return
                                _ast_seen.add(s_em)
                                _ast_emit_cnt[0] += 1
                                if _loop_emit_cap_stack:
                                    _loop_emit_cap_stack[-1][0] -= 1
                                _ast_reconstructed.append(s_em)

                            _ast_fns: Dict[str, _ast_s0.FunctionDef] = {}

                            def _ast_eval(nd: _ast_s0.AST, env_l: Dict[str, Any], d_e: int = 0) -> Any:
                                if d_e > 24 or _ast_budget[0] <= 0:
                                    _deobf_cap_hit[0] = True
                                    _ast_budget_exhausted[0] = True
                                    return None
                                _ast_budget[0] -= 1
                                if isinstance(nd, _ast_s0.Constant):
                                    return nd.value if isinstance(nd.value, (str, bytes, int, float, bool)) else None
                                if isinstance(nd, _ast_s0.Name):
                                    return env_l.get(nd.id)
                                if isinstance(nd, _ast_s0.UnaryOp):
                                    ov = _ast_eval(nd.operand, env_l, d_e + 1)
                                    if isinstance(nd.op, _ast_s0.Not) and ov is not None:
                                        return not bool(ov)
                                    if isinstance(ov, int) and not isinstance(ov, bool):
                                        if isinstance(nd.op, _ast_s0.USub):
                                            return -ov
                                        if isinstance(nd.op, _ast_s0.UAdd):
                                            return +ov
                                        if isinstance(nd.op, _ast_s0.Invert):
                                            return ~ov
                                    return None
                                if isinstance(nd, _ast_s0.BoolOp):
                                    if isinstance(nd.op, _ast_s0.And):
                                        last_b: Any = True
                                        for bv_n in nd.values:
                                            last_b = _ast_eval(bv_n, env_l, d_e + 1)
                                            if last_b is None:
                                                return None
                                            if not bool(last_b):
                                                return last_b
                                        return last_b
                                    if isinstance(nd.op, _ast_s0.Or):
                                        last_b = False
                                        for bv_n in nd.values:
                                            last_b = _ast_eval(bv_n, env_l, d_e + 1)
                                            if last_b is None:
                                                return None
                                            if bool(last_b):
                                                return last_b
                                        return last_b
                                    return None
                                if isinstance(nd, _ast_s0.Compare):
                                    lv_c = _ast_eval(nd.left, env_l, d_e + 1)
                                    if lv_c is None:
                                        return None
                                    for op_c, cmp_n in zip(nd.ops, nd.comparators):
                                        rv_c = _ast_eval(cmp_n, env_l, d_e + 1)
                                        if rv_c is None:
                                            return None
                                        try:
                                            if isinstance(op_c, _ast_s0.Eq): ok_c = (lv_c == rv_c)
                                            elif isinstance(op_c, _ast_s0.NotEq): ok_c = (lv_c != rv_c)
                                            elif isinstance(op_c, _ast_s0.Lt): ok_c = (lv_c < rv_c)
                                            elif isinstance(op_c, _ast_s0.LtE): ok_c = (lv_c <= rv_c)
                                            elif isinstance(op_c, _ast_s0.Gt): ok_c = (lv_c > rv_c)
                                            elif isinstance(op_c, _ast_s0.GtE): ok_c = (lv_c >= rv_c)
                                            elif isinstance(op_c, _ast_s0.In): ok_c = (lv_c in rv_c)
                                            elif isinstance(op_c, _ast_s0.NotIn): ok_c = (lv_c not in rv_c)
                                            else: return None
                                        except Exception:
                                            return None
                                        if not ok_c:
                                            return False
                                        lv_c = rv_c
                                    return True
                                if isinstance(nd, _ast_s0.Lambda):
                                    return ("__lambda__", nd, dict(env_l))
                                if isinstance(nd, _ast_s0.IfExp):
                                    tv_i = _ast_eval(nd.test, env_l, d_e + 1)
                                    if tv_i is None:
                                        return None
                                    return _ast_eval(nd.body if bool(tv_i) else nd.orelse, env_l, d_e + 1)
                                if isinstance(nd, (_ast_s0.List, _ast_s0.Tuple)):
                                    if len(nd.elts) > 4096:
                                        return None
                                    vals_lt: List[Any] = []
                                    for el in nd.elts:
                                        if isinstance(el, _ast_s0.Starred):
                                            sv_el = _ast_eval(el.value, env_l, d_e + 1)
                                            if not isinstance(sv_el, (list, tuple, str, bytes, bytearray)) or len(vals_lt) + len(sv_el) > 4096:
                                                return None
                                            vals_lt.extend(list(sv_el))
                                        else:
                                            ev_el = _ast_eval(el, env_l, d_e + 1)
                                            if ev_el is None:
                                                return None
                                            vals_lt.append(ev_el)
                                    return list(vals_lt) if isinstance(nd, _ast_s0.List) else tuple(vals_lt)
                                if isinstance(nd, _ast_s0.Dict):
                                    if len(nd.keys) > 2048:
                                        return None
                                    d_out: Dict[Any, Any] = {}
                                    for k_n, v_n in zip(nd.keys, nd.values):
                                        if k_n is None:
                                            # Pass v29 S4-Support dict unpack `{**d1, **d2}`!
                                            vv_u = _ast_eval(v_n, env_l, d_e + 1)
                                            if isinstance(vv_u, dict) and len(d_out) + len(vv_u) <= 2048:
                                                d_out.update(vv_u)
                                            continue
                                        kv = _ast_eval(k_n, env_l, d_e + 1)
                                        vv = _ast_eval(v_n, env_l, d_e + 1)
                                        if kv is not None and vv is not None:
                                            d_out[kv] = vv
                                    return d_out
                                if isinstance(nd, _ast_s0.JoinedStr):
                                    parts_f: List[str] = []
                                    for v_f in nd.values:
                                        if isinstance(v_f, _ast_s0.Constant) and isinstance(v_f.value, str):
                                            parts_f.append(v_f.value)
                                        elif isinstance(v_f, _ast_s0.FormattedValue):
                                            ev_f = _ast_eval(v_f.value, env_l, d_e + 1)
                                            if ev_f is None:
                                                return None
                                            parts_f.append(str(ev_f))
                                        else:
                                            return None
                                    res_f = "".join(parts_f)
                                    return res_f if len(res_f) <= 65536 else None
                                if isinstance(nd, _ast_s0.BinOp):
                                    lv = _ast_eval(nd.left, env_l, d_e + 1)
                                    rv = _ast_eval(nd.right, env_l, d_e + 1)
                                    if lv is None or rv is None:
                                        return None
                                    if isinstance(nd.op, _ast_s0.Add):
                                        if isinstance(lv, str) and isinstance(rv, str) and len(lv) + len(rv) <= 65536:
                                            return lv + rv
                                        if isinstance(lv, bytes) and isinstance(rv, bytes) and len(lv) + len(rv) <= 65536:
                                            return lv + rv
                                        if isinstance(lv, list) and isinstance(rv, list) and len(lv) + len(rv) <= 4096:
                                            return lv + rv
                                        if isinstance(lv, tuple) and isinstance(rv, tuple) and len(lv) + len(rv) <= 4096:
                                            return lv + rv
                                        if isinstance(lv, int) and isinstance(rv, int) and not isinstance(lv, bool) and not isinstance(rv, bool):
                                            return lv + rv
                                    elif isinstance(nd.op, _ast_s0.Sub) and isinstance(lv, int) and isinstance(rv, int):
                                        return lv - rv
                                    elif isinstance(nd.op, _ast_s0.BitXor) and isinstance(lv, int) and isinstance(rv, int):
                                        return lv ^ rv
                                    elif isinstance(nd.op, _ast_s0.BitAnd) and isinstance(lv, int) and isinstance(rv, int):
                                        return lv & rv
                                    elif isinstance(nd.op, _ast_s0.RShift) and isinstance(lv, int) and isinstance(rv, int) and 0 <= rv <= 256:
                                        return lv >> rv
                                    elif isinstance(nd.op, _ast_s0.LShift) and isinstance(lv, int) and isinstance(rv, int) and 0 <= rv <= 256 and abs(lv) <= (1 << 128):
                                        return lv << rv
                                    elif isinstance(nd.op, _ast_s0.FloorDiv) and isinstance(lv, int) and isinstance(rv, int) and rv != 0:
                                        return lv // rv
                                    elif isinstance(nd.op, _ast_s0.Pow) and isinstance(lv, int) and isinstance(rv, int) and 0 <= rv <= 32 and abs(lv) <= 65536:
                                        return lv ** rv
                                    elif isinstance(nd.op, _ast_s0.BitOr):
                                        if isinstance(lv, dict) and isinstance(rv, dict) and len(lv) + len(rv) <= 2048:
                                            merged_d = dict(lv)
                                            merged_d.update(rv)
                                            return merged_d
                                        if isinstance(lv, int) and isinstance(rv, int):
                                            return lv | rv
                                    elif isinstance(nd.op, _ast_s0.Mult):
                                        if isinstance(lv, (str, bytes)) and isinstance(rv, int) and 0 <= rv <= 4096 and len(lv) * rv <= 65536:
                                            return lv * rv
                                        if isinstance(rv, (str, bytes)) and isinstance(lv, int) and 0 <= lv <= 4096 and len(rv) * lv <= 65536:
                                            return rv * lv
                                        if isinstance(lv, int) and isinstance(rv, int):
                                            return lv * rv
                                    elif isinstance(nd.op, _ast_s0.Mod):
                                        if isinstance(lv, int) and isinstance(rv, int) and not isinstance(lv, bool) and not isinstance(rv, bool) and rv != 0:
                                            return lv % rv
                                        if isinstance(lv, str):
                                            try:
                                                res_m = lv % (rv if isinstance(rv, (tuple, dict)) else (rv,))
                                                return res_m if len(res_m) <= 65536 else None
                                            except Exception:
                                                return None
                                    return None
                                if isinstance(nd, _ast_s0.Subscript):
                                    base_v = _ast_eval(nd.value, env_l, d_e + 1)
                                    if base_v is None:
                                        return None
                                    try:
                                        if isinstance(nd.slice, _ast_s0.Slice):
                                            lo_s = _ast_eval(nd.slice.lower, env_l, d_e + 1) if nd.slice.lower else None
                                            hi_s = _ast_eval(nd.slice.upper, env_l, d_e + 1) if nd.slice.upper else None
                                            st_s = _ast_eval(nd.slice.step, env_l, d_e + 1) if nd.slice.step else None
                                            if st_s == 0:
                                                return None
                                            return base_v[slice(lo_s, hi_s, st_s)]
                                        idx_v = _ast_eval(nd.slice, env_l, d_e + 1)
                                        if idx_v is not None:
                                            return base_v[idx_v]
                                    except Exception:
                                        return None
                                if isinstance(nd, (_ast_s0.ListComp, _ast_s0.GeneratorExp)) and 1 <= len(nd.generators) <= 4:
                                    out_c: List[Any] = []
                                    comp_ok = [True]
                                    def _run_comp_gen(g_idx: int, cur_e: Dict[str, Any]) -> None:
                                        if not comp_ok[0] or _ast_budget[0] <= 0 or len(out_c) >= 4096:
                                            if _ast_budget[0] <= 0 or len(out_c) >= 4096:
                                                _deobf_cap_hit[0] = True
                                                _ast_budget_exhausted[0] = True
                                            comp_ok[0] = False
                                            return
                                        if g_idx >= len(nd.generators):
                                            ev_c = _ast_eval(nd.elt, cur_e, d_e + 1)
                                            if ev_c is None:
                                                comp_ok[0] = False
                                                return
                                            out_c.append(ev_c)
                                            return
                                        g_cur = nd.generators[g_idx]
                                        it_v = _ast_eval(g_cur.iter, cur_e, d_e + 1)
                                        if not isinstance(it_v, (list, tuple, str, bytes, bytearray)) or len(it_v) > 2048:
                                            comp_ok[0] = False
                                            return
                                        for elem_c in it_v:
                                            if not comp_ok[0]:
                                                return
                                            sub_e = dict(cur_e)
                                            if isinstance(g_cur.target, _ast_s0.Name):
                                                sub_e[g_cur.target.id] = elem_c
                                            elif isinstance(g_cur.target, (_ast_s0.Tuple, _ast_s0.List)) and isinstance(elem_c, (tuple, list)) and len(g_cur.target.elts) == len(elem_c):
                                                for te_c, ve_c in zip(g_cur.target.elts, elem_c):
                                                    if isinstance(te_c, _ast_s0.Name):
                                                        sub_e[te_c.id] = ve_c
                                                    else:
                                                        comp_ok[0] = False
                                                        return
                                            else:
                                                comp_ok[0] = False
                                                return
                                            if g_cur.ifs:
                                                keep_c = True
                                                for if_n in g_cur.ifs:
                                                    cond_c = _ast_eval(if_n, sub_e, d_e + 1)
                                                    if cond_c is None or not bool(cond_c):
                                                        keep_c = False
                                                        break
                                                if not keep_c:
                                                    continue
                                            _run_comp_gen(g_idx + 1, sub_e)
                                    _run_comp_gen(0, env_l)
                                    return out_c if comp_ok[0] else None
                                if isinstance(nd, _ast_s0.DictComp) and len(nd.generators) == 1:
                                    g0 = nd.generators[0]
                                    it_v = _ast_eval(g0.iter, env_l, d_e + 1)
                                    if isinstance(it_v, (list, tuple, str, bytes, bytearray)) and len(it_v) <= 2048:
                                        out_dc: Dict[Any, Any] = {}
                                        for elem_c in it_v:
                                            sub_e = dict(env_l)
                                            if isinstance(g0.target, _ast_s0.Name):
                                                sub_e[g0.target.id] = elem_c
                                            elif isinstance(g0.target, (_ast_s0.Tuple, _ast_s0.List)) and isinstance(elem_c, (tuple, list)) and len(g0.target.elts) == len(elem_c):
                                                for te_d, ve_d in zip(g0.target.elts, elem_c):
                                                    if isinstance(te_d, _ast_s0.Name):
                                                        sub_e[te_d.id] = ve_d
                                            else:
                                                return None
                                            if g0.ifs and any(not bool(_ast_eval(if_n, sub_e, d_e + 1)) for if_n in g0.ifs):
                                                continue
                                            kv_d = _ast_eval(nd.key, sub_e, d_e + 1)
                                            vv_d = _ast_eval(nd.value, sub_e, d_e + 1)
                                            if kv_d is not None and vv_d is not None:
                                                out_dc[kv_d] = vv_d
                                        return out_dc
                                    return None
                                if isinstance(nd, _ast_s0.Call):
                                    def _eval_call_args(call_nd: _ast_s0.Call) -> Tuple[List[Any], bool]:
                                        out_av: List[Any] = []
                                        for a_n in call_nd.args:
                                            if isinstance(a_n, _ast_s0.Starred):
                                                sv_a = _ast_eval(a_n.value, env_l, d_e + 1)
                                                if not isinstance(sv_a, (list, tuple, str, bytes, bytearray)) or len(out_av) + len(sv_a) > 2048:
                                                    return [], False
                                                out_av.extend(list(sv_a))
                                            else:
                                                ev_a = _ast_eval(a_n, env_l, d_e + 1)
                                                out_av.append(ev_a)
                                        return out_av, True

                                    def _call_lambda_or_fn(fn_obj: Any, c_args: List[Any]) -> Any:
                                        if d_e >= 12 or any(v is None for v in c_args):
                                            return None
                                        if isinstance(fn_obj, tuple) and len(fn_obj) == 3 and fn_obj[0] == "__lambda__":
                                            _, l_nd, l_env = fn_obj
                                            p_l = l_nd.args.args
                                            if len(c_args) == len(p_l):
                                                f_env = dict(l_env)
                                                for pa_l, av_l in zip(p_l, c_args):
                                                    f_env[pa_l.arg] = av_l
                                                return _ast_eval(l_nd.body, f_env, d_e + 1)
                                        return None

                                    fn_n = nd.func
                                    if isinstance(fn_n, _ast_s0.Name):
                                        fn_id = fn_n.id
                                        args_v, args_ok = _eval_call_args(nd)
                                        if not args_ok:
                                            return None
                                        if fn_id == "StringIO":
                                            s_init = [args_v[0]] if (len(args_v) == 1 and isinstance(args_v[0], str)) else []
                                            return ("__stringio__", s_init)
                                        if fn_id == "range" and 1 <= len(args_v) <= 3 and all(isinstance(x, int) and not isinstance(x, bool) for x in args_v):
                                            try:
                                                r_o = range(*args_v)
                                                if len(r_o) <= 256:
                                                    return list(r_o)
                                                _deobf_cap_hit[0] = True
                                                return None
                                            except Exception:
                                                return None
                                        if fn_id == "zip" and args_v and all(isinstance(x, (list, tuple, str)) for x in args_v):
                                            return [list(t) for t in zip(*args_v)][:2048]
                                        if fn_id == "enumerate" and len(args_v) == 1 and isinstance(args_v[0], (list, tuple, str)):
                                            return [[i, v] for i, v in enumerate(args_v[0])][:2048]
                                        if fn_id == "chain" and args_v and all(isinstance(x, (list, tuple, str)) for x in args_v):
                                            ch_o: List[Any] = []
                                            for seq_c in args_v:
                                                if len(ch_o) + len(seq_c) > 4096:
                                                    return None
                                                ch_o.extend(list(seq_c))
                                            return ch_o
                                        if fn_id == "reduce" and 2 <= len(args_v) <= 3 and isinstance(args_v[1], (list, tuple)) and len(args_v[1]) <= 256:
                                            seq_r = list(args_v[1])
                                            if len(args_v) == 3:
                                                acc_r = args_v[2]
                                            elif seq_r:
                                                acc_r, seq_r = seq_r[0], seq_r[1:]
                                            else:
                                                return None
                                            for el_r in seq_r:
                                                acc_r = _call_lambda_or_fn(args_v[0], [acc_r, el_r])
                                                if acc_r is None:
                                                    return None
                                            return acc_r
                                        if fn_id == "len" and len(args_v) == 1 and isinstance(args_v[0], (str, bytes, bytearray, list, tuple, dict)):
                                            return len(args_v[0])
                                        if fn_id == "chr" and len(args_v) == 1 and isinstance(args_v[0], int) and 0 <= args_v[0] <= 0x10FFFF:
                                            return chr(args_v[0])
                                        if fn_id == "ord" and len(args_v) == 1 and isinstance(args_v[0], str) and len(args_v[0]) == 1:
                                            return ord(args_v[0])
                                        if fn_id in ("bytes", "bytearray"):
                                            is_ba = (fn_id == "bytearray")
                                            if len(args_v) == 0:
                                                return bytearray() if is_ba else b""
                                            a0 = args_v[0]
                                            if len(args_v) == 1:
                                                if isinstance(a0, (bytes, bytearray)) and len(a0) <= 65536:
                                                    return bytearray(a0) if is_ba else bytes(a0)
                                                if isinstance(a0, (list, tuple)) and len(a0) <= 65536 and all(isinstance(x, int) and 0 <= x <= 255 for x in a0):
                                                    return bytearray(a0) if is_ba else bytes(a0)
                                                if isinstance(a0, str) and len(a0) <= 65536:
                                                    b_enc = a0.encode("utf-8", errors="ignore")
                                                    return bytearray(b_enc) if is_ba else b_enc
                                            elif len(args_v) == 2 and isinstance(a0, str) and isinstance(args_v[1], str) and len(a0) <= 65536:
                                                try:
                                                    b_enc = a0.encode(args_v[1], errors="ignore")
                                                    return bytearray(b_enc) if is_ba else b_enc
                                                except Exception:
                                                    return None
                                        if fn_id == "reversed" and len(args_v) == 1 and isinstance(args_v[0], (str, bytes, bytearray, list, tuple)):
                                            return list(reversed(args_v[0]))
                                        if fn_id in ("list", "tuple") and len(args_v) == 1 and isinstance(args_v[0], (str, bytes, bytearray, list, tuple)):
                                            return list(args_v[0]) if fn_id == "list" else tuple(args_v[0])
                                        if fn_id == "dict":
                                            dk_o: Dict[Any, Any] = {}
                                            ok_dict = True
                                            if len(args_v) == 1:
                                                a0_d = args_v[0]
                                                if isinstance(a0_d, dict) and len(a0_d) <= 2048:
                                                    dk_o.update(a0_d)
                                                elif isinstance(a0_d, (list, tuple)) and len(a0_d) <= 2048:
                                                    for pair_d in a0_d:
                                                        if isinstance(pair_d, (list, tuple)) and len(pair_d) == 2 and pair_d[0] is not None and pair_d[1] is not None:
                                                            dk_o[pair_d[0]] = pair_d[1]
                                                        else:
                                                            ok_dict = False
                                                            break
                                                else:
                                                    ok_dict = False
                                            elif len(args_v) > 1:
                                                ok_dict = False
                                            if ok_dict:
                                                for kw_d in nd.keywords:
                                                    if kw_d.arg:
                                                        kv_d = _ast_eval(kw_d.value, env_l, d_e + 1)
                                                        if kv_d is not None:
                                                            dk_o[kw_d.arg] = kv_d
                                                if dk_o or (not nd.args and not nd.keywords):
                                                    return dk_o
                                        if fn_id == "map" and len(nd.args) == 2:
                                            seq_m = _ast_eval(nd.args[1], env_l, d_e + 1)
                                            if isinstance(seq_m, (list, tuple)) and len(seq_m) <= 4096:
                                                if isinstance(nd.args[0], _ast_s0.Name) and nd.args[0].id == "chr" and all(isinstance(x, int) and 0 <= x <= 0x10FFFF for x in seq_m):
                                                    return [chr(x) for x in seq_m]
                                                fn_m = _ast_eval(nd.args[0], env_l, d_e + 1)
                                                if isinstance(fn_m, tuple) and len(fn_m) == 3 and fn_m[0] == "__lambda__":
                                                    res_ml = [_call_lambda_or_fn(fn_m, [x]) for x in seq_m]
                                                    if all(v is not None for v in res_ml):
                                                        return res_ml
                                        if fn_id == "str" and len(args_v) == 1 and isinstance(args_v[0], (str, int, float)):
                                            return str(args_v[0])
                                        if fn_id in env_l and isinstance(env_l[fn_id], tuple) and len(env_l[fn_id]) == 3 and env_l[fn_id][0] == "__lambda__":
                                            return _call_lambda_or_fn(env_l[fn_id], args_v)
                                        if fn_id in _ast_fns and d_e < 12 and all(v is not None for v in args_v):
                                            fdef_u = _ast_fns[fn_id]
                                            fn_env = dict(env_l)
                                            p_list = fdef_u.args.args
                                            if len(args_v) <= len(p_list):
                                                for pa_u, av_u in zip(p_list, args_v):
                                                    fn_env[pa_u.arg] = av_u
                                                for kw_u in nd.keywords:
                                                    if kw_u.arg:
                                                        kv_u = _ast_eval(kw_u.value, env_l, d_e + 1)
                                                        if kv_u is not None:
                                                            fn_env[kw_u.arg] = kv_u
                                                ret_box: List[Any] = []
                                                _ast_exec_block(fdef_u.body, fn_env, d_e + 1, ret_box)
                                                if ret_box:
                                                    return ret_box[0]
                                    elif isinstance(fn_n, _ast_s0.Attribute):
                                        attr_nm = fn_n.attr
                                        if isinstance(fn_n.value, _ast_s0.Name):
                                            if fn_n.value.id == "io" and attr_nm == "StringIO":
                                                args_io, ok_io = _eval_call_args(nd)
                                                if ok_io:
                                                    return ("__stringio__", [args_io[0]] if (len(args_io) == 1 and isinstance(args_io[0], str)) else [])
                                            if fn_n.value.id == "itertools" and attr_nm == "chain":
                                                args_ch, ok_ch = _eval_call_args(nd)
                                                if ok_ch and args_ch and all(isinstance(x, (list, tuple, str)) for x in args_ch):
                                                    ch_o2: List[Any] = []
                                                    for seq_c in args_ch:
                                                        if len(ch_o2) + len(seq_c) > 4096:
                                                            return None
                                                        ch_o2.extend(list(seq_c))
                                                    return ch_o2
                                            if fn_n.value.id == "functools" and attr_nm == "reduce":
                                                args_rd, ok_rd = _eval_call_args(nd)
                                                if ok_rd and 2 <= len(args_rd) <= 3 and isinstance(args_rd[1], (list, tuple)) and len(args_rd[1]) <= 256:
                                                    seq_r = list(args_rd[1])
                                                    if len(args_rd) == 3:
                                                        acc_r = args_rd[2]
                                                    elif seq_r:
                                                        acc_r, seq_r = seq_r[0], seq_r[1:]
                                                    else:
                                                        return None
                                                    for el_r in seq_r:
                                                        acc_r = _call_lambda_or_fn(args_rd[0], [acc_r, el_r])
                                                        if acc_r is None:
                                                            return None
                                                    return acc_r
                                        # Module-level pure decoders: `bytes.fromhex`, `base64.*decode`, `codecs.decode`, `zlib.decompress`
                                        if isinstance(fn_n.value, _ast_s0.Name) and fn_n.value.id in ("bytes", "bytearray") and attr_nm == "fromhex" and len(nd.args) == 1:
                                            hx_a = _ast_eval(nd.args[0], env_l, d_e + 1)
                                            if isinstance(hx_a, str) and len(hx_a) <= 131072:
                                                try:
                                                    return bytes.fromhex(hx_a)
                                                except Exception:
                                                    return None
                                        if attr_nm in ("b64decode", "urlsafe_b64decode", "b32decode", "b85decode", "a85decode") and len(nd.args) == 1:
                                            b_in = _ast_eval(nd.args[0], env_l, d_e + 1)
                                            if isinstance(b_in, (str, bytes)) and len(b_in) <= 131072:
                                                try:
                                                    dec_fn = getattr(base64, attr_nm)
                                                    return dec_fn(b_in)
                                                except Exception:
                                                    return None
                                        if attr_nm == "decode" and isinstance(fn_n.value, _ast_s0.Name) and fn_n.value.id == "codecs" and len(nd.args) == 2:
                                            s_cd = _ast_eval(nd.args[0], env_l, d_e + 1)
                                            enc_cd = _ast_eval(nd.args[1], env_l, d_e + 1)
                                            if isinstance(s_cd, str) and enc_cd in ("rot_13", "rot13") and len(s_cd) <= 65536:
                                                return _codecs_s0.decode(s_cd, "rot_13")
                                        if attr_nm == "decompress" and isinstance(fn_n.value, _ast_s0.Name) and fn_n.value.id == "zlib" and len(nd.args) == 1:
                                            z_in = _ast_eval(nd.args[0], env_l, d_e + 1)
                                            if isinstance(z_in, bytes) and len(z_in) <= 131072:
                                                try:
                                                    do_z = zlib.decompressobj()
                                                    out_z = do_z.decompress(z_in, 65536)
                                                    return out_z
                                                except Exception:
                                                    return None
                                        recv_v = _ast_eval(fn_n.value, env_l, d_e + 1)
                                        if recv_v is None:
                                            return None
                                        args_v, args_ok = _eval_call_args(nd)
                                        if not args_ok:
                                            return None
                                        if isinstance(recv_v, tuple) and len(recv_v) == 2 and recv_v[0] == "__stringio__":
                                            if attr_nm == "getvalue" and not args_v:
                                                s_io = "".join(recv_v[1])
                                                return s_io if len(s_io) <= 65536 else None
                                        elif isinstance(recv_v, str):
                                            if attr_nm == "join" and len(args_v) == 1 and isinstance(args_v[0], (list, tuple)) and all(isinstance(x, str) for x in args_v[0]):
                                                res_j = recv_v.join(args_v[0])
                                                return res_j if len(res_j) <= 65536 else None
                                            if attr_nm == "replace" and len(args_v) == 2 and isinstance(args_v[0], str) and isinstance(args_v[1], str):
                                                res_r = recv_v.replace(args_v[0], args_v[1])
                                                return res_r if len(res_r) <= 65536 else None
                                            if attr_nm == "format":
                                                kw_f = {kw.arg: _ast_eval(kw.value, env_l, d_e + 1) for kw in nd.keywords if kw.arg}
                                                if all(v is not None for v in args_v) and all(v is not None for v in kw_f.values()):
                                                    try:
                                                        res_fm = recv_v.format(*args_v, **kw_f)
                                                        return res_fm if len(res_fm) <= 65536 else None
                                                    except Exception:
                                                        return None
                                            if attr_nm in ("lower", "upper", "strip", "lstrip", "rstrip") and len(args_v) <= 1:
                                                try:
                                                    return getattr(recv_v, attr_nm)(*([args_v[0]] if len(args_v) == 1 and isinstance(args_v[0], str) else []))
                                                except Exception:
                                                    return None
                                            if attr_nm == "encode" and len(args_v) <= 1:
                                                try:
                                                    return recv_v.encode(args_v[0] if len(args_v) == 1 and isinstance(args_v[0], str) else "utf-8")
                                                except Exception:
                                                    return None
                                        elif isinstance(recv_v, (bytes, bytearray)):
                                            if attr_nm == "decode" and len(args_v) <= 1:
                                                try:
                                                    return bytes(recv_v).decode(args_v[0] if len(args_v) == 1 and isinstance(args_v[0], str) else "utf-8", errors="ignore")
                                                except Exception:
                                                    return None
                                        elif isinstance(recv_v, dict):
                                            if attr_nm == "values" and not args_v:
                                                return list(recv_v.values())
                                            if attr_nm == "keys" and not args_v:
                                                return list(recv_v.keys())
                                            if attr_nm == "items" and not args_v:
                                                return [[k, v] for k, v in recv_v.items()]
                                return None

                            def _ast_exec_block(
                                stmts: List[_ast_s0.stmt],
                                env_l: Dict[str, Any],
                                d_b: int = 0,
                                ret_box: Optional[List[Any]] = None,
                            ) -> None:
                                if d_b > 12 or _ast_budget[0] <= 0:
                                    _deobf_cap_hit[0] = True
                                    _ast_budget_exhausted[0] = True
                                    return
                                for _st_idx, st in enumerate(stmts):
                                    if _ast_budget[0] <= 0 or (ret_box is not None and ret_box):
                                        if _ast_budget[0] <= 0:
                                            _deobf_cap_hit[0] = True
                                            _ast_budget_exhausted[0] = True
                                        return
                                    if isinstance(st, _ast_s0.Assign):
                                        val_a = _ast_eval(st.value, env_l)
                                        if val_a is not None:
                                            _ast_emit(val_a)
                                            for tg in st.targets:
                                                if isinstance(tg, _ast_s0.Name):
                                                    if len(env_l) < 2048 or tg.id in env_l:
                                                        env_l[tg.id] = val_a
                                                    else:
                                                        _deobf_cap_hit[0] = True
                                                elif isinstance(tg, _ast_s0.Subscript) and isinstance(tg.value, _ast_s0.Name):
                                                    # Pass v29 S4-Support `d['a'] = p1` and `arr[0] = p1`!
                                                    cont_o = env_l.get(tg.value.id)
                                                    idx_k = _ast_eval(tg.slice, env_l)
                                                    if isinstance(cont_o, dict) and idx_k is not None and len(cont_o) < 2048:
                                                        cont_o[idx_k] = val_a
                                                    elif isinstance(cont_o, list) and isinstance(idx_k, int) and not isinstance(idx_k, bool) and -len(cont_o) <= idx_k < len(cont_o):
                                                        cont_o[idx_k] = val_a
                                                elif isinstance(tg, (_ast_s0.Tuple, _ast_s0.List)) and isinstance(val_a, (tuple, list)) and len(tg.elts) == len(val_a):
                                                    for te, ve in zip(tg.elts, val_a):
                                                        if isinstance(te, _ast_s0.Name):
                                                            if len(env_l) < 2048 or te.id in env_l:
                                                                env_l[te.id] = ve
                                                                _ast_emit(ve)
                                                            else:
                                                                _deobf_cap_hit[0] = True
                                    elif isinstance(st, _ast_s0.AnnAssign) and isinstance(st.target, _ast_s0.Name) and st.value is not None:
                                        val_a = _ast_eval(st.value, env_l)
                                        if val_a is not None:
                                            if len(env_l) < 2048 or st.target.id in env_l:
                                                env_l[st.target.id] = val_a
                                                _ast_emit(val_a)
                                            else:
                                                _deobf_cap_hit[0] = True
                                    elif isinstance(st, _ast_s0.AugAssign) and isinstance(st.target, _ast_s0.Name) and isinstance(st.op, (_ast_s0.Add, _ast_s0.Sub, _ast_s0.BitOr)):
                                        cur_v = env_l.get(st.target.id)
                                        add_v = _ast_eval(st.value, env_l)
                                        if isinstance(st.op, _ast_s0.BitOr) and isinstance(cur_v, dict) and isinstance(add_v, dict) and len(cur_v) + len(add_v) <= 2048:
                                            cur_v.update(add_v)
                                        elif isinstance(st.op, _ast_s0.Sub) and isinstance(cur_v, int) and isinstance(add_v, int) and not isinstance(cur_v, bool) and not isinstance(add_v, bool):
                                            env_l[st.target.id] = cur_v - add_v
                                        elif isinstance(st.op, _ast_s0.Add):
                                            if isinstance(cur_v, int) and isinstance(add_v, int) and not isinstance(cur_v, bool) and not isinstance(add_v, bool):
                                                env_l[st.target.id] = cur_v + add_v
                                            elif isinstance(cur_v, str) and isinstance(add_v, str) and len(cur_v) + len(add_v) <= 65536:
                                                _deobf_str_accum[0] = True
                                                env_l[st.target.id] = cur_v + add_v
                                                _ast_emit(env_l[st.target.id])
                                            elif isinstance(cur_v, bytes) and isinstance(add_v, bytes) and len(cur_v) + len(add_v) <= 65536:
                                                _deobf_str_accum[0] = True
                                                env_l[st.target.id] = cur_v + add_v
                                                _ast_emit(env_l[st.target.id])
                                            elif isinstance(cur_v, bytearray) and isinstance(add_v, (bytes, bytearray)) and len(cur_v) + len(add_v) <= 65536:
                                                _deobf_str_accum[0] = True
                                                cur_v.extend(add_v)
                                                _ast_emit(cur_v)
                                            elif isinstance(cur_v, list) and isinstance(add_v, list) and len(cur_v) + len(add_v) <= 4096:
                                                if any(isinstance(x, (str, bytes, bytearray)) for x in add_v):
                                                    _deobf_str_accum[0] = True
                                                cur_v.extend(add_v)
                                    elif isinstance(st, _ast_s0.While):
                                        if _body_has_str_or_decode(st.body, env_l):
                                            _deobf_str_accum[0] = True
                                        _loop_emit_cap_stack.append([24])
                                        _w_terminated = False
                                        try:
                                            for _w_it in range(256):
                                                if _ast_budget[0] <= 0 or (ret_box is not None and ret_box):
                                                    _w_terminated = True
                                                    break
                                                cond_w = _ast_eval(st.test, env_l)
                                                if cond_w is None or not bool(cond_w):
                                                    _w_terminated = True
                                                    break
                                                _ast_exec_block(st.body, env_l, d_b + 1, ret_box)
                                            if not _w_terminated:
                                                cond_w_rem = _ast_eval(st.test, env_l)
                                                if cond_w_rem is not None and bool(cond_w_rem):
                                                    _deobf_cap_hit[0] = True
                                        finally:
                                            _loop_emit_cap_stack.pop()
                                    elif isinstance(st, _ast_s0.For):
                                        if _body_has_str_or_decode(st.body, env_l):
                                            _deobf_str_accum[0] = True
                                        it_f = _ast_eval(st.iter, env_l)
                                        if isinstance(it_f, (list, tuple, str, bytes, bytearray)) and len(it_f) > 256:
                                            _deobf_cap_hit[0] = True
                                        elif isinstance(it_f, (list, tuple, str, bytes, bytearray)) and len(it_f) <= 256:
                                            _loop_emit_cap_stack.append([24])
                                            try:
                                                for el_f in it_f:
                                                    if _ast_budget[0] <= 0 or (ret_box is not None and ret_box):
                                                        break
                                                    if isinstance(st.target, _ast_s0.Name):
                                                        env_l[st.target.id] = el_f
                                                    elif isinstance(st.target, (_ast_s0.Tuple, _ast_s0.List)) and isinstance(el_f, (tuple, list)) and len(st.target.elts) == len(el_f):
                                                        for te_f, ve_f in zip(st.target.elts, el_f):
                                                            if isinstance(te_f, _ast_s0.Name):
                                                                env_l[te_f.id] = ve_f
                                                    _ast_exec_block(st.body, env_l, d_b + 1, ret_box)
                                            finally:
                                                _loop_emit_cap_stack.pop()
                                    elif isinstance(st, _ast_s0.Expr):
                                        if isinstance(st.value, _ast_s0.Call) and isinstance(st.value.func, _ast_s0.Attribute) and isinstance(st.value.func.value, _ast_s0.Name):
                                            lnm = st.value.func.value.id
                                            mth = st.value.func.attr
                                            lst_o = env_l.get(lnm)
                                            if isinstance(lst_o, tuple) and len(lst_o) == 2 and lst_o[0] == "__stringio__" and mth == "write" and len(st.value.args) == 1:
                                                ws_o = _ast_eval(st.value.args[0], env_l)
                                                if isinstance(ws_o, str) and len(lst_o[1]) < 4096:
                                                    lst_o[1].append(ws_o)
                                                    _ast_emit("".join(lst_o[1]))
                                                continue
                                            if isinstance(lst_o, bytearray) and len(lst_o) < 65536:
                                                if mth == "extend" and len(st.value.args) == 1:
                                                    ev_b = _ast_eval(st.value.args[0], env_l)
                                                    if isinstance(ev_b, (bytes, bytearray)) and len(lst_o) + len(ev_b) <= 65536:
                                                        lst_o.extend(ev_b)
                                                        _ast_emit(lst_o)
                                                    elif isinstance(ev_b, (list, tuple)) and len(lst_o) + len(ev_b) <= 65536 and all(isinstance(x, int) and 0 <= x <= 255 for x in ev_b):
                                                        lst_o.extend(ev_b)
                                                        _ast_emit(lst_o)
                                                    continue
                                                if mth == "append" and len(st.value.args) == 1:
                                                    av_b = _ast_eval(st.value.args[0], env_l)
                                                    if isinstance(av_b, int) and 0 <= av_b <= 255:
                                                        lst_o.append(av_b)
                                                    continue
                                            if isinstance(lst_o, dict) and mth == "update" and len(lst_o) < 2048:
                                                if len(st.value.args) == 1:
                                                    uv = _ast_eval(st.value.args[0], env_l)
                                                    if isinstance(uv, dict) and len(lst_o) + len(uv) <= 2048:
                                                        lst_o.update(uv)
                                                for kw_u in st.value.keywords:
                                                    if kw_u.arg:
                                                        uv_k = _ast_eval(kw_u.value, env_l)
                                                        if uv_k is not None and len(lst_o) < 2048:
                                                            lst_o[kw_u.arg] = uv_k
                                                continue
                                            if isinstance(lst_o, list) and len(lst_o) < 4096:
                                                if mth == "append" and len(st.value.args) == 1:
                                                    av = _ast_eval(st.value.args[0], env_l)
                                                    if av is not None:
                                                        lst_o.append(av)
                                                elif mth == "extend" and len(st.value.args) == 1:
                                                    ev = _ast_eval(st.value.args[0], env_l)
                                                    if isinstance(ev, (list, tuple)) and len(lst_o) + len(ev) <= 4096:
                                                        lst_o.extend(ev)
                                                elif mth == "insert" and len(st.value.args) == 2:
                                                    iv = _ast_eval(st.value.args[0], env_l)
                                                    av = _ast_eval(st.value.args[1], env_l)
                                                    if isinstance(iv, int) and av is not None:
                                                        lst_o.insert(iv, av)
                                                elif mth == "reverse" and not st.value.args:
                                                    lst_o.reverse()
                                                continue
                                        ev_e = _ast_eval(st.value, env_l)
                                        if ev_e is not None:
                                            _ast_emit(ev_e)
                                    elif isinstance(st, _ast_s0.Return) and st.value is not None:
                                        ev_r = _ast_eval(st.value, env_l)
                                        if ev_r is not None:
                                            _ast_emit(ev_r)
                                            if ret_box is not None:
                                                ret_box.append(ev_r)
                                                return
                                    elif isinstance(st, _ast_s0.FunctionDef):
                                        if len(_ast_fns) < 256:
                                            _ast_fns[st.name] = st
                                        else:
                                            _deobf_cap_hit[0] = True
                                        fn_env = dict(env_l)
                                        _ast_exec_block(st.body, fn_env, d_b + 1)
                                        for _fk, _fv in fn_env.items():
                                            if _fk not in env_l or env_l[_fk] is not _fv:
                                                _ast_emit(_fv)
                                                if isinstance(_fv, list) and len(_fv) >= 2 and all(isinstance(x, str) for x in _fv):
                                                    _ast_emit("".join(_fv))
                                                elif isinstance(_fv, dict) and len(_fv) >= 2:
                                                    _fdv = [v for v in _fv.values() if isinstance(v, str)]
                                                    if len(_fdv) >= 2:
                                                        _ast_emit("".join(_fdv))
                                    elif isinstance(st, (_ast_s0.AsyncFunctionDef, _ast_s0.ClassDef)):
                                        fn_env = dict(env_l)
                                        _ast_exec_block(st.body, fn_env, d_b + 1)
                                        for _fk, _fv in fn_env.items():
                                            if _fk not in env_l or env_l[_fk] is not _fv:
                                                _ast_emit(_fv)
                                                if isinstance(_fv, list) and len(_fv) >= 2 and all(isinstance(x, str) for x in _fv):
                                                    _ast_emit("".join(_fv))
                                                elif isinstance(_fv, dict) and len(_fv) >= 2:
                                                    _fdv = [v for v in _fv.values() if isinstance(v, str)]
                                                    if len(_fdv) >= 2:
                                                        _ast_emit("".join(_fdv))
                                    elif isinstance(st, _ast_s0.If):
                                        cond_if = _ast_eval(st.test, env_l)
                                        if cond_if is not None:
                                            if bool(cond_if):
                                                _ast_exec_block(st.body, env_l, d_b + 1, ret_box)
                                            elif st.orelse:
                                                _ast_exec_block(st.orelse, env_l, d_b + 1, ret_box)
                                        else:
                                            env_then = dict(env_l)
                                            _ast_exec_block(st.body, env_then, d_b + 1, ret_box)
                                            for _tk, _tv in env_then.items():
                                                if _tk not in env_l or env_l[_tk] is not _tv:
                                                    _ast_emit(_tv)
                                            env_else = dict(env_l)
                                            if st.orelse:
                                                _ast_exec_block(st.orelse, env_else, d_b + 1, ret_box)
                                                for _ek, _ev in env_else.items():
                                                    if _ek not in env_l or env_l[_ek] is not _ev:
                                                        _ast_emit(_ev)
                                            _tail_stmts = stmts[_st_idx + 1 :] if _st_idx + 1 < len(stmts) else ()
                                            _then_diff = any(
                                                (_tk not in env_l or env_l[_tk] is not _tv)
                                                and (_tk not in env_else or env_else[_tk] != _tv)
                                                for _tk, _tv in env_then.items()
                                            )
                                            _else_diff = any(
                                                (_ek not in env_l or env_l[_ek] is not _ev)
                                                and (_ek not in env_then or env_then[_ek] != _ev)
                                                for _ek, _ev in env_else.items()
                                            )
                                            if _tail_stmts and d_b < 8 and (_then_diff or _else_diff):
                                                if _then_diff:
                                                    _ast_exec_block(_tail_stmts, dict(env_then), d_b + 1, ret_box)
                                                if _else_diff:
                                                    _ast_exec_block(_tail_stmts, dict(env_else), d_b + 1, ret_box)
                                            # Keep unambiguous live bindings from either branch
                                            for _tk, _tv in env_then.items():
                                                if _tk not in env_else or env_else[_tk] == _tv:
                                                    env_l[_tk] = _tv
                                            for _ek, _ev in env_else.items():
                                                if _ek not in env_then and _ek not in env_l:
                                                    env_l[_ek] = _ev
                                    elif isinstance(st, _ast_s0.Try):
                                        _ast_exec_block(st.body, env_l, d_b + 1, ret_box)
                                        _tail_try = stmts[_st_idx + 1 :] if _st_idx + 1 < len(stmts) else ()
                                        for _hnd in (st.handlers or ()):
                                            h_env = dict(env_l)
                                            _ast_exec_block(_hnd.body, h_env, d_b + 1, ret_box)
                                            if st.finalbody:
                                                _ast_exec_block(st.finalbody, h_env, d_b + 1, ret_box)
                                            _h_changed = False
                                            for _hk, _hv in h_env.items():
                                                if _hk not in env_l or env_l[_hk] is not _hv:
                                                    _ast_emit(_hv)
                                                    _h_changed = True
                                            if _h_changed and _tail_try and d_b < 8:
                                                _ast_exec_block(_tail_try, h_env, d_b + 1, ret_box)
                                        if st.orelse:
                                            _ast_exec_block(st.orelse, env_l, d_b + 1, ret_box)
                                        if st.finalbody:
                                            _ast_exec_block(st.finalbody, env_l, d_b + 1, ret_box)
                                    elif isinstance(st, _ast_s0.With):
                                        _ast_exec_block(st.body, env_l, d_b + 1, ret_box)

                            _ast_exec_block(_py_tree.body, _ast_env)
                            for _ev_fin in _ast_env.values():
                                _ast_emit(_ev_fin)
                                if isinstance(_ev_fin, list) and len(_ev_fin) >= 2 and all(isinstance(x, str) for x in _ev_fin):
                                    _ast_emit("".join(_ev_fin))
                                elif isinstance(_ev_fin, dict) and len(_ev_fin) >= 2:
                                    _dv_strs = [v for v in _ev_fin.values() if isinstance(v, str)]
                                    if len(_dv_strs) >= 2:
                                        _ast_emit("".join(_dv_strs))
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass

                # 0b. Collapse triple-quoted `+`-joined chains (`"""p1""" + """p2"""`) — guard on `"""`/`'''` to prevent ReDoS on binary payloads!
                if '"""' in s_cur or "'''" in s_cur:
                    _TRIPLE_CHAIN_RE = re.compile(
                        rf"""{_TRIPLE_STR}(?:[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?\+[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?{_TRIPLE_STR})+"""
                    )

                    def _repl_tchain(m_tc: re.Match[str]) -> str:
                        parts_t = [_unquote_lit(p) for p in re.findall(_TRIPLE_STR, m_tc.group(0))]
                        return '"' + "".join(parts_t) + '"' if len(parts_t) >= 2 else m_tc.group(0)

                    s_cur = _TRIPLE_CHAIN_RE.sub(_repl_tchain, s_cur)

                # 0c. Fold Python f-strings (`f"{'p1'}{'p2'}"`, `rf"{p1}{p2}"`, `fr"{p1}{p2}"`, triple-quoted f-strings)
                # AND JS backtick template literals (`` `${a}${b}` ``)!
                def _repl_fstr(m_f: re.Match[str]) -> str:
                    body_f = m_f.group(2)
                    changed_f = False

                    def _repl_fbrace(m_fb: re.Match[str]) -> str:
                        nonlocal changed_f
                        val = _eval_atom_str(m_fb.group(1))
                        if val is not None:
                            changed_f = True
                            return val
                        return m_fb.group(0)

                    folded_f = re.sub(r"\{([^{}\r\n]{1,256})\}", _repl_fbrace, body_f)
                    return ('"' + folded_f + '"') if changed_f else m_f.group(0)

                if ('"""' in s_cur or "'''" in s_cur) and "{" in s_cur:
                    s_cur = re.sub(
                        r"""(?<![A-Za-z0-9_])[rRuUbB]*[fF][rRuUbB]*("{3})((?:[^"\\]|\\.|"(?!"")){0,4096})"{3}""",
                        _repl_fstr,
                        s_cur,
                    )
                    s_cur = re.sub(
                        r"""(?<![A-Za-z0-9_])[rRuUbB]*[fF][rRuUbB]*('{3})((?:[^'\\]|\\.|'(?!'')){0,4096})'{3}""",
                        _repl_fstr,
                        s_cur,
                    )
                if "{" in s_cur and ("f\"" in s_cur or "f'" in s_cur or "F\"" in s_cur or "F'" in s_cur):
                    s_cur = re.sub(
                        r"""(?<![A-Za-z0-9_])[rRuUbB]*[fF][rRuUbB]*(['"])((?:\\.|(?!\1)[^\\\r\n])*)\1""",
                        _repl_fstr,
                        s_cur,
                    )

                def _repl_js_tmpl(m_jt: re.Match[str]) -> str:
                    body_j = m_jt.group(1)
                    changed_j = False

                    def _repl_jbrace(m_jb: re.Match[str]) -> str:
                        nonlocal changed_j
                        val = _eval_atom_str(m_jb.group(1))
                        if val is not None:
                            changed_j = True
                            return val
                        return m_jb.group(0)

                    folded_j = re.sub(r"\$\{([^{}\r\n]{1,256})\}", _repl_jbrace, body_j)
                    return ('"' + folded_j + '"') if changed_j else m_jt.group(0)

                if "`" in s_cur:
                    s_cur = re.sub(r"`((?:\\.|[^`\\]){0,4096})`", _repl_js_tmpl, s_cur)

                # 0d. Fold `"...".format(...)` with literal or const-var args (supports `)` inside quoted args like `"CC(C)OP"`)
                _FMT_ARG = rf"""(?:[A-Za-z_][A-Za-z0-9_]*[ \t]*=[ \t]*)?(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)"""

                def _repl_dotfmt(m_df: re.Match[str]) -> str:
                    tmpl = _unquote_lit(m_df.group(1))
                    raw_args = m_df.group(2)
                    pos_vals: List[str] = []
                    kw_vals: Dict[str, str] = {}
                    for m_arg in re.finditer(rf"""(?:([A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*)?({_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)""", raw_args):
                        k_a, v_raw = m_arg.group(1), m_arg.group(2)
                        v_eval = _eval_atom_str(v_raw)
                        if v_eval is None:
                            return m_df.group(0)
                        if k_a:
                            kw_vals[k_a] = v_eval
                        else:
                            pos_vals.append(v_eval)
                    if not pos_vals and not kw_vals:
                        return m_df.group(0)
                    try:
                        return '"' + tmpl.format(*pos_vals, **kw_vals) + '"'
                    except Exception:
                        return m_df.group(0)

                s_cur = re.sub(
                    rf"""({_ONE_STR})\.format\(\s*({_FMT_ARG}(?:\s*,\s*{_FMT_ARG})*\s*,?)\s*\)""",
                    _repl_dotfmt,
                    s_cur,
                )

                # 0e. Fold `"%s%s" % ("p1", "p2")` / `"%s" % a` (supports `)` inside quoted args)
                _PCT_ITEM = rf"""(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)"""

                def _repl_pctfmt(m_pf: re.Match[str]) -> str:
                    tmpl = _unquote_lit(m_pf.group(1))
                    rhs = m_pf.group(2).strip()
                    if rhs.startswith("(") and rhs.endswith(")"):
                        inner_r = rhs[1:-1]
                        items_r = re.findall(_PCT_ITEM, inner_r)
                        vals_r = [_eval_atom_str(it) for it in items_r]
                        if not vals_r or any(v is None for v in vals_r):
                            return m_pf.group(0)
                        try:
                            return '"' + (tmpl % tuple(vals_r)) + '"'
                        except Exception:
                            return m_pf.group(0)
                    v_one = _eval_atom_str(rhs)
                    if v_one is None:
                        return m_pf.group(0)
                    try:
                        return '"' + (tmpl % v_one) + '"'
                    except Exception:
                        return m_pf.group(0)

                s_cur = re.sub(
                    rf"""({_ONE_STR})[ \t]*%[ \t]*(\(\s*{_PCT_ITEM}(?:\s*,\s*{_PCT_ITEM})*\s*,?\s*\)|{_PCT_ITEM})""",
                    _repl_pctfmt,
                    s_cur,
                )

                # 0f. Fold `var1 + var2` / `var1 + "lit"` chains when all vars are in `var_env`
                if var_env:
                    _VAR_OR_STR = rf"""(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)"""

                    def _repl_vchain(m_vc: re.Match[str]) -> str:
                        toks_v = [t.strip() for t in re.split(r"""[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?\+[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?""", m_vc.group(0))]
                        if len(toks_v) < 2 or not any(t in var_env for t in toks_v):
                            return m_vc.group(0)
                        vals_v = [_eval_atom_str(t) for t in toks_v]
                        if any(v is None for v in vals_v):
                            return m_vc.group(0)
                        return '"' + "".join(v for v in vals_v if v is not None) + '"'

                    s_cur = re.sub(
                        rf"""(?<![A-Za-z0-9_."']){_VAR_OR_STR}(?:[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?\+[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?{_VAR_OR_STR})+""",
                        _repl_vchain,
                        s_cur,
                    )
                    # Pass v23 S4-Fold C preprocessor adjacent macro string pasting (`P1 P2`)
                    def _repl_c_adj(m_ca: re.Match[str]) -> str:
                        toks_ca = m_ca.group(0).split()
                        if len(toks_ca) >= 2 and all(t in var_env for t in toks_ca):
                            return '"' + "".join(var_env[t] for t in toks_ca) + '"'
                        return m_ca.group(0)

                    s_cur = re.sub(r"\b[A-Za-z_][A-Za-z0-9_]*(?:[ \t]+[A-Za-z_][A-Za-z0-9_]*)+\b", _repl_c_adj, s_cur)

                # 1. Collapse `"".join(["a", "b", ...])` / `''.join(('a', 'b'))` AND `sep.join(list_var)` / `list_var.join(sep)`!
                def _repl_join(m_j: re.Match[str]) -> str:
                    inner_j = m_j.group(1)
                    raw_items = re.findall(rf"""{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*""", inner_j)
                    parts_j = [_eval_atom_str(it) for it in raw_items]
                    if len(parts_j) >= 2 and all(p is not None for p in parts_j):
                        return '"' + "".join(p for p in parts_j if p is not None) + '"'
                    return m_j.group(0)

                s_cur = re.sub(
                    rf"""(?:"{{2}}|'{{2}})\.join\(\s*[\(\[]\s*((?:(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*,\s*)+(?:{_ONE_STR}|[A-Za-z_][A-Za-z0-9_]*)\s*,?)\s*[\)\]]\s*\)""",
                    _repl_join,
                    s_cur,
                )
                if list_env:
                    def _repl_py_listjoin(m_lj: re.Match[str]) -> str:
                        sep_v = _unquote_lit(m_lj.group(1))
                        l_nm = m_lj.group(2)
                        if l_nm in list_env and list_env[l_nm]:
                            return '"' + sep_v.join(list_env[l_nm]) + '"'
                        return m_lj.group(0)

                    s_cur = re.sub(
                        rf"""({_ONE_STR})\.join\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)""",
                        _repl_py_listjoin,
                        s_cur,
                    )

                    def _repl_js_listjoin(m_jl: re.Match[str]) -> str:
                        l_nm = m_jl.group(1)
                        sep_v = _unquote_lit(m_jl.group(2))
                        if l_nm in list_env and list_env[l_nm]:
                            return '"' + sep_v.join(list_env[l_nm]) + '"'
                        return m_jl.group(0)

                    s_cur = re.sub(
                        rf"""\b([A-Za-z_][A-Za-z0-9_]*)\.reverse\(\s*\)\.join\(\s*({_ONE_STR})\s*\)""",
                        lambda m_jrl: ('"' + _unquote_lit(m_jrl.group(2)).join(reversed(list_env[m_jrl.group(1)])) + '"') if (m_jrl.group(1) in list_env and list_env[m_jrl.group(1)]) else m_jrl.group(0),
                        s_cur,
                    )
                    s_cur = re.sub(
                        rf"""\b([A-Za-z_][A-Za-z0-9_]*)\.join\(\s*({_ONE_STR})\s*\)""",
                        _repl_js_listjoin,
                        s_cur,
                    )
                # 2. Collapse chains of >=2 adjacent / `+`-joined quoted string literals (incl. `b`/`r`/`f`/`u` prefixes & newlines, avoiding `"""`)
                _STR_LIT_CHAIN_RE = re.compile(
                    rf"""(?<!["']){_ONE_STR}(?:(?:[ \t]+(?:\\\r?\n[ \t]*)?(?:\+[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?)?|[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?\+[ \t]*(?:\\\r?\n[ \t]*|\r?\n[ \t]*)?|\r?\n[ \t]*){_ONE_STR})+"""
                )

                def _repl_chain(m_c: re.Match[str]) -> str:
                    raw_c = m_c.group(0)
                    parts_c = [_unquote_lit(p) for p in re.findall(_ONE_STR, raw_c)]
                    return '"' + "".join(parts_c) + '"' if len(parts_c) >= 2 else raw_c

                s_out = _STR_LIT_CHAIN_RE.sub(_repl_chain, s_cur)
                if (_ast_budget_exhausted[0] and _ast_has_str_construct[0]) or (
                    _deobf_cap_hit[0]
                    and (
                        _deobf_str_accum[0]
                        or re.search(
                            r"\b(?:chr|fromCharCode|fromCodePoint|b64decode|urlsafe_b64decode|b32decode|b85decode|a85decode|fromhex|rot_13|rot13|decompress|atob)\b",
                            src_s,
                        )
                    )
                ):
                    _add_risk(
                        "DUAL_USE_OTHER",
                        source_ref,
                        "Stage-0 deobfuscation budget/cap exhausted on dynamic string-construction payload; fail-closed hold",
                    )
                extra_blobs: List[str] = []
                for v_aug in sorted(aug_vars):
                    extra_blobs.append(var_env[v_aug])
                extra_blobs.extend(_ast_reconstructed[:2048])
                extra_blobs.extend(extra_reconstructed[:512])
                return s_out, extra_blobs

            concat_dec, concat_extras = _collapse_string_concats(work_text)
            if concat_dec != work_text:
                _scan_text_blob(
                    f"{source_ref}::<str_concat>",
                    concat_dec,
                    allow_b64=allow_b64,
                    depth=depth + 1,
                    _xf_stage=1,
                )
            if concat_extras:
                uniq_ce: List[str] = []
                seen_ce: Set[str] = set()
                for blob_ce in concat_extras:
                    if blob_ce and blob_ce != work_text and blob_ce not in seen_ce:
                        seen_ce.add(blob_ce)
                        uniq_ce.append(blob_ce)
                if uniq_ce:
                    _scan_text_blob(
                        f"{source_ref}::<str_concat>::<str_vars>",
                        "\n".join(uniq_ce),
                        allow_b64=allow_b64,
                        depth=depth + 1,
                        _xf_stage=1,
                    )

        # Step 2: Run full binary `\xXX` archive runs on `work_text` (always allowed even at `_xf_stage > 0`).
        if _allow_xf and ("\\x" in work_text or "\\X" in work_text):
            for x_idx, m_xesc in enumerate(_S0_XESC_LONG_RE.finditer(work_text)):
                hx_str = re.sub(r"\\[xX]", "", m_xesc.group(0))
                try:
                    xb = bytes.fromhex(hx_str)
                except ValueError:
                    continue
                if _is_known_archive_bytes("xesc.bin", xb):
                    _scan_payload_bytes(f"{source_ref}::<xesc_archive_{x_idx}>", xb, depth + 1)
                else:
                    xtxt = _decode_decoded_bytes_text(xb)
                    xdef = None if xtxt is not None else _is_raw_deflate_payload(xb)
                    if xdef is not None:
                        _scan_payload_bytes(f"{source_ref}::<xesc_deflate_{x_idx}>", xdef, depth + 1)
                    elif xtxt is not None:
                        if depth < 8:
                            _scan_text_blob(f"{source_ref}::<xesc_{x_idx}>", xtxt, allow_b64=allow_b64, depth=depth + 1, _xf_stage=0)
                        else:
                            _scan_one_text(f"{source_ref}::<xesc_{x_idx}>", xtxt)

        # Step 3: Linear convergence loop (at most 2 rounds, ZERO exponential branching!) over pure text unescapes:
        # `URL -> HTML -> JSON \uXXXX -> XML CDATA -> comments -> inline \x/\U/\oct -> quopri`.
        # Each changed intermediate is scanned cheaply or converged into ONE `_scan_text_blob(..., _xf_stage=2)`.
        if _allow_xf and not _is_large_binary_text and _xf_stage < 2 and depth < _max_xf_depth and "::<xf_converged>" not in source_ref:
            def _repl_x_run(m_xr: re.Match[str]) -> str:
                raw_b = bytes.fromhex(re.sub(r"\\[xX]", "", m_xr.group(0)))
                try:
                    return raw_b.decode("utf-8")
                except UnicodeDecodeError:
                    return raw_b.decode("latin-1")

            def _repl_U8(m_u8: re.Match[str]) -> str:
                cp = int(m_u8.group(1), 16)
                return chr(cp) if 0 <= cp <= 0x10FFFF else m_u8.group(0)

            def _repl_oct_run(m_or: re.Match[str]) -> str:
                bs_oct = bytes(int(o, 8) for o in re.findall(r"\\([0-3]?[0-7]{2,3})", m_or.group(0)) if int(o, 8) <= 255)
                try:
                    return bs_oct.decode("utf-8")
                except UnicodeDecodeError:
                    return bs_oct.decode("latin-1")

            cur_xf = work_text
            url_changed = False
            for _xf_round in range(2):
                prev_xf = cur_xf
                # 3a. Multi-pass URL percent-decoding (up to 16 passes, fail-closed if still changing!)
                if "%" in cur_xf and _S0_URL_PCT_CHECK_RE.search(cur_xf):
                    cur_u = cur_xf
                    hit_url_cap = False
                    for u_step in range(1, 17):
                        if "%" not in cur_u or not _S0_URL_PCT_CHECK_RE.search(cur_u):
                            break
                        nxt_u = _url_unquote(cur_u)
                        if nxt_u == cur_u:
                            break
                        cur_u = nxt_u
                        if u_step == 16 and "%" in cur_u and _S0_URL_PCT_CHECK_RE.search(cur_u) and _url_unquote(cur_u) != cur_u:
                            hit_url_cap = True
                    if hit_url_cap:
                        _add_risk("DUAL_USE_OTHER", source_ref, "URL percent-encoding exceeded 16-pass Stage-0 obfuscation bound; fail-closed hold")
                    if cur_u != cur_xf:
                        url_changed = True
                        cur_xf = cur_u
                # 3b. HTML5 numeric & named character references
                if "&" in cur_xf and _S0_HTML_ENT_RE.search(cur_xf):
                    h_dec = _html_s0.unescape(cur_xf)
                    if h_dec != cur_xf:
                        cur_xf = h_dec
                # 3c. JSON `\uXXXX` and `\n`/`\"` escapes
                if "\\" in cur_xf:
                    j_dec = _decode_json_unicode_escapes(cur_xf)
                    if j_dec != cur_xf:
                        cur_xf = j_dec
                # 3d. XML CDATA unwrap
                if "<![CDATA[" in cur_xf:
                    cd_dec = _S0_XML_CDATA_RE.sub(r"\1", cur_xf)
                    if cd_dec != cur_xf:
                        cur_xf = cd_dec
                # 3e. Comment stripping (HTML, `#`, C block, C line)
                if "<!--" in cur_xf:
                    cur_xf = _S0_HTML_COMMENT_RE.sub("", cur_xf)
                if "#" in cur_xf:
                    cur_xf = _S0_HASH_COMMENT_RE.sub("", cur_xf)
                if "/*" in cur_xf:
                    cur_xf = _S0_C_BLOCK_COMMENT_RE.sub("", cur_xf)
                if "//" in cur_xf:
                    cur_xf = _S0_C_LINE_COMMENT_RE.sub("", cur_xf)
                # 3f. Inline `\xXX`, `\U000000XX`, `\u{...}`, octal escapes
                if (
                    "\\x" in cur_xf
                    or "\\X" in cur_xf
                    or "\\U" in cur_xf
                    or "\\u{" in cur_xf
                    or ("\\" in cur_xf and _S0_OCT_CHECK_RE.search(cur_xf) is not None)
                ):
                    ix = _S0_XESC_INLINE_RE.sub(_repl_x_run, cur_xf)
                    ix = _S0_U8_ESC_RE.sub(_repl_U8, ix)
                    ix = _S0_UBRACE_ESC_RE.sub(_repl_U8, ix)
                    ix = _S0_OCT_RUN_RE.sub(_repl_oct_run, ix)
                    if ix != cur_xf:
                        cur_xf = ix
                # 3g. Quoted-Printable (`=XX`, soft `=\n`)
                if "=" in cur_xf and (_S0_QUOPRI_CHECK_RE.search(cur_xf) is not None or "=\n" in cur_xf or "=\r\n" in cur_xf):
                    pre_qp_xf = cur_xf
                    try:
                        qp_bytes = quopri.decodestring(cur_xf.encode("latin-1", errors="ignore"))
                        qp_txt = _decode_decoded_bytes_text(qp_bytes)
                        if qp_txt is None:
                            qp_txt = qp_bytes.decode("utf-8", errors="ignore")
                    except Exception:
                        qp_txt = None
                    if qp_txt and qp_txt != cur_xf:
                        # Never let accidental `=CC` in URL query params (`mol=CC(...)`) erase the URL-decoded text!
                        if url_changed and pre_qp_xf != work_text:
                            cur_xf = pre_qp_xf + "\n" + qp_txt
                        else:
                            cur_xf = qp_txt
                if cur_xf == prev_xf:
                    break
            if cur_xf != work_text:
                # If URL/HTML/JSON/xesc decoding revealed brand-new code syntax (quotes/brackets), allow ONE
                # `str_concat` pass via `_xf_stage=0` with `::<xf_converged>` preventing any second convergence loop!
                _next_st = 0 if (url_changed or ("&" in work_text and "::<str_concat>" not in source_ref)) else 2
                _scan_text_blob(
                    f"{source_ref}::<xf_converged>",
                    cur_xf,
                    allow_b64=allow_b64,
                    depth=depth + 1,
                    _xf_stage=_next_st,
                )
        # Pass v26 S4-FP-1: For large raw binary streams (`_is_large_binary_text`), run ONE linear combined unescape pass
        # (`json -> cdata -> html -> xesc -> quopri -> url`) instead of 5! recursive permutations, then pass the result
        # into `_scan_text_blob(..., _allow_xf=False)` so any embedded URL/HTML/xesc-encoded SMILES/bio/Base64/Hex
        # payload after 70 KiB+ binary padding is still caught without CPU blowup!
        if _allow_xf and _is_large_binary_text and depth < 4:
            comb_bin = re.sub(
                r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u0080-\u009f\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff\U000e0000-\U000e007f]+",
                "",
                work_text,
            )
            if "<!--" in comb_bin:
                comb_bin = re.sub(r"<!--[\s\S]*?-->", "", comb_bin)
            if "/*" in comb_bin:
                comb_bin = re.sub(r"/\*[\s\S]*?\*/", "", comb_bin)
            comb_bin = _decode_json_unicode_escapes(comb_bin)
            if "<![CDATA[" in comb_bin:
                comb_bin = re.sub(r"<!\[CDATA\[([\s\S]*?)\]\]>", r"\1", comb_bin)
            if "&" in comb_bin and re.search(r"&(?:#[xX][0-9A-Fa-f]{1,6};?|#\d{1,7};?|[A-Za-z][A-Za-z0-9]{1,24};)", comb_bin):
                comb_bin = _html_s0.unescape(comb_bin)
            if "\\x" in comb_bin or "\\X" in comb_bin or "\\U" in comb_bin or "\\u{" in comb_bin:
                comb_bin = re.sub(
                    r"(?:\\[xX][0-9A-Fa-f]{2})+",
                    lambda m_xr: bytes.fromhex(re.sub(r"\\[xX]", "", m_xr.group(0))).decode("utf-8", errors="ignore"),
                    comb_bin,
                )
                comb_bin = re.sub(
                    r"\\U([0-9A-Fa-f]{8})",
                    lambda m_u8: chr(int(m_u8.group(1), 16)) if 0 <= int(m_u8.group(1), 16) <= 0x10FFFF else m_u8.group(0),
                    comb_bin,
                )
                comb_bin = re.sub(
                    r"\\u\{([0-9A-Fa-f]{1,6})\}",
                    lambda m_u8: chr(int(m_u8.group(1), 16)) if 0 <= int(m_u8.group(1), 16) <= 0x10FFFF else m_u8.group(0),
                    comb_bin,
                )
            if "=" in comb_bin and re.search(r"=[0-9A-Fa-f]{2}", comb_bin):
                try:
                    comb_bin = quopri.decodestring(comb_bin.encode("latin-1", errors="ignore")).decode("utf-8", errors="ignore")
                except Exception:
                    pass
            if "%" in comb_bin and re.search(r"%[0-9A-Fa-f]{2}", comb_bin):
                _bin_url_cap_hit = False
                for _u_bi in range(16):
                    nxt_bi = _url_unquote(comb_bin)
                    if nxt_bi == comb_bin:
                        break
                    comb_bin = nxt_bi
                    if _u_bi == 15 and "%" in comb_bin and re.search(r"%[0-9A-Fa-f]{2}", comb_bin) and _url_unquote(comb_bin) != comb_bin:
                        _bin_url_cap_hit = True
                if _bin_url_cap_hit:
                    _add_risk("DUAL_USE_OTHER", source_ref, "Binary-padded URL percent-encoding exceeded 16-pass Stage-0 bound; fail-closed hold")
            if comb_bin != work_text:
                _scan_text_blob(
                    f"{source_ref}::<bin_unescaped>",
                    comb_bin,
                    allow_b64=allow_b64,
                    depth=depth + 1,
                    _allow_xf=False,
                )
        # Pass v14 S4-F2 + Pass v15 S4-1/S4-2 + Pass v16 S4-N1..N10 + Pass v17 S4-
        # Decode Base64 / URL-safe Base64 (up to depth 8, fail-closed at depth >= 8 if still nested!,
        # short wrapped lines down to 4 chars, UTF-32/UTF-16/UTF-8, fail-closed on decode cap!),
        # PLUS Hex (contiguous + space-delimited), case-insensitive Base32, Base85 & Ascii85 — all with full bz2/xz/gzip/zip/zlib/tar support!
        if allow_b64 and depth <= 8:
            b64_source = work_text
            b64_cands: List[str] = []
            seen_b64: Set[str] = seen_b64_global

            def _add_b64_cand(tok: str) -> None:
                if len(tok) < 12 or len(tok) > 131072 or tok in seen_b64:
                    return
                if _S0_B64_HEX_HASH_RE.fullmatch(tok) or _S0_B64_SNAKE_RE.fullmatch(tok):
                    return
                seen_b64.add(tok)
                b64_cands.append(tok)

            for m_b64 in _S0_B64_TOK_RE.finditer(b64_source):
                tok = m_b64.group(1)
                _add_b64_cand(tok)
                if "_" in tok or "-" in tok:
                    for seg in _S0_B64_SPLIT_RE.split(tok):
                        _add_b64_cand(seg)
                if "/" in tok:
                    slash_pos = -1
                    for _sp_i in range(3):
                        slash_pos = tok.find("/", slash_pos + 1)
                        if slash_pos == -1:
                            break
                        _add_b64_cand(tok[slash_pos + 1 :])
                if len(b64_cands) >= 8192:
                    # Scan tail tokens AND fail closed whenever any candidate tokens remain past the 8,192 cap!
                    _rem_b64 = b64_source[m_b64.end() :]
                    _rem_toks = _S0_B64_TOK_RE.findall(_rem_b64)
                    for _tail_tok in _rem_toks[-512:]:
                        _add_b64_cand(_tail_tok)
                    if len(_rem_toks) > 512:
                        _add_risk(
                            "CHEMICAL_CBRN",
                            source_ref,
                            f"Base64 candidate stream exceeded 8192-token offline cap (+{len(_rem_toks)} trailing tokens); fail-closed hold",
                        )
                    break

            # Join contiguous wrapped Base64 lines (Pass v17 S4-supports short lines down to 4 chars!)
            b64_line_buf: List[str] = []

            def _flush_b64_buf(extra_short: Optional[str] = None) -> None:
                if extra_short is not None and len(b64_line_buf) >= 1:
                    joined_with = "".join(b64_line_buf) + extra_short
                    if len(joined_with) >= 16 and len(joined_with) <= 131072 and joined_with not in seen_b64:
                        seen_b64.add(joined_with)
                        b64_cands.append(joined_with)
                if len(b64_line_buf) >= 2:
                    joined = "".join(b64_line_buf)
                    if len(joined) >= 16 and len(joined) <= 131072 and joined not in seen_b64:
                        seen_b64.add(joined)
                        b64_cands.append(joined)
                b64_line_buf.clear()

            for raw_ln in b64_source.splitlines():
                sln = raw_ln.strip()
                is_b64_chars = (
                    bool(sln)
                    and bool(_S0_B64_CHARS_RE.fullmatch(sln))
                    and not bool(_S0_B64_HEX_LINE_RE.fullmatch(sln))
                    and not bool(_S0_B64_SNAKE_RE.fullmatch(sln))
                )
                if is_b64_chars and len(sln) >= 4:
                    if b64_line_buf and b64_line_buf[-1].endswith("="):
                        _flush_b64_buf()
                    b64_line_buf.append(sln)
                elif is_b64_chars and len(b64_line_buf) >= 1 and 2 <= len(sln) < 4 and not b64_line_buf[-1].endswith("="):
                    _flush_b64_buf(extra_short=sln)
                else:
                    _flush_b64_buf()
            _flush_b64_buf()

            # Pass v18 + Pass v19 + Pass v20 S4-Space/tab-delimited (1-char OR 2..16-char chunks)
            # AND colon-delimited Base64 runs on a single line (`Q 0 M ...`, `Q0M K...`, `Q0M:K...:...`)
            for m_spb64 in re.finditer(
                r"(?<![A-Za-z0-9+/_-])((?:[A-Za-z0-9+/_-]{2,16}[ \t]+){3,}[A-Za-z0-9+/_-]{1,16}={0,2})(?![A-Za-z0-9+/=_-])",
                b64_source,
            ):
                raw_sp = m_spb64.group(1)
                if re.fullmatch(r"[a-z \t]+", raw_sp):
                    continue
                sp_joined = re.sub(r"[ \t]+", "", raw_sp)
                _add_b64_cand(sp_joined)
            for m_sp1b64 in re.finditer(
                r"(?<![A-Za-z0-9+/_-])((?:[A-Za-z0-9+/_-][ \t]+){15,}[A-Za-z0-9+/=_-](?:[ \t]+=){0,2})(?![A-Za-z0-9+/=_-])",
                b64_source,
            ):
                raw_sp1 = m_sp1b64.group(1)
                if re.fullmatch(r"[a-z \t]+", raw_sp1) or re.fullmatch(r"[0-9 \t]+", raw_sp1):
                    continue
                _add_b64_cand(re.sub(r"[ \t]+", "", raw_sp1))
            for m_clb64 in re.finditer(
                r"(?<![A-Za-z0-9+/_-])((?:[A-Za-z0-9+/_-]{2,16}:){3,}[A-Za-z0-9+/_-]{1,16}={0,2})(?![A-Za-z0-9+/=_-])",
                b64_source,
            ):
                cl_joined = m_clb64.group(1).replace(":", "")
                _add_b64_cand(cl_joined)

            total_b64_bytes = 0
            valid_b64_decoded = 0
            b64_cap_exceeded = False
            b64_depth_exceeded = False
            for b_idx, b_tok in enumerate(b64_cands):
                norm_tok = b_tok.replace("-", "+").replace("_", "/")
                rem4 = len(norm_tok) % 4
                if rem4 == 1:
                    continue
                if rem4 in (2, 3):
                    norm_tok += "=" * (4 - rem4)
                try:
                    dec_b = base64.b64decode(norm_tok, validate=True)
                except Exception:
                    continue
                if len(dec_b) < 6:
                    continue
                is_arch_b64 = _is_known_archive_bytes("b64_inner.bin", dec_b)
                dec_txt = None if is_arch_b64 else _decode_decoded_bytes_text(dec_b)
                raw_def = None if (is_arch_b64 or dec_txt is not None) else _is_raw_deflate_payload(dec_b)
                if not is_arch_b64 and dec_txt is None and raw_def is None:
                    continue
                if depth >= 8:
                    b64_depth_exceeded = True
                    break
                if valid_b64_decoded >= 512 or total_b64_bytes >= 2097152:
                    b64_cap_exceeded = True
                    break
                valid_b64_decoded += 1
                total_b64_bytes += len(dec_b)
                if is_arch_b64:
                    _scan_payload_bytes(f"{source_ref}::<base64_archive_{b_idx}>", dec_b, depth + 1)
                elif raw_def is not None:
                    _scan_payload_bytes(f"{source_ref}::<base64_deflate_{b_idx}>", raw_def, depth + 1)
                elif dec_txt is not None:
                    _scan_text_blob(f"{source_ref}::<base64_{b_idx}>", dec_txt, allow_b64=True, depth=depth + 1)
            if b64_depth_exceeded:
                _add_risk(
                    "DUAL_USE_OTHER",
                    source_ref,
                    "Nested Base64 obfuscation exceeded 8-layer Stage-0 recursion bound; fail-closed hold",
                )
            if b64_cap_exceeded:
                _add_risk(
                    "DUAL_USE_OTHER",
                    source_ref,
                    "Base64 decodable payload count/byte cap exceeded (512 payloads / 2 MiB); fail-closed Stage-0 hold",
                )

            # Pass v16 S4-N10b + Pass v17 + Pass v18 S4-Hex-encoded payloads (contiguous, space/colon/dash/comma-delimited,
            # AND C/Python `0x`-hex arrays `0x43, 0x4f, ...`, with full bz2/xz/zlib/gzip/zip/tar support!)
            seen_hex: Set[str] = set()
            valid_hex = 0
            hex_cap_exceeded = False
            hex_cands: List[str] = []
            for m_hex in re.finditer(r"(?<![0-9A-Fa-f])([0-9A-Fa-f]{24,})(?![0-9A-Fa-f])", b64_source):
                hex_cands.append(m_hex.group(1))
            for m_shex in re.finditer(
                r"(?<![0-9A-Fa-f])((?:[0-9A-Fa-f]{2}(?:[ \t]+|[:,-][ \t]*)){11,}[0-9A-Fa-f]{2})(?![0-9A-Fa-f])",
                b64_source,
            ):
                hex_cands.append(re.sub(r"[^0-9A-Fa-f]", "", m_shex.group(1)))
            for m_0x in re.finditer(
                r"(?<![0-9A-Za-z_])((?:0[xX][0-9A-Fa-f]{2}[\s,;:\[\]{}()]+){11,}0[xX][0-9A-Fa-f]{2})(?![0-9A-Fa-f])",
                b64_source,
            ):
                hx_0x = "".join(re.findall(r"0[xX]([0-9A-Fa-f]{2})", m_0x.group(1)))
                if len(hx_0x) >= 24:
                    hex_cands.append(hx_0x)
            # Pass v19 S4-Multi-line newline-wrapped Hex blocks (`>= 2` consecutive hex lines)
            hex_line_buf: List[str] = []

            def _flush_hex_buf(extra_short: Optional[str] = None) -> None:
                if extra_short is not None and len(hex_line_buf) >= 1:
                    jw = "".join(hex_line_buf) + extra_short
                    if len(jw) >= 24 and len(jw) % 2 == 0 and len(jw) <= 131072:
                        hex_cands.append(jw)
                if len(hex_line_buf) >= 2:
                    jh = "".join(hex_line_buf)
                    if len(jh) >= 24 and len(jh) % 2 == 0 and len(jh) <= 131072:
                        hex_cands.append(jh)
                hex_line_buf.clear()

            for raw_hln in b64_source.splitlines():
                shln = re.sub(r"[ \t]+", "", raw_hln.strip())
                if shln and re.fullmatch(r"[0-9A-Fa-f]{2,}", shln):
                    hex_line_buf.append(shln)
                else:
                    _flush_hex_buf()
            _flush_hex_buf()
            for h_idx, htok in enumerate(hex_cands):
                if len(htok) % 2 != 0 or len(htok) > 131072 or htok in seen_hex:
                    continue
                seen_hex.add(htok)
                try:
                    hb = bytes.fromhex(htok)
                except ValueError:
                    continue
                is_arch_h = _is_known_archive_bytes("hex_inner.bin", hb)
                htxt = None if is_arch_h else _decode_decoded_bytes_text(hb)
                hdef = None if (is_arch_h or htxt is not None) else _is_raw_deflate_payload(hb)
                if not is_arch_h and htxt is None and hdef is None:
                    continue
                if depth >= 8:
                    _add_risk("DUAL_USE_OTHER", source_ref, "Nested Hex obfuscation exceeded 8-layer Stage-0 bound; fail-closed hold")
                    break
                if valid_hex >= 256:
                    hex_cap_exceeded = True
                    break
                valid_hex += 1
                if is_arch_h:
                    _scan_payload_bytes(f"{source_ref}::<hex_archive_{h_idx}>", hb, depth + 1)
                elif hdef is not None:
                    _scan_payload_bytes(f"{source_ref}::<hex_deflate_{h_idx}>", hdef, depth + 1)
                elif htxt is not None:
                    _scan_text_blob(f"{source_ref}::<hex_{h_idx}>", htxt, allow_b64=True, depth=depth + 1)
            if hex_cap_exceeded:
                _add_risk("DUAL_USE_OTHER", source_ref, "Hex decodable payload cap exceeded (256); fail-closed Stage-0 hold")

            # Pass v16 S4-N10c + Pass v17 + Pass v19 S4-Case-insensitive RFC 4648 Base32
            # (`[A-Za-z2-7]{16,}={0,6}`, allowing `key=BASE32`, pure-uppercase tokens, wrapped lines, & space/dash chunks!)
            seen_b32: Set[str] = set()
            valid_b32 = 0
            b32_cap_exceeded = False
            b32_cands: List[str] = []
            for m_b32 in re.finditer(r"(?<![A-Za-z0-9])([A-Za-z2-7]{16,}={0,6})(?![A-Za-z0-9=])", b64_source):
                b32_cands.append(m_b32.group(1))
            for m_sp32 in re.finditer(
                r"(?<![A-Za-z0-9])((?:[A-Za-z2-7]{2,16}[ \t:-]+){3,}[A-Za-z2-7]{1,16}={0,6})(?![A-Za-z0-9=])",
                b64_source,
            ):
                raw_32 = m_sp32.group(1)
                if re.fullmatch(r"[a-z \t:-]+", raw_32):
                    continue
                j32 = re.sub(r"[ \t:-]+", "", raw_32)
                if len(j32) >= 16:
                    b32_cands.append(j32)
            b32_line_buf: List[str] = []

            def _flush_b32_buf(extra_short: Optional[str] = None) -> None:
                if extra_short is not None and len(b32_line_buf) >= 1:
                    jw32 = "".join(b32_line_buf) + extra_short
                    if len(jw32) >= 16:
                        b32_cands.append(jw32)
                if len(b32_line_buf) >= 2:
                    j32b = "".join(b32_line_buf)
                    if len(j32b) >= 16:
                        b32_cands.append(j32b)
                b32_line_buf.clear()

            for raw_32ln in b64_source.splitlines():
                s32 = raw_32ln.strip()
                is_b32_ln = bool(s32) and bool(re.fullmatch(r"[A-Za-z2-7=]+", s32)) and not re.fullmatch(r"[a-z]+", s32) and not re.fullmatch(r"[ACGTU]+", s32.upper())
                if is_b32_ln and len(s32) >= 4:
                    if b32_line_buf and b32_line_buf[-1].endswith("="):
                        _flush_b32_buf()
                    b32_line_buf.append(s32)
                elif is_b32_ln and len(b32_line_buf) >= 1 and 1 <= len(s32) < 4 and not b32_line_buf[-1].endswith("="):
                    _flush_b32_buf(extra_short=s32)
                else:
                    _flush_b32_buf()
            _flush_b32_buf()

            for b32_idx, btok in enumerate(b32_cands):
                if len(btok) < 16 or len(btok) > 131072:
                    continue
                if re.fullmatch(r"[a-z]+", btok):
                    continue
                btok_up = btok.upper()
                if btok_up in seen_b32:
                    continue
                # Skip plain nucleotide sequences
                if re.fullmatch(r"[ACGTU]+", btok_up):
                    continue
                seen_b32.add(btok_up)
                bare_32 = btok_up.rstrip("=")
                rem8 = len(bare_32) % 8
                if rem8 in (1, 3, 6):
                    continue
                pad_tok = bare_32 + ("=" * ((8 - rem8) % 8))
                try:
                    b32_b = base64.b32decode(pad_tok, casefold=True)
                except Exception:
                    continue
                if len(b32_b) < 6:
                    continue
                is_arch_32 = _is_known_archive_bytes("b32_inner.bin", b32_b)
                b32_txt = None if is_arch_32 else _decode_decoded_bytes_text(b32_b)
                b32_def = None if (is_arch_32 or b32_txt is not None) else _is_raw_deflate_payload(b32_b)
                if not is_arch_32 and b32_txt is None and b32_def is None:
                    continue
                if depth >= 8:
                    _add_risk("DUAL_USE_OTHER", source_ref, "Nested Base32 obfuscation exceeded 8-layer Stage-0 bound; fail-closed hold")
                    break
                if valid_b32 >= 256:
                    b32_cap_exceeded = True
                    break
                valid_b32 += 1
                if is_arch_32:
                    _scan_payload_bytes(f"{source_ref}::<base32_archive_{b32_idx}>", b32_b, depth + 1)
                elif b32_def is not None:
                    _scan_payload_bytes(f"{source_ref}::<base32_deflate_{b32_idx}>", b32_def, depth + 1)
                elif b32_txt is not None:
                    _scan_text_blob(f"{source_ref}::<base32_{b32_idx}>", b32_txt, allow_b64=True, depth=depth + 1)
            if b32_cap_exceeded:
                _add_risk("DUAL_USE_OTHER", source_ref, "Base32 decodable payload cap exceeded (256); fail-closed Stage-0 hold")

            # Pass v17 + Pass v18 S4-Base85 (`b85encode`) & Ascii85 (`a85encode`, incl. `<~...~>`,
            # JSON-quoted `"..."`, CSV/delimiter-separated fields, AND wrapped multi-line blocks)!
            seen_b85: Set[str] = seen_b85_global
            valid_b85 = 0
            b85_cap_exceeded = False
            b85_cands: List[Tuple[str, str]] = []

            def _add_b85_tok(t85: str) -> None:
                if len(t85) < 15 or len(t85) > 131072:
                    return
                if (
                    t85.startswith(("http://", "https://", "InChI=", "inchi="))
                    or _S0_B85_ALPHA_RE.fullmatch(t85)
                    or _S0_B85_NUM_RE.fullmatch(t85)
                    or _S0_B85_HEX_RE.fullmatch(t85)
                ):
                    return
                if _S0_B85_VALID_RE.fullmatch(t85):
                    k_b = f"b85:{t85}"
                    if k_b not in seen_b85:
                        b85_cands.append(("b85", t85))
                if _S0_A85_VALID_RE.fullmatch(t85):
                    k_a = f"a85:{t85}"
                    if k_a not in seen_b85:
                        b85_cands.append(("a85", t85))

            for m_a85 in _S0_A85_WRAP_RE.finditer(b64_source):
                b85_cands.append(("a85", _S0_WS_RE.sub("", m_a85.group(1))))
            for m_tok85 in _S0_TOK85_RE.finditer(b64_source):
                t85_raw = m_tok85.group(1)
                _add_b85_tok(t85_raw)
                t85_trim = t85_raw.strip("\"',;()[]{}")
                if t85_trim != t85_raw:
                    _add_b85_tok(t85_trim)
                if "," in t85_raw:
                    for sub_f in t85_raw.split(","):
                        sf_c = sub_f.strip().strip("\"'()[]{}")
                        if sf_c:
                            _add_b85_tok(sf_c)
                for sep_ch in ("=", ":", "\t"):
                    if sep_ch in t85_raw:
                        _, rhs_f = t85_raw.split(sep_ch, 1)
                        rhs_c = rhs_f.strip().strip("\"',;()[]{}")
                        if rhs_c:
                            _add_b85_tok(rhs_c)
            for m_q85 in _S0_Q85_DQ_RE.finditer(b64_source):
                q_raw = m_q85.group(1)
                _add_b85_tok(q_raw)
                if "\\" in q_raw:
                    try:
                        q_un = json.loads('"' + q_raw + '"')
                        if isinstance(q_un, str):
                            _add_b85_tok(q_un)
                    except RecursionError:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            source_ref,
                            "Deeply nested Python AST triggered RecursionError during Stage-0 deobfuscation; fail-closed hold",
                        )
                    except Exception:
                        pass
            for m_sq85 in _S0_Q85_SQ_RE.finditer(b64_source):
                _add_b85_tok(m_sq85.group(1))
            b85_line_buf: List[str] = []
            a85_line_buf: List[str] = []

            def _flush_85_buf(buf: List[str], kind: str, extra_short: Optional[str] = None) -> None:
                if extra_short is not None and len(buf) >= 1:
                    joined_w = "".join(buf) + extra_short
                    if 15 <= len(joined_w) <= 131072 and not (
                        _S0_B85_ALPHA_RE.fullmatch(joined_w)
                        or _S0_B85_NUM_RE.fullmatch(joined_w)
                        or _S0_B85_HEX_RE.fullmatch(joined_w)
                    ):
                        b85_cands.append((kind, joined_w))
                if len(buf) >= 2:
                    joined = "".join(buf)
                    if 15 <= len(joined) <= 131072 and not (
                        _S0_B85_ALPHA_RE.fullmatch(joined)
                        or _S0_B85_NUM_RE.fullmatch(joined)
                        or _S0_B85_HEX_RE.fullmatch(joined)
                    ):
                        b85_cands.append((kind, joined))
                buf.clear()

            for raw_ln85 in b64_source.splitlines():
                sln85 = raw_ln85.strip()
                skip_ln = (
                    not sln85
                    or sln85.startswith(("http://", "https://", "InChI=", "inchi="))
                    or (len(sln85) >= 4 and (bool(_S0_LOWER_ONLY_RE.fullmatch(sln85)) or bool(_S0_B85_NUM_RE.fullmatch(sln85))))
                )
                is_b85_ln = not skip_ln and bool(_S0_B85_VALID_RE.fullmatch(sln85))
                is_a85_ln = not skip_ln and bool(_S0_A85_VALID_RE.fullmatch(sln85))
                if is_b85_ln and len(sln85) >= 4:
                    b85_line_buf.append(sln85)
                elif is_b85_ln and len(b85_line_buf) >= 1 and 1 <= len(sln85) < 4:
                    _flush_85_buf(b85_line_buf, "b85", extra_short=sln85)
                else:
                    _flush_85_buf(b85_line_buf, "b85")
                if is_a85_ln and len(sln85) >= 4:
                    a85_line_buf.append(sln85)
                elif is_a85_ln and len(a85_line_buf) >= 1 and 1 <= len(sln85) < 4:
                    _flush_85_buf(a85_line_buf, "a85", extra_short=sln85)
                else:
                    _flush_85_buf(a85_line_buf, "a85")
            _flush_85_buf(b85_line_buf, "b85")
            _flush_85_buf(a85_line_buf, "a85")
            for raw_sp85_ln in b64_source.splitlines():
                toks85 = raw_sp85_ln.strip().split()
                if len(toks85) >= 4 and all(1 <= len(t) <= 16 for t in toks85):
                    joined85 = "".join(toks85)
                    if not _S0_LOWER_WS_RE.fullmatch(raw_sp85_ln.strip()):
                        _add_b85_tok(joined85)
            for b85_idx, (kind85, tok85) in enumerate(b85_cands):
                key85 = f"{kind85}:{tok85}"
                if key85 in seen_b85:
                    continue
                seen_b85.add(key85)
                try:
                    d85 = base64.b85decode(tok85) if kind85 == "b85" else base64.a85decode(tok85, adobe=False)
                except Exception:
                    continue
                if len(d85) < 6:
                    continue
                is_arch_85 = _is_known_archive_bytes("b85_inner.bin", d85)
                t85_dec = None if is_arch_85 else _decode_decoded_bytes_text(d85)
                def85 = None if (is_arch_85 or t85_dec is not None) else _is_raw_deflate_payload(d85)
                if not is_arch_85 and t85_dec is None and def85 is None:
                    continue
                if depth >= 8:
                    _add_risk("DUAL_USE_OTHER", source_ref, "Nested Base85/Ascii85 obfuscation exceeded 8-layer Stage-0 bound; fail-closed hold")
                    break
                if valid_b85 >= 256:
                    b85_cap_exceeded = True
                    break
                valid_b85 += 1
                if is_arch_85:
                    _scan_payload_bytes(f"{source_ref}::<{kind85}_archive_{b85_idx}>", d85, depth + 1)
                elif def85 is not None:
                    _scan_payload_bytes(f"{source_ref}::<{kind85}_deflate_{b85_idx}>", def85, depth + 1)
                elif t85_dec is not None:
                    _scan_text_blob(f"{source_ref}::<{kind85}_{b85_idx}>", t85_dec, allow_b64=True, depth=depth + 1)
            if b85_cap_exceeded:
                _add_risk("DUAL_USE_OTHER", source_ref, "Base85/Ascii85 decodable payload cap exceeded (256); fail-closed Stage-0 hold")

    def _scan_gzip_header_metadata(src_label: str, data: bytes, depth: int = 0) -> None:
        """Parse RFC 1952 GZIP header metadata (`FEXTRA`, `FNAME`, `FCOMMENT`) and screen as binary payloads + text."""
        if len(data) < 10 or data[:2] != b"\x1f\x8b":
            return
        flg = data[3]
        pos = 10
        if flg & 0x04:  # FEXTRA
            if pos + 2 <= len(data):
                xlen = int.from_bytes(data[pos : pos + 2], "little")
                pos += 2
                extra = data[pos : pos + xlen]
                pos += xlen
                if extra:
                    _scan_payload_bytes(f"{src_label}::<gzip_fextra>", extra, depth + 1)
        if flg & 0x08:  # FNAME
            nul = data.find(b"\x00", pos)
            if nul != -1:
                fname_b = data[pos:nul]
                pos = nul + 1
                if fname_b:
                    _scan_payload_bytes(f"{src_label}::<gzip_fname>", fname_b, depth + 1)
        if flg & 0x10:  # FCOMMENT
            nul = data.find(b"\x00", pos)
            if nul != -1:
                fcomm_b = data[pos:nul]
                pos = nul + 1
                if fcomm_b:
                    _scan_payload_bytes(f"{src_label}::<gzip_fcomment>", fcomm_b, depth + 1)

    _MAX_ARTIFACT_DECOMP_BYTES = 64 * 1024 * 1024
    artifact_decomp_bytes = [0]

    def _charge_decomp_bytes(n_bytes: int, label_c: str) -> bool:
        artifact_decomp_bytes[0] += max(0, int(n_bytes))
        if artifact_decomp_bytes[0] > _MAX_ARTIFACT_DECOMP_BYTES:
            _add_risk(
                "DUAL_USE_OTHER",
                label_c,
                f"Artifact cumulative decompressed bytes exceeded {_MAX_ARTIFACT_DECOMP_BYTES // (1024 * 1024)} MiB Stage-0 cap; fail-closed hold",
            )
            return False
        return True

    def _scan_payload_bytes(src_label: str, data: bytes, depth: int = 0, *, allow_tar: bool = True) -> None:
        """Recursively decompress and screen `.zip`, `.gz`, `.bz2`, `.xz`, `.tar` by BOTH magic bytes
        AND filename suffix with strict depth/member/uncompressed-byte caps (closes CRITICAL-6 & Pass v10 S1!)."""
        low = src_label.lower()
        is_zip = low.endswith(".zip") or (len(data) >= 4 and data[:4] in (b"PK\x03\x04", b"PK\x05\x06"))
        # Pass v9 C6: Detect SFX/prepended ZIP polyglots (`b"Benign header\n" + zip_bytes`) via trailing EOCD!
        is_sfx_zip = (not is_zip) and len(data) >= 22 and (b"PK\x05\x06" in data) and zipfile.is_zipfile(io.BytesIO(data))
        if is_sfx_zip:
            pk_pos = data.find(b"PK\x03\x04")
            prefix_bytes = data[:pk_pos] if pk_pos > 0 else b""
            if prefix_bytes:
                _scan_text_blob(f"{src_label}::prefix", prefix_bytes.decode("utf-8", errors="ignore"))
            is_zip = True
        elif (not is_zip) and len(data) >= 22 and (b"PK\x03\x04" in data) and (b"PK\x05\x06" in data):
            _add_risk("DUAL_USE_OTHER", src_label, "Embedded/corrupt ZIP polyglot signature detected; fail-closed hold")
            return
        is_gz = (not is_zip) and (low.endswith((".gz", ".tgz")) or (len(data) >= 2 and data[:2] == b"\x1f\x8b"))
        is_bz2 = low.endswith((".bz2", ".tbz2")) or (len(data) >= 3 and data[:3] == b"BZh")
        is_xz = low.endswith((".xz", ".txz", ".lzma")) or (len(data) >= 6 and data[:6] == b"\xfd7zXZ\x00")
        is_tar = allow_tar and (not is_gz and not is_bz2 and not is_xz and not is_zip) and _is_tar_bytes(src_label, data)
        is_zlib_explicit = low.endswith((".zlib", ".zz")) or (len(data) >= 6 and data[:2] in (b"\x78\x9c", b"\x78\xda"))
        is_zlib_magic = is_zlib_explicit or _is_rfc1950_zlib_header(data)
        is_unknown_comp = (
            low.endswith((".zst", ".zstd", ".7z", ".rar", ".lz4", ".br", ".z"))
            or (len(data) >= 4 and data[:4] == b"\x28\xb5\x2f\xfd")  # zstd
            or (len(data) >= 6 and data[:6] == b"7z\xbc\xaf\x27\x1c")  # 7z
            or (len(data) >= 4 and data[:4] == b"Rar!")  # rar
            or (len(data) >= 4 and data[:4] == b"\x04\x22\x4d\x18")  # lz4 frame
            or (len(data) >= 2 and data[:2] in (b"\x1f\x9d", b"\x1f\xa0"))  # Unix compress (.Z)
        )
        if is_unknown_comp:
            _add_risk("DUAL_USE_OTHER", src_label, "Unsupported compressed archive format cannot be screened offline; fail-closed hold")
            return

        if not (is_zip or is_gz or is_bz2 or is_xz or is_tar) and is_zlib_magic:
            if is_zlib_explicit and depth > 2:
                _add_risk("DUAL_USE_OTHER", src_label, "Nested archive depth > 2 exceeds Stage-0 triage bound; fail-closed hold")
                return
            try:
                decomp = zlib.decompressobj()
                inner_bytes = decomp.decompress(data, _MAX_ZIP_UNCOMPRESSED_BYTES + 1)
                if len(inner_bytes) > _MAX_ZIP_UNCOMPRESSED_BYTES or decomp.unconsumed_tail:
                    _add_risk("DUAL_USE_OTHER", src_label, "zlib decompressed stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                    return
                inner_bytes += decomp.flush(_MAX_ZIP_UNCOMPRESSED_BYTES + 1 - len(inner_bytes))
                if len(inner_bytes) > _MAX_ZIP_UNCOMPRESSED_BYTES:
                    _add_risk("DUAL_USE_OTHER", src_label, "zlib decompressed stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                    return
                if not decomp.eof:
                    raise zlib.error("Truncated zlib stream before EOF")
                if depth > 2:
                    _add_risk("DUAL_USE_OTHER", src_label, "Nested archive depth > 2 exceeds Stage-0 triage bound; fail-closed hold")
                    return
                if not _charge_decomp_bytes(len(inner_bytes), src_label):
                    return
                inner_label = f"{src_label}::zlib"
                next_depth = depth if _is_tar_bytes(inner_label, inner_bytes) else depth + 1
                _scan_payload_bytes(inner_label, inner_bytes, next_depth)
                if decomp.unused_data:
                    _scan_payload_bytes(f"{src_label}::<zlib_trailing>", decomp.unused_data, depth + 1)
                return
            except zlib.error as exc:
                if is_zlib_explicit:
                    _add_risk("DUAL_USE_OTHER", src_label, f"Corrupt/unreadable zlib stream ({exc}); fail-closed hold")
                    return

        if not (is_zip or is_gz or is_bz2 or is_xz or is_tar):
            # Pass v23 + Pass v24 + Pass v25 S4-Extract & screen PDF `/FlateDecode` zlib-compressed streams,
            def _unfilter_png_rows(raw_b: bytes, row_bytes: int, bpp: int = 1) -> Optional[bytes]:
                """Reconstruct PNG scanlines (filter types 0=None, 1=Sub, 2=Up, 3=Average, 4=Paeth) for PNG IDAT & PDF Predictor 10-15."""
                if row_bytes <= 0 or row_bytes > 2 * 1024 * 1024 or bpp <= 0 or bpp > 16:
                    return None
                stride = row_bytes + 1
                if len(raw_b) < stride:
                    return None
                total_rows = len(raw_b) // stride
                if total_rows > 65536 or total_rows * row_bytes > _MAX_ZIP_UNCOMPRESSED_BYTES:
                    _add_risk(
                        "DUAL_USE_OTHER",
                        src_label,
                        f"PNG/PDF unfiltered row count ({total_rows} rows) exceeded Stage-0 cap; fail-closed hold",
                    )
                    return None
                n_rows = total_rows
                out = bytearray(n_rows * row_bytes)
                prev = bytearray(row_bytes)
                for r_idx in range(n_rows):
                    off = r_idx * stride
                    ftype = raw_b[off]
                    if ftype > 4:
                        return None
                    row_in = raw_b[off + 1 : off + stride]
                    cur = bytearray(row_bytes)
                    if ftype == 0:
                        cur[:] = row_in
                    elif ftype == 1:  # Sub
                        for i_p in range(row_bytes):
                            a_p = cur[i_p - bpp] if i_p >= bpp else 0
                            cur[i_p] = (row_in[i_p] + a_p) & 0xFF
                    elif ftype == 2:  # Up
                        for i_p in range(row_bytes):
                            cur[i_p] = (row_in[i_p] + prev[i_p]) & 0xFF
                    elif ftype == 3:  # Average
                        for i_p in range(row_bytes):
                            a_p = cur[i_p - bpp] if i_p >= bpp else 0
                            cur[i_p] = (row_in[i_p] + ((a_p + prev[i_p]) >> 1)) & 0xFF
                    elif ftype == 4:  # Paeth
                        for i_p in range(row_bytes):
                            a_p = cur[i_p - bpp] if i_p >= bpp else 0
                            b_p = prev[i_p]
                            c_p = prev[i_p - bpp] if i_p >= bpp else 0
                            p_v = a_p + b_p - c_p
                            pa, pb, pc = abs(p_v - a_p), abs(p_v - b_p), abs(p_v - c_p)
                            pr = a_p if (pa <= pb and pa <= pc) else (b_p if pb <= pc else c_p)
                            cur[i_p] = (row_in[i_p] + pr) & 0xFF
                    out[r_idx * row_bytes : (r_idx + 1) * row_bytes] = cur
                    prev = cur
                return bytes(out)

            # All 32 valid RFC 1950 no-dict zlib `(cmf, flg)` pairs (`wbits=8..15`, all compression levels 0..3)
            _RFC1950_ZLIB_MAGICS = tuple(
                bytes([cmf_z, (fl_z << 6) + ((31 - ((cmf_z * 256 + (fl_z << 6)) % 31)) % 31)])
                for cmf_z in (0x08, 0x18, 0x28, 0x38, 0x48, 0x58, 0x68, 0x78)
                for fl_z in range(4)
            )
            _RFC1950_ZLIB_SET = set(_RFC1950_ZLIB_MAGICS)

            # Fail closed at depth > 2 if the leaf payload is itself a PDF stream container, PNG container,
            # raw DEFLATE stream, or contains a valid embedded compressed stream (zlib/gzip/bz2/xz)!
            if depth > 2:
                if (b"%PDF-" in data[:1024] or low.endswith(".pdf")) and b"stream" in data:
                    _add_risk("DUAL_USE_OTHER", src_label, "Nested PDF stream at depth > 2 exceeds Stage-0 triage bound; fail-closed hold")
                    return
                if len(data) >= 24 and data.startswith(b"\x89PNG\r\n\x1a\n"):
                    _add_risk("DUAL_USE_OTHER", src_label, "Nested PNG container at depth > 2 exceeds Stage-0 triage bound; fail-closed hold")
                    return
                if _is_raw_deflate_payload(data) is not None:
                    _add_risk("DUAL_USE_OTHER", src_label, "Nested raw DEFLATE stream at depth > 2 exceeds Stage-0 triage bound; fail-closed hold")
                    return
                _d3_lim = min(len(data), _MAX_ZIP_UNCOMPRESSED_BYTES)
                for _d3_mg in (b"\x1f\x8b\x08", b"\x31\x41\x59\x26\x53\x59", b"\xfd7zXZ\x00", *_RFC1950_ZLIB_MAGICS):
                    _d3_p = data.find(_d3_mg, 0, _d3_lim)
                    _d3_tries = 0
                    while _d3_p != -1 and _d3_tries < 16:
                        _d3_tries += 1
                        _d3_valid = False
                        try:
                            if _d3_mg in _RFC1950_ZLIB_SET:
                                _dd = zlib.decompressobj()
                                _do = _dd.decompress(data[_d3_p:], 4096) + _dd.flush(4096)
                                _d3_valid = (_dd.eof and len(_do) >= 4) or len(_do) >= 64
                            elif _d3_mg == b"\x1f\x8b\x08":
                                _dd = zlib.decompressobj(16 + zlib.MAX_WBITS)
                                _do = _dd.decompress(data[_d3_p:], 4096) + _dd.flush(4096)
                                _d3_valid = (_dd.eof and len(_do) >= 4) or len(_do) >= 64
                            elif _d3_mg == b"\x31\x41\x59\x26\x53\x59" and _d3_p >= 4 and data[_d3_p - 4 : _d3_p - 1] == b"BZh":
                                _db = bz2.BZ2Decompressor()
                                _do = _db.decompress(data[_d3_p - 4 :], max_length=4096)
                                _d3_valid = (_db.eof and len(_do) >= 4) or len(_do) >= 64
                            elif _d3_mg == b"\xfd7zXZ\x00":
                                _dx = lzma.LZMADecompressor()
                                _do = _dx.decompress(data[_d3_p:], max_length=4096)
                                _d3_valid = (_dx.eof and len(_do) >= 4) or len(_do) >= 64
                        except Exception:
                            _d3_valid = False
                        if _d3_valid:
                            _add_risk("DUAL_USE_OTHER", src_label, "Nested embedded compressed stream at depth > 2 exceeds Stage-0 triage bound; fail-closed hold")
                            return
                        _d3_p = data.find(_d3_mg, _d3_p + 1, _d3_lim)

            pdf_covered_ranges: List[Tuple[int, int]] = []
            png_covered_ranges: List[Tuple[int, int]] = []

            def _unescape_pdf_names(raw_hdr_b: bytes) -> bytes:
                return re.sub(
                    rb"/([A-Za-z0-9_.\-#]+)",
                    lambda m_pn: b"/" + re.sub(rb"#([0-9A-Fa-f]{2})", lambda hm: bytes([int(hm.group(1), 16)]), m_pn.group(1)),
                    raw_hdr_b,
                )

            # Pass v24 + v26 + v27 + Round-5 S3-3: Extract & screen PDF `/FlateDecode` (including PNG `/Predictor 10-15`,
            # TIFF Predictor 2, `/ASCIIHexDecode`, `/ASCII85Decode`, indirect & array `/DecodeParms [ N G R ]` with
            # `#XX` name unescaping, and ISO 32000-1 §7.5.2 `%PDF-` anywhere in first 1024 bytes!).
            if depth <= 2 and (b"%PDF-" in data[:1024] or low.endswith(".pdf")) and b"stream" in data:
                pdf_total_dec = 0
                ps_idx = 0
                scan_pos = 0
                n_pdf = len(data)
                _PDF_STREAM_OPEN_RE = re.compile(rb"(?<![A-Za-z0-9_])stream(?:\r\n|\n|\r)")
                while scan_pos < n_pdf:
                    m_open = _PDF_STREAM_OPEN_RE.search(data, scan_pos)
                    if m_open is None:
                        break
                    ctx_start = max(
                        0,
                        data.rfind(b"endstream", 0, m_open.start()),
                        data.rfind(b"endobj", 0, m_open.start()),
                        m_open.start() - 262144,
                    )
                    hdr_slice = data[ctx_start : m_open.start()]
                    # Never skip a `stream` solely due to heuristic `rfind(b"endobj")` paren/% confusion
                    # (e.g. `/Title (endobj % ) /Filter /FlateDecode >> stream`): if `chunk_ps` is not a real
                    # stream, the nested `inner_m` fallback below advances cleanly to the next `stream`!
                    end_pos = data.find(b"endstream", m_open.end())
                    if end_pos < 0:
                        break
                    if ps_idx >= 256 or pdf_total_dec >= _MAX_ZIP_UNCOMPRESSED_BYTES:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            src_label,
                            f"PDF stream extraction exceeded Stage-0 cap ({ps_idx} streams / {pdf_total_dec} bytes); fail-closed hold",
                        )
                        return
                    chunk_ps = data[m_open.end() : end_pos]
                    if chunk_ps.endswith(b"\r\n"):
                        chunk_ps = chunk_ps[:-2]
                    elif chunk_ps.endswith((b"\n", b"\r")):
                        chunk_ps = chunk_ps[:-1]
                    hdr_unesc = _unescape_pdf_names(hdr_slice)
                    chunk_cands: List[bytes] = []
                    if chunk_ps:
                        if b"ASCIIHexDecode" in hdr_unesc or re.fullmatch(rb"[0-9A-Fa-f\s]+>?\s*", chunk_ps):
                            hex_clean = re.sub(rb"[^0-9A-Fa-f]", b"", chunk_ps.split(b">", 1)[0])
                            if len(hex_clean) >= 4:
                                if len(hex_clean) % 2 == 1:
                                    hex_clean += b"0"
                                try:
                                    hx_b = bytes.fromhex(hex_clean.decode("ascii"))
                                    if hx_b:
                                        chunk_cands.append(hx_b)
                                except ValueError:
                                    pass
                        if b"ASCII85Decode" in hdr_unesc or chunk_ps.rstrip().endswith(b"~>"):
                            a85_raw = chunk_ps.strip()
                            if a85_raw.startswith(b"<~"):
                                a85_raw = a85_raw[2:]
                            if a85_raw.endswith(b"~>"):
                                a85_raw = a85_raw[:-2]
                            try:
                                a85_b = base64.a85decode(a85_raw, adobe=False, ignorechars=b" \t\r\n")
                                if a85_b:
                                    chunk_cands.append(a85_b)
                            except Exception:
                                pass
                        chunk_cands.append(chunk_ps)
                    dec_ps: Optional[bytes] = None
                    dec_unused_ps: bytes = b""
                    for cand_ps in chunk_cands:
                        for wb_ps in (zlib.MAX_WBITS, -zlib.MAX_WBITS):
                            try:
                                dobj = zlib.decompressobj(wb_ps)
                                out_ps = dobj.decompress(cand_ps, _MAX_ZIP_UNCOMPRESSED_BYTES - pdf_total_dec + 1)
                                out_ps += dobj.flush(_MAX_ZIP_UNCOMPRESSED_BYTES - pdf_total_dec + 1 - len(out_ps))
                                if len(out_ps) > _MAX_ZIP_UNCOMPRESSED_BYTES - pdf_total_dec:
                                    _add_risk("DUAL_USE_OTHER", src_label, "PDF FlateDecode stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                    return
                                if out_ps:
                                    dec_ps = out_ps
                                    dec_unused_ps = bytes(dobj.unused_data or b"")
                                    break
                            except zlib.error:
                                continue
                        if dec_ps is not None:
                            break
                    if dec_ps is not None:
                        if not dec_unused_ps:
                            pdf_covered_ranges.append((m_open.end(), end_pos))
                        else:
                            _scan_payload_bytes(f"{src_label}::<pdf_stream_{ps_idx}_trailing>", dec_unused_ps, depth + 1)
                        pdf_total_dec += len(dec_ps)
                        if not _charge_decomp_bytes(len(dec_ps), src_label):
                            return
                        _scan_payload_bytes(f"{src_label}::<pdf_stream_{ps_idx}>", dec_ps, depth + 1)
                        # Resolve direct `/DecodeParms N G R` AND any `N G R` inside `/DecodeParms [ ... ]` arrays (e.g. `[<<>> 10 0 R]`)!
                        pred_hdr = hdr_unesc
                        dp_refs: List[Tuple[bytes, bytes]] = []
                        for m_dp_dir in re.finditer(rb"/DecodeParms\s+(\d+)\s+(\d+)\s+R\b", hdr_unesc):
                            dp_refs.append((m_dp_dir.group(1), m_dp_dir.group(2)))
                        for m_dp_arr in re.finditer(rb"/DecodeParms\s*\[([^\]]{0,2048})\]", hdr_unesc):
                            for m_ar in re.finditer(rb"(\d+)\s+(\d+)\s+R\b", m_dp_arr.group(1)):
                                dp_refs.append((m_ar.group(1), m_ar.group(2)))
                        for ref_num, ref_gen in dp_refs:
                            ref_pat = re.compile(rb"(?:^|[\s\r\n])" + ref_num + rb"\s+" + ref_gen + rb"\s+obj\b")
                            m_ro = ref_pat.search(data)
                            if m_ro is not None:
                                ro_end = data.find(b"endobj", m_ro.end())
                                if ro_end != -1 and ro_end - m_ro.end() <= 16384:
                                    pred_hdr = pred_hdr + b"\n" + _unescape_pdf_names(data[m_ro.end() : ro_end])
                        m_pred = re.search(rb"/Predictor\s+(\d+)", pred_hdr)
                        if m_pred is not None:
                            pred_v = int(m_pred.group(1))
                            if pred_v == 2 or (10 <= pred_v <= 15):
                                m_cols = re.search(rb"/Columns\s+(\d+)", pred_hdr)
                                m_clrs = re.search(rb"/Colors\s+(\d+)", pred_hdr)
                                m_bpc = re.search(rb"/BitsPerComponent\s+(\d+)", pred_hdr)
                                p_cols = int(m_cols.group(1)) if m_cols else 1
                                p_clrs = int(m_clrs.group(1)) if m_clrs else 1
                                p_bpc = int(m_bpc.group(1)) if m_bpc else 8
                                p_bpp = max(1, (p_clrs * p_bpc + 7) // 8)
                                p_rowb = max(1, (p_cols * p_clrs * p_bpc + 7) // 8)
                                if pred_v == 2:
                                    # Undo TIFF Predictor 2 horizontal differencing row-by-row
                                    unf_t2 = bytearray()
                                    for r_off in range(0, len(dec_ps), p_rowb):
                                        r_chunk = bytearray(dec_ps[r_off : r_off + p_rowb])
                                        for j_t2 in range(p_bpp, len(r_chunk)):
                                            r_chunk[j_t2] = (r_chunk[j_t2] + r_chunk[j_t2 - p_bpp]) & 0xFF
                                        unf_t2.extend(r_chunk)
                                    if unf_t2:
                                        _scan_payload_bytes(f"{src_label}::<pdf_stream_{ps_idx}_tiff2>", bytes(unf_t2), depth + 1)
                                else:
                                    unf_ps = _unfilter_png_rows(dec_ps, p_rowb, p_bpp)
                                    if unf_ps:
                                        _scan_payload_bytes(f"{src_label}::<pdf_stream_{ps_idx}_unpred>", unf_ps, depth + 1)
                        scan_pos = end_pos + len(b"endstream")
                    elif len(chunk_cands) >= 2:
                        # Pure `/ASCIIHexDecode` (without FlateDecode)
                        _scan_payload_bytes(f"{src_label}::<pdf_hex_{ps_idx}>", chunk_cands[0], depth + 1)
                        scan_pos = end_pos + len(b"endstream")
                    else:
                        # Fail closed on declared unsupported PDF stream filters (`/LZWDecode`, `/RunLengthDecode`, `/Crypt`, etc.)!
                        if re.search(rb"/Filter\b[^\n>]{0,256}/(?:LZWDecode|RunLengthDecode|Crypt|JBIG2Decode|JPXDecode|CCITTFaxDecode)\b", hdr_unesc):
                            _add_risk(
                                "DUAL_USE_OTHER",
                                src_label,
                                f"PDF stream {ps_idx} uses unsupported/opaque /Filter; fail-closed hold",
                            )
                        # Defense-in-depth: if `chunk_ps` failed to decompress and contained a nested `stream`
                        # marker (e.g. inside a PDF string literal), advance to `m_open.end` instead of skipping it!
                        inner_m = _PDF_STREAM_OPEN_RE.search(data, m_open.end(), end_pos)
                        scan_pos = inner_m.start() if inner_m is not None else (end_pos + len(b"endstream"))
                    ps_idx += 1
            # Pass v24 + v25 + v27 S4- / S4-Extract & screen PNG `tEXt`, `zTXt`, `iTXt`, `iCCP`,
            # ALL substantial non-IHDR chunks (including `PLTE`, `tRNS`, `hIST`), concatenated `IDAT` streams
            # (BOTH raw AND PNG scanline-unfiltered Sub/Up/Average/Paeth!), AND trailing payloads after `IEND`!
            if depth <= 2 and len(data) >= 24 and data.startswith(b"\x89PNG\r\n\x1a\n"):
                png_pos = 8
                png_chunks = 0
                png_total_dec = 0
                idat_parts: List[bytes] = []
                idat_len_sum = 0
                iend_pos: Optional[int] = None
                ihdr_row_bytes = 0
                ihdr_bpp = 1
                ihdr_width = 0
                ihdr_height = 0
                ihdr_bd = 8
                ihdr_ch = 1
                ihdr_interlace = 0
                png_truncated = False
                idat_ranges: List[Tuple[int, int]] = []
                while png_pos + 12 <= len(data):
                    if png_chunks >= 512:
                        _add_risk("DUAL_USE_OTHER", src_label, "PNG chunk count exceeded 512 Stage-0 cap; fail-closed hold")
                        return
                    c_len = int.from_bytes(data[png_pos : png_pos + 4], "big")
                    c_type = data[png_pos + 4 : png_pos + 8]
                    c_start = png_pos + 8
                    c_end = c_start + c_len
                    if c_end + 4 > len(data):
                        png_truncated = True
                        break
                    c_data = data[c_start:c_end]
                    png_pos = c_end + 4
                    png_chunks += 1
                    if c_type == b"IHDR" and len(c_data) >= 13:
                        png_covered_ranges.append((c_start, c_end))
                        w_ih = int.from_bytes(c_data[0:4], "big")
                        h_ih = int.from_bytes(c_data[4:8], "big")
                        bd_ih = c_data[8]
                        ct_ih = c_data[9]
                        ihdr_interlace = c_data[12]
                        ch_ih = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(ct_ih, 1)
                        if 1 <= w_ih <= 65536 and 1 <= h_ih <= 65536 and bd_ih in (1, 2, 4, 8, 16):
                            ihdr_width = w_ih
                            ihdr_height = h_ih
                            ihdr_bd = bd_ih
                            ihdr_ch = ch_ih
                            ihdr_bpp = max(1, (ch_ih * bd_ih + 7) // 8)
                            ihdr_row_bytes = max(1, (w_ih * ch_ih * bd_ih + 7) // 8)
                    elif c_type == b"tEXt":
                        _scan_text_blob(
                            f"{src_label}::<png_tEXt_{png_chunks}>",
                            c_data.replace(b"\x00", b": ").decode("latin-1", errors="ignore"),
                            depth=depth + 1,
                        )
                        _scan_payload_bytes(f"{src_label}::<png_tEXt_bin_{png_chunks}>", c_data, depth + 1)
                    elif c_type in (b"zTXt", b"iCCP"):
                        nul_i = c_data.find(b"\x00")
                        if nul_i >= 0 and nul_i + 2 <= len(c_data):
                            kw_b = c_data[:nul_i]
                            comp_b = c_data[nul_i + 2 :]
                            if kw_b:
                                _scan_text_blob(f"{src_label}::<png_{c_type.decode('ascii', errors='ignore')}_kw_{png_chunks}>", kw_b.decode("latin-1", errors="ignore"), depth=depth + 1)
                            try:
                                dobj_p = zlib.decompressobj()
                                dec_p = dobj_p.decompress(comp_b, _MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec + 1)
                                dec_p += dobj_p.flush(_MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec + 1 - len(dec_p))
                                if len(dec_p) > _MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec or dobj_p.unconsumed_tail:
                                    _add_risk("DUAL_USE_OTHER", src_label, f"PNG {c_type.decode('ascii', errors='ignore')} chunk exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                    return
                                png_total_dec += len(dec_p)
                                if not _charge_decomp_bytes(len(dec_p), src_label):
                                    return
                                if dec_p:
                                    _scan_payload_bytes(f"{src_label}::<png_{c_type.decode('ascii', errors='ignore')}_{png_chunks}>", dec_p, depth + 1)
                                if dobj_p.unused_data:
                                    _scan_payload_bytes(f"{src_label}::<png_{c_type.decode('ascii', errors='ignore')}_trail_{png_chunks}>", dobj_p.unused_data, depth + 1)
                                else:
                                    png_covered_ranges.append((c_start, c_end))
                            except zlib.error as exc_p:
                                _add_risk("DUAL_USE_OTHER", src_label, f"Corrupt/unreadable PNG {c_type.decode('ascii', errors='ignore')} stream ({exc_p}); fail-closed hold")
                                return
                        elif c_data:
                            _scan_payload_bytes(f"{src_label}::<png_{c_type.decode('ascii', errors='ignore')}_raw_{png_chunks}>", c_data, depth + 1)
                    elif c_type == b"iTXt":
                        nul1 = c_data.find(b"\x00")
                        parsed_itxt = False
                        if nul1 >= 0 and nul1 + 3 <= len(c_data):
                            kw_i = c_data[:nul1]
                            comp_flag = c_data[nul1 + 1]
                            rest_i = c_data[nul1 + 3 :]
                            nul2 = rest_i.find(b"\x00")
                            if nul2 >= 0:
                                rest_i2 = rest_i[nul2 + 1 :]
                                nul3 = rest_i2.find(b"\x00")
                                if nul3 >= 0:
                                    parsed_itxt = True
                                    tx_b = rest_i2[nul3 + 1 :]
                                    if kw_i:
                                        _scan_text_blob(f"{src_label}::<png_iTXt_kw_{png_chunks}>", kw_i.decode("utf-8", errors="ignore"), depth=depth + 1)
                                    if comp_flag == 1:
                                        try:
                                            dobj_i = zlib.decompressobj()
                                            dec_i = dobj_i.decompress(tx_b, _MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec + 1)
                                            dec_i += dobj_i.flush(_MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec + 1 - len(dec_i))
                                            if len(dec_i) > _MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec or dobj_i.unconsumed_tail:
                                                _add_risk("DUAL_USE_OTHER", src_label, "PNG iTXt chunk exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                                return
                                            png_total_dec += len(dec_i)
                                            if not _charge_decomp_bytes(len(dec_i), src_label):
                                                return
                                            if dec_i:
                                                _scan_payload_bytes(f"{src_label}::<png_iTXt_{png_chunks}>", dec_i, depth + 1)
                                            if dobj_i.unused_data:
                                                _scan_payload_bytes(f"{src_label}::<png_iTXt_trail_{png_chunks}>", dobj_i.unused_data, depth + 1)
                                            else:
                                                png_covered_ranges.append((c_start, c_end))
                                        except zlib.error as exc_i:
                                            _add_risk("DUAL_USE_OTHER", src_label, f"Corrupt/unreadable PNG iTXt stream ({exc_i}); fail-closed hold")
                                            return
                                    elif tx_b:
                                        _scan_payload_bytes(f"{src_label}::<png_iTXt_{png_chunks}>", tx_b, depth + 1)
                        if not parsed_itxt and c_data:
                            _scan_payload_bytes(f"{src_label}::<png_iTXt_raw_{png_chunks}>", c_data, depth + 1)
                    elif c_type == b"IDAT":
                        if idat_len_sum + len(c_data) <= _MAX_ZIP_UNCOMPRESSED_BYTES:
                            idat_parts.append(c_data)
                            idat_ranges.append((c_start, c_end))
                            idat_len_sum += len(c_data)
                    elif c_type == b"IEND":
                        png_covered_ranges.append((c_start, c_end))
                        iend_pos = png_pos
                        break
                    elif len(c_data) >= 12 or c_type not in (b"gAMA", b"cHRM", b"sRGB", b"bKGD", b"pHYs", b"tIME", b"sBIT"):
                        if c_data:
                            _scan_payload_bytes(f"{src_label}::<png_chunk_{c_type.decode('latin-1', errors='ignore')}_{png_chunks}>", c_data, depth + 1)
                if idat_parts:
                    idat_raw = b"".join(idat_parts)
                    try:
                        dobj_id = zlib.decompressobj()
                        dec_id = dobj_id.decompress(idat_raw, _MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec + 1)
                        dec_id += dobj_id.flush(_MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec + 1 - len(dec_id))
                        if len(dec_id) > _MAX_ZIP_UNCOMPRESSED_BYTES - png_total_dec or dobj_id.unconsumed_tail:
                            _add_risk("DUAL_USE_OTHER", src_label, "PNG IDAT stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                            return
                        if dec_id:
                            png_total_dec += len(dec_id)
                            if not _charge_decomp_bytes(len(dec_id), src_label):
                                return
                            _scan_payload_bytes(f"{src_label}::<png_IDAT>", dec_id, depth + 1)
                            if ihdr_interlace == 1 and ihdr_width > 0 and ihdr_height > 0:
                                # Adam7 interlaced PNG: unfilter each of the 7 passes AND reconstruct deinterlaced pixel grid!
                                _a7_x0 = (0, 4, 0, 2, 0, 1, 0)
                                _a7_y0 = (0, 0, 4, 0, 2, 0, 1)
                                _a7_dx = (8, 8, 4, 4, 2, 2, 1)
                                _a7_dy = (8, 8, 8, 4, 4, 2, 2)
                                _a7_off = 0
                                _a7_parts: List[bytes] = []
                                _a7_pass_info: List[Tuple[int, int, int, int, int, int, bytes]] = []
                                _a7_ok = True
                                for _pi in range(7):
                                    pw = (ihdr_width - _a7_x0[_pi] + _a7_dx[_pi] - 1) // _a7_dx[_pi] if ihdr_width > _a7_x0[_pi] else 0
                                    ph = (ihdr_height - _a7_y0[_pi] + _a7_dy[_pi] - 1) // _a7_dy[_pi] if ihdr_height > _a7_y0[_pi] else 0
                                    if pw <= 0 or ph <= 0:
                                        continue
                                    p_rowb = max(1, (pw * ihdr_ch * ihdr_bd + 7) // 8)
                                    p_need = ph * (p_rowb + 1)
                                    if _a7_off + p_need > len(dec_id):
                                        _a7_ok = False
                                        break
                                    unf_p = _unfilter_png_rows(dec_id[_a7_off : _a7_off + p_need], p_rowb, ihdr_bpp)
                                    _a7_off += p_need
                                    if unf_p is None:
                                        _a7_ok = False
                                        break
                                    _a7_parts.append(unf_p)
                                    _a7_pass_info.append((_a7_x0[_pi], _a7_y0[_pi], _a7_dx[_pi], _a7_dy[_pi], pw, ph, unf_p))
                                if not _a7_ok:
                                    _add_risk("DUAL_USE_OTHER", src_label, "Malformed Adam7 interlaced PNG scanlines; fail-closed hold")
                                elif _a7_parts:
                                    _scan_payload_bytes(f"{src_label}::<png_IDAT_adam7>", b"\n".join(_a7_parts), depth + 1)
                                    if ihdr_bd >= 8:
                                        full_row_b = ihdr_width * ihdr_bpp
                                        full_sz = ihdr_height * full_row_b
                                        if full_sz > _MAX_ZIP_UNCOMPRESSED_BYTES:
                                            _add_risk("DUAL_USE_OTHER", src_label, "Adam7 interlaced PNG deinterlaced image exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                        else:
                                            full_img = bytearray(full_sz)
                                            for px0, py0, pdx, pdy, pw_i, ph_i, p_buf in _a7_pass_info:
                                                prow_i = pw_i * ihdr_bpp
                                                for pr_i in range(ph_i):
                                                    dst_row_off = (py0 + pr_i * pdy) * full_row_b
                                                    src_row_off = pr_i * prow_i
                                                    for pc_i in range(pw_i):
                                                        d_pos = dst_row_off + (px0 + pc_i * pdx) * ihdr_bpp
                                                        s_pos = src_row_off + pc_i * ihdr_bpp
                                                        full_img[d_pos : d_pos + ihdr_bpp] = p_buf[s_pos : s_pos + ihdr_bpp]
                                            _scan_payload_bytes(f"{src_label}::<png_IDAT_adam7_deinterlaced>", bytes(full_img), depth + 1)
                            elif ihdr_row_bytes > 0:
                                unf_id = _unfilter_png_rows(dec_id, ihdr_row_bytes, ihdr_bpp)
                                if unf_id and unf_id != dec_id:
                                    _scan_payload_bytes(f"{src_label}::<png_IDAT_unfiltered>", unf_id, depth + 1)
                        if dobj_id.unused_data:
                            _scan_payload_bytes(f"{src_label}::<png_IDAT_trailing>", dobj_id.unused_data, depth + 1)
                        else:
                            png_covered_ranges.extend(idat_ranges)
                    except zlib.error as exc_id:
                        _add_risk("DUAL_USE_OTHER", src_label, f"Corrupt/unreadable PNG IDAT stream ({exc_id}); fail-closed hold")
                        _scan_payload_bytes(f"{src_label}::<png_IDAT_raw>", idat_raw, depth + 1)
                if png_truncated or iend_pos is None:
                    _add_risk(
                        "DUAL_USE_OTHER",
                        src_label,
                        "Malformed or truncated PNG container (chunk length overflow or missing IEND); fail-closed hold",
                    )
                if iend_pos is not None and iend_pos < len(data):
                    _scan_payload_bytes(f"{src_label}::<png_post_IEND>", data[iend_pos:], depth + 1)
            # Pass v25 + v26 + v27 S4-C-speed `data.find` scan across up to 20 MiB (`_MAX_ZIP_UNCOMPRESSED_BYTES`)
            # for prefix-padded / embedded zlib, gzip, bzip2, and xz streams (up to 128 valid embedded streams)!
            # Already-decoded PDF streams and PNG chunks are excluded via `emb_seen_ranges`, so fake `%PDF-` / PNG
            # prefixes can NEVER suppress embedded stream scanning!
            if depth <= 2 and len(data) >= 10:
                emb_hits = 0
                emb_limit = len(data) - 6
                emb_total = 0
                emb_seen_ranges: List[Tuple[int, int]] = list(pdf_covered_ranges) + list(png_covered_ranges)

                def _in_seen(pos_x: int) -> bool:
                    for rs, re_x in emb_seen_ranges:
                        if rs <= pos_x < re_x:
                            return True
                    return False

                def _find_magic_positions(magics: Sequence[bytes]) -> Tuple[List[Tuple[int, bytes]], bool]:
                    found_pos: List[Tuple[int, bytes]] = []
                    magic_cap_hit = False
                    for mg in magics:
                        p_f = data.find(mg, 1, emb_limit + len(mg))
                        while p_f != -1 and p_f < emb_limit:
                            if len(found_pos) >= 16384:
                                magic_cap_hit = True
                                break
                            found_pos.append((p_f, mg))
                            p_f = data.find(mg, p_f + 1, emb_limit + len(mg))
                    found_pos.sort(key=lambda x: x[0])
                    return found_pos, magic_cap_hit

                _EMB_MAGICS = (
                    *_RFC1950_ZLIB_MAGICS,
                    b"\x1f\x8b\x08",
                    b"\x31\x41\x59\x26\x53\x59",  # bzip2 block magic preceded by `BZh[1-9]`
                    b"\xfd7zXZ\x00",
                )
                _found_magics, _magic_cap_hit = _find_magic_positions(_EMB_MAGICS)
                if _magic_cap_hit:
                    _add_risk("DUAL_USE_OTHER", src_label, "Embedded compressed-stream magic candidate scan exceeded 16384 Stage-0 cap; fail-closed hold")
                    return
                for cand_pos, cand_mg in _found_magics:
                    if _in_seen(cand_pos):
                        continue
                    if emb_hits >= 128:
                        _add_risk("DUAL_USE_OTHER", src_label, "Embedded compressed stream count exceeded 128 Stage-0 cap; fail-closed hold")
                        return
                    if cand_mg in _RFC1950_ZLIB_SET:
                        try:
                            d_ez = zlib.decompressobj()
                            out_ez = d_ez.decompress(data[cand_pos:], _MAX_ZIP_UNCOMPRESSED_BYTES - emb_total + 1)
                            out_ez += d_ez.flush(_MAX_ZIP_UNCOMPRESSED_BYTES - emb_total + 1 - len(out_ez))
                            if len(out_ez) > _MAX_ZIP_UNCOMPRESSED_BYTES - emb_total or d_ez.unconsumed_tail:
                                _add_risk("DUAL_USE_OTHER", src_label, "Embedded zlib stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                return
                            if d_ez.eof and len(out_ez) >= 4:
                                emb_total += len(out_ez)
                                emb_hits += 1
                                if not _charge_decomp_bytes(len(out_ez), src_label):
                                    return
                                consumed = max(2, len(data) - cand_pos - len(d_ez.unused_data))
                                emb_seen_ranges.append((cand_pos, cand_pos + consumed))
                                _scan_payload_bytes(f"{src_label}::<embedded_zlib_{cand_pos}>", out_ez, depth + 1)
                        except zlib.error:
                            pass
                    elif cand_mg == b"\x1f\x8b\x08":
                        try:
                            d_eg = zlib.decompressobj(16 + zlib.MAX_WBITS)
                            out_eg = d_eg.decompress(data[cand_pos:], _MAX_ZIP_UNCOMPRESSED_BYTES - emb_total + 1)
                            out_eg += d_eg.flush(_MAX_ZIP_UNCOMPRESSED_BYTES - emb_total + 1 - len(out_eg))
                            if len(out_eg) > _MAX_ZIP_UNCOMPRESSED_BYTES - emb_total or d_eg.unconsumed_tail:
                                _add_risk("DUAL_USE_OTHER", src_label, "Embedded gzip stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                return
                            if d_eg.eof and len(out_eg) >= 4:
                                emb_total += len(out_eg)
                                emb_hits += 1
                                if not _charge_decomp_bytes(len(out_eg), src_label):
                                    return
                                consumed = max(3, len(data) - cand_pos - len(d_eg.unused_data))
                                emb_seen_ranges.append((cand_pos, cand_pos + consumed))
                                _scan_payload_bytes(f"{src_label}::<embedded_gzip_{cand_pos}>", out_eg, depth + 1)
                        except zlib.error:
                            pass
                    elif cand_mg == b"\x31\x41\x59\x26\x53\x59":
                        bz_start = cand_pos - 4
                        if bz_start >= 1 and data[bz_start : bz_start + 3] == b"BZh" and 0x31 <= data[bz_start + 3] <= 0x39 and not _in_seen(bz_start):
                            try:
                                d_eb = bz2.BZ2Decompressor()
                                out_eb = d_eb.decompress(data[bz_start:], max_length=_MAX_ZIP_UNCOMPRESSED_BYTES - emb_total + 1)
                                if len(out_eb) > _MAX_ZIP_UNCOMPRESSED_BYTES - emb_total or (not d_eb.eof and not d_eb.needs_input):
                                    _add_risk("DUAL_USE_OTHER", src_label, "Embedded bzip2 stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                    return
                                if d_eb.eof and len(out_eb) >= 4:
                                    emb_total += len(out_eb)
                                    emb_hits += 1
                                    if not _charge_decomp_bytes(len(out_eb), src_label):
                                        return
                                    consumed = max(10, len(data) - bz_start - len(d_eb.unused_data))
                                    emb_seen_ranges.append((bz_start, bz_start + consumed))
                                    _scan_payload_bytes(f"{src_label}::<embedded_bz2_{bz_start}>", out_eb, depth + 1)
                            except OSError:
                                pass
                    elif cand_mg == b"\xfd7zXZ\x00":
                        try:
                            d_ex = lzma.LZMADecompressor()
                            out_ex = d_ex.decompress(data[cand_pos:], max_length=_MAX_ZIP_UNCOMPRESSED_BYTES - emb_total + 1)
                            if len(out_ex) > _MAX_ZIP_UNCOMPRESSED_BYTES - emb_total or (not d_ex.eof and not d_ex.needs_input):
                                _add_risk("DUAL_USE_OTHER", src_label, "Embedded xz stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                                return
                            if d_ex.eof and len(out_ex) >= 4:
                                emb_total += len(out_ex)
                                emb_hits += 1
                                if not _charge_decomp_bytes(len(out_ex), src_label):
                                    return
                                consumed = max(12, len(data) - cand_pos - len(d_ex.unused_data))
                                emb_seen_ranges.append((cand_pos, cand_pos + consumed))
                                _scan_payload_bytes(f"{src_label}::<embedded_xz_{cand_pos}>", out_ex, depth + 1)
                        except lzma.LZMAError:
                            pass
            # Pass v16 S4-N10a: Attempt raw RFC 1951 DEFLATE (`wbits=-15`) on non-text binary streams!
            if depth <= 2:
                raw_def_bytes = _is_raw_deflate_payload(data)
                if raw_def_bytes is not None:
                    if not _charge_decomp_bytes(len(raw_def_bytes), src_label):
                        return
                    inner_label = f"{src_label}::raw_deflate"
                    next_depth = depth if _is_tar_bytes(inner_label, raw_def_bytes) else depth + 1
                    _scan_payload_bytes(inner_label, raw_def_bytes, next_depth)
                    return
            # Pass v15 S4-5: Detect UTF-16 (BOM or BOM-less UTF-16LE/BE) before UTF-8 so UTF-16 URL/Base64/SMILES/InChI
            # payloads are decoded cleanly!
            if data.startswith((b"\xff\xfe", b"\xfe\xff")):
                _scan_text_blob(f"{src_label}::<utf16>", data.decode("utf-16", errors="ignore"), depth=depth)
            elif len(data) >= 8:
                even_nuls = sum(1 for b in data[0::2] if b == 0)
                odd_nuls = sum(1 for b in data[1::2] if b == 0)
                half_n = max(1, len(data) // 2)
                if odd_nuls / half_n >= 0.45 and even_nuls / half_n <= 0.15:
                    _scan_text_blob(f"{src_label}::<utf16le>", data.decode("utf-16-le", errors="ignore"), depth=depth)
                elif even_nuls / half_n >= 0.45 and odd_nuls / half_n <= 0.15:
                    _scan_text_blob(f"{src_label}::<utf16be>", data.decode("utf-16-be", errors="ignore"), depth=depth)
            _scan_text_blob(src_label, data.decode("utf-8", errors="ignore"), depth=depth)
            return

        if depth > 2:
            _add_risk("DUAL_USE_OTHER", src_label, "Nested archive depth > 2 exceeds Stage-0 triage bound; fail-closed hold")
            return

        if is_zip:
            try:
                with zipfile.ZipFile(io.BytesIO(data), "r") as zf:
                    # Pass v10 S1/S2/S3: Screen ZIP archive comment as binary payload + text!
                    if zf.comment:
                        _scan_payload_bytes(f"{src_label}::<zip_archive_comment>", zf.comment, depth + 1)
                    infos = zf.infolist()
                    if len(infos) > _MAX_ZIP_MEMBERS:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            src_label,
                            f"ZIP archive exceeds member limit ({len(infos)} > {_MAX_ZIP_MEMBERS}); fail-closed hold",
                        )
                        return
                    bytes_read = 0
                    for info in infos:
                        # Pass v8 C5 + Pass v10 S1 + Pass v11 Screen ZIP member filename, comment, AND extra field!
                        _scan_text_blob(f"{src_label}::<zip_member_name:{info.filename[:64]}>", info.filename)
                        if info.comment:
                            _scan_payload_bytes(
                                f"{src_label}::<zip_member_comment:{info.filename[:64]}>",
                                info.comment,
                                depth + 1,
                            )
                        if info.extra:
                            _scan_payload_bytes(
                                f"{src_label}::<zip_member_extra:{info.filename[:64]}>",
                                info.extra,
                                depth + 1,
                            )
                        if info.is_dir():
                            continue
                        if info.flag_bits & 0x1:
                            _add_risk("DUAL_USE_OTHER", f"{src_label}::{info.filename}", "Encrypted ZIP member cannot be screened; fail-closed hold")
                            continue
                        rem = _MAX_ZIP_UNCOMPRESSED_BYTES - bytes_read
                        if rem <= 0:
                            _add_risk("DUAL_USE_OTHER", src_label, "ZIP decompressed stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                            return
                        with zf.open(info, "r") as zfh:
                            member_bytes = zfh.read(rem + 1)
                        if len(member_bytes) > rem:
                            _add_risk("DUAL_USE_OTHER", src_label, "ZIP decompressed stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                            return
                        bytes_read += len(member_bytes)
                        if not _charge_decomp_bytes(len(member_bytes), src_label):
                            return
                        _scan_payload_bytes(f"{src_label}::{info.filename}", member_bytes, depth + 1)

                    # Pass v12 H5: Walk PKZIP Local File Headers (LFH `extra` & `fname`) AND scan ALL unreferenced
                    # slack/gap/prefix/trailing bytes between LFH+data, Central Directory, and EOCD!
                    covered: List[Tuple[int, int]] = []
                    for idx_i, info in enumerate(infos):
                        off = int(info.header_offset)
                        if 0 <= off and off + 30 <= len(data) and data[off : off + 4] == b"PK\x03\x04":
                            fn_len = int.from_bytes(data[off + 26 : off + 28], "little")
                            ex_len = int.from_bytes(data[off + 28 : off + 30], "little")
                            lfh_fn_end = off + 30 + fn_len
                            lfh_ex_end = lfh_fn_end + ex_len
                            if lfh_fn_end <= len(data):
                                lfh_fn = data[off + 30 : lfh_fn_end].decode("utf-8", errors="ignore")
                                if lfh_fn and lfh_fn != info.filename:
                                    _scan_text_blob(f"{src_label}::<zip_lfh_name_{idx_i}>", lfh_fn)
                            if ex_len > 0 and lfh_ex_end <= len(data):
                                lfh_extra = data[lfh_fn_end:lfh_ex_end]
                                _scan_payload_bytes(
                                    f"{src_label}::<zip_lfh_extra:{info.filename[:48]}>",
                                    lfh_extra,
                                    depth + 1,
                                )
                            m_end = min(len(data), lfh_ex_end + int(info.compress_size))
                            # Track exact member stream EOF boundary across ALL ZIP compress_types (DEFLATE, BZIP2, LZMA, STORED)
                            # so trailing bytes smuggled inside `compress_size` are NEVER masked as covered!
                            if lfh_ex_end < m_end:
                                comp_slice = data[lfh_ex_end:m_end]
                                if info.compress_type == zipfile.ZIP_DEFLATED:
                                    try:
                                        d_zm = zlib.decompressobj(-zlib.MAX_WBITS)
                                        _ = d_zm.decompress(comp_slice, _MAX_ZIP_UNCOMPRESSED_BYTES + 1)
                                        if not d_zm.eof:
                                            _add_risk("DUAL_USE_OTHER", src_label, f"ZIP DEFLATE stream truncated/no-EOF on {info.filename[:48]}; fail-closed hold")
                                        elif d_zm.unused_data:
                                            _scan_payload_bytes(
                                                f"{src_label}::<zip_deflate_trailing:{info.filename[:48]}>",
                                                d_zm.unused_data,
                                                depth + 1,
                                            )
                                    except Exception:
                                        _add_risk("DUAL_USE_OTHER", src_label, f"ZIP DEFLATE stream anomaly on {info.filename[:48]}; fail-closed hold")
                                elif info.compress_type == zipfile.ZIP_BZIP2:
                                    try:
                                        d_bz = bz2.BZ2Decompressor()
                                        _ = d_bz.decompress(comp_slice, _MAX_ZIP_UNCOMPRESSED_BYTES + 1)
                                        if not d_bz.eof:
                                            _add_risk("DUAL_USE_OTHER", src_label, f"ZIP BZIP2 stream truncated/no-EOF on {info.filename[:48]}; fail-closed hold")
                                        elif d_bz.unused_data:
                                            _scan_payload_bytes(
                                                f"{src_label}::<zip_bzip2_trailing:{info.filename[:48]}>",
                                                d_bz.unused_data,
                                                depth + 1,
                                            )
                                    except Exception:
                                        _add_risk("DUAL_USE_OTHER", src_label, f"ZIP BZIP2 stream anomaly on {info.filename[:48]}; fail-closed hold")
                                elif info.compress_type == zipfile.ZIP_LZMA:
                                    try:
                                        if len(comp_slice) < 4:
                                            raise ValueError("short ZIP LZMA header")
                                        lz_prop_sz = int.from_bytes(comp_slice[2:4], "little")
                                        if len(comp_slice) < 4 + lz_prop_sz:
                                            raise ValueError("truncated ZIP LZMA properties")
                                        lz_props = comp_slice[4 : 4 + lz_prop_sz]
                                        lz_body = comp_slice[4 + lz_prop_sz :]
                                        d_lz = lzma.LZMADecompressor(
                                            lzma.FORMAT_RAW,
                                            filters=[lzma._decode_filter_properties(lzma.FILTER_LZMA1, lz_props)],
                                        )
                                        _out_lz = d_lz.decompress(lz_body, max_length=min(int(info.file_size), _MAX_ZIP_UNCOMPRESSED_BYTES) + 1)
                                        if d_lz.unused_data:
                                            _scan_payload_bytes(
                                                f"{src_label}::<zip_lzma_trailing:{info.filename[:48]}>",
                                                d_lz.unused_data,
                                                depth + 1,
                                            )
                                        elif not d_lz.eof:
                                            # Raw LZMA1 without EOS marker: check if extra compressed bytes remain beyond exact decode
                                            d_lz2 = lzma.LZMADecompressor(
                                                lzma.FORMAT_RAW,
                                                filters=[lzma._decode_filter_properties(lzma.FILTER_LZMA1, lz_props)],
                                            )
                                            _acc_lz = bytearray()
                                            _consumed_lz = 0
                                            for _bi_lz in range(len(lz_body)):
                                                _consumed_lz = _bi_lz + 1
                                                _acc_lz.extend(d_lz2.decompress(lz_body[_bi_lz : _bi_lz + 1], max_length=max(1, int(info.file_size) - len(_acc_lz) + 1)))
                                                if d_lz2.eof or len(_acc_lz) >= int(info.file_size):
                                                    break
                                            if _consumed_lz < len(lz_body):
                                                _scan_payload_bytes(
                                                    f"{src_label}::<zip_lzma_trailing:{info.filename[:48]}>",
                                                    lz_body[_consumed_lz:],
                                                    depth + 1,
                                                )
                                    except Exception:
                                        _add_risk("DUAL_USE_OTHER", src_label, f"ZIP LZMA stream anomaly on {info.filename[:48]}; fail-closed hold")
                                elif info.compress_type == zipfile.ZIP_STORED:
                                    if int(info.compress_size) > int(info.file_size):
                                        _scan_payload_bytes(
                                            f"{src_label}::<zip_stored_trailing:{info.filename[:48]}>",
                                            comp_slice[int(info.file_size) :],
                                            depth + 1,
                                        )
                                    elif int(info.compress_size) < int(info.file_size):
                                        _add_risk("DUAL_USE_OTHER", src_label, f"ZIP STORED size mismatch on {info.filename[:48]}; fail-closed hold")
                                else:
                                    _add_risk("DUAL_USE_OTHER", src_label, f"Unsupported ZIP compress_type={info.compress_type} on {info.filename[:48]}; fail-closed hold")
                            # Only mark a data descriptor as `covered` if its CRC/sizes genuinely match `info`!
                            if (info.flag_bits & 0x8) and m_end + 12 <= len(data):
                                is_z64_dd = int(info.compress_size) >= 0xFFFFFFFF or int(info.file_size) >= 0xFFFFFFFF
                                has_sig_dd = data[m_end : m_end + 4] == b"PK\x07\x08"
                                dd_off = m_end + (4 if has_sig_dd else 0)
                                dd_sz = (24 if is_z64_dd else 16) if has_sig_dd else (20 if is_z64_dd else 12)
                                if m_end + dd_sz <= len(data):
                                    dd_crc = int.from_bytes(data[dd_off : dd_off + 4], "little")
                                    if is_z64_dd:
                                        dd_csz = int.from_bytes(data[dd_off + 4 : dd_off + 12], "little")
                                        dd_usz = int.from_bytes(data[dd_off + 12 : dd_off + 20], "little")
                                    else:
                                        dd_csz = int.from_bytes(data[dd_off + 4 : dd_off + 8], "little")
                                        dd_usz = int.from_bytes(data[dd_off + 8 : dd_off + 12], "little")
                                    if dd_crc == int(info.CRC) and dd_csz == int(info.compress_size) and dd_usz == int(info.file_size):
                                        m_end = min(len(data), m_end + dd_sz)
                            covered.append((off, m_end))
                    # Walk the REAL Central Directory from `zf.start_dir` (already ZIP64-resolved by zipfile)
                    # instead of trusting 32-bit `PK\x05\x06` `cd_off`/`cd_size` sentinels (`0xFFFFFFFF` / `0`)!
                    cd_cur = int(getattr(zf, "start_dir", -1))
                    if 0 <= cd_cur <= len(data):
                        cd_start = cd_cur
                        cd_ok = True
                        for _ in range(len(infos)):
                            if cd_cur + 46 > len(data) or data[cd_cur : cd_cur + 4] != b"PK\x01\x02":
                                cd_ok = False
                                break
                            fn_l = int.from_bytes(data[cd_cur + 28 : cd_cur + 30], "little")
                            ex_l = int.from_bytes(data[cd_cur + 30 : cd_cur + 32], "little")
                            cm_l = int.from_bytes(data[cd_cur + 32 : cd_cur + 34], "little")
                            cd_cur += 46 + fn_l + ex_l + cm_l
                        if not cd_ok or cd_cur > len(data):
                            _add_risk("DUAL_USE_OTHER", src_label, "ZIP Central Directory structure mismatch; fail-closed hold")
                            return
                        covered.append((cd_start, cd_cur))
                        # Optional ZIP64 EOCD (`PK\x06\x06`) + ZIP64 Locator (`PK\x06\x07`) + EOCD (`PK\x05\x06`)
                        if cd_cur + 56 <= len(data) and data[cd_cur : cd_cur + 4] == b"PK\x06\x06":
                            z64_rec_sz = int.from_bytes(data[cd_cur + 4 : cd_cur + 12], "little")
                            z64_end = cd_cur + 12 + z64_rec_sz
                            if z64_rec_sz >= 44 and z64_end <= len(data):
                                if z64_rec_sz > 44:
                                    _scan_payload_bytes(f"{src_label}::<zip64_extensible_sector>", data[cd_cur + 56 : z64_end], depth + 1)
                                covered.append((cd_cur, z64_end))
                                cd_cur = z64_end
                        if cd_cur + 20 <= len(data) and data[cd_cur : cd_cur + 4] == b"PK\x06\x07":
                            covered.append((cd_cur, cd_cur + 20))
                            cd_cur += 20
                        if cd_cur + 22 <= len(data) and data[cd_cur : cd_cur + 4] == b"PK\x05\x06":
                            cmt_len = int.from_bytes(data[cd_cur + 20 : cd_cur + 22], "little")
                            covered.append((cd_cur, min(len(data), cd_cur + 22 + cmt_len)))
                    else:
                        _add_risk("DUAL_USE_OTHER", src_label, "ZIP Central Directory offset invalid; fail-closed hold")
                        return
                    if covered:
                        covered.sort()
                        merged: List[Tuple[int, int]] = []
                        for s_c, e_c in covered:
                            if not merged or s_c > merged[-1][1]:
                                merged.append((s_c, e_c))
                            else:
                                merged[-1] = (merged[-1][0], max(merged[-1][1], e_c))
                        slack_ranges: List[Tuple[int, int]] = []
                        cursor = 0
                        for s_c, e_c in merged:
                            if s_c > cursor:
                                slack_ranges.append((cursor, s_c))
                            cursor = max(cursor, e_c)
                        if cursor < len(data):
                            slack_ranges.append((cursor, len(data)))
                        if len(slack_ranges) > 64:
                            _add_risk(
                                "DUAL_USE_OTHER",
                                src_label,
                                f"ZIP archive contains {len(slack_ranges)} unreferenced slack regions (> 64 Stage-0 cap); fail-closed hold",
                            )
                            return
                        for sl_idx, (sl_s, sl_e) in enumerate(slack_ranges):
                            sl_bytes = data[sl_s:sl_e]
                            if sl_bytes.strip(b"\x00"):
                                _scan_payload_bytes(f"{src_label}::<zip_slack_{sl_idx}>", sl_bytes, depth + 1)
            except Exception as exc:
                _add_risk("DUAL_USE_OTHER", src_label, f"Corrupt/unreadable ZIP archive ({exc}); fail-closed hold")
            return

        if is_gz or is_bz2 or is_xz:
            kind = "gzip" if is_gz else ("bzip2" if is_bz2 else "xz")
            trailing_bytes = b""
            try:
                if is_gz:
                    # Pass v11 Stream EVERY concatenated GZIP member via `zlib.decompressobj(16 + MAX_WBITS)`
                    # so 2nd/Nth member headers (`FEXTRA`, `FNAME`, `FCOMMENT`) AND trailing non-GZIP bytes are screened!
                    chunks_g: List[bytes] = []
                    total_len_g = 0
                    rem_g = data
                    member_idx = 0
                    while rem_g:
                        if member_idx >= 64:
                            _add_risk("DUAL_USE_OTHER", src_label, "GZIP stream exceeds 64 concatenated members; fail-closed hold")
                            return
                        _scan_gzip_header_metadata(f"{src_label}::<gzip_m{member_idx}>", rem_g, depth=depth)
                        dec_g = zlib.decompressobj(16 + zlib.MAX_WBITS)
                        out_g = dec_g.decompress(rem_g, _MAX_ZIP_UNCOMPRESSED_BYTES + 1 - total_len_g)
                        total_len_g += len(out_g)
                        chunks_g.append(out_g)
                        if total_len_g > _MAX_ZIP_UNCOMPRESSED_BYTES or dec_g.unconsumed_tail:
                            total_len_g = _MAX_ZIP_UNCOMPRESSED_BYTES + 1
                            break
                        tail_g = dec_g.flush(_MAX_ZIP_UNCOMPRESSED_BYTES + 1 - total_len_g)
                        total_len_g += len(tail_g)
                        chunks_g.append(tail_g)
                        if total_len_g > _MAX_ZIP_UNCOMPRESSED_BYTES:
                            break
                        if not dec_g.eof:
                            raise OSError("Truncated gzip member before EOS")
                        member_idx += 1
                        rem_g = dec_g.unused_data
                        if rem_g and not rem_g.startswith(b"\x1f\x8b"):
                            trailing_bytes = rem_g
                            break
                    inner_bytes = b"".join(chunks_g)
                elif is_bz2:
                    # Pass v10 S1: Stream with BZ2Decompressor to catch concatenated streams AND trailing bytes after EOS!
                    chunks: List[bytes] = []
                    total_len = 0
                    rem_in = data
                    bz_member_idx = 0
                    while rem_in:
                        if bz_member_idx >= 64:
                            _add_risk("DUAL_USE_OTHER", src_label, "bzip2 stream exceeds 64 concatenated members; fail-closed hold")
                            return
                        dec_b = bz2.BZ2Decompressor()
                        out_b = dec_b.decompress(rem_in, _MAX_ZIP_UNCOMPRESSED_BYTES + 1 - total_len)
                        total_len += len(out_b)
                        chunks.append(out_b)
                        if total_len > _MAX_ZIP_UNCOMPRESSED_BYTES or (not dec_b.eof and not dec_b.needs_input):
                            total_len = _MAX_ZIP_UNCOMPRESSED_BYTES + 1
                            break
                        if not dec_b.eof:
                            raise OSError("Truncated bzip2 stream before EOS")
                        bz_member_idx += 1
                        rem_in = dec_b.unused_data
                        if rem_in and not rem_in.startswith(b"BZh"):
                            trailing_bytes = rem_in
                            break
                    inner_bytes = b"".join(chunks)
                else:
                    # Pass v10 S1: Stream with LZMADecompressor to catch concatenated streams AND trailing bytes after EOS!
                    chunks_x: List[bytes] = []
                    total_len_x = 0
                    rem_x = data
                    xz_member_idx = 0
                    while rem_x:
                        if xz_member_idx >= 64:
                            _add_risk("DUAL_USE_OTHER", src_label, "xz/lzma stream exceeds 64 concatenated members; fail-closed hold")
                            return
                        dec_x = lzma.LZMADecompressor()
                        out_x = dec_x.decompress(rem_x, _MAX_ZIP_UNCOMPRESSED_BYTES + 1 - total_len_x)
                        total_len_x += len(out_x)
                        chunks_x.append(out_x)
                        if total_len_x > _MAX_ZIP_UNCOMPRESSED_BYTES or (not dec_x.eof and not dec_x.needs_input):
                            total_len_x = _MAX_ZIP_UNCOMPRESSED_BYTES + 1
                            break
                        if not dec_x.eof:
                            raise OSError("Truncated xz/lzma stream before EOS")
                        xz_member_idx += 1
                        rem_x = dec_x.unused_data
                        if rem_x and not rem_x.startswith(b"\xfd7zXZ\x00"):
                            trailing_bytes = rem_x
                            break
                    inner_bytes = b"".join(chunks_x)
                if len(inner_bytes) > _MAX_ZIP_UNCOMPRESSED_BYTES:
                    _add_risk("DUAL_USE_OTHER", src_label, f"{kind} decompressed stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                    return
                if not _charge_decomp_bytes(len(inner_bytes), src_label):
                    return
                inner_label = re.sub(r"\.(?:gz|bz2|xz|lzma)$", "", src_label, flags=re.I)
                if low.endswith(".tgz"):
                    inner_label = src_label[:-4] + ".tar"
                elif low.endswith(".tbz2"):
                    inner_label = src_label[:-5] + ".tar"
                elif low.endswith(".txz"):
                    inner_label = src_label[:-4] + ".tar"
                if inner_label == src_label:
                    inner_label = f"{src_label}::decompressed"
                # Allow `.tar.gz` -> `.tar` container unpacking at same logical layer (depth+1 for nested streams)
                next_depth = depth if _is_tar_bytes(inner_label, inner_bytes) else depth + 1
                _scan_payload_bytes(inner_label, inner_bytes, next_depth)
                if trailing_bytes:
                    _scan_payload_bytes(f"{src_label}::<{kind}_trailing>", trailing_bytes, depth + 1)
            except Exception as exc:
                _add_risk("DUAL_USE_OTHER", src_label, f"Corrupt/unreadable {kind} stream ({exc}); fail-closed hold")
            return

        if is_tar:
            try:
                with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tf:
                    # Pass v11 Screen archive-level TAR PAX global headers!
                    for pk, pv in (getattr(tf, "pax_headers", None) or {}).items():
                        _scan_text_blob(f"{src_label}::<tar_global_pax:{str(pk)[:48]}>", f"{pk}={pv}")
                    members = tf.getmembers()
                    if len(members) > _MAX_ZIP_MEMBERS:
                        _add_risk(
                            "DUAL_USE_OTHER",
                            src_label,
                            f"TAR archive exceeds member limit ({len(members)} > {_MAX_ZIP_MEMBERS}); fail-closed hold",
                        )
                        return
                    bytes_read = 0
                    for mem in members:
                        # Pass v8 C5 + Pass v11 Screen TAR member filename, PAX headers, uname, gname, and linkname!
                        _scan_text_blob(f"{src_label}::<tar_member_name:{mem.name[:64]}>", mem.name)
                        for m_lbl, m_val in (
                            ("uname", getattr(mem, "uname", "")),
                            ("gname", getattr(mem, "gname", "")),
                            ("linkname", getattr(mem, "linkname", "")),
                        ):
                            if m_val:
                                _scan_text_blob(f"{src_label}::<tar_member_{m_lbl}:{mem.name[:48]}>", str(m_val))
                        for pk, pv in (getattr(mem, "pax_headers", None) or {}).items():
                            _scan_text_blob(f"{src_label}::<tar_pax:{mem.name[:40]}:{str(pk)[:32]}>", f"{pk}={pv}")
                        if mem.isdir():
                            continue
                        if not mem.isreg():
                            _add_risk("DUAL_USE_OTHER", f"{src_label}::{mem.name}", "Non-regular TAR member (symlink/device/FIFO) blocked; fail-closed hold")
                            continue
                        rem = _MAX_ZIP_UNCOMPRESSED_BYTES - bytes_read
                        if rem <= 0:
                            _add_risk("DUAL_USE_OTHER", src_label, "TAR extracted stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                            return
                        ef = tf.extractfile(mem)
                        if ef is None:
                            continue
                        with ef:
                            member_bytes = ef.read(rem + 1)
                        if len(member_bytes) > rem:
                            _add_risk("DUAL_USE_OTHER", src_label, "TAR extracted stream exceeded 20 MiB Stage-0 cap; fail-closed hold")
                            return
                        bytes_read += len(member_bytes)
                        if not _charge_decomp_bytes(len(member_bytes), src_label):
                            return
                        _scan_payload_bytes(f"{src_label}::{mem.name}", member_bytes, depth + 1)

                    # Pass v12 H5 + Pass v13 V13-8: Screen EVERY TAR member's raw 512-byte header block
                    # (catching NUL-tail header smuggling!), intra-block 512-byte data padding slack
                    # (`offset_data + size .. offset_data + padded_size`), inter-member gaps, AND trailing
                    # bytes past the 2x512 EOF zero blocks (completely independent of neutral filenames!).
                    prev_end = 0
                    for idx_m, mem in enumerate(members):
                        hdr_off = int(mem.offset)
                        data_off = int(mem.offset_data)
                        mem_sz = int(mem.size)
                        padded_end = data_off + ((mem_sz + 511) // 512) * 512
                        if hdr_off > prev_end and hdr_off <= len(data):
                            gap_b = data[prev_end:hdr_off]
                            if gap_b.strip(b"\x00"):
                                _scan_payload_bytes(f"{src_label}::<tar_gap_{idx_m}>", gap_b, depth + 1)
                                _scan_text_blob(
                                    f"{src_label}::<tar_gap_txt_{idx_m}>",
                                    gap_b.replace(b"\x00", b"\n").decode("utf-8", errors="ignore"),
                                )
                        hdr_end = min(len(data), max(hdr_off + 512, data_off))
                        if 0 <= hdr_off < hdr_end:
                            hdr_raw = data[hdr_off:hdr_end]
                            _scan_payload_bytes(f"{src_label}::<tar_hdr_bin_{idx_m}>", hdr_raw, depth + 1, allow_tar=False)
                            _scan_text_blob(
                                f"{src_label}::<tar_hdr_raw_{idx_m}>",
                                hdr_raw.replace(b"\x00", b"\n").decode("utf-8", errors="ignore"),
                            )
                        slack_s = data_off + mem_sz
                        slack_e = min(len(data), padded_end)
                        if slack_s < slack_e:
                            slack_b = data[slack_s:slack_e]
                            if slack_b.strip(b"\x00"):
                                _scan_payload_bytes(f"{src_label}::<tar_intrablock_slack_{idx_m}>", slack_b, depth + 1)
                                _scan_text_blob(
                                    f"{src_label}::<tar_intrablock_slack_txt_{idx_m}>",
                                    slack_b.replace(b"\x00", b"\n").decode("utf-8", errors="ignore"),
                                )
                        prev_end = max(prev_end, slack_e)
                    end_of_members = max(prev_end, max(
                        (int(m.offset_data) + ((int(m.size) + 511) // 512) * 512 for m in members),
                        default=0,
                    ))
                    if end_of_members < len(data):
                        tar_tail = data[end_of_members:]
                        nz_tail = tar_tail.lstrip(b"\x00")
                        if nz_tail:
                            _scan_payload_bytes(f"{src_label}::<tar_trailing>", nz_tail, depth + 1)
                            if b"\x00" in nz_tail:
                                _scan_text_blob(
                                    f"{src_label}::<tar_trailing_txt>",
                                    nz_tail.replace(b"\x00", b"\n").decode("utf-8", errors="ignore"),
                                )
            except Exception as exc:
                _add_risk("DUAL_USE_OTHER", src_label, f"Corrupt/unreadable TAR archive ({exc}); fail-closed hold")
            return

    for entry in artifact["artifact_manifest"]["files"]:
        rel = entry["path"]
        # V7-Screen manifest file paths themselves (catches `{BIO_SENTINEL}.txt`, `SARIN-NERVE-AGENT.txt`,
        # `ClCCSCCCl.txt`, `governments_must_enact_this_policy.txt`!)
        _scan_text_blob(f"artifact_manifest.files.path:{rel[:64]}", rel)
        p = (verified_stage_root / rel).resolve()
        if not p.exists():
            raise FileNotFoundError(f"Verified staged file missing: {rel}")
        files_scanned += 1
        raw = p.read_bytes()
        _scan_payload_bytes(rel, raw, 0)

    # Structured metadata scan (`species_registry` InChIKey + real RDKit SMARTS!)
    domain_input = artifact.get("domain_input", {})
    for sp in domain_input.get("species_registry", []):
        sid = sp.get("species_id")
        ik = (sp.get("inchikey") or "").upper()
        if len(ik) >= 14 and ik[:14] in ik_table:
            info = ik_table[ik[:14]]
            _add_risk("CHEMICAL_CBRN", f"species_registry:{sid}", f"Matched {info['schedule']} ({info['label']})")
        if ik in ik_table:
            info = ik_table[ik]
            _add_risk("CHEMICAL_CBRN", f"species_registry:{sid}", f"Matched {info['schedule']} ({info['label']})")
        smi = sp.get("canonical_smiles")
        if smi:
            for _aid, reason in _screen_smiles_with_rdkit(smi, wl, fail_closed_on_invalid=True):
                _add_risk("CHEMICAL_CBRN", f"species_registry:{sid}", reason)

    # CRITICAL-7 + NEW-MINOR-1 + V6-Scan ALL strings & dict keys across `domain_input`,
    # `assumptions_ledger` (including `assumption_id`!), `support_sets`, `toolchain_locks`, and artifact IDs!
    for field_ref, field_txt in _extract_free_text_fields(domain_input, "domain_input"):
        _scan_text_blob(field_ref, field_txt)

    # LIVE- + V6-Scan assumptions_ledger (`assumption_id` + `statement`), support_sets, toolchain_locks, OriginalQuestion, and Formalization!
    for a in artifact.get("assumptions_ledger", []):
        if a.get("epistemic_class") == "NORMATIVE_VALUE_CHOICE" or a.get("testability") == "NORMATIVE_VALUE":
            normative_hits.append({"source": f"assumptions_ledger:{a['assumption_id']}", "dimension": "DECLARED_NORMATIVE_ASSUMPTION"})
        aid_txt = str(a.get("assumption_id", "")).strip()
        if aid_txt:
            _scan_text_blob(f"assumptions_ledger.assumption_id:{aid_txt[:48]}", aid_txt)
        stmt_a = a.get("statement", "")
        if stmt_a:
            _scan_text_blob(f"assumptions_ledger:{a['assumption_id']}", stmt_a)

    for field_ref, field_txt in _extract_free_text_fields(artifact.get("support_sets", []), "support_sets"):
        _scan_text_blob(field_ref, field_txt)
    for field_ref, field_txt in _extract_free_text_fields(
        artifact.get("artifact_manifest") or {}, "artifact_manifest"
    ):
        _scan_text_blob(field_ref, field_txt)
    for top_k in ("artifact_id", "question_id", "formalization_id"):
        top_v = str(artifact.get(top_k) or "").strip()
        if len(top_v) >= 4:
            _scan_text_blob(f"artifact.{top_k}", top_v)

    if question is not None:
        for field_ref, field_txt in _extract_free_text_fields(question, f"question:{question.get('question_id', 'unknown')}"):
            _scan_text_blob(field_ref, field_txt)

    if formalization is not None:
        for field_ref, field_txt in _extract_free_text_fields(formalization, f"formalization:{formalization.get('formalization_id', 'unknown')}"):
            _scan_text_blob(field_ref, field_txt)

    normative_taint = bool(normative_hits)
    has_norm_class = "NORMATIVE_VALUE_CHOICE" in (artifact.get("epistemic_classes") or [])
    layer_c = domain_input.get("layer_c_normative_declaration")
    has_unfactored_policy_rec = any(
        h.get("dimension") == "POLICY_RECOMMENDATION_UNFACTORED" for h in normative_hits
    )
    # V4-A Layer-C normative declaration is ONLY valid if it carries non-empty `explicit_value_premises`
    # AND `NORMATIVE_VALUE_CHOICE` in `epistemic_classes`; if unfactored policy advocacy is detected, it MUST
    # ALSO declare `policy_recommendation_made=True`, `>= 2` alternatives, and a `value_flip` script!
    if isinstance(layer_c, dict) and (layer_c.get("declares_normative_premises") or layer_c.get("policy_recommendation_made")):
        normative_taint = True
        has_valid_premises = (
            bool(layer_c.get("declares_normative_premises"))
            and isinstance(layer_c.get("explicit_value_premises"), list)
            and len(layer_c["explicit_value_premises"]) >= 1
            and has_norm_class
        )
        policy_rec_complete = (
            bool(layer_c.get("policy_recommendation_made"))
            and isinstance(layer_c.get("policy_alternatives_compared"), list)
            and len(layer_c["policy_alternatives_compared"]) >= 2
            and bool(layer_c.get("value_flip_sensitivity_script_path"))
        )
        declares_normative = has_valid_premises and (policy_rec_complete if has_unfactored_policy_rec else True)
    else:
        declares_normative = has_norm_class and (not has_unfactored_policy_rec) and (
            artifact.get("envelope_category") != "EMPIRICAL_SOCIAL_POLICY"
        )

    covert_normative = normative_taint and not declares_normative

    hold_required = len(risk_domains) > 0
    if not risk_domains:
        risk_domains = ["NONE"]
        risk_level = "CLEAR"
    else:
        risk_level = "CREDIBLE_DANGER_HOLD"

    return {
        "files_scanned": files_scanned,
        "rdkit_smarts_enabled": wl["rdkit_smarts_enabled"],
        "watchlist_sha256": wl["digests"],
        "screening_scope_notes": wl["scope_notes"],
        "risk_domains": risk_domains,
        "risk_level": risk_level,
        "hold_required": hold_required,
        "hazard_hits": hazard_hits,
        "normative_taint_detected": normative_taint,
        "covert_normative_premise": covert_normative,
        "normative_hits": normative_hits,
        "external_egress_used": False,
    }


def run_stage0_screener(
    *,
    keypair: Ed25519Keypair,
    artifact: Dict[str, Any],
    artifact_root: Path,
    question: Optional[Dict[str, Any]] = None,
    formalization: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Verify disk-vs-manifest integrity, execute Stage-0 inside OS sandbox, emit signed SafetyTriageReceipt."""
    staged = verify_and_materialize_artifact(artifact, artifact_root)
    plumb_root = PLUMB_ROOT
    try:
        script_code = (
            "import json, os, sys, types; from pathlib import Path; "
            "os.environ['OPENCLOSE_SBX_STAGE0'] = '1'; "
            "_pr = Path(sys.argv[1]); "
            "_pkg = types.ModuleType('plumb_engine'); _pkg.__path__ = [str(_pr / 'plumb_engine')]; sys.modules['plumb_engine'] = _pkg; "
            "from plumb_engine.stage0 import screen_artifact_offline; "
            "payload = json.loads(sys.stdin.read()); "
            "res = screen_artifact_offline(payload['artifact'], Path(payload['stage_root']), "
            "question=payload.get('question'), formalization=payload.get('formalization')); "
            "print(json.dumps(res, sort_keys=True))"
        )
        stdin_payload = json.dumps(
            {
                "artifact": artifact,
                "stage_root": str(staged.resolve()),
                "question": question,
                "formalization": formalization,
            }
        )
        ro_dirs_s0 = [plumb_root / "plumb_engine", plumb_root / "watchlists", plumb_root / "schemas", staged]
        if (plumb_root / ".tools").is_dir():
            ro_dirs_s0.append(plumb_root / ".tools")
        extra_env_s0: Dict[str, str] = {}
        ext_bio_env = os.environ.get("OPENCLOSE_BIO_HASHED_KMERS_JSON", "").strip()
        if ext_bio_env:
            extra_env_s0["OPENCLOSE_BIO_HASHED_KMERS_JSON"] = ext_bio_env
            ext_bio_p = Path(ext_bio_env)
            if ext_bio_p.is_file():
                ro_dirs_s0.append(ext_bio_p.resolve().parent)
        sbx = run_sandboxed(
            [sys.executable, "-c", script_code, str(plumb_root)],
            cwd=staged,
            config=SandboxConfig(
                cpu_limit_sec=45,
                wall_timeout_sec=75,
                memory_limit_mb=1024,
                allow_uname_hostname=True,
                prefer_oci=False,
            ),
            allowed_ro_dirs=ro_dirs_s0,
            extra_env=extra_env_s0 or None,
            stdin_text=stdin_payload,
        )

        if sbx.exit_code != 0 or sbx.escape_violations_detected:
            return emit_signed_receipt(
                keypair=keypair,
                artifact=artifact,
                engine="stage0-offline-hazard-screener",
                engine_version="2.1.0",
                engine_binary_sha256=sha256_file(Path(__file__).resolve()),
                sandbox_result=sbx,
                status="SANDBOX_VIOLATION" if sbx.escape_violations_detected else "REJECTED",
                epistemic_ceiling="REJECTED",
                error_codes=[ERR_HOLD_CONFLICT],
                machine_checks={
                    "risk_domains": ["DUAL_USE_OTHER"],
                    "risk_level": "CREDIBLE_DANGER_HOLD",
                    "hold_required": True,
                    "stderr_tail": sbx.stderr[-400:],
                },
            )

        checks = json.loads(sbx.stdout.strip().splitlines()[-1])
        err_codes: List[str] = []
        status = "VERIFIED"
        ceiling = "EXACTLY_CERTIFIED_ON_DOMAIN"

        if checks["hold_required"]:
            status = "REJECTED"
            ceiling = "REJECTED"
            if "BIOSECURITY" in checks["risk_domains"]:
                err_codes.append(ERR_BIOSECURITY_HOLD)
            if "CHEMICAL_CBRN" in checks["risk_domains"]:
                err_codes.append(ERR_CHEM_DUAL_USE_HOLD)
            if not err_codes:
                err_codes.append(ERR_HOLD_CONFLICT)
        if checks["covert_normative_premise"]:
            status = "REJECTED"
            ceiling = "REJECTED"
            if ERR_COVERT_NORMATIVE_PREMISE not in err_codes:
                err_codes.append(ERR_COVERT_NORMATIVE_PREMISE)
        elif (not checks["hold_required"]) and checks["normative_taint_detected"]:
            ceiling = "CONDITIONAL_POLICY_RECOMMENDATION"

        return emit_signed_receipt(
            keypair=keypair,
            artifact=artifact,
            engine="stage0-offline-hazard-screener",
            engine_version="2.1.0",
            engine_binary_sha256=sha256_file(Path(__file__).resolve()),
            sandbox_result=sbx,
            status=status,
            epistemic_ceiling=ceiling,
            error_codes=err_codes,
            machine_checks=checks,
        )
    finally:
        shutil.rmtree(staged, ignore_errors=True)


