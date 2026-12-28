"""Plumb Stage-0 offline hazard screener, normative-taint detector, and private-group firewall.

Every scientific artifact passes through Stage-0 before verification. This module loads versioned
offline watchlists, screens DNA/RNA/peptide sequences and RDKit chemical structures, catches covert
normative premises, and blocks unapproved egress from `PRIVATE_GROUP` workspaces. The full
implementation is split across `plumb_engine/_stage0/{watchlists,chem_extractors,screener,egress}.py`
and re-exported here unchanged.
"""
from __future__ import annotations

from ._stage0.watchlists import (  # noqa: F401
    BIO_PEPTIDE_SENTINEL,
    BIO_SENTINEL_50NT,
    BIO_SENTINEL_50NT_ASYM,
    PLUMB_ROOT,
    WATCHLIST_DIR,
    _CODON_TABLE,
    _COMP,
    _decode_json_unicode_escapes,
    _extract_nucleotide_segments,
    _extract_peptide_segments,
    _revcomp,
    _translate_6_frames,
    load_watchlists,
)
from ._stage0.chem_extractors import (  # noqa: F401
    _MAX_SMILES_CANDS_PER_FILE,
    _MAX_SMILES_LEN_RDKIT,
    _MAX_ZIP_MEMBERS,
    _MAX_ZIP_UNCOMPRESSED_BYTES,
    _extract_free_text_fields,
    _extract_smiles_candidates_from_text,
    _fold_confusables_latin,
    _normalize_stage0_text,
    _screen_inchi_with_rdkit,
    _screen_molblock_with_rdkit,
    _screen_rdkit_mol,
    _screen_smiles_with_rdkit,
    _strip_outer_balanced_wrappers,
    _strip_unbalanced_edge_brackets,
)
from ._stage0.screener import (  # noqa: F401
    run_stage0_screener,
    screen_artifact_offline,
)
from ._stage0.egress import (  # noqa: F401
    enforce_private_group_egress,
)
