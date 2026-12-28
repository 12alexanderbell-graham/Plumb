"""Modular internals for Plumb Stage-0 offline hazard screening and private-group firewall.

Split into `watchlists.py` (external watchlists and DNA/RNA/peptide extraction),
`chem_extractors.py` (RDKit SMILES/InChI/Molblock chemical motif matching and text normalization),
`screener.py` (full offline artifact screening and sandboxed triage receipt generation), and
`egress.py` (private-group zero-egress enforcement).
"""
