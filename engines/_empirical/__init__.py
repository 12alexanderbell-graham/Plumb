"""Domain-separated submodules for Plumb Engine 3 (intervals, physics, chemistry, biology, B6/E6).

Each scientific field has its own focused file under `engines/_empirical/`, while
`engines/empirical_interval_verifier.py` re-exports every public function so callers keep
using the exact same imports.
"""
