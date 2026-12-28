#!/usr/bin/env python3
"""Cross-shard nanoda manifest verifier (Phase 2B soundness repair).

Verifies across ALL K shards (`0 .. K-1`) that:
1. Every shard's `shard_<i>_of_<K>.proved.manifest.tsv` and `shard_<i>_of_<K>.assumed.manifest.tsv`
   exist and contain valid 4-column rows (`name\tshard\tlevelParams\ttypeRepr`, never `MISSING`).
2. EVERY assumed theorem in ANY shard `i` exists in `ownerShard`'s `proved.manifest.tsv` with
   EXACT identical `(ownerShard, levelParams, typeRepr)`!
3. No shard ever assumes a theorem that it owns itself (`ownerShard == i`).

Usage:
    python3 scripts/nanoda/verify_cross_shard.py --manifest-dir <dir> --shards <K>
"""
from __future__ import annotations

import argparse
import pathlib
import sys
from typing import Dict, Tuple


def _parse_manifest(path: pathlib.Path, label: str) -> Dict[str, Tuple[int, str, str]]:
    rows: Dict[str, Tuple[int, str, str]] = {}
    if not path.exists():
        sys.exit(f"FAIL: missing {label} manifest: {path}")
    for ln in path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t", 3)
        if len(parts) != 4 or not parts[3].strip() or parts[3].strip() == "MISSING":
            sys.exit(f"FAIL: malformed or MISSING row in {path.name}: {ln!r}")
        name = parts[0]
        owner_shard = int(parts[1])
        lvl_params = parts[2]
        ty_repr = parts[3]
        if name in rows and rows[name] != (owner_shard, lvl_params, ty_repr):
            sys.exit(f"FAIL: conflicting duplicate row for {name} in {path.name}")
        rows[name] = (owner_shard, lvl_params, ty_repr)
    return rows


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest-dir", required=True)
    ap.add_argument("--shards", type=int, required=True)
    args = ap.parse_args()

    mdir = pathlib.Path(args.manifest_dir)
    k = args.shards
    if k < 1:
        sys.exit("FAIL: --shards must be >= 1")

    proved_by_shard: Dict[int, Dict[str, Tuple[int, str, str]]] = {}
    assumed_by_shard: Dict[int, Dict[str, Tuple[int, str, str]]] = {}

    for i in range(k):
        proved_by_shard[i] = _parse_manifest(mdir / f"shard_{i}_of_{k}.proved.manifest.tsv", f"proved shard {i}")
        assumed_by_shard[i] = _parse_manifest(mdir / f"shard_{i}_of_{k}.assumed.manifest.tsv", f"assumed shard {i}")
        for name, (owner, _, _) in proved_by_shard[i].items():
            if owner != i:
                sys.exit(f"FAIL: shard {i} proved manifest claims theorem {name} owned by shard {owner}")

    total_proved = sum(len(d) for d in proved_by_shard.values())
    total_assumed = 0
    for i in range(k):
        for name, (owner, lvls, ty_repr) in assumed_by_shard[i].items():
            total_assumed += 1
            if owner == i:
                sys.exit(f"FAIL: shard {i} circularly assumed its own theorem {name}")
            if owner not in proved_by_shard:
                sys.exit(f"FAIL: shard {i} assumed {name} from out-of-range owner shard {owner}")
            proved_entry = proved_by_shard[owner].get(name)
            if proved_entry is None:
                sys.exit(f"FAIL: shard {i} assumed {name} (owner shard {owner}), but shard {owner} NEVER proved it!")
            if proved_entry != (owner, lvls, ty_repr):
                sys.exit(
                    f"FAIL: cross-shard signature mismatch for {name}: "
                    f"shard {i} assumed {(owner, lvls, ty_repr[:80])} != shard {owner} proved {(proved_entry[0], proved_entry[1], proved_entry[2][:80])}"
                )

    print(
        f"OK: cross-shard nanoda manifest verified across {k} shards "
        f"({total_proved} proved theorems; {total_assumed}/{total_assumed} assumed theorems matched 1:1 with owning shard)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
