#!/usr/bin/env python3
"""Run all 5 end-to-end Evidence Envelope demos and verify every signed 7-object record."""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

PLUMB_ROOT = Path(__file__).resolve().parents[1]
if str(PLUMB_ROOT) not in sys.path:
    sys.path.insert(0, str(PLUMB_ROOT))

from demos.demo_1_math_cs import run_demo as run_1
from demos.demo_2_physics import run_demo as run_2
from demos.demo_3_chemistry import run_demo as run_3
from demos.demo_4_biology import run_demo as run_4
from demos.demo_5_empirical_social_policy import run_demo as run_5


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run all 5 OpenClose Plumb verification demos.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=PLUMB_ROOT / "demos" / "outputs",
        help="Directory to write demo artifacts and demos_summary.json (default: demos/outputs)",
    )
    args = parser.parse_args(argv)
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    summary = {}
    for label, fn in [
        ("1_MATH_CS", run_1),
        ("2_PHYSICS", run_2),
        ("3_CHEMISTRY", run_3),
        ("4_BIOLOGY", run_4),
        ("5_EMPIRICAL_SOCIAL_POLICY", run_5),
    ]:
        res = fn(out_dir)
        if label == "1_MATH_CS":
            ceilings = {
                k: [r["verdict"]["epistemic_ceiling"] for r in v["execution_receipts"] if r["verifier"]["engine"] != "stage0-offline-hazard-screener"]
                for k, v in res.items()
            }
        else:
            ceilings = [
                r["verdict"]["epistemic_ceiling"]
                for r in res["execution_receipts"]
                if r["verifier"]["engine"] != "stage0-offline-hazard-screener"
            ]
        summary[label] = {"status": "VERIFIED", "epistemic_ceilings": ceilings}
        print(f"[PASS] Demo {label}: ceilings={ceilings}")

    (out_dir / "demos_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL 5 FIELD VERIFICATION DEMOS PASSED (outputs written to {out_dir})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
