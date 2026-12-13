#!/usr/bin/env python3
"""Run the C1-C5 Continuum Pulsed-Wave Empirical Laboratory and emit canonical JSON."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

_STUDY_ROOT = Path(__file__).resolve().parents[1]
if str(_STUDY_ROOT) not in sys.path:
    sys.path.insert(0, str(_STUDY_ROOT))

from pulsed_waves.experiments import run_all_experiments


def main() -> int:
    parser = argparse.ArgumentParser(description="Run C1-C5 Continuum Pulsed-Wave Empirical Laboratory.")
    parser.add_argument(
        "--sqlite-path",
        type=Path,
        default=None,
        help="Optional path to a real corpus SQLite database for C4 (falls back to synthetic CI corpus if omitted).",
    )
    parser.add_argument(
        "--n-null",
        type=int,
        default=200,
        help="Number of matched null draws B per experiment (default: 200).",
    )
    parser.add_argument(
        "--out-json",
        type=Path,
        default=None,
        help="Optional output file path for canonical JSON results.",
    )
    args = parser.parse_args()

    results = run_all_experiments(sqlite_path=args.sqlite_path, n_null=args.n_null)
    payload = json.dumps(results, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(payload, encoding="utf-8")
    else:
        sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
