#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Deterministic verifier for Caelis-v1 (Pure-Init Lean 4.36.0 + CPU invariance & tests)."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import unittest

STUDY_DIR = Path(__file__).resolve().parent
LEAN_DIR = STUDY_DIR / "lean"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def resolve_leanchecker() -> str:
    found = shutil.which("leanchecker")
    if found:
        return found
    fallback = Path.home() / ".local" / "bin" / "leanchecker"
    if fallback.is_file():
        return str(fallback)
    raise FileNotFoundError("leanchecker not found on PATH or ~/.local/bin/leanchecker")


def verify_lean_live() -> dict[str, object]:
    leanchecker = resolve_leanchecker()
    lake_dir = LEAN_DIR / ".lake"
    if lake_dir.exists():
        shutil.rmtree(lake_dir)

    try:
        build_proc = subprocess.run(
            ["lake", "build"],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        out_all = (build_proc.stdout or "") + "\n" + (build_proc.stderr or "")
        if build_proc.returncode != 0:
            raise RuntimeError(f"lake build failed rc={build_proc.returncode}:\n{out_all[-2000:]}")

        warnings = [ln for ln in out_all.splitlines() if "warning:" in ln.lower()]
        zero_axioms = re.findall(r"'CaelisCayleyTriangle\.([^']+)' does not depend on any axioms", out_all)
        nonzero_axioms = re.findall(r"'CaelisCayleyTriangle\.([^']+)' depends on axioms:", out_all)

        src = (LEAN_DIR / "CaelisCayleyTriangle.lean").read_text(encoding="utf-8")
        public_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src, re.MULTILINE)
        src_no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        src_no_comments = re.sub(r"--[^\n]*", "", src_no_block)
        if re.search(r"\b(sorry|admit|axiom)\b", src_no_comments):
            raise RuntimeError("Forbidden sorry/admit/axiom token found in CaelisCayleyTriangle.lean")

        env = dict(os.environ)
        env["LEAN_PATH"] = str(LEAN_DIR / ".lake" / "build" / "lib" / "lean")
        for mod in ("CaelisCayleyTriangle", "VerifyAxioms"):
            chk = subprocess.run(
                [leanchecker, "--fresh", mod],
                cwd=str(LEAN_DIR),
                env=env,
                capture_output=True,
                text=True,
                timeout=300,
                check=False,
            )
            if chk.returncode != 0:
                raise RuntimeError(f"leanchecker --fresh {mod} failed rc={chk.returncode}: {chk.stderr}")

        manifest = json.loads((LEAN_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
        packages = manifest.get("packages", [])
        if packages:
            raise RuntimeError(f"Pure-Init violation: external packages present: {packages}")

        ok = (
            len(warnings) == 0
            and len(nonzero_axioms) == 0
            and len(zero_axioms) == len(public_thms)
            and len(public_thms) >= 150
        )
        return {
            "passed": ok,
            "public_theorems": len(public_thms),
            "zero_axiom_theorems": len(zero_axioms),
            "nonzero_axiom_theorems": len(nonzero_axioms),
            "warnings": len(warnings),
            "packages": packages,
            "leanchecker_fresh_rc": 0,
            "file_sha256": sha256_file(LEAN_DIR / "CaelisCayleyTriangle.lean"),
        }
    finally:
        if lake_dir.exists():
            shutil.rmtree(lake_dir)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Caelis-v1 Lean 4.36.0 proofs and unit tests.")
    parser.add_argument("--skip-lean", action="store_true", help="Skip live Lean build (unit tests only)")
    parser.add_argument("--lean-only", action="store_true", help="Run live Lean verification only")
    parser.add_argument("--write-lean-receipt", action="store_true", help="Write lean_verification_receipt.json from live Lean check")
    args = parser.parse_args()

    report: dict[str, object] = {"study": "caelis-v1"}
    passed = True

    if not args.skip_lean:
        lean_res = verify_lean_live()
        report["lean"] = lean_res
        passed = passed and bool(lean_res["passed"])
        if args.write_lean_receipt and lean_res["passed"]:
            (STUDY_DIR / "lean_verification_receipt.json").write_text(
                json.dumps(lean_res, indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
            )

    if not args.lean_only:
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
        os.environ["HF_HUB_OFFLINE"] = "1"
        loader = unittest.TestLoader()
        suite = loader.discover(str(STUDY_DIR / "tests"), pattern="test_*.py")
        runner = unittest.TextTestRunner(verbosity=1, stream=sys.stderr)
        ut_res = runner.run(suite)
        report["unittest"] = {
            "tests_run": ut_res.testsRun,
            "failures": len(ut_res.failures),
            "errors": len(ut_res.errors),
            "passed": ut_res.wasSuccessful(),
        }
        passed = passed and ut_res.wasSuccessful()

    report["overall_pass"] = passed
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
