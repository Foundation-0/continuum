#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Master deterministic verifier for caelis-continuum-inversion-v1 (Gates K1, K2, K3, K4)."""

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


def check_true(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Verification gate failed: {msg}")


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


def _wrap_pool_lean(cmd: list[str]) -> list[str]:
    guard = os.environ.get("HOST_RESOURCE_GUARD_SCRIPT", "")
    if guard and Path(guard).is_file() and os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1":
        return [
            sys.executable,
            "-I",
            "-B",
            guard,
            "--pool",
            "lean",
            "--wait-seconds",
            "120",
            "--exec",
            "--",
        ] + cmd
    return cmd


def verify_lean_live() -> dict[str, object]:
    leanchecker = resolve_leanchecker()
    lake_dir = LEAN_DIR / ".lake"
    if lake_dir.exists():
        shutil.rmtree(lake_dir)

    try:
        build_proc = subprocess.run(
            _wrap_pool_lean(["lake", "build"]),
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        out_all = (build_proc.stdout or "") + "\n" + (build_proc.stderr or "")
        if build_proc.returncode != 0:
            raise RuntimeError(f"lake build failed rc={build_proc.returncode}:\n{out_all[-2500:]}")

        warnings = [ln for ln in out_all.splitlines() if "warning:" in ln.lower()]
        zero_axioms = re.findall(r"'CaelisContinuumInversion\.([^']+)' does not depend on any axioms", out_all)
        nonzero_axioms = re.findall(r"'CaelisContinuumInversion\.([^']+)' depends on axioms:", out_all)

        src = (LEAN_DIR / "CaelisContinuumInversion.lean").read_text(encoding="utf-8")
        public_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src, re.MULTILINE)
        src_no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        src_no_comments = re.sub(r"--[^\n]*", "", src_no_block)
        if re.search(r"\b(sorry|admit|axiom)\b", src_no_comments):
            raise RuntimeError("Forbidden sorry/admit/axiom token found in CaelisContinuumInversion.lean")

        env = dict(os.environ)
        env["LEAN_PATH"] = str(LEAN_DIR / ".lake" / "build" / "lib" / "lean")
        for mod in ("CaelisContinuumInversion", "VerifyAxioms"):
            chk = subprocess.run(
                _wrap_pool_lean([leanchecker, "--fresh", mod]),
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
        check_true(not packages, f"Pure-Init violation: external packages={packages}")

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
            "file_sha256": sha256_file(LEAN_DIR / "CaelisContinuumInversion.lean"),
        }
    finally:
        if lake_dir.exists():
            shutil.rmtree(lake_dir)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Caelis Continuum Inversion Lean + Python gates.")
    parser.add_argument("--skip-lean", action="store_true")
    parser.add_argument("--lean-only", action="store_true")
    parser.add_argument("--write-lean-receipt", action="store_true")
    args = parser.parse_args()

    report: dict[str, object] = {"study": "caelis-continuum-inversion-v1"}
    passed = True

    if not args.skip_lean:
        lean_res = verify_lean_live()
        report["lean_k3"] = lean_res
        passed = passed and bool(lean_res["passed"])
        if args.write_lean_receipt and lean_res["passed"]:
            (STUDY_DIR / "lean_verification_receipt.json").write_text(
                json.dumps(lean_res, indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
            )

    if not args.lean_only:
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
        os.environ["HF_HUB_OFFLINE"] = "1"
        sys.path.insert(0, str(STUDY_DIR))
        sys.path.insert(0, str(STUDY_DIR / "scripts"))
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

        for fname, key in (("k2_scaling_results.json", "k2_scaling"), ("k4_ablation_results.json", "k4_ablation")):
            fpath = STUDY_DIR / fname
            if fpath.is_file():
                obj = json.loads(fpath.read_text(encoding="utf-8"))
                report[key] = {"passed": obj.get("passed"), "payload_sha256": obj.get("payload_sha256")}
                passed = passed and bool(obj.get("passed"))

    report["overall_pass"] = passed
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
