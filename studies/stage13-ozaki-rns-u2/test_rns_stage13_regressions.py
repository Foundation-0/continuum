"""Three-mode regression for the shipped residue table and the stage-13 bounds."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from algebraic_reference import certify_lines as algebraic_lines
from stage13_guards import DEMO_ROWS
from stage13_guards import certify_lines as guard_lines
from stage13_guards import gram_checksum
from stage13_guards import symmetric_ozaki


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def load_verifier():
    here = Path(__file__).resolve()
    candidates = (
        here.with_name("verify_julia_exact_parity.py"),
        here.parents[1] / "julia_stage13" / "verify_julia_exact_parity.py",
    )
    path = next((candidate for candidate in candidates if candidate.is_file()), candidates[0])
    spec = importlib.util.spec_from_file_location("verify_julia_exact_parity", path)
    check(spec is not None and spec.loader is not None, "julia verifier could not be loaded")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    verifier = load_verifier()
    gram, calls = symmetric_ozaki(DEMO_ROWS, 17, 6, use_float=False)
    check(calls == 21, "regression call count")
    oracle_checksum, bit_length = verifier.python_checksum()
    check(bit_length >= 102, "shared demo is below 102 bits")
    check(gram_checksum(gram) == oracle_checksum, "slice oracles drifted")
    lines = []
    lines.extend(guard_lines())
    lines.extend(algebraic_lines())
    lines.append("python_oracle_checksum_matches 1")
    verifier.scan_julia_source(verifier.JULIA_FILE.read_text(encoding="utf-8"))
    julia_lines = verifier.run_julia(oracle_checksum)
    lines.extend(julia_lines)
    lines.append("JULIA_EXACT_PARITY_PASS" if "julia_selfcheck_ran 1" in julia_lines
                 else "JULIA_EXACT_PARITY_SKIPPED")
    lines.append("RNS_STAGE13_REGRESSIONS_PASS")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
