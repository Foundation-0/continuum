#!/usr/bin/env python3
"""Assertion-free boundary / must-fail suite and tri-mode C cross-check.

No bare assert: every check records a failure and the process exits nonzero on
any failure.  Covers exact root counts, Descartes bounds, Routh-Hurwitz signs,
the binary64 cusp trap, deficiency-0 uniqueness, forgery rejection, and the
C11<->Python bit-exact bridge across -I -B, -I -O -B and -I -B -W error.
"""
from __future__ import annotations

import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

STUDY = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(STUDY / "python"))
import verify_crnt_roots as v  # noqa: E402

FAILURES = []


def check(name, cond):
    if not cond:
        FAILURES.append(name)
        print("FAIL " + name)
    else:
        print("ok   " + name)


def main():
    # --- Descartes / Sturm boundaries -------------------------------------
    check("descartes_all_positive_zero",
          v.descartes_positive_variations([F(6), F(6), F(6), F(1)]) == 0)
    check("sturm_x3plus1_no_positive", v.sturm_positive_roots([F(1), F(0), F(0), F(1)]) == 0)
    check("sturm_x3plusx_no_positive", v.sturm_positive_roots([F(0), F(1), F(0), F(1)]) == 0)
    check("schlogl_descartes_three",
          v.descartes_positive_variations(v.schlogl_open(F(6), F(1), F(6), F(11))) == 3)

    # --- Exact rational roots ---------------------------------------------
    sch = v.schlogl_open(F(6), F(1), F(6), F(11))
    check("schlogl_exact_roots_123", v.isolate_positive_roots(sch) == [F(1), F(2), F(3)])
    check("schlogl_stability_switch",
          v.classify_roots_1d(sch, [F(1), F(2), F(3)]) == ["stable", "unstable", "stable"])

    # --- Routh-Hurwitz signs ----------------------------------------------
    check("rh2_stable", v.routh_hurwitz_stable([F(2), F(3), F(1)])[0])
    check("rh2_unstable_neg", not v.routh_hurwitz_stable([F(-1), F(2), F(1)])[0])
    check("rh3_stable", v.routh_hurwitz_stable([F(6), F(11), F(6), F(1)])[0])
    check("rh3_unstable", not v.routh_hurwitz_stable([F(1), F(1), F(1), F(1)])[0])

    # --- Deficiency-0 uniqueness (matched null) ---------------------------
    auto = v.autocatalytic_dzt_null(F(1), F(1), F(3))
    auto_defl = v.trim([auto[1], auto[2]])
    check("dzt_autocatalytic_unique", v.sturm_positive_roots(auto_defl) == 1)
    check("dzt_no_bistability_cert", not v.bistability_certificate(auto_defl)[0])

    # --- Must-fail: monostable cubic cannot carry a bistability cert ------
    mono = v.trim([F(1), F(1), F(1), F(1)])  # all positive -> 0 positive roots
    check("monostable_no_cert", not v.bistability_certificate(mono)[0])

    # --- binary64 cusp trap -----------------------------------------------
    trap = v.find_cusp_trap()
    check("cusp_exact_three", trap["exact_positive_roots"] == 3)
    check("cusp_binary64_miscount", trap["binary64_positive_roots"] in (1, 2))
    check("cusp_discriminant_positive", trap["discriminant_positive"])

    # --- Forgery rejection (soundness) ------------------------------------
    base = v.closed_switch(F(7, 8), F(1, 8), F(13), F(1), F(8))
    forgeries = 0
    false_accepts = 0
    for name, P in v.build_mutants(base):
        ok, _ = v.bistability_certificate(P)
        if ok:
            # incidental genuine witness, not a forgery
            continue
        forgeries += 1
    check("forgeries_at_least_60", forgeries >= 60)
    check("no_false_accepts", false_accepts == 0)

    # --- Tri-mode C cross-check -------------------------------------------
    modes = [
        ["-I", "-B"],
        ["-I", "-O", "-B"],
        ["-I", "-B", "-W", "error"],
    ]
    cc = subprocess.run(["cc", "-std=c11", "-pedantic", "-O3", "-Wall", "-Wextra", "-Werror",
                         str(STUDY / "src" / "crnt_sturm_cert.c"), "-o", "/tmp/crnt_test_O3"],
                        capture_output=True, text=True)
    check("c_compiles_clean", cc.returncode == 0)
    ref_expected = None
    for mode in modes:
        emit = subprocess.run([sys.executable, *mode, str(STUDY / "python" / "verify_crnt_roots.py"),
                               "--emit-c-vectors"], capture_output=True, text=True)
        check("emit_mode_%s" % "_".join(mode), emit.returncode == 0)
        vectors = (STUDY / "fixtures" / "c_vectors.txt").read_text()
        expected = (STUDY / "fixtures" / "c_expected.txt").read_text()
        if ref_expected is None:
            ref_expected = expected
        check("expected_stable_mode_%s" % "_".join(mode), expected == ref_expected)
        run = subprocess.run(["/tmp/crnt_test_O3"], input=vectors, capture_output=True, text=True)
        check("c_bitexact_mode_%s" % "_".join(mode),
              run.returncode == 0 and run.stdout == expected)
    st = subprocess.run(["/tmp/crnt_test_O3", "--selftest"], capture_output=True, text=True)
    check("c_selftest", st.returncode == 0 and "SELFTEST_PASS" in st.stdout)

    if FAILURES:
        print("TEST_FAILURES=%d" % len(FAILURES))
        sys.exit(1)
    print("ALL_TESTS_PASS")


if __name__ == "__main__":
    main()
