#!/usr/bin/env python3
"""Assertion-free unit & adversarial must-fail test suite for exact-bareiss-diagdom-psd."""
from __future__ import annotations

import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import verify_exact_bareiss_diagdom_psd as v


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def _expect_fail(fn, code: str, label: str) -> None:
    try:
        fn()
    except v.PsdVerifyError as exc:
        if exc.code != code:
            raise RuntimeError(f"{label}: expected {code}, got {exc.code}") from exc
        return
    raise RuntimeError(f"{label}: expected PsdVerifyError({code}), but succeeded")


def main() -> int:
    res = v.run_check()
    _req(res["overall_pass"] is True, "overall_pass")
    _req(res["catalan3_bareiss_pivots"] == [1, 1, 1], "catalan3 pivots")
    _req(res["dd3_min_margin"] == 2, "dd3 margin")
    _req(res["schur2_pivot"] == 16, "schur2 pivot")

    # Tight boundary passes
    _req(v.verify_diag_dom_int(2, [[2, -2], [-2, 2]], "tight_dd") == 0, "tight dd")
    _req(v.verify_bareiss_psd_int(2, [[4, -2], [-2, 1]], "rank1") == [4, 0], "rank1")
    _req(v.verify_schur2_int(2, 2, 2, "tight_s2") == 0, "tight schur2")

    # Adversarial must-fail controls
    for bad in (True, 1.0, "1", None):
        _expect_fail(lambda b=bad: v.require_int(b, "x"), "FAIL_NOT_INT", f"not_int:{bad!r}")

    _expect_fail(lambda: v.exact_div_int(5, 0, "z"), "FAIL_BAREISS_ZERO_DIV", "zero_div")
    _expect_fail(lambda: v.exact_div_int(5, 2, "r"), "FAIL_BAREISS_NONEXACT_DIV", "nonexact_div")

    _expect_fail(lambda: v.verify_diag_dom_int(0, [], "d0"), "FAIL_BAD_DIM", "dd_dim0")
    _expect_fail(lambda: v.verify_diag_dom_int(2, [[1, 0], [0]], "drow"), "FAIL_BAD_DIM", "dd_row")
    _expect_fail(lambda: v.verify_diag_dom_int(2, [[4, 1], [2, 4]], "asym"), "FAIL_NOT_SYMMETRIC", "dd_asym")
    _expect_fail(lambda: v.verify_diag_dom_int(2, [[1, 2], [2, 1]], "bad"), "FAIL_DD_ROW_SUM", "dd_fail")

    _expect_fail(lambda: v.verify_bareiss_psd_int(0, [], "b0"), "FAIL_BAD_DIM", "b_dim0")
    _expect_fail(lambda: v.verify_bareiss_psd_int(2, [[2, 1], [0, 2]], "basym"), "FAIL_NOT_SYMMETRIC", "b_asym")
    _expect_fail(lambda: v.verify_bareiss_psd_int(2, [[2, 3], [3, 4]], "bneg"), "FAIL_BAREISS_NEG_PIVOT", "b_neg")
    _expect_fail(lambda: v.verify_bareiss_psd_int(2, [[0, 1], [1, 2]], "bzp"), "FAIL_BAREISS_ZERO_PIVOT_NONZERO_ROW", "b_zp")

    _expect_fail(lambda: v.verify_schur2_int(0, 0, 1, "s0"), "FAIL_SCHUR2_NONPOS_A", "s_nonpos_a")
    _expect_fail(lambda: v.verify_schur2_int(1, 2, 1, "sneg"), "FAIL_SCHUR2_NEG_COMPLEMENT", "s_neg")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
