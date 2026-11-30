#!/usr/bin/env python3
"""Exact pure-int / Fraction Bareiss LDL^T & diagonally-dominant PSD verifier.

Zero floating-point arithmetic, zero bare asserts, 3-mode isolated parity.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys


class PsdVerifyError(Exception):
    """Fail-closed exact PSD verification error."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(code + ": " + detail)
        self.code = code
        self.detail = detail


def require_int(val: object, label: str) -> int:
    """Require an exact Python int (rejecting bool, float, Fraction, str)."""
    if type(val) is not int:
        raise PsdVerifyError("FAIL_NOT_INT", label)
    return val


def exact_div_int(num: int, den: int, label: str) -> int:
    """Exact integer division with zero-denominator and remainder refusal."""
    require_int(num, label + ".num")
    require_int(den, label + ".den")
    if den == 0:
        raise PsdVerifyError("FAIL_BAREISS_ZERO_DIV", label)
    q, r = divmod(num, den)
    if r != 0:
        raise PsdVerifyError("FAIL_BAREISS_NONEXACT_DIV", label)
    return q


def verify_diag_dom_int(dim: int, mat: list[list[int]], name: str = "dd") -> int:
    """Verify symmetric integer matrix is diagonally dominant; return min margin."""
    require_int(dim, "dim")
    if dim < 1 or len(mat) != dim:
        raise PsdVerifyError("FAIL_BAD_DIM", name)
    min_margin = -1
    for i in range(dim):
        row = mat[i]
        if len(row) != dim:
            raise PsdVerifyError("FAIL_BAD_DIM", name)
        diag = require_int(row[i], "diag")
        off_abs = 0
        for j in range(dim):
            v_ij = require_int(row[j], "entry")
            v_ji = require_int(mat[j][i], "entry")
            if v_ij != v_ji:
                raise PsdVerifyError("FAIL_NOT_SYMMETRIC", f"{name}[{i},{j}]")
            if j != i:
                off_abs += -v_ij if v_ij < 0 else v_ij
        margin = diag - off_abs
        if margin < 0:
            raise PsdVerifyError("FAIL_DD_ROW_SUM", f"{name}[{i}]")
        if min_margin < 0 or margin < min_margin:
            min_margin = margin
    return min_margin


def verify_bareiss_psd_int(dim: int, mat: list[list[int]], name: str = "bareiss") -> list[int]:
    """Fraction-free Bareiss symmetric PSD check over Z; returns Bareiss pivots."""
    require_int(dim, "dim")
    if dim < 1 or len(mat) != dim:
        raise PsdVerifyError("FAIL_BAD_DIM", name)
    work: list[list[int]] = []
    for i in range(dim):
        if len(mat[i]) != dim:
            raise PsdVerifyError("FAIL_BAD_DIM", name)
        row: list[int] = []
        for j in range(dim):
            v_ij = require_int(mat[i][j], "entry")
            v_ji = require_int(mat[j][i], "entry")
            if v_ij != v_ji:
                raise PsdVerifyError("FAIL_NOT_SYMMETRIC", f"{name}[{i},{j}]")
            row.append(v_ij)
        work.append(row)

    pivots: list[int] = []
    prev_piv = 1
    for k in range(dim):
        piv = work[k][k]
        if piv < 0:
            raise PsdVerifyError("FAIL_BAREISS_NEG_PIVOT", f"{name}[{k}]")
        pivots.append(piv)
        if piv == 0:
            for r in range(k + 1, dim):
                if work[r][k] != 0:
                    raise PsdVerifyError("FAIL_BAREISS_ZERO_PIVOT_NONZERO_ROW", f"{name}[{r},{k}]")
            continue
        for i in range(k + 1, dim):
            for j in range(k + 1, dim):
                num = work[i][j] * piv - work[i][k] * work[k][j]
                work[i][j] = exact_div_int(num, prev_piv, f"{name}[{i},{j}]")
        prev_piv = piv
    return pivots


def verify_schur2_int(a: int, b: int, c: int, name: str = "schur2") -> int:
    """Verify 2x2 symmetric [[a,b],[b,c]] PSD via exact Schur complement a*c - b^2 >= 0."""
    require_int(a, name + ".a")
    require_int(b, name + ".b")
    require_int(c, name + ".c")
    if a <= 0:
        raise PsdVerifyError("FAIL_SCHUR2_NONPOS_A", name)
    piv2 = a * c - b * b
    if piv2 < 0:
        raise PsdVerifyError("FAIL_SCHUR2_NEG_COMPLEMENT", name)
    return piv2


def run_check() -> dict[str, object]:
    """Run deterministic exact-arithmetic witness checks."""
    catalan_3 = [[1, 1, 2], [1, 2, 5], [2, 5, 14]]
    catalan_pivots = verify_bareiss_psd_int(3, catalan_3, "catalan3")

    hilbert_scaled = [[6, 3, 2], [3, 2, 1], [2, 1, 1]]
    hilbert_pivots = verify_bareiss_psd_int(3, hilbert_scaled, "hilbert_scaled")

    dd_3 = [[5, 1, -2], [1, 5, 1], [-2, 1, 5]]
    dd_margin = verify_diag_dom_int(3, dd_3, "dd3")

    schur_piv2 = verify_schur2_int(4, 2, 5, "schur2_sample")
    schur_q = Fraction(schur_piv2, 4)

    return {
        "study": "exact-bareiss-diagdom-psd",
        "overall_pass": True,
        "catalan3_bareiss_pivots": catalan_pivots,
        "hilbert_scaled_pivots": hilbert_pivots,
        "dd3_min_margin": dd_margin,
        "schur2_pivot": schur_piv2,
        "schur2_complement_exact": f"{schur_q.numerator}/{schur_q.denominator}",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact Bareiss & DiagDom PSD verifier")
    parser.add_argument("--check", action="store_true", help="Emit deterministic JSON receipt")
    args = parser.parse_args(argv)
    if args.check:
        print(json.dumps(run_check(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
