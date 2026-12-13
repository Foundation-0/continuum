#!/usr/bin/env python3
"""Controls for verify_places_pi_unit.py. Prints nothing and exits 0 on success."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import verify_places_pi_unit as v  # noqa: E402


def expect(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"FAIL {msg}")


def expect_refused(fn, msg: str) -> None:
    try:
        fn()
    except v.CheckError:
        return
    raise SystemExit(f"FAIL not refused: {msg}")


def test_all_checks_pass() -> None:
    results, failures = v.run_all()
    expect(not failures, f"verifier failures: {failures}")
    expect(set(results) == {name for name, _ in v.CHECKS}, "missing check results")


def test_base_pi_with_second_pi_formula() -> None:
    lo, hi = v.pi_bounds_stormer()
    for n, want in v.EXPECTED_BASE_PI.items():
        head, tail = v.base_pi_digits(Fraction(n), 30, lo, hi)
        expect(v.fmt(head, tail)[: len(want)] == want, f"base pi digits of {n} under the second formula")
    unit = "".join(map(str, v.unit_expansion(30, lo, hi)))
    expect(unit == v.EXPECTED_UNIT, "unit expansion under the second formula")
    expect(v.continued_fraction(lo, hi, len(v.EXPECTED_CF)) == v.EXPECTED_CF, "continued fraction under the second formula")


def test_wide_enclosure_is_refused() -> None:
    lo, hi = Fraction(314, 100), Fraction(315, 100)
    expect_refused(lambda: v.base_pi_digits(Fraction(4), 30, lo, hi), "base pi digits from a two-decimal enclosure")
    expect_refused(lambda: v.continued_fraction(lo, hi, 5), "continued fraction from a two-decimal enclosure")


def test_wrong_pi_changes_digits() -> None:
    lo = hi = Fraction(22, 7)
    head, tail = v.base_pi_digits(Fraction(4), 30, lo, hi)
    expect(v.fmt(head, tail) != v.EXPECTED_BASE_PI[4], "22/7 must not reproduce the digits of 4")


def test_product_formula_needs_every_place() -> None:
    x = Fraction(12, 35)
    full = abs(x)
    for p in v.primes_of([x]):
        full *= v.abs_p(x, p)
    expect(full == 1, "product formula at 12/35")
    for dropped in v.primes_of([x]):
        part = abs(x)
        for p in v.primes_of([x]):
            if p != dropped:
                part *= v.abs_p(x, p)
        expect(part != 1, f"product without the place {dropped} should not be 1")
    finite_only = Fraction(1)
    for p in v.primes_of([x]):
        finite_only *= v.abs_p(x, p)
    expect(finite_only != 1, "product without the real place should not be 1")


def test_abc_hits_brute_force() -> None:
    hits = []
    for c in range(3, 100):
        for a in range(1, (c + 1) // 2):
            b = c - a
            if v.gcd(a, b) == 1 and v.radical(a * b * c) < c:
                hits.append((a, b, c))
    expect(hits == [(1, 8, 9), (5, 27, 32), (1, 48, 49), (1, 63, 64), (1, 80, 81), (32, 49, 81)], f"hits below 100: {hits}")
    expect(v.abc_hits(100)[0] == len(hits), "sieve count below 100")


def test_polynomial_radical() -> None:
    x = (0, 1)
    x_plus_1 = (1, 1)
    cube = v.pmul(v.pmul(x, x), x)
    expect(v.deg_rad(cube) == 1, "x^3 has one distinct root")
    expect(v.deg_rad(v.pmul(cube, v.pmul(x_plus_1, x_plus_1))) == 2, "x^3 (x+1)^2 has two distinct roots")
    expect(v.deg(v.pgcd(cube, v.pmul(x, x_plus_1))) == 1, "gcd(x^3, x(x+1)) = x")
    expect(v.mason_stothers_gap(cube, cube) is None, "non-coprime pairs are outside the theorem")
    expect(v.mason_stothers_gap((1,), (2,)) is None, "constant triples are outside the theorem")
    # x^2 + (1 - x^2) = 1 is a tight case
    expect(v.mason_stothers_gap((0, 0, 1), (1, 0, -1)) == 0, "x^2 + (1 - x^2) = 1 is tight")


def test_log_ratio_comparison() -> None:
    expect(v.log_ratio_greater(9, 6, 32, 30), "quality of 1+8=9 exceeds that of 5+27=32")
    expect(not v.log_ratio_greater(32, 30, 9, 6), "and not the reverse")
    expect(v.log_ratio_greater(4375, 210, 9, 6), "1+4374=4375 beats 1+8=9")


def test_zeta_ratio_detects_wrong_value() -> None:
    lo, hi = v.pi_bounds_machin()
    partial = sum(Fraction(1, n * n) for n in range(1, 401))
    wrong = Fraction(1, 6) + Fraction(1, 1000)
    inside = partial + Fraction(1, 401) <= wrong * lo ** 2 and wrong * hi ** 2 <= partial + Fraction(1, 400)
    expect(not inside, "a ratio off by 1/1000 must fall outside the sandwich")


def main() -> int:
    test_all_checks_pass()
    test_base_pi_with_second_pi_formula()
    test_wide_enclosure_is_refused()
    test_wrong_pi_changes_digits()
    test_product_formula_needs_every_place()
    test_abc_hits_brute_force()
    test_polynomial_radical()
    test_log_ratio_comparison()
    test_zeta_ratio_detects_wrong_value()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
