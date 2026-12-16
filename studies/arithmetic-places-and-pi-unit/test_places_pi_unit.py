#!/usr/bin/env python3
"""Controls for verify_places_pi_unit.py and oracle_independent.py. Prints nothing and exits 0 on success."""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import oracle_independent as o  # noqa: E402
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


def test_mzv_counts_by_enumeration() -> None:
    dims = v.series_inverse_coeffs(18)
    for w in range(19):
        words = sum(1 for n in range(w // 2 + 1) for word in product((2, 3), repeat=n) if sum(word) == w)
        expect(words == dims[w] == v.words_23(w), f"words in 2 and 3 of weight {w}")
    # index lists of weight w: positive integers that sum to w, the first at least 2
    for w in range(2, 9):
        lists = sum(
            1
            for n in range(1, w + 1)
            for parts in product(range(1, w + 1), repeat=n)
            if sum(parts) == w and parts[0] >= 2
        )
        expect(lists == 2 ** (w - 2), f"index lists of weight {w}")
    for w in range(3, 19):
        expect(dims[w] < 2 ** (w - 2), f"dimension below the number of index lists at weight {w}")
    # a different denominator gives different numbers: 1 / (1 - t - t^2) is the Fibonacci series
    fib = [1, 1]
    while len(fib) < 13:
        fib.append(fib[-1] + fib[-2])
    expect(fib != v.EXPECTED_MZV_DIMS, "the Fibonacci series must not match")


def test_long_continued_fraction() -> None:
    machin = v.continued_fraction(*v.pi_bounds_machin(180), 150)
    stormer = v.continued_fraction(*v.pi_bounds_stormer(180), 150)
    expect(machin == stormer, "150 partial quotients under both formulas")
    expect(max(machin) == 292 and machin.index(292) == 4, "largest partial quotient among the first 150")
    expect_refused(lambda: v.continued_fraction(*v.pi_bounds_machin(90), 150), "150 partial quotients from 90 digits")
    # the exponent bound reported for 22/7: 17^100 lies between 7^145 and 7^146
    expect(7 ** 145 <= 17 ** 100 < 7 ** 146, "exponent bound for 22/7")


def test_fitted_table_controls() -> None:
    lo, hi = v.pi_bounds_machin()
    # the search finds an input at least as good as the table's own electron row
    e_lo, _ = v.table_energy(-1 - Fraction(4, 675) / (lo * lo), -1 - Fraction(4, 675) / (hi * hi), lo, hi)
    row_miss = (v.ELECTRON_MEV - e_lo) / v.ELECTRON_MEV
    expect(v.best_fit_miss(v.ELECTRON_MEV, lo, hi) <= row_miss, "search against the electron row")
    p_lo, _ = v.table_energy(lo * lo, hi * hi, lo, hi)
    proton_row_miss = (v.PROTON_MEV - p_lo) / v.PROTON_MEV
    expect(100 * v.best_fit_miss(v.PROTON_MEV, lo, hi) <= proton_row_miss, "search is 100 times closer than the proton row")
    # with no free integers (x = pi^k or -1 - pi^k) the matches disappear
    targets = [Fraction(t * t * t + 7, 40) for t in range(1, 191)]
    saved = v.MAX_INTEGER
    v.MAX_INTEGER = 1
    try:
        matched = sum(v.best_fit_miss(t, lo, hi) <= row_miss for t in targets)
    finally:
        v.MAX_INTEGER = saved
    expect(matched == 0, f"targets matched with no free integers: {matched}")
    expect_refused(lambda: v.table_energy(Fraction(-1), Fraction(1), lo, hi), "an input interval that crosses zero")


def expect_oracle_refused(fn, msg: str) -> None:
    try:
        fn()
    except o.OracleError:
        return
    raise SystemExit(f"FAIL not refused by the oracle: {msg}")


def test_three_formulas_for_pi_agree() -> None:
    enclosures = [v.pi_bounds_machin(), v.pi_bounds_stormer(), o.pi_bounds_bbp()]
    expect(max(lo for lo, _ in enclosures) <= min(hi for _, hi in enclosures), "Machin, Stormer and BBP enclosures overlap")
    expect_oracle_refused(lambda: o.pi_bounds_bbp(terms=20), "a BBP enclosure from 20 terms")


def test_oracle_rejects_tampered_figures() -> None:
    figures = json.loads((Path(__file__).resolve().parent / "figures.json").read_text(encoding="utf-8"))
    for name, fn in o.ORACLES:
        fn(figures[name])
    places = dict(figures["A_places_product_formula"], all_places_but_2_changes=15)
    expect_oracle_refused(lambda: o.oracle_places(places), "a wrong count for the heights without the place 2")
    curves = dict(figures["D_curve_zeros"], curves_checked=19967)
    expect_oracle_refused(lambda: o.oracle_curves(curves), "a wrong curve count")
    table = dict(figures["I_fitted_table"], electron_row_miss_in_standard_errors_above=647346)
    expect_oracle_refused(lambda: o.oracle_table(table), "a wrong electron row miss")
    for key, wrong in (
        ("null_targets_matched_as_well_as_the_electron_row", 189),
        ("null_targets_matched_as_well_as_the_electron_row", 187),
        ("null_targets_matched_ten_times_better", 179),
        ("null_targets_matched_ten_times_better", 177),
    ):
        table = dict(figures["I_fitted_table"], **{key: wrong})
        expect_oracle_refused(lambda: o.oracle_table(table), f"{key} = {wrong}")
    own = json.loads((Path(__file__).resolve().parent / "oracle_figures.json").read_text(encoding="utf-8"))["I_fitted_table"]
    expect(own["full_search_matched_as_well_as_the_electron_row"] == figures["I_fitted_table"]["null_targets_matched_as_well_as_the_electron_row"], "the two figure files hold the same null count")
    expect(own["full_search_matched_ten_times_better"] == figures["I_fitted_table"]["null_targets_matched_ten_times_better"], "the two figure files hold the same ten-times count")


def test_every_curve_agrees_between_the_two_routes() -> None:
    curves = 0
    flipped_differs = 0
    for p in (q for q in range(5, 62) if v.is_prime(q)):
        traces = v.curve_traces(p)
        affine = o.affine_counts(p)
        for a in range(p):
            for b in range(p):
                expect(((a, b) not in traces) == o.is_singular(p, a, b), f"singular test at p={p}, a={a}, b={b}")
                if (a, b) in traces:
                    expect(affine[a][b] + 1 == p + 1 - traces[(a, b)], f"point count at p={p}, a={a}, b={b}")
                    # a table that counts y^2 = x^3 - a x + b under the label (a, b) must be caught
                    flipped_differs += affine[(-a) % p][b] + 1 != p + 1 - traces[(a, b)]
                    curves += 1
    expect(curves == 19968, f"curves compared: {curves}")
    expect(flipped_differs > 0, "a sign flip in a must change some point count")
    # a third route for the small primes: count (x, y) pairs one curve at a time
    for p in (5, 7, 11):
        affine = o.affine_counts(p)
        for a in range(p):
            for b in range(p):
                direct = sum(1 for x in range(p) for y in range(p) if (y * y - x * x * x - a * x - b) % p == 0)
                expect(direct == affine[a][b], f"direct count at p={p}, a={a}, b={b}")
    for (p, a, b), count in o.KNOWN_POINT_COUNTS.items():
        direct = 1 + sum(1 for x in range(p) for y in range(p) if (y * y - x * x * x - a * x - b) % p == 0)
        expect(direct == count == p + 1 - v.curve_traces(p)[(a, b)], f"pinned count at p={p}, a={a}, b={b}")
    # each relabelling must move at least two pinned counts, as the comment beside them says
    def direct_count(p: int, a: int, b: int) -> int:
        return 1 + sum(1 for x in range(p) for y in range(p) if (y * y - x * x * x - a * x - b) % p == 0)

    moved = {"negate a": 0, "negate b": 0, "swap": 0}
    for (p, a, b), count in o.KNOWN_POINT_COUNTS.items():
        moved["negate a"] += direct_count(p, (-a) % p, b) != count
        moved["negate b"] += direct_count(p, a, (-b) % p) != count
        moved["swap"] += direct_count(p, b, a) != count
        if p % 4 == 1:
            expect(direct_count(p, a, (-b) % p) == count, f"negating b at p={p}, where -1 is a square")
    expect(moved == {"negate a": 5, "negate b": 2, "swap": 4}, f"pinned counts moved by each relabelling: {moved}")
    wrong = dict(o.KNOWN_POINT_COUNTS)
    wrong[(5, 1, 1)] = 8
    saved = o.KNOWN_POINT_COUNTS
    o.KNOWN_POINT_COUNTS = wrong
    try:
        figures = json.loads((Path(__file__).resolve().parent / "figures.json").read_text(encoding="utf-8"))
        expect_oracle_refused(lambda: o.oracle_curves(figures["D_curve_zeros"]), "a wrong pinned point count")
    finally:
        o.KNOWN_POINT_COUNTS = saved


def test_oracle_search_against_a_double_loop() -> None:
    for y in (Fraction(7, 13), Fraction(355, 113), Fraction(1, 97), Fraction(41, 3), Fraction(5, 1000)):
        best = min(abs(Fraction(p, q) - y) for p in range(1, 31) for q in range(1, 31))
        expect(abs(o.nearest_in_box(y, 30) - y) == best, f"nearest fraction to {y} in a 30 by 30 box")
    expect(o.primitive_height([Fraction(3, 4), Fraction(-5, 6), Fraction(7, 10)]) == 50, "height of (45 : -50 : 42)")
    expect(o.height_without_two([Fraction(1), Fraction(8), Fraction(9)]) == 9, "sizes of (1 : 8 : 9) away from 2")
    expect(o.height_without_two([Fraction(2), Fraction(16), Fraction(18)]) == 18, "sizes of (2 : 16 : 18) away from 2")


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
    test_mzv_counts_by_enumeration()
    test_long_continued_fraction()
    test_fitted_table_controls()
    test_three_formulas_for_pi_agree()
    test_oracle_rejects_tampered_figures()
    test_every_curve_agrees_between_the_two_routes()
    test_oracle_search_against_a_double_loop()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
