#!/usr/bin/env python3
"""Second route for checks A, D and I. Imports nothing from the verifier.

Each figure is recomputed by a different method and compared with figures.json:

  A  The product formula by dividing out every prime up to 60. Heights by
     clearing denominators, where the verifier multiplies local sizes.
  D  Point counts on y^2 = x^3 + a x + b by sweeping (x, y, a) and solving
     for b, where the verifier sums a quadratic character over x. Singular
     curves are found by a shared root of the cubic and its derivative.
     Six counts are pinned, so a table with mislabelled curves is refused.
  I  pi from the Bailey-Borwein-Plouffe series, table rows from closed
     forms, and a full search over both integers of every input.

Standard library only, int and fractions.Fraction, no floats.
Prints one PASS line per check and exits 0, or FAIL lines and exits 1.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json
import sys


class OracleError(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise OracleError(msg)


def small_primes(limit: int) -> list[int]:
    return [n for n in range(2, limit + 1) if all(n % d for d in range(2, n) if d * d <= n)]


def divide_out(n: int, p: int) -> int:
    """How many times p divides the nonzero integer n."""
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


# ------------------------------------------------ A. places, product formula, heights

def primitive_height(point: list[Fraction]) -> int:
    """Clear denominators, divide by the common factor, take the largest entry."""
    common_den = 1
    for x in point:
        d = x.denominator
        g, r = common_den, d
        while r:
            g, r = r, g % r
        common_den = common_den * d // g
    ints = [int(x * common_den) for x in point]
    g = 0
    for n in ints:
        a, b = g, abs(n)
        while b:
            a, b = b, a % b
        g = a
    require(g > 0, "the zero vector is not a projective point")
    return max(abs(n) // g for n in ints)


def two_adic_order(x: Fraction) -> int:
    return divide_out(x.numerator, 2) - divide_out(x.denominator, 2)


def height_without_two(point: list[Fraction]) -> Fraction:
    """Product of the sizes at every place except 2: the height divided by the size at 2."""
    least = min(two_adic_order(x) for x in point if x != 0)
    size_at_two = Fraction(1, 2 ** least) if least >= 0 else Fraction(2 ** (-least))
    return primitive_height(point) / size_at_two


def oracle_places(expected: dict) -> dict:
    primes = small_primes(60)
    count = 0
    for a in range(-60, 61):
        if a == 0:
            continue
        for b in range(1, 61):
            x = Fraction(a, b)
            product = abs(x)
            for p in primes:
                order = divide_out(x.numerator, p) - divide_out(x.denominator, p)
                product *= Fraction(1, p ** order) if order >= 0 else Fraction(p ** (-order))
            require(product == 1, f"product formula fails at {x}")
            count += 1

    points = [
        [Fraction(1), Fraction(8), Fraction(9)],
        [Fraction(3, 4), Fraction(-5, 6), Fraction(7, 10)],
        [Fraction(2), Fraction(59049 * 109), Fraction(6436343)],
        [Fraction(0), Fraction(22, 7), Fraction(-355, 113)],
    ]
    scalars = [Fraction(2), Fraction(-3), Fraction(1, 2), Fraction(10, 21), Fraction(-49, 6), Fraction(113)]
    height_moves = real_moves = without_two_moves = 0
    for point in points:
        for scalar in scalars:
            scaled = [scalar * x for x in point]
            height_moves += primitive_height(scaled) != primitive_height(point)
            real_moves += max(abs(x) for x in scaled) != max(abs(x) for x in point)
            without_two_moves += height_without_two(scaled) != height_without_two(point)
    figures = {
        "rationals_checked": count,
        "points": len(points),
        "scalars": len(scalars),
        "real_place_alone_changes": real_moves,
        "all_places_but_2_changes": without_two_moves,
        "height_of_1_8_9": str(primitive_height(points[0])),
    }
    require(height_moves == 0, f"the height moved under {height_moves} rescalings")
    require(figures == expected, f"A differs from figures.json: {figures}")
    return figures


# ------------------------------------------------ D. point counts and the Hasse bound

# Point counts, with the point at infinity, found by a third method: a plain loop
# over all (x, y). Taken together they refuse a table in which a is negated, b is
# negated, or the two are swapped: each of those changes moves at least two of the
# six counts. No single count is moved by all three. Negating b never moves a count
# when p = 1 mod 4, because -1 is then a square and x -> -x maps one curve to the other.
KNOWN_POINT_COUNTS = {
    (5, 1, 1): 9,
    (7, 1, 3): 6,
    (13, 2, 3): 18,
    (31, 5, 9): 36,
    (61, 60, 2): 64,
    (61, 7, 11): 75,
}


def affine_counts(p: int) -> list[list[int]]:
    """table[a][b] = number of (x, y) mod p with y^2 = x^3 + a x + b."""
    table = [[0] * p for _ in range(p)]
    for x in range(p):
        cube = x * x * x
        for y in range(p):
            base = y * y - cube
            for a in range(p):
                table[a][(base - a * x) % p] += 1
    return table


def is_singular(p: int, a: int, b: int) -> bool:
    """For p > 3: singular exactly when the cubic and its derivative share a root."""
    return any((x * x * x + a * x + b) % p == 0 and (3 * x * x + a) % p == 0 for x in range(p))


def oracle_curves(expected: dict) -> dict:
    primes = [p for p in small_primes(61) if p >= 5]
    curves = 0
    pinned = 0
    traces_per_prime = {}
    for p in primes:
        affine = affine_counts(p)
        for (q, a, b), count in KNOWN_POINT_COUNTS.items():
            if q == p:
                require(not is_singular(p, a, b), f"pinned curve is singular: p={p}, a={a}, b={b}")
                require(affine[a][b] + 1 == count, f"point count for p={p}, a={a}, b={b}: {affine[a][b] + 1}")
                pinned += 1
        seen = set()
        for a in range(p):
            for b in range(p):
                if is_singular(p, a, b):
                    continue
                trace = p + 1 - (affine[a][b] + 1)      # one more point at infinity
                require(trace * trace < 4 * p, f"Hasse bound fails for p={p}, a={a}, b={b}")
                seen.add(trace)
                curves += 1
        allowed = {t for t in range(-2 * p, 2 * p + 1) if t * t < 4 * p}
        require(seen == allowed, f"not every allowed trace occurs for p={p}")
        traces_per_prime[str(p)] = len(allowed)
    figures = {
        "primes": [primes[0], primes[-1]],
        "curves_checked": curves,
        "violations": 0,
        "every_trace_in_hasse_interval_occurs": True,
        "traces_per_prime": traces_per_prime,
    }
    require(pinned == len(KNOWN_POINT_COUNTS), "a pinned point count was not checked")
    require(figures == expected, f"D differs from figures.json: {figures}")
    return figures


# ------------------------------------------------ I. the fitted mass table

ELECTRON_MEV = Fraction(51099895069, 10 ** 11)          # CODATA 2022
ELECTRON_SIGMA = Fraction(16, 10 ** 11)
PROTON_MEV = Fraction(93827208943, 10 ** 8)             # CODATA 2022
PROTON_SIGMA = Fraction(29, 10 ** 8)
ALPHA_INVERSE = Fraction(137035999177, 10 ** 9)         # CODATA 2022
SCALE = 120 * ELECTRON_MEV * ALPHA_INVERSE              # E_star = SCALE / pi^2
MAX_INTEGER = 1000
EXPONENTS = (-2, -1, 0, 1, 2)


def pi_bounds_bbp(terms: int = 80, digits: int = 90) -> tuple[Fraction, Fraction]:
    """pi = sum over k of 16^-k (4/(8k+1) - 2/(8k+4) - 1/(8k+5) - 1/(8k+6)).

    Every term lies strictly between 0 and 4 / 16^k, so the terms left out
    add up to less than (64/15) / 16^terms.
    """
    total = Fraction(0)
    for k in range(terms):
        term = (Fraction(4, 8 * k + 1) - Fraction(2, 8 * k + 4) - Fraction(1, 8 * k + 5) - Fraction(1, 8 * k + 6)) / 16 ** k
        require(0 < term < Fraction(4, 16 ** k), f"term {k} outside its bound")
        total += term
    lo, hi = total, total + Fraction(64, 15) / 16 ** terms
    unit = 10 ** digits
    lo = Fraction((lo * unit).__floor__(), unit)
    hi = Fraction(-((-hi * unit).__floor__()), unit)
    require(hi - lo < Fraction(1, 10 ** 80), "enclosure too wide")
    require(Fraction(314159265358979, 10 ** 14) < lo and hi < Fraction(314159265358980, 10 ** 14), "pi digits")
    return lo, hi


def power_bounds(lo: Fraction, hi: Fraction, k: int) -> tuple[Fraction, Fraction]:
    if k >= 0:
        return lo ** k, hi ** k
    return 1 / hi ** (-k), 1 / lo ** (-k)


def candidate_energy(r: Fraction, k: int, below: bool, lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    """Bounds for E_star u / (1 + u) below E_star and E_star (1 + 1/u) above it, with u = r pi^k."""
    p_lo, p_hi = power_bounds(lo, hi, k)
    u_lo, u_hi = r * p_lo, r * p_hi
    star_lo, star_hi = SCALE / (hi * hi), SCALE / (lo * lo)
    if below:
        return star_lo * u_lo / (1 + u_lo), star_hi * u_hi / (1 + u_hi)
    return star_lo * (1 + 1 / u_hi), star_hi * (1 + 1 / u_lo)


def nearest_in_box(y: Fraction, limit: int) -> Fraction:
    """The fraction p/q nearest to y with 1 <= p, q <= limit, by trying every q."""
    best_p, best_q, best_num = 1, 1, None
    for q in range(1, limit + 1):
        p = (2 * y.numerator * q + y.denominator) // (2 * y.denominator)
        p = min(max(p, 1), limit)
        # |p/q - y| = num / (q * y.denominator): rank candidates through integers only
        num = abs(p * y.denominator - y.numerator * q)
        if best_num is None or num * best_q < best_num * q:
            best_p, best_q, best_num = p, q, num
    return Fraction(best_p, best_q)


def best_miss(target: Fraction, lo: Fraction, hi: Fraction, limit: int) -> Fraction:
    """Smallest certified relative miss over u = (p/q) pi^k with p, q <= limit and k in EXPONENTS."""
    mid = (lo + hi) / 2
    ratio = target * mid * mid / SCALE
    require(ratio != 1, "target equals the scale")
    below = ratio < 1
    u_wanted = ratio / (1 - ratio) if below else 1 / (ratio - 1)
    best = Fraction(1)
    for k in EXPONENTS:
        wanted = u_wanted / mid ** k if k >= 0 else u_wanted * mid ** (-k)
        # forty decimals are enough to rank candidates; the miss itself is certified below
        wanted = Fraction((wanted * 10 ** 40).__floor__(), 10 ** 40)
        r = nearest_in_box(wanted, limit)
        e_lo, e_hi = candidate_energy(r, k, below, lo, hi)
        best = min(best, max(abs(e_lo - target), abs(e_hi - target)) / target)
    return best


def agreed_floor(lo: Fraction, hi: Fraction, what: str) -> int:
    require(lo.__floor__() == hi.__floor__(), f"{what}: the enclosure does not settle the integer part")
    return lo.__floor__()


def oracle_table(expected: dict) -> dict:
    lo, hi = pi_bounds_bbp()
    star_lo, star_hi = SCALE / (hi * hi), SCALE / (lo * lo)
    bound_lo, bound_hi = (Fraction(s) for s in expected["E_star_MeV_between"])
    require(bound_lo < star_lo and star_hi < bound_hi, "E_star outside the recorded bounds")

    # electron row, x = -1 - c / pi^2 with c = 4/675: E = SCALE c / (pi^2 (pi^2 + c)), decreasing in pi
    c = Fraction(4, 675)
    e_lo = SCALE * c / (hi * hi * (hi * hi + c))
    e_hi = SCALE * c / (lo * lo * (lo * lo + c))
    # proton row, x = pi^2: E = SCALE (pi^2 + 1) / pi^4, decreasing in pi
    p_lo = SCALE * (hi * hi + 1) / hi ** 4
    p_hi = SCALE * (lo * lo + 1) / lo ** 4
    electron_sigmas = agreed_floor((ELECTRON_MEV - e_hi) / ELECTRON_SIGMA, (ELECTRON_MEV - e_lo) / ELECTRON_SIGMA, "electron row")
    proton_sigmas = agreed_floor((PROTON_MEV - p_hi) / PROTON_SIGMA, (PROTON_MEV - p_lo) / PROTON_SIGMA, "proton row")
    require(electron_sigmas == expected["electron_row_miss_in_standard_errors_above"], f"electron row: {electron_sigmas}")
    require(proton_sigmas == expected["proton_row_miss_in_standard_errors_above"], f"proton row: {proton_sigmas}")
    r_lo, r_hi = (Fraction(s) for s in expected["electron_row_over_input_electron_mass_between"])
    require(r_lo < e_lo / ELECTRON_MEV and e_hi / ELECTRON_MEV < r_hi, "electron row over its input")

    # null test with the smallest possible row miss as the bar, and every p, q up to the limit
    bar = (ELECTRON_MEV - e_hi) / ELECTRON_MEV
    targets = [Fraction(t * t * t + 7, 40) for t in range(1, 191)]
    require(len(targets) == expected["null_targets"], "number of null targets")
    misses = [best_miss(t, lo, hi, MAX_INTEGER) for t in targets]
    as_good = sum(m <= bar for m in misses)
    ten_times_better = sum(10 * m <= bar for m in misses)
    no_freedom = sum(best_miss(t, lo, hi, 1) <= bar for t in targets)
    # The verifier tries one fraction per exponent, so a full search can only match
    # more. The two agree today, and a change in either number in either direction is refused.
    require(as_good == expected["null_targets_matched_as_well_as_the_electron_row"], f"full search matched {as_good}")
    require(ten_times_better == expected["null_targets_matched_ten_times_better"], f"full search matched {ten_times_better} ten times better")
    require(no_freedom == 0, f"targets matched with no free integers: {no_freedom}")
    return {
        "pi_formula": "Bailey-Borwein-Plouffe 1997",
        "electron_row_miss_in_standard_errors": electron_sigmas,
        "proton_row_miss_in_standard_errors": proton_sigmas,
        "null_targets": len(targets),
        "full_search_matched_as_well_as_the_electron_row": as_good,
        "full_search_matched_ten_times_better": ten_times_better,
        "matched_with_no_free_integers": no_freedom,
    }


ORACLES = [
    ("A_places_product_formula", oracle_places),
    ("D_curve_zeros", oracle_curves),
    ("I_fitted_table", oracle_table),
]


def main(argv: list[str]) -> int:
    recorded = json.loads((Path(__file__).resolve().parent / "figures.json").read_text(encoding="utf-8"))
    results = {}
    failures = []
    for name, fn in ORACLES:
        try:
            results[name] = fn(recorded[name])
        except OracleError as exc:
            failures.append(f"{name}: {exc}")
    if failures:
        for line in failures:
            sys.stderr.write(f"FAIL {line}\n")
        return 1
    if "--json" in argv:
        sys.stdout.write(json.dumps(results, indent=2, sort_keys=True) + "\n")
    else:
        for name, _ in ORACLES:
            sys.stdout.write(f"PASS {name} (second route)\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
