#!/usr/bin/env python3
"""Exact checks for studies/arithmetic-places-and-pi-unit.

Standard library only. All arithmetic is in int and fractions.Fraction.
No floats, no math module, no true division of ints.

Each check returns a dict of computed figures. main() prints one PASS line
per check and exits 0, or prints FAIL lines and exits 1.
"""
from __future__ import annotations

from fractions import Fraction
import json
import sys


class CheckError(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckError(msg)


# ---------------------------------------------------------------- integers

def gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor(n: int) -> dict[int, int]:
    require(n > 0, "factor needs a positive integer")
    out: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def radical(n: int) -> int:
    r = 1
    for p in factor(n):
        r *= p
    return r


def radical_sieve(limit: int) -> list[int]:
    rad = [1] * (limit + 1)
    for p in range(2, limit + 1):
        if rad[p] == 1:
            for m in range(p, limit + 1, p):
                rad[m] *= p
    return rad


# ------------------------------------------------ A. places and the product formula

def valuation(x: Fraction, p: int) -> int:
    require(x != 0, "valuation of zero")
    v, n, d = 0, abs(x.numerator), x.denominator
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def abs_p(x: Fraction, p: int) -> Fraction:
    """p-adic absolute value: p to the power minus the p-adic valuation."""
    v = valuation(x, p)
    return Fraction(1, p ** v) if v >= 0 else Fraction(p ** (-v), 1)


def primes_of(xs: list[Fraction]) -> list[int]:
    ps: set[int] = set()
    for x in xs:
        if x != 0:
            ps.update(factor(abs(x.numerator)))
            ps.update(factor(x.denominator))
    return sorted(ps)


def local_sizes(point: list[Fraction], extra_primes: tuple[int, ...] = ()) -> dict[str, Fraction]:
    """Size of a projective point at each place: the largest coordinate there."""
    nonzero = [x for x in point if x != 0]
    require(bool(nonzero), "the zero vector is not a projective point")
    sizes = {"real": max(abs(x) for x in nonzero)}
    for p in sorted(set(primes_of(nonzero)) | set(extra_primes)):
        sizes[str(p)] = max(abs_p(x, p) for x in nonzero)
    return sizes


def height(point: list[Fraction], skip: str | None = None, extra_primes: tuple[int, ...] = ()) -> Fraction:
    h = Fraction(1)
    for place, size in local_sizes(point, extra_primes).items():
        if place != skip:
            h *= size
    return h


def check_places() -> dict:
    rationals = [Fraction(a, b) for a in range(-60, 61) for b in range(1, 61) if a != 0]
    for x in rationals:
        prod = abs(x)
        for p in primes_of([x]):
            prod *= abs_p(x, p)
        require(prod == 1, f"product formula fails at {x}")

    points = [
        [Fraction(1), Fraction(8), Fraction(9)],
        [Fraction(3, 4), Fraction(-5, 6), Fraction(7, 10)],
        [Fraction(2), Fraction(59049 * 109), Fraction(6436343)],
        [Fraction(0), Fraction(22, 7), Fraction(-355, 113)],
    ]
    scalars = [Fraction(2), Fraction(-3), Fraction(1, 2), Fraction(10, 21), Fraction(-49, 6), Fraction(113)]
    real_only_moves = 0
    drop_two_moves = 0
    for pt in points:
        base = height(pt)
        for lam in scalars:
            scaled = [lam * x for x in pt]
            lam_primes = tuple(primes_of([lam]))
            require(height(scaled) == base, f"height moved under scaling by {lam}")
            if local_sizes(scaled)["real"] != local_sizes(pt)["real"]:
                real_only_moves += 1
            if height(scaled, skip="2", extra_primes=lam_primes) != height(pt, skip="2", extra_primes=lam_primes):
                drop_two_moves += 1
    require(real_only_moves == len(points) * len(scalars), "the real place alone should move under every scalar used")
    require(drop_two_moves > 0, "dropping the place 2 should break invariance for some scalar")
    return {
        "rationals_checked": len(rationals),
        "points": len(points),
        "scalars": len(scalars),
        "real_place_alone_changes": real_only_moves,
        "all_places_but_2_changes": drop_two_moves,
        "height_of_1_8_9": str(height(points[0])),
    }


# ------------------------------------------------ B. pi as the unit: polynomials and abc

Poly = tuple  # coefficients, lowest degree first, no trailing zeros


def trim(c: list[int]) -> Poly:
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def deg(a: Poly) -> int:
    return len(a) - 1


def padd(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def pderiv(a: Poly) -> Poly:
    return trim([i * a[i] for i in range(1, len(a))])


def primitive(a: Poly) -> Poly:
    g = 0
    for c in a:
        g = gcd(g, c)
    if g == 0:
        return a
    if a[-1] < 0:
        g = -g
    return tuple(c // g for c in a)


def pseudo_rem(a: Poly, b: Poly) -> Poly:
    r = list(a)
    db, lb = deg(b), b[-1]
    while len(r) - 1 >= db and r:
        lead, shift = r[-1], len(r) - 1 - db
        r = [lb * x for x in r]
        for i, bc in enumerate(b):
            r[i + shift] -= lead * bc
        r = list(trim(r))
    return tuple(r)


def pgcd(a: Poly, b: Poly) -> Poly:
    """Greatest common divisor in Q[x], returned as a primitive integer polynomial."""
    a, b = primitive(a), primitive(b)
    while b:
        a, b = b, primitive(pseudo_rem(a, b))
    return a


def deg_rad(a: Poly) -> int:
    """Number of distinct roots over the complex numbers: deg a - deg gcd(a, a')."""
    require(bool(a), "radical of the zero polynomial")
    d = pderiv(a)
    return deg(a) if not d else deg(a) - deg(pgcd(a, d))


def mason_stothers_gap(a: Poly, b: Poly) -> int | None:
    """deg rad(abc) - 1 - max degree, or None if the triple is outside the theorem."""
    c = padd(a, b)
    if not a or not b or not c:
        return None
    if deg(a) <= 0 and deg(b) <= 0 and deg(c) <= 0:
        return None
    if deg(pgcd(a, b)) != 0:
        return None
    return deg_rad(a) + deg_rad(b) + deg_rad(c) - 1 - max(deg(a), deg(b), deg(c))


def all_polys(max_deg: int, bound: int) -> list[Poly]:
    out: list[Poly] = []

    def rec(prefix: list[int]) -> None:
        if len(prefix) == max_deg + 1:
            p = trim(list(prefix))
            if p:
                out.append(p)
            return
        for c in range(-bound, bound + 1):
            rec(prefix + [c])

    rec([])
    return sorted(set(out))


def abc_hits(limit: int) -> tuple[int, tuple[int, int, int, int]]:
    """Coprime a < b with a + b = c < limit and rad(abc) < c. Also the hit with the best quality."""
    rad = radical_sieve(limit)
    count = 0
    best = (1, 2, 3, 6)
    for c in range(3, limit):
        rc = rad[c]
        if 2 * rc >= c:
            continue
        for a in range(1, (c + 1) // 2):
            ra = rad[a]
            if ra * rc >= c:
                continue
            r = ra * rad[c - a] * rc
            if r < c and gcd(a, c) == 1:
                count += 1
                # quality log c / log r, compared without logarithms
                if log_ratio_greater(c, r, best[2], best[3]):
                    best = (a, c - a, c, r)
    return count, best


def log_ratio_greater(c1: int, r1: int, c2: int, r2: int) -> bool:
    """Is log(c1)/log(r1) > log(c2)/log(r2)? Exact, by a continued-fraction style descent."""
    # Compare log(c1)*log(r2) with log(c2)*log(r1) through rational brackets of
    # log(c)/log(r), found by comparing integer powers.
    def bracket(c: int, r: int, depth: int) -> tuple[Fraction, Fraction]:
        lo, hi = Fraction(0), Fraction(64)
        for q in range(1, depth + 1):
            p = (lo * q).__floor__()
            while c ** q >= r ** (p + 1):
                p += 1
            lo = max(lo, Fraction(p, q))
            hi = min(hi, Fraction(p + 1, q))
        return lo, hi

    for depth in (8, 16, 32, 64, 128):
        lo1, hi1 = bracket(c1, r1, depth)
        lo2, hi2 = bracket(c2, r2, depth)
        if lo1 > hi2:
            return True
        if hi1 <= lo2:
            return False
    return False


def check_pi_unit_polynomials() -> dict:
    polys = all_polys(3, 2)
    checked = tight = 0
    for i, a in enumerate(polys):
        for b in polys[i:]:
            gap = mason_stothers_gap(a, b)
            if gap is None:
                continue
            require(gap >= 0, f"Mason-Stothers fails for {a} + {b}")
            checked += 1
            tight += gap == 0

    # control: without coprimality the inequality fails (x^2 + x^2 = 2x^2)
    x2 = (0, 0, 1)
    control_gap = deg_rad(pmul(pmul(x2, x2), padd(x2, x2))) - 1 - 2
    require(control_gap < 0, "the non-coprime control should violate the inequality")

    # the same identity x + 1 = (x + 1), read as polynomials and then at x = 8
    gap_poly = mason_stothers_gap((0, 1), (1,))
    require(gap_poly == 0, "x + 1 = (x+1) should be tight")
    require(radical(1 * 8 * 9) == 6 and 6 < 9, "1 + 8 = 9 should be an abc hit")

    counts = {}
    best = None
    for limit in (100, 1000, 10000):
        n, best = abc_hits(limit)
        counts[str(limit)] = n
    require(counts == {"100": 6, "1000": 31, "10000": 120}, f"abc hit counts differ from the published table: {counts}")
    require(best == (1, 4374, 4375, 210), f"unexpected best hit below 10^4: {best}")

    # Reyssat's triple 2 + 3^10 * 109 = 23^5, the best quality known
    a, b, c = 2, 3 ** 10 * 109, 23 ** 5
    require(a + b == c and gcd(a, b) == 1, "Reyssat triple arithmetic")
    r = radical(a * b * c)
    require(r == 2 * 3 * 23 * 109 == 15042, "Reyssat radical")
    require(c ** 100 > r ** 162 and c ** 100 < r ** 163, "Reyssat quality should lie in (1.62, 1.63)")

    # the archive's claimed bound at epsilon = 1 is c <= 2^2^2^90 * rad^2;
    # this triple already has c < rad^2, so it cannot test that constant
    require(c < r ** 2, "Reyssat's triple has c < rad^2")
    return {
        "polynomial_box": "degree <= 3, coefficients in [-2, 2]",
        "polynomial_triples_checked": checked,
        "polynomial_triples_tight": tight,
        "polynomial_violations": 0,
        "integer_hits_below": counts,
        "best_hit_below_10000": list(best),
        "reyssat": {"a": a, "b": b, "c": c, "rad": r, "quality_between": ["162/100", "163/100"]},
    }


# ------------------------------------------------ pi enclosure

def arctan_inv_bounds(q: int, terms: int) -> tuple[Fraction, Fraction]:
    """Bounds for arctan(1/q) from the alternating series; terms must be even."""
    require(terms % 2 == 0 and terms >= 2, "need an even number of terms")
    s = Fraction(0)
    partial = []
    for k in range(terms + 1):
        t = Fraction(1, (2 * k + 1) * q ** (2 * k + 1))
        s = s + t if k % 2 == 0 else s - t
        partial.append(s)
    # sums ending on a subtracted term are below the limit, on an added term above
    return partial[terms - 1], partial[terms]


def round_out(lo: Fraction, hi: Fraction, digits: int) -> tuple[Fraction, Fraction]:
    scale = 10 ** digits
    return Fraction((lo * scale).__floor__(), scale), Fraction((hi * scale).__ceil__(), scale)


def pi_bounds_machin(digits: int = 90) -> tuple[Fraction, Fraction]:
    lo5, hi5 = arctan_inv_bounds(5, 140)
    lo239, hi239 = arctan_inv_bounds(239, 44)
    return round_out(16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239, digits)


def pi_bounds_stormer(digits: int = 90) -> tuple[Fraction, Fraction]:
    """Independent formula: pi = 24 atan(1/8) + 8 atan(1/57) + 4 atan(1/239)."""
    lo8, hi8 = arctan_inv_bounds(8, 110)
    lo57, hi57 = arctan_inv_bounds(57, 56)
    lo239, hi239 = arctan_inv_bounds(239, 44)
    return round_out(24 * lo8 + 8 * lo57 + 4 * lo239, 24 * hi8 + 8 * hi57 + 4 * hi239, digits)


def check_pi_enclosure() -> dict:
    lo, hi = pi_bounds_machin()
    lo2, hi2 = pi_bounds_stormer()
    require(lo < hi and lo2 < hi2, "empty enclosure")
    require(max(lo, lo2) <= min(hi, hi2), "the two enclosures of pi do not overlap")
    width = hi - lo
    require(width < Fraction(1, 10 ** 80), "enclosure too wide")
    require(Fraction(314159265358979, 10 ** 14) < lo and hi < Fraction(314159265358980, 10 ** 14), "pi digits")
    return {"width_below": "1e-80", "formulas": ["Machin 1706", "Stormer 1896"]}


# ------------------------------------------------ C. base pi

def base_pi_digits(x: Fraction, frac_digits: int, pi_lo: Fraction, pi_hi: Fraction) -> tuple[list[int], list[int]]:
    """Greedy expansion of x > 0 in base pi. Every digit is certified by interval arithmetic."""
    require(x > 0, "need a positive number")
    top = 0
    while pi_hi ** (top + 1) <= x:
        top += 1
    require(x < pi_lo ** (top + 1), "cannot certify the leading power")
    r_lo = r_hi = x
    head: list[int] = []
    tail: list[int] = []
    for j in range(top, -frac_digits - 1, -1):
        if j >= 0:
            p_lo, p_hi = pi_lo ** j, pi_hi ** j
        else:
            p_lo, p_hi = 1 / pi_hi ** (-j), 1 / pi_lo ** (-j)
        d = (r_lo / p_hi).__floor__()
        require(d == (r_hi / p_lo).__floor__(), f"digit at power {j} is not certified")
        require(0 <= d <= 3, f"digit {d} out of range")
        r_lo, r_hi = r_lo - d * p_hi, r_hi - d * p_lo
        (head if j >= 0 else tail).append(d)
    require(r_lo >= -Fraction(1, 10 ** 60), "negative remainder")
    return head, tail


def unit_expansion(frac_digits: int, pi_lo: Fraction, pi_hi: Fraction) -> list[int]:
    """Digits t_1 t_2 ... with 1 = sum t_k / pi^k, greedy on the fractional places only."""
    r_lo = r_hi = Fraction(1)
    out: list[int] = []
    for _ in range(frac_digits):
        r_lo, r_hi = r_lo * pi_lo, r_hi * pi_hi
        d = r_lo.__floor__()
        require(d == r_hi.__floor__(), "unit expansion digit not certified")
        out.append(d)
        r_lo, r_hi = r_lo - d, r_hi - d
    return out


def fmt(head: list[int], tail: list[int]) -> str:
    return "".join(map(str, head)) + "." + "".join(map(str, tail))


EXPECTED_BASE_PI = {
    4: "10.220122021121110301000010110010",
    5: "11.220122021121110301000010110010",
    7: "20.202112002100000030020121222100",
    10: "100.010221222211211220011112102012",
}
EXPECTED_UNIT = "301102111002022113000102000210"


def check_base_pi() -> dict:
    lo, hi = pi_bounds_machin()
    digits = 30
    table = {}
    for n in range(1, 11):
        head, tail = base_pi_digits(Fraction(n), digits, lo, hi)
        table[n] = fmt(head, tail)
    for n in (1, 2, 3):
        require(table[n] == f"{n}." + "0" * digits, f"{n} should be a single digit")
    for n in range(4, 11):
        require(any(c != "0" for c in table[n].split(".")[1]), f"{n} should have fractional digits")
    for n, s in EXPECTED_BASE_PI.items():
        require(table[n][: len(s)] == s, f"base-pi digits of {n}: got {table[n]}")

    # the digits of 4, 5, 6 agree after the point, and so do those of 7, 8, 9
    for group in ((4, 5, 6), (7, 8, 9)):
        require(len({table[n].split(".")[1] for n in group}) == 1, f"shared tail in {group}")

    # a second name for 1: digits after the point only
    unit = unit_expansion(digits, lo, hi)
    require("".join(map(str, unit)) == EXPECTED_UNIT, f"unit expansion: {''.join(map(str, unit))}")
    s_lo = sum(d / hi ** (k + 1) for k, d in enumerate(unit))
    s_hi = sum(d / lo ** (k + 1) for k, d in enumerate(unit))
    require(s_hi <= 1 + Fraction(1, 10 ** 60), "second name overshoots 1")
    require(s_lo >= 1 - 1 / lo ** digits, "second name too far below 1")
    return {
        "digits_certified_per_number": digits,
        "expansions": {str(n): table[n] for n in range(1, 11)},
        "second_name_for_1": "0." + "".join(map(str, unit)),
        "sum_2_plus_2": table[4],
    }


# ------------------------------------------------ D. curves over finite fields

def check_curve_zeros() -> dict:
    primes = [p for p in range(5, 62) if is_prime(p)]
    curves = 0
    report = {}
    for p in primes:
        chi = [-1] * p
        chi[0] = 0
        for x in range(1, p):
            chi[x * x % p] = 1
        seen: set[int] = set()
        for a in range(p):
            for b in range(p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                t = -sum(chi[(x * x * x + a * x + b) % p] for x in range(p))
                # numerator of the zeta function is 1 - t T + p T^2 with T = p^(-s)
                require(t * t < 4 * p, f"Hasse bound fails for p={p}, a={a}, b={b}")
                seen.add(t)
                curves += 1
        allowed = {t for t in range(-2 * p, 2 * p + 1) if t * t < 4 * p}
        require(seen == allowed, f"not every allowed trace occurs for p={p}")
        report[str(p)] = len(allowed)
    return {
        "primes": [primes[0], primes[-1]],
        "curves_checked": curves,
        "violations": 0,
        "every_trace_in_hasse_interval_occurs": True,
        "traces_per_prime": report,
    }


# ------------------------------------------------ E. pi in the denominator

def bernoulli(n_max: int) -> list[Fraction]:
    b = [Fraction(0)] * (n_max + 1)
    b[0] = Fraction(1)
    for m in range(1, n_max + 1):
        acc = Fraction(0)
        binom = 1
        for k in range(m):
            acc += binom * b[k]
            binom = binom * (m + 1 - k) // (k + 1)
        b[m] = -acc / (m + 1)
    return b


def zeta_over_pi_power(k: int, b: list[Fraction]) -> Fraction:
    """Euler: zeta(2k) / pi^(2k) = |B_2k| 2^(2k-1) / (2k)!"""
    fact = 1
    for i in range(2, 2 * k + 1):
        fact *= i
    return abs(b[2 * k]) * 2 ** (2 * k - 1) / fact


def check_pi_denominator() -> dict:
    lo, hi = pi_bounds_machin()
    b = bernoulli(12)
    ratios = {k: zeta_over_pi_power(k, b) for k in range(1, 7)}
    expected = {1: Fraction(1, 6), 2: Fraction(1, 90), 3: Fraction(1, 945), 4: Fraction(1, 9450),
                5: Fraction(1, 93555), 6: Fraction(691, 638512875)}
    require(ratios == expected, f"zeta(2k)/pi^2k: {ratios}")

    n_terms = 400
    widths = {}
    for k in (1, 2, 3):
        s = 2 * k
        partial = sum(Fraction(1, n ** s) for n in range(1, n_terms + 1))
        tail_lo = Fraction(1, (s - 1) * (n_terms + 1) ** (s - 1))
        tail_hi = Fraction(1, (s - 1) * n_terms ** (s - 1))
        require(partial + tail_lo <= ratios[k] * lo ** s, f"zeta({s}) lower sandwich")
        require(ratios[k] * hi ** s <= partial + tail_hi, f"zeta({s}) upper sandwich")
        widths[str(s)] = str(tail_hi - tail_lo)

    # deleting the Euler factor at the prime 2 from zeta(2) gives the odd sum, pi^2 / 8
    odd_ratio = (1 - Fraction(1, 4)) * ratios[1]
    require(odd_ratio == Fraction(1, 8), "odd Basel ratio")
    j_terms = 400
    odd_partial = sum(Fraction(1, (2 * j + 1) ** 2) for j in range(j_terms + 1))
    require(odd_partial + Fraction(1, 2 * (2 * j_terms + 3)) <= odd_ratio * lo ** 2, "odd Basel lower sandwich")
    require(odd_ratio * hi ** 2 <= odd_partial + Fraction(1, 2 * (2 * j_terms + 1)), "odd Basel upper sandwich")
    return {
        "zeta_2k_over_pi_2k": {str(2 * k): str(v) for k, v in ratios.items()},
        "sandwich_terms": n_terms,
        "sandwich_widths": widths,
        "odd_basel_over_pi_2": str(odd_ratio),
    }


# ------------------------------------------------ F. an expansion with no base

EXPECTED_CF = [3, 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2]


def continued_fraction(lo: Fraction, hi: Fraction, terms: int) -> list[int]:
    out: list[int] = []
    for _ in range(terms):
        a = lo.__floor__()
        require(a == hi.__floor__(), "partial quotient not certified")
        out.append(a)
        lo, hi = 1 / (hi - a), 1 / (lo - a)
    return out


def check_continued_fraction() -> dict:
    lo, hi = pi_bounds_machin()
    cf = continued_fraction(lo, hi, len(EXPECTED_CF))
    require(cf == EXPECTED_CF, f"continued fraction of pi: {cf}")
    # the convergent 355/113 beats the generic bound 1/q^2 by the next partial quotient, 292
    q = 113
    err_hi = max(abs(lo - Fraction(355, q)), abs(hi - Fraction(355, q)))
    require(err_hi < Fraction(1, 292 * q * q), "355/113 error bound")
    require(min(abs(lo - Fraction(355, q)), abs(hi - Fraction(355, q))) > Fraction(1, 294 * q * q), "355/113 lower bound")
    return {"partial_quotients": cf, "convergent": "355/113", "error_between": ["1/(294*113^2)", "1/(292*113^2)"]}


CHECKS = [
    ("pi_enclosure", check_pi_enclosure),
    ("A_places_product_formula", check_places),
    ("B_pi_unit_polynomial_abc", check_pi_unit_polynomials),
    ("C_base_pi", check_base_pi),
    ("D_curve_zeros", check_curve_zeros),
    ("E_pi_denominator", check_pi_denominator),
    ("F_continued_fraction", check_continued_fraction),
]


def run_all() -> tuple[dict, list[str]]:
    results: dict = {}
    failures: list[str] = []
    for name, fn in CHECKS:
        try:
            results[name] = fn()
        except CheckError as exc:
            failures.append(f"{name}: {exc}")
    return results, failures


def main(argv: list[str]) -> int:
    results, failures = run_all()
    if failures:
        for line in failures:
            sys.stderr.write(f"FAIL {line}\n")
        return 1
    if "--json" in argv:
        sys.stdout.write(json.dumps(results, indent=2, sort_keys=True) + "\n")
    else:
        for name, _ in CHECKS:
            sys.stdout.write(f"PASS {name}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
