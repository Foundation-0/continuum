#!/usr/bin/env python3
"""Independent exact checks. With --package, also verify the eight listed files."""
import sys
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import re


def demand(ok, label):
    if not ok:
        raise ValueError(label)


def cell_envelopes():
    """Use all corners of *closed* magnitude cells, including both copies of a seam."""
    count = 0
    for base, depth in ((2, 1), (2, 6), (3, 4), (5, 3), (11, 2)):
        q = base ** depth
        limit = q*q - (q-1)**2
        peak = 0
        for i, j in product(range(q), repeat=2):
            low = i*j
            top = (i+1)*(j+1)
            demand(top-low == 1+i+j <= limit, "bilinear envelope")
            for a, b in ((i, j), (i+1, j), (i, j+1), (i+1, j+1)):
                demand(low <= a*b <= top, "cell corners")
                count += 1
            peak = max(peak, top-low)
        demand(peak == limit == 2*q-1, "one smaller fails at the clipped corner")
    return count


def columns(values, base, depth):
    # Generate digits from the left by long division on the fractional input.
    state = [abs(x) for x in values]
    demand(all(x <= 1 for x in state), "normalisation")
    for _ in range(depth):
        line = []
        for j, x in enumerate(values):
            state[j] *= base
            d = min(base-1, int(state[j]))
            state[j] -= d
            line.append(-d if x < 0 else d)
        yield line


def recover(word, width):
    sign = 1 << (width-1)
    return (word ^ sign) - sign


def split_inner(xs, ys, base, depth, width):
    n = len(xs)
    demand(n == len(ys) and depth > 0 and base >= 2, "shape")
    mask = (1 << width) - 1
    demand(2*n*(base-1)**2 <= mask, "ambiguous word")
    # Evaluate each cross-term by a difference of products in the word ring.
    # (a+b)*b - b*b = a*b even if the two terms wrap separately.
    right = list(columns(ys, base, depth))
    whole = 0
    # Independently accumulate the weighted terms in the smallest fitting word
    # from the published widths, retaining the arbitrary precision comparison.
    limit = n*(base**depth-1)**2
    wide = next((w for w in (32, 64, 128) if 2*limit < 1 << w), None)
    modulus = (1 << wide) if wide else 1
    residue = 0
    power = depth-1
    for row in columns(xs, base, depth):
        part = 0
        for bpos, col in enumerate(right):
            v = 0
            for a, b in zip(row, col):
                v = (v + (((a+b)*b) & mask) - ((b*b) & mask)) & mask
            signed = recover(v, width)
            demand(signed == sum(map(int.__mul__, row, col)), "incorrect lift")
            part = base*part + signed
            residue += signed * pow(base, power+depth-1-bpos, modulus)
            residue %= modulus
        whole = base*whole + part
        power -= 1
    demand(abs(whole) <= limit, "wide coefficient bound")
    if wide:
        demand(recover(residue, wide) == whole, "wide lift")
    q = base**depth
    return F(whole, q*q)


def inner_trials():
    checks = 0
    for width in (32, 64, 128):
        mid = 1 << (width-1)
        # Both extreme signs have exactly the same representation at equality.
        demand(recover(mid, width) == -mid and (-mid) % (2*mid) == mid, "sign boundary")
        for base in (2, 128, 256, 65536):
            sq = (base-1)**2
            last, rest = divmod(mid-1, sq)
            demand(0 <= rest < sq and last*sq < mid <= (last+1)*sq, "capacity")
            for sign in (-1, 1):
                exact = sign * last * sq
                demand(recover(exact % (2*mid), width) == exact, "last admissible dot")
            demand(recover(((last+1)*sq) % (2*mid), width) != (last+1)*sq, "overflow")
        for n in (0, 1, 2, 9, 37):
            for base, depth in ((2, 4), (3, 3), (128, 9), (1+isqrt((mid-1)//max(1, n)), 3)):
                q = base**depth
                bound = n*(F(2, q)-F(1, q*q))
                # Full magnitude, interior grid, and non-dyadic signed cancellation.
                for denom in (1, q, q*13):
                    magnitudes = [F(1) if denom == 1 else
                                  F(((j+1)*1234567) % denom, denom) for j in range(n)]
                    left = [(-1)**(i % 3)*x if denom > 1 else x
                            for i, x in enumerate(magnitudes)]
                    for s in (1, -1):
                        right = [s*x for x in reversed(magnitudes)]
                        out = split_inner(left, right, base, depth, width)
                        direct = sum((x*y for x, y in zip(left, right)), F(0))
                        def ideal(z):
                            return max(1-q, min(q-1, int(q*z)))
                        integer = sum(ideal(x)*ideal(y) for x, y in zip(left, right))
                        demand(q*q*out == integer, "Horner evaluation")
                        demand(abs(out-direct) <= bound, "entry error")
                        if denom == q:
                            demand(out == direct, "grid equality")
                        if denom == 1:
                            demand(s*(direct-out) == bound, "sharp endpoint")
                        checks += 1
    # An absolute bound alone cannot discharge the original relative requirement.
    tiny = [F(1, 8)]
    demand(split_inner(tiny, tiny, 2, 2, 32) == 0 and
           F(21, 20)*F(1, 2**53)*tiny[0]**2 < tiny[0]**2, "relative contract")
    # A small digit bound alone permits complete loss of a wide reconstruction.
    largest = F(2**32-1, 2**32)
    exact = split_inner([largest], [largest], 2, 32, 32)
    demand(exact == largest**2 and int(exact*2**64) % 2**32 == 1,
           "short recombination loses the high bits")
    return checks


def cleared_bound():
    # Test the actual quantified inequalities without assuming that signed
    # approximants are truncations. The extreme residuals need not have the
    # sign of the represented digit polynomial.
    trials = 0
    for q, d in ((2, 1), (3, 4), (8, 5), (9, 7)):
        choices = [(z, r) for z in range(1-q, q) for r in range(-d, d+1)]
        bound = (2*q-1)*d*d
        peak = 0
        for (a, r), (b, t) in product(choices, repeat=2):
            x, y = a*d+r, b*d+t
            error = x*y-a*b*d*d
            demand(abs(y) <= q*d and abs(r*y) <= q*d*d, "right operand")
            demand(abs(a*d*t) <= (q-1)*d*d, "decoded operand")
            demand(error == r*y+a*d*t and abs(error) <= bound, "cleared bound")
            peak = max(peak, abs(error))
            trials += 1
        demand(peak == bound, "attained integer error")
    # Normalisation at the extremes of the binary64 lattice.
    for v in (F(1, 2**1074), F((2**53-1)*2**971)):
        numerator = v * 2**2098 / 2**1024
        demand(numerator.denominator == 1 and 1 <= numerator < 2**2098, "lattice")
    # Check both published capacities and the end-to-end physical scale.
    for n, bits, k, narrow, wide in ((128, 15, 4, 64, 128), (2**24, 30, 70, 128, 4256)):
        q = 1 << (bits*k)
        demand(2*n*((1 << bits)-1)**2 < 1 << narrow, "example digit width")
        demand(2*n*(q-1)**2 < 1 << wide, "example reconstructed width")
    limb = 1 << 32
    demand((limb-1)**2+2*(limb-1) == limb**2-1 and limb**133 == 2**4256,
           "carry and storage")
    inputs = (F(-1, 2**1074), F(1), F((2**53-1)*2**971))
    scaled = tuple(z / 2**1024 for z in inputs)
    out = split_inner(scaled, scaled, 2**30, 70, 128)
    numerator = out * 2**4200
    demand(numerator.denominator == 1 and
           numerator / 2**2152 == sum(z*z for z in inputs), "physical reconstruction")
    return trials


def elimination():
    # Measure H in ticks of 2^-56. The binary64 spacing on [1,2) is 16 ticks.
    d = 1 << 56
    off = d + 3*(1 << 28)
    c = d + 3*(1 << 29) + 16
    square, rem = divmod(off*off, d)
    demand(rem == 0 and d < off < square < c < 2*d, "binade")
    demand(off % 16 == c % 16 == 0 and c-square == 7, "exact data")
    demand(c-16 < square < c and c-square < square-(c-16), "nearest rounds up")
    demand((c-c, c-(c-16)) == (0, 16), "outward residual")
    # A block of diag(-1,H) after imposing the actual first-coordinate constraint.
    # Check the inverse shear by matrix congruence, including failed controls.
    shear = ((1, -F(off, d)), (0, 1))

    def multiply(a, b):
        return tuple(tuple(sum(x*y for x, y in zip(row, col))
                           for col in zip(*b)) for row in a)

    for shift, expected in ((-8, -1), (-7, 0), (-1, 6), (0, 7), (1, 8)):
        h = ((1, F(off, d)), (F(off, d), F(c+shift, d)))
        transformed = multiply(tuple(zip(*shear)), multiply(h, shear))
        demand(transformed == ((1, 0), (0, F(expected, d))), "pivot signature")
        # A strict lower bound in the original coordinates from Sylvester's test.
        delta = F(2, d)
        test = (1-delta)*(h[1][1]-delta) - h[1][0]**2
        demand((test > 0) == (shift >= -1), "Euclidean coercivity")
    demand(2**2 < c-square-1 <= c-square+1 < 3**2, "root enclosure in units of 2^-28")
    sharp_trace = F(6, d+c+1)
    demand(sharp_trace > F(2, d), "trace estimate")
    for end in (c-1, c+1):
        demand((1-sharp_trace)*(F(end, d)-sharp_trace) > F(off, d)**2,
               "lower eigenvalue at endpoints")
    demand(30+33+1 == 64 and 29 < 30, "trial accounting")


def symmetric_boxes():
    # Compare the reduced sign test with all 64 corners for 3-by-3 boxes.
    # Entries are stored in order 11,22,33,12,13,23.
    def pd(t):
        a, b, c, f, g, h = t
        return (a > 0 and a*b > f*f and
                a*b*c + 2*f*g*h > a*h*h + b*g*g + c*f*f)

    counts = [0, 0]
    missed = 0
    for x, y, z in product((-2, 0, 2), repeat=3):
        for scale in range(2, 10):
            centre = (scale, scale+1, scale+2, x, y, z)
            radius = (1, 2, 1, 1, 2, 1)

            def test(signs):
                return pd(tuple(a-b*t for a, b, t in zip(centre, radius, signs)))

            full = [test(w) for w in product((-1, 1), repeat=6)]
            few = [test((1, 1, 1, i, j, i*j)) for i, j in product((-1, 1), repeat=2)]
            demand(all(full) == all(few), "sign box")
            counts[all(full)] += 1
            missed += few[-1] and not all(full)
    demand(min(counts) > 0 and missed > 0, "both outcomes and one-vertex failure")
    return sum(counts)


def observations():
    # Determine the least low-bit count by comparing histories of every hidden
    # representative at x=0. Other starting x translate every history equally.
    trials = 0
    for m in range(1, 6):
        modulus = 1 << m
        for word in product((-2, 0, 1, 4), repeat=3):
            prefix = (word[0], word[0]+word[1], sum(word))
            for path in (False, True):
                coeff = prefix if path else prefix[-1:]
                histories = [tuple(a*y % modulus for a in coeff) for y in range(modulus)]
                for r in range(m+1):
                    if all(histories[y] == histories[y % (1 << r)] for y in range(modulus)):
                        break
                terms = word if path else (sum(word),)
                valuation = min((a & -a).bit_length()-1 if a else m for a in terms)
                demand(r == max(0, m-valuation), "projected register")
                trials += 1
    # A combination orthogonal both to summation and to the Laplacian readout.
    # The common factor (2 pi)^2 is omitted from the second measurement.
    v = (5, -8, 3)
    demand(sum(v) == sum(j*j*a for j, a in enumerate(v, 1)) == 0 and any(v),
           "invisible solenoidal shear")
    return trials


def reported_errors():
    # Three significant figures rounded upwards. Column assignments are audited
    # against the printed table, not inferred from flattened token offsets.
    entries = ((194, 17), (242, 31), (819, 30), (308, 18),
               (173, 19), (118, 19), (117, 19))
    for digits, power in entries:
        lower, upper = (digits-1)*10**power, digits*10**power
        demand(F(51, 10) < lower < upper, "display interval")
    # For a normal exact result m*2^e the error measured in u is 2*ulp_error/m.
    for a in (F(3), F(5), F(31, 10), F(51, 10)):
        ulps = a/2
        for m in (F(1), F(3, 2), 2-F(1, 2**52)):
            demand(ulps < 2*ulps/m <= a, "normal conversion")
        demand(2*(ulps+F(1, 100)) > a, "lower binade edge")
    unit = F(1, 2**53)
    for steps, budget in ((1, F(31, 10)), (2, F(51, 10))):
        converted = (1+unit)*(1+2*steps*unit)-1
        demand((2*steps+1)*unit < converted < budget*unit, "rounded result reference")
    eta = F(1, 2**1074)
    demand(F(1, 2**538)**2 == eta/4 and abs(-eta-eta/4) < 3*eta/2,
           "a magnitude check can miss a wrong sign")
    radius_input = F(27*2**53+1, 31*2**53)
    excess = 20*radius_input/(1-radius_input)-135
    demand(excess == F(155, 4*2**53-1) < F(1, 2**46), "rounded support")
    demand((131056//128)*128*(128**2) == 2145386496 < 2**31, "signed byte partial sum")
    demand(2*(40100+699616+96) == 1479624, "exception counts")
    # The normal conversion fails on the smallest subnormal.
    demand(F(1, 2**1074) > F(51, 10)*F(1, 2**53)*F(1, 2**1074), "subnormal")
    demand(11+6+91 == 108 and 442225+790561+403341 == 1636127 and
           8507446086618+2471333260560+1201180009512 == 12179959356690, "replay totals")


def package():
    root = Path(__file__).resolve().parent
    names = {Path(__file__).name, "ArithModelOzakiClosure.lean",
             "verify_buckmaster_tomography.py", "BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md",
             "BUCKMASTER_TOMOGRAPHY_ADVERSARIAL_AUDIT.md", "RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md",
             "BUCKMASTER_TOMOGRAPHY_RECEIPT.md", "README.md"}
    records = (root / "SHA256SUMS.txt").read_bytes().decode("ascii").splitlines()
    for record in records:
        digest, sep, filename = record.partition("  ")
        demand(sep and filename in names, "manifest entry, duplicate or path")
        names.remove(filename)
        p = root / filename
        demand(not p.is_symlink() and p.is_file(), "regular file")
        data = p.read_bytes()
        demand(data and sha256(data).hexdigest() == digest, "manifest digest")
        if p.suffix == ".lean":
            code = data.decode()
            demand(not re.search(r"sorry|admit|axiom|native_decide|unsafe", code), "source token")
            demand(digest == LEAN_PIN, "reviewed Lean source")
    demand(not names, "missing manifest entries")


LEAN_PIN = "fa145782bf37f95b3964c427ea062fe2fc6a6f4a988c38c286780fc29941aa0f"


def main():
    demand(sys.argv[1:] in ([], ["--package"]), "usage: script [--package]")
    print("Closed-cell corners", cell_envelopes())
    print("Signed modular dot checks", inner_trials())
    print("Signed residual pairs", cleared_bound())
    elimination()
    print("Symmetric boxes", symmetric_boxes())
    print("Register observations", observations())
    reported_errors()
    print("Exact congruence, rounding, thresholds and replay totals passed")
    if sys.argv[1:]:
        package()
        print("Eight manifest entries and reviewed Lean source passed")


if __name__ == "__main__":
    main()
