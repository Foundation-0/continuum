"""Exact, offline regression checks. Only the sibling Lean source is read."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import lcm
from pathlib import Path
import re


class Rejection(ValueError):
    pass


def check(ok, msg):
    if not ok:
        raise Rejection(msg)


def rejects(action, reason):
    try:
        action()
    except Rejection as exc:
        check(str(exc) == reason, "wrong rejection")
        return
    raise Rejection("mutation accepted " + reason)


def split(x, base, k):
    check(abs(x) <= 1, "unnormalised")
    q = base**k
    z = min(q - 1, int(abs(x) * q))
    digits = []
    for _ in range(k):
        z, digit = divmod(z, base)
        digits.append(-digit if x < 0 else digit)
    check(z == 0, "overflow in split")
    return digits


def centre(r, width):
    h = 1 << (width - 1)
    return (r + h) % (2*h) - h


def error(n, k, base):
    q = base**k
    return F(n * (2*q - 1), q*q)


def capacity(n, base, width):
    check(width in (32, 64, 128) and base >= 2, "word")
    check(n * (base - 1)**2 < 1 << (width - 1), "capacity")


def ozaki(xs, ys, base, k, width, omit=None):
    n = len(xs)
    check(len(ys) == n and k >= 1, "shape")
    capacity(n, base, width)
    q = base**k
    left, right = [[split(t, base, k) for t in v] for v in (xs, ys)]

    def reconstruct(raw, digits):
        z = [sum(d * base**a for a, d in enumerate(row)) for row in digits]
        for t, u in zip(raw, z):
            check(abs(u) < q and abs(t*q - u) <= 1, "resolution")
            if (t*q).denominator == 1 and abs(t) < 1:
                check(t*q == u, "exact grid")
        return z

    x, y = reconstruct(xs, left), reconstruct(ys, right)
    mask = (1 << width) - 1
    num = 0
    wide = 32 * max(1, (1 + (n*(q-1)**2).bit_length() + 31)//32)
    wide_mask = (1 << wide)-1
    residue = 0
    for a, b in product(range(k), repeat=2):
        if (a, b) == omit:
            continue
        r = 0
        for i in range(n):
            r = (r + ((left[i][a] * right[i][b]) & mask)) & mask
        c = centre(r, width)
        check(c == sum(left[i][a] * right[i][b] for i in range(n)), "lift")
        num += c * base**(a+b)
        residue = (residue + c * pow(base, a+b, wide_mask+1)) & wide_mask
    check(centre(residue, wide) == num, "wide recovery")
    check(num == sum(s*t for s, t in zip(x, y)), "cross terms")
    check(abs(num) <= n*(q-1)**2, "accumulator")
    exact = sum((s*t for s, t in zip(xs, ys)), F(0))
    approx = F(num, q*q)
    check(abs(exact - approx) <= error(n, k, base), "enclosure")
    return exact, approx


def limb_madd(acc, x, y, count):
    # Base 2^32 schoolbook multiplication and addition in 64-bit temporaries.
    radix = 1 << 32
    mask = radix-1
    a = [(acc >> (32*i)) & mask for i in range(count)]
    for i in range(count):
        carry = 0
        for j in range(count-i):
            t = a[i+j] + carry + ((x >> (32*i)) & mask)*((y >> (32*j)) & mask)
            check(0 <= t < 1 << 64, "limb overflow")
            carry, a[i+j] = divmod(t, radix)
    return sum(t << (32*i) for i, t in enumerate(a))


def test_ozaki():
    for length in (1, 2, 4, 8):
        m = 1 << (32*length)
        for a, x, y in product((0, -1, 1, m-1, m//2+3, 2**65-1), repeat=3):
            check(limb_madd(a, x, y, length) == (a+x*y) % m, "limb product")

    count = 0
    grid = [F(i, 8) for i in range(-8, 9)]
    for w in (32, 64, 128):
        h = 1 << (w-1)
        for base in (2, 256, 65536):
            limit = (h - 1) // (base-1)**2
            capacity(limit, base, w)
            rejects(lambda: capacity(limit+1, base, w), "capacity")
        check(centre(h, w) == -h and centre(h-1, w) == h-1, "signed boundary")
        for base, k in ((2, 1), (2, 3), (3, 2), (256, 8)):
            for s, t in product(grid, repeat=2):
                ozaki([s], [t], base, k, w)
                count += 1
            for v in ([], [F(1)]*11, grid, [F(2, 7), F(-5, 11), F(3, 5)]):
                ozaki(v, list(reversed(v)), base, k, w)
                count += 1
            a, b = ozaki([F(-1)]*7, [F(1)]*7, base, k, w)
            check(b-a == error(7, k, base), "sharp endpoint")
            count += 1
    rejects(lambda: ozaki([F(1, 4)], [F(1, 2)], 2, 2, 32, omit=(0, 1)), "cross terms")
    rejects(lambda: ozaki([F(3, 2)], [F(0)], 2, 1, 32), "unnormalised")
    # Every binary64 value lies on this normalised dyadic grid.
    peak = F(((1 << 53) - 1) << 971, 1 << 1024)
    tiny = F(1, 1 << 2098)
    a, b = ozaki([peak, tiny, -peak], [peak, tiny, peak], 2**30, 70, 128)
    check(a == b == tiny**2, "full dynamic range")
    return count + 1


U, ETA = F(1, 1 << 53), F(1, 1 << 1074)


def pow2(e):
    return F(1 << e) if e >= 0 else F(1, 1 << -e)


def rn(x):
    """Nearest even on the finite binary64 range used in these tests."""
    x = F(x)
    if x == 0:
        return x
    mag = abs(x)
    e = mag.numerator.bit_length() - mag.denominator.bit_length()
    if mag < pow2(e):
        e -= 1
    check(pow2(e) <= mag < pow2(e+1), "binade")
    step = max(ETA, pow2(e-52))
    q, r = divmod(mag, step)
    if 2*r > step or (2*r == step and q % 2):
        q += 1
    check(q*step < pow2(1024), "overflow")
    return (-q if x < 0 else q)*step


def finite_contract(terms, result, lossy, diagonal=False):
    j = len(terms)
    s = sum(map(abs, terms), F(0))
    check(rn(result) == result, "representation")
    check(s != 0 or result == 0, "zero")
    check(not diagonal or result >= 0, "sign")
    d = lcm(s.denominator, sum(terms).denominator, result.denominator)
    p, mag, c = (int(d*a) for a in (sum(terms), s, result))
    left = 20*(1 << 1075)*abs(c-p)
    right = (20*j+1)*(1 << 1022)*mag + 20*int(lossy)*j*d
    direct = abs(result-sum(terms)) <= (j+F(1, 20))*U*s + (j*ETA/2 if lossy else 0)
    check((left <= right) == direct, "integer comparison")
    check(direct, "budget")


def test_contract():
    D = 1 << 53
    t = F(27*D+1, 31*D)
    radius = 20*t/(1-t)
    check(radius == 135+F(155, 4*D-1) and rn(radius) == 135, "support corner")
    check(130944*2**14 == 2145386496 < 2**31, "byte sum")
    check(128*(2**15-1)**2 < 2**37 and 128*(2**60-1)**2 < 2**127, "small example")
    check(2**24*(2**30-1)**2 < 2**84 and 2**24*(2**2100-1)**2 < 2**4224, "wide example")
    check(rn(1+U) == 1 and rn(1+3*U) == 1+4*U, "ties")
    big = 1 << 60
    mixed = rn(rn(1+big) - big)
    check(mixed == 0, "cross entry cancellation")
    rejects(lambda: finite_contract([1, 0], mixed, False), "budget")
    imag = pow2(-60)
    check(rn(rn(1+imag)-1) == 0, "imaginary cancellation")
    rejects(lambda: finite_contract([imag, 0], 0, False), "budget")
    tiny = pow2(-538)**2
    check(tiny == ETA/4 and rn(tiny) == 0, "quarter subnormal")
    finite_contract([tiny], F(0), True)
    rejects(lambda: finite_contract([tiny], F(0), False), "budget")
    finite_contract([tiny, 0, 0], -ETA, True)
    rejects(lambda: finite_contract([tiny, 0, 0], -ETA, True, True), "sign")
    rejects(lambda: finite_contract([0, 0], ETA, True), "zero")
    finite_contract([], F(0), False)
    for terms in ([1, -1], [1, -1, pow2(-60)], [1+U, -U], [3*ETA, 0]):
        finite_contract(terms, rn(sum(terms)), False)


def inertia2(a, b, c):
    check(a > 0, "first pivot")
    s = c - b*b/a
    return (1+int(s > 0), int(s < 0), int(s == 0))


def positive_box2(g, radii):
    a, b, c = g
    x, y, z = radii
    check(min(radii) >= 0, "radii")
    return all(inertia2(a-x, b-t*y, c-z) == (2, 0, 0) for t in (-1, 1)) if a > x else False


def test_stage():
    d = pow2(-56)
    b, c = 1+3*pow2(-28), 1+3*pow2(-27)+pow2(-52)
    check((rn(b), rn(c)) == (b, c), "inputs")
    check(b*b == c-7*d and c-16*d < b*b < c, "exact square")
    check(rn(b*b) == c and rn(c-rn(b*b)) == 0 and rn(c-b*b) == 7*d, "split versus fused")
    check((c+b*b)/(c-b*b) * U > 1, "ill conditioning")
    check(positive_box2((F(1), b, c), (0, 0, d)), "certified box")
    for j, expected in ((-8, (1, 2, 0)), (-7, (1, 1, 1)), (-1, (2, 1, 0)),
                        (0, (2, 1, 0)), (1, (2, 1, 0))):
        t = c+j*d
        p, m, z = inertia2(F(1), b, t)
        check((p, m+1, z) == expected, "inertia including pin")
        if abs(j) <= 1:
            s = t-b*b
            check((2*pow2(-28))**2 <= 6*d <= s <= 8*d <= (3*pow2(-28))**2, "root")
            lower = 6*d/(1+c+d)
            check(inertia2(1-lower, b, t-lower) == (2, 0, 0), "coercivity")
            for v, w in product((-1, 0, 1), repeat=2):
                check(v*v + 2*b*v*w + t*w*w == (v+b*w)**2+s*w*w, "LDL")
    for j in (7, 8):
        check(not positive_box2((F(1), b, c), (0, 0, j*d)), "singular or indefinite")
    # An off-diagonal uncertainty missed by checking only G-R.
    g, r = (F(1), F(3, 4), F(1)), (0, F(1, 4), 0)
    check(inertia2(g[0], g[1]-r[1], g[2]) == (2, 0, 0) and not positive_box2(g, r), "sign vertex")
    # Check the preconditioned update on uncertain scalar blocks of either sign.
    for a, f, g, h in product((F(-2), F(2)), (F(-1, 4), F(1, 4)), (0, F(1, 8)), (-d, d)):
        p0 = b/a
        centered = c-b*p0
        cross = g-f*p0
        schur = c+h-(b+g)**2/(a+f)
        transformed = centered+h-2*g*p0+f*p0*p0-cross**2/(a+f)
        inv = 1/(abs(a)-abs(f))
        rad = abs(h)+2*abs(g*p0)+abs(f)*p0*p0+(abs(g)+abs(f*p0))**2*inv
        check(schur == transformed and abs(schur-centered) <= rad, "preconditioned radius")
    for u, v in product(range(6), repeat=2):
        endpoints = [c+i*u*d-(b*b+j*v*d) for i, j in product((-1, 1), repeat=2)]
        check((min(endpoints), max(endpoints)) == ((7-u-v)*d, (7+u+v)*d), "interval")
        check((min(endpoints) > 0) == (u+v < 7), "threshold")


def test_ulps():
    # z in [1,2), error in ulps of the exact normal result.
    for target, limit in ((3, F(3, 2)), (F(31, 10), F(31, 20)), (5, F(5, 2)),
                          (F(51, 10), F(51, 20)), (F(13, 4), F(13, 8))):
        check(2*limit == target, "ulp cutoff")
        for z in (F(1), F(3, 2), 2-U):
            check(limit*U < limit*2*U/z <= target*U, "normal relative")
    for k in (1, 2, 3):
        bound = (1+U)*(1+2*k*U)-1
        check((2*k+1)*U < bound < (2*k+F(11, 10))*U, "rounded reference")
    check(F(151, 100)*U < F(155, 100)*U < 3*U, "vector trials")
    check(ETA/(ETA/4) > 5*U, "subnormal exception")
    # Three significant digits rounded upwards. These are transcribed observations.
    table = {
        "glibc.sinh": (194, 17), "MSVC.j0": (242, 31), "MSVC.j1": (819, 30),
        "MSVC.y0": (819, 30), "MSVC.y1": (242, 31), "CUDA.j0": (308, 18),
        "CUDA.j1": (173, 19), "CUDA.y0": (118, 19), "CUDA.y1": (117, 19),
    }
    for mantissa, exponent in table.values():
        low, high = (mantissa-1)*10**exponent, mantissa*10**exponent
        check(1 < U*low < U*high and low > F(51, 10), "observed ulp threshold")
    # Positive arguments force a positive over-range power, even using x^2.
    x = F(int("1b4234939ab74a", 16)) * pow2(997-52)
    y = F(int("159ccddd614389", 16)) * pow2(62-52)
    check(x > 1 and y > 2 and x*x > pow2(1024), "pow sign")
    z = F(int("12b705c15abeb9", 16)) * pow2(5-52)
    check(37 < z < 38, "sinh argument")
    # sinh(z)>z, sinh(z)<exp(38)<3^38 since e<3.
    check(3**38 < 1 << 1023, "sinh normal")


LEAN_SHA = "fa145782bf37f95b3964c427ea062fe2fc6a6f4a988c38c286780fc29941aa0f"
BANNED = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
          "extern", "opaque", "partial", "run_tac", "set_option debug.skipKernelTC")


def inspect_lean(source):
    check(not any(t in source for t in BANNED), "forbidden token")
    check(re.findall(r"(?m)^import\s+(\S+)", source) == ["Std"], "imports")
    for theorem in ("wordSumEq", "recover", "decodeBound", "blockExact", "ozakiExact",
                    "ozakiBound", "wordGrid", "wideExact"):
        check(source.count("theorem " + theorem + " ") == 1, "missing theorem")
    check(source.count("(cap : (n : Int) * ((B - 1) * (B - 1)) < H)") == 4, "strict cap")
    check("D * (B ^ k * D) + ((B ^ k - 1) * D) * D" in source, "radius")
    check(sha256(source.encode("utf-8")).hexdigest() == LEAN_SHA, "source identity")


def test_lean():
    s = Path(__file__).with_name("ArithModelOzakiClosure.lean").read_bytes().decode("utf-8")
    inspect_lean(s)
    for token in BANNED:
        rejects(lambda: inspect_lean(s+"\n"+token), "forbidden token")
    flips = (("import Std", "import Mathlib", "imports"),
             ("theorem ozakiBound ", "theorem other ", "missing theorem"),
             ("1)) < H)", "1)) ≤ H)", "strict cap"),
             ("D * (B ^ k * D) +", "D * (B ^ k * D) -", "radius"),
             ("z + H", "z - H", "source identity"))
    for before, after, reason in flips:
        rejects(lambda: inspect_lean(s.replace(before, after, 1)), reason)
    return len(flips) + len(BANNED)


def main():
    n = test_ozaki()
    test_contract()
    test_stage()
    test_ulps()
    mutations = test_lean()
    print("PASS Ozaki", n, "dot products | 32 64 128 | endpoint and capacity")
    print("PASS finite product contract | mixed blocks | underflow | zero and sign")
    print("PASS Schur | pivot 7/2^56 | interval [6,8]/2^56 | inertia and sign vertices")
    print("PASS ulp conversions and transcribed observations | no library replay")
    print("PASS Lean source hygiene and identity |", mutations, "source mutations rejected")


if __name__ == "__main__":
    main()
