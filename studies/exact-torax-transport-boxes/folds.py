"""Rational profiles, Sturm completeness and augmented fold contractions."""
from fractions import Fraction as Q
from math import isqrt

U = 256
R = 1 << 21
JOIN = Q(16, 3)
RAW_SLOPE = [28, 0, -19, 0, 3]
CLIP_SLOPE = [32, -40, 12]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def evaluate(poly, x):
    y = 0
    for coeff in reversed(poly):
        y = y * x + coeff
    return y


def derivative(poly):
    return [i * a for i, a in enumerate(poly) if i]


def sturm(poly):
    chain = [poly, derivative(poly)]
    while True:
        rem, divisor = chain[-2][:], chain[-1]
        while len(rem) >= len(divisor):
            a = Q(rem[-1], divisor[-1])
            shift = len(rem) - len(divisor)
            for i, b in enumerate(divisor):
                rem[i + shift] -= a * b
            while rem and rem[-1] == 0:
                rem.pop()
        if not rem:
            return chain
        chain.append([-x for x in rem])


def variations(chain, x):
    # Right limits give (a,b] even for a shared multiple root at the join.
    signs = []
    for p in chain:
        y = p[-1] if x is None else evaluate(p, x)
        while y == 0:
            p = derivative(p)
            y = evaluate(p, x)
        signs.append(y > 0)
    return sum(a != b for a, b in zip(signs, signs[1:]))


def count(p, a, b):
    chain = sturm(p)
    return variations(chain, a) - variations(chain, b)


def residuals(source, clip):
    raw = [-3 * source, 28, -3 * source, 3]
    if not clip:
        return raw, raw, raw
    return raw, [-3 * source, 32, -20, 4], [-3 * source, 7]


def total_roots(pieces):
    limits = (0, 2, Q(5, 2), None)
    return sum(count(p, a, b) for p, a, b in zip(pieces, limits, limits[1:]))


def scalar(p, x, r):
    """Bound |K-x| by (|p(x)| + w*r)/|p'(x)| for the cubic."""
    dp = derivative(p)
    f, d = evaluate(p, x), evaluate(dp, x)
    w = abs(evaluate(derivative(dp), x)) * r + 3 * abs(p[3]) * r * r
    if abs(f) + w * r >= abs(d) * r:
        return None
    return f, d, w


def check_profile(source, p, x, r, index):
    # B maps T to (T1-T2,T2-T3,T3). At a root the last two drops are S.
    t = (x + 2 * source, 2 * source, source)
    require(t[0] - t[1] == x and t[1] - t[2] == t[2] == source, "profile")
    require(count(p, x - r, x + r) == 1, "Sturm mismatch")
    # Independently count stationary points of the original flux and
    # compare its sign with the cleared cubic slope used by the sweep.
    slope = RAW_SLOPE if p[3] == 3 else CLIP_SLOPE
    require(count(slope, x - r, x + r) == 0, "non-monotone profile interval")
    require((evaluate(slope, x) < 0) == index, "inertia")


def sweep(clip, s):
    source = Q(s, 3 * U)
    pieces = residuals(source, clip)
    roots = total_roots(pieces)
    # Scale the equation once per source. The C kernel uses tick coordinates.
    scaled = [[int_exact(a * U ** (3 - i)) for i, a in enumerate(p)]
              for p in pieces[:2]]
    indices = []
    previous = -1
    for k in range(1, 5 * U // 2):
        if k == 2 * U or k - previous < 2:
            continue
        branch = int(k > 2 * U)
        box = scalar(scaled[branch], k, 1)
        if box is None:
            continue
        f, d, w = box
        index = int(d < 0)
        check_profile(source, pieces[branch], Q(k, U), Q(1, U), index)
        print("profile", clip, s, k, f, d, w, index)
        previous = k
        indices.append(index)
    # At the join the scalar map must refuse the double root.
    require(len(indices) + int(source == JOIN) == roots, "incomplete sweep")
    require(indices == ([0, 1, 0] if roots == 3 else [0]), "Morse sequence")
    print("roots", clip, s, roots)


def int_exact(x):
    require(Q(x).denominator == 1, "tick scale")
    return int(x)


def curvature(a, b):
    # q'' = 50g(g²-3)/(3(1+g²)³) on the rational piece.
    vals = [Q(50 * x * (y*y - 3), 3 * (1 + z*z)**3)
            for x in (a, b) for y in (a, b) for z in (a, b)]
    return min(vals), max(vals)


def augmented(g, source, inverse, clip):
    # F=(q-S,q'), Y=((0,inverse),(-1,0)). The join has two q'' limits.
    r = Q(1, R)
    a, b = g - r, g + r
    lo, hi = curvature(a, min(b, 2) if clip else b)
    if clip:
        require(g == 2 and b < Q(5, 2), "wrong clip interval")
        lo, hi = min(lo, Q(8, 3)), max(hi, Q(24*b - 40, 3))
    flux = g * (1 + Q(25, 3 * (1 + g*g)))
    slope = 1 + Q(25 * (1 - g*g), 3 * (1 + g*g)**2)
    row_g = max(abs(1 - inverse * h) for h in (lo, hi))
    row_s = abs(slope) + r * max(abs(lo), abs(hi))
    require(max(row_g, row_s) < 1, "fold norm")
    require(abs(inverse * slope) + r * row_g < r, "fold gradient image")
    require(abs(flux - source) + r * row_s < r, "fold source image")


def folds():
    scale = R // 2
    g = isqrt(7 * scale**2 // 3)
    s = isqrt(343 * scale**2 // 12)
    x, y = Q(2*g + 1, R), Q(2*s + 1, R)
    require(3*g*g < 7*scale**2 < 3*(g+1)**2, "upper gradient")
    require(12*s*s < 343*scale**2 < 12*(s+1)**2, "upper source")
    # Cleared slopes on each side of each join. The last piece is linear.
    require(count(RAW_SLOPE, 0, None) == 2 and evaluate(RAW_SLOPE, 2) == 0
            and count(RAW_SLOPE, x - Q(1, R), x + Q(1, R)) == 1, "raw folds")
    require(count(CLIP_SLOPE, 2, Q(5, 2)) == 0, "spurious clipped fold")
    augmented(x, y, Q(-2), False)
    for clip in (False, True):
        augmented(Q(2), JOIN, Q(2, 3), clip)
        raw, middle, plateau = residuals(JOIN, clip)
        require(scalar(raw, 2, Q(1, R)) is None, "singular scalar inclusion")
        require(evaluate(raw, 2) == evaluate(middle, 2) == 0, "flux jump")
        require(evaluate(derivative(raw), 2) == evaluate(derivative(middle), 2) == 0,
                "slope jump")
        if clip:
            z = Q(5, 2)
            for p in (middle, derivative(middle)):
                require(evaluate(p, z) == evaluate(plateau, z), "floor join")
                plateau = derivative(plateau)
    print("upper", g, g + 1, s, s + 1, scale)
    print("lower", 2, JOIN, R)


def near_join(label, source):
    pieces = residuals(source, True)
    boxes = [(0, Q(341, U), Q(1, U), 0)]
    if source > JOIN:
        boxes += [(0, 2 - Q(3, 1 << 27), Q(1, 1 << 27), 1),
                  (1, 2 + Q(2, 1 << 28), Q(1, 1 << 28), 0)]
    require(total_roots(pieces) == len(boxes), "near-fold count")
    for branch, x, r, index in boxes:
        p = pieces[branch]
        a, b = ((0, 2), (2, Q(5, 2)))[branch]
        require(a < x - r < x + r < b, "near-fold piece")
        require(scalar(p, x, r) is not None, "near-fold Krawczyk")
        check_profile(source, p, x, r, index)
    print("near", label, len(boxes))


if __name__ == "__main__":
    folds()
    for clipped in (0, 1):
        for tick in range(4094, 4109):
            sweep(clipped, tick)
    for side in (-1, 1):
        near_join(side, JOIN + Q(side, 1 << 54))
    rounded = Q(6004799503160661, 1 << 50)
    require(JOIN - rounded == Q(1, 3 << 50), "rounded source")
    near_join("dyadic", rounded)
