#!/usr/bin/env python3
"""Standalone exact certificates for WHY_PEEL_BEDROCK.md.

All scalar computations use integers and rational numbers. The finite
certificates, degree bounds and induction steps are distinguished in the text.
"""
from fractions import Fraction as Q
from itertools import combinations, product


class Invalid(ValueError):
    pass


def check(ok, label):
    if not ok:
        raise Invalid(label)


def reject(label, fn, *args):
    try:
        fn(*args)
    except Invalid as error:
        check(error.args == (label,), "wrong rejection: " + label)
        return
    raise Invalid("accepted corruption: " + label)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def trn(a):
    return list(zip(*a, strict=True))


def gram(x):
    return [[dot(u, v) for v in x] for u in x]


def entry(a, k):
    return [[x**k for x in row] for row in a]


def outer(v):
    return [[x*y for x in v] for y in v]


def combine(*terms):
    n = len(terms[0][1])
    return [[sum(s*a[i][j] for s, a in terms) for j in range(n)] for i in range(n)]


def pair(a, b):
    return sum(dot(x, y) for x, y in zip(a, b, strict=True))


def trace(a):
    return sum(r[i] for i, r in enumerate(a))


def diag(v):
    return [[x*int(i == j) for j in range(len(v))] for i, x in enumerate(v)]


def det3(a):
    return sum(a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3]
                        - a[1][(i+2)%3]*a[2][(i+1)%3]) for i in range(3))


def rank(a):
    basis = {}
    for row in a:
        v = list(map(Q, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = [x/v[j] for x in v]
                break
            v = [x-v[j]*y for x, y in zip(v, basis[j])]
    return len(basis)


def moments(a):
    s = combine((Q(1, trace(a)), a))
    e = (1-pair(s, s))/2
    f = det3(s)
    h = det3(combine((3, s), (-1, diag([1]*3))))
    r2 = 1-3*e
    disc = e**2-4*e**3-4*f+18*e*f-27*f**2
    check(0 <= e <= Q(1, 3) and f >= 0 and disc >= 0, "envelope")
    check(h == 27*f-9*e+2 and 27*disc == 4*r2**3-h*h, "cubic")
    return e, f, r2, h, disc


def walsh(h, v, d):
    a = [[0]*4 for _ in range(4)]
    for i, j, w in [(0, 1, h), (2, 3, h), (0, 3, v), (1, 2, v),
                    (0, 2, d), (1, 3, d)]:
        a[i][i] += w
        a[j][j] += w
        a[i][j] = a[j][i] = -w
    basis = [(1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    lam = [2*(v+d), 2*(h+v), 2*(h+d)]
    for b, l in zip(basis, lam):
        check(l > 0 and [dot(row, b) for row in a] == [l*x for x in b], "Walsh modes")
    inv = [Q(1, l) for l in lam]
    s = [x/sum(inv) for x in inv]
    # Direct resistance sums, with normalized inverse on the constant complement.
    def r(i, j):
        return sum(w*(b[i]-b[j])**2 for w, b in zip(s, basis))/4
    p = sorted([r(0, 1)+r(2, 3), r(0, 2)+r(1, 3), r(0, 3)+r(1, 2)])
    gap = p[2]-p[1]
    check(gap == 2*(sorted(s)[1]-min(s)), "four point")
    return s, gap, moments(diag(s))


def square(z, sign=-1):
    s, gap, (_, _, r2, h, disc) = walsh(3*z+2, 3*z+2, z)
    r = Q(z+1, 8*z+5)
    check(s == [Q(a, 8*z+5) for a in (3*z+2, 2*z+1, 3*z+2)], "square modes")
    check((gap, r2, h, disc) == (2*r, r*r, sign*2*r**3, 0), "square polarity")
    return r


def rectangle(t, gap_factor=2):
    s, gap, (_, f, _, h, disc) = walsh(3-t, 3*t-1, t+1)
    p = t*t+4*t+1
    check(s == [Q(x, p) for x in (t+1, 2*t, t*(t+1))], "rectangle modes")
    check(gap*p == gap_factor*(t-1), "rectangle gap")
    check(h*p**3 == (t-1)**4*(t+2)*(2*t+1), "rectangle sign")
    check(disc*p**6 == (t*(t-1)**3*(t+1))**2 and f > 0, "rectangle discriminant")
    check((h > 0 and disc > 0) == (t > 1), "rectangle interior")


def heptagon(expected=5):
    # Real function g(j)=1+cos(2*pi*j/7) in the character basis of Z/7.
    a = [Q(1), Q(1, 2), 0, 0, 0, 0, Q(1, 2)]
    b = [sum(a[i]*a[(k-i)%7] for i in range(7)) for k in range(7)]
    check([7*x for x in b] == [Q(21, 2), 7, Q(7, 4), 0, 0, Q(7, 4), 7], "Fourier")
    check(sum(x != 0 for x in b) == expected, "heptagon rank")
    e, f, r2, h, disc = moments(diag([7*x for x in a if x]))
    check((e, f, r2, h, disc) == (Q(5, 16), Q(1, 32), Q(1, 16), Q(1, 32), 0),
          "upper cubic")
    check(sum((7*x)**2 for x in a) == Q(147, 2), "cycle mass")
    lo, hi = Q(56, 45), Q(5, 4)
    def poly(x):
        return x**3+x*x-2*x-1
    check(poly(lo) < 0 < poly(hi) and (2+lo)**2/21 > Q(1, 2), "cycle bracket")
    # Coefficient identity after clearing w^2. Degree at most two in m,b.
    for m, b0, rho in product(range(1, 4), range(3), (Q(0), Q(1))):
        w = 2*m+b0
        check(w-4*m*(1-rho)-b0 == 4*m*(rho-Q(1, 2)), "join")


def geometry():
    # Discriminant equals Vandermonde squared. Degree <= 6 in either variable.
    for i, j in product(range(7), repeat=2):
        x, y = Q(i, 13), Q(j, 13)
        z = 1-x-y
        check(moments(diag([x, y, z]))[-1] == ((x-y)*(y-z)*(z-x))**2, "Vandermonde")
    star, g, (_, _, r, h, d) = walsh(1, 1, 1)
    check(star == [Q(1, 3)]*3 and (g, r, h, d) == (0, 0, 0, 0), "apex")
    for j in range(1, 15):
        square(j)
        rectangle(j)
    rectangle(Q(5, 4))
    radii = [square(Q(5, 3)**j) for j in range(8)]
    check(all(x > y > Q(1, 8) for x, y in zip(radii, radii[1:])), "flow")
    s, gap, (_, _, r2, h, disc) = walsh(3, 3, 1)
    check(s == [Q(3, 8), Q(1, 4), Q(3, 8)] and
          (gap, r2, h, disc) == (Q(1, 4), Q(1, 64), -Q(1, 256), 0), "limit")
    heptagon()
    check(moments(diag([1, 2, 0]))[3:] == (0, Q(4, 729)), "planar singular")
    print("Cubic: square tau=-1 H->-1/256 gap->1/4 | star r=0 | rectangle H,disc>0 for t>1")
    print("Heptagon: tau=+1 E=5/16 F=H=1/32 rank=3->5 | planar H=0 disc=4/729")


# Nine-row integer frame with its binary masked adjacency.
X = [(339, 271, 429), (1000, -286, -536), (295, -73, 529), (840, -98, -481),
     (614, 42, -331), (415, 149, 694), (424, 147, 691), (805, -372, -401),
     (564, -354, -216)]
MASK = [120, 408, 480, 179, 331, 205, 309, 302, 214]
# Five-row path block before division by 19.
Y = [(1, 0, 0), (1, 1, -1), (0, 1, 0), (0, 1, 1), (1, 0, 1)]
CYCLE = [(1 << ((i-1) % 5)) | (1 << ((i+1) % 5)) for i in range(5)]


def witness(mask, k):
    n = len(mask)
    a = [[(row >> j) & 1 for j in range(n)] for row in mask]
    check(all(0 <= x < 1 << n for x in mask) and a == [list(r) for r in trn(a)]
          and trace(a) == 0, "simple mask")
    def clique(s):
        return all(a[i][j] for i, j in combinations(s, 2))
    check(any(map(clique, combinations(range(n), k))) and
          not any(map(clique, combinations(range(n), k+1))), "clique")
    return [[k-1-k*x for x in row] for row in a]


def lifted(x, target):
    g = gram(x)
    check(min(map(min, g)) >= 0 and rank(g) == 3, "DNN frame")
    z = [[a*b for a in v for b in v] for v in x]
    check(gram(z) == entry(g, 2) and rank(z) == rank(entry(g, 2)) == target, "lift rank")
    return g


def price(g, w, k):
    neg = pos = 0
    for row, signs in zip(g, w):
        for a, b in zip(row, signs):
            pos += max(0, b)*a**k
            neg += max(0, -b)*a**k
    check(neg > 0 and pos-neg == pair(w, entry(g, k)), "signed masses")
    return pos, neg


def seed(g, w, gap=261387886):
    e, f, _, h, disc = moments(gram(trn(X)))
    check((e, f) == (Q(9548263505029, 40205516371524),
                     Q(44779306286529041, 7081511514146241438))
          and h > 0 and disc > 0 and min(map(min, g)) == 54, "seed interior")
    d = pair(g, g)
    p, n = price(g, w, 2)
    check((d, d-n) == (21108989361466, 7036242657860), "loss")
    check(d-3*(d-n) == gap == n-p, "integer gap")
    pos, neg = price(g, w, 1)
    check((sum(map(sum, g)), neg, pos-neg) == (28519976, 18790054, 669790), "linear")
    check(Q(n, neg) > Q(pos, neg)*Q(p, pos) > Q(p, pos), "exposing means")


def horn(b, w, residual=5):
    check(sum(map(sum, b)) == 19, "B normalization")
    t = gram(trn(Y))
    positive = [(1, 1, 0)]+[(1, 0, 0), (0, 1, 0)]*2+[(0, 0, 1)]*3
    check(t == gram(trn(positive)) and moments(t) == moments(diag([4, 3, 2])),
          "equal aggregate")
    u, v = price(b, w, 1)
    p, n = price(b, w, 2)
    check((u-v, p-n) == (-1, 9) and Q(n, v) < Q(u, v)*Q(p, u) < Q(p, u), "Horn")
    vs = [(1, 2, 0, 0, 0), (0, 2, 1, 0, 0), (0, 0, 1, 2, 0), (1, 0, 0, 0, 2)]
    fac = [(1, diag([0, residual, 0, 1, 1])), (1, outer([0, 0, 0, 1, 1]))]
    check(combine(*fac, *((Q(1, 2), outer(x)) for x in vs)) == entry(b, 2), "B factors")


LEFT = (0, 2, 5, 6)
RIGHT = (4, 3, 1, 7, 8)
WEIGHT = (2, 1, 2, 3, 5, 11, 11, 3, 5)


def certify_cp(a, weights=WEIGHT):
    """Peel 20 nonnegative cross terms and nine positive Schur pivots."""
    check(sorted(LEFT+RIGHT) == list(range(9)) and len(weights) == 9
          and min(weights) > 0, "partition")
    r = [list(map(Q, row)) for row in a]
    factors = []

    def peel(c, v):
        check(c > 0 and min(v) >= 0, "CP pivot")
        factors.append((c, outer(v)))
        for i, x in enumerate(v):
            for j, y in enumerate(v):
                r[i][j] -= c*x*y

    for i, j in product(LEFT, RIGHT):
        v = [0]*9
        v[i], v[j] = weights[j], weights[i]
        peel(r[i][j]/(v[i]*v[j]), v)
    for i in LEFT+RIGHT:
        check(r[i][i] > 0, "CP pivot")
        peel(1/r[i][i], r[i][:])
    check(not any(map(any, r)) and combine(*factors) == a, "CP reconstruction")


def psd(a):
    # Exact symmetric elimination allows singular positive semidefinite inputs.
    a = [list(map(Q, row)) for row in a]
    while a:
        x, *u = a[0]
        if x < 0 or (x == 0 and any(u)):
            return False
        a = [[v-(b*c/x if x else 0) for v, c in zip(row[1:], u)]
             for row, b in zip(a[1:], u)]
    return True


def comparison(a, k):
    return [[(1 if i == j else -1)*x**k for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def threshold(a, k):
    check(k >= 1 and psd(comparison(a, k)) and
          (k == 1 or not psd(comparison(a, k-1))), "comparison threshold")


def collapse(a):
    # Each class is represented by its first nonzero vector.
    live = [i for i, row in enumerate(a) if row[i]]
    reps, labels = [], {}
    for i in live:
        group = next((j for j in reps if a[i][j]**2 == a[i][i]*a[j][j]), i)
        if group == i:
            reps.append(i)
        labels[i] = group
    for i, j in product(live, repeat=2):
        r, s = labels[i], labels[j]
        check(a[i][j]*a[r][r]*a[s][s] == a[i][r]*a[j][s]*a[r][s], "clone")
    return [[a[i][j] for j in reps] for i in reps], labels


def high_powers(g, b):
    for k in (3, 4, 5):
        certify_cp(entry(g, k))
    threshold(g, 73)
    threshold(b, 2)
    check([sum(Q(x*x, row[i]*b[j][j]) for j, x in enumerate(row) if i != j)
           for i, row in enumerate(b)] == [Q(5, 6), Q(2, 3), Q(5, 6), Q(3, 4), Q(3, 4)],
          "B normalized DD")
    threshold(diag([0, 1, 2]), 1)
    # First even exponent with normalized row sums at most one.
    def even_dd(j):
        return all(sum(Q(x*x, row[i]*g[l][l])**j for l, x in enumerate(row) if i != l) <= 1
                   for i, row in enumerate(g))
    check(even_dd(60) and not even_dd(59), "even certificate")
    clone = gram(Y + [(2, 0, 0), (0, 0, 0)])
    core, labels = collapse(clone)
    check(core == b and labels[5] == 0 and 6 not in labels, "clone collapse")
    limit = [[int(i in labels and labels.get(i) == labels.get(j)) for j in range(7)]
             for i in range(7)]
    check(entry(limit, 2) == limit and limit == gram(
        [[int(labels.get(i) == j) for j in range(5)] for i in range(7)]), "limit CP")
    print("First permanent CP / scaled DD: C2 3/73 (even normalized DD 120), B 2/2")
    print("CP: powers 3,4,5 each 20 cross terms + 9 pivots | normalized clone limit fixed")


def block(a, b):
    return [r+[0]*len(b) for r in a] + [[0]*len(a)+r for r in b]


def bridge(g, w, b, h, cushion=200):
    a, minus, c, d = [pair(w, entry(g, k)) for k in range(1, 5)]
    check((a, minus, c, d) == (669790, -261387886, 451171832020849126,
                              1578632936319371938385906), "bridge coefficients")
    # Scaling by 1/(1+s^2) sends the infinite endpoint to B.
    def linear(s):
        return a+minus*s-s**2

    def squared(s):
        return minus+2*c*s+d*s**2+9*s**4

    joint = block(w, h)
    for s in range(5):  # exact interpolation, degrees <= 2 and <= 4
        z = block(combine((1, g), (s, entry(g, 2))), combine((s*s, b)))
        check((pair(joint, z), pair(joint, entry(z, 2))) == (linear(s), squared(s)),
              "bridge identity")
    check(squared(Q(2, 10**10)) < 0 < squared(Q(3, 10**10)), "exposure root")
    check(linear(Q(1, 400)) > 0 > linear(Q(1, 390)), "healing root")
    check(2*cushion >= 400, "healing coverage")
    certify_cp(combine((1, entry(g, 3)), (cushion, entry(g, 2))))
    print("Path: exposure ends in (2,3)/10^10, healing starts in (1/400,1/390)")
    print("CP: G^circ3 + 200 G^circ2 certified | open sign conditions at both roots")


def schur(weights, masses, vectors, expected):
    # Sum of matrix perspectives - perspective of the pooled observations.
    check(sum(weights) == 1 and min(weights) > 0 and min(masses) > 0, "positive fibres")
    mass = dot(weights, masses)
    mean = [dot(weights, col)/mass for col in trn(vectors)]
    gap = combine(*[(w/m, outer(v)) for w, m, v in zip(weights, masses, vectors)],
                  (-mass, outer(mean)))
    residual = combine(*[(w*m, outer([Q(x, m)-y for x, y in zip(v, mean)]))
                         for w, m, v in zip(weights, masses, vectors)])
    check(gap == residual == expected and psd(gap), "Schur gap")
    equal = all([Q(x, m) for x in v] == mean for m, v in zip(masses, vectors))
    check(equal == (trace(gap) == 0), "Schur equality")


def conditioning():
    half = [Q(1, 2)]*2
    schur(half, [1, 1], [(1, 0), (-1, 0)], diag([1, 0]))
    schur(half, [1, 2], [(1, 1), (2, 2)], diag([0, 0]))
    schur(half, [1, 2], [(1, 0), (0, 2)], combine((Q(1, 3), outer((1, -1)))))
    schur([Q(3, 4), Q(1, 4)], [1, 1], [(1,), (3,)], [[Q(3, 4)]])
    # The pooled [[1,0],[0,0]] passes, both fibre blocks fail.
    check(psd(diag([1, 0])) and all(not psd([[1, s], [s, 0]]) for s in (-1, 1)),
          "pooled false positive")
    # A nonzero covariance can also be invisible to a fixed readout.
    check(pair(diag([0, 1]), diag([1, 0])) == 0, "null direction")
    print("Schur: strict, equality, blind direction, pooled false positive | gap=(1,-1)^2/3")


def clebsch(target=480):
    n = 16
    adj = [{i ^ t for t in (1, 2, 4, 8, 15)} for i in range(n)]
    edges = [(i, j) for i, j in combinations(range(n), 2) if j in adj[i]]
    check(len(edges) == 40 and all(not (adj[i] & adj[j]) for i, j in edges), "Clebsch")
    eig = [sum((-1)**((i & m).bit_count()) for i in adj[0]) for m in range(n)]
    check(sorted(eig) == [-3]*5+[1]*10+[5], "cut spectrum")

    def count(bits):
        return sum(bits[i] == bits[j] for i, j in edges)

    one, three = [count([(i & m).bit_count() % 2 for i in range(n)]) for m in (7, 1)]
    f = Q(3*one+three, 4*n*n)
    check((one, three, f) == (8, 24, Q(3, 64)) and
          Q(3*one**2+three**2, 4*n**4)-f*f == Q(3, 4096), "mixture")
    fixed = [(0x18e7 >> i) & 1 for i in range(n)]
    check(count(fixed) == 12 and max(sum(fixed[i] == fixed[j] for j in adj[i])
                                     for i in range(n)) == 2, "stable price")
    hits = 0
    for a, b, c, d in product(range(n), repeat=4):
        if d not in adj[a] or c not in adj[b]:
            continue
        if any(y in adj[x] for x in (a, d) for y in (b, c)):
            continue
        roots = {a, b, c, d}
        check(len(roots) == 4 and count([len(roots & row) == 2 for row in adj]) == 8,
              "matching cut")
        hits += 1
    check(hits == target, "matching count")
    # Unconditional four-root Boolean prices, up to a global sign.
    table = [(i, j, 5**t*6**(4-t)) for i in range(16) for j in range(16)
             if not i & j for t in [(i | j).bit_count()]]
    check(sum(w for _, _, w in table) == n**4, "iid counts")
    best = min(sum(w for i, j, w in table if z[i] == z[j])
               for z in product((0, 1), repeat=16) if z[0] == 0)
    check(Q(40*best, n**6) == Q(215, 4096) > f > Q(8, n*n), "pooled cuts")
    print("Clebsch: pooled four roots 215/4096 > 3/64 > 1/32, 480 matchings, Var=3/4096")


def multiply(a, b, modulus):
    out = {}
    for e, x in a.items():
        for f, y in b.items():
            c = x*y % modulus
            if c:
                key = tuple(i+j for i, j in zip(e, f))
                out[key] = (out.get(key, 0)+c) % modulus
    return {e: c for e, c in out.items() if c}


def addmod(a, b, scalar, modulus):
    out = a.copy()
    for key, c in b.items():
        out[key] = (out.get(key, 0)+scalar*c) % modulus
    return {e: c for e, c in out.items() if c}


def witt(p, k, m):
    """Integral ghost recursion, reducing coordinate i modulo p after division."""
    u = [None]
    for r in range(1, m+1):
        mod = p**(r+1)
        h = {tuple(p**(r-i) if j == i else 0 for j in range(1, m+1)): p**i
             for i in range(1, r+1)}
        rhs, power, choose = {}, {(0,)*m: 1}, 1
        for j in range(1, r+1):
            choose = choose*(k-j+1)//j
            power = multiply(power, h, mod)
            rhs = addmod(rhs, power, choose, mod)
        for i in range(1, r):
            power = u[i]
            for _ in range(r-i):
                base = power
                for _ in range(p-1):
                    power = multiply(power, base, mod//p**i)
            rhs = addmod(rhs, power, -p**i, mod)
        check(all(c % p**r == 0 for c in rhs.values()), "ghost division")
        u.append({e: c//p**r for e, c in rhs.items()})
    return [None]+[{tuple(a*p**(m-r) for a in e): c for e, c in u[r].items()}
                   for r in range(1, m+1)]


def selectors():
    for p in (5, 7):
        for m in (3, 4):
            q = p**m
            def shift(a):
                return max(sum(x*p**(i+1) for i, x in enumerate(e)) for e in a)
            rows = []
            # All unit residues, and all second digits on residue 1.
            for k in list(range(1, p))+[1+p*j for j in range(1, p)]:
                x = witt(p, k, m)
                square1 = multiply(x[1], x[1], p)
                deg = sum(shift(addmod(x[2], square1, -(t-1)*pow(2*t, -1, p), p))
                          for t in range(2, p))
                sel = (k % p == 1)
                check(deg == (2*(p-2)-int(not sel))*q, "selector")
                if sel:
                    for i, den in ((3, 2), (4, -6)):
                        if i > m:
                            continue
                        top = {e: c for e, c in x[i].items() if shift({e: c}) > (i-2)*q}
                        coeff = (k//p)*pow(den, -1, p) % p
                        key = ((i-1)*(q//p),)+(0,)*(m-1)
                        check(top == ({key: coeff} if coeff else {}), "selected coefficients")
                if m == 4:
                    a = 2*deg
                    h = addmod(multiply(x[1], x[3], p), x[4], 3, p)
                    bound = 2 if sel else 4
                else:
                    a = (p+1)*deg
                    h = {tuple(v*p for v in e): c for e, c in x[3].items()}
                    term = x[3]
                    for _ in range(p-1):
                        term = multiply(term, square1, p)
                    h = addmod(h, term, -1, p)
                    bound = 2*p-1 if sel else 3*p
                check(shift(h) <= bound*q, "arm ceiling")
                rows.append((a, a+shift(h)))
            la, lf = map(max, trn(rows))
            b = 1 if m == 4 else p
            check((la, lf-la) == ((4*(p-2)*q, 2*q) if m == 4 else
                                  (2*(p-2)*(p+1)*q, (2*p-1)*q)), "selector maximum")
            check(b*q+lf-la < m*b*q, "lifting refutation")
    print("Witt: p=5,7 unit residues and selected second digits | e increments/q = 3, 3p-1")


def hadamard(a, b):
    return [x*y for x, y in zip(a, b, strict=True)]


def gate(x, pairs):
    u, v = trn(pairs)
    a, b = [x[i] for i in u], [x[j] for j in v]
    tensor = [[s*t for t in b] for s in a]
    check(hadamard(a, b) == [row[i] for i, row in enumerate(tensor)], "gate diagonal")
    return hadamard(a, b)


PAIRS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]


def neural(pairs=PAIRS):
    e = diag([1, 1, 1])
    probes = e+[[int(k in (i, j)) for k in range(3)] for i, j in combinations(range(3), 2)]
    z = [gate(x, pairs) for x in probes]
    check(rank(z) == 6 and rank(probes) == 3, "quadratic span")
    check(rank([[1]+x+[v[3]] for x, v in zip(probes+[[0]*3], z+[[0]*6])]) == 5,
          "affine separation")
    for x in product((-1, 0, Q(2, 3)), repeat=3):
        y = gate(x, pairs)
        check(y == [x[i]*x[j] for i, j in PAIRS], "monomials")
        check(gate([2*a for a in x], pairs) == [4*a for a in y], "homogeneity")
        check(all(max(a, 0)**2+max(-a, 0)**2 == a*a for a in x), "rectification")
        for u in probes:
            check(dot(x, u)**2 == dot(y[:3]+[2*a for a in y[3:]], gate(u, pairs)),
                  "symmetric metric")
    # Coefficients of f'=f-f^2 for f(t)=softmax(t,0)[0]. No exponential evaluation.
    series = [Q(1, 2)]
    for n in range(3):
        series.append((series[n]-dot(series, series[::-1]))/(n+1))
    check(series == [Q(1, 2), Q(1, 4), 0, -Q(1, 48)], "softmax obstruction")
    print("Gate: rank 3->6, affine separation, metric (1,1,1,2,2,2), softmax cubic -1/48")


def rigidity(m, target):
    coords = list(product(range(m), repeat=2))
    delta = [[int((j, i) == c)-int((i, j) == c) for c in coords] for i, j in coords]
    check(rank(delta) == target == m*(m-1)//2, "swap rank")


def sieve():
    for m in (2, 3, 9):
        rigidity(m, m*(m-1)//2)
    for p in (2, 3, 5):
        check(all((x**p-x) % p == 0 for x in range(p)), "Frobenius")
        check((((1+1)**2-1-1) % p == 0) == (p == 2), "square additive")
    u = [[Q(3, 5), -Q(4, 5)], [Q(4, 5), Q(3, 5)]]
    a = outer([row[0] for row in u])
    check(gram(u) == diag([1, 1]) and entry(a, 2) != a, "basis swap")
    def l1(x):
        return sum(map(abs, x))
    check(l1((1, 1))**2+l1((1, -1))**2 != 2*(l1((1, 0))**2+l1((0, 1))**2),
          "l1 fails parallelogram")
    check([((3**n)*(3**n-1)//2, 10**n-9**n) for n in (1, 2, 3)] ==
          [(3, 1), (36, 19), (351, 271)], "tensor budgets")
    # x=m^2=9+y. Twice the N=3 surplus is x^3-6x^2-6x-2-m^3.
    for y in range(4):
        x = 9+y
        check(3*x**3-19*x**2-18*x-6 == 480+369*y+62*y*y+3*y**3, "N=3 bound")
    print("Swaps: Q ranks 1,3,36 | tensor residual N=2 36>19, N=3 351>271 at m=3")


def tamper(g, b, w, h):
    damaged = MASK[:]
    damaged[1] ^= 1
    cases = [
        ("square polarity", square, 1, 1),
        ("rectangle gap", rectangle, 2, 3),
        ("heptagon rank", heptagon, 6),
        ("simple mask", witness, damaged, 3),
        ("clique", witness, MASK, 2),
        ("lift rank", lifted, X, 5),
        ("integer gap", seed, g, w, 261387885),
        ("B factors", horn, b, h, 4),
        ("CP pivot", certify_cp, entry(g, 2)),
        ("CP pivot", certify_cp, entry(g, 3), (1,)*9),
        ("comparison threshold", threshold, g, 72),
        ("comparison threshold", threshold, b, 3),
        ("healing coverage", bridge, g, w, b, h, 199),
        ("Schur gap", schur, [Q(1, 2)]*2, [1, 1], [(1,), (-1,)], [[0]]),
        ("matching count", clebsch, 479),
        ("quadratic span", neural, PAIRS[:-1]+[PAIRS[0]]),
        ("swap rank", rigidity, 3, 2),
    ]
    for case in cases:
        reject(*case)
    print("Tamper checks rejected:", len(cases), "| distinct reasons:", len({c[0] for c in cases}))


def main():
    geometry()
    g, b = lifted(X, 6), lifted(Y, 5)
    w, h = witness(MASK, 3), witness(CYCLE, 2)
    seed(g, w)
    horn(b, h)
    print("Interior C2 3->6: +669790 -> -261387886 | path block B 3->5: -1 -> +9")
    high_powers(g, b)
    bridge(g, w, b, h)
    conditioning()
    clebsch()
    selectors()
    neural()
    sieve()
    tamper(g, b, w, h)
    print("PASS")


if __name__ == "__main__":
    main()
