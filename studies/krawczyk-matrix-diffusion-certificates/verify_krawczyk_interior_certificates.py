#!/usr/bin/env python3
"""Exact rational interval Krawczyk certificates for interior pockets, fold loads, and closed-domain step repair."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


checks = 0


def require(condition, message):
    global checks
    if not condition:
        raise ArithmeticError(message)
    checks += 1


def rational(x):
    if type(x) not in (int, Q):
        raise TypeError("expected integer or Fraction")
    return Q(x)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        object.__setattr__(self, "lo", rational(self.lo))
        object.__setattr__(self, "hi", rational(self.hi))
        if self.lo > self.hi:
            raise ValueError("reversed interval")

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) - self

    def __mul__(self, other):
        other = interval(other)
        values = [a*b for a, b in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("interval contains zero")
        return self * Interval(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

    def square(self):
        lower = 0 if self.lo <= 0 <= self.hi else min(self.lo**2, self.hi**2)
        return Interval(lower, max(self.lo**2, self.hi**2))

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))

    def strictly_inside(self, outer):
        return outer.lo < self.lo <= self.hi < outer.hi

    def __str__(self):
        return f"[{self.lo}, {self.hi}]"


def interval(x):
    return x if isinstance(x, Interval) else Interval(x, x)


def box(center, radius):
    return tuple(Interval(c-radius, c+radius) for c in center)


def inverse(matrix):
    n = len(matrix)
    a = [[rational(v) for v in row] + [Q(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        a[j] = [x/scale for x in a[j]]
        for i in range(n):
            if i != j:
                scale = a[i][j]
                a[i] = [x-scale*y for x, y in zip(a[i], a[j], strict=True)]
    return [row[n:] for row in a]


def matvec(matrix, vector):
    return [sum(x*y for x, y in zip(row, vector, strict=True)) for row in matrix]


def krawczyk(f, jac, domain, preconditioner=None):
    """Centered interval image and ordinary infinity contraction bound.

    jac accepts interval coordinates and returns an enclosure, including
    segment slopes if the function is piecewise smooth with matching values.
    """
    n = len(domain)
    c = [(v.lo+v.hi)/2 for v in domain]
    point = [interval(v) for v in c]
    jp = jac(point)
    if preconditioner is None:
        if any(v.lo != v.hi for row in jp for v in row):
            raise ValueError("midpoint Jacobian is not a point")
        preconditioner = inverse([[v.lo for v in row] for row in jp])
    if preconditioner is None or inverse(preconditioner) is None:
        return "singular preconditioner", (), None
    cj = jac(domain)
    m = [[int(i == j)-sum(preconditioner[i][k]*cj[k][j] for k in range(n))
          for j in range(n)] for i in range(n)]
    norm = max(sum(v.magnitude() for v in row) for row in m)
    shift = matvec(preconditioner, f(point))
    variation = matvec(m, [v-x for v, x in zip(domain, c, strict=True)])
    image = tuple(x-s+t for x, s, t in zip(c, shift, variation, strict=True))
    inside = all(v.strictly_inside(y) for v, y in zip(image, domain, strict=True))
    return ("certified" if inside and norm < 1 else "inconclusive"), image, norm


def certify(label, f, jac, domain, preconditioner=None):
    status, image, norm = krawczyk(f, jac, domain, preconditioner)
    require(status == "certified", label + ": " + status)
    print(label, "K =", ", ".join(map(str, image)), "norm =", norm)
    return image


def det2(matrix):
    (a, b), (c, d) = matrix
    return a*d-b*c


# Frozen finite-volume modal pencil, in physical units.
RAW, SAFE = Q(3, 4), Q(64, 231)
PEAKS = ((Q(1, 4), Q(3, 4), 512), (Q(23, 128), Q(109, 128), 384))
PARAMETERS = (Interval(Q(1, 8), Q(1, 4)), Interval(Q(1, 8), Q(1, 4)),
              Interval(Q(1, 4), Q(3, 8)), Interval(Q(1, 16), Q(1, 8)),
              Interval(Q(3, 4), Q(3, 2)))
MID = tuple((v.lo+v.hi)/2 for v in PARAMETERS)


def loss(k, electron, ion, gamma, boost):
    return ((Q(1, 8)+k*(electron+boost)+gamma, -gamma),
            (-2*gamma, Q(1, 8)+k*(ion+boost)+2*gamma))


def pencil(a, theta, h):
    m = tuple(tuple(int(i == j)+theta*h*a[i][j] for j in range(2)) for i in range(2))
    n = tuple(tuple(int(i == j)-(1-theta)*h*a[i][j] for j in range(2)) for i in range(2))
    return m, n


def polynomial(a, theta, h, radius=Q(1)):
    m, n = pencil(a, theta, h)

    def p(z):
        return det2(tuple(tuple(radius*z*m[i][j]-n[i][j] for j in range(2))
                          for i in range(2)))

    plus, minus, constant = p(1), p(-1), p(0)
    return (plus+minus)/2-constant, (plus-minus)/2, constant


def poly_value(coeffs, z):
    l, b, c = coeffs
    return (l*z+b)*z+c


def schur(coeffs):
    l, b, c = coeffs
    return l > 0 and l-c > 0 and l+c > 0 and l+b+c > 0 and l-b+c > 0


def check_envelope(h, boost, radius):
    # W=diag(2,1) makes A self-adjoint. Ordered eigenvalues increase
    # with each nonnegative rate, decrease of G with loss and increase
    # with theta give a rigorous enclosure by these extremal pencils.
    theta, e, i, g, _ = PARAMETERS
    for t, ee, ii, gg, bb in ((theta.hi, e.lo, i.lo, g.lo, Q(0)),
                              (theta.lo, e.hi, i.hi, g.hi, boost)):
        a = loss(2, ee, ii, gg, bb)
        require(all(1-(1-t)*h*a[j][j] >= 0 for j in range(2)), "N diagonal")
        for k in (0, 1, 3):
            a = loss(k, ee, ii, gg, bb)
            require(det2(a) > 0 and a[0][0] > 0 and a[1][0] == 2*a[0][1],
                    "weighted positive loss")
            require(schur(polynomial(a, t, h, radius)), "spectral envelope")


def transport():
    theta, e, i, gamma, beta = MID
    a = loss(3, e, i, gamma, beta)
    coeffs = polynomial(a, theta, RAW)
    l, b, c = coeffs
    require((l-c, l+c, l+b+c, l-b+c) ==
            (Q(-10869, 65536), Q(5657225, 1048576), Q(88497, 8192), Q(-6583, 524288)),
            "mode-3 factors from exact-torax-transport-boxes")
    require(l*l-c*c < 0 and (l*l-c*c)**2-(b*(l-c))**2 < 0, "two Schur minors")
    require(1-(1-theta)*RAW*loss(2, e, i, gamma, beta)[1][1] == Q(-965, 1024),
            "explicit-side diagonal")
    # Certify the root below -1, using a bracket search with exact arithmetic.
    f = lambda z: (poly_value(coeffs, z[0]),)
    jac = lambda z: ((2*l*z[0]+b,),)
    left, right = Q(-2), Q(-1)
    require(poly_value(coeffs, left) > 0 > poly_value(coeffs, right), "unstable bracket")
    for _ in range(12):
        middle = (left+right)/2
        if poly_value(coeffs, middle) > 0:
            left = middle
        else:
            right = middle
    # Widen the small bracket slightly to give a strict inclusion.
    center = (left+right)/2
    root_box = box((center,), Q(1, 4096))
    image = certify("transport multiplier", f, jac, root_box)
    require(Q(-9, 8) < image[0].lo < image[0].hi < Q(-11, 10), "certified unstable multiplier")

    for name, (cx, cy, w) in zip("AB", PEAKS, strict=True):
        for n in (16, 32, 64):
            dist = sum(min((Q(j, n-1)-v)**2 for j in range(n)) for v in (cx, cy))
            boost = PARAMETERS[-1].hi/(1+w*w*dist)
            check_envelope(RAW, boost, Q(1))
            print("transport", name, "grid", n, "max boost/beta", boost/PARAMETERS[-1].hi)
        dist = (Q(1, 2)-cx)**2+(Q(1, 2)-cy)**2
        centre_boost = beta/(1+w*w*dist)
        require(all(schur(polynomial(loss(k, e, i, gamma, centre_boost), theta, RAW))
                    for k in (0, 1, 3)), "full centre spectra")
        require(all(1-(1-theta)*RAW*loss(2, e, i, gamma, centre_boost)[j][j] > 0
                    for j in range(2)), "full centre positivity")

        # Full seven-dimensional tick neighbourhood. Use endpoint eigenvalue
        # monotonicity, rather than a dependency-inflated determinant interval.
        tick = Q(1, 256)
        xy = Q(1, 4096)
        require(0 < cx-xy < cx+xy < 1 and 0 < cy-xy < cy+xy < 1, "interior x/y")
        require(all(v.lo < m-tick < m+tick < v.hi for v, m in zip(PARAMETERS, MID)),
                "interior rates")
        for sign in (-1, 1):
            boost = (beta-tick)/(1+2*w*w*xy*xy) if sign < 0 else beta+tick
            extremal = polynomial(loss(3, e+sign*tick, i+sign*tick, gamma+sign*tick, boost),
                                   theta-sign*tick, RAW)
            require(poly_value(extremal, Q(-1)) < 0, "open instability pocket")
        print("transport", name, "seven-dimensional interior pocket certified")

        # On y=cy, fixed midpoint rates, p(-1) is zero when
        # det(2I-h(1-2theta)A_3)=0. Set r=w*(x-cx) and solve.
        def boundary(z):
            r = z[0]
            extra = beta/(1+r.square())
            mat = loss(3, e, i, gamma, extra)
            s = RAW*(1-2*theta)
            return (det2(((2-s*mat[0][0], -s*mat[0][1]),
                          (-s*mat[1][0], 2-s*mat[1][1]))),)

        def boundary_jac(z):
            r = z[0]
            extra = beta/(1+r.square())
            extra_p = -2*beta*r/(1+r.square()).square()
            mat = loss(3, e, i, gamma, extra)
            s = RAW*(1-2*theta)
            return ((-3*s*extra_p*(4-s*(mat[0][0]+mat[1][1])),),)

        lo, hi = Q(0), Q(1)
        require(boundary((interval(lo),))[0].hi < 0 < boundary((interval(hi),))[0].lo,
                "flip boundary bracket")
        for _ in range(10):
            mid = (lo+hi)/2
            if boundary((interval(mid),))[0].hi < 0:
                lo = mid
            else:
                hi = mid
        boundary_box = box(((lo+hi)/2,), Q(1, 1024))
        image = certify("transport "+name+" flip boundary r", boundary, boundary_jac, boundary_box)
        require(Q(363, 1000) < image[0].lo < image[0].hi < Q(364, 1000), "flip radius bracket")
        x = cx+image[0]/w
        require(0 < x.lo < x.hi < 1 and boundary_jac(boundary_box)[0][0].lo > 0,
                "transversal interior flip")
        print("transport", name, "boundary x", x)

    check_envelope(SAFE, PARAMETERS[-1].hi, Q(31, 32))
    require(SAFE*(1-PARAMETERS[0].lo)*Q(33, 8) == 1, "sharp N positivity ceiling")
    print("transport both entire closed domains repaired: h=64/231, rho<31/32")


# Exact dimer Hermite sign and augmented exceptional point.
def pt_dimer():
    d = Q(1, 1024)
    centers = ((Q(43, 128), Q(73, 128)), (Q(91, 128), Q(21, 128)))
    minima = ((Q(209311, 58982400), Q(286399, 251920384), Q(3271, 115605504)),
              (Q(68179, 11796480), Q(8383, 251920384), Q(161023, 1040449536)))
    for center, expected in zip(centers, minima):
        for n, minimum in zip((16, 32, 64), expected):

            mindist = sum(min((Q(j, n-1)-c)**2 for j in range(n)) for c in center)
            require(4*(mindist-d*d) == minimum > 0, "PT grid minimum")
        require(-4*d*d == Q(-1, 262144), "PT center")
        hermite = 4*(Interval(d/4, d/2).square()+Interval(d/4, d/2).square()-d*d)
        require(hermite.hi == Q(-1, 524288), "PT negative rectangle")
        f = lambda z: (4*(z[0].square()-d*d),)
        jac = lambda z: ((8*z[0],),)
        certify("PT circle section", f, jac, box((d,), d/4))
        require(krawczyk(f, jac, box((Q(0),), d))[0] == "singular preconditioner",
                "PT symmetric interval rejects")
    f = lambda z: (z[0].square()+z[1].square()-1, 2*z[0])
    jac = lambda z: ((2*z[0], 2*z[1]), (interval(2), interval(0)))
    center = (Q(1, 64), Q(65, 64))
    _, _, norm = krawczyk(f, jac, box(center, Q(1, 16)))
    require(norm == Q(8, 65), "EP2 norm from exact-box-krawczyk-compiler")
    certify("PT augmented EP2", f, jac, box(center, Q(1, 16)))
    require(krawczyk(f, jac, box(center, Q(1)))[0] == "inconclusive", "large EP2 box")


# Nonlinear flux (raw branch).
def flux(g):
    return g*(1+25/(3*(1+g.square())))


def slope(g):
    return (g.square()-4)*(3*g.square()-7)/(3*(1+g.square()).square())


def curvature(g):
    return 50*g*(g.square()-3)/(3*(1+g.square()).square()*(1+g.square()))


def profile_f(source):
    return lambda z: (flux(z[0])-source,)


def profile_jac(z):
    return ((slope(z[0]),),)


def folds():
    join, r = Q(16, 3), Q(1, 2**21)
    # Exact clearing: 3(1+g^2)(q(g)-16/3)=(g-2)^2(3g-4).
    for g in map(Q, range(-2, 4)):
        require(3*(1+g*g)*(flux(interval(g)).lo-join) == (g-2)**2*(3*g-4),
                "join cubic identity")
    require(flux(interval(2)).lo == join and slope(interval(2)).lo == 0, "double root")
    require(curvature(interval(2)).lo == Q(4, 15), "raw curvature at fold")
    certify("transport low root at join", profile_f(join), profile_jac, box((Q(4, 3),), r))
    require(krawczyk(profile_f(join), profile_jac, box((Q(2),), r))[0] ==
            "singular preconditioner", "singular fold centered")
    status, _, norm = krawczyk(profile_f(join), profile_jac, box((2+r/2,), r))
    require(status == "inconclusive" and norm >= 1, "off-center fold must reject")
    # Augment q(g)-S=0 with q'(g)=0, using a differentiable raw law.
    f = lambda z: (flux(z[0])-z[1], slope(z[0]))
    jac = lambda z: ((slope(z[0]), interval(-1)), (curvature(z[0]), interval(0)))
    certify("transport lower augmented fold", f, jac, box((Q(2), join), r))
    upper = (Q(3203453, 2**21), Q(11212085, 2**21))
    certify("transport upper augmented fold", f, jac, box(upper, r), [[0, -2], [-1, 0]])
    gbox = box(upper, r)[0]
    require(gbox.lo**2 < Q(7, 3) < gbox.hi**2, "upper fold squared gradient")
    sbox = box(upper, r)[1]
    require(sbox.lo**2 < Q(343, 12) < sbox.hi**2, "upper fold squared load")
    # Clipped branch has the same minimum and positive one-sided curvatures.
    # Enclose the generalized segment Jacobian, splitting segments at g=2.
    def clipped_jac(z):
        g = z[0]
        if g.hi <= 2:
            return jac(z)
        if g.lo >= 2:
            return (((4*(g-2)*(3*g-4)/3), interval(-1)),
                    ((24*g-40)/3, interval(0)))
        left = jac((Interval(g.lo, 2), z[1]))
        right = clipped_jac((Interval(2, g.hi), z[1]))
        return tuple(tuple(Interval(min(a.lo, b.lo), max(a.hi, b.hi))
                           for a, b in zip(u, v)) for u, v in zip(left, right))
    def clipped_f(z):
        g, source = z
        if g.hi <= 2:
            return f(z)
        if g.lo >= 2:
            return (g*(7+(5-2*g).square())/3-source,
                    4*(g-2)*(3*g-4)/3)
        left = clipped_f((Interval(g.lo, 2), source))
        right = clipped_f((Interval(2, g.hi), source))
        return tuple(Interval(min(a.lo, b.lo), max(a.hi, b.hi)) for a, b in zip(left, right))

    certify("transport clipped augmented join", clipped_f, clipped_jac, box((Q(2), join), r),
            [[0, Q(2, 3)], [-1, 0]])
    # Full three-cell residual: B^T (q(T1-T2), T2-T3, T3) - S e1.
    def full_f(z):
        t1, t2, t3 = z
        q = flux(t1-t2)
        return (q-join, t2-t3-q, 2*t3-t2)

    def full_jac(z):
        a = slope(z[0]-z[1])
        return ((a, -a, interval(0)), (-a, a+1, interval(-1)),
                (interval(0), interval(-1), interval(2)))

    profile = (Q(4, 3)+2*join, 2*join, join)
    certify("transport full three-cell low equilibrium", full_f, full_jac, box(profile, r))

    # At S=16/3 +/- 2^-54 the clipped-branch count in
    # exact-torax-transport-boxes/FOLDS.md is 1 vs 3 roots.
    # Clear the positive denominator and shift g=2+t to keep cancellations
    # exact even in intervals which are extremely close to the fold.
    for sign in (-1, 1):
        eps = Q(sign, 2**54)
        raw_f = lambda z: (z[0].square()*(2+3*z[0])-3*eps*(5+4*z[0]+z[0].square()),)
        raw_jac = lambda z: ((4*z[0]+9*z[0].square()-3*eps*(4+2*z[0]),),)
        clip_f = lambda z: (4*z[0].square()*(1+z[0])-3*eps,)
        clip_jac = lambda z: ((8*z[0]+12*z[0].square(),),)
        certify("transport near-join low "+str(sign), raw_f, raw_jac,
                box((Q(341, 256)-2,), Q(1, 256)))
        if sign > 0:
            # The boxes in exact-torax-transport-boxes are good brackets, but
            # tighter centering keeps
            # interval derivative dependency from making the test inconclusive.
            for label, fnear, jnear, lo, hi in (
                    ("middle", raw_f, raw_jac, Q(-4, 2**27), Q(-2, 2**27)),
                    ("high", clip_f, clip_jac, Q(1, 2**28), Q(3, 2**28))):
                left_sign = fnear((interval(lo),))[0].lo > 0
                require(left_sign != (fnear((interval(hi),))[0].lo > 0), "near fold bracket")
                for _ in range(8):
                    mid = (lo+hi)/2
                    if (fnear((interval(mid),))[0].lo > 0) == left_sign:
                        lo = mid
                    else:
                        hi = mid
                center = (lo+hi)/2
                certify("transport near-join "+label, fnear, jnear, box((center,), hi-lo))
        # Monotonic flux on (0,sqrt(7/3)), (sqrt(7/3),2), (2,infty)
        # gives completeness once compared to both critical loads.
        load = join+eps
        require(0 < load and load*load < Q(343, 12), "load below upper fold")
        require((load > join) == (sign > 0), "load relative to lower fold")
        print("transport clipped root count by monotonicity", sign, 3 if sign > 0 else 1)
    print("transport fold loads 16/3 and 7*sqrt(7/3)/2; singular fixed-load profile persists")


def main():
    require(Interval(-2, 3).square() == Interval(0, 9), "square crossing zero")
    require(Interval(2, 3)/Interval(-2, -1) == Interval(-3, -1), "negative division")
    for invalid in (lambda: Interval("1", 2), lambda: Interval(2, 1),
                    lambda: interval(1)/Interval(-1, 1), lambda: Interval(Q(1), None)):
        try:
            invalid()
        except (TypeError, ValueError, ZeroDivisionError):
            require(True, "invalid input rejected")
        else:
            raise ArithmeticError("invalid interval accepted")
    # A zero outside a box is a genuine exclusion control; boundary contact
    # and zero preconditioner cannot be promoted to a unique-zero certificate.
    f = lambda z: (z[0]-1,)
    jac = lambda z: ((interval(1),),)
    require(krawczyk(f, jac, (Interval(0, 1),))[0] == "inconclusive", "boundary contact")
    require(krawczyk(f, jac, (Interval(0, 2),), [[0]])[0] == "singular preconditioner",
            "singular C")
    require((Interval(2, 3)-1).lo > 0, "nonvanishing interval control")
    status, image, _ = krawczyk(f, jac, (Interval(2, 3),))
    require(status == "inconclusive" and image[0].hi < 2, "Krawczyk no-root exclusion")
    f2 = lambda z: (z[0].square(),)
    j2 = lambda z: ((2*z[0],),)
    require(krawczyk(f2, j2, box((Q(1, 64),), Q(1, 16)))[2] == 4,
            "singular-root noncontraction")
    pt_dimer()
    transport()
    folds()
    print(f"PASS: {checks} exact checks; full-domain safety at h=3/4 FALSE; repaired safety TRUE")


if __name__ == "__main__":
    main()
