#!/usr/bin/env python3
"""Exact witnesses and counterexamples for lean/AvianSyncPureMath.lean.

Algebra runs over the rationals and the Gaussian rationals. Statements that involve
transcendental functions are checked either on rational points of the unit circle, where
they become algebraic, or in floating point with an explicit residual bound; the second
kind is labelled "float" in the output.

Each check lists the Lean theorems it illustrates. It tests finitely many instances, or the
algebraic identity behind the theorem; the general statements are proved in the Lean file.

Every negative control feeds a violated hypothesis to the same routine that the positive
checks use, and must fail with the obstruction named in advance.

Usage: python3 -I -B verify_avian_sync_math.py
Exit status 0 only if every check passes and every control is rejected as predicted.
"""

import cmath
import math
import sys
from fractions import Fraction as F
from itertools import product


class Obstruction(Exception):
    """A claim failed for the named reason."""

    def __init__(self, tag, detail=""):
        super().__init__(f"{tag}: {detail}" if detail else tag)
        self.tag = tag


def need(cond, tag, detail=""):
    if not cond:
        raise Obstruction(tag, detail)


CHECKS = []
CONTROLS = []


def check(pillar, title, theorems, kind="exact"):
    def register(fn):
        CHECKS.append((pillar, title, theorems.split(), kind, fn))
        return fn
    return register


def control(title, tag):
    def register(fn):
        CONTROLS.append((title, tag, fn))
        return fn
    return register


class Rng:
    """Fixed linear congruential generator, so samples do not depend on the interpreter."""

    def __init__(self, seed):
        self.state = seed

    def below(self, n):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (self.state >> 33) % n

    def rat(self, size=9, den=5):
        return F(self.below(2 * size + 1) - size, 1 + self.below(den))

    def pos(self, size=9, den=5):
        return F(1 + self.below(size), 1 + self.below(den))

    def vec(self, n=3):
        return [self.rat() for _ in range(n)]


class G:
    """Gaussian rational."""

    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re, self.im = F(re), F(im)

    @staticmethod
    def of(x):
        return x if isinstance(x, G) else G(x)

    def __add__(self, o):
        o = G.of(o)
        return G(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-G.of(o))

    def __rsub__(self, o):
        return G.of(o) - self

    def __mul__(self, o):
        o = G.of(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return G(self.re, -self.im)

    def abs2(self):
        return self.re ** 2 + self.im ** 2

    def __truediv__(self, o):
        o = G.of(o)
        return self * o.conj() * G(1 / o.abs2())

    def __rtruediv__(self, o):
        return G.of(o) / self

    def __pow__(self, n):
        base = self if n >= 0 else 1 / self
        out = G(1)
        for _ in range(abs(n)):
            out = out * base
        return out

    def __eq__(self, o):
        o = G.of(o)
        return self.re == o.re and self.im == o.im

    __hash__ = None


# ---------------------------------------------------------------- linear algebra

def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def add(*vs):
    return [sum(c, F(0)) for c in zip(*vs)]


def scale(c, v):
    return [c * x for x in v]


def matmul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0)) for j in range(len(b[0]))]
            for i in range(len(a))]


def matvec(a, v):
    return [sum((row[k] * v[k] for k in range(len(v))), F(0)) for row in a]


def transpose(a):
    return [list(r) for r in zip(*a)]


def dagger(a):
    return [[G.of(x).conj() for x in r] for r in zip(*a)]


def det2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def charpoly(a):
    """Monic characteristic polynomial, highest degree first (Faddeev-LeVerrier)."""
    n = len(a)
    coeffs = [F(1)]
    m = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        m = matmul(a, m)
        for i in range(n):
            m[i][i] += coeffs[-1]
        am = matmul(a, m)
        coeffs.append(-sum((am[i][i] for i in range(n)), F(0)) / k)
    return coeffs


def cubic_disc(p):
    _, a, b, c = p
    return a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * c - 27 * c * c + 18 * a * b * c


def nullspace(rows, ncols):
    """Basis of the kernel of a Gaussian rational matrix."""
    rows = [[G.of(x) for x in r] for r in rows]
    pivots, r = [], 0
    for c in range(ncols):
        hit = next((i for i in range(r, len(rows)) if not rows[i][c] == 0), None)
        if hit is None:
            continue
        rows[r], rows[hit] = rows[hit], rows[r]
        lead = rows[r][c]
        rows[r] = [x / lead for x in rows[r]]
        for i in range(len(rows)):
            if i != r and not rows[i][c] == 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    basis = []
    for free in (c for c in range(ncols) if c not in pivots):
        v = [G(0)] * ncols
        v[free] = G(1)
        for i, c in enumerate(pivots):
            v[c] = -rows[i][free]
        basis.append(v)
    return basis


def rational_sqrt(x):
    """Exact square root of a rational square."""
    n, d = math.isqrt(x.numerator), math.isqrt(x.denominator)
    need(n * n == x.numerator and d * d == x.denominator, "not-a-rational-square", str(x))
    return F(n, d)


def circle(t):
    """Rational point (cos, sin) with tan(half angle) = t."""
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


# ---------------------------------------------------------------- pillar 1a: spin graph

def field(J, W, v, i):
    return scale(J, add([F(0)] * 3, *[scale(W[i][j], v[j]) for j in range(len(v))]))


def total_torque(J, W, v):
    return add(*[cross(v[i], field(J, W, v, i)) for i in range(len(v))])


def spin_rhs(chi, eta, J, W, v, s):
    n = len(v)
    dv = [scale(1 / chi, cross(s[i], v[i])) for i in range(n)]
    ds = [add(cross(v[i], field(J, W, v, i)), scale(-eta / chi, s[i])) for i in range(n)]
    return dv, ds


def energy_rate(chi, J, W, v, s, dv, ds):
    n = len(v)
    kin = sum((dot(s[i], ds[i]) for i in range(n)), F(0)) / chi
    exch = sum((W[i][j] * (dot(dv[i], v[j]) + dot(v[i], dv[j]))
                for i in range(n) for j in range(n)), F(0))
    return kin - J / 2 * exch


def random_weights(rng, n, symmetric=True):
    W = [[rng.pos() if i != j else F(0) for j in range(n)] for i in range(n)]
    if symmetric:
        W = [[W[min(i, j)][max(i, j)] for j in range(n)] for i in range(n)]
    return W


def verify_zero_torque(J, W, v):
    need(all(x == 0 for x in total_torque(J, W, v)), "nonzero-total-torque")


def verify_dissipation(chi, eta, J, W, v, s):
    dv, ds = spin_rhs(chi, eta, J, W, v, s)
    rate = energy_rate(chi, J, W, v, s, dv, ds)
    need(rate == -(eta / chi ** 2) * sum((dot(x, x) for x in s), F(0)), "energy-identity")
    need(rate <= 0, "energy-increases")


@check(1, "heading norm constant, spin-heading product decays at rate eta/chi, any driving field",
       "hasDerivAt_dot linear_decay spin_pair_invariants ism_norm_sq_const "
       "ism_spin_dot_heading ism_orthogonality_preserved")
def _():
    a, y = F(3, 7), [F(5, 2)]                            # y' = -a y as a power series
    for n in range(1, 12):
        y.append(-a * y[-1] / n)
        need(y[n] == y[0] * (-a) ** n / math.factorial(n), "decay-series")
    rng = Rng(1)
    for _i in range(60):
        v, s, h = rng.vec(), rng.vec(), rng.vec()
        chi, eta = rng.pos(), rng.pos()
        dv = scale(1 / chi, cross(s, v))
        ds = add(cross(v, h), scale(-eta / chi, s))
        need(2 * dot(v, dv) == 0, "norm-drift")
        need(dot(ds, v) + dot(s, dv) == -(eta / chi) * dot(s, v), "constraint-rate")


@check(1, "symmetric weights: torque sum 0, total spin rate -(eta/chi) S, dH/dt = -(eta/chi^2) sum |s|^2",
       "exchange_torque_sum_zero ism_total_spin ism_total_spin_conserved "
       "ism_energy_dissipation ism_energy_antitone")
def _():
    rng = Rng(2)
    for n in (2, 3, 4, 5, 6):
        for _i in range(6):
            W = random_weights(rng, n)
            v, s = [rng.vec() for _j in range(n)], [rng.vec() for _j in range(n)]
            chi, eta, J = rng.pos(), rng.pos(), rng.pos()
            verify_zero_torque(J, W, v)
            verify_dissipation(chi, eta, J, W, v, s)
            _dv, ds = spin_rhs(chi, eta, J, W, v, s)
            need(add(*ds) == scale(-eta / chi, add(*s)), "total-spin-rate")
            _dv, ds = spin_rhs(chi, F(0), J, W, v, s)
            need(all(x == 0 for x in add(*ds)), "total-spin-rate")


def separating_headings(n, i, j):
    return [[F(0), F(1), F(0)] if a == j else [F(0), F(0), F(1)] if a == i
            else [F(1), F(0), F(0)] for a in range(n)]


@check(1, "the test headings read off J (W_ji - W_ij), so zero torque forces symmetry",
       "spin_conservation_iff_symmetric")
def _():
    rng = Rng(3)
    for n in (3, 4, 5):
        W = random_weights(rng, n, symmetric=False)
        J = rng.pos()
        for i, j in product(range(n), repeat=2):
            if i != j:
                got = total_torque(J, W, separating_headings(n, i, j))[0]
                need(got == J * (W[j][i] - W[i][j]), "torque-readout")


# ---------------------------------------------------------------- pillar 1b: brackets

def se3(x, y):
    return cross(x[0], y[0]), add(cross(x[0], y[1]), scale(-1, cross(y[0], x[1])))


def lp(s, v, f, g):
    a, b = se3(f, g)
    return dot(s, a) + dot(v, b)


def ham_field(s, v, h):
    return add(cross(h[0], s), cross(h[1], v)), cross(h[0], v)


@check(1, "se(3) bracket: skew, Jacobi; Lie-Poisson bracket: skew, generated by its field, Casimirs",
       "se3Bracket_skew se3Bracket_jacobi hamField_generates_bracket lpBracket_skew "
       "reversible_power_zero casimir_heading_norm casimir_spin_dot_heading hamField_is_ism")
def _():
    rng = Rng(4)
    zero = [F(0)] * 3
    for _i in range(40):
        x, y, z = [(rng.vec(), rng.vec()) for _j in range(3)]
        s, v, h, chi = rng.vec(), rng.vec(), rng.vec(), rng.pos()
        a, b = se3(x, y), se3(y, x)
        need(all(add(a[k], b[k]) == zero for k in (0, 1)), "bracket-skew")
        cyc = [se3(x, se3(y, z)), se3(y, se3(z, x)), se3(z, se3(x, y))]
        need(all(add(*[c[k] for c in cyc]) == zero for k in (0, 1)), "jacobi")
        need(lp(s, v, x, y) == -lp(s, v, y, x) and lp(s, v, x, x) == 0, "poisson-skew")
        hs, hv = ham_field(s, v, y)
        need(lp(s, v, x, y) == dot(x[0], hs) + dot(x[1], hv), "poisson-generator")
        need(lp(s, v, x, (zero, scale(2, v))) == 0, "casimir")
        need(lp(s, v, x, (v, s)) == 0, "casimir")
        ds, dv = ham_field(s, v, (scale(1 / chi, s), scale(-1, h)))
        need(ds == cross(v, h) and dv == scale(1 / chi, cross(s, v)), "spin-field")


def friction(eta, T, chi, s, x):
    r = add(x[0], scale(-x[1] / chi, s))
    return scale(eta * T, r), -(eta * T / chi) * dot(s, r)


def verify_annihilates(image):
    need(all(x == 0 for x in image), "energy-degeneracy-fails")


def pair(x, y):
    return dot(x[0], y[0]) + x[1] * y[1]


@check(1, "friction with bath coordinate: symmetric, one square, energy degenerate, entropy drive",
       "friction_symm friction_quadratic friction_psd friction_energy_degenerate "
       "friction_entropy_drive bare_friction_degenerate_iff")
def _():
    rng = Rng(5)
    for _i in range(40):
        eta, T, chi, s = rng.pos(), rng.pos(), rng.pos(), rng.vec()
        x, y = (rng.vec(), rng.rat()), (rng.vec(), rng.rat())
        need(pair(y, friction(eta, T, chi, s, x)) == pair(x, friction(eta, T, chi, s, y)),
             "friction-symmetry")
        r = add(x[0], scale(-x[1] / chi, s))
        q = pair(x, friction(eta, T, chi, s, x))
        need(q == eta * T * dot(r, r) and q >= 0, "friction-square")
        r, e = friction(eta, T, chi, s, (scale(1 / chi, s), F(1)))
        verify_annihilates([*r, e])
        need(friction(eta, T, chi, s, ([F(0)] * 3, 1 / T))
             == (scale(-eta / chi, s), eta / chi ** 2 * dot(s, s)), "entropy-drive")
        bare = scale(eta, scale(1 / chi, s))
        need((bare == [F(0)] * 3) == (s == [F(0)] * 3), "bare-friction")


def verify_gradient_flow_spectrum(A):
    """A = -M H with M >= 0 and H symmetric forces a real spectrum."""
    p = charpoly(A)
    disc = p[1] ** 2 - 4 * p[2] if len(A) == 2 else cubic_disc(p)
    need(disc >= 0, "rotation-is-not-a-gradient-flow", f"discriminant {disc}")


def cross_matrix(b):
    """Matrix of v -> v x b."""
    return [[F(0), b[2], -b[1]], [-b[2], F(0), b[0]], [b[1], -b[0], F(0)]]


@check(1, "M H with M >= 0, H symmetric has real spectrum; v -> v x b has discriminant -4 |b|^6",
       "gradient_flow_no_rotation no_magnetic_law_from_friction oscillator_not_gradient")
def _():
    rng = Rng(6)
    for n in (2, 3):
        for _i in range(40):
            B = [[rng.rat() for _j in range(n)] for _k in range(n)]
            M = matmul(B, transpose(B))
            H = [[rng.rat() for _j in range(n)] for _k in range(n)]
            H = [[H[min(i, j)][max(i, j)] for j in range(n)] for i in range(n)]
            verify_gradient_flow_spectrum(scale_matrix(F(-1), matmul(M, H)))
    for _i in range(20):
        b = rng.vec()
        need(cubic_disc(charpoly(cross_matrix(b))) == -4 * dot(b, b) ** 3, "rotation-disc")


def scale_matrix(c, a):
    return [[c * x for x in r] for r in a]


def cayley(a, v):
    w = cross(a, v)
    return add(v, scale(2 / (1 + dot(a, a)), add(w, cross(a, w))))


@check(1, "Cayley step: norm and axis component preserved exactly over 60 composed steps",
       "cayley_den_pos cayley_norm_sq cayley_axis_dot")
def _():
    rng = Rng(7)
    v = [F(1, 3), F(2, 3), F(2, 3)]
    for _i in range(60):
        a = [F(rng.below(3) - 1, 2) for _j in range(3)]
        w = cayley(a, v)
        need(1 + dot(a, a) > 0 and dot(w, w) == 1, "cayley-norm")
        need(dot(a, w) == dot(a, v), "cayley-axis")
        v = w


@check(1, "planar headings: torque is (0,0,sum W sin(th_j - th_i)); gradient-squared term drops out",
       "heading_deriv planar_torque_exact planar_graph_reduction collective_turn")
def _():
    rng = Rng(8)
    for n in (2, 4, 5):
        W, J = random_weights(rng, n), rng.pos()
        cs = [circle(rng.rat()) for _i in range(n)]
        v = [[c, s, F(0)] for c, s in cs]
        for i in range(n):
            ci, si = cs[i]
            want = J * sum((W[i][j] * (cs[j][1] * ci - cs[j][0] * si) for j in range(n)), F(0))
            need(cross(v[i], field(J, W, v, i)) == [0, 0, want], "planar-torque")
        c, s = cs[0]
        w, thx, thxx = rng.rat(), rng.rat(), rng.rat()
        need(cross([F(0), F(0), w], v[0]) == [-w * s, w * c, 0], "heading-derivative")
        vxx = [-thxx * s - thx ** 2 * c, thxx * c - thx ** 2 * s, F(0)]
        need(cross(v[0], vxx) == [0, 0, thxx], "planar-continuum-torque")
        aligned = [v[0]] * n
        need(all(cross(aligned[i], field(J, W, aligned, i)) == [0, 0, 0] for i in range(n)),
             "aligned-torque")


@check(1, "continuum balance: energy density rate + flux gradient = -(eta/chi^2) |s|^2",
       "continuum_energy_balance")
def _():
    rng = Rng(9)
    for _i in range(40):
        chi, eta, J = rng.pos(), rng.pos(), rng.pos()
        v, s, vx, vxx, vxt = [rng.vec() for _j in range(5)]
        vt = scale(1 / chi, cross(s, v))
        ds = add(cross(v, scale(J, vxx)), scale(-eta / chi, s))
        ht = dot(s, ds) / chi + J * dot(vx, vxt)
        qx = -J * (dot(vxx, vt) + dot(vx, vxt))
        need(ht + qx == -(eta / chi ** 2) * dot(s, s), "continuum-balance")


# ---------------------------------------------------------------- pillar 1c: modes and steps

@check(1, "dispersion relation as a polynomial identity in omega",
       "dispersion_iff exists_complex_sqrt quad_root_parts")
def _():
    rng = Rng(10)
    for _i in range(60):
        chi, eta, J, lam = rng.pos(), rng.pos(), rng.pos(), rng.pos()
        w = G(rng.rat(), rng.rat())
        z = G(0, -1) * w
        lhs = chi * z * z + eta * z + J * lam
        sq = (w + G(0, eta / (2 * chi))) ** 2
        need(lhs == -chi * (sq - (J / chi * lam - (eta / (2 * chi)) ** 2)), "dispersion")
        root = G(rng.rat(), rng.rat())
        D = root * root
        need(D == G(root.re ** 2 - root.im ** 2, 2 * root.re * root.im), "square-root")
        a, b = rng.pos(), rng.rat()
        c = -(a * root * root + b * root)
        need(c.re == -(a * (root.re ** 2 - root.im ** 2) + b * root.re), "quadratic-parts")
        need(c.im == -root.im * (2 * a * root.re + b), "quadratic-parts")


@check(1, "damping regimes on either side of eta^2/(4 J chi); slow rate in [K/eta, 2K/eta]",
       "underdamped_root overdamped_root slow_rate_bounds relaxation_rate_bound "
       "optimal_damping_attained")
def _():
    rng = Rng(11)
    for _i in range(60):
        chi, r1, r2 = rng.pos(), rng.pos(), rng.pos()
        eta, K = chi * (r1 + r2), chi * r1 * r2          # real roots -r1, -r2
        need(4 * chi * K <= eta ** 2, "overdamped-regime")
        slow = min(r1, r2)
        need(K / eta <= slow <= 2 * K / eta, "slow-rate")
        need(slow ** 2 <= K / chi, "relaxation-bound")
        a, b = rng.pos(), rng.pos()                      # roots -a +- i b
        eta, K = 2 * chi * a, chi * (a * a + b * b)
        z = G(-a, b)
        need(chi * z * z + eta * z + K == 0 and K > eta ** 2 / (4 * chi), "underdamped-regime")
        need(b * b == K / chi - (eta / (2 * chi)) ** 2 and a * a <= K / chi, "underdamped-root")
        K1 = chi * a * a                                 # eta = 2 sqrt(chi K1)
        need(eta ** 2 == 4 * chi * K1 and K >= K1 and z.re == -rational_sqrt(K1 / chi),
             "critical-damping")


@check(1, "critical diameter 2 pi sqrt(J chi)/eta (rational enclosure of pi); transit crossover",
       "critical_diameter transit_crossover")
def _():
    lo, hi = F(314159265, 10 ** 8), F(314159266, 10 ** 8)
    decided = 0
    for a, b, eta, L in product((1, 2, 3), (1, 2), (1, 2, 5), range(1, 30)):
        chi, J = F(a, b), F(a * b)                       # J chi = a^2, J / chi = b^2
        lhs_lo, lhs_hi = (lo / L) ** 2, (hi / L) ** 2
        crit = F(eta) ** 2 / (4 * J * chi)
        if crit < lhs_lo:
            need(L < 2 * hi * a / eta, "critical-diameter")
            decided += 1
        elif crit > lhs_hi:
            need(L > 2 * lo * a / eta, "critical-diameter")
            decided += 1
        need((F(L) / b < eta / J * L ** 2) == (F(a, eta) < L), "transit-crossover")
    need(decided == 3 * 2 * 3 * 29, "undecided-point")


def inside_unit_circle(p, q):
    """Exact test that both roots of z^2 - p z + q lie in the open unit disc."""
    if p * p < 4 * q:
        return q < 1
    return abs(p) < 2 and 1 - p + q > 0 and 1 + p + q > 0


def verify_steps_decay(a, x):
    """Damped centred leapfrog (1+a) z^2 - (2-x) z + (1-a)."""
    p, q = (2 - x) / (1 + a), (1 - a) / (1 + a)
    need(inside_unit_circle(p, q), "root-outside-open-unit-disc", f"a={a} x={x}")


def verify_explicit_friction(b, x):
    need(inside_unit_circle(2 - b - x, 1 - b), "root-outside-open-unit-disc", f"b={b} x={x}")


def verify_unimodular(x):
    disc = (2 - x) ** 2 - 4
    need(disc <= 0, "real-root-outside-unit-circle", f"x={x}")
    re = (2 - x) / 2
    need(re ** 2 - disc / 4 == 1, "modulus")


@check(1, "Jury region |p| < 1 + q, q < 1 against exact root location on 3721 rational points",
       "jury_lt")
def _():
    for i, j in product(range(-30, 31), repeat=2):
        p, q = F(i, 10), F(j, 20)
        need(inside_unit_circle(p, q) == (abs(p) < 1 + q and q < 1), "jury", f"{p} {q}")


@check(1, "leapfrog limits: damped 0 < x < 4 for every a > 0; undamped 0 <= x <= 4; one-sided x < 4 - 2b",
       "leapfrog_damped_iff leapfrog_unimodular_iff explicit_friction_iff")
def _():
    def holds(fn, *args):
        try:
            fn(*args)
        except Obstruction:
            return False
        return True
    for n in range(-10, 60):
        x = F(n, 10)
        need(holds(verify_unimodular, x) == (0 <= x <= 4), "undamped-region")
        for m in range(1, 26):
            a = F(m, 5)
            need(holds(verify_steps_decay, a, x) == (0 < x < 4), "damped-region")
            need(holds(verify_explicit_friction, a, x) == (0 < x < 4 - 2 * a), "one-sided-region")


def verify_bounded_orbit(x, steps, bound):
    """Undamped leapfrog orbit from (0, 1)."""
    u, w = F(0), F(1)
    for _i in range(steps):
        u, w = w, (2 - x) * w - u
        need(abs(w) <= bound, "linear-or-faster-growth", f"x={x}")


@check(1, "undamped step conserves u^2 + w^2 - (2-x) u w for 200 exact steps; linear growth at x = 4",
       "leapfrog_endpoint_growth")
def _():
    for x in (F(1, 7), F(1), F(9, 4), F(39, 10)):
        u, w = F(1), F(1, 2)
        first = u * u + w * w - (2 - x) * u * w
        for _i in range(200):
            u, w = w, (2 - x) * w - u
            need(u * u + w * w - (2 - x) * u * w == first, "quadratic-invariant")
        need(first > 0, "invariant-definite")
    verify_bounded_orbit(F(1), 100, F(1))                # period 6
    for n in range(100):
        s = [(n + j) * (-1) ** (n + j) for j in range(3)]
        need(s[2] - (2 - 4) * s[1] + s[0] == 0 and abs(s[2]) == n + 2, "endpoint-orbit")


def laplacian(W):
    n = len(W)
    return [[sum(W[i], F(0)) - W[i][i] if i == j else -W[i][j] for j in range(n)]
            for i in range(n)]


@check(1, "graph modes reduce to scalar equations (4-cycle, star, complete graph eigenvectors)",
       "leapfrog_mode telegrapher_mode")
def _():
    cyc = [[F(int((i - j) % 4 in (1, 3))) for j in range(4)] for i in range(4)]
    star = [[F(int((i == 0) != (j == 0))) for j in range(4)] for i in range(4)]
    full = [[F(int(i != j)) for j in range(4)] for i in range(4)]
    cases = [(cyc, [1, -1, 1, -1], 4), (cyc, [1, 0, -1, 0], 2), (star, [3, -1, -1, -1], 4),
             (star, [0, 1, -1, 0], 1), (full, [1, 1, -2, 0], 4)]
    rng = Rng(12)
    for W, u, lam in cases:
        L = laplacian(W)
        u = [F(x) for x in u]
        need(matvec(L, u) == scale(lam, u), "eigenvector")
        for _i in range(10):
            z, a, c = G(rng.rat(), rng.rat()), rng.pos(), rng.pos()
            chi, eta, J = rng.pos(), rng.pos(), rng.pos()
            Lu = [G(x) for x in matvec(L, u)]
            step = (1 + a) * z * z - (2 - c * lam) * z + (1 - a)
            wave = chi * z * z + eta * z + J * lam
            for x, lx in zip(u, Lu):
                need((1 + a) * z * z * x - 2 * z * x + (1 - a) * x + c * z * lx == step * x,
                     "leapfrog-mode")
                need(chi * z * z * x + eta * z * x + J * lx == wave * x, "telegrapher-mode")


def eigen_from_split(b, u, v):
    """z^2 + b z + (p + i q) with roots -b/2 +- (u + i v)."""
    return b * b / 4 - u * u + v * v, -2 * u * v


def verify_directed_mode(b, u, v):
    p, q = eigen_from_split(b, u, v)
    for r in (G(-b / 2 + u, v), G(-b / 2 - u, -v)):
        need(r * r + b * r + G(p, q) == 0, "directed-root")
        need(r.re < 0, "right-half-plane-root", f"p={p} q={q}")


@check(1, "complex Laplacian eigenvalue p + i q: stable iff q^2 < b^2 p; no friction, q != 0 grows",
       "complex_mode_stable_iff complex_mode_undamped_unstable")
def _():
    rng = Rng(13)
    for _i in range(200):
        b, u, v = rng.pos(), rng.rat(), rng.rat()
        p, q = eigen_from_split(b, u, v)
        need(b * b * p - q * q == (b * b - 4 * u * u) * (b * b / 4 + v * v), "stability-factor")
        need((q * q < b * b * p) == (2 * abs(u) < b), "directed-region")
        verify_directed_mode(2 * abs(u) + b, u, v)
        p, q = eigen_from_split(F(0), u, v)
        need((q == 0) == (u == 0 or v == 0), "undamped-split")


@check(1, "light cone of a local update on a 12-point path: data beyond n hops never enters",
       "local_update_cone")
def _():
    def step(x):
        n = len(x)
        return [x[i] + sum((x[j] - x[i] for j in (i - 1, i + 1) if 0 <= j < n), F(0)) / 3
                for i in range(n)]
    rng = Rng(14)
    x = [rng.rat() for _i in range(12)]
    for hit in (0, 5, 11):
        y = list(x)
        y[hit] += 1
        a, b = list(x), list(y)
        for n in range(1, 12):
            a, b = step(a), step(b)
            for i in range(12):
                need(abs(i - hit) <= n or a[i] == b[i], "light-cone")
                need(abs(i - hit) != n or a[i] != b[i], "cone-is-attained")


# ---------------------------------------------------------------- pillar 1d: delay

def delay_family():
    """Rational crossings: (chi omega, eta, hyp) is a Pythagorean triple."""
    for (p, q, h), w, chi in product(((3, 4, 5), (4, 3, 5), (5, 12, 13), (8, 15, 17), (1, 0, 1)),
                                     (F(1), F(1, 2), F(3)), (F(1), F(2, 3))):
        unit = chi * w / p
        yield chi, q * unit, h * unit * w, w, F(p, h), F(q, h)


@check(1, "crossing frequency and critical phase are exact on Pythagorean data; sin(phase)/omega = eta/K",
       "omegaC_spec tauCrit_nonneg tauCrit_undamped delay_crossing tauCrit_lower_bound "
       "delayChar_parts delayChar_of_parts")
def _():
    for chi, eta, K, w, c, s in delay_family():
        need(chi ** 2 * w ** 4 + eta ** 2 * w ** 2 == K ** 2, "crossing-frequency")
        inner = rational_sqrt(eta ** 4 + 4 * chi ** 2 * K ** 2)
        need((inner - eta ** 2) / (2 * chi ** 2) == w ** 2, "closed-form-frequency")
        need(c * eta == s * chi * w and c > 0 and s >= 0, "critical-phase")
        z = G(0, w)
        need(chi * z * z + eta * z + K * G(c, -s) == 0, "crossing-root")
        need(s / w == eta / K, "delay-lower-bound")
        need((eta == 0) == (s == 0), "undamped-critical-delay")


def omega_c(chi, eta, K):
    return math.sqrt((math.sqrt(eta ** 4 + 4 * chi ** 2 * K ** 2) - eta ** 2) / (2 * chi ** 2))


def tau_crit(chi, eta, K):
    w = omega_c(chi, eta, K)
    return math.atan(eta / (chi * w)) / w


def delay_char(chi, eta, K, tau, z):
    return chi * z * z + eta * z + K * cmath.exp(-tau * z)


def right_half_plane_roots(chi, eta, K, tau):
    """Winding number of the characteristic function round a half disc.

    Any root with Re z >= 0 has |z| <= sqrt(K/chi), so radius 2 sqrt(K/chi) holds them all.
    """
    R = 2 * math.sqrt(K / chi)
    n = 6000
    pts = [complex(0, R - 2 * R * k / n) for k in range(n)]
    pts += [R * cmath.exp(1j * math.pi * (k / n - 0.5)) for k in range(n)]
    vals = [delay_char(chi, eta, K, tau, z) for z in pts]
    turn = 0.0
    for a, b in zip(vals, vals[1:] + vals[:1]):
        step = cmath.phase(b / a)
        need(abs(step) < 1, "contour-too-coarse")
        turn += step
    count = turn / (2 * math.pi)
    need(abs(count - round(count)) < 1e-6, "winding-residual")
    return round(count)


def verify_delay_stable(chi, eta, K, tau):
    n = right_half_plane_roots(chi, eta, K, tau)
    need(n == 0, "right-half-plane-root", f"{n} roots")


@check(1, "winding number: no right half-plane root at 0.9 and 0.99 tau_crit, a pair at 1.01 and 1.1",
       "delay_root_im_le delay_quadrant_free delay_stable_below delay_unstable_above "
       "delay_threshold network_delay_stable", kind="float")
def _():
    for chi, eta, K in ((1, 4, 15), (1, 1, 1), (2, 0.5, 3), (0.1, 2, 7), (3, 1, 0.2)):
        t = tau_crit(chi, eta, K)
        for f in (0.9, 0.99):
            verify_delay_stable(chi, eta, K, f * t)
            verify_delay_stable(chi, eta, K / 2, f * t)
        for f in (1.01, 1.1):
            need(right_half_plane_roots(chi, eta, K, f * t) == 2, "missing-unstable-pair")


@check(1, "zero friction: Newton root with positive real part for delays down to 1e-4, residual < 1e-11",
       "undamped_delay_unstable", kind="float")
def _():
    for K, tau in product((0.5, 1.0, 4.0), (1e-4, 1e-3, 1e-2, 0.1, 0.5)):
        z = complex(K * tau / 2, math.sqrt(K))
        for _i in range(60):
            z -= delay_char(1, 0, K, tau, z) / (2 * z - tau * K * cmath.exp(-tau * z))
        need(abs(delay_char(1, 0, K, tau, z)) < 1e-11, "newton-residual")
        need(z.real > K * tau / 4, "undamped-growth-rate")


@check(1, "crossing frequency rises and critical delay falls with the eigenvalue; tau_crit >= eta/K",
       "omegaC_mono tauCrit_antitone", kind="float")
def _():
    for chi, eta in product((0.2, 1.0, 5.0), (0.1, 1.0, 6.0)):
        Ks = [0.1 * 1.3 ** j for j in range(30)]
        ws = [omega_c(chi, eta, K) for K in Ks]
        ts = [tau_crit(chi, eta, K) for K in Ks]
        need(all(a < b for a, b in zip(ws, ws[1:])), "frequency-order")
        need(all(a > b for a, b in zip(ts, ts[1:])), "delay-order")
        need(all(t >= eta / K * (1 - 1e-9) for t, K in zip(ts, Ks)), "delay-lower-bound")


# ---------------------------------------------------------------- pillar 2: kernels

@check(2, "one decaying root per symbol; real and imaginary parts; attenuation below sqrt(lambda_c)",
       "decaying_root_exists_unique re_im_ext telegrapher_symbol_iff attenuation_bound")
def _():
    rng = Rng(20)
    for _i in range(80):
        kap = rng.pos()
        k = kap + rng.pos()                              # k > kappa so that chi > 0
        J, w = rng.pos(), rng.pos()
        chi, eta = J * (k * k - kap * kap) / w ** 2, 2 * kap * k * J / w
        g = G(kap, -k)
        D = G(-chi * w ** 2 / J, -eta * w / J)
        need(g * g == D and (-g) * (-g) == D and g.re > 0 > (-g).re, "decaying-root")
        need(kap ** 2 < eta ** 2 / (4 * J * chi), "attenuation-bound")


@check(2, "transfer factor: T' = -gT, semigroup law, factorisation on ordered triples, backtrack defect",
       "transfer_deriv green1_ratio transfer_add green1_factor green1_backtrack_defect")
def _():
    rng = Rng(21)
    g = G(F(2, 3), F(-5, 4))
    series = [(-g) ** n / G(math.factorial(n)) for n in range(16)]   # T as a power series
    for n in range(1, 16):
        need(n * series[n] == -g * series[n - 1], "transfer-derivative")
    for _i in range(12):
        t = G(F(1 + rng.below(4), 6), F(rng.below(5) - 2, 6))    # t = exp(-g h), |t| < 1
        def T(n, t=t):
            return t ** n
        for x, y, z in product(range(0, 5), repeat=3):
            if x >= y >= z:
                verify_factorises(T, x - y, y - z)
        for p, q in product(range(1, 5), repeat=2):
            need(T(p) * T(q) == T(abs(p - q)) * T(2 * min(p, q)), "defect-formula")
            need(not T(p) * T(q) == T(abs(p - q)), "defect-nonzero")


def verify_factorises(T, p, q):
    """Normalised kernel at signed displacements p, q against p + q."""
    need(T(abs(p)) * T(abs(q)) == T(abs(p + q)), "backtrack-defect", f"{p} {q}")


@check(2, "weak form: integral of G (-phi'' + g^2 phi) equals phi(0) for phi = (R^2 - x^2)^2 (1 + cx)",
       "green1_weak")
def _():
    def deriv(p):
        return [k * c for k, c in enumerate(p)][1:] or [G(0)]

    def half_line(g, p):
        """Integral of exp(-g x) p(x) over [0, R] as (constant part, coefficient of exp(-g R))."""
        parts, power = [], g
        while True:
            parts.append((p, power))
            if len(p) == 1:
                return parts
            p, power = deriv(p), power * g

    def value(p, x):
        return sum((c * G(x) ** k for k, c in enumerate(p)), G(0))

    rng = Rng(22)
    for _i in range(12):
        g, R, c = G(rng.pos(), rng.rat()), rng.pos(), rng.rat()
        base = [R ** 4, 0, -2 * R ** 2, 0, F(1)]
        phi = [G(x) for x in base] + [G(0)]
        for k, x in enumerate(base):
            phi[k + 1] = phi[k + 1] + c * x
        const, edge = G(0), G(0)
        for sign in (1, -1):
            side = [x * sign ** k for k, x in enumerate(phi)]
            dd = deriv(deriv(side)) + [G(0), G(0)]
            f = [g * g * x - y for x, y in zip(side, dd)]
            for p, power in half_line(g, f):
                const = const + value(p, 0) / power
                edge = edge - value(p, R) / power
        need(const / (2 * g) == R ** 4 and edge == 0, "weak-form")


def loxo(a):
    """Diagonal lift; a stands for exp(z/2)."""
    return [[a, G(0)], [G(0), 1 / a]]


@check(2, "diagonal lift: determinant 1, group law, Moebius action multiplies by exp z",
       "loxo_det loxo_add loxo_action green1_is_loxodromic")
def _():
    rng = Rng(23)
    for _i in range(40):
        a, b, m = [G(rng.pos(), rng.rat()) for _j in range(3)]
        A = loxo(a)
        need(det2(A) == 1, "lift-determinant")
        AB = matmul(loxo(a), loxo(b))
        need(all(AB[i][j] == loxo(a * b)[i][j] for i in (0, 1) for j in (0, 1)), "lift-group")
        need((A[0][0] * m + A[0][1]) / (A[1][0] * m + A[1][1]) == a * a * m, "moebius-action")


def verify_spherical_semigroup(t, r, s):
    """4 pi G(r) = t^r / r; the composition constant would have to be 1/(4 pi)."""
    def g4pi(n):
        return t ** n / G(n)
    need(g4pi(r + s) == F(r * s, r + s) * (g4pi(r) * g4pi(s)), "defect-formula")
    need(F(r * s, r + s) == 1, "spreading-prefactor-defect", f"factor {F(r * s, r + s)}")


def rational_det(a):
    a = [list(r) for r in a]
    n, out = len(a), F(1)
    for c in range(n):
        hit = next((i for i in range(c, n) if a[i][c] != 0), None)
        if hit is None:
            return F(0)
        if hit != c:
            a[c], a[hit], out = a[hit], a[c], -out
        out *= a[c][c]
        for i in range(c + 1, n):
            f = a[i][c] / a[c][c]
            a[i] = [x - f * y for x, y in zip(a[i], a[c])]
    return out


@check(2, "spherical kernel: radial equation, defect r s/(r+s), Cauchy determinants nonzero to size 7",
       "green3_radial green3_defect cauchy_kernel_injective green3_full_rank green3_not_separable")
def _():
    rng = Rng(24)
    for _i in range(30):
        g, T, r = G(rng.pos(), rng.rat()), G(rng.pos(), rng.rat()), rng.pos()
        G0 = T / r
        G1 = -g * T / r - T / r ** 2
        G2 = g * g * T / r + 2 * g * T / r ** 2 + 2 * T / r ** 3
        need(G2 + (2 / r) * G1 == g * g * G0, "radial-equation")
    verify_spherical_semigroup(G(F(1, 2), F(1, 3)), 2, 2)          # r s = r + s: factor 1
    for n in range(2, 8):
        r = [F(3 * i + 1, 2) for i in range(n)]
        s = [F(i * i + 1, 3) for i in range(n)]
        d = rational_det([[1 / (x + y) for y in s] for x in r])
        num = den = F(1)
        for i in range(n):
            for j in range(n):
                den *= r[i] + s[j]
                if i < j:
                    num *= (r[j] - r[i]) * (s[j] - s[i])
        need(d == num / den and d != 0, "cauchy-determinant")


def invariant_forms(A):
    """Basis of the P with A^* P A = P, as 2x2 Gaussian rational matrices."""
    rows = [[G(0)] * 4 for _i in range(4)]
    Ad = dagger(A)
    for k in range(4):
        E = [[G(int(2 * i + j == k)) for j in (0, 1)] for i in (0, 1)]
        img = matmul(matmul(Ad, E), A)
        for m in range(4):
            rows[m][k] = img[m // 2][m % 2] - E[m // 2][m % 2]
    return [[[v[0], v[1]], [v[2], v[3]]] for v in nullspace(rows, 4)]


def verify_inner_product(A):
    """Fails if every invariant form has a zero diagonal entry."""
    basis = invariant_forms(A)
    for i in (0, 1):
        need(any(not P[i][i] == 0 for P in basis), "no-positive-definite-invariant-form",
             f"invariant forms: dimension {len(basis)}")


@check(2, "invariant forms: elliptic keeps one; loxodromic with twist none; hyperbolic and parabolic no definite one",
       "unitary_obstruction loxodromic_no_inner_product parabolic_no_inner_product "
       "twisted_loxodromic_no_form")
def _():
    elliptic = loxo(G(F(3, 5), F(4, 5)))
    verify_inner_product(elliptic)
    I = [[G(1), G(0)], [G(0), G(1)]]
    img = matmul(matmul(dagger(elliptic), I), elliptic)
    need(all(img[i][j] == I[i][j] for i in (0, 1) for j in (0, 1)), "elliptic-form")
    need(invariant_forms(loxo(G(1, 1))) == [], "twisted-form")
    hyper = invariant_forms(loxo(G(2)))
    need(len(hyper) == 2 and all(P[0][0] == 0 and P[1][1] == 0 for P in hyper), "hyperbolic-form")
    para = invariant_forms([[G(1), G(1)], [G(0), G(1)]])
    need(all(P[0][0] == 0 for P in para) and len(para) == 2, "parabolic-form")


def verify_det_invariant(A, X):
    Y = matmul(matmul(A, X), dagger(A))
    need(det2(Y) == det2(X), "determinant-not-preserved")


@check(2, "det(A X A^*) = det X for det A = 1; det of a Hermitian matrix is t^2 - x^2 - y^2 - z^2",
       "hermitian_det_invariant hermitian_det_minkowski")
def _():
    rng = Rng(25)
    for _i in range(40):
        a, b, c = [G(rng.pos(), rng.rat()) for _j in range(3)]
        A = [[a, b], [c, (1 + b * c) / a]]
        t, x, y, z = [rng.rat() for _j in range(4)]
        X = [[G(t + z), G(x, -y)], [G(x, y), G(t - z)]]
        need(det2(A) == 1 and det2(X) == t * t - x * x - y * y - z * z, "minkowski-form")
        verify_det_invariant(A, X)


# ---------------------------------------------------------------- pillar 3: neighbour graphs

def knn(d, k):
    n = len(d)
    return [[j != i and sum(1 for l in range(n) if l != i and d[i][l] < d[i][j]) < k
             for j in range(n)] for i in range(n)]


def sq_dist(X):
    return [[sum((a - b) ** 2 for a, b in zip(x, y)) for y in X] for x in X]


def line(*pts):
    return sq_dist([(F(p),) for p in pts])


def adjacency(R):
    return [[F(int(x)) for x in row] for row in R]


def union(R):
    return [[R[i][j] or R[j][i] for j in range(len(R))] for i in range(len(R))]


def mutual(R):
    return [[R[i][j] and R[j][i] for j in range(len(R))] for i in range(len(R))]


def reach(R, i):
    seen, todo = {i}, [i]
    while todo:
        a = todo.pop()
        for b in range(len(R)):
            if R[a][b] and b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


def verify_connected(R, tag):
    need(len(reach(R, 0)) == len(R), tag)


def verify_reciprocal(R):
    n = len(R)
    need(all(R[i][j] == R[j][i] for i in range(n) for j in range(n)), "not-reciprocal")


def verify_same_neighbours(X, f, k):
    need(knn(sq_dist(X), k) == knn(sq_dist([f(x) for x in X]), k), "neighbour-relation-changed")


def random_points(rng, n):
    """Distinct lattice points whose distances from each point are pairwise different."""
    while True:
        X = [(F(rng.below(60)), F(rng.below(60))) for _i in range(n)]
        d = sq_dist(X)
        if all(len({d[i][j] for j in range(n)}) == n for i in range(n)):
            return X


@check(3, "k-nearest relation and its Laplacian unchanged by scaling, rotation, reflection, translation",
       "knn_order_invariant knn_similarity_invariant knn_homothety_invariant "
       "knn_laplacian_homothety_invariant")
def _():
    rng = Rng(30)
    for n in (5, 8, 11):
        X = random_points(rng, n)
        for k in (1, 2, 4):
            for al, (c, s), flip in product((F(1, 50), F(7)), (circle(F(1, 2)), circle(F(-3, 4))), (1, -1)):
                def f(p, al=al, c=c, s=s, flip=flip):
                    x, y = p[0], flip * p[1]
                    return al * (c * x - s * y) + 11, al * (s * x + c * y) - 5
                verify_same_neighbours(X, f, k)
                need(laplacian(adjacency(knn(sq_dist(X), k)))
                     == laplacian(adjacency(knn(sq_dist([f(p) for p in X]), k))), "laplacian")
            d = sq_dist(X)
            need(knn(d, k) == knn([[x ** 3 + x for x in r] for r in d], k), "order-only")


@check(3, "distinct distances: every out-degree equals k; fewer than N - 1 points are closer",
       "knn_out_degree closer_card_lt")
def _():
    rng = Rng(31)
    for n in (4, 7, 10):
        d = sq_dist(random_points(rng, n))
        for k in range(n):
            need(all(sum(row) == k for row in knn(d, k)), "out-degree")
        for i, j in product(range(n), repeat=2):
            if i != j:
                closer = sum(1 for l in range(n) if l != i and d[i][l] < d[i][j])
                need(closer + 1 < n, "closer-count")


def metric_edges(X, r):
    d = sq_dist(X)
    n = len(X)
    return [[i != j and d[i][j] <= r * r for j in range(n)] for i in range(n)]


def verify_metric_nonempty(X, r):
    L = laplacian(adjacency(metric_edges(X, r)))
    need(any(x != 0 for row in L for x in row), "edgeless-laplacian")


def verify_metric_sparse(X, r, degree):
    edges = sum(sum(row) for row in metric_edges(X, r))
    need(edges <= degree * len(X), "complete-graph-edge-count", f"{edges} ordered pairs")


@check(3, "fixed radius: explicit dilation removes every edge, explicit contraction gives N(N-1) ordered pairs",
       "metric_disconnects metric_completes edgeless_laplacian_zero")
def _():
    rng = Rng(32)
    for n in (4, 9):
        X, r = random_points(rng, n), F(10)
        d = [x for row in sq_dist(X) for x in row if x != 0]
        far, near = 2 * r / math.isqrt(int(min(d))), r / (math.isqrt(int(max(d))) + 1)
        big = metric_edges([(far * x, far * y) for x, y in X], r)
        need(not any(map(any, big)), "edge-survives")
        need(all(x == 0 for row in laplacian(adjacency(big)) for x in row), "laplacian-nonzero")
        small = metric_edges([(near * x, near * y) for x, y in X], r)
        need(sum(map(sum, small)) == n * (n - 1), "edge-missing")
    row = [(F(j),) for j in range(10)]
    verify_metric_nonempty(row, F(1))
    verify_metric_sparse(row, F(1), 2)


@check(3, "reciprocity: automatic for two points, fails for 0, 2, 3 with k = 1",
       "knn_reciprocal_of_card_le_two knn_not_reciprocal knn_not_reciprocal_real")
def _():
    for k in range(3):
        verify_reciprocal(knn(line(0, 7), k))
    R = knn(line(0, 2, 3), 1)
    need(R[0][1] and not R[1][0], "witness")


@check(3, "union reachability equals weak connectivity; mutual graph can split; union graph can split",
       "unionRel_symm mutualRel_symm union_reach_iff_weak mutual_can_disconnect union_can_disconnect")
def _():
    rng = Rng(33)
    for n in (3, 6, 9):
        for _i in range(20):
            R = [[i != j and rng.below(6) == 0 for j in range(n)] for i in range(n)]
            verify_reciprocal(union(R))
            verify_reciprocal(mutual(R))
            root = list(range(n))
            for i, j in product(range(n), repeat=2):
                if R[i][j]:
                    a, b = root[i], root[j]
                    root = [a if x == b else x for x in root]
            for i in range(n):
                need(reach(union(R), i) == {j for j in range(n) if root[j] == root[i]},
                     "weak-connectivity")
    R = knn(line(0, 1, 3), 1)
    need(not any(mutual(R)[2]), "mutual-isolates")
    verify_connected(union(R), "union-graph-disconnected")
    R = knn(line(0, 1, 10, 11), 1)
    need(2 not in reach(union(R), 0), "union-splits")


@check(3, "row normalisation breaks symmetry; union and mutual weights give zero total torque",
       "row_normalised_not_symmetric union_knn_restores_spin mutual_knn_restores_spin "
       "directed_knn_breaks_spin")
def _():
    A = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
    verify_reciprocal(A)
    need(F(A[0][1], sum(A[0])) != F(A[1][0], sum(A[1])), "row-normalised")
    rng = Rng(34)
    for n in (4, 7):
        R = knn(sq_dist(random_points(rng, n)), 2)
        v = [[*circle(rng.rat()), F(0)] for _i in range(n)]
        verify_zero_torque(F(3), adjacency(union(R)), v)
        verify_zero_torque(F(3), adjacency(mutual(R)), v)
    R = knn(line(0, 2, 3), 1)
    need(any(total_torque(F(1), adjacency(R), separating_headings(3, 0, 1))), "directed-torque")


FLOCK = [(F(1), F(1)), (F(3), F(3)), (F(4), F(3)), (F(3), F(0)), (F(0), F(2))]


@check(3, "five planar points, k = 2: eigenvalue 2 - m with m^3 + 2m^2 + m - 1 = 0, discriminant -31",
       "flock5_table flock5Lap_eq directed_knn_complex_eigenvalue directed_flock_flutter")
def _():
    R = knn(sq_dist(FLOCK), 2)
    need([[int(x) for x in r] for r in R] == [[0, 0, 0, 1, 1], [1, 0, 1, 0, 0], [0, 1, 0, 1, 0],
                                              [1, 1, 0, 0, 0], [1, 1, 0, 0, 0]], "table")
    L = laplacian(adjacency(R))
    cubic = [F(1), F(2), F(1), F(-1)]
    need(cubic_disc(cubic) == -31, "cubic-discriminant")

    def reduce(p):
        """Remainder modulo the cubic; coefficients lowest degree first."""
        p = [F(x) for x in p] + [F(0)] * 3
        for k in range(len(p) - 1, 2, -1):
            c, p[k] = p[k], F(0)
            for j, a in enumerate((1, 2, 1, -1)):
                if j:
                    p[k - j] -= c * a
        return p[:3]

    u = [[2], [-2, 0, 1], [-2, -2, 0, 1], [0, 1], [0, 1]]
    for i in range(5):
        lhs = [F(0)] * 6
        for j in range(5):
            for k, c in enumerate(u[j]):
                lhs[k] += L[i][j] * c
        for k, c in enumerate(u[i]):
            lhs[k] -= 2 * c
            lhs[k + 1] += c
        need(reduce(lhs) == [0, 0, 0], "eigenvector")
    m = complex(-1.2, 0.7)
    for _i in range(60):
        m -= (m ** 3 + 2 * m * m + m - 1) / (3 * m * m + 4 * m + 1)
    need(abs(m.imag) > 0.5 and cmath.sqrt(-(2 - m)).real > 0.1, "flutter-rate")


# ---------------------------------------------------------------- pillar 4: far field

def cb(n):
    return F(math.comb(2 * n, n), 4 ** n)


def chebyshev(n, c):
    a, b = F(1), c
    for _i in range(n):
        a, b = b, 2 * c * b - a
    return a


def zonal(n, c):
    return sum((cb(a) * cb(n - a) * chebyshev(abs(2 * a - n), c) for a in range(n + 1)), F(0))


def legendre(n, c):
    a, b = F(1), c
    for k in range(1, n + 1):
        a, b = b, ((2 * k + 1) * c * b - k * a) / (k + 1)
    return a


@check(4, "central binomial convolution 4^n; zonal sum equals the Legendre recursion; |P_n| <= 1 = P_n(1)",
       "centralBinom_convolution cb_nonneg cb_le_one cb_convolution zonal_abs_le_one zonal_aligned")
def _():
    for n in range(30):
        need(sum(math.comb(2 * a, a) * math.comb(2 * (n - a), n - a) for a in range(n + 1))
             == 4 ** n, "convolution")
        need(0 <= cb(n) <= 1 and sum((cb(a) * cb(n - a) for a in range(n + 1)), F(0)) == 1,
             "normalised-convolution")
    for n in range(13):
        need(zonal(n, F(1)) == 1, "aligned")
        for j in range(-6, 7):
            c = F(j, 6)
            need(zonal(n, c) == legendre(n, c) and abs(zonal(n, c)) <= 1, "legendre")


def triangle_family():
    """(r, cos t, distance) with 1 - 2 r cos t + r^2 an exact square."""
    for r in (F(1, 5), F(1, 2), F(2, 3), F(9, 10)):
        for j in range(9):
            d = (1 - r) + 2 * r * F(j, 8)
            yield r, (1 + r * r - d * d) / (2 * r), d


def remainder(r, c, d, p):
    return 1 / d - sum((legendre(n, c) * r ** n for n in range(p + 1)), F(0))


def verify_truncation(r, c, d, p, bound):
    need(abs(remainder(r, c, d, p)) <= bound, "remainder-exceeds-bound", f"r={r} p={p}")


@check(4, "remainder of order p at most r^(p+1)/(1-r) on exact triangles, equality when aligned",
       "zonal_generating geometric_tail zonal_truncation zonal_truncation_sharp")
def _():
    for r, c, d in triangle_family():
        need(abs(c) <= 1 and d * d == 1 - 2 * r * c + r * r, "triangle")
        for p in range(0, 13):
            verify_truncation(r, c, d, p, r ** (p + 1) / (1 - r))
            if c == 1:
                need(remainder(r, c, d, p) == r ** (p + 1) / (1 - r), "sharpness")
        need(sum((r ** n for n in range(4, 24)), F(0)) == (r ** 4 - r ** 24) / (1 - r), "tail")


@check(4, "cluster bound (sum |m|)/R * rho^(p+1)/(1-rho) for signed sources of radius a",
       "multipole_point cluster_multipole_error")
def _():
    rng = Rng(40)
    fam = list(triangle_family())
    for a, R, X in ((F(1), F(2), F(2)), (F(3, 2), F(5, 3), F(7, 4)), (F(6, 5), F(5), F(6))):
        src = [(F(rng.below(11) - 5), r, c, d) for r, c, d in fam if r * X <= a]
        need(len(src) > 5, "cluster-size")
        rho = a / R
        for p in range(8):
            err = sum((m * remainder(r, c, d, p) / X for m, r, c, d in src), F(0))
            bound = sum((abs(m) for m, *_r in src), F(0)) / R * rho ** (p + 1) / (1 - rho)
            need(abs(err) <= bound, "remainder-exceeds-bound")
            for _m, r, c, d in src:
                need(abs(remainder(r, c, d, p)) / X <= r ** (p + 1) / (1 - r) / X, "single-source")


def inverse_square_remainder(r, p):
    return 1 / (1 - r) ** 2 - sum(((n + 1) * r ** n for n in range(p + 1)), F(0))


def verify_uniform_constant(C, r, pmax):
    for p in range(pmax + 1):
        need(inverse_square_remainder(r, p) <= C * r ** (p + 1) / (1 - r),
             "constant-depends-on-order", f"p={p}")


@check(4, "inverse-square kernel: exact remainder carries a factor p + 1 + 1/(1-r)",
       "inverse_square_tail inverse_square_no_uniform_constant")
def _():
    for r in (F(1, 3), F(1, 2), F(4, 5)):
        for p in range(15):
            need(inverse_square_remainder(r, p)
                 == r ** (p + 1) / (1 - r) * (p + 1 + 1 / (1 - r)), "inverse-square-tail")
        verify_uniform_constant(15 + 1 / (1 - r), r, 14)     # enough through order 14 only


def verify_saving(N, k, p):
    need(N * (k + (p + 1) ** 2) < N * (N - 1), "no-operation-saving", f"N={N} k={k} p={p}")


@check(4, "(p+1)^2 coefficients through degree p; cost comparison N(k+(p+1)^2) < N(N-1)",
       "harmonic_count cost_crossover")
def _():
    for p in range(20):
        need(sum(2 * n + 1 for n in range(p + 1)) == (p + 1) ** 2, "harmonic-count")
    for N, k, p in product(range(1, 60), range(0, 12, 3), range(5)):
        need((N * (k + (p + 1) ** 2) < N * (N - 1)) == (k + (p + 1) ** 2 < N - 1), "cost")
    verify_saving(60, 6, 3)


def silhouette(observer, body):
    out = set()
    for x, y in body:
        dx, dy = x - observer[0], y - observer[1]
        g = math.gcd(dx, dy)
        if g:
            out.add((dx // g, dy // g))
    return out


def verify_shadows_add(A, B):
    need(len(A | B) == len(A) + len(B), "shadows-overlap")


@check(4, "silhouettes: union, dilation invariance, occlusion, additivity iff disjoint; projection scaling",
       "shadow_union shadow_dilation shadow_occluded shadow_additive_iff proj_dilation")
def _():
    rng = Rng(41)
    for _i in range(30):
        o = (rng.below(5), rng.below(5))
        A = {(rng.below(20), rng.below(20)) for _j in range(6)}
        B = {(rng.below(20), rng.below(20)) for _j in range(6)}
        need(silhouette(o, A | B) == silhouette(o, A) | silhouette(o, B), "silhouette-union")
        far = {(o[0] + 3 * (x - o[0]), o[1] + 3 * (y - o[1])) for x, y in A}
        need(silhouette(o, far) == silhouette(o, A), "silhouette-dilation")
        need(silhouette(o, A | far) == silhouette(o, A), "silhouette-occlusion")
        sa, sb = silhouette(o, A), silhouette(o, B)
        need((len(sa | sb) == len(sa) + len(sb)) == (not sa & sb), "silhouette-additivity")
        verify_shadows_add(sa, sb - sa)
        cuts = sorted({rng.pos(20) for _j in range(5)})
        dens = [rng.rat() for _j in cuts[1:]]
        m, al = rng.below(4), rng.pos()

        def moment(scale_by):
            return sum((h * ((scale_by * b) ** (m + 1) - (scale_by * a) ** (m + 1)) / (m + 1)
                        for h, a, b in zip(dens, cuts, cuts[1:])), F(0))
        need(moment(al) == al ** (m + 1) * moment(1), "projection-scaling")


# ---------------------------------------------------------------- pillar 5: locking, schedules

def verify_lock(K, d):
    need(abs(d) <= K, "no-locked-phase", f"|d|={abs(d)} K={K}")


@check(5, "lock at sin(psi) = d/K with slope -sqrt(K^2 - d^2); drift beyond K at least d - K",
       "lock_exists_iff lock_stable phase_slip")
def _():
    rng = Rng(50)
    for _i in range(60):
        K, t = rng.pos(), F(rng.below(19) - 9, 10)       # |t| < 1 keeps cos > 0
        c, s = circle(t)
        d = K * s
        verify_lock(K, d)
        need(d - K * s == 0 and -K * c == -rational_sqrt(K * K - d * d) and c > 0, "lock-slope")
        d = K + rng.pos()
        need(d - K * circle(rng.rat())[1] >= d - K > 0, "slip-rate")


@check(5, "zero detuning: u = tan(psi/2) with u' = -K u solves psi' = -K sin psi",
       "lock_exact_solution")
def _():
    rng = Rng(51)
    for _i in range(40):
        K, u = rng.pos(), rng.rat()
        need(2 * (-K * u) / (1 + u * u) == -K * circle(u)[1], "exact-lock-solution")


def verify_chain(K, w):
    for i, x in enumerate(w[1:], 1):
        need(abs(w[0] - x) <= K, "chain-stage-detuned", f"stage {i}")


def verify_two_way(K, w):
    mean = sum(w, F(0)) / len(w)
    cum = F(0)
    for i, x in enumerate(w[:-1]):
        cum += x - mean
        need(abs(cum) <= K, "cumulative-detuning-exceeds-coupling", f"edge {i}")


@check(5, "one-way chain locks stage by stage at any length and lag; two-way chain needs cumulative sums within K",
       "chain_lock_iff bidirectional_lock_iff")
def _():
    rng = Rng(52)
    for M in (1, 4, 12, 40):
        K, lead = rng.pos(), rng.rat()
        s = [circle(rng.rat())[1] for _i in range(M)]
        w = [lead] + [lead - K * x for x in s]
        verify_chain(K, w)
        need(all(w[i + 1] + K * s[i] == w[0] for i in range(M)), "chain-lock")
        Om = rng.rat()
        flow = [K * x for x in s]
        w = [Om - (flow[i] if i < M else 0) + (flow[i - 1] if i else 0) for i in range(M + 1)]
        need(sum(w, F(0)) == (M + 1) * Om, "common-frequency")
        verify_two_way(K, w)
        cum = F(0)
        for i in range(M):
            cum += w[i] - Om
            need(cum == -flow[i], "edge-flow")


def wave_table(T, M, W):
    c = [[F(0)] * W for _i in range(M)]
    for i, k in product(range(M), range(W)):
        c[i][k] = max(c[i - 1][k] if i else F(0), c[i][k - 1] if k else F(0)) + T(i, k)
    return c


def barrier_cycles(T, M, W):
    """Least admissible cycle lengths over cycles 0 .. M + W - 2, all waves included."""
    return [max(T(i, m - i) for i in range(M) if m - i >= 0) for m in range(M + W - 1)]


def longest_path(T, i, k):
    best = T(i, k)
    prev = [longest_path(T, a, b) for a, b in ((i - 1, k), (i, k - 1)) if a >= 0 and b >= 0]
    return best + max(prev, default=F(0))


def verify_barrier_covers(T, c, M, W):
    for i, k in product(range(M), range(W)):
        need(T(i, k) <= c[i + k], "cycle-shorter-than-job", f"stage {i} wave {k}")


@check(5, "completion time equals the longest dependency path; below any covering barrier; above each stage's work",
       "wave_le_barrier wave_ge_stage_work")
def _():
    rng = Rng(53)
    for M, W in ((1, 5), (3, 5), (5, 4)):
        for _i in range(5):
            tab = [[rng.pos() for _k in range(M + W)] for _j in range(M)]
            def T(i, k, tab=tab):
                return tab[i][k]
            c, bar = wave_table(T, M, W), barrier_cycles(T, M, W)
            verify_barrier_covers(T, bar, M, W)
            for i, k in product(range(M), range(W)):
                need(c[i][k] == longest_path(T, i, k), "longest-path")
                need(c[i][k] <= sum(bar[:i + k + 1], F(0)), "barrier-comparison")
                need(c[i][k] >= sum(tab[i][:k + 1], F(0)), "stage-work")


@check(5, "constant durations: completion sum t_j + k max t; barrier excess does not depend on k",
       "wave_constant constant_gap")
def _():
    rng = Rng(54)
    for M in (1, 3, 6):
        t = [rng.pos() for _i in range(M)]
        c = wave_table(lambda i, k: t[i], M, 12)
        for i, k in product(range(M), range(12)):
            top = max(t[:i + 1])
            need(c[i][k] == sum(t[:i + 1], F(0)) + k * top, "constant-completion")
            need((i + k + 1) * top - c[i][k] == sum((top - x for x in t[:i + 1]), F(0)), "constant-gap")


def spike(M, a, b):
    return lambda i, k: b if k % M == i else a


def slow_count(M, i, k):
    return i + (k + M - i) // M


def verify_slow_job_every_cycle(M, upto):
    for m in range(M, upto):
        need(any(i <= m and (m - i) % M == i for i in range(M)), "cycle-without-slow-job",
             f"M={M} cycle {m}")


@check(5, "rotating delay, odd M: every late cycle has a slow job; barrier loss >= (b-a)((M-1)q - M)",
       "slowCount_wave_step slowCount_stage_step wave_spike_bound slow_job_every_cycle rotating_delay_gap")
def _():
    a, b = F(1), F(7, 2)
    for M in (1, 3, 5, 7):
        verify_slow_job_every_cycle(M, 6 * M)
        T = spike(M, a, b)
        for q in (1, 2, 4, 6):
            W = M * q
            c, bar = wave_table(T, M, W), barrier_cycles(T, M, W)
            for i, k in product(range(M), range(W)):
                n = slow_count(M, i, k)
                need(n + int((k + 1) % M == i) <= slow_count(M, i, k + 1), "count-wave-step")
                need(i + 1 >= M or n + int(k % M == i + 1) <= slow_count(M, i + 1, k),
                     "count-stage-step")
                need(c[i][k] <= (i + k + 1) * a + (b - a) * n, "spike-bound")
            gap = sum(bar, F(0)) - c[M - 1][W - 1]
            need(gap >= (b - a) * ((M - 1) * q - M), "rotating-gap")


def verify_time_table(T, M, W, P):
    for i, k in product(range(M), range(W)):
        need(T(i, k) <= P, "period-below-worst-case", f"stage {i} wave {k}")


@check(5, "fixed time table with period P is feasible iff P covers the worst duration",
       "static_period_iff")
def _():
    rng = Rng(55)
    tab = [[rng.pos() for _k in range(8)] for _i in range(4)]
    S = [rng.rat() for _i in range(4)]
    worst = max(map(max, tab))
    verify_time_table(lambda i, k: tab[i][k], 4, 8, worst)
    for P in (worst, worst + 1, worst - F(1, 100), F(1, 2)):
        ok = all(S[i] + k * P + tab[i][k] <= S[i] + (k + 1) * P for i in range(4) for k in range(8))
        need(ok == (P >= worst), "static-period")


# ---------------------------------------------------------------- negative controls

@control("undamped leapfrog at x = 5 > 4", "real-root-outside-unit-circle")
def _():
    verify_unimodular(F(5))


@control("undamped leapfrog with negative eigenvalue x = -1/10", "real-root-outside-unit-circle")
def _():
    verify_unimodular(F(-1, 10))


@control("orbit bound 50 at the endpoint x = 4", "linear-or-faster-growth")
def _():
    verify_bounded_orbit(F(4), 100, F(50))


@control("damped leapfrog at x = 4, any friction", "root-outside-open-unit-disc")
def _():
    verify_steps_decay(F(1, 2), F(4))


@control("one-sided friction at x = 3, b = 1 (inside 0 < x < 4 only)", "root-outside-open-unit-disc")
def _():
    verify_steps_decay(F(1, 2), F(3))
    verify_explicit_friction(F(1), F(3))


@control("asymmetric weights claimed to conserve total spin", "nonzero-total-torque")
def _():
    verify_zero_torque(F(1), [[F(0), F(2)], [F(1), F(0)]], [[F(1), F(0), F(0)], [F(0), F(1), F(0)]])


@control("directed 1-nearest graph of 0, 2, 3 claimed to conserve total spin", "nonzero-total-torque")
def _():
    verify_zero_torque(F(1), adjacency(knn(line(0, 2, 3), 1)), separating_headings(3, 0, 1))


@control("negative friction claimed dissipative", "energy-increases")
def _():
    verify_dissipation(F(1), F(-1), F(1), [[F(0), F(1)], [F(1), F(0)]],
                       [[F(1), F(0), F(0)], [F(0), F(1), F(0)]], [[F(0), F(0), F(1)]] * 2)


@control("v -> v x b claimed to be a gradient flow", "rotation-is-not-a-gradient-flow")
def _():
    verify_gradient_flow_spectrum(cross_matrix([F(0), F(0), F(1)]))


@control("oscillator generator claimed to be a gradient flow", "rotation-is-not-a-gradient-flow")
def _():
    verify_gradient_flow_spectrum([[F(0), F(1)], [F(-2), F(0)]])


@control("friction without a bath coordinate claimed energy degenerate", "energy-degeneracy-fails")
def _():
    s, chi, eta = [F(1), F(0), F(2)], F(2), F(3)
    verify_annihilates(scale(eta, scale(1 / chi, s)))


@control("directed eigenvalue with q^2 > b^2 p", "right-half-plane-root")
def _():
    verify_directed_mode(F(1), F(1, 4), F(1))
    verify_directed_mode(F(1), F(1), F(1))


@control("zero friction with delay 1/20", "right-half-plane-root")
def _():
    verify_delay_stable(1.0, 0.0, 4.0, 0.05)


@control("friction 4, K = 15, delay 5% above critical", "right-half-plane-root")
def _():
    verify_delay_stable(1.0, 4.0, 15.0, 1.05 * tau_crit(1.0, 4.0, 15.0))


@control("invariant inner product for a loxodromic element", "no-positive-definite-invariant-form")
def _():
    verify_inner_product(loxo(G(1, 1)))


@control("invariant inner product for a parabolic element", "no-positive-definite-invariant-form")
def _():
    verify_inner_product([[G(1), G(1)], [G(0), G(1)]])


@control("determinant form preserved by A with det A = 2", "determinant-not-preserved")
def _():
    verify_det_invariant([[G(2), G(0)], [G(0), G(1)]], [[G(3), G(1, -1)], [G(1, 1), G(1)]])


@control("one-dimensional factorisation through a point outside the segment", "backtrack-defect")
def _():
    verify_factorises(lambda n: G(F(1, 2), F(1, 3)) ** n, 3, -1)


@control("semigroup law for the spherical kernel at r = 1, s = 2", "spreading-prefactor-defect")
def _():
    verify_spherical_semigroup(G(F(1, 2), F(1, 3)), 1, 2)


@control("neighbour relation under an anisotropic map", "neighbour-relation-changed")
def _():
    verify_same_neighbours([(F(0), F(0)), (F(2), F(0)), (F(0), F(3))], lambda p: (5 * p[0], p[1]), 1)


@control("fixed radius after a 100-fold dilation", "edgeless-laplacian")
def _():
    verify_metric_nonempty([(F(0),), (F(100),), (F(300),)], F(1))


@control("fixed radius after a contraction, degree budget 2", "complete-graph-edge-count")
def _():
    verify_metric_sparse([(F(j, 100),) for j in range(10)], F(1), 2)


@control("1-nearest relation of 0, 2, 3 claimed reciprocal", "not-reciprocal")
def _():
    verify_reciprocal(knn(line(0, 2, 3), 1))


@control("mutual graph of 0, 1, 3 claimed connected", "mutual-graph-disconnected")
def _():
    verify_connected(mutual(knn(line(0, 1, 3), 1)), "mutual-graph-disconnected")


@control("union graph of 0, 1, 10, 11 claimed connected", "union-graph-disconnected")
def _():
    verify_connected(union(knn(line(0, 1, 10, 11), 1)), "union-graph-disconnected")


@control("aligned remainder claimed one order better", "remainder-exceeds-bound")
def _():
    r, p = F(1, 2), 4
    verify_truncation(r, F(1), 1 - r, p, r ** (p + 2) / (1 - r))


@control("order-independent constant 10 for the inverse-square kernel", "constant-depends-on-order")
def _():
    verify_uniform_constant(F(10), F(1, 2), 20)


@control("operation saving with N = 20, k = 6, p = 3", "no-operation-saving")
def _():
    verify_saving(20, 6, 3)


@control("overlapping shadows claimed additive", "shadows-overlap")
def _():
    verify_shadows_add({(1, 0), (1, 1)}, {(1, 1), (0, 1)})


@control("lock with detuning 11/10 of the coupling", "no-locked-phase")
def _():
    verify_lock(F(1), F(11, 10))


@control("chain with one stage detuned beyond K", "chain-stage-detuned")
def _():
    verify_chain(F(1), [F(0), F(1, 2), F(3, 2), F(0)])


@control("two-way chain, every detuning below K, cumulative sum above K",
         "cumulative-detuning-exceeds-coupling")
def _():
    w = [F(3, 4)] * 2 + [F(-3, 4)] * 2
    verify_chain(F(3, 2), w)
    need(all(abs(x) < 1 for x in w), "setup")
    verify_two_way(F(1), w)


@control("barrier cycle shorter than one job", "cycle-shorter-than-job")
def _():
    T = spike(3, F(1), F(3))
    verify_barrier_covers(T, [F(1)] * 8, 3, 6)


@control("slow job in every cycle claimed for even M = 4", "cycle-without-slow-job")
def _():
    verify_slow_job_every_cycle(4, 24)


@control("fixed period at the mean duration", "period-below-worst-case")
def _():
    verify_time_table(spike(3, F(1), F(4)), 3, 9, F(2))


# ---------------------------------------------------------------- driver

def main():
    failures = 0
    names = []
    print("Exact witnesses for AvianSyncPureMath")
    print("\nChecks")
    for idx, (pillar, title, theorems, kind, fn) in enumerate(CHECKS, 1):
        names += theorems
        try:
            fn()
            status = "PASS"
        except Obstruction as exc:
            status, failures = f"FAIL [{exc}]", failures + 1
        print(f"  C{idx:02d} P{pillar} {kind:5s} {status}  {title}")
        print(f"        {' '.join(theorems)}")
    print("\nNegative controls (each must fail for the named reason)")
    for idx, (title, tag, fn) in enumerate(CONTROLS, 1):
        try:
            fn()
            got = None
        except Obstruction as exc:
            got = exc.tag
        ok = got == tag
        failures += not ok
        status = "REJECTED" if ok else f"UNEXPECTED [{got}]"
        print(f"  N{idx:02d} {status} {tag}  ({title})")
    exact = sum(1 for c in CHECKS if c[3] == "exact")
    print(f"\nchecks: {len(CHECKS)} ({exact} exact, {len(CHECKS) - exact} float); "
          f"theorems witnessed: {len(set(names))}; negative controls: {len(CONTROLS)}; "
          f"failures: {failures}")
    if len(names) != len(set(names)):
        print("a theorem is listed under two checks")
        failures += 1
    print("RESULT: " + ("PASS" if failures == 0 else "FAIL"))
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
