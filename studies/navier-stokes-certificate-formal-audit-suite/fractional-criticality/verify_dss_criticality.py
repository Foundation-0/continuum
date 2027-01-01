#!/usr/bin/env python3
"""Exact verifier A for the DSS fractional criticality engine.

Integers and fractions.Fraction only; no floats, no assert statements, no input files.
Method: closed formulas, symbolic polynomials, LDL^T inertia, integer square roots.
Prints a FACTS block that the independent verifier must reproduce byte for byte.
"""
import hashlib
import sys
from fractions import Fraction as Q
from math import isqrt

COUNT = {}
FACTS = []


def check(cond, group, detail=""):
    if cond is not True:
        print("FAIL", group, detail)
        sys.exit(1)
    COUNT[group] = COUNT.get(group, 0) + 1


def fact(key, value):
    FACTS.append("%s = %s" % (key, value))


WALL = Q(5, 4)


# ---------------------------------------------------------------- A. exponents
def damp(s, a):
    return (4 * a - 5 + 2 * s) / (4 * a)


def duhamel(s, a):
    return (5 - 2 * s) / (4 * a)


def sgn(x):
    return (x > 0) - (x < 0)


def rationals(nmax, top):
    return sorted({Q(m, n) for n in range(1, nmax + 1) for m in range(1, top * n + 1)})


def part_exponents():
    grid = rationals(40, 2)
    for a in grid:
        check(sgn(damp(Q(0), a)) == sgn(a - WALL), "energy-sign", a)
        check(damp(Q(1), a) == 1 - Q(3) / (4 * a), "h1-margin", a)
        check((damp(Q(1), a) > 0) == (a > Q(3, 4)), "h1-margin-sign", a)
        load = 2 * a * damp(Q(1), a)
        check(load == (4 * a - 3) / 2 and sgn(load - 1) == sgn(a - WALL), "enstrophy-load", a)
        check((2 * a - 1 < Q(3, 2)) == (a < WALL), "cutoff-mass", a)
        diss_rate = (6 * a - 5) / (2 * a)
        check(sgn(diss_rate - 1) == sgn(a - WALL), "dissipation-rate", a)
        for j in range(0, 9):
            s = Q(j, 4)
            check(duhamel(s, a) + damp(s, a) == 1, "duhamel", (s, a))
            check((damp(s, a) > 0) == (s > (5 - 4 * a) / 2), "critical-index", (s, a))
        lo = (5 - 4 * a) / 2
        check((lo < Q(3, 2)) == (a > Q(1, 2)), "index-window", a)
    fact("exponent grid size", len(grid))
    for a in (Q(3, 4), Q(1), Q(501, 500), Q(9, 8), WALL, Q(3, 2)):
        fact("alpha %s: L2 coeff, H1 margin, Duhamel(H1), load, dissipation rate" % a,
             ", ".join(str(x) for x in (damp(Q(0), a), damp(Q(1), a), duhamel(Q(1), a),
                                        2 * a * damp(Q(1), a), (6 * a - 5) / (2 * a))))


# ---------------------------------------------------------------- B. ledger at the wall
def part_ledger():
    """With lambda = 2^(-2m) and alpha = m/n the period ratio is the rational 2^(4m-5n)."""
    below = above = at = 0
    for n in range(1, 25):
        for m in range(1, 2 * n + 1):
            lam = Q(1, 4 ** m)
            r = Q(2) ** (4 * m - 5 * n)
            check(r ** (2 * m) * lam ** (4 * m) == lam ** (5 * n), "ratio-equation", (m, n))
            check((r < 1) == (4 * m < 5 * n), "ratio-wall", (m, n))
            total, N = Q(0), 12
            for k in range(N):
                total += r ** k
            if r < 1:
                below += 1
                check(total < 1 / (1 - r) and total == (1 - r ** N) / (1 - r), "ledger-bounded", (m, n))
            else:
                check(total >= N, "ledger-unbounded", (m, n))
                at += r == 1
                above += r > 1
    fact("ledger cases below/at/above 5/4", "%d/%d/%d" % (below, at, above))
    # the sharp case: alpha = 5/4 exactly, budget E is exceeded after floor(E)+1 periods
    for E in (1, 10, 1000, 10 ** 6):
        check(Q(E + 1) * 1 > E, "sharp-5/4", E)
    fact("periods that exceed budgets 1,10,1000 at 5/4", "2,11,1001")
    eps_rows = []
    for d in (10, 100, 1000):
        a = WALL - Q(1, d)
        m, n = a.numerator, a.denominator
        eps_rows.append("%s:2^%d" % (a, 4 * m - 5 * n))
    fact("ratio just below 5/4 at lambda=2^(-2m)", " ".join(eps_rows))


# ---------------------------------------------------------------- C. trapping
def part_trap():
    vals = [Q(1, 3), Q(1), Q(7, 2), Q(50, 3)]
    for R in vals:
        for C in vals:
            e0 = 1 / (8 * C * R * R)
            for t in (Q(1, 5), Q(1, 2), Q(1)):
                e = t * e0
                delta = 2 * R * e
                check(R * (e + C * delta ** 2) <= delta, "trap-self-map", (R, C, t))
                check(2 * C * R * delta <= Q(1, 2), "trap-lipschitz", (R, C, t))
            check(2 * C * R * 2 * R * e0 == Q(1, 2), "trap-lipschitz-sharp", (R, C))
            for t in (Q(3, 2), Q(199, 100), Q(2), Q(5, 2)):
                e, delta = t * e0, 2 * R * t * e0
                inside = R * (e + C * delta ** 2) <= delta and 2 * C * R * delta < 1
                check(inside == (t < 2), "trap-full-range", (R, C, t))
            # y = R(e + C y^2): discriminant 1 - 4 C R^2 e
            for t, sign in ((Q(1), 1), (Q(2), 0), (Q(201, 100), -1)):
                disc = 1 - 4 * C * R * R * (t * e0)
                check(sgn(disc) == sign, "majorant-discriminant", (R, C, t))
            y = 1 / (2 * C * R)
            check(R * (2 * e0 + C * y * y) == y, "majorant-double-root", (R, C))
    fact("trap thresholds C*CR^2*e: rate 1/2, any contraction, last fixed point", "1/8, <1/4, 1/4")


# ---------------------------------------------------------------- D. closure
def forcing(seed, n, theta):
    x, out = seed, []
    for k in range(n):
        x = (1103515245 * x + 12345) % 2 ** 31
        out.append(Q(x % 2001 - 1000, 1000) * theta ** k)
    return out


def part_closure():
    a, mu, theta, C, N = Q(1, 2), Q(2), Q(3, 4), Q(1), 40
    q = 1 / mu
    B = max(C / (theta - a), q * C / (1 - q * theta))
    check(a * B + C <= theta * B and q * (theta * B + C) <= B, "closure-constants")
    for seed in range(1, 21):
        f, g = forcing(seed, N, theta), forcing(seed + 100, N, theta)
        v = B
        z = -sum((g[j] * q ** (j + 1) for j in range(N)), Q(0))
        z_bad = z + Q(1, 10 ** 6)
        for k in range(N):
            check(abs(v) <= B * theta ** k and abs(z) <= B * theta ** k, "closure-envelope", (seed, k))
            v, z, z_bad = a * v + f[k], mu * z + g[k], mu * z_bad + g[k]
        check(z == 0, "closure-terminal", seed)
        check(z_bad == Q(2 ** N, 10 ** 6), "uncorrected-escape", seed)
    fact("closure a,mu,Theta,B", "%s,%s,%s,%s" % (a, mu, theta, B))
    fact("escape of a 1e-6 error after 40 periods", Q(2 ** N, 10 ** 6))


# ---------------------------------------------------------------- E. Appendix B constants
def root_bounds(x, scale=10 ** 24):
    r = isqrt(x.numerator * scale * scale // x.denominator)
    return Q(r, scale), Q(r + 1, scale)


def pi_bounds():
    def atan_inv(n, terms):
        s = Q(0)
        for k in range(terms):
            s += Q((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
        return s
    lo = 16 * atan_inv(5, 20) - 4 * atan_inv(239, 9)
    hi = 16 * atan_inv(5, 21) - 4 * atan_inv(239, 8)
    return lo, hi


def part_constants():
    w = Q(39, 50)
    plo, phi = pi_bounds()
    check(Q(314159265358979, 10 ** 14) < plo < phi < Q(314159265358980, 10 ** 14), "pi")
    c1 = Q(50, 3)
    c0lo, c0hi = root_bounds(Q(50, 3) * 400 * (1 + Q(1, 2 ** 18)))
    c2lo, _ = root_bounds(1000 * Q(50, 3))
    rlo, rhi = root_bounds(w)
    cw2lo, cw2hi = 1 / (4 * phi * rhi), 1 / (4 * plo * rlo)
    cwlo, cwhi = root_bounds(cw2lo)[0], root_bounds(cw2hi)[1]
    cLlo, cLhi = c1 + c0lo, c1 + c0hi
    Mhi, Mlo = 1 / (2 * cLlo * cwlo), 1 / (2 * cLhi * cwhi)
    ehi, elo = Mhi * rhi / 2, Mlo * rlo / 2
    for cond in (c0lo > Q(8164, 100), c2lo > 129, cLlo > Q(983, 10), Mhi < Q(1695, 10 ** 5),
                 ehi < Q(75, 10 ** 4)):
        check(cond, "appendix-B-constants")
    check(Mlo > Q(1694, 10 ** 5) and elo > Q(748, 10 ** 5), "appendix-B-constants-tight")
    fact("floor 1e6*(c0,c2,cL,cw,M_max,eps_max)",
         ",".join(str(int(x * 10 ** 6)) for x in (c0lo, c2lo, cLlo, cwlo, Mlo, elo)))
    check(int(Mlo * 10 ** 6) == int(Mhi * 10 ** 6) and int(elo * 10 ** 6) == int(ehi * 10 ** 6),
          "digits-certified")


# ---------------------------------------------------------------- F. head pressure identity
class P:
    """Polynomials in (s, y1, y2, y3) as exponent dictionaries."""

    def __init__(self, c=None):
        self.c = {k: v for k, v in (c or {}).items() if v != 0}

    def __add__(self, o):
        d = dict(self.c)
        for k, v in o.c.items():
            d[k] = d.get(k, 0) + v
        return P(d)

    def scale(self, t):
        return P({k: v * t for k, v in self.c.items()})

    def __sub__(self, o):
        return self + o.scale(-1)

    def __mul__(self, o):
        d = {}
        for k, v in self.c.items():
            for l, w in o.c.items():
                e = tuple(i + j for i, j in zip(k, l))
                d[e] = d.get(e, 0) + v * w
        return P(d)

    def d(self, i):
        out = {}
        for k, v in self.c.items():
            if k[i]:
                e = list(k)
                e[i] -= 1
                out[tuple(e)] = v * k[i]
        return P(out)

    def lap(self):
        return self.d(1).d(1) + self.d(2).d(2) + self.d(3).d(3)


def psum(xs):
    t = P()
    for x in xs:
        t = t + x
    return t


def random_poly(rng, terms):
    d = {}
    for _ in range(terms):
        k = (next(rng) % 2, next(rng) % 3, next(rng) % 3, next(rng) % 3)
        d[k] = Q(next(rng) % 11 - 5, 1 + next(rng) % 3)
    return P(d)


def lcg(x):
    while True:
        x = (1103515245 * x + 12345) % 2 ** 31
        yield x >> 8


def head_pressure_defect(rng, keep_ps=True):
    half = Q(1, 2)
    Y = [P({(0, 1, 0, 0): Q(1)}), P({(0, 0, 1, 0): Q(1)}), P({(0, 0, 0, 1): Q(1)})]
    A = [random_poly(rng, 5) for _ in range(3)]
    W = [A[2].d(2) - A[1].d(3), A[0].d(3) - A[2].d(1), A[1].d(1) - A[0].d(2)]
    p = random_poly(rng, 6)
    check(psum(W[i].d(i + 1) for i in range(3)).c == {}, "div-free")
    om = [W[2].d(2) - W[1].d(3), W[0].d(3) - W[2].d(1), W[1].d(1) - W[0].d(2)]
    b = [W[i] + Y[i].scale(half) for i in range(3)]
    E = [W[i].d(0) + W[i].scale(half) - W[i].lap() + p.d(i + 1)
         + psum(b[j] * W[i].d(j + 1) for j in range(3)) for i in range(3)]
    Pi = psum(W[i] * W[i] for i in range(3)).scale(half) + p + psum(Y[i] * W[i] for i in range(3)).scale(half)
    left = Pi.d(0) + psum(b[i] * Pi.d(i + 1) for i in range(3)) - Pi.lap()
    right = (psum(o * o for o in om).scale(-1) + psum(b[i] * E[i] for i in range(3)) - p.lap()
             - psum(W[j].d(i + 1) * W[i].d(j + 1) for i in range(3) for j in range(3)))
    if keep_ps:
        right = right + p.d(0)
    return (left - right).c


def part_head_pressure():
    rng = lcg(2026)
    for _ in range(12):
        check(head_pressure_defect(rng) == {}, "head-pressure")
    bad = sum(head_pressure_defect(rng, keep_ps=False) != {} for _ in range(6))
    check(bad > 0, "head-pressure-needs-dsP")
    fact("head pressure identity, defect term", "holds, d_s P")


# ---------------------------------------------------------------- G. families
def open_family(dim, diss, extras):
    amp = diss - 1
    return diss > 1 and 2 * amp - dim < 0 and all(e < 0 for e in extras)


def part_families():
    grid = [Q(k, 40) for k in range(0, 101)]
    table = {
        "NS3": lambda a: open_family(3, 2 * a, []),
        "MHD3 equal dissipation": lambda a: open_family(3, 2 * a, []),
        "NS4": lambda a: open_family(4, 2 * a, []),
        "Boussinesq3 theta=0 profile": lambda a: open_family(3, 2 * a, []),
        "Boussinesq3 theta!=0 profile": lambda a: open_family(3, 2 * a, [4 * a - 1]),
        "NS2": lambda a: open_family(2, 2 * a, [2 * a]),
        "SQG gamma=2a": lambda a: open_family(2, 2 * a, [2 * a - 1]),
    }
    for name, f in table.items():
        ok = [a for a in grid if f(a)]
        fact("engine-open grid points " + name, "%d %s" % (len(ok), "(%s..%s)" % (ok[0], ok[-1]) if ok else "none"))
    check(not open_family(3, Q(0), []), "euler")
    fact("Euler order-0 dissipation", "closed (0 <= 1)")
    for a in grid:
        check(table["NS3"](a) == (Q(1, 2) < a < WALL), "ns3-window", a)
        check(table["NS4"](a) == (Q(1, 2) < a < Q(3, 2)), "ns4-window", a)
        check(not table["SQG gamma=2a"](a), "sqg-closed", a)
    check(table["NS3"](Q(501, 500)) and not table["NS3"](WALL), "wall-points")
    fact("Coriolis relative weight exponent per unit time at alpha=1", Q(2 - 0, 2))


# ---------------------------------------------------------------- H. inertia
def ldl_inertia(M):
    M = [row[:] for row in M]
    n, pos, neg = len(M), 0, 0
    for k in range(n):
        if M[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if M[i][i] != 0), None)
            if piv is not None:
                M[k], M[piv] = M[piv], M[k]
                for row in M:
                    row[k], row[piv] = row[piv], row[k]
            else:
                j = next((i for i in range(k + 1, n) if M[k][i] != 0), None)
                if j is None:
                    continue
                for c in range(n):
                    M[k][c] += M[j][c]
                for row in M:
                    row[k] += row[j]
        d = M[k][k]
        pos, neg = pos + (d > 0), neg + (d < 0)
        for i in range(k + 1, n):
            t = M[i][k] / d
            for c in range(n):
                M[i][c] -= t * M[k][c]
        for i in range(k + 1, n):
            M[k][i] = Q(0)
    return pos, neg


def solve(A, B):
    n = len(A)
    T = [A[i][:] + B[i][:] for i in range(n)]
    for k in range(n):
        p = next(i for i in range(k, n) if T[i][k] != 0)
        T[k], T[p] = T[p], T[k]
        T[k] = [x / T[k][k] for x in T[k]]
        for i in range(n):
            if i != k and T[i][k]:
                t = T[i][k]
                T[i] = [x - t * y for x, y in zip(T[i], T[k])]
    return [row[n:] for row in T]


def part_inertia():
    """Nodes with b free unknowns on which the form is negative: Schur complement positive iff n_- = b."""
    rng = lcg(77)
    good = bad = 0
    for _ in range(60):
        b, g = 1 + next(rng) % 3, 1 + next(rng) % 3
        n = b + g
        L = [[Q(next(rng) % 7 - 3) for _ in range(n)] for _ in range(n)]
        S = [[L[i][j] + L[j][i] for j in range(n)] for i in range(n)]
        for i in range(b):
            S[i][i] -= 20
        for i in range(b, n):
            S[i][i] += next(rng) % 9 - 1
        F = [row[:b] for row in S[:b]]
        check(ldl_inertia(F) == (0, b), "free-block-negative")
        X = solve(F, [row[b:] for row in S[:b]])
        Sch = [[S[b + i][b + j] - sum(S[b + i][k] * X[k][j] for k in range(b)) for j in range(g)]
               for i in range(g)]
        pos = ldl_inertia(Sch) == (g, 0)
        full = ldl_inertia(S)
        check(pos == (full == (g, b)), "inertia-schur")
        good += pos
        bad += not pos
    check(good > 5 and bad > 5, "inertia-both-outcomes")
    fact("inertia rule", "Schur complement positive iff n_- = b")


# ---------------------------------------------------------------- controls
def controls():
    a = Q(6, 5)
    wrong = {
        "wall at 6/5": all(sgn(damp(Q(0), x)) == sgn(x - a) for x in rationals(12, 2)),
        "H1 margin vanishes at 5/4": damp(Q(1), WALL) == 0,
        "Lipschitz 1/2 with trap constant 7": 2 * (2 * Q(1, 7)) <= Q(1, 2),
        "no fixed point above 1/5": 1 - 4 * Q(21, 100) < 0,
        "closure with q*Theta = 1": any(B >= B + C for B in (Q(1), Q(10 ** 9)) for C in (Q(1),)),
        "SQG open at gamma=1": open_family(2, Q(1), [Q(0)]),
        "budget 1000 suffices at 5/4": all(Q(k) <= 1000 for k in range(1, 1100)),
    }
    for name, value in wrong.items():
        check(value is False, "false-claims-rejected", name)
    fact("false claims rejected", len(wrong))


def main():
    for part in (part_exponents, part_ledger, part_trap, part_closure, part_constants,
                 part_head_pressure, part_families, part_inertia, controls):
        part()
    block = "\n".join(FACTS)
    print(block)
    print("FACTS-SHA256", hashlib.sha256(block.encode()).hexdigest())
    for k in sorted(COUNT):
        print("checks", k, COUNT[k])
    print("VERIFIER-A PASS", sum(COUNT.values()))


if __name__ == "__main__":
    main()
