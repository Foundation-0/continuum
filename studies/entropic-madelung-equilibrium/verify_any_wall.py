#!/usr/bin/env python3
"""Checks for ANY_WALL.md: which results on the clock wall hold for every wall E(phi) >= 0.

Interior: ds^2 = -dt^2 + a^2 dz^2 + r^2 dOmega^2, K = -(3/4) E'(phi), s = shear, charge Q, radiation mu.
Part 1: identities (sympy, for an unspecified E).  Part 2: seven walls, charged and uncharged, no radiation.
Part 3: with radiation.  Part 4: length of a turn compared with the turn before.
Run:  python -I -B -W error verify_any_wall.py        (about 10 seconds)
"""
from math import cos, cosh, exp, log, pi, sin, sqrt, tanh

import sympy as sp

FAILED = []


def check(name, ok, text=""):
    print(("PASS  " if ok else "FAIL  ") + name + ("   " + text if text else ""), flush=True)
    if not ok:
        FAILED.append(name)


# ---------------------------------------------------------------- part 1
def identities():
    t, Q, mu, x = sp.symbols("t Q mu x", positive=True)
    a, r, s, f = [sp.Function(n)(t) for n in ("a", "r", "s", "f")]
    wall = sp.Function("E")
    E, E1, E2 = wall(f), wall(x).diff(x).subs(x, f), wall(x).diff(x, 2).subs(x, f)
    K = -sp.Rational(3, 4) * E1
    clock = 1 / r**2 + 3 * s**2 + E
    rate = {r.diff(t): r * (K / 3 - s), a.diff(t): a * (K / 3 + 2 * s), f.diff(t): clock,
            s.diff(t): -K * s + (1 / r**2 - 2 * Q**2 / r**4 + mu / (a * r)**2) / 3}

    def dot(y):
        return y.diff(t).subs(rate).doit()

    con = 6 * s**2 - 2 / r**2 + 2 * Q**2 / r**4 + 2 * mu / (a * r)**2 - E
    zero = {"constraint is kept, for every E": sp.simplify(dot(con) - E1 * con),
            "(a r^2 s)' = (a/3)(1 - 2Q^2/r^2 + mu/a^2)":
                sp.simplify(dot(a * r**2 * s) - a / 3 * (1 - 2 * Q**2 / r**2 + mu / a**2)),
            "(a/r)' = 3 s (a/r)": sp.simplify(dot(a / r) - 3 * s * a / r),
            "(r^3 s)' = -(r^3/2)(E + 4/(3r^2) - 2Q^2/(3r^4)) + (4/3) mu r/a^2":
                sp.simplify(dot(r**3 * s) + r**3 / 2 * (E + sp.Rational(4, 3) / r**2 - sp.Rational(2, 3) * Q**2 / r**4)
                            - sp.Rational(4, 3) * mu * r / a**2 + r**3 / 2 * con)}
    # light ray along z: G_kk = R_kk = 2 (r' a'/(r a) - r''/r) / a^2, radiation along it 2 mu/(a r)^2 / a^2
    rd, ad = rate[r.diff(t)], rate[a.diff(t)]
    ray = 2 * (rd * ad / (r * a) - dot(rd) / r)
    zero["G_kk a^2 = 2 mu/(a r)^2 - (2/3)(1 - (3/4)E'') phi'"] = sp.simplify(
        ray - 2 * mu / (a * r)**2 + sp.Rational(2, 3) * (1 - sp.Rational(3, 4) * E2) * clock + sp.Rational(2, 3) * con)
    for name, rest in zero.items():
        check(name, rest == 0, "" if rest == 0 else "rest " + str(rest))
    R, q, c, T = sp.symbols("R q c T", positive=True)
    low = sp.Rational(4, 3) / R**2 - sp.Rational(2, 3) * q**2 / R**4 - sp.Rational(2, 3) / R**2
    check("bracket - 2/(3r^2) >= 0, r >= |Q| with E >= 0",
          sp.simplify(low - sp.Rational(2, 3) * (R**2 - q**2) / R**4) == 0)
    check("bracket - 2/(3r^2) >= 0, r <= |Q| with E >= 2Q^2/r^4 - 2/r^2",
          sp.simplify(low + 2 * q**2 / R**4 - 2 / R**2 - sp.Rational(4, 3) * (q**2 - R**2) / R**4) == 0)
    w, Ec = sp.symbols("w E_c", positive=True)
    u = sp.sin(w * x)**2
    A = Ec * (7 * u + u**2) / 8
    rest = (1 - sp.Rational(3, 4) * A.diff(x, 2) - sp.Rational(8, 7) * (u + u**2)).subs(w, sp.sqrt(sp.Rational(16, 21) / Ec))
    top = (sp.Rational(9, 16) * A.diff(x)**2).subs(x, sp.pi / 4 / w).subs(w, sp.sqrt(sp.Rational(16, 21) / Ec))
    check("Ahrazzle's wall: 1 - (3/4)E'' = (8/7)(u + u^2) >= 0, and K^2 = 3E_c/7 at u = 1/2",
          sp.simplify(sp.expand_trig(sp.expand(rest))) == 0 and sp.simplify(top - 3 * Ec / 7) == 0)
    th, m = sp.symbols("theta m", positive=True)
    y, S = 2 / sp.sqrt(m) * sp.sinh(th), sp.cosh(th) / sp.sqrt(3)
    for sign, name in ((1, "towards"), (-1, "away from")):
        old = y.diff(th) / (3 * S * (m * y**2 / 2 + 2 - sign * y * S))
        new = (1 - sp.tanh(th)**2) / sp.sqrt(3 * m) / (1 - sign * sp.tanh(th) / sp.sqrt(3 * m))
        check("drop of ln(-a r^2 s) on the way " + name + " a zero of E",
              sp.simplify((old - new).rewrite(sp.exp)) == 0
              and sp.simplify(old.subs(m, sp.Rational(4, 3)).subs(th, 1) - new.subs(m, sp.Rational(4, 3)).subs(th, 1)).evalf(20) < 1e-15)


# ---------------------------------------------------------------- walls
EC = 30.0
W0 = sqrt(2 / 3 / EC)
W1 = sqrt(16 / 21 / EC)          # wall proposed by Ahrazzle in #102: u = sin^2, E = EC (7u + u^2)/8


def steep(c):
    A = EC * (1 - c)
    v = sqrt(2 / 3 / A)
    return (lambda p: A * sin(v * p)**2 / (1 - c * sin(v * p)**2),
            lambda p: A * v * sin(2 * v * p) / (1 - c * sin(v * p)**2)**2)


def lifted(p):
    return EC * tanh(W0 * p)**2 * (.55 + .45 * cos(3 * W0 * p))


def lifted1(p):
    th = tanh(W0 * p)
    return EC * W0 * (2 * th / cosh(W0 * p)**2 * (.55 + .45 * cos(3 * W0 * p)) - 1.35 * th**2 * sin(3 * W0 * p))


def rough(p):
    return EC * sin(W0 * p)**2 * (.5 + .5 * sin(4.7 * W0 * p + 1)**2)


def rough1(p):
    return EC * W0 * (sin(2 * W0 * p) * (.5 + .5 * sin(4.7 * W0 * p + 1)**2)
                      + 2.35 * sin(W0 * p)**2 * sin(9.4 * W0 * p + 2))


WALLS = {"sin^2": (lambda p: EC * sin(W0 * p)**2, lambda p: EC * W0 * sin(2 * W0 * p)),
         "saturates": (lambda p: EC * tanh(W0 * p)**2, lambda p: 2 * EC * W0 * tanh(W0 * p) / cosh(W0 * p)**2
                       if W0 * p < 300 else 0.0),
         "Ahrazzle's": (lambda p: EC * (7 * sin(W1 * p)**2 + sin(W1 * p)**4) / 8,
                        lambda p: EC * W1 * sin(2 * W1 * p) * (7 + 2 * sin(W1 * p)**2) / 8),
         "steep": steep(.9), "very steep": steep(.99),
         "lifted": (lifted, lambda p: lifted1(p) if W0 * p < 300 else -1.35 * EC * W0 * sin(3 * W0 * p)),
         "irregular": (rough, rough1)}


def run(name, Q, mu=0.0, eps=.02, tmax=300.0, rmax=3e4, marks=()):
    """Runge-Kutta from the slice K = 0 of the black hole with M = 1. Returns what the tests need."""
    E, E1 = WALLS[name]
    r = (3 + sqrt(9 - 8 * Q * Q)) / 4
    y = [log(r), 0.0, sqrt((2 / r**2 - 2 * Q * Q / r**4 - 2 * mu / r**2) / 6), 0.0, 0.0, 0.0]
    t = bad = back = 0.0
    fall, rmin, turns, tops, tail, out = -1e9, r, 0, 0, 0.0, []

    def f(y):
        r, a, s = exp(y[0]), exp(y[1]), y[2]
        K = -.75 * E1(y[3])
        return (K / 3 - s, K / 3 + 2 * s, -K * s + (1 / r**2 - 2 * Q * Q / r**4 + mu / (a * r)**2) / 3,
                1 / r**2 + 3 * s * s + E(y[3]), a, 1 / r)

    floor = sqrt((sqrt(1 + 2 * EC * Q * Q) - 1) / EC) if Q else 0.0
    marks, up = list(marks), False
    while t < tmax and 1e-3 < r < rmax:
        k1 = f(y)
        h = eps / (abs(k1[0]) + abs(k1[1]) + 1 / r + abs(k1[3]) * W0 + .3 * sqrt(E(y[3])))
        k2 = f([u + h / 2 * k for u, k in zip(y, k1)])
        k3 = f([u + h / 2 * k for u, k in zip(y, k2)])
        k4 = f([u + h * k for u, k in zip(y, k3)])
        z = [u + h / 6 * (p + 2 * q + 2 * v + w) for u, p, q, v, w in zip(y, k1, k2, k3, k4)]
        t += h
        r1, a1 = exp(z[0]), exp(z[1])
        right = E(z[3]) + 2 / r1**2 - 2 * Q * Q / r1**4 - 2 * mu / (a1 * r1)**2
        size = E(z[3]) + 2 / r1**2 + 2 * Q * Q / r1**4 + 2 * mu / (a1 * r1)**2
        bad = max(bad, abs(6 * z[2]**2 - right) / size)
        fall = max(fall, (r1**3 * z[2] - r**3 * y[2]) / (z[5] - y[5]) / (r * r1))   # (r^3 s)' / r, before any correction
        if right > .02 * size:
            z[2] = sqrt(right / 6) * (1 if z[2] > 0 else -1)
        if (z[2] > 0) != (y[2] > 0):
            turns += 1
        if z[2] > 0 or r1 < 2 * abs(Q):                            # from the last such moment on: at most 6 |a r^2 s|
            tail = z[4] + 6 * abs(a1 * r1**2 * z[2])
        if z[2] < 0 and y[2] < 0:
            back = max(back, (z[1] - z[0]) - (y[1] - y[0]))
        tops += z[0] < y[0] and up
        up = z[0] > y[0]
        y, r = z, r1
        rmin = min(rmin, r)
        if marks and t >= marks[0]:
            out.append(y[5])
            marks.pop(0)
    return dict(t=t, r=r, a=exp(y[1]), s=y[2], phase=y[3] * W0 / pi, length=y[4], rest=6 * abs(exp(y[1]) * r**2 * y[2]),
                turns=turns, rmin=rmin, floor=floor, fall=fall, bad=bad, tops=tops, tail=tail, marks=out, back=back)


def without_radiation():
    for name in WALLS:
        eps = .004 if name == "very steep" else .02
        for Q in (.9, .3, .05):
            d = run(name, Q, eps=eps)
            check("%-10s Q %.2f: one change of sign, finite length" % (name, Q),
                  d["turns"] == 1 and d["s"] < 0 and d["fall"] < -1 / 3 + 2e-3 and d["back"] <= 0 and d["bad"] < 1e-5
                  and d["rmin"] > d["floor"] * (1 - 1e-6) and d["length"] < d["tail"] and d["a"] < 2e-3,
                  "r %.1e a %.1e, smallest r %.4f (floor %.4f), (r^3 s)'/r <= %.3f, length %.3f + at most %.2f, maxima of r %d, step error %.0e"
                  % (d["r"], d["a"], d["rmin"], d["floor"], d["fall"], d["length"], d["rest"], d["tops"], d["bad"]))
            if name in ("sin^2", "saturates", "Ahrazzle's"):
                check("%-10s Q %.2f: E'' <= 4/3, so r has no maximum" % (name, Q), d["tops"] == 0)
            if name in ("steep", "very steep") and Q < .9:
                check("%-10s Q %.2f: steeper wall, r has maxima" % (name, Q), d["tops"] > 0)
        d = run(name, 0.0, eps=eps)
        check("%-10s Q 0: collapse" % name, d["r"] <= 1e-3 and d["turns"] == 0 and d["fall"] < -2 / 3 + 2e-3 and d["t"] < 10,
              "at t %.3f, (r^3 s)'/r <= %.3f" % (d["t"], d["fall"]))


def with_radiation():
    for name in WALLS:
        d = run(name, .5, .02, eps=.006 if name == "very steep" else .02, tmax=160.0, rmax=1e9, marks=(20, 40, 80, 159))
        m = d["marks"]
        check("%-10s Q 0.5, radiation 0.02: int dt/r keeps growing" % name,
              len(m) == 4 and m[3] - m[0] > 5 and m[2] - m[0] > 2 and d["rmin"] > d["floor"] * (1 - 1e-6) and d["bad"] < 1e-4,
              "at t = 20, 40, 80, 159: " + " ".join("%.1f" % v for v in m) + ", step error %.0e" % d["bad"])


# ---------------------------------------------------------------- part 4
def turn_lengths(m, c, Q=.3, eps=.01, rmax=1e22):
    """E = A g with g = sin^2 u/(1 - c sin^2 u) and E'' = m at the zeros; phi is counted from the nearest zero."""
    A = EC * (1 - c)
    v = sqrt(m / 2 / A)
    half = pi / 2 / v
    r = (3 + sqrt(9 - 8 * Q * Q)) / 4
    y = [log(r), 0.0, sqrt((2 / r**2 - 2 * Q * Q / r**4) / 6), 0.0]
    p, last, bad, out = 0.0, 0.0, 0.0, []

    def E(p):
        return A * sin(v * p)**2 / (1 - c * sin(v * p)**2)

    def f(p, y):
        r, s = exp(y[0]), y[2]
        K = -.75 * A * v * sin(2 * v * p) / (1 - c * sin(v * p)**2)**2
        d = 1 / r**2 + 3 * s * s + E(p)
        return [(K / 3 - s) / d, (K / 3 + 2 * s) / d, (-K * s + (1 / r**2 - 2 * (Q / r / r)**2) / 3) / d, exp(y[1]) / d]

    while p != -half or r < rmax:
        end = half if p >= 0 else 0.0
        h = eps * min(sqrt(p * p + exp(-2 * y[0])), 1 / v * (1 - c))
        hit = h >= abs(end - p) * .999
        h = end - p if hit else h
        k1 = f(p, y)
        k2 = f(p + h / 2, [u + h / 2 * k for u, k in zip(y, k1)])
        k3 = f(p + h / 2, [u + h / 2 * k for u, k in zip(y, k2)])
        k4 = f(p + h, [u + h * k for u, k in zip(y, k3)])
        y = [u + h / 6 * (k + 2 * l + 2 * n + o) for u, k, l, n, o in zip(y, k1, k2, k3, k4)]
        p = end if hit else p + h
        r = exp(y[0])
        S = (E(p) + 2 / r**2 - 2 * (Q / r / r)**2) / 6
        bad = max(bad, abs(y[2]**2 - S) / (E(p) + 2 / r**2))
        if S > .01 * (E(p) + 2 / r**2):
            y[2] = sqrt(S) * (1 if y[2] > 0 else -1)
        if hit and p > 0:
            p = -half
            out.append(y[3] - last)
            last = y[3]
    return out, r, bad


def ratios():
    for m, c in ((4 / 3, 0), (4 / 3, -1), (4 / 3, .5), (1, 0), (2, 0), (.8, 0)):
        L, r, bad = turn_lengths(m, c)
        want = (sqrt(3 * m) - 1) / (sqrt(3 * m) + 1)
        got = L[-1] / L[-2]
        check("E'' = %.3f at the zeros, shape %4.1f: each turn is %.4f times the one before" % (m, c, want),
              abs(got / want - 1) < 5e-3 and bad < 1e-6, "last ratios " + " ".join("%.4f" % (b / a) for a, b in zip(L[-4:], L[-3:])) + ", r = %.0e, step error %.0e" % (r, bad))


if __name__ == "__main__":
    identities()
    without_radiation()
    with_radiation()
    ratios()
    print("RESULT: " + ("PASS" if not FAILED else "FAIL: " + "; ".join(FAILED)))
    raise SystemExit(bool(FAILED))
