#!/usr/bin/env python3
"""Checks for CLOCK_WALL.md: a wall on the expansion rate of a non-propagating clock.

    L = N sqrt(h) [ R3 + sigma_ij sigma^ij + (4/3) K phi + E(phi) ] + Maxwell,   phi = phi(t),
    E(phi) = Ec sin^2(w phi),  w^2 = 2/(3 Ec).      E = (2/3) phi^2 gives general relativity.

Run:  python3 -I -B verify_clock_wall.py      (sympy, mpmath, numpy; about a minute on 4 cores)
"""
from multiprocessing import Pool

import mpmath as mp
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

R3 = range(3)
SYM = ("a", "r", "s", "K", "Q", "E0", "k")
FIELDS = {"even": ("H", "y", "chi", "G", "al", "b", "g", "a0", "az", "aS"), "odd": ("chi", "G", "g", "aS")}
MOVING = {"even": ("H", "y", "chi", "G", "az", "aS"), "odd": ("chi", "G", "aS")}
NAMES = {p: SYM + FIELDS[p] + tuple("d" + n for n in MOVING[p]) for p in FIELDS}
S = {n: sp.Symbol(n) for p in NAMES for n in NAMES[p]}
L, KAP, KD = sp.symbols("L kappa Kd")
a, r, s, K, Q, E0, k = (S[n] for n in SYM)
H1, H2 = K / 3 + 2 * s, K / 3 - s                                    # rates of the axis and of the sphere
SDOT = -K * s + (1 / r**2 - 2 * Q**2 / r**4) / 3
ENERGY = 6 * s**2 - 2 / r**2 + 2 * Q**2 / r**4
PHIDOT = 9 * s**2 - 1 / r**2 + 2 * Q**2 / r**4


def need(ok, what):
    if not ok:
        raise RuntimeError("FAILED: " + what)                        # not SystemExit: that would hang a worker pool


# ---------------------------------------------------------------- second-order action, one angular number
def second_order(task):
    """Expand the full action to second order in the fields, average over z, integrate over the sphere."""
    parity, l = task
    names = ["e", "x", "w", "c", "S", "k", "a", "ai", "r", "ri", "s", "K", "Q", "E0"] + list(NAMES[parity][7:])
    ring, *gens = sp.ring(names, sp.QQ)                              # w = 1/(1-x^2), ai = 1/a, ri = 1/r
    g = dict(zip(names, gens))
    e, x, w, c, sn, kk, A, ai, R, ri, ss, KK, QQ, En = gens[:14]
    one, zero, q = ring.one, ring.zero, sp.QQ

    def tr(p):                                                       # drop e^3, cancel a*ai and r*ri
        out = {}
        for m, co in p.items():
            if m[0] > 2:
                continue
            m = list(m)
            for i in (6, 8):
                n = min(m[i], m[i + 1])
                m[i] -= n
                m[i + 1] -= n
            out[tuple(m)] = out.get(tuple(m), 0) + co
        return ring.from_dict({m: v for m, v in out.items() if v})

    def total(items):
        return sum(items, zero)

    X = sp.Symbol("x")
    poly = sp.Poly(sp.legendre(l, X), X)
    Y, Y1, Y2 = (total(q(co.p, co.q) * x ** m[0] for m, co in P.terms()) for P in (poly, poly.diff(), poly.diff().diff()))
    u = 1 - x**2
    dz = lambda p: tr(-kk * sn * p.diff(c) + kk * c * p.diff(sn))
    dx = lambda p: tr(p.diff(x) + p.diff(w) * 2 * x * w**2)
    D = (dz, dx, lambda p: zero)
    mat = lambda f: [[tr(f(i, j)) for j in R3] for i in R3]
    mm = lambda A_, B_: mat(lambda i, j: total(A_[i][n] * B_[n][j] for n in R3))
    diag = lambda *v: mat(lambda i, j: v[i] if i == j else zero)

    def metric(pre):                                                 # first-order spatial metric
        f = lambda n: g[pre + n]
        M = [[zero] * 3 for _ in R3]
        if parity == "even":
            M[0][0] = 2 * A**2 * f("H") * Y * c
            M[0][1] = M[1][0] = f("chi") * Y1 * sn
            M[1][1] = R**2 * (2 * f("y") * Y * w + f("G") * (Y2 - x * w * Y1)) * c
            M[2][2] = R**2 * (2 * f("y") * Y * u - f("G") * x * u * Y1) * c
        else:
            M[0][2] = M[2][0] = f("chi") * u * Y1 * sn
            M[1][2] = M[2][1] = R**2 * f("G") * u * Y2 * c / 2
        return M

    h1, h0, hi = metric(""), diag(A**2, R**2 * w, R**2 * u), diag(ai**2, ri**2 * u, ri**2 * w)
    ha, hr = KK / 3 + 2 * ss, KK / 3 - ss
    d0, d1 = diag(2 * ha * A**2, 2 * hr * R**2 * w, 2 * hr * R**2 * u), metric("d")
    hdot = mat(lambda i, j: d0[i][j] + e * (d1[i][j] + h1[i][j].diff(A) * A * ha + h1[i][j].diff(R) * R * hr))
    m = mm(hi, h1)
    m2 = mm(m, m)
    mh, m2h = mm(m, hi), mm(m2, hi)
    inv = mat(lambda i, j: hi[i][j] - e * mh[i][j] + e**2 * m2h[i][j])
    h = mat(lambda i, j: h0[i][j] + e * h1[i][j])
    t, t2 = total(m[i][i] for i in R3), total(m2[i][i] for i in R3)
    root = tr(A * R**2 * (1 + e * t / 2 + e**2 * (t * t / 8 - t2 / 4)))
    al = g["al"] * Y * c if parity == "even" else zero
    N, Ninv = one + e * al, tr(one - e * al + e**2 * al * al)
    dh = [[[D[n](h[i][j]) for n in R3] for j in R3] for i in R3]
    G = [[[tr(total(inv[i][n] * (dh[n][j][p] + dh[n][p][j] - dh[j][p][n]) for n in R3)) / 2 for p in R3] for j in R3] for i in R3]
    ricci = mat(lambda j, p: total(D[i](G[i][j][p]) - D[p](G[i][j][i]) for i in R3)
                + total(G[i][i][n] * G[n][j][p] - G[i][p][n] * G[n][j][i] for i in R3 for n in R3))
    act = tr(tr(N * root) * tr(total(inv[i][j] * ricci[i][j] for i in R3 for j in R3)))

    if parity == "even":
        shift = [e * g["b"] * Y * sn, e * g["g"] * Y1 * c, zero]
        At, Az, Ax, Ap = e * g["a0"] * Y * sn, e * g["az"] * Y * c, e * g["aS"] * Y1 * sn, zero
        dAz, dAx, dAp = e * g["daz"] * Y * c, e * g["daS"] * Y1 * sn, zero
    else:
        shift = [zero, zero, e * g["g"] * u * Y1 * c]
        At, Az, Ax, Ap = zero, zero, zero, e * g["aS"] * u * Y1 * sn
        dAz, dAx, dAp = zero, zero, e * g["daS"] * u * Y1 * sn
    ext = mat(lambda i, j: hdot[i][j] - D[j](shift[i]) - D[i](shift[j]) + 2 * total(G[n][i][j] * shift[n] for n in R3))
    mx = mm(inv, ext)
    tm, m3 = total(mx[i][i] for i in R3), mm(mx, mx)
    act += tr(tr(Ninv * root) * tr(total(m3[i][i] for i in R3) - tm * tm / 3)) / 4         # sigma^2 / N
    pd = 9 * ss**2 - ri**2 + 2 * QQ**2 * ri**4
    act += tr(-q(4, 3) * pd * root) + tr(tr(N * root) * En)          # (4/3) phi d_t sqrt(h), by parts; N sqrt(h) E
    up = [tr(total(inv[i][j] * shift[j] for j in R3)) for i in R3]
    Fzx, Fzp, Fxp = dz(Ax) - dx(Az), dz(Ap), dx(Ap)
    F = [[zero, Fzx, Fzp], [-Fzx, zero, Fxp], [-Fzp, -Fxp, zero]]
    back = QQ * A * ri**2
    el = [tr(v - total(up[j] * F[j][i] for j in R3)) for i, v in enumerate((back + dAz - dz(At), dAx - dx(At), dAp))]
    act += tr(tr(Ninv * root) * tr(2 * total(tr(inv[i][j] * el[i]) * el[j] for i in R3 for j in R3)))
    act -= tr(2 * A * R**2 * (ai**2 * ri**2 * u * Fzx**2 + ai**2 * ri**2 * w * Fzp**2 + ri**4 * Fxp**2))

    acc = {}
    for mon, co in tr(act).items():
        if mon[0] == 2 and mon[3] % 2 == 0 and mon[4] % 2 == 0:      # cos^2, sin^2 -> 1/2
            slot = acc.setdefault(mon[5:], {}).setdefault(mon[2], {})
            slot[mon[1]] = slot.get(mon[1], 0) + co / 2
    out, px = {}, sp.Poly(1 - X**2, X)
    for key, byw in acc.items():
        W, tot = max(byw), sp.Poly(0, X)
        for n, dct in byw.items():
            tot += sp.Poly.from_dict({(p,): sp.Rational(v.numerator, v.denominator) for p, v in dct.items()}, X) * px ** (W - n)
        for _ in range(W):
            tot, rem = tot.div(px)
            need(rem.is_zero, "pole on the axis")
        prim = tot.integrate(X)
        val = (prim.eval(1) - prim.eval(-1)) * (2 * l + 1)
        if val:
            out[key] = val
    return parity, l, out


def assemble(results, parity):
    """Fit the dependence on L = l(l+1). Five values of l, degree at most three: two spare points."""
    data = {l: out for p, l, out in results if p == parity}
    names, act = ("k", "a", "ai", "r", "ri", "s", "K", "Q", "E0") + NAMES[parity][7:], 0
    sub = {"ai": 1 / a, "ri": 1 / r}
    for key in set().union(*data.values()):
        fit = sp.interpolate([(l * (l + 1), data[l].get(key, 0)) for l in sorted(data)], L)
        need(fit == 0 or sp.degree(fit, L) <= 3, "the action is not a cubic in l(l+1)")
        act += sp.expand(fit) * sp.prod([sub.get(n, S.get(n, 0)) ** p for n, p in zip(names, key) if p])
    return sp.expand(act)


def flow(u, funcs=(), kd=KD):
    """Time derivative along the background; K(t) is left free unless kd is given."""
    out = sp.diff(u, a) * a * H1 + sp.diff(u, r) * r * H2 + sp.diff(u, s) * SDOT + sp.diff(u, K) * kd
    return out + sum(sp.diff(u, f[i]) * f[i + 1] for f in funcs for i in range(len(f) - 1))


def euler(act, parity, pure, funcs, kd=KD):
    """Field equations of `act`, evaluated on the field configuration `pure`."""
    sub = {S[n]: sp.sympify(v) for n, v in pure.items()}
    sub.update({S["d" + n]: flow(sp.sympify(pure[n]), funcs, kd) for n in MOVING[parity]})
    for n in FIELDS[parity]:
        eq = sp.diff(act, S[n]).subs(sub, simultaneous=True)
        if n in MOVING[parity]:
            eq -= flow(sp.diff(act, S["d" + n]).subs(sub, simultaneous=True), funcs, kd)
        yield n, sp.simplify(eq)


# ---------------------------------------------------------------- reduction to the propagating fields
def reduce_action(act, fields, aux, odd_k, weights):
    """Integrate out the auxiliary fields at a = r = 1; return kinetic A, mixing B, potential C and D."""
    v = [S["d" + n] for n in fields] + [S[n] for n in fields] + [S[n] for n in aux]
    act1 = act.subs({a: 1, r: 1})
    act1 = act1.subs({S[n]: S[n] / k for n in odd_k}, simultaneous=True)
    hess = sp.hessian(sp.expand(act1), v).applyfunc(lambda t: sp.expand(sp.expand(t).subs(k, sp.sqrt(KAP))))
    need(not any(t.has(sp.sqrt(KAP)) for t in hess), "odd powers of k remain")
    # scaling: action(a, r) = a * action(1, 1) with rescaled fields
    z = {S[n]: S[n] / (a ** p[0] * r ** p[1]) for n, p in weights.items()}
    z.update({S["d" + n]: S["d" + n] * r / (a ** weights[n][0] * r ** weights[n][1]) for n in fields})
    z.update({s: r * s, Q: Q / r, k: k * r / a})
    need(sp.simplify(sp.expand(act.subs({a: 1, r: 1}).subs(z, simultaneous=True) * a - act)) == 0, "scaling in a and r")
    dom, n = sp.QQ.frac_field(KAP, L, s, Q), 2 * len(fields)
    dm = lambda M: DomainMatrix.from_Matrix(M).convert_to(dom)
    red = (dm(hess[:n, :n]) - dm(hess[:n, n:]) * dm(hess[n:, n:]).inv() * dm(hess[n:, :n])).to_Matrix()
    det = sp.factor(dm(hess[n:, n:]).charpoly()[-1].as_expr() * (-1) ** len(aux))
    red, f = red.applyfunc(sp.cancel), len(fields)
    return red[:f, :f], red[:f, f:], red[f:, f:], det


def wave_matrices(red, weights):
    """Remove the symmetric part of B by a total derivative: B -> antisymmetric, C -> C - d(Bs)/dt."""
    A, B, C, _ = red
    sd, sym = (-K * s + (1 - 2 * Q**2) / 3) + s * H2, (B + B.T) / 2
    dt = lambda u: sp.diff(u, KAP) * 2 * KAP * (H2 - H1) + sp.diff(u, s) * sd - sp.diff(u, Q) * Q * H2
    rate = lambda i, j: (1 - weights[i][0] - weights[j][0]) * H1 + (1 - weights[i][1] - weights[j][1]) * H2
    C2 = C - sp.Matrix(2, 2, lambda i, j: dt(sym[i, j]) + sym[i, j] * rate(i, j))
    return list(A), list((B - B.T) / 2), list(C2)


# ---------------------------------------------------------------- numerics
def start(M, q):
    r0 = max(np.roots([2, -3 * M, q * q]).real)                      # the leaf K = 0 between the horizons
    return r0, np.sqrt(abs(1 - 2 * M / r0 + q * q / r0**2))


def background(task):
    q, Ec, mu, T, fine = task
    w, (r0, a0) = np.sqrt(2 / (3 * Ec)), start(1.0, q)
    e0 = 2 * mu / (a0 * r0) ** 2
    s0 = np.sqrt((2 / r0**2 - 2 * q**2 / r0**4 + max(-e0, 0)) / 6)
    y = np.array([np.log(r0), np.log(a0), s0, -np.arcsin(np.sqrt(max(e0, 0) / Ec)) / w])

    def F(y):
        i2, x = np.exp(-2 * y[0]), y[2]
        k_, el, R = -0.75 * Ec * w * np.sin(2 * w * y[3]), q * q * i2 * i2, mu * i2 * np.exp(-2 * y[1])
        return np.array([k_ / 3 - x, k_ / 3 + 2 * x, -k_ * x + (i2 - 2 * el + R) / 3, 9 * x * x - i2 + 2 * el + 2 * R])

    t, out = 0.0, []
    while t < T and len(out) < 60000 and y[0] > -7 and abs(y[2]) < 200 * np.sqrt(Ec):
        dt = min(fine / (3 * abs(y[2]) + np.exp(-y[0]) + np.sqrt(Ec) * abs(np.sin(2 * w * y[3])) + 0.05), T - t + 1e-13)
        k1 = F(y)
        k2 = F(y + dt / 2 * k1)
        k3 = F(y + dt / 2 * k2)
        k4 = F(y + dt * k3)
        y, t = y + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4), t + dt
        i2 = np.exp(-2 * y[0])
        resid = 6 * y[2] ** 2 - 2 * i2 + 2 * (q * i2) ** 2 + 2 * mu * i2 * np.exp(-2 * y[1]) - Ec * np.sin(w * y[3]) ** 2
        out.append((t, np.exp(y[0]), y[1], y[2], y[3] * w / np.pi, resid))
    return task, np.array(out)


def waves(task):
    """Four independent solutions of the coupled wave equations through the bounce."""
    parity, mats, weights, q, Ec, kz, l, T, fine = task
    f, lam, w = sp.lambdify((KAP, L, s, K, Q), mats, "numpy", cse=True), l * (l + 1.0), np.sqrt(2 / (3 * Ec))

    def abc(y):
        R, A_ = np.exp(y[0]), np.exp(y[1])
        k_ = -0.75 * Ec * w * np.sin(2 * w * y[3])
        x = np.array(f((kz * R / A_) ** 2, lam, y[2] * R, k_ * R, q / R), float).reshape(3, 2, 2) * A_
        d = np.array([A_ ** -p[0] * R ** -p[1] for p in weights])
        x *= np.outer(d, d)
        return x[0] * R * R, x[1] * R, x[2], k_

    def rhs(z):
        A, B, C, k_ = abc(z[:4])
        i2, x, U = np.exp(-2 * z[0]), z[2], z[4:].reshape(4, 4)
        det = A[0, 0] * A[1, 1] - A[0, 1] ** 2
        vel = np.array([[A[1, 1], -A[0, 1]], [-A[0, 1], A[0, 0]]]) / det @ (U[2:] - B @ U[:2])
        el = (q * i2) ** 2
        return np.concatenate([[k_ / 3 - x, k_ / 3 + 2 * x, -k_ * x + (i2 - 2 * el) / 3, 9 * x * x - i2 + 2 * el],
                               vel.ravel(), (B.T @ vel + C @ U[:2]).ravel()])

    def size(z):                                                     # field times sqrt(kinetic coefficient per volume)
        A = abc(z[:4])[0]
        return np.sqrt(np.diag(A) / np.exp(z[1] + 2 * z[0]))[:, None] * z[4:].reshape(4, 4)[:2]

    r0, a0 = start(1.0, q)
    y = np.array([np.log(r0), np.log(a0), np.sqrt((2 / r0**2 - 2 * q**2 / r0**4) / 6), 0.0])
    A, B, _, _ = abc(y)
    unit = np.sqrt(a0 * r0**2 / np.diag(A))
    q0 = np.hstack([np.diag(unit), np.zeros((2, 2))])
    v0 = np.hstack([np.zeros((2, 2)), np.diag(unit) * np.sqrt(kz**2 / a0**2 + lam / r0**2)])
    z, t, top, n = np.concatenate([y, q0.ravel(), (A @ v0 + B @ q0).ravel()]), 0.0, 0.0, 0
    while t < T:
        rate = np.sqrt(kz**2 * np.exp(-2 * z[1]) + lam * np.exp(-2 * z[0])) + 3 * abs(z[2]) + np.exp(-z[0])
        dt = min(fine / (rate + np.sqrt(Ec) * abs(np.sin(2 * w * z[3]))), T - t + 1e-13)
        k1 = rhs(z)
        k2 = rhs(z + dt / 2 * k1)
        k3 = rhs(z + dt / 2 * k2)
        k4 = rhs(z + dt * k3)
        z, t, n = z + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4), t + dt, n + 1
        top = np.maximum(top, abs(size(z)).max(axis=1))
    J = np.block([[np.zeros((2, 2)), np.eye(2)], [-np.eye(2), np.zeros((2, 2))]])
    first, last = np.vstack([q0, A @ v0 + B @ q0]), z[4:].reshape(4, 4)
    drift = abs(last.T @ J @ last - first.T @ J @ first).max() / abs(first.T @ J @ first).max()     # exactly conserved
    return (parity, q, Ec, kz, l, fine), top, abs(size(z)).max(axis=1), z[3] * w / np.pi, drift


# ---------------------------------------------------------------- the checks
def check_background():
    N, ad, rd, vd, P, e = sp.symbols("N ad rd vd P e")               # e stands for E(phi)
    ha, hr = ad / a, rd / r
    lag = a * r**2 * (sp.Rational(2, 3) * (ha - hr) ** 2 / N + 2 * N / r**2 + sp.Rational(4, 3) * P * (ha + 2 * hr)
                      + N * e + 2 * vd**2 / (N * a**2))
    on = {ad: a * H1, rd: r * H2, vd: Q * a / r**2, e: ENERGY, N: 1}
    dt = lambda u: flow(u) + sp.diff(u, P) * PHIDOT
    need(sp.simplify(sp.diff(lag, N).subs(on)) == 0, "constraint")
    for x, v in ((a, ad), (r, rd)):
        need(sp.simplify(sp.diff(lag, x).subs(on) - dt(sp.diff(lag, v).subs(on))) == 0, f"field equation of {x}")
    need(dt(sp.diff(lag, vd).subs(on)) == 0, "Gauss law")
    Ec, w, x, M = sp.symbols("Ec w x M", positive=True)
    en = Ec * sp.sin(w * x) ** 2
    kk = -sp.Rational(3, 4) * sp.diff(en, x)                         # the equation of phi: (4/3) K + E' = 0
    need(sp.simplify((kk**2 - sp.Rational(3, 2) * en * (1 - en / Ec)).subs(w, sp.sqrt(2 / (3 * Ec)))) == 0, "K^2 = (3/2) E (1 - E/Ec)")
    extra = sp.Symbol("mu") / (a * r) ** 2                           # 8 pi rho of radiation streaming along the axis
    en, sd, pd = ENERGY + 2 * extra, SDOT + extra / 3, PHIDOT + 2 * extra
    rate = sp.diff(en, s) * sd + sp.diff(en, r) * r * H2 + sp.diff(en, a) * a * H1
    need(sp.expand(rate + sp.Rational(4, 3) * K * pd) == 0, "the constraint is preserved")
    need(sp.expand(pd - (1 / r**2 + 3 * s**2 + en)) == 0, "the clock rate is a sum of positive terms")
    f = 2 * M / x - 1 - Q**2 / x**2                                  # Reissner-Nordstrom between the horizons
    h1, h2 = -sp.diff(f, x) / (2 * sp.sqrt(f)), -sp.sqrt(f) / x
    kk, ss = h1 + 2 * h2, (h1 - h2) / 3
    rn = {s: ss, r: x, K: kk}
    need(sp.simplify(ENERGY.subs(rn) - sp.Rational(2, 3) * kk**2) == 0, "Reissner-Nordstrom solves the case E = (2/3) phi^2")
    need(sp.simplify(-sp.sqrt(f) * sp.diff(ss, x) - SDOT.subs(rn)) == 0, "its shear equation")
    need(sp.simplify(kk * x**2 * sp.sqrt(f) * x - (2 * x**2 - 3 * M * x + Q**2)) == 0, "K = 0 where 2 r^2 - 3 M r + Q^2 = 0")
    print("  equations follow from the action; dphi/dt = 1/r^2 + 3 s^2 + E; charged black hole recovered")


def check_one_horizon():
    x, M, b = sp.symbols("x M b", positive=True)
    R = sp.sqrt(x**2 + b**2)
    A = 3 * M * R**2 * (sp.atan(x / b) - sp.pi / 2) / b**3 + (3 * M * x + b**2) / b**2
    need(sp.simplify(sp.diff(R**4 * sp.diff(A / R**2, x), x) + 2) == 0, "relabelling identity for a sphere that bounces")
    need(sp.limit(x * (1 - A), x, sp.oo) == 2 * M, "mass M")
    f = sp.lambdify(x, A.subs({M: 1, b: sp.Rational(1, 2)}))
    v = [f(t) for t in np.linspace(-20, 50, 4000)]
    need(sum(p * n < 0 for p, n in zip(v, v[1:])) == 1, "exactly one horizon")
    print("  example with Z = 1 and G = g: a single horizon and an expanding interior")


def check_symmetry(act):
    P, W, M, T = (sp.symbols(n + "0:4") for n in ("p", "q", "m", "t"))
    on = {p: act[p].subs(E0, ENERGY) for p in act}
    pure = {"H": k * P[0] / a**2, "chi": P[0] - k * W[0], "G": 2 * W[0] / r**2, "y": 0, "al": 0, "b": P[1] - 2 * H1 * P[0],
            "g": W[1] - 2 * H2 * W[0], "a0": -Q / (a * r**2) * P[0] + M[1], "az": k * M[0], "aS": M[0]}
    for n, v in euler(on["even"], "even", pure, (P, W, M)):
        need(v == 0, f"spatial and electromagnetic gauge symmetry, even, {n}")
    pure = {"chi": -k * W[0], "G": 2 * W[0] / r**2, "g": W[1] - 2 * H2 * W[0], "aS": 0}
    for n, v in euler(on["odd"], "odd", pure, (W,)):
        need(v == 0, f"spatial gauge symmetry, odd, {n}")
    # General relativity: let the clock vary in space and integrate it out. Changes of time must then be a symmetry.
    root = a * r**2 * (S["H"] + 2 * S["y"] - L * S["G"] / 2)
    rootdot = flow(root) + a * r**2 * (S["dH"] + 2 * S["dy"] - L * S["dG"] / 2)
    div = a * r**2 * (k * S["b"] / a**2 - L * S["g"] / r**2)
    X = rootdot - div - K * (root + a * r**2 * S["al"])
    gr = on["even"] - sp.Rational(2, 3) * X**2 / (a * r**2)
    pure = {"H": H1 * T[0], "y": H2 * T[0], "chi": 0, "G": 0, "al": T[1], "b": k * T[0], "g": -T[0], "a0": 0,
            "az": Q * a / r**2 * T[0], "aS": 0}
    q2 = r**4 * (sp.Rational(2, 3) * K**2 - 6 * s**2 + 2 / r**2) / 2                          # E = (2/3) K^2
    for n, v in euler(gr, "even", pure, (T,), -PHIDOT):
        need(sp.simplify(sp.rem(sp.numer(sp.together(v)), sp.numer(sp.together(Q**2 - q2)), Q)) == 0, f"time symmetry of general relativity, {n}")
    print("  the wave action has every symmetry it must have; the GR case is also symmetric under changes of time")


def check_no_ghosts(red):
    """Kinetic matrices are positive, and the instantaneous part never degenerates. Exact polynomial identities."""
    z, gens = sp.Symbol("z"), (L, KAP, s, Q)
    poly = lambda e: sp.Poly(sp.expand(e), *gens)
    (A, _, _, det), (Ao, _, _, deto) = red["even"], red["odd"]
    D = poly(sp.denom(A[1, 1]))
    D = D if D.eval({L: 6, KAP: 0, s: 0, Q: 0}) > 0 else -D
    top = {}
    for i, j in ((0, 0), (0, 1), (1, 1)):
        num, den = sp.fraction(A[i, j])
        full, rest = (poly(num) * D).div(poly(den))
        need(rest.is_zero, "common denominator D")
        top[i, j] = full

    def positive(e, low):                                            # in L - low, kappa, s^2, Q^2
        c = sp.Poly(e.as_expr().subs(L, low + z), z, KAP, s, Q).terms()
        need(all(m[2] % 2 == 0 and m[3] % 2 == 0 for m, _ in c), "even in s and Q")
        return len(c) if all(v > 0 for _, v in c) else 0

    count = positive(D, 6)
    need(count and positive(poly(D.as_expr().subs(L, 2)), 0), "D > 0 for l >= 2 and for l = 1")
    front = poly((L + KAP + 9 * s**2 - 1 + 2 * Q**2) ** 2)           # (L + kappa + r^2 dphi/dt)^2
    need(top[0, 0] * top[1, 1] - top[0, 1] ** 2 == poly(16 * L**2 * (L - 2)) * front * D, "determinant of the even kinetic matrix")
    need(positive(top[1, 1].exquo(poly(4 * L)), 2), "A_22 > 0")
    need(top[0, 0].eval(L, 2).is_zero and top[0, 1].eval(L, 2).is_zero, "l = 1: only light moves")
    num, den = sp.fraction(sp.cancel(det))
    need(poly(num).div(D)[1].is_zero, "auxiliary determinant is a multiple of D")
    ratio = poly(num).div(D)[0].as_expr() / den
    need(ratio.free_symbols <= {L, KAP}, "and vanishes only with D")
    want = sp.diag(L * (L - 2) / (L - 2 + KAP), 4 * L)
    need((Ao - want).applyfunc(sp.cancel).is_zero_matrix and sp.cancel(deto * KAP - L * (L - 2 + KAP)) == 0, "odd kinetic matrix")
    print(f"  det(kinetic, even) = 16 L^2 (L-2) (L + kappa + r^2 dphi/dt)^2 / D; all {count} terms of D are positive for l >= 2")


def check_general_formula(red):
    """Section 7: a derivation by hand, in another gauge, for any homogeneous vacuum interior. It must give the same D at Q = 0."""
    n1, n2, kk = sp.symbols("n1 n2 kk")                              # shift, and k r/a, at r = 1
    total, div = 6 * s**2, kk * n1 - L * n2
    gap = (total - 2 * s * (2 * kk * n1 + L * n2) + (kk * n1) ** 2 + L * (n1 - kk * n2) ** 2 / 2 + n2**2 * (L**2 - L) - div**2 / 3)
    best = sp.solve([sp.diff(gap, n1), sp.diff(gap, n2)], [n1, n2], dict=True)[0]
    s2 = sp.cancel(gap.subs(best)).subs(kk, sp.sqrt(KAP))            # |transverse part of u Sigma|^2
    big = L + KAP + 9 * s**2 - 1                                     # lambda + dphi/dt
    top = sp.numer(sp.cancel(2 * big**2 - s2 * (7 * big - 6 * total)))
    D = sp.denom(sp.cancel(red["even"][0][0, 0].subs(Q, 0)))
    ratio = sp.cancel(top / D)
    need(ratio.is_number, "the general formula reproduces D")
    print("  a separate derivation by hand gives the same D for Q = 0")
    # the algebra of Theorem 7 for any dimension d: psi = conformal factor, v = d psi - (lapse change), p = momentum source
    d, R, S2, lam, S, psi, v, p = sp.symbols("d R S2 lam S psi v p")
    E, rate, n = S2 - R, (d * S2 - R) / (d - 1), d * psi - v         # constraint, and the homogeneous psi equation
    quad = (S2 * (d**2 * psi**2 / 2 - d * psi * n + n**2) - S2 * v**2 + S * v**2 + E * (d**2 * psi**2 / 2 + d * psi * n)
            + (d - 2) ** 2 * R * psi**2 / 2 + (d - 1) * (d - 2) * lam * psi**2 + n * psi * ((d - 2) * R + 2 * (d - 1) * lam)
            - d * (d - 1) * rate * psi**2 + p * v)
    at = sp.solve([sp.diff(quad, psi), sp.diff(quad, v)], [psi, v], dict=True)[0]
    gain = 4 * sp.cancel(quad.subs(at) / p**2)                       # kinetic matrix = 1 + gain * (S-direction)
    big = lam + rate
    formula = 1 - S * ((3 * d - 2) * big - 2 * d * S2) / ((d - 1) * big**2)
    need(sp.cancel(1 / (1 + gain * S) - formula) == 0, "Theorem 7 for any dimension")
    print("  algebra of Theorem 7 confirmed for any dimension")


def check_lowest(act):
    """l = 0: no wave at all, and the instantaneous equation can always be solved."""
    W = act["even"].subs(E0, ENERGY).subs(L, 0).subs({S["H"]: S["y"], S["dH"]: S["dy"]}, simultaneous=True)
    W = sp.expand(W)
    need(not W.has(S["dy"]), "l = 0 carries no velocity of the metric")
    v = [S["y"], S["al"], S["b"], S["a0"]]
    det = sp.hessian(W, v).det()
    need(sp.simplify(det + sp.Rational(256, 3) * (k * r) ** 4 / a**2 * (k**2 * r**2 / a**2 + r**2 * PHIDOT) ** 2) == 0, "l = 0 determinant")
    print("  l = 0: no wave; determinant proportional to (kappa + r^2 dphi/dt)^2")


def check_speeds(mats):
    mp.mp.dps = 40
    worst = 0
    for parity in mats:
        f = sp.lambdify((KAP, L, s, K, Q), mats[parity], "mpmath")
        for s0, q0 in ((2, 1.5), (-2, 1.5), (1, 0.0)):
            for kz, lz in ((1, 1), (1, 0.2), (0.2, 1)):
                dev = []
                for lam in (300, 3000):
                    kap, big = mp.mpf(kz * lam) ** 2, mp.mpf(lz * lam) ** 2
                    A, B, C = (mp.matrix(2, 2) for _ in R3)
                    for M, v in zip((A, B, C), f(kap, big, mp.mpf(s0), mp.mpf(-3), mp.mpf(q0))):
                        M[0, 0], M[0, 1], M[1, 0], M[1, 1] = v
                    w2, inv, comp = kap + big, A**-1, mp.zeros(4)
                    comp[0, 2] = comp[1, 3] = 1
                    comp[2:4, 0:2], comp[2:4, 2:4] = inv * C / w2, -2 * inv * B / mp.sqrt(w2)
                    dev.append(max(abs(x**2 + 1) for x in mp.eig(comp, left=False, right=False)))
                need(dev[1] < 0.11 * dev[0] or dev[1] < 1e-6, f"speed of light, {parity}, {s0}, {kz}, {lz}: {dev}")
                worst = max(worst, dev[1])
    print(f"  all four waves travel at the speed of light: |c^2 - 1| falls like 1/frequency (largest {float(worst):.1e})")


def check_by_parts(red, mats):
    """C - d(Bs)/dt in wave_matrices, against a finite difference along the background."""
    weights = {"even": ((0, 0), (1, 0)), "odd": ((0, 0), (0, 1))}
    for parity, wt in weights.items():
        B, C = red[parity][1], red[parity][2]
        f = sp.lambdify((KAP, L, s, Q), list((B + B.T) / 2) + list(C), "mpmath")
        g = sp.lambdify((KAP, L, s, K, Q), mats[parity][2], "mpmath")
        a0, r0, s0, k0, q0, kz, lam = (mp.mpf(x) for x in ("0.7", "1.3", "0.9", "-2.1", "0.8", "1.9", "12"))
        sd, eps = -k0 * s0 + (1 / r0**2 - 2 * q0**2 / r0**4) / 3, mp.mpf(10) ** -12

        def scaled(vals, at, rt, power):
            d = [at ** -x[0] * rt ** -x[1] for x in wt]
            return [at * rt**power * vals[2 * i + j] * d[i] * d[j] for i in (0, 1) for j in (0, 1)]

        def sym(h):
            at, rt = a0 * mp.exp(h * (k0 / 3 + 2 * s0)), r0 * mp.exp(h * (k0 / 3 - s0))
            return scaled(f((kz * rt / at) ** 2, lam, rt * (s0 + h * sd), q0 / rt)[:4], at, rt, 1)

        slope = [(u - v) / (2 * eps) for u, v in zip(sym(eps), sym(-eps))]
        kap = (kz * r0 / a0) ** 2
        old = scaled(f(kap, lam, r0 * s0, q0 / r0)[4:], a0, r0, 0)
        new = scaled(g(kap, lam, r0 * s0, r0 * k0, q0 / r0), a0, r0, 0)
        need(max(abs(o - d - n) for o, d, n in zip(old, slope, new)) < 1e-15 * max(map(abs, old)), f"integration by parts, {parity}")


def check_interiors(pool):
    cases = [(0.9, 30.0, 0.0, 40.0), (0.1, 1e3, 0.0, 40.0), (0.9, 30.0, 0.3, 30.0), (0.5, 1e3, 0.3, 30.0)]
    bad = [(0.0, 1e3, 0.0, 10.0), (0.9, 30.0, -1e-2, 40.0)]
    res = pool.map(background, [c + (f,) for c in cases + bad for f in (0.02, 0.01)], chunksize=1)
    print("     Q     Ec      mu     end t   smallest r   floor    6 s^2 max   ceiling   bounces")
    for (_, rough), ((q, Ec, mu, T, _), o) in zip(res[::2], res[1::2]):
        floor = np.sqrt((np.sqrt(1 + 2 * Ec * q * q) - 1) / Ec)
        low, top = o[:, 1].min(), 6 * (o[:, 3] ** 2).max()
        ceiling = Ec + 2 / low**2
        print(f"  {q:5.2f} {Ec:6.0f} {mu:7.2f} {o[-1, 0]:9.3f} {low:11.4g} {floor:8.4g} {top:12.4g} {ceiling:9.4g} {o[-1, 4]:8.2f}")
        if q > 0 and mu >= 0:
            need(o[-1, 0] >= T and low >= floor and top <= ceiling * (1 + 1e-6), "charged interior stays regular")
            err = abs(rough[-1, 1] / o[-1, 1] - 1)
            need(abs(o[:, 5]).max() < 1e-6 * Ec and err < 1e-3, f"accuracy: {abs(o[:, 5]).max():.1e} {err:.1e}")
        else:
            need(o[-1, 0] < T and abs(rough[-1, 0] / o[-1, 0] - 1) < 1e-3, "neutral, or negative energy: ends in finite time")
    print("  charge, with or without radiation: bounded on every slice. No charge, or a steady negative energy: singular in finite time")


def check_waves(pool, mats):
    wt = {"even": ((0, 0), (1, 0)), "odd": ((0, 0), (0, 1))}
    cases = [("even", 0.9, 30.0, 1.0, 2, 3.0), ("even", 0.5, 100.0, 1.0, 6, 3.0), ("even", 0.2, 300.0, 0.03, 3, 8.0),
             ("odd", 0.9, 30.0, 1.0, 2, 3.0), ("odd", 0.5, 100.0, 1.0, 6, 3.0), ("odd", 0.2, 300.0, 0.3, 3, 8.0),
             ("odd", 0.2, 300.0, 0.03, 3, 8.0), ("odd", 0.2, 300.0, 0.0001, 3, 8.0)]
    res = pool.map(waves, [(c[0], mats[c[0]], wt[c[0]]) + c[1:] + (f,) for c in cases for f in (0.1, 0.05)], chunksize=1)
    print("   type    Q     Ec       k   l   largest (gravity, light)   at the end    phase/pi   error   drift")
    for lo, hi in zip(res[::2], res[1::2]):
        (par, q, Ec, kz, l, _), top, end, ph, drift = hi
        err = max(abs(lo[1] / top - 1).max(), abs(lo[2] / end - 1).max())
        print(f"   {par:4s} {q:5.2f} {Ec:6.0f} {kz:7.4f} {l:3d}   {top[0]:9.2f} {top[1]:9.2f}     {end[0]:6.2f} {end[1]:6.2f} {ph:9.2f}   {err:.0e}   {drift:.0e}")
        need(ph > 0.9 and err < 1e-2 and drift < 1e-5, "accuracy of the waves")
        need(top.max() < 500 and (end <= top).all(), "waves cross the bounce with finite growth")
    first, coarse, later = pool.map(waves, [("odd", mats["odd"], wt["odd"], 0.9, 30.0, 0.0, 2, T, f) for T, f in ((8.0, 0.05), (40.0, 0.05), (40.0, 0.025))])
    print(f"  k = 0, l = 2, twist, Q = 0.9, Ec = 30: {first[2][0]:.0f} at t = 8, {later[2][0]:.0f} at t = 40, so the longest waves keep growing")
    need(max(first[4], later[4]) < 1e-5 and abs(coarse[2][0] / later[2][0] - 1) < 1e-2 and later[2][0] > 10 * first[2][0] > 1000, "the longest waves keep growing")
    print("  waves cross the bounce with finite growth in any finite time, but not with a common bound for all wavelengths")


def check_vacuum_flux():
    """Quantum stress of a massless 2D field (Polyakov) on the charged black hole, no radiation sent in."""
    x, M, N = sp.symbols("x M N", positive=True)
    f = 1 - 2 * M / x + Q**2 / x**2
    vac = N / (192 * sp.pi) * (2 * f * sp.diff(f, x, 2) - sp.diff(f, x) ** 2)
    rm, rp = M - sp.sqrt(M**2 - Q**2), M + sp.sqrt(M**2 - Q**2)
    kap = lambda rr: sp.Abs(sp.diff(f, x).subs(x, rr)) / 2
    at = lambda e, rr: e.subs(x, rr).subs({M: 1, Q: sp.Rational(4, 5)})
    unit = (N / (48 * sp.pi))
    need(sp.simplify(at(vac, rm) + unit * at(kap(rm), 1) ** 2) == 0, "ingoing flux at the inner horizon")
    need(sp.simplify(at(vac, rp) + unit * at(kap(rp), 1) ** 2) == 0, "outgoing flux of the static vacuum at the outer horizon")
    print("  steady ingoing quantum flux at the inner horizon: -N kappa_-^2 / 48 pi, negative")


def main():
    print("background")
    check_background()
    check_one_horizon()
    check_vacuum_flux()
    with Pool(4) as pool:
        print("wave action, l = 2 to 6")
        results = pool.map(second_order, [(p, l) for l in (6, 5, 4, 3, 2) for p in ("even", "odd")], chunksize=1)
        act = {p: assemble(results, p) for p in ("even", "odd")}
        check_symmetry(act)
        fixed = act["even"].subs({S[n]: 0 for n in ("chi", "G", "aS", "dchi", "dG", "daS")})
        # H = X + y ; the velocity of y only appears as a total derivative
        fixed = sp.expand(fixed.subs(E0, ENERGY).subs({S["H"]: S["H"] + S["y"], S["dH"]: S["dH"] + S["dy"]}, simultaneous=True))
        lin = fixed.coeff(S["dy"], 1)
        bx = lin.coeff(S["H"], 1)
        need(sp.expand(lin - bx * S["H"]) == 0 and fixed.coeff(S["dy"], 2) == 0, "y is not a moving field")
        fixed = sp.expand(fixed - lin * S["dy"] - (flow(bx) * S["H"] + bx * S["dH"]) * S["y"])
        need(not fixed.has(KD) and not fixed.has(K), "the wave action does not depend on K")
        we = {"H": (0, 0), "az": (1, 0), "y": (0, 0), "al": (0, 0), "b": (1, 0), "g": (0, 1), "a0": (0, 0)}
        red = {"even": reduce_action(fixed, ("H", "az"), ("y", "al", "b", "g", "a0"), ("b", "a0"), we)}
        # measure the twist field in units of its natural size, chi = a r X
        size = {S["G"]: 0, S["dG"]: 0, S["chi"]: a * r * S["chi"], S["dchi"]: a * r * (S["dchi"] + (H1 + H2) * S["chi"])}
        odd = sp.expand(act["odd"].subs(E0, ENERGY).subs(size, simultaneous=True))
        need(not odd.has(K) and not odd.has(KD), "the twist action does not depend on K")
        wo = {"chi": (0, 0), "aS": (0, 1), "g": (0, 1)}
        red["odd"] = reduce_action(odd, ("chi", "aS"), ("g",), ("g",), wo)
        check_no_ghosts(red)
        check_general_formula(red)
        check_lowest(act)
        mats = {"even": wave_matrices(red["even"], ((0, 0), (1, 0))), "odd": wave_matrices(red["odd"], ((0, 0), (0, 1)))}
        check_speeds(mats)
        check_by_parts(red, mats)
        print("homogeneous interiors, M = 1")
        check_interiors(pool)
        print("waves through the bounce")
        check_waves(pool, mats)
    print("PASS")


if __name__ == "__main__":
    main()
