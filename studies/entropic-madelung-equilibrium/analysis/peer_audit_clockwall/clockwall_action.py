"""Second-order action of the clock wall on the charged homogeneous interior, for every l at once.

    L = N sqrt(h) [R + sigma^2 + (4/3) K phi + E(phi)] - N sqrt(h) F^2,   phi = phi(t),   E = Ec sin^2(w phi), w^2 = 2/(3 Ec).

Method.  A spherical harmonic is replaced by an isotropic random field with covariance P_l(cos gamma).  Its jets at one
point have covariances that are polynomials in L = l(l+1), so the action density averaged over the sphere is obtained at a
single point, with L symbolic.  Nothing is fitted in l.  All fields are kept, so every gauge identity can be tested off shell.
Frame components at a = r = 1: h = delta + p,  p_zz = 2 H Y, p_zA = X D_A Y, p_AB = 2 y Y + G D_A D_B Y (even), and
p_zA = X S_A, p_AB = G D_(A S_B) (odd), S_A the dual gradient.  n lapse, (b, g) shift, (t, z, S) the light potential.
"""
import contextlib
import io
import multiprocessing
import os
from concurrent.futures import ProcessPoolExecutor

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"

import numpy as np
from scipy.integrate import solve_ivp
import sympy as sp
from sympy.polys.matrices import DomainMatrix

RESULTS = []


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name, flush=True)


RING, q, s, K, Q, L = sp.ring("q s K Q L", sp.QQ)
ONE = RING.one
R3 = range(3)

# ---------------------------------------------------------------- isotropic random harmonics
def jet_covariance(order):
    """E[d^ij Y d^kl Y] at one point: Taylor coefficients of P_l(cos gamma) with l(l+1) = L left symbolic."""
    big, a1, b1, a2, b2, ll = sp.ring("a1 b1 a2 b2 ll", sp.QQ)
    cut = lambda p: big.from_dict({m: c for m, c in p.items() if m[0] + m[1] <= order and m[2] + m[3] <= order})

    def reciprocal(z):
        out = term = big.one
        for _ in range(order):
            term = cut(-term * z)
            out += term
        return out

    gap = ((a1 - a2) ** 2 + (b1 - b2) ** 2) / 2                      # 1 - cos(gamma) in stereographic coordinates
    gap = cut(cut(gap * reciprocal((a1**2 + b1**2) / 4)) * reciprocal((a2**2 + b2**2) / 4))
    total = term = big.one
    for m in range(1, 2 * order + 1):
        term = cut(term * gap) * (ll - m * (m - 1)) * sp.QQ(-1, 2 * m * m)
        total += term
    f, table = [int(sp.factorial(n)) for n in range(order + 1)], {}
    for (i, j, k, l, p), c in total.items():
        table[i, j, k, l] = table.get((i, j, k, l), RING.zero) + L**p * (c * f[i] * f[j] * f[k] * f[l])
    return table

COV = jet_covariance(4)

# linear forms: {(field, "c" or "s", i, j): coefficient};  quadratic forms: {(field, field'): coefficient}
def lin(*parts):
    out = {}
    for c, f in parts:
        for key, v in f.items():
            out[key] = out.get(key, RING.zero) + c * v
    return {k_: v for k_, v in out.items() if v}

def dz(f):
    return {(n, "s" if t == "c" else "c", i, j): (-q if t == "c" else q) * v for (n, t, i, j), v in f.items()}

def mean(f, g, out, c=1):
    for (n1, t1, i, j), v1 in f.items():
        for (n2, t2, k, l), v2 in g.items():
            if t1 == t2 and (i, j, k, l) in COV:
                key = (n1, n2) if n1 <= n2 else (n2, n1)
                out[key] = out.get(key, RING.zero) + c * v1 * v2 * COV[i, j, k, l]

# ---------------------------------------------------------------- harmonics near the point, unit sphere
U, V = sp.symbols("u v")
def tensors():
    YS = {(i, j): sp.Symbol(f"Y{i}{j}") for i in range(5) for j in range(5 - i)}
    Y = sum(c * U**i * V**j / sp.factorial(i) / sp.factorial(j) for (i, j), c in YS.items())
    x, rho = (U, V), (U**2 + V**2) / 4
    fac = 1 - 2 * rho                                                # metric factor (1+rho)^-2 to second order
    slope = [-x[0] / 2, -x[1] / 2]
    dl = lambda i, j: int(i == j)
    gam = lambda c, a, b: dl(c, a) * slope[b] + dl(c, b) * slope[a] - dl(a, b) * slope[c]
    d1 = [sp.diff(Y, z) for z in x]
    cov = lambda W: [[sp.diff(W[b], x[a]) - sum(gam(c, a, b) * W[c] for c in (0, 1)) for b in (0, 1)] for a in (0, 1)]
    twist = [sp.diff(Y, V), -sp.diff(Y, U)]                          # dual gradient, conformally invariant
    DD, DS = cov(d1), cov(twist)
    sym = [[(DS[a][b] + DS[b][a]) / 2 for b in (0, 1)] for a in (0, 1)]
    out = {"1": Y, "g": d1, "t": twist, "Yg": [[Y * fac * dl(a, b) for b in (0, 1)] for a in (0, 1)], "DD": DD, "DS": sym}
    names = {str(v): k_ for k_, v in YS.items()}

    def jets(e):
        res = {}
        for i in range(3):
            for j in range(3 - i):
                w = sp.expand(sp.diff(e, *([U] * i + [V] * j)) if i + j else e).subs({U: 0, V: 0})
                res[i, j] = {names[str(n)]: sp.QQ(int(sp.numer(c)), int(sp.denom(c))) for n in w.free_symbols for c in [w.coeff(n)]}
        return res
    conv = lambda e: [conv(z) for z in e] if isinstance(e, list) else jets(e)
    return {n: conv(e) for n, e in out.items()}
T = tensors()

def piece(field, trig, tensor, order=(0, 0), c=1):
    return {(field, trig, i, j): ONE * c * v for (i, j), v in tensor[order].items()}

def perturbation(parity, dot=""):
    """Frame components p_ij of the metric perturbation as functions d -> linear form, d = (nz, nu, nv) derivatives."""
    def entry(i, j):
        i, j = min(i, j), max(i, j)
        def at(o):
            if parity == "even":
                if (i, j) == (0, 0):
                    return lin((1, piece("H" + dot, "c", T["1"], o, 2)))
                if i == 0:
                    return lin((1, piece("X" + dot, "s", T["g"][j - 1], o)))
                return lin((1, piece("y" + dot, "c", T["Yg"][i - 1][j - 1], o, 2)), (1, piece("G" + dot, "c", T["DD"][i - 1][j - 1], o)))
            if (i, j) == (0, 0):
                return {}
            if i == 0:
                return lin((1, piece("X" + dot, "s", T["t"][j - 1], o)))
            return lin((1, piece("G" + dot, "c", T["DS"][i - 1][j - 1], o)))
        return at
    return [[entry(i, j) for j in R3] for i in R3]

def nth(at, dirs):
    o = (sum(d == 1 for d in dirs), sum(d == 2 for d in dirs))
    f = at(o)
    for d in dirs:
        if d == 0:
            f = dz(f)
    return f

def quadratic_action(parity, gr=False, energy=None):
    """Second-order part of N sqrt(h)[R + sigma^2/N^2 + E] - (4/3) phidot sqrt(h) + Maxwell, at a = r = 1."""
    p, pd_ = perturbation(parity), perturbation(parity, ".")
    P0 = [[p[i][j]((0, 0)) for j in R3] for i in R3]
    P1 = [[pd_[i][j]((0, 0)) for j in R3] for i in R3]
    D1 = [[[nth(p[i][j], (k,)) for j in R3] for i in R3] for k in R3]
    D2 = [[[[nth(p[i][j], (k, l)) for j in R3] for i in R3] for l in R3] for k in R3]
    out, half = {}, sp.QQ(1, 2)
    en = 6 * s**2 + 2 * Q**2 - 2 if energy is None else energy
    clock = 9 * s**2 - 1 + 2 * Q**2
    H = [K / 3 + 2 * s, K / 3 - s, K / 3 - s]
    tr = lin(*[(1, P0[i][i]) for i in R3])
    # curvature: R_ijkl linear part, background part, and the square of the connection
    lower = [[[lin((half, D1[i][m][j]), (half, D1[j][m][i]), (-half, D1[m][i][j])) for j in R3] for i in R3] for m in R3]
    U1 = lambda i, j, k, l: lin((half, D2[j][k][i][l]), (half, D2[i][l][j][k]), (-half, D2[i][k][j][l]), (-half, D2[j][l][i][k]))
    U0 = lambda i, j, k, l: (int(i == k and j == l) - int(i == l and j == k)) if min(i, j, k, l) > 0 else 0
    R1 = lin(*[(1, U1(i, j, i, j)) for i in R3 for j in R3], *[(-2 * U0(i, j, k, j), P0[i][k]) for i in R3 for j in R3 for k in R3 if U0(i, j, k, j)])
    for i in R3:
        for j in R3:
            for m in R3:
                mean(lower[m][j][i], lower[m][i][j], out, 1)
                mean(lower[m][j][j], lower[m][i][i], out, -1)
            for k in R3:
                mean(P0[i][k], U1(i, j, k, j), out, -2)
                w = U0(i, j, k, j)
                if w:
                    for m in R3:
                        mean(P0[i][m], P0[m][k], out, 2 * w)
                for l in R3:
                    w = U0(i, j, k, l)
                    if w:
                        mean(P0[i][k], P0[j][l], out, w)
    lapse = lin((1, piece("n", "c", T["1"]))) if parity == "even" else {}
    mean(tr, R1, out, half)
    mean(lapse, R1, out, 1)
    pot = 2 + en - sp.QQ(4, 3) * clock                                # coefficient of sqrt(h) at second order
    mean(tr, tr, out, pot / 8)
    for i in R3:
        for j in R3:
            mean(P0[i][j], P0[i][j], out, -pot / 4)
    mean(lapse, tr, out, (2 + en) / 2)
    # shear
    if parity == "even":
        shift = lambda i, o: piece("b", "s", T["1"], o) if i == 0 else piece("g", "c", T["g"][i - 1], o)
    else:
        shift = lambda i, o: {} if i == 0 else piece("g", "c", T["t"][i - 1], o)
    grad = [[lin((1, nth(lambda o, j=j: shift(j, o), (i,)))) for j in R3] for i in R3]
    N0 = [shift(i, (0, 0)) for i in R3]
    rate = [[lin((1, P1[i][j]), (-1, grad[i][j]), (-1, grad[j][i])) for j in R3] for i in R3]
    E1 = [[lin((half * (H[i] - H[j]), P0[i][j]), (half, rate[i][j])) for j in R3] for i in R3]
    trE1 = lin(*[(1, E1[i][i]) for i in R3])
    def trace_second(weight, c):                                     # sum_i weight_i (E2)_ii
        for i in R3:
            for m in R3:
                mean(P0[i][m], P0[m][i], out, c * weight[i] * half * (H[i] - H[m]))
                mean(P0[i][m], rate[m][i], out, -c * weight[i] * half)
                mean(lower[m][i][i], N0[m], out, c * weight[i])
    dev = [2 * s, -s, -s]
    for i in R3:
        for j in R3:
            mean(E1[i][j], E1[j][i], out, 1)
    mean(trE1, trE1, out, -sp.QQ(1, 3))
    trace_second([2 * d for d in dev], 1)                             # 2 tr(H E2) - (2/3) K tr E2
    sig1 = lin(*[(2 * dev[i], E1[i][i]) for i in R3])                 # first-order change of sigma^2
    vol = lin((half, tr), (-1, lapse))                                # first-order change of sqrt(h)/N
    mean(vol, sig1, out, 1)
    def kinetic_volume(c):                                            # second-order part of sqrt(h)/N
        mean(tr, tr, out, c / 8)
        for i in R3:
            for j in R3:
                mean(P0[i][j], P0[i][j], out, -c / 4)
        mean(lapse, tr, out, -c / 2)
        mean(lapse, lapse, out, c)
    kinetic_volume(6 * s**2)
    # Maxwell: 2 sqrt(h)/N |E|^2 - N sqrt(h) F^2
    if parity == "even":
        pot_t = lambda o: piece("t", "s", T["1"], o)
        A = lambda i, o, d="": piece("z" + d, "c", T["1"], o) if i == 0 else piece("S" + d, "s", T["g"][i - 1], o)
    else:
        pot_t = lambda o: {}
        A = lambda i, o, d="": {} if i == 0 else piece("S" + d, "s", T["t"][i - 1], o)
    DA = [[nth(lambda o, j=j: A(j, o), (i,)) for j in R3] for i in R3]
    F = [[lin((1, DA[i][j]), (-1, DA[j][i])) for j in R3] for i in R3]
    e1 = [lin((1, A(i, (0, 0), ".")), (-1, nth(pot_t, (i,)))) for i in R3]
    for i in R3:
        mean(e1[i], e1[i], out, 2)
        mean(P0[0][i], e1[i], out, -4 * Q)
        mean(P0[0][i], P0[i][0], out, 2 * Q**2)
        mean(N0[i], F[i][0], out, -4 * Q)
        for j in R3:
            mean(F[i][j], F[i][j], out, -1)
    mean(vol, lin((4 * Q, e1[0]), (-2 * Q**2, P0[0][0])), out, 1)
    kinetic_volume(2 * Q**2)
    if gr:                                                            # the clock varies in space and is integrated out
        X = lin((1, trE1), (-K, lapse))
        mean(X, X, out, -sp.QQ(2, 3))
    return {key: v for key, v in out.items() if v}


# ---------------------------------------------------------------- time dependence and gauge identities
a, r, k, Kd = sp.symbols("a r k Kd")
qs, ss, Ks, Qs, Ls, kap = (sp.Symbol(n) for n in ("q", "s", "K", "Q", "L", "kappa"))
MOVING = {"even": ("H", "y", "X", "G", "z", "S"), "odd": ("X", "G", "S")}
FIXED = {"even": ("n", "b", "g", "t"), "odd": ("g",)}
H1, H2 = Ks / 3 + 2 * ss, Ks / 3 - ss
SDOT = -Ks * ss + (1 / r**2 - 2 * Qs**2 / r**4) / 3
CLOCK = 9 * ss**2 - 1 / r**2 + 2 * Qs**2 / r**4                       # d phi/dt, with the constraint used


def restore(act):
    """The action for general a(t), r(t): dimensional analysis, and frame rates of the light potential."""
    scale, total = {qs: k * r / a, ss: r * ss, Ks: r * Ks, Qs: Qs / r}, 0
    for (f, g), c in act.items():
        term = c.as_expr().subs(scale, simultaneous=True)
        for n in (f, g):
            base = n.rstrip(".")
            term *= r * (sp.Symbol("d" + base) + {"z": H1, "S": H2}.get(base, 0) * sp.Symbol(base)) if n.endswith(".") else sp.Symbol(base)
        total += a * term
    return sp.expand(total)


def flow(u, funcs, kdot):
    out = sp.diff(u, a) * a * H1 + sp.diff(u, r) * r * H2 + sp.diff(u, ss) * SDOT + sp.diff(u, Ks) * kdot
    return out + sum(sp.diff(u, f[i]) * f[i + 1] for f in funcs for i in range(len(f) - 1))


def field_equations(act, parity, pure, funcs, kdot=Kd, shell=lambda e: e):
    val = {sp.Symbol(n): sp.sympify(pure.get(n, 0)) for n in MOVING[parity] + FIXED[parity]}
    val.update({sp.Symbol("d" + n): flow(sp.sympify(pure.get(n, 0)), funcs, kdot) for n in MOVING[parity]})
    out = []
    for n in MOVING[parity] + FIXED[parity]:
        e = sp.diff(act, sp.Symbol(n)).subs(val, simultaneous=True)
        if n in MOVING[parity]:
            e -= flow(sp.diff(act, sp.Symbol("d" + n)).subs(val, simultaneous=True), funcs, kdot)
        out.append(sp.simplify(shell(e)))
    return out


def gauge_vectors():
    zt, om, em, tm = (sp.symbols(n + "0:4") for n in ("Z", "O", "M", "T"))
    along = {"H": k * zt[0], "X": a * zt[0] / r - k * r * om[0] / a, "G": 2 * om[0], "b": a * zt[1], "g": r * om[1], "t": -Qs * a / r**2 * zt[0]}
    light = {"t": em[1], "z": k * em[0] / a, "S": em[0] / r}
    twist = {"X": -k * r / a * om[0], "G": 2 * om[0], "g": r * om[1]}
    time = {"H": H1 * tm[0], "y": H2 * tm[0], "n": tm[1], "b": k * tm[0] / a, "g": -tm[0] / r, "z": Qs / r**2 * tm[0]}
    return (along, (zt, om)), (light, (em,)), (twist, (om,)), (time, (tm,))


def part_symmetry(even, odd):
    along, light, twist, time = gauge_vectors()
    ev, od = restore(even), restore(odd)
    check("1a  even action: both spatial coordinate changes are symmetries off shell, for arbitrary K(t)", not any(field_equations(ev, "even", *along)))
    check("1b  even action: electromagnetic gauge symmetry", not any(field_equations(ev, "even", *light)))
    check("1c  odd action: spatial coordinate change is a symmetry, for arbitrary K(t)", not any(field_equations(od, "odd", *twist)))
    q2 = r**4 * (sp.Rational(2, 3) * Ks**2 - 6 * ss**2 + 2 / r**2) / 2  # E = (2/3) K^2

    def shell(e):
        return sp.rem(sp.expand(sp.numer(sp.together(e))), sp.expand(Qs**2 - q2), Qs)
    gr = restore(quadratic_action("even", gr=True))
    check("1d  E = (2/3) phi^2 with a local clock: changes of time are a symmetry (general relativity)", not any(field_equations(gr, "even", *time, -CLOCK, shell)))
    check("1e  control: without the local clock (the clock wall) changes of time are NOT a symmetry", any(field_equations(ev, "even", *time, -CLOCK, shell)))
    broken = dict(even)
    broken["g", "g"] = broken["g", "g"] + L
    check("1f  control: one changed coefficient breaks the identities", any(field_equations(restore(broken), "even", *along)))


# ---------------------------------------------------------------- reduction
FIELD = sp.QQ.frac_field(kap, Ls, ss, Qs)


def matrix(act, order, scaled=()):
    """Symmetric matrix of the quadratic form in the given order; `scaled` fields are divided by q."""
    m = [[0] * len(order) for _ in order]
    for (f, g), c in act.items():
        if f in order and g in order:
            e = c.as_expr()
            for n in (f, g):
                e = e / qs if n in scaled else e
            e = sp.expand(e).subs(qs, sp.sqrt(kap))
            i, j = order.index(f), order.index(g)
            m[i][j] += e / 2
            m[j][i] += e / 2
    return DomainMatrix.from_Matrix(sp.Matrix(m)).convert_to(FIELD)


def eliminate(act, moving, aux, scaled):
    """L = x'Ax' + 2 x'Bx + xCx after the fields `aux` are integrated out; entries are elements of FIELD."""
    order = [n + "." for n in moving] + list(moving) + list(aux)
    m, n, f = matrix(act, order, scaled), 2 * len(moving), len(moving)
    red = (m[:n, :n] - m[:n, n:] * m[n:, n:].inv() * m[n:, :n]).to_dense().to_list()
    return [[row[c:c + f] for row in red[q0:q0 + f]] for q0, c in ((0, 0), (0, f), (f, f))] + [m[n:, n:].charpoly()[-1] * (-1) ** len(aux)]


def expr(m):
    return sp.Matrix(2, 2, lambda i, j: m[i][j].as_expr())


def split(even):
    """H = w + y; the only velocity of y, -8 s w dy/dt, is moved to w by parts."""
    out = {}
    names = lambda f: {"H": ("w", "y"), "H.": ("w.", "y.")}.get(f, (f,))
    for (f, g), c in even.items():
        for i in names(f):
            for j in names(g):
                key = (i, j) if i <= j else (j, i)
                out[key] = out.get(key, RING.zero) + c
    coeff = out.pop(("w", "y."))
    clean = coeff == -8 * s and not any(v for key, v in out.items() if "y." in key and not {x.rstrip(".") for x in key} & {"X", "G", "S"})
    out["w", "y"] = out.get(("w", "y"), RING.zero) + sp.QQ(8, 3) * (1 - 2 * Q**2)
    out["w.", "y"] = out.get(("w.", "y"), RING.zero) + 8 * s
    return out, clean


def stiffness(B, C, parity):
    """Potential matrix after the symmetric part of B is removed by parts, as C0 + K C1 (d/dt taken at a = r = 1)."""
    fk, _, fs, fq = FIELD.field.gens
    third, light = sp.QQ(1, 3), (2 * fs if parity == "even" else -fs)
    zero = [[None, None], [None, None]], [[None, None], [None, None]]
    for i in (0, 1):
        for j in (0, 1):
            S = (B[i][j] + B[j][i]) / 2
            ds, dq, count = S.diff(fs), S.diff(fq), i + j
            free = -6 * fs * fk * S.diff(fk) + ((1 - 2 * fq**2) * third - fs**2) * ds + fs * fq * dq + S * (fs - count * light)
            zero[0][i][j] = C[i][j] - free
            zero[1][i][j] = -(-2 * third * fs * ds - third * fq * dq + S * (2 - count) * third)
    return zero


LAM = Ls + kap + 9 * ss**2 - 1 + 2 * Qs**2                            # r^2 times the lapse operator


def positive_terms(e, start):
    """Number of terms of a polynomial in L - start, kappa, s^2, Q^2 if all coefficients are positive, otherwise 0."""
    shift = e.ring.gens
    p = e.compose(shift[1], shift[1] + start)
    fine = all(c > 0 and m[2] % 2 == 0 and m[3] % 2 == 0 for m, c in p.items())
    return (len(p), min(p.values())) if fine else (0, 0)


def reductions(even, odd):
    act, clean = split(even)
    return eliminate(act, ("w", "z"), ("y", "n", "b", "g", "t"), ("b", "t")), eliminate(odd, ("X", "S"), ("g",), ("g",)), clean


def at_one(x):
    """Value of a field element at L = 2 (l = 1) as numerator and denominator."""
    gen = x.numer.ring.gens[1]
    return x.numer.evaluate(gen, 2), x.denom.evaluate(gen, 2)


def part_reduction(even, red, redo, clean):
    check("2a  y = conformal mode of the sphere has no velocity beyond a total derivative", clean)
    (A, B, C, det), (Ao, Bo, Co, _) = red, redo
    fk, fl, fs, fq = FIELD.field.gens
    big = fl + fk + 9 * fs**2 - 1 + 2 * fq**2
    dA = A[0][0] * A[1][1] - A[0][1] ** 2
    D = 4 * fl**2 * (fl - 2) * big**2 / dA                             # L = v'Av here, so det(2A) = 4 det A
    check("2b  det(2A) = 16 L^2 (L-2) (L + kappa + r^2 phidot)^2 / D with D a polynomial", D.denom.is_ground)
    D = D.numer / D.denom.LC
    count, low = positive_terms(D, 6)
    check(f"2c  D has {count} terms in (L-6, kappa, (rs)^2, Q^2/r^2), smallest coefficient {low}, all positive", count == 81)
    a22 = A[1][1] * D / (2 * fl)
    check("2d  A_22 > 0 by the same argument, so A is positive definite for every l >= 2, with no use of E >= 0", a22.denom.is_ground and positive_terms(a22.numer / a22.denom.LC, 6)[0] > 0)
    ratio = det / D
    check("2e  determinant of the five eliminated fields = D x " + str(sp.factor(ratio.as_expr())) + ": never zero", ratio == -2 * fl / (3 * fk**2))
    check("2f  odd kinetic matrix diag(L(L-2)/(L-2+kappa), 4L)", 2 * Ao[0][0] == fl * (fl - 2) / (fl - 2 + fk) and 2 * Ao[1][1] == 4 * fl and Ao[0][1] == 0)
    even_c, odd_c = stiffness(B, C, "even"), stiffness(Bo, Co, "odd")
    flat = lambda m: [m[i][j] for i in (0, 1) for j in (0, 1)]
    check("2g  the reduced action never contains K. After integration by parts K stays out of the twist potential", not any(flat(odd_c[1])))
    check("2h  but it enters the even potential, linearly: this one term is where the clock wall and general relativity differ", any(flat(even_c[1])))
    gone = [m[i][j] for m in (A, *even_c, Ao, *odd_c) for i, j in ((0, 0), (0, 1))] + [B[0][1] - B[1][0], Bo[0][1] - Bo[1][0]]
    check("3a  l = 1: the gravity field w leaves the action completely (kinetic, mixing and potential entries all vanish)", all(at_one(x)[0] == 0 and at_one(x)[1] != 0 for x in gone))
    num, den = (e if e.LC > 0 else -e for e in at_one(A[1][1]))
    check("3b  l = 1: the one even light wave has positive kinetic term", all(c > 0 for e in (num, den) for c in e.values()))
    merged = {}
    for (f, g), c in even.items():                                    # l = 0: the coordinate z is fixed by H = y
        if not {x.rstrip(".") for x in (f, g)} & {"X", "G", "S", "g"}:
            f, g = (x.replace("H", "y") for x in (f, g))
            key = (f, g) if f <= g else (g, f)
            merged[key] = merged.get(key, RING.zero) + c.compose(L, RING.zero)
    vel = any(c and "y." in key for key, c in merged.items())
    d0 = matrix(merged, ["y", "n", "b", "t"], ("b", "t")).charpoly()[-1]
    check("3c  l = 0, k not 0: no metric velocity is left and det = -16/3 (kappa + r^2 phidot)^2, so there is no wave", not vel and (d0 / (big - fl) ** 2).as_expr() == sp.Rational(-16, 3))
    return D, even_c, odd_c


def part_constraints(even, _):
    """Constraint algebra at fixed k: one primary (trace) and four secondary constraints on a 12-dimensional phase space."""
    names = ("H", "y", "X", "G", "z", "S")
    aux = ("n", "b", "g", "t")
    m = lambda rows, cols: sp.Matrix(len(rows), len(cols), lambda i, j: (even.get((rows[i], cols[j])) or even.get((cols[j], rows[i])) or RING.zero).as_expr() * (1 if rows[i] == cols[j] else sp.Rational(1, 2)))
    dots = [n + "." for n in names]
    A, B, F = m(dots, dots), m(dots, names), m(dots, aux)
    null = A.nullspace()
    check("4a  exactly one velocity combination is absent (the expansion rate): one primary constraint", len(null) == 1)
    v = null[0]
    pinv = sp.zeros(6, 6)                                             # inverse of A on five independent directions
    keep = [i for i in range(6) if i != next(i for i in range(6) if v[i] != 0)]
    inner = A.extract(keep, keep).inv()
    for i, p in enumerate(keep):
        for j, t in enumerate(keep):
            pinv[p, t] = sp.cancel(inner[i, j])
    # P = A x' + B x + F u;  secondary constraints: dL/du = 2[F' x' + W' x + U u] = 0 with x' = pinv (P - B x - F u)
    W = m(names, aux)
    rows_p = [v.T] + [(F.T * pinv).row(i) for i in range(4)]
    rows_x = [-v.T * B] + [(W.T - F.T * pinv * B).row(i) for i in range(4)]
    rows_u = [v.T * F] + [sp.zeros(1, 4)] * 4
    U = (m(aux, aux) - F.T * pinv * F).applyfunc(sp.simplify)
    check("4b  lapse, shift and light potential drop out of all five constraints: they are pure multipliers", rows_u[0].applyfunc(sp.simplify).is_zero_matrix and U.is_zero_matrix)
    Cp, Cx = sp.Matrix.vstack(*rows_p), sp.Matrix.vstack(*rows_x)
    PB = (Cp * Cx.T - Cx * Cp.T).applyfunc(sp.factor)
    ok = PB.rank() == 2 and sp.Matrix.hstack(Cp, Cx).rank() == 5
    pair = sp.factor(PB[0, 1] / LAM.subs(kap, qs**2))
    check(f"4c  five constraints, Poisson matrix of rank 2: 3 first class + 2 second class, 12 - 2*3 - 2 = 4 = two waves", ok)
    check("4d  the second-class bracket is a constant times the lapse operator L + kappa + r^2 phidot", not pair.free_symbols and pair != 0)


def part_vacuum(A):
    """Q = 0 against the closed formula 1 - s^2[(3d-2)Lam - 2d Sig]/((d-1) Lam^2), d = 3, with s^2 minimised here."""
    n1, n2 = sp.symbols("n1 n2")
    kk = sp.sqrt(kap)
    # trace-free D_(i N_j) of N = (n1 sin Y, n2 cos DY), subtracted from diag(2s, -s, -s) cos Y;  averages from the random field
    z, ident = kk * n1, Ls * n2
    trace = (z - ident) / 3                                           # divergence/3 up to sign, coefficients of cos Y
    axis, cross = 2 * ss - (z - trace), (n1 - kk * n2) / 2
    # sphere block: -s Y delta - (n2 DDY - trace' delta Y);  <(DDY)^2> = L^2 - L, <Y lapl Y> = -L
    c0 = -ss + trace
    sphere = 2 * c0**2 + 2 * c0 * Ls * n2 + n2**2 * (Ls**2 - Ls)
    gap = sp.expand(axis**2 + 2 * Ls * cross**2 + sphere)
    best = sp.solve([sp.diff(gap, n1), sp.diff(gap, n2)], [n1, n2], dict=True)[0]
    s2, total, big = sp.cancel(gap.subs(best)), 6 * ss**2, LAM.subs(Qs, 0)
    inverse = 1 - s2 * (7 * big - 6 * total) / (2 * big**2)
    ratio = sp.factor(sp.cancel(A[0][0].as_expr().subs(Qs, 0) * inverse))
    check("5a  Q = 0: gravity kinetic term x Theorem 7 (d = 3) depends on L and kappa only: " + str(ratio), ratio.free_symbols <= {Ls, kap})


def part_ultraviolet(parts, stiff):
    eps, c = sp.symbols("epsilon c", positive=True)                   # kappa = c/eps^2, L = (1-c)/eps^2: any direction
    table = {}

    def leading(e):
        num, den = e.numer.as_expr(), e.denom.as_expr()
        if num == 0:
            return 99, sp.Integer(0)
        orders = []
        for x in (num, den):
            x = sp.Poly(x, kap, Ls)
            top = max(sum(m) for m in x.monoms())
            orders.append((top, sum(v * c ** m[0] * (1 - c) ** m[1] for m, v in x.terms() if sum(m) == top)))
        return -2 * (orders[0][0] - orders[1][0]), sp.factor(orders[0][1] / orders[1][1])
    good = mixing = True
    for name, (A, B, *_), (C, CK) in zip(("even", "odd"), parts, stiff):
        lead = {(i, j): (leading(A[i][j]), leading((B[i][j] - B[j][i]) / 2), leading(C[i][j])) for i in (0, 1) for j in (0, 1)}
        good &= all(leading(CK[i][i])[0] > leading(C[i][i])[0] for i in (0, 1))
        for i in (0, 1):
            good &= lead[i, i][2][0] == lead[i, i][0][0] - 2 and sp.simplify(lead[i, i][2][1] + lead[i, i][0][1]) == 0
        good &= 2 * lead[0, 1][0][0] > lead[0, 0][0][0] + lead[1, 1][0][0] and 2 * lead[0, 1][2][0] > lead[0, 0][2][0] + lead[1, 1][2][0]
        b2 = sp.simplify(lead[0, 1][1][1] ** 2 / (lead[0, 0][0][1] * lead[1, 1][0][1]))
        mixing &= 2 * lead[0, 1][1][0] == lead[0, 0][0][0] + lead[1, 1][0][0] and sp.simplify(b2 - Qs**2 * (1 - c)) == 0
        table[name] = b2
    check("6a  all four waves, every direction: stiffness = (kappa + L) x kinetic at leading order, so c_r^2 = c_angular^2 = 1 exactly", good)
    check("6b  first correction is gravity-light mixing: omega = |k| +- (Q/r^2) sin(theta), the same in both parities and as in GR", mixing)


# ---------------------------------------------------------------- numerics
def wall(Ec):
    w = np.sqrt(2 / (3 * Ec))
    return w, lambda p: Ec * np.sin(w * p) ** 2, lambda p: -0.75 * Ec * w * np.sin(2 * w * p)


def slice_k0(Q0):
    r0 = max(np.roots([2, -3, Q0 * Q0]).real)                          # M = 1
    return r0, np.sqrt(2 / r0 - 1 - Q0 * Q0 / r0**2), np.sqrt((2 / r0**2 - 2 * Q0 * Q0 / r0**4) / 6)


MATS = {}


def numeric(parts):
    for name, (A, B, C, _) in zip(("even", "odd"), parts):
        MATS[name] = sp.lambdify((kap, Ls, ss, Qs), list(expr(A)) + list(expr(B)) + list(expr(C)), "numpy", cse=True)


def follow(task):
    """Four independent solutions; largest canonical amplitude of gravity and light, in total and in each clock cycle."""
    parity, Q0, Ec, kz, l, T, stop = task
    w, energy, rate = wall(Ec)
    lam, f = l * (l + 1.0), MATS[parity]
    r0, a0, s0 = slice_k0(Q0)

    def coeffs(y):
        R, A0 = np.exp(y[0]), np.exp(y[1])
        m = np.array(f((kz * R / A0) ** 2, lam, y[2] * R, Q0 / R), float).reshape(3, 2, 2)
        d = np.array([1, 1 / (A0 if parity == "even" else R)])
        m = m * np.outer(d, d) * A0
        return m[0] * R * R, m[1] * R, m[2]

    def rhs(_, y):
        A, B, C = coeffs(y)
        x, p = y[4:8 + 4].reshape(2, 4), y[12:].reshape(2, 4)
        v, i2 = np.linalg.solve(A, p - B @ x), np.exp(-2 * y[0])
        kk = rate(y[3])
        return np.concatenate([[kk / 3 - y[2], kk / 3 + 2 * y[2], -kk * y[2] + (i2 - 2 * (Q0 * i2) ** 2) / 3, i2 + 3 * y[2] ** 2 + energy(y[3])],
                               v.ravel(), (B.T @ v + C @ x).ravel()])
    y0 = np.array([np.log(r0), np.log(a0), s0, 0.0])
    A, B, _ = coeffs(y0)
    unit = np.diag(np.sqrt(a0 * r0**2 / np.diag(A) / 2))
    x0 = np.hstack([unit, 0 * unit])
    v0 = np.hstack([0 * unit, unit * np.sqrt((kz / a0) ** 2 + lam / r0**2)])

    def halt(_, y):
        return y[3] * w / np.pi - stop
    halt.terminal = True
    sol = solve_ivp(rhs, (0, T), np.concatenate([y0, x0.ravel(), (A @ v0 + B @ x0).ravel()]), method="DOP853", rtol=1e-9, atol=1e-12, events=halt)
    size = np.array([np.abs(np.sqrt(2 * np.diag(coeffs(y)[0]) / np.exp(y[1] + 2 * y[0]))[:, None] * y[4:12].reshape(2, 4)).max(axis=1) for y in sol.y.T])
    phase = sol.y[3] * w / np.pi
    cycles = [size[(phase >= n) & (phase < n + 1)].max(axis=0) for n in range(int(phase[-1]) + 1)]
    return size.max(axis=0), size[-1], cycles, phase[-1], sol.t[-1]


PUBLISHED = [("even", 0.9, 30.0, 1.0, 2, 3.0, 1.8, 1.3), ("even", 0.2, 300.0, 0.03, 3, 8.0, 2.5, 5.0), ("odd", 0.9, 30.0, 1.0, 2, 3.0, 1.7, 1.3),
             ("odd", 0.2, 300.0, 0.3, 3, 8.0, 43, 3.1), ("odd", 0.2, 300.0, 0.03, 3, 8.0, 163, 3.7), ("odd", 0.2, 300.0, 0.0001, 3, 8.0, 230, 3.9)]
WALLS = [("odd", 0.2, Ec, 0.0, 3, 8.0, 9.0) for Ec in (300.0, 1000.0, 3000.0, 10000.0)]
LATER = [("odd", 0.2, 300.0, 0.0, 3, 1e4, 2.9), ("odd", 0.2, 300.0, 0.0, 2, 1e4, 2.9), ("odd", 0.9, 30.0, 0.0, 2, 1e4, 1.9), ("even", 0.2, 300.0, 1e-5, 3, 1e4, 2.9)]


def part_bounce(pool):
    jobs = [c[:6] + (9.0,) for c in PUBLISHED] + WALLS + LATER
    res = list(pool.map(follow, jobs))
    print("  parity    Q      Ec        k  l   largest (gravity, light)     at the end    phase/pi")
    for (p, q0, ec, kz, l, _, _), (top, end, _, ph, _) in zip(jobs, res):
        print(f"  {p:5s} {q0:5.2f} {ec:7.0f} {kz:8.5f} {l:2d}   {top[0]:10.4g} {top[1]:9.4g}   {end[0]:9.4g} {end[1]:9.4g}   {ph:6.3f}")
    ok = all(abs(res[i][0][0] / c[6] - 1) < 0.05 and abs(res[i][0][1] / c[7] - 1) < 0.05 for i, c in enumerate(PUBLISHED))
    check("8a  the six published amplification factors are reproduced", ok)
    check("8b  'then fade' fails for the longest published wave: at the last time shown it is still above 85% of its maximum", res[5][1][0] > 0.85 * res[5][0][0])
    gains = [z[0][0] for z in res[6:10]]
    check(f"8c  230 is not typical: at Q = 0.2, l = 3, k = 0 the gain rises with Ec to {gains[2]:.4g} and {gains[3]:.4g}, still at its maximum when the run stops",
          gains == sorted(gains) and gains[2] > 2e4 and all(abs(z[1][0] / z[0][0] - 1) < 1e-6 for z in res[7:10]))
    for (p, q0, ec, kz, l, _, _), z in zip(LATER, res[10:]):
        print(f"  cycle by cycle, {p} Q={q0} Ec={ec:.0f} l={l}: gravity " + " ".join(f"{c[0]:.4g}" for c in z[2]) + " | light " + " ".join(f"{c[1]:.4g}" for c in z[2]))
    light = all(all(later[1] > earlier[1] for earlier, later in zip(z[2], z[2][1:])) for z in res[10:])
    check("8d  following more clock cycles: the light amplitude of the longest waves reaches a higher maximum in every cycle", light)
    check("8e  and gravity stays within 1% of its earlier maximum or exceeds it (up to 13.9 against 2.47): no fading from cycle to cycle",
          all(z[2][-1][0] > 0.99 * max(c[0] for c in z[2][:-1]) for z in res[10:]))


def loop(task):
    """Transport of the wave equation once around the zero of a pole in complex time (Q = 0)."""
    kind, theory, l, r0, phi0, radius = task
    lam, f = l * (l + 1.0), MATS[kind]
    if theory == "clock":
        _, energy, rate = wall(30.0)
    else:
        energy, rate = (lambda p: 2 * p * p / 3), (lambda p: -p)
    s0 = np.sqrt((energy(phi0) + 2 / r0**2) / 6)
    gap = lam + r0**2 * (1 / r0**2 + 3 * s0**2 + energy(phi0)) if kind == "even" else lam - 2
    k2 = -gap / r0**2                                                  # a = 1 there: imaginary wave number on the pole

    def back(y):
        i2, kk = np.exp(-2 * y[0]), rate(y[3])
        return np.array([kk / 3 - y[2], kk / 3 + 2 * y[2], -kk * y[2] + i2 / 3, i2 + 3 * y[2] ** 2 + energy(y[3])])

    def full(y):
        R, A0 = np.exp(y[0]), np.exp(y[1])
        m = np.array(f(k2 * R * R / A0**2, lam, y[2] * R, 0.0), complex).reshape(3, 2, 2)[:, 0, 0]
        v = (y[6:8] / (A0 * R * R) - m[1] / R * y[4:6]) / m[0]
        return np.concatenate([back(y), v, (m[1] / R * v + m[2] / R**2 * y[4:6]) * A0 * R * R])

    def step(g, y, h):
        k1 = g(y)
        k2_ = g(y + h / 2 * k1)
        k3 = g(y + h / 2 * k2_)
        return y + h / 6 * (k1 + 2 * k2_ + 2 * k3 + g(y + h * k3))
    y = np.array([np.log(r0), 0, s0, phi0], complex)
    for _ in range(100):
        y = step(back, y, radius / 100)
    y, n = np.concatenate([y, [1, 0, 0, 1]]), 3000
    begin = y[:4].copy()
    for i in range(n):                                                # chords of the circle; the integrand is analytic
        y = step(full, y, radius * (np.exp(2j * np.pi * (i + 1) / n) - np.exp(2j * np.pi * i / n)))
    M = y[4:].reshape(2, 2)
    return abs(M - np.eye(2)).max(), abs(np.trace(M) - 2), abs(y[:4] - begin).max()


def part_instantaneous(pool):
    points = [(2, 1.0, 0.8), (3, 1.0, 2.5), (2, 0.7, 4.0), (3, 0.7, 4.0)]
    jobs = [(kind, th, *p, 0.02) for kind in ("even", "odd") for th in ("gr", "clock") for p in points]
    res = dict(zip(jobs, pool.map(loop, jobs)))
    pick = lambda kind, th: [v for j, v in res.items() if j[:2] == (kind, th)]
    print("  loop around the zero of the lapse operator, |M - 1|, clock wall: " + " ".join(f"{v[0]:.3e}" for v in pick("even", "clock")))
    check("7a  general relativity: the pole at L + kappa + r^2 phidot = 0 is a coordinate effect, the loop gives the identity", all(v[0] < 1e-8 for v in pick("even", "gr")))
    check("7b  clock wall: the loop gives a non-trivial matrix with both eigenvalues 1 (a logarithm). The instantaneous mode is physical",
          all(v[0] > 1e-3 and v[1] < 1e-7 for v in pick("even", "clock")))
    check("7c  twist waves have no such mode in either theory", all(v[0] < 1e-7 for th in ("gr", "clock") for v in pick("odd", th)))


def part_strength(parts, stiff):
    """Smallest normalised kinetic eigenvalue and sign of the stiffness on states allowed by the constraint, 0 <= E <= Ec."""
    rng, size = np.random.default_rng(3), 400000
    A = parts[0][0]
    fa = sp.lambdify((kap, Ls, ss, Qs), list(expr(A)), "numpy", cse=True)
    lam = rng.integers(2, 40, size) * 1.0
    lam, kp = lam * (lam + 1), np.exp(rng.uniform(-9, 9, size))
    er2, q2, turn = np.exp(rng.uniform(-6, 12, size)), rng.uniform(0, 1, size), rng.choice([-1.0, 1.0], size)
    q2 = q2 * (1 + er2 / 2)                                            # Q^2/r^2 <= 1 + E r^2/2
    s1 = np.sqrt((er2 + 2 - 2 * q2) / 6)
    full = lambda f, *args: [np.broadcast_to(x, (size,)) for x in f(*args)]
    m, free = full(fa, kp, lam, s1, np.sqrt(q2)), full(fa, kp, lam, 0 * s1, 0 * s1)
    n00, n11, n01 = m[0] / free[0], m[3] / free[3], m[1] / np.sqrt(free[0] * free[3])
    low = (n00 + n11) / 2 - np.sqrt((n00 - n11) ** 2 / 4 + n01**2)
    print(f"  kinetic eigenvalue relative to the empty state (s = Q = 0): smallest {low.min():.3f} over {size} allowed states")
    check("9a  no strong coupling in the sample: the ratio stays above 1/4, although r^2 E reaches 1.6e5", low.min() > 0.25)
    kr = turn * np.sqrt(1.5 * er2 * rng.uniform(0, 1, size))           # K^2 = (3/2) E (1 - E/Ec)
    bad = []
    for C0, C1 in stiff:
        c0, c1 = (full(sp.lambdify((kap, Ls, ss, Qs), list(expr(c)), "numpy", cse=True), kp, lam, s1, np.sqrt(q2)) for c in (C0, C1))
        o = [x + kr * y for x, y in zip(c0, c1)]
        bad.append((o[0] > 0) | (o[3] > 0) | (o[0] * o[3] - o[1] ** 2 < 0))
    short = kp + lam > 50 * (1 + er2)
    print(f"  stiffness of the wrong sign: even {bad[0].mean():.3f}, twist {bad[1].mean():.3f} of the states; among {short.sum()} short waves {(bad[0] | bad[1])[short].sum()}")
    check("9b  long waves can have stiffness of the wrong sign (growth on the scale of the background); short waves never", bad[1].mean() > 0.01 and not (bad[0] | bad[1])[short].any())
    cold = (A[0][0] - A[0][1] ** 2 / A[1][1]) / (FIELD.field.gens[1] - 2)
    signs = [positive_terms(e if e.LC > 0 else -e, 6)[0] for e in (cold.numer, cold.denom)]
    check("9c  light is coupled, A_12 is not zero; freezing the light field gives A_11 > 0 and eliminating its velocity also leaves gravity positive", A[0][1] != 0 and all(signs) and all(
        positive_terms(e if e.LC > 0 else -e, 6)[0] for e in ((A[0][0] / (FIELD.field.gens[1] - 2)).numer,)))


def quiet(name):
    """Run one symbolic part in a worker and hand its lines back in order."""
    RESULTS.clear()
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        globals()[name](quadratic_action("even"), quadratic_action("odd"))
    return text.getvalue(), list(RESULTS)


def main():
    print("second-order action, all l")
    even, odd = quadratic_action("even"), quadratic_action("odd")
    fork = multiprocessing.get_context("fork")
    with ProcessPoolExecutor(6, mp_context=fork) as pool:
        symmetry, algebra = pool.submit(quiet, "part_symmetry"), pool.submit(quiet, "part_constraints")
        red, redo, clean = reductions(even, odd)
        for number, part in enumerate((symmetry, None, algebra)):
            if number == 1:
                _, *stiff = part_reduction(even, red, redo, clean)
            else:
                text, res = part.result()
                print(text, end="")
                RESULTS.extend(res)
    part_vacuum(red[0])
    part_ultraviolet((red, redo), stiff)
    numeric((red, redo))
    with ProcessPoolExecutor(8, mp_context=fork) as pool:
        part_instantaneous(pool)
        print("waves through one and more clock cycles, M = 1")
        part_bounce(pool)
    part_strength((red, redo), stiff)
    print(f"checks {sum(RESULTS)}/{len(RESULTS)}")
    if not all(RESULTS):
        raise RuntimeError("some checks did not hold")


if __name__ == "__main__":
    main()
