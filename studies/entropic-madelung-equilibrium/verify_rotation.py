"""Numerical checks for ROTATION.md (numpy only).

Field equations are evaluated from the full covariant Lagrangians at a point of a random,
time-dependent spacetime. Fields are truncated Taylor series, so derivatives are exact and
the only error is rounding. No reduced action and no quoted field equation is used.

    python3 -I -B verify_rotation.py
"""
import itertools
import math
import os
import sys
from concurrent.futures import ProcessPoolExecutor

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np  # noqa: E402

DEGREE, TOL = 4, 1e-9
U, V, X = 0, 1, 2  # the coordinates that fields may depend on; the others are cyclic


# ---------------------------------------------------------------- truncated Taylor series
# Monomials are (powers of u, v, x; e1, e2) with e1^2 = e2^2 = 0. Trailing axis: batch.
MONO = [m + e for e in ((0, 0), (1, 0), (0, 1), (1, 1))
        for m in itertools.product(range(DEGREE + 1), repeat=3) if sum(m) <= DEGREE]
INDEX = {m: i for i, m in enumerate(MONO)}
_PAIRS = [[] for _ in MONO]
for _i, _a in enumerate(MONO):
    for _j, _b in enumerate(MONO):
        _c = tuple(p + q for p, q in zip(_a, _b))
        if _c in INDEX:
            _PAIRS[INDEX[_c]].append((_i, _j))
_PAIRS = [tuple(np.array(z) for z in zip(*t)) for t in _PAIRS]
_DERIV = [tuple(np.array(z) for z in zip(*[(INDEX[m], INDEX[m[:k] + (m[k] - 1,) + m[k + 1:]], m[k])
                                           for m in MONO if m[k] > 0])) for k in range(3)]


class Series:
    __array_priority__ = 100

    def __init__(self, c):
        self.c = c

    def __add__(self, o):
        if isinstance(o, Series):
            return Series(self.c + o.c)
        c = self.c.copy()
        c[0] = c[0] + o
        return Series(c)

    __radd__ = __add__

    def __neg__(self):
        return Series(-self.c)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, Series):
            return Series(self.c * o)
        out = np.empty((len(MONO), max(self.c.shape[1], o.c.shape[1])))
        for k, (i, j) in enumerate(_PAIRS):
            out[k] = (self.c[i] * o.c[j]).sum(0)
        return Series(out)

    __rmul__ = __mul__

    def compose(self, taylor):
        d = Series(self.c.copy())
        d.c[0] = 0
        out = d * 0 + taylor[-1]
        for t in reversed(taylor[:-1]):
            out = out * d + t
        return out

    def __pow__(self, p):
        if isinstance(p, int) and p >= 0:
            out = self * 0 + 1
            for _ in range(p):
                out = out * self
            return out
        x, coeffs, b = self.c[0], [], 1.0
        for k in range(DEGREE + 3):
            coeffs.append(b * x ** (p - float(k)))
            b *= (p - k) / (k + 1)
        return self.compose(coeffs)

    def __truediv__(self, o):
        return self * o**-1 if isinstance(o, Series) else Series(self.c / o)

    def __rtruediv__(self, o):
        return self**-1 * o

    def log(self):
        x = self.c[0]
        return self.compose([np.log(np.abs(x))] + [(-1) ** (k + 1) / (k * x**k) for k in range(1, DEGREE + 3)])

    def exp(self):
        x = np.exp(self.c[0])
        return self.compose([x / math.factorial(k) for k in range(DEGREE + 3)])

    def d(self, k):
        out = np.zeros_like(self.c)
        if k < 3:
            i, j, m = _DERIV[k]
            out[j] = self.c[i] * m[:, None]
        return Series(out)

    def value(self):
        return float(self.c[0, 0])


def const(x):
    c = np.zeros((len(MONO), 1))
    c[0] = x
    return Series(c)


def coordinate(k, x0):
    s = const(x0)
    s.c[INDEX[tuple(int(k == i) for i in range(3)) + (0, 0)]] = 1
    return s


def total(terms):
    terms = list(terms)
    out = terms[0]
    for t in terms[1:]:
        out = out + t
    return out


# ---------------------------------------------------------------- geometry
def christoffel(g):
    n = range(len(g))
    size = len(g)
    batch = max(x.c.shape[1] for row in g for x in row)
    g0 = np.array([[np.broadcast_to(x.c[0], batch) for x in row] for row in g]).transpose(2, 0, 1)
    i0 = np.linalg.inv(g0)
    zero = Series(np.zeros((len(MONO), batch)))
    inv = [[zero + i0[:, i, j] for j in n] for i in n]
    mul = lambda a, b: [[total(a[i][k] * b[k][j] for k in n) for j in n] for i in n]
    for _ in range(3):  # Newton iteration, exact after ceil(log2(DEGREE + 3)) steps
        p = mul(g, inv)
        inv = mul(inv, [[(2.0 if i == j else 0.0) - p[i][j] for j in n] for i in n])
    dg = [[[g[i][j].d(k) for k in n] for j in n] for i in n]
    low = [[[(dg[e][b][c] + dg[e][c][b] - dg[b][c][e]) * 0.5 for c in n] for b in n] for e in n]
    gam = [[[None] * size for _ in n] for _ in n]
    for a, b in itertools.product(n, n):
        for c in range(b + 1):
            gam[a][b][c] = gam[a][c][b] = total(inv[a][e] * low[e][b][c] for e in n)
    return inv, dg, low, gam


def horndeski(g, root, phi, functions):
    """sqrt(-g) times the Horndeski Lagrangian G2 - G3 Box(phi) + G4 R + ... in four dimensions."""
    n = range(4)
    inv, _, _, gam = christoffel(g)
    trace = [total(gam[a][a][c] for a in n) for c in n]
    ric = [[None] * 4 for _ in n]
    for b in n:
        for c in range(b + 1):
            t = total(gam[a][b][c].d(a) for a in range(3)) - trace[b].d(c)
            t = t + total(trace[e] * gam[e][b][c] for e in n)
            ric[b][c] = ric[c][b] = t - total(gam[a][c][e] * gam[e][b][a] for a in n for e in n)
    scalar = total(inv[a][b] * ric[a][b] for a in n for b in n)
    dp = [phi.d(k) for k in n]
    x = total(inv[a][b] * dp[a] * dp[b] for a in n for b in n) * -0.5
    hess = [[dp[a].d(b) - total(gam[c][a][b] * dp[c] for c in n) for b in n] for a in n]
    m = [[total(inv[a][c] * hess[c][b] for c in n) for b in n] for a in n]
    m2 = [[total(m[a][c] * m[c][b] for c in n) for b in n] for a in n]
    t1, t2 = total(m[a][a] for a in n), total(m2[a][a] for a in n)
    t3 = total(m2[a][b] * m[b][a] for a in n for b in n)
    g2, g3, g4, g4x, g5, g5x = functions(x)
    einstein = total(m[a][c] * inv[c][b] * ric[a][b] for a in n for b in n for c in n) - scalar * t1 * 0.5
    return root * (g2 - g3 * t1 + g4 * scalar + g4x * (t1 * t1 - t2) + g5 * einstein
                   - g5x * (t1**3 - t1 * t2 * 3 + t3 * 2) * (1 / 6))


def gauss_bonnet(g, root, alpha):
    """sqrt(-g)(R + alpha (R^2 - 4 Ric^2 + Riem^2)) in any dimension."""
    n = range(len(g))
    inv, dg, low, gam = christoffel(g)
    pairs = list(itertools.combinations(n, 2))
    index, size = {p: i for i, p in enumerate(pairs)}, range(len(pairs))
    riem = {}
    for i, (a, b) in enumerate(pairs):
        for j, (c, e) in enumerate(pairs[i:], i):
            t = (dg[a][e][b].d(c) + dg[b][c][a].d(e) - dg[a][c][b].d(e) - dg[b][e][a].d(c)) * 0.5
            riem[i, j] = riem[j, i] = t + total(gam[f][b][c] * low[f][a][e] - gam[f][b][e] * low[f][a][c] for f in n)
    raise_ = [[inv[a][c] * inv[b][e] - inv[a][e] * inv[b][c] for c, e in pairs] for a, b in pairs]
    mixed = [[total(raise_[i][k] * riem[k, j] for k in size) for j in size] for i in size]

    def component(a, b, c, e):
        s = (1 if a < b else -1) * (1 if c < e else -1)
        return mixed[index[min(a, b), max(a, b)]][index[min(c, e), max(c, e)]] * s

    ric = [[total(component(e, a, e, b) for e in n if e not in (a, b)) for b in n] for a in n]
    scalar = total(ric[a][a] for a in n)
    ric2 = total(ric[a][b] * ric[b][a] for a in n for b in n)
    riem2 = total(mixed[i][j] * mixed[j][i] for i in size for j in size) * 4
    return root * (scalar + (scalar * scalar - ric2 * 4 + riem2) * alpha)


# ---------------------------------------------------------------- Lagrangians and actions
def base(f, q):
    """The (u,v) block with a twist: -e^{2s} du dv + P du^2 + Q dv^2 + q (dy + A)^2."""
    e, a = (f["s"] * 2).exp() * -0.5, (f["Au"], f["Av"])
    block = [[f["P"], e], [e, f["Q"]]]
    return [[block[i][j] + q * a[i] * a[j] for j in range(2)] for i in range(2)], [q * a[0], q * a[1]]


def four_dim(functions, sphere):
    def lagrangian(f):
        x = coordinate(X, 0.3)
        shape = 1 - x * x if sphere else x * 0 + 1
        q = f["r"] * f["r"] * shape
        g2, twist = base(f, q)
        z = q * 0
        g = [g2[0] + [z, twist[0]], g2[1] + [z, twist[1]], [z, z, f["r"] * f["r"] / shape, z], twist + [z, q]]
        root = ((f["s"] * 4).exp() * 0.25 - f["P"] * f["Q"]) ** 0.5 * f["r"] * f["r"]
        return horndeski(g, root, f["phi"], functions)
    return lagrangian


def five_dim(alpha):
    def lagrangian(f):
        x, r2 = coordinate(X, 0.3), f["r"] * f["r"]
        q = r2 * x
        g2, twist = base(f, q)
        z = q * 0
        g = [g2[0] + [z, twist[0], z], g2[1] + [z, twist[1], z], [z, z, r2 / (x * (1 - x) * 4), z, z],
             twist + [z, q, z], [z, z, z, z, r2 * (1 - x)]]
        return gauss_bonnet(g, (f["s"] * 2).exp() * r2 * f["r"] * 0.25, alpha)
    return lagrangian


def tower(n, sign=1):
    """Order n of the regularised Lovelock tower."""
    def functions(x):
        z = x * 0
        if n == 1:
            return z, z, z + 1, z, z, z
        c = 2 ** (n - 1)
        g5 = x.log() * -4.0 if n == 2 else x ** (n - 2) * (-c * n * (n - 1) / (n - 2))
        return (x**n * (4.0 * c * (n - 1) * (2 * n - 3)), x ** (n - 1) * (-2.0 * sign * c * n * (2 * n - 3)),
                x ** (n - 1) * float(c * n), x ** (n - 2) * float(c * n * (n - 1)),
                g5 * sign, x ** (n - 3) * float(-c * n * (n - 1) * sign))
    return functions


def monomial(n, k):
    """One Horndeski function at a time, with the power of X fixed by scaling."""
    def functions(x):
        out = [x * 0] * 6
        if k < 2:
            out[k] = x ** (n - k)
        elif k == 2:
            out[2], out[3] = x ** (n - 1), x ** (n - 2) * float(n - 1)
        elif n == 2:
            out[4], out[5] = x.log(), x**-1
        else:
            out[4], out[5] = x ** (n - 2), x ** (n - 3) * float(n - 2)
        return out
    return functions


def log_wall(beta):
    """The whole tower summed for h = -ln(1 - beta psi)/beta. The wall is W = 1 - 2 beta X."""
    def functions(x):
        t = x * (2 * beta)
        w = 1 - t
        i = w**-1
        return ((t * i * i * 2 - t * i * 5 - w.log() * 3) * (2 / beta), (t * i * i * 2 - i) * -2.0, i,
                i * i * (2 * beta), (x.log() + t * i - w.log()) * (-2 * beta), t * i * i * x**-2 * -1.0)
    return functions


# ---------------------------------------------------------------- Euler-Lagrange equations
ORDERS = [m for m in itertools.product(range(3), repeat=3) if sum(m) <= 2]


def euler_lagrange(lagrangian, fields, slots, second=None):
    """Functional derivatives at the point, for each slot. With `second` (a list of dicts of
    perturbations) return the part linear in each perturbation, shape (perturbations, slots)."""
    probes = second or [{}]
    batch = len(probes) * len(slots) * len(ORDERS)
    f = {k: Series(np.repeat(v.c, batch, axis=1)) for k, v in fields.items()}
    for b, (probe, slot, m) in enumerate(itertools.product(probes, slots, ORDERS)):
        for name, h in probe.items():
            for mono, i in INDEX.items():
                if mono[3:] == (0, 0):
                    f[name].c[INDEX[mono[:3] + (1, 0)], b] += h.c[i, 0]
        f[slot].c[INDEX[m + (0, 1)], b] += 1 / math.prod(math.factorial(t) for t in m)
    out = lagrangian(f).c.reshape(len(MONO), len(probes), len(slots), len(ORDERS))
    e = (1, 1) if second else (0, 1)
    parts, result = {}, 0
    for i, m in sorted(enumerate(ORDERS), key=lambda t: sum(t[1])):
        p = {k: out[INDEX[k + e], :, :, i].copy() for k in itertools.product(range(3), repeat=3) if sum(k) <= 2}
        for k, known in parts.items():
            gap = tuple(a - b for a, b in zip(m, k))
            if min(gap) >= 0:
                for mono, val in known.items():
                    to = tuple(a + b for a, b in zip(mono, gap))
                    if to in p:
                        p[to] = p[to] - val / math.prod(math.factorial(t) for t in gap)
        parts[m] = p
        result = result + (-1) ** sum(m) * p[m] * math.prod(math.factorial(t) for t in m)
    return result if second else result[0]


# ---------------------------------------------------------------- random spacetimes
def random_series(rng, value, size=0.3):
    s = const(value)
    for m, i in INDEX.items():
        if m[2:] == (0, 0, 0) and sum(m) > 0:
            s.c[i] = rng.uniform(-size, size)
    return s


def spacetime(seed, sphere):
    """Random r(u,v), s(u,v) in a trapped region, with the scalar that solves the constraint."""
    rng = np.random.default_rng(seed)
    r, s = random_series(rng, 1.3), random_series(rng, 0.1)
    r.c[INDEX[1, 0, 0, 0, 0]], r.c[INDEX[0, 1, 0, 0, 0]] = -0.35, -0.5
    if sphere:  # r e^{-phi} has unit gradient in the metric e^{-2 phi} g; solved by iteration in u
        data = const(0.2)
        for k in range(1, DEGREE + 1):
            data.c[INDEX[0, k, 0, 0, 0]] = rng.uniform(-0.3, 0.3)
        data.c[INDEX[0, 1, 0, 0, 0]] = rng.uniform(0.2, 0.4)  # keeps r_v - r phi_v away from zero
        phi = data
        i, j, m = _DERIV[U]
        for _ in range(DEGREE + 1):
            rate = (r.d(U) + (s * 2).exp() / ((r.d(V) - r * phi.d(V)) * 4)) / r
            step = np.zeros_like(rate.c)
            step[i] = rate.c[j] / m[:, None]
            phi = data + Series(step)
    else:
        phi = r.log()
    zero = const(0)
    return {"r": r, "s": s, "phi": phi, "P": zero, "Q": zero, "Au": zero, "Av": zero}


def curvature(f, k):
    """psi = (k - (grad r)^2)/r^2 and the tensor C^{ab}, given as (uu, uv, vv)."""
    r, s = f["r"], f["s"]
    guv = (s * -2).exp() * -2.0
    psi = (k - guv * r.d(U) * r.d(V) * 2) / (r * r)
    second = lambda a: r.d(a).d(a) - s.d(a) * r.d(a) * 2
    c = guv * guv * second(V) * 2 / r, guv * (guv * r.d(U).d(V) * -2 / r - psi * 2), guv * guv * second(U) * 2 / r
    return psi, np.array([q.value() for q in c]), guv.value()


def h_of(kind, psi, beta=0.5):
    """h, h', h'' as series."""
    if kind == "log":
        w = 1 - psi * beta
        return w.log() * (-1 / beta), w**-1, w**-2 * beta
    return psi**kind, psi ** (kind - 1) * float(kind), psi ** max(kind - 2, 0) * float(kind * (kind - 1))


def close(a, b):
    a, b = np.asarray(a, float), np.asarray(b, float)
    return bool(np.all(np.abs(a - b) <= TOL * (1 + np.abs(a) + np.abs(b))))


# ---------------------------------------------------------------- checks
METRIC = ["P", "Q", "s"]


def wall_equations(f, sphere, h, hp):
    """Right-hand sides: h' times Einstein's uu and vv equations, and the uv equation for h."""
    gr = euler_lagrange(four_dim(tower(1), sphere), f, METRIC)
    r, e = f["r"].value(), math.exp(2 * f["s"].value())
    mixed = f["r"].d(U).d(V).value()
    psi = curvature(f, int(sphere))[0].value()
    uv = lambda a, b: 2 * r * b * mixed + e * r * r / 2 * (3 * a - 2 * psi * b)
    return np.array([gr[0] * hp, gr[1] * hp, gr[2] * uv(h, hp) / uv(psi, 1), 0])


def covariant(kind, sphere, seed):
    """The covariant action gives the equations of the wall theory, and the scalar equation holds."""
    f = spacetime(seed, sphere)
    h, hp, _ = (q.value() for q in h_of(kind, curvature(f, int(sphere))[0]))
    action = log_wall(0.5) if kind == "log" else tower(kind)
    return close(euler_lagrange(four_dim(action, sphere), f, METRIC + ["phi"]), wall_equations(f, sphere, h, hp))


def misfit_on_spheres(n):
    """Relative error of the best fit of four free coefficients at order n on round spheres."""
    rows, target = [], []
    for seed in (3, 5):
        f = spacetime(seed, True)
        h, hp, _ = (q.value() for q in h_of(n, curvature(f, 1)[0]))
        rows.append(np.array([euler_lagrange(four_dim(monomial(n, k), True), f, METRIC + ["phi"]) for k in range(4)]).T)
        target.append(wall_equations(f, True, h, hp))
    a, b = np.vstack(rows), np.concatenate(target)
    return float(np.abs(a @ np.linalg.lstsq(a, b, rcond=None)[0] - b).max() / np.abs(b).max())


def no_action_beyond_order_two():
    return misfit_on_spheres(2) < TOL and min(misfit_on_spheres(3), misfit_on_spheres(4)) > 1e-2


def twist_equations(kind, sphere, seed, five=False):
    """Measure Z and the tensor G^{ab} in
       L = sqrt(-g2) [ -Z r^4 F^2/4 - r^2 G^{ab} A_{a,x} A_{b,x} / 2 ]   (times angular weights)."""
    f = spacetime(seed, sphere)
    rng = np.random.default_rng(seed + 50)
    psi, c, guv = curvature(f, int(sphere))
    x0, y = 0.3, coordinate(X, 0.3) - 0.3
    if five:
        alpha = 0.4  # h = psi + 2 alpha psi^2 in five dimensions
        lagrangian = five_dim(alpha)
        hp, hpp, power, gap = psi * (4 * alpha) + 1, const(4 * alpha), 5, 2
        weight_f, weight_x = x0 / 2, x0 * x0 * (1 - x0) * 2
    else:
        lagrangian = four_dim(log_wall(0.5) if kind == "log" else tower(kind), sphere)
        _, hp, hpp = h_of(kind, psi)
        power, gap = 4, 1
        weight_f = 1 - x0 * x0 if sphere else 1.0
        weight_x = weight_f**2
    smooth = {"Au": random_series(rng, 0, 0.4), "Av": random_series(rng, 0, 0.4)}
    angular = [{"Au": y * y * 0.5}, {"Av": y * y * 0.5}]
    out = euler_lagrange(lagrangian, f, ["Au", "Av"], [smooth] + angular)
    field = smooth["Av"].d(U) - smooth["Au"].d(V)
    momentum = hp * f["r"] ** power * (f["s"] * -2).exp() * field * (2 * weight_f)
    good_z = close(out[0], [momentum.d(V).value(), -momentum.d(U).value()])
    area = f["r"].value() ** (power - 2) * math.exp(2 * f["s"].value()) / 2 * weight_x
    g_ab = np.array([out[1][0], out[1][1], out[2][1]]) / area
    lovelock = np.array([0, hp.value() * guv, 0]) + hpp.value() * c / gap
    if sphere and kind == 2 and not five:  # the scalar contributes the same tensor for e^{-2 phi} g
        other = dict(f, r=f["r"] * (-f["phi"]).exp(), s=f["s"] - f["phi"])
        fixed = lovelock - hpp.value() * math.exp(-4 * f["phi"].value()) * curvature(other, 1)[1]
        return good_z and close(g_ab, fixed) and not close(g_ab, lovelock)
    return good_z and close(g_ab, lovelock)


def scalar_term_is_rank_one(seed):
    """The scalar's contribution to G^{ab} on spheres is proportional to m^a m^b, m = grad(r e^{-phi})."""
    f = spacetime(seed, True)
    psi, c, guv = curvature(dict(f, r=f["r"] * (-f["phi"]).exp(), s=f["s"] - f["phi"]), 1)
    rt = f["r"] * (-f["phi"]).exp()
    m = guv * rt.d(V).value(), guv * rt.d(U).value()
    k = c[1] / (m[0] * m[1])
    return close(psi.value(), 0) and close(c, [k * m[0] ** 2, k * m[0] * m[1], k * m[1] ** 2]) and abs(k) > 1e-3


def integrate_v(rate, start):
    """Series in v with the given v-derivative and value."""
    i, j, m = _DERIV[V]
    out = np.zeros_like(rate.c)
    out[i] = rate.c[j] / m[:, None]
    return const(start) + Series(out)


def relabelled_time(offset):
    """t -> t + phi turns a static metric into the local twist mode A = (f/r^2)/(1-x^2) dt.
    Return the largest residual of the twist equation, for the scalar-tensor theory of order 2 on
    its own static solution. `offset` spoils the solution."""
    a, r0 = 0.3, 4.0
    f_of = lambda r: 1 + r * r * (1 - (1 + r**-3 * (8 * a)) ** 0.5) / (2 * a) + r**-2 * offset
    r = const(r0)  # r and phi as functions of r* = (v - u)/2, first as series in one variable
    for _ in range(DEGREE + 1):
        r = integrate_v(f_of(r), r0)
    phi = integrate_v((f_of(r) - f_of(r) ** 0.5) / r, 0.1)
    star = (coordinate(V, 0) - coordinate(U, 0)) * 0.5
    r, phi = (total(star**k * s.c[INDEX[0, k, 0, 0, 0], 0] for k in range(DEGREE + 1)) for s in (r, phi))
    f, x, zero = f_of(r), coordinate(X, 0.3), const(0)
    fields = {"r": r, "s": f.log() * 0.5, "phi": phi, "P": zero, "Q": zero, "Au": zero, "Av": zero}
    action = lambda q: [one + two * a for one, two in zip(tower(1)(q), tower(2)(q))]
    mode = f / (r * r * (1 - x * x)) * 0.5
    return float(np.abs(euler_lagrange(four_dim(action, True), fields, ["Au", "Av"], [{"Au": mode, "Av": mode}])).max())


def relabelling_identity():
    return relabelled_time(0.0) < TOL and relabelled_time(0.05) > 1e-4


# psi(H) and 1/h' = dpsi/dH, with H = 2M/r^3
THEORIES = {
    "gr": (lambda x: x, lambda x: 1 + 0 * x),
    "gauss-bonnet": (lambda x: (np.sqrt(1 + 2 * x) - 1), lambda x: 1 / np.sqrt(1 + 2 * x)),
    "hayward": (lambda x: x / (1 + x / 2), lambda x: (1 + x / 2) ** -2.0),
    "log": (lambda x: 2 * (1 - np.exp(-x / 2)), lambda x: np.exp(-x / 2)),
}


def one_horizon_theorem():
    """T = r h' is increasing only if f is. Every f with a minimum has T' < 0 outside that minimum."""
    r = np.geomspace(0.2, 200, 200001)
    good = True
    for name, (psi, w) in THEORIES.items():
        x = 2 * 1.0 / r**3
        f, t = 1 - r**2 * psi(x), r / w(x)
        falling_f, falling_t = r[1:][np.diff(f) < 0], r[1:][np.diff(t) < 0]
        if name == "gr":
            good &= falling_f.size == 0 and falling_t.size == 0
        else:
            good &= falling_f.size > 0 and falling_t.size > 0 and falling_t.max() > falling_f.max()
    return bool(good)


def mode_growth(name, ell, start, stop, mass=1.0, steps=2000):
    """log10 |Q| at `stop` for the time-independent twist mode with Q = 1, Q' = 0 at `start`."""
    psi, w = THEORIES[name]
    x = lambda r: 2 * mass / r**3
    f = lambda r: 1 - r * r * psi(x(r))
    step = 1e-5
    slope = lambda r: ((r + step) / w(x(r + step)) - (r - step) / w(x(r - step))) / (2 * step)
    lam, r, dr = (ell - 1) * (ell + 2), start, (stop - start) / steps
    rate = lambda r, y: np.array([y[1] * slope(r) * r * r / f(r), lam * w(x(r)) * y[0] / r**4])
    y, largest = np.array([1.0, 0.0]), 1.0
    for _ in range(steps):
        a = rate(r, y)
        b = rate(r + dr / 2, y + dr / 2 * a)
        c = rate(r + dr / 2, y + dr / 2 * b)
        y = y + dr / 6 * (a + 2 * b + 2 * c + rate(r + dr, y + dr * c))
        r += dr
        largest = max(largest, abs(y[0]))
    return math.log10(largest)


def growth():
    """beta = 1/2, M = 1: T' < 0 for r < 1.442 and the inner horizon is at 0.739."""
    wall = [mode_growth("log", ell, 1.413, 0.753) for ell in (5, 10, 20)]
    einstein = mode_growth("gr", 20, 1.413, 0.753)
    print("log10 growth of modes l = 5, 10, 20 inside the wall black hole: " + ", ".join(f"{g:.1f}" for g in wall)
          + f"; general relativity, l = 20: {einstein:.1f}")
    return wall[2] - wall[1] > 9 and wall[1] - wall[0] > 4 and einstein < 0.5


CHECKS = {
    "action: plane, order 2": (covariant, 2, False, 1),
    "action: plane, order 3": (covariant, 3, False, 2),
    "action: plane, order 5": (covariant, 5, False, 3),
    "action: plane, closed form for the logarithm": (covariant, "log", False, 4),
    "action: sphere, order 2, any scalar solution": (covariant, 2, True, 3),
    "action: sphere, none of this form at orders 3 and 4": (no_action_beyond_order_two,),
    "twist: general relativity": (twist_equations, 1, True, 3),
    "twist: plane, order 3": (twist_equations, 3, False, 4),
    "twist: plane, logarithm": (twist_equations, "log", False, 5),
    "twist: sphere, order 2 with scalar": (twist_equations, 2, True, 7),
    "twist: 5D Gauss-Bonnet, no scalar": (twist_equations, 2, True, 3, True),
    "twist: the scalar's term has rank one": (scalar_term_is_rank_one, 7),
    "identity: t -> t + phi solves the twist equation": (relabelling_identity,),
    "theorem: T' >= 0 leaves room for one horizon": (one_horizon_theorem,),
    "modes: growth inside the wall black hole": (growth,),
}


def main():
    with ProcessPoolExecutor() as pool:
        jobs = {name: pool.submit(call[0], *call[1:]) for name, call in CHECKS.items()}
        results = {name: job.result() for name, job in jobs.items()}
    for name, good in results.items():
        print("PASS" if good else "FAIL", name)
    return 0 if all(results.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
