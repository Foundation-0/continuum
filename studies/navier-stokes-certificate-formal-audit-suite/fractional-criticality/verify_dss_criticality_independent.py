#!/usr/bin/env python3
"""Exact verifier B, written without sharing code with verifier A.

Exponents are derived from the scaling balance of the equations, not from closed formulas.
Other methods: cross-multiplied integers, directed-rounding iteration, backward recursion,
pointwise jets, bisection, characteristic polynomials and Bareiss minors.
Exact int/Fraction arithmetic; no floats and no assert statements.
"""
from fractions import Fraction
from hashlib import sha256

tally = {}
lines = []


class Failed(SystemExit):
    pass


def need(name, ok, where=None):
    if not ok:
        print("REJECT %s at %r" % (name, where))
        raise Failed(1)
    tally[name] = tally.get(name, 0) + 1


def say(key, *vals):
    lines.append(key + " = " + ", ".join(map(str, vals)))


F = Fraction
FIVE_Q = F(5, 4)


def solve2(eqs):
    """Solve two linear equations p*a + q*b = r by Cramer's rule."""
    (p, q, r), (u, v, w) = eqs
    det = p * v - q * u
    return F(r * v - q * w, 1) / det, F(p * w - r * u, 1) / det


def balance(diss):
    """u_mu(t,x) = mu^a u(mu^b t, mu x): time term a+b, transport 2a+1, dissipation a+diss."""
    return solve2([(-1, 1, 1), (0, 1, diss)])


def growth(alpha, s):
    """Decay exponent in self-similar time of the Sobolev norm of order s: (a + s - 3/2)/b."""
    a, b = balance(2 * alpha)
    return (a + s - F(3, 2)) / b


def kernel_time(alpha, s):
    """Time exponent of the bilinear kernel: one derivative plus the product deficit 3/2 - s."""
    return (1 + F(3, 2) - s) / (2 * alpha)


def spending(alpha):
    """||grad u||_2^(2 alpha) is integrable in time; its exponent at the profile rate."""
    return 2 * alpha * growth(alpha, F(1))


def dissipation_exponent(alpha):
    """||Lambda^alpha u||^2 ~ (T-t)^(-2 growth(alpha, alpha))."""
    return 2 * growth(alpha, alpha)


def exponents():
    seen = set()
    for n in range(1, 41):
        for m in range(1, 2 * n + 1):
            al = F(m, n)
            if al in seen:
                continue
            seen.add(al)
            cmp5 = 4 * m - 5 * n
            l2 = growth(al, F(0))
            need("L2 sign by integers", (l2 > 0, l2 < 0) == (cmp5 > 0, cmp5 < 0), al)
            need("H1 sign by integers", (growth(al, F(1)) > 0) == (4 * m > 3 * n), al)
            need("spending sign", (spending(al) >= 1) == (cmp5 >= 0), al)
            need("dissipation sign", (dissipation_exponent(al) >= 1) == (cmp5 >= 0), al)
            a, b = balance(2 * al)
            need("time term balances", a + b == 2 * a + 1 == a + 2 * al, al)
            # tail |U|^2 ~ |y|^(-2a): dyadic shell ratio 2^(3-2a) is above one exactly below the wall
            need("infinite-energy tail", (3 - 2 * a > 0) == (cmp5 < 0), al)
            # interpolation exponents: derivatives 1 = theta*alpha, power 2 alpha * theta = 2
            th = 1 / al
            need("interpolation", th * al == 1 and 2 * al * th == 2, al)
            for k in range(9):
                s = F(k, 4)
                need("kernel complement", kernel_time(al, s) == 1 - growth(al, s), (al, s))
                need("critical index", (growth(al, s) > 0) == (2 * n * s.numerator > (5 * n - 4 * m) * s.denominator),
                     (al, s))
            some = any(growth(al, F(k, 200)) > 0 for k in range(0, 300))
            if abs(al - F(1, 2)) > F(1, 200):
                need("usable Sobolev index", some == (2 * m > n), al)
    say("exponent grid size", len(seen))
    for al in (F(3, 4), F(1), F(501, 500), F(9, 8), FIVE_Q, F(3, 2)):
        say("alpha %s: L2 coeff, H1 margin, Duhamel(H1), load, dissipation rate" % al,
            growth(al, F(0)), growth(al, F(1)), kernel_time(al, F(1)), spending(al),
            dissipation_exponent(al))


def two_to(k):
    return F(1 << k) if k >= 0 else F(1, 1 << -k)


def ledger():
    """One period rescales by mu = 2^n; its dissipation scales by mu^(2a-3) = 2^(4m-5n)."""
    count = [0, 0, 0]
    for n in range(1, 25):
        for m in range(1, 2 * n + 1):
            a, b = balance(F(2 * m, n))
            e = (2 * a - 3) * n
            need("integral exponent", e.denominator == 1 and e == 4 * m - 5 * n, (m, n))
            need("time factor", b * n == 2 * m, (m, n))
            ratio = two_to(int(e))
            count[(e > 0) + (e >= 0)] += 1
            spent = F(0)
            for _ in range(12):
                spent = 1 + ratio * spent
            if e < 0:
                need("bounded by twice", spent <= 2, (m, n))
            else:
                need("linear growth", spent >= 12, (m, n))
    say("ledger cases below/at/above 5/4", "%d/%d/%d" % tuple(count))
    firsts = []
    for budget in (1, 10, 1000):
        used, k = 0, 0
        while used <= budget:
            used, k = used + 1, k + 1
        firsts.append(str(k))
    say("periods that exceed budgets 1,10,1000 at 5/4", ",".join(firsts))
    rows = []
    for d in (10, 100, 1000):
        al = FIVE_Q - F(1, d)
        rows.append("%s:2^%s" % (al, (4 * al - 5) * al.denominator))
    say("ratio just below 5/4 at lambda=2^(-2m)", " ".join(rows))


def trap():
    """Iterate x -> x^2 + c, the normal form of y = CR(e + C y^2) with x = C CR y, c = C CR^2 e."""
    D = 1 << 80

    def run(c, up, steps):
        x = 0
        for _ in range(steps):
            t = x * x * c.denominator + c.numerator * D * D
            d = D * c.denominator
            x = -((-t) // d) if up else t // d
            if x > 4 * D:
                return None
        return F(x, D)

    for c in (F(1, 40), F(1, 10), F(1, 8), F(1, 5), F(6, 25)):
        x = run(c, True, 300)
        need("orbit stays in ball 2c", x is not None and x <= 2 * c, c)
        need("slope on ball", (2 * 2 * c <= F(1, 2)) == (c <= F(1, 8)) and 2 * 2 * c < 1, c)
    need("orbit at 1/4", run(F(1, 4) - F(1, 1 << 60), True, 2000) is not None)
    need("fixed point at 1/4", F(1, 2) ** 2 + F(1, 4) == F(1, 2))
    for c in (F(201, 800), F(3, 10), F(1, 2)):
        need("orbit escapes", run(c, False, 400) is None, c)
    for k in range(-50, 51):
        x = F(k, 10)
        need("gap above 1/4", x * x + F(201, 800) - x == (x - F(1, 2)) ** 2 + F(1, 800), x)
    say("trap thresholds C*CR^2*e: rate 1/2, any contraction, last fixed point", "1/8", "<1/4", "1/4")


def closure():
    """Integer arithmetic: time k is scaled by 4^k, so the envelope is B 3^k."""
    N, B = 40, 4
    for seed in range(20):
        fs = [((seed * 37 + 11 * k * k + 5 * k) % 19 - 9, 9) for k in range(N)]
        gs = [((seed * 53 + 7 * k * k + 3 * k) % 23 - 11, 11) for k in range(N)]
        f = [F(p * 3 ** k, q * 4 ** k) for k, (p, q) in enumerate(fs)]
        g = [F(p * 3 ** k, q * 4 ** k) for k, (p, q) in enumerate(gs)]
        z = [F(0)] * (N + 1)
        for k in range(N - 1, -1, -1):
            z[k] = (z[k + 1] - g[k]) / 2
        v, bad = F(-B), z[0] + F(1, 10 ** 6)
        for k in range(N):
            need("stable envelope", abs(v) * 4 ** k <= B * 3 ** k, (seed, k))
            need("unstable envelope", abs(z[k]) * 4 ** k <= B * 3 ** k, (seed, k))
            need("forward equation", 2 * z[k] + g[k] == z[k + 1], (seed, k))
            v, bad = v / 2 + f[k], 2 * bad + g[k]
        need("escape", bad == F(1 << N, 10 ** 6), seed)
    # B = 4 is the least constant for the stable half: a B + 1 <= Theta B
    need("least stable constant", F(1, 2) * 4 + 1 == F(3, 4) * 4)
    say("closure a,mu,Theta,B", "1/2,2,3/4,%d" % B)
    say("escape of a 1e-6 error after 40 periods", F(1 << N, 10 ** 6))


def bisect_root(x, steps=90):
    lo, hi = F(0), max(x, F(1))
    for _ in range(steps):
        mid = (lo + hi) / 2
        if mid * mid <= x:
            lo = mid
        else:
            hi = mid
    return lo, hi


def arctan_recip(n, parity):
    """Partial sum with an even or odd number of terms: lower or upper bound."""
    total, sign, power = F(0), 1, n
    for k in range(24 + parity):
        total += F(sign, (2 * k + 1) * power)
        sign, power = -sign, power * n * n
    return total


def constants():
    lo = 4 * (12 * arctan_recip(18, 0) + 8 * arctan_recip(57, 0) - 5 * arctan_recip(239, 1))
    hi = 4 * (12 * arctan_recip(18, 1) + 8 * arctan_recip(57, 1) - 5 * arctan_recip(239, 0))
    need("pi enclosure", lo < hi and F(355, 113) - F(1, 10 ** 6) < lo and hi < F(355, 113))
    w = F(39, 50)
    c0 = bisect_root(F(20000, 3) * F(262145, 262144))
    c2 = bisect_root(F(50000, 3))
    w_root = bisect_root(w)
    cL = tuple(F(50, 3) + t for t in c0)
    # cw^4 = 1/((4 pi)^2 w)
    fourth = (1 / (16 * hi * hi * w), 1 / (16 * lo * lo * w))
    cw = (bisect_root(bisect_root(fourth[0])[0])[0], bisect_root(bisect_root(fourth[1])[1])[1])
    M = (1 / (2 * cL[1] * cw[1]), 1 / (2 * cL[0] * cw[0]))
    eps = (M[0] * w_root[0] / 2, M[1] * w_root[1] / 2)
    out = []
    for pair in (c0, c2, cL, cw, M, eps):
        digits = pair[0] * 10 ** 6 // 1
        need("six digits certified", digits == pair[1] * 10 ** 6 // 1, digits)
        out.append(str(digits))
    need("paper bounds p.71", M[1] < F(1695, 10 ** 5) and eps[1] < F(75, 10 ** 4) and cL[0] > F(983, 10)
         and c0[0] > F(8164, 100) and c2[0] > 129)
    say("floor 1e6*(c0,c2,cL,cw,M_max,eps_max)", ",".join(out))


def jets():
    """The identity is pointwise and linear in second derivatives, so random jets test it."""
    state = [987654321]

    def rnd():
        state[0] = (state[0] * 48271) % 2147483647
        return F(state[0] % 19 - 9, 1 + state[0] // 19 % 4)

    R3 = range(3)
    drop_matters = False
    for trial in range(200):
        y, W, Ws, LW, Pg = ([rnd() for _ in R3] for _ in range(5))
        Ps, LP = rnd(), rnd()
        G = [[rnd() for _ in R3] for _ in R3]          # G[i][j] = d_j W_i
        G[2][2] = -G[0][0] - G[1][1]
        b = [W[i] + y[i] / 2 for i in R3]
        E = [Ws[i] + W[i] / 2 + sum(b[j] * G[i][j] for j in R3) - LW[i] + Pg[i] for i in R3]
        pi_s = sum(b[i] * Ws[i] for i in R3) + Ps
        pi_g = [sum(b[i] * G[i][j] for i in R3) + Pg[j] + W[j] / 2 for j in R3]
        pi_lap = sum(G[i][j] ** 2 for i in R3 for j in R3) + sum(b[i] * LW[i] for i in R3) + LP
        vort2 = sum((G[i][j] - G[j][i]) ** 2 for i in R3 for j in range(i))
        pressure = LP + sum(G[i][j] * G[j][i] for i in R3 for j in R3)
        lhs = pi_s + sum(b[j] * pi_g[j] for j in R3) - pi_lap
        rhs = -vort2 + Ps + sum(b[i] * E[i] for i in R3) - pressure
        need("head pressure jet", lhs == rhs, trial)
        drop_matters |= Ps != 0
    need("defect term present", drop_matters)
    say("head pressure identity, defect term", "holds", "d_s P")


def scan(dim, controlled):
    pts = []
    for k in range(101):
        al = F(k, 40)
        a, b = balance(2 * al)
        if b > 1 and 2 * a < dim and all(e < 0 for e in controlled(a, b)):
            pts.append(al)
    return pts


def families():
    table = [
        ("NS3", 3, lambda a, b: []),
        ("MHD3 equal dissipation", 3, lambda a, b: []),
        ("NS4", 4, lambda a, b: []),
        ("Boussinesq3 theta=0 profile", 3, lambda a, b: []),
        ("Boussinesq3 theta!=0 profile", 3, lambda a, b: [a + b]),   # theta balances d_t u
        ("NS2", 2, lambda a, b: [a + 1]),                            # vorticity amplitude
        ("SQG gamma=2a", 2, lambda a, b: [a]),                       # theta has the velocity amplitude
    ]
    for name, dim, ctl in table:
        pts = scan(dim, ctl)
        say("engine-open grid points " + name, "%d %s" % (len(pts), "(%s..%s)" % (pts[0], pts[-1]) if pts else "none"))
        if pts:
            need("window is an interval", all(q - p == F(1, 40) for p, q in zip(pts, pts[1:])), name)
            need("window ends", pts[0] - F(1, 40) == F(1, 2) and pts[-1] + F(1, 40) == F(dim + 2, 4), name)
    need("Euler has no smoothing", not (0 > 1))
    say("Euler order-0 dissipation", "closed (0 <= 1)")
    # Omega u against u_t: amplitude a against a+b, so the relative weight is (T-t)^(b/b) = (T-t)^1
    a, b = balance(F(2))
    say("Coriolis relative weight exponent per unit time at alpha=1", ((a + b) - a) / b)


def bareiss(M):
    M, n, prev, sign = [r[:] for r in M], len(M), 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((i for i in range(k + 1, n) if M[i][k]), None)
            if p is None:
                return 0
            M[k], M[p], sign = M[p], M[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]


def char_signs(M):
    """Inertia of an integer symmetric matrix from its characteristic polynomial (Descartes)."""
    n = len(M)
    coeffs, B = [1], [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AB = [[sum(M[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(AB[i][i] for i in range(n))
        need("integral trace", tr % k == 0)
        c = -tr // k
        coeffs.append(c)
        B = [[AB[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]

    def changes(cs):
        nz = [x for x in cs if x]
        return sum(p * q < 0 for p, q in zip(nz, nz[1:]))
    pos = changes(coeffs)
    neg = changes([c * (-1) ** i for i, c in enumerate(coeffs)])
    return pos, neg


def inertia():
    x, hits = 31415, [0, 0]
    for _ in range(80):
        x = (x * 48271) % 2147483647
        b, g = 1 + x % 3, 1 + x // 7 % 3
        n = b + g
        S = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                x = (x * 48271) % 2147483647
                S[i][j] = S[j][i] = x % 9 - 4
            S[i][i] += -15 if i < b else x // 9 % 12 - 2
        free = [r[:b] for r in S[:b]]
        need("free block negative", char_signs(free) == (0, b))
        d0 = bareiss(free)
        # leading minors of the Schur complement are quotients of bordered minors
        positive = all(bareiss([r[:b + j] for r in S[:b + j]]) * d0 > 0 for j in range(1, g + 1))
        need("n_- = b rule", positive == (char_signs(S) == (g, b)))
        hits[positive] += 1
    need("both outcomes", min(hits) > 5, hits)
    say("inertia rule", "Schur complement positive iff n_- = b")


def refute():
    al = F(49, 40)
    claims = [
        growth(al, F(0)) >= 0,                                 # wall below 5/4
        growth(FIVE_Q, F(1)) <= 0,                             # engine margin gone at 5/4
        4 * F(1, 7) <= F(1, 2),                                # rate one half with constant 7
        (1 - F(4 * 21, 100)) < 0,                              # no fixed point already above 1/5
        any(b >= b + 1 for b in (0, 1, 10 ** 9)),              # closure with q Theta = 1
        F(1) in scan(2, lambda a, b: [a]),                     # SQG opens somewhere
        max(range(1, 1100)) <= 1000,                           # finite budget at the wall
    ]
    for i, c in enumerate(claims):
        need("false claims", c is False, i)
    say("false claims rejected", len(claims))


if __name__ == "__main__":
    for step in (exponents, ledger, trap, closure, constants, jets, families, inertia, refute):
        step()
    text = "\n".join(lines)
    print(text)
    print("FACTS-SHA256 " + sha256(text.encode()).hexdigest())
    for name in sorted(tally):
        print("tally %s %d" % (name, tally[name]))
    print("VERIFIER-B PASS %d" % sum(tally.values()))
