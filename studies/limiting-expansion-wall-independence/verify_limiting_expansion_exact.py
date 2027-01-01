"""Exact replay for the limiting-expansion wall-independence study.

Standard library only.  Every test is an identity or an inequality between
rational numbers; no floating-point value enters a verdict.

Part A works in the ring of Laurent polynomials over Q in the symbols

    r, a, s, Q, E, E1, E2

where E, E1, E2 stand for E(phi), E'(phi), E''(phi) of an ARBITRARY wall.
The time derivative along the reduced system (Sigma) of REPORT.md section 1
is implemented as a derivation of that ring, so the identities below hold for
every twice differentiable wall at once.

Part B replays the closed-form members (zero wall, Nariai, static tubes,
Reissner-Nordstrom anchor) and the hypothesis class on rational grids.

Part C runs planted-error controls: each mutated system must break at least
one named identity.
"""
import argparse
from fractions import Fraction as F
import json

GENS = ('r', 'a', 's', 'Q', 'E', 'E1', 'E2')
IDX = {g: i for i, g in enumerate(GENS)}
ZERO_EXP = (0,) * len(GENS)


class L:
    """Laurent polynomial with Fraction coefficients."""
    __slots__ = ('t',)

    def __init__(self, terms=None):
        self.t = {e: c for e, c in (terms or {}).items() if c != 0}

    @staticmethod
    def const(c):
        return L({ZERO_EXP: F(c)})

    @staticmethod
    def gen(name, power=1):
        e = [0] * len(GENS)
        e[IDX[name]] = power
        return L({tuple(e): F(1)})

    def _coerce(self, other):
        return other if isinstance(other, L) else L.const(other)

    def __add__(self, other):
        other = self._coerce(other)
        out = dict(self.t)
        for e, c in other.t.items():
            out[e] = out.get(e, 0) + c
        return L(out)

    __radd__ = __add__

    def __neg__(self):
        return L({e: -c for e, c in self.t.items()})

    def __sub__(self, other):
        return self + (-self._coerce(other))

    def __rsub__(self, other):
        return self._coerce(other) - self

    def __mul__(self, other):
        other = self._coerce(other)
        out = {}
        for e1, c1 in self.t.items():
            for e2, c2 in other.t.items():
                e = tuple(x + y for x, y in zip(e1, e2))
                out[e] = out.get(e, 0) + c1 * c2
        return L(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            raise ValueError('negative powers only on generators')
        out = L.const(1)
        for _ in range(n):
            out = out * self
        return out

    def is_zero(self):
        return not self.t

    def subs(self, name, repl):
        """Replace a generator that occurs with non-negative exponents."""
        i = IDX[name]
        out = L()
        for e, c in self.t.items():
            if e[i] < 0:
                raise ValueError('cannot substitute into a negative power')
            base = list(e)
            base[i] = 0
            out = out + L({tuple(base): c}) * repl ** e[i]
        return out

    def evaluate(self, values):
        total = F(0)
        for e, c in self.t.items():
            term = c
            for g, p in zip(GENS, e):
                if p:
                    term *= F(values[g]) ** p
            total += term
        return total


r, a, s, Q, E, E1, E2 = (L.gen(g) for g in GENS)
ri = L.gen('r', -1)
ai = L.gen('a', -1)

# Coefficients of the reduced system (Sigma).  Mutations change one entry.
BASE = {
    'curv': F(1),      # 1/r^2 term of the shear equation
    'charge': F(2),    # 2Q^2/r^4 term of the shear equation
    'shear3': F(1, 3),  # overall 1/3 of the shear source
    'ks': F(-1),       # -K s
    'phi_s': F(3),     # 3 s^2 in the clock equation
    'phi_r': F(1),     # 1/r^2 in the clock equation
    'phi_E': F(1),     # E in the clock equation
    'Hr_s': F(-1),     # rdot/r = K/3 - s
    'Ha_s': F(2),      # adot/a = K/3 + 2s
    'k_of_E1': F(-3, 4),  # K = -(3/4) E'
}


def system(cfg):
    k = cfg['k_of_E1'] * E1
    kp = cfg['k_of_E1'] * E2
    phidot = cfg['phi_r'] * ri ** 2 + cfg['phi_s'] * s ** 2 + cfg['phi_E'] * E
    Hr = k * F(1, 3) + cfg['Hr_s'] * s
    Ha = k * F(1, 3) + cfg['Ha_s'] * s
    sdot = cfg['ks'] * k * s + cfg['shear3'] * (cfg['curv'] * ri ** 2
                                                - cfg['charge'] * Q ** 2 * ri ** 4)
    dgen = {'r': r * Hr, 'a': a * Ha, 's': sdot, 'Q': L.const(0),
            'E': E1 * phidot, 'E1': E2 * phidot}

    def D(p):
        out = L()
        for e, c in p.t.items():
            for g, power in zip(GENS, e):
                if not power:
                    continue
                if g == 'E2':
                    raise ValueError('third wall derivative requested')
                lowered = list(e)
                lowered[IDX[g]] -= 1
                out = out + L({tuple(lowered): c * power}) * dgen[g]
        return out

    return {'k': k, 'kp': kp, 'phidot': phidot, 'Hr': Hr, 'Ha': Ha, 'D': D}


CONSTRAINT = 6 * s ** 2 - 2 * ri ** 2 + 2 * Q ** 2 * ri ** 4 - E
E_ONSHELL = 6 * s ** 2 - 2 * ri ** 2 + 2 * Q ** 2 * ri ** 4


def onshell(p):
    return p.subs('E', E_ONSHELL)


def identities(cfg):
    """Named identities of REPORT.md sections 1 and 5; each maps to True/False."""
    S = system(cfg)
    k, kp, phidot, Hr, Ha, D = (S[x] for x in ('k', 'kp', 'phidot', 'Hr', 'Ha', 'D'))
    out = {}
    # (1.2) constraint propagation, off shell, for every wall.
    out['constraint_propagation'] = (D(CONSTRAINT) + F(4, 3) * k * CONSTRAINT).is_zero()
    # (1.3) shear flux, off shell, for every wall.
    out['shear_flux'] = (D(s * a * r ** 2)
                         - a * F(1, 3) * (1 - 2 * Q ** 2 * ri ** 2)).is_zero()
    # volume law and a/r law.
    out['volume_law'] = (D(a * r ** 2) - k * a * r ** 2).is_zero()
    out['a_over_r_law'] = (D(a * ri) - 3 * s * a * ri).is_zero()
    # Kantowski-Sachs Einstein tensor, mixed components (checked against an
    # independent tensor computation, see REPORT.md section 8).
    rdd = D(Hr) + Hr ** 2          # rddot / r
    add = D(Ha) + Ha ** 2          # addot / a
    Gtt = -(ri ** 2 + Hr ** 2 + 2 * Ha * Hr)
    Gzz = -(2 * rdd + Hr ** 2 + ri ** 2)
    Gthth = -(add + rdd + Ha * Hr)
    rho_em = Q ** 2 * ri ** 4
    rho_c = k ** 2 * F(1, 3) - E * F(1, 2)
    # (1.4) energy constraint is the tt equation with clock density rho_c.
    out['tt_equation'] = onshell(Gtt + rho_em + rho_c).is_zero()
    # (1.5) the clock adds no anisotropic stress: G^th_th - G^z_z = 2Q^2/r^4 off shell.
    out['isotropic_clock_stress'] = (Gthth - Gzz - 2 * rho_em).is_zero()
    p_c = Gzz + rho_em
    budget = -F(2, 3) * phidot * (1 + kp)
    # (1.6) rho_c + p_c = -(2/3) phidot (1 + K').
    out['null_budget'] = onshell(rho_c + p_c - budget).is_zero()
    # (1.7) Ric(k,k) a^2/p^2 = -2 rddot/r + 2 Ha Hr equals the same budget.
    out['ricci_null_null'] = onshell(-2 * rdd + 2 * Ha * Hr - budget).is_zero()
    # (1.8) clock fluid conservation.
    out['clock_conservation'] = onshell(D(rho_c) + k * (rho_c + p_c)).is_zero()
    # GR anchor: E = (2/3) phi^2 has K' = -1, so the budget vanishes identically.
    out['gr_budget_vanishes'] = budget.subs('E2', L.const(F(4, 3))).is_zero()
    return out


def rational_grid(values):
    for x in values:
        yield F(x)


class Tally:
    """Conjunction of exact comparisons that also counts them."""

    def __init__(self):
        self.ok = True
        self.n = 0

    def __call__(self, verdict):
        self.ok = self.ok and bool(verdict)
        self.n += 1


def closed_forms():
    """Exact members and hypothesis checks on rational points."""
    checks = {}
    count = 0

    # --- Zero wall, charged, bounce at tau = 0:  r^2 = Q^2 + tau^2/3, a = V/r^2.
    ck = Tally()
    for q in (F(1, 5), F(1, 2), F(9, 10), F(3)):
        for V in (F(1), F(7, 3)):
            for n in range(-20, 21):
                tau = F(n, 4)
                r2 = q * q + tau * tau / 3
                u = 1 / r2
                s_ = -tau * u / 3
                a_ = V * u
                # derivatives of the closed forms in tau
                dr2 = 2 * tau / 3
                du = -dr2 * u * u
                ds = -u / 3 - tau * du / 3
                da = V * du
                ck(6 * s_ ** 2 - 2 * u + 2 * q * q * u * u == 0)      # constraint, E = 0
                ck(dr2 == 2 * r2 * (-s_))                              # rdot = -r s, K = 0
                ck(da == 2 * s_ * a_)                                  # adot = 2 s a
                ck(ds == (u - 2 * q * q * u * u) / 3)                  # shear equation
                phidot = u + 3 * s_ ** 2
                ck(phidot == (2 * r2 - q * q) * u * u)                 # clock rate
                ck(r2 >= q * q)                                        # floor r_min = |Q|
                ck(a_ * r2 == V)                                       # volume constant
                # Ric(k,k)/p^2 = -(2/3) phidot / a^2 = -(2/(3V^2)) (2r^2 - Q^2)
                ck(-F(2, 3) * phidot / a_ ** 2 == -F(2, 3) * (2 * r2 - q * q) / V ** 2)
                # clock antiderivative (sqrt3/|Q|)(3 theta/2 - sin(2 theta)/4) with
                # tan(theta) = tau/(sqrt3 |Q|), cos^2(theta) = Q^2/r^2: its slope is
                # (2 - cos^2)(cos^2)/Q^2 and must equal the clock rate.
                cos2 = q * q / r2
                ck((2 - cos2) * cos2 / (q * q) == phidot)
                # sectional curvatures stay bounded: 0 <= W = (1 + rdot^2)/r^2 <= 2/Q^2
                rdot2 = tau * tau / (9 * r2)
                W = (1 + rdot2) * u
                ck(0 < W <= 2 / (q * q))
                # the other sectional curvatures, with D = 3Q^2 + tau^2
                Dd = 3 * q * q + tau * tau
                Hr_, Ha_ = -s_, 2 * s_
                rdd_over_r = -ds + Hr_ ** 2          # d(Hr)/dtau + Hr^2
                add_over_a = 2 * ds + Ha_ ** 2
                ck(rdd_over_r == 3 * q * q / Dd ** 2)
                ck(add_over_a == 6 * (tau * tau - q * q) / Dd ** 2)
                ck(Ha_ * Hr_ == -2 * tau * tau / Dd ** 2)
                ck(W == (9 * q * q + 4 * tau * tau) / Dd ** 2)
                ck(max(abs(rdd_over_r), abs(add_over_a), abs(Ha_ * Hr_)) <= 2 / (q * q))
    checks['zero_wall_charged'] = ck.ok
    count += ck.n

    # --- Zero wall, neutral: r = r0 - t/sqrt3, so rdot^2 = 1/3, s^2 = 1/(3 r^2), a = V/r^2.
    ck = Tally()
    for n in range(1, 40):
        rr = F(n, 7)
        s2 = 1 / (3 * rr * rr)
        ck(6 * s2 - 2 / rr ** 2 == 0)
        rdot2 = rr * rr * s2                       # rdot = -r s
        ck(rdot2 == F(1, 3))
        # G^t_t = -(1/r^2 + Hr^2 + 2 Ha Hr) with Hr = -s, Ha = 2s  ->  0
        ck(1 / rr ** 2 + s2 - 4 * s2 == 0)
        # Kretschmann >= 4 W^2 with W = (1 + rdot^2)/r^2
        ck(4 * ((1 + rdot2) / rr ** 2) ** 2 == F(64, 9) / rr ** 4)
    checks['zero_wall_neutral'] = ck.ok
    count += ck.n

    # --- Nariai: wall E = (2/3) phi^2 - 2 Lam (negative near phi = 0), r^2 = 1/Lam,
    #     K = sqrt(Lam) tanh, s = K/3.  With x = K^2:  Kdot = Lam - K^2.
    ck = Tally()
    for lam in (F(1, 3), F(2), F(5)):
        for n in range(0, 25):
            x = lam * F(n, 25)                    # K^2 in [0, Lam)
            r2 = 1 / lam
            s2 = x / 9
            Ewall = F(2, 3) * x - 2 * lam         # k = -phi, so (2/3)phi^2 = (2/3)K^2
            ck(6 * s2 - 2 / r2 - Ewall == 0)     # constraint
            # shear equation times K:  K sdot = K(-K s + 1/(3 r^2)), sdot = Kdot/3
            kdot = lam - x
            ck(kdot / 3 == -x / 3 + 1 / (3 * r2))
            ck(Ewall < 0)                        # the hypothesis E >= 0 fails
    checks['nariai_counterexample'] = ck.ok
    count += ck.n

    # --- Static tube criterion (REPORT 3.3): at a clock value with K = kk and
    #     E = -(4/3) kk^2 the state r = 1/|kk|, s = kk/3 is at rest, and the
    #     criterion is also necessary for a rest point with Q = 0.
    ck = Tally()
    for n in range(-12, 13):
        if n == 0:
            continue
        kk = F(n, 5)
        r2 = 1 / (kk * kk)
        s_ = kk / 3
        Ewall = -F(4, 3) * kk * kk
        ck(kk / 3 - s_ == 0)                                  # rdot = 0
        ck(-kk * s_ + (1 / r2) / 3 == 0)                      # sdot = 0
        ck(6 * s_ ** 2 - 2 / r2 - Ewall == 0)                 # constraint
        ck(1 / r2 + 3 * s_ ** 2 + Ewall == 0)                 # clock at rest
        ck(kk / 3 + 2 * s_ == kk)                             # a = exp(kk t)
        ck(Ewall < 0)
        for m in range(-6, 7):
            other = Ewall + F(m, 7)
            # with rdot = sdot = 0 forced, the constraint fails unless E = -(4/3)kk^2
            ck((6 * s_ ** 2 - 2 / r2 - other == 0) == (m == 0))
    checks['static_tube_criterion'] = ck.ok
    count += ck.n

    # --- Reissner-Nordstrom anchor (GR wall): with f = 1 - 2M/r + Q^2/r^2 < 0,
    #     Hr^2 = -f/r^2 and Ha Hr = -f'/(2r).
    ck = Tally()
    for M in (F(1), F(3, 2)):
        for q in (F(1, 2), F(9, 10)):
            disc2 = 9 * M * M - 8 * q * q
            for n in range(1, 30):
                rr = F(n, 10)
                f = 1 - 2 * M / rr + q * q / rr ** 2
                fp = 2 * M / rr ** 2 - 2 * q * q / rr ** 3
                if f >= 0:
                    continue
                lhs = 1 / rr ** 2 + (-f / rr ** 2) + 2 * (-fp / (2 * rr))
                ck(lhs == q * q / rr ** 4)       # tt equation, electrovac
                # K = 0 exactly where r f' + 4 f = 0, i.e. 2r^2 - 3Mr + Q^2 = 0
                ck(rr * fp + 4 * f == 2 * (2 * rr * rr - 3 * M * rr + q * q) / rr ** 2)
            ck(disc2 > 0)
    checks['reissner_nordstrom_anchor'] = ck.ok
    count += ck.n

    # --- Hypothesis class W(E_c): (3/8) E'^2 <= E <= E_c.
    ck = Tally()
    for Ec in (F(3), F(30), F(300)):
        # sin^2 wall in the variable c = cos(2 w phi), w^2 = 2/(3 E_c):
        #   E = E_c (1 - c)/2,  E'^2 = E_c^2 w^2 (1 - c^2).
        for n in range(-40, 41):
            c = F(n, 40)
            Ev = Ec * (1 - c) / 2
            E1sq = Ec * Ec * F(2, 3) / Ec * (1 - c * c)
            ck(F(3, 8) * E1sq == Ev * (1 - Ev / Ec))
            ck(0 <= F(3, 8) * E1sq <= Ev <= Ec)
        # tanh^2 wall in T = tanh(phi/phi_s), phi_s^2 = 3 E_c/2:
        #   E = E_c T^2,  E'^2 = 4 E_c^2 T^2 (1 - T^2)^2 / phi_s^2.
        for n in range(-39, 40):
            T = F(n, 40)
            Ev = Ec * T * T
            E1sq = 4 * Ec * Ec * T * T * (1 - T * T) ** 2 / (F(3, 2) * Ec)
            ck(F(3, 8) * E1sq == Ev * (1 - T * T) ** 2)
            ck(0 <= F(3, 8) * E1sq <= Ev <= Ec)
        # rational wall E = (2/3)phi^2/(1+u), u = (2/3)phi^2/E_c.
        for n in range(-60, 61):
            ph = F(n, 3)
            uu = F(2, 3) * ph * ph / Ec
            Ev = F(2, 3) * ph * ph / (1 + uu)
            E1v = F(4, 3) * ph / (1 + uu) ** 2
            ck(F(3, 8) * E1v ** 2 * (1 + uu) ** 3 == Ev)
            ck(0 <= F(3, 8) * E1v ** 2 <= Ev < Ec)
        # mixed wall (non-sine control proposed in review of #102), in u = sin^2(w phi):
        #   E = E_c (7u + u^2)/8,  w^2 = 16/(21 E_c),  u'^2 = 4 w^2 u (1 - u),
        #   u'' = 2 w^2 (1 - 2u).
        w2 = F(16, 21) / Ec
        for n in range(0, 41):
            u = F(n, 40)
            Ev = Ec * (7 * u + u * u) / 8
            E1sq = (Ec * (7 + 2 * u) / 8) ** 2 * 4 * w2 * u * (1 - u)
            E2v = Ec / 8 * ((7 + 2 * u) * 2 * w2 * (1 - 2 * u) + 2 * 4 * w2 * u * (1 - u))
            ck(0 <= F(3, 8) * E1sq <= Ev <= Ec)
            ck(E2v <= F(4, 3))
            ck(1 - F(3, 4) * E2v == F(8, 7) * (u + u * u))        # 1 + K'
            ck(F(9, 16) * E1sq <= F(3, 2) * Ec)                   # K^2 <= K_m^2
        u = F(1, 2)
        peak = F(9, 16) * (Ec * (7 + 2 * u) / 8) ** 2 * 4 * w2 * u * (1 - u)
        ck(peak == F(3, 7) * Ec)
        ck(peak > F(3, 8) * Ec)                                   # value at u = 1/2 exceeds the sine wall's peak
    # Sufficient condition (Lemma 1.1): for E >= 0 and E'' <= 4/3 the Taylor upper
    # bound at the point phi - (3/4)E' reads 0 <= E - (3/4)E'^2 + (2/3)(9/16)E'^2.
    for i in range(-10, 11):
        e1 = F(i, 3)
        d = -F(3, 4) * e1
        for j in range(0, 12):
            e0 = F(j, 5)
            ck(e0 + e1 * d + F(2, 3) * d * d == e0 - F(3, 8) * e1 * e1)
    checks['wall_class_membership'] = ck.ok
    count += ck.n

    # --- Legendre form of the sin^2 wall on the branch |w phi| <= pi/4, with
    #     theta = w phi, K = -K_m sin 2theta, K_m = (3/4) E_c w:
    #     (P + (2/3)K^2)/2 = (2/3) K phi + E/2 + K^2/3 and
    #     f_* = K^2/3 + (E_c/4)(1 - cos 2theta - 2 theta sin 2theta).
    #     The two agree iff the coefficients of theta*sin(2theta) agree and
    #     E/2 = (E_c/4)(1 - cos 2theta).
    ck = Tally()
    for Ec in (F(3), F(30), F(300)):
        w2 = F(2, 3) / Ec
        # coefficient of theta sin(2 theta):  (2/3)(-K_m)/w  versus  -(E_c/4) 2
        ck(F(2, 3) * (-F(3, 4) * Ec) == -Ec / 2)          # K_m / w = (3/4) E_c
        ck((F(3, 4) * Ec) ** 2 * w2 == F(3, 8) * Ec)      # K_m^2 = 3 E_c/8
        for n in range(-40, 41):
            c = F(n, 40)
            ck((Ec * (1 - c) / 2) / 2 == Ec / 4 * (1 - c))
    checks['legendre_form'] = ck.ok
    count += ck.n

    # --- Floor and the matter criterion.
    ck = Tally()
    for Ec in (F(0), F(3), F(30)):
        for q in (F(1, 5), F(9, 10)):
            # E_c r^4 + 2 r^2 - 2 Q^2 >= 0 is the floor; the boundary value
            # x = r_min^2 solves E_c x^2 + 2x - 2Q^2 = 0.  Replay monotonicity:
            for n in range(1, 60):
                x = F(n, 20) * q * q
                val = Ec * x * x + 2 * x - 2 * q * q
                # for x >= Q^2 the floor inequality always holds
                if x >= q * q:
                    ck(val >= 0)
                # zero wall: boundary exactly at x = Q^2
                if Ec == 0:
                    ck((val >= 0) == (x >= q * q))
    # negative semidefiniteness used in Lemma 4.2 (alpha = kappa/3): -alpha x^2 + x sig - 3 sig^2 <= 0
    # for alpha >= 1/12, with equality only at the origin when alpha > 1/12.
    for alpha in (F(1, 12), F(1, 4), F(1, 3)):
        ck(1 - 12 * alpha <= 0)
        for i in range(-12, 13):
            for j in range(-12, 13):
                x, sig = F(i, 4), F(j, 4)
                ck(-alpha * x * x + x * sig - 3 * sig * sig <= 0)
    # lower bound s^2 >= 1/(4 r^2) for r >= 2|Q| (Remark 4.5):
    for n in range(0, 80):
        q = F(1)
        rr = 2 * q + F(n, 8)
        ck((rr * rr - q * q) / (3 * rr ** 4) >= 1 / (4 * rr * rr))
    checks['floor_and_forms'] = ck.ok
    count += ck.n
    return checks, count


MUTATIONS = [
    ('shear curvature coefficient', {'curv': F(2)}),
    ('shear charge coefficient', {'charge': F(1)}),
    ('shear overall factor', {'shear3': F(1, 2)}),
    ('sign of the K s term', {'ks': F(1)}),
    ('clock shear coefficient', {'phi_s': F(2)}),
    ('clock curvature coefficient', {'phi_r': F(2)}),
    ('clock energy coefficient', {'phi_E': F(1, 2)}),
    ('radial rate shear sign', {'Hr_s': F(1)}),
    ('axial rate shear coefficient', {'Ha_s': F(1)}),
    ('wall to expansion factor', {'k_of_E1': F(-1)}),
    ('wall to expansion sign', {'k_of_E1': F(3, 4)}),
    ('clock without curvature', {'phi_r': F(0)}),
]


def run(with_mutations):
    base = identities(BASE)
    if not all(base.values()):
        raise SystemExit('identity failed: ' + ', '.join(k for k, v in base.items() if not v))
    closed, count = closed_forms()
    if not all(closed.values()):
        raise SystemExit('closed form failed: ' + ', '.join(k for k, v in closed.items() if not v))
    record = {
        'closed_form_checks': count,
        'closed_form_groups': len(closed),
        'jet_identities': len(base),
        'status': 'pass',
    }
    if with_mutations:
        rejected = 0
        for label, change in MUTATIONS:
            cfg = dict(BASE)
            cfg.update(change)
            broken = [k for k, v in identities(cfg).items() if not v]
            if not broken:
                raise SystemExit('mutation survived: ' + label)
            rejected += 1
        record['mutations_rejected'] = rejected
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--mutations', action='store_true')
    args = parser.parse_args()
    print(json.dumps(run(args.mutations), sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()
