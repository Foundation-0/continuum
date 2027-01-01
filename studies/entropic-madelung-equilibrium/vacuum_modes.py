"""Modes of the vacuum wall actions about flat space, for any wave (sympy, about 1 s).

Independent cross-check of section 1.5 of the report in PR #103, and of gravity PR #41. It shares no code
with that script and uses a different method: the full quadratic action in momentum
space, with no wave ansatz and no use of the Gauss-Bonnet identity.

The gauge h_{0 mu} = 0 leaves six components. The determinant of their 6x6 Hessian
vanishes exactly at the modes, and the order of each zero counts polarisations.
P = w^2 - q^2 is the squared mass of a mode.

    python3 -I -B vacuum_modes.py
"""
import itertools
import sys

import sympy as sp

w, q, beta, P = sp.symbols("w q beta P")
ETA = [-1, 1, 1, 1]
K = [-w, 0, 0, q]  # wave covector, lower index
N = range(4)

HS = sp.symbols("h11 h12 h13 h22 h23 h33")
H = sp.zeros(4)
for (i, j), s in zip([(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)], HS):
    H[i, j] = H[j, i] = s


def riemann(a, b, c, d):
    """Linearised R_{abcd}, with each pair of derivatives replaced by -K K."""
    return -(K[b] * K[c] * H[a, d] + K[a] * K[d] * H[b, c]
             - K[a] * K[c] * H[b, d] - K[b] * K[d] * H[a, c]) / 2


RIEM = {i: sp.expand(riemann(*i)) for i in itertools.product(N, repeat=4)}
RIC = sp.Matrix(4, 4, lambda b, d: sp.expand(sum(ETA[a] * RIEM[a, b, a, d] for a in N)))
R = sp.expand(sum(ETA[a] * RIC[a, a] for a in N))

# sqrt(-g) R to second order is -h^{ab} G_{ab}/2 up to a divergence.
EH = sp.expand(-sum(ETA[a] * ETA[b] * H[a, b] * (RIC[a, b] - (ETA[a] * R / 2 if a == b else 0))
                    for a in N for b in N) / 2)
RIC2 = sp.expand(sum(ETA[a] * ETA[b] * RIC[a, b]**2 for a in N for b in N))
RIEM2 = sp.expand(sum(ETA[a] * ETA[b] * ETA[c] * ETA[d] * v**2 for (a, b, c, d), v in RIEM.items()))


def modes(action):
    """Non-zero squared masses with their number of polarisations."""
    det = sp.hessian(sp.expand(action), HS).det(method="berkowitz").subs(q, sp.sqrt(w**2 - P))
    return {root: k for root, k in sp.roots(sp.Poly(sp.expand(det / w**8), P)).items() if root != 0}


x, y, u = sp.symbols("x y u", positive=True)  # weights of the scalar, Ricci and two-form blocks

# -Tr ln(1 - beta Q) = beta Tr Q + beta^2 Tr Q^2 / 2 + ...
CASES = [
    ("general relativity (control: no extra mode)", EH, {}),
    ("4x4 wall, Q = Ric", EH + beta * RIC2 / 2, {-2 / beta: 5, 1 / beta: 1}),
    # 2-form block V -> R_{mn}^{rs} V_{rs}, all r and s: trace R, square Riem^2.
    ("three blocks, full double sum", 3 * EH + beta * (R**2 + RIC2 + RIEM2) / 2,
     {-sp.Rational(6, 5) / beta: 5, sp.Rational(3, 5) / beta: 1}),
    # The same block summed over r < s only: trace R/2, square Riem^2/4.
    ("three blocks, sum over pairs (different masses)",
     sp.Rational(5, 2) * EH + beta * (R**2 + RIC2 + RIEM2 / 4) / 2,
     {-sp.Rational(5, 2) / beta: 5, sp.Rational(10, 17) / beta: 1}),
    # General weights, as in gravity PR #41.
    ("three blocks with weights x, y, u", (x + y + u) * EH + beta * (x * R**2 + y * RIC2 + u * RIEM2) / 2,
     {-2 * (x + y + u) / (beta * (y + 4 * u)): 5, (x + y + u) / (beta * (3 * x + y + u)): 1}),
]


def main():
    good = True
    for name, action, expected in CASES:
        found = modes(action)
        same = (len(found) == len(expected)
                and all(any(sp.simplify(m - e) == 0 and k == n for e, n in expected.items())
                        for m, k in found.items()))
        good &= same
        shown = ", ".join(f"m^2 = {m} (x{k})" for m, k in sorted(found.items(), key=lambda t: -t[1]))
        print(f"{'PASS' if same else 'FAIL'}  {name}: {shown or 'none'}")
    gb = sp.expand(RIEM2 - 4 * RIC2 + R**2) == 0
    print(f"{'PASS' if gb else 'FAIL'}  Riem^2 = 4 Ric^2 - R^2 at this order (derived here, not assumed)")
    return 0 if good and gb else 1


if __name__ == "__main__":
    sys.exit(main())
