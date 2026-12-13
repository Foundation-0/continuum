"""Exact Krawczyk images for polynomial systems on closed cubes."""
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from pt import Interval, check, det, hermite, interval


def partial(p, j):
    """Differentiate a polynomial indexed by exponent tuples."""
    return {e[:j] + (e[j] - 1,) + e[j+1:]: e[j] * a
            for e, a in p.items() if e[j]}


def evaluate(p, x):
    total = 0
    for exponents, a in p.items():
        term = a
        for t, k in zip(x, exponents, strict=True):
            if k == 2 and isinstance(t, Interval):
                term *= t.square()
            else:
                for _ in range(k):
                    term *= t
        total += term
    return total


def jacobian(system, x):
    return [[evaluate(partial(p, j), x) for j in range(len(x))] for p in system]


def inverse(matrix):
    """Gauss-Jordan elimination. A singular midpoint is a refusal."""
    n = len(matrix)
    rows = [[Q(v) for v in row] + [Q(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for k in range(n):
        pivot = next((i for i in range(k, n) if rows[i][k]), None)
        if pivot is None:
            raise ArithmeticError("singular midpoint Jacobian")
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [v / rows[k][k] for v in rows[k]]
        for i in range(n):
            if i != k:
                rows[i] = [v - rows[i][k] * w for v, w in zip(rows[i], rows[k])]
    return [row[n:] for row in rows]


def krawczyk(system, centre, r):
    """Enclose c - Y F(c) + (I - Y J(X))(X - c) and its derivative norm."""
    check(all(type(v) in (int, Q) for v in (*centre, r)), "inexact cube")
    check(len(system) == len(centre) > 0 and r > 0, "invalid cube")
    for p in system:
        for powers, a in p.items():
            check(type(a) in (int, Q) and len(powers) == len(centre)
                  and all(type(k) is int and k >= 0 for k in powers), "invalid monomial")
    c = tuple(map(Q, centre))
    y = inverse(jacobian(system, c))
    f = [evaluate(p, c) for p in system]
    j_box = jacobian(system, [Interval(x-r, x+r) for x in c])
    norm, image = Q(0), []
    inside = True
    for i, row in enumerate(y):
        newton = c[i] - sum(a * b for a, b in zip(row, f))
        width = Q(0)
        for j, col in enumerate(zip(*j_box)):
            entry = interval(int(i == j)) + sum(-a * b for a, b in zip(row, col))
            width += max(abs(entry.lo), abs(entry.hi))
        norm = max(norm, width)
        lo, hi = newton - r * width, newton + r * width
        image.extend((lo, hi))
        inside &= c[i] - r < lo and hi < c[i] + r
    return inside and norm < 1, norm, image


P2 = {(2, 0): 1, (0, 2): 1, (0, 0): -1}
P3 = {(3, 0, 0): 1, (1, 1, 0): -2, (0, 0, 1): -1}
CLOCK = ({(1, 0): 96, (2, 0): -1, (0, 1): -31},
         {(0, 1): 96, (0, 2): -1, (1, 0): -31})
EP2 = (P2, partial(P2, 0))
EP3 = (P3, partial(P3, 0), partial(partial(P3, 0), 0))
C2 = (Q(1, 64), Q(65, 64))
C3 = (Q(1, 64),) * 3
CENTRES = ((0, 0), (65, 65), (Q(430, 8), Q(586, 8)), (Q(586, 8), Q(430, 8)))
CASES = [(EP2, C2, Q(1, 16)), (EP3, C3, Q(1, 16)),
         *((CLOCK, c, Q(1, 8)) for c in CENTRES),
         (EP2, C2, Q(1)), (EP3, C3, Q(1)), (({(2,): 1},), C2[:1], Q(1, 16))]


def crosscheck():
    return [krawczyk(*case) for case in CASES]


def exceptional_points():
    # In the basis (1,i), (i,1) the EP2 dimer has real off-diagonals
    # 1-g and 1+g. At g=1, e1 -> 2e2 -> 0. EP3 has e3 -> e2 -> e1 -> 0.
    obstruction = []
    for system, root, h, v, expected in (
        (EP2, (0, 1), [[0, 0], [2, 0]], [1, 0], -4),
        (EP3, (0, 0, 0), [[0, 1, 0], [0, 0, 1], [0, 0, 0]], [0, 0, 1], -12),
    ):
        d = len(root)
        chain = []
        for _ in range(d):
            chain.append(v)
            v = [sum(x*y for x, y in zip(row, v)) for row in h]
        check(det(chain) != 0 and not any(v), "incomplete Jordan chain")
        check(all(evaluate(p, root) == 0 for p in system), "wrong EP")
        check(det(jacobian(system, root)) == expected, "unfolding not transverse")

        # The scalar derivative vanishes at the EP. Every preconditioner
        # therefore leaves 1 in the interval derivative of the fixed-point map.
        scalar = ({(d,): 1},)
        try:
            krawczyk(scalar, (0,), Q(1, 16))
        except ArithmeticError:
            pass
        else:
            raise ValueError("singular midpoint accepted")
        ok, norm, _ = krawczyk(scalar, C2[:1], Q(1, 16))
        check(not ok and norm == {2: 4, 3: 24}[d], "false scalar contraction")
        obstruction.append(str(norm))

    # Eliminating lambda at EP2 gives an alternative simple root in g.
    # At the cusp the cubic discriminant itself has zero gradient.
    delta2 = {(0,): 4, (2,): -4}
    delta3 = {(3, 0): 32, (0, 2): -27}
    ok, rate, image = krawczyk((delta2,), C2[1:], Q(1, 16))
    check(ok and image[0] <= 1 <= image[1], "quadratic discriminant isolation")
    check(jacobian((delta3,), (0, 0)) == [[0, 0]], "cusp gradient")

    # EP2 has lambda² = -t(2+t) at gamma=1+t. EP3 has lambda³=b at a=0
    # and lambda(lambda²-2a)=0 at b=0. Test both sides and the cubic cusp.
    sides = []
    for t in (-Q(1, 32), Q(1, 32)):
        radicand = -evaluate(P2, (0, 1+t))
        check(radicand == -t*(2+t) and radicand*t < 0, "square-root branch")
        dimer = hermite([0, -radicand])[-1].lo
        check(dimer == 4*radicand == evaluate(delta2, (1+t,)), "quadratic discriminant")
        check(evaluate(P3, (t, 0, t**3)) == 0, "cube-root branch")
        check(evaluate(P3, (t, t*t/2, 0)) == 0, "symmetric cubic slice")
        symmetric = hermite([0, -2*t, 0])[-1].lo
        transverse = hermite([0, 0, -t])[-1].lo
        check(symmetric == 32*t**3 and transverse == -27*t*t, "cubic discriminant")
        sides.append({"t": str(t), "EP2": str(dimer), "EP3_b_zero": str(symmetric),
                      "EP3_a_zero": str(transverse)})
        for h in (1, 2):
            disc = hermite([0, -2*t*t, -h*t**3])[-1].lo
            check(disc == evaluate(delta3, (t*t, h*t**3)) == (32-27*h*h)*t**6
                  and (disc > 0) == (h == 1), "cusp")
    return {"scalar_norms": obstruction, "augmented_determinants": [-4, -12],
            "EP2_discriminant_image": list(map(str, image)), "EP2_discriminant_norm": str(rate),
            "discriminants": sides}


def beta2(t):
    # Hurst 3/4, L=1024, t=sqrt(n)/32.
    return Q(1024, 31) * t * (1-t)


def clocks():
    path = Path(__file__).resolve().parents[2] / "periodic-table-invariants"
    data = json.loads((path / "periodic_table_certificate.json").read_text(encoding="utf-8"))
    shift = data["modular_flow_and_partition"]["two_clock_record_shift_delta_beta2"]
    check(str(beta2(Q(1, 2)) - beta2(Q(1, 8))) == shift == "144/31", "clock drift")
    radius = Q(1, 8)
    for a, b in combinations(CENTRES, 2):
        check(max(abs(x-y) for x, y in zip(a, b)) > 2*radius, "touching boxes")
    records = []
    for index, centre in enumerate(CENTRES):
        x, y = map(Q, centre)
        if index:
            check(all(radius < t < 96-radius for t in centre), "outside positive domain")
        # New feedback t'=3 beta²(s)/32, s'=3 beta²(t)/32. In x=96t,
        # y=96s, swap the components of 31(Phi-I) for a symmetric Jacobian.
        residual = [31*(9*beta2(x/96)-y), 31*(9*beta2(y/96)-x)]
        check(residual == [evaluate(p, (x, y)) for p in CLOCK], "clock scaling")
        box = [Interval(t-radius, t+radius) for t in (x, y)]
        j = jacobian(CLOCK, box)
        check(j[0][1] == j[1][0] == -31, "asymmetric clock residual")
        determinant = det(j)
        if determinant.hi < 0:
            inertia = [1, 1]
        else:
            check(determinant.lo > 0 and j[0][0].lo * j[0][0].hi > 0, "ambiguous inertia")
            inertia = [2, 0] if j[0][0].lo > 0 else [0, 2]
        # D Phi is off-diagonal. Its square is rho² I throughout these boxes.
        rho2 = j[0][0] * j[1][1] * Q(1, 961)
        check(rho2.lo > 0 and (rho2.hi < 1 or rho2.lo > 1), "ambiguous stability")
        # Off the diagonal, F1-F2=(x-y)(127-x-y) gives x+y=127.
        # Hence x*y=31*127 and (96-2x)(96-2y)=580.
        if index >= 2:
            check(abs(x-y) > 2*radius, "diagonal intersection")
            exact = Q(96**2 - 192*127 + 4*31*127, 961)
        else:
            check(residual == [0, 0], "diagonal fixed point")
            exact = (96-2*x)**2 / 961
        check(rho2.lo <= exact <= rho2.hi, "multiplier outside enclosure")
        stable = rho2.hi < 1
        check(inertia == [[2, 0], [0, 2], [1, 1], [1, 1]][index]
              and stable == (index >= 2), "unexpected clock dynamics")
        records.append({"inertia_positive_negative": inertia,
                        "rho_squared_at_root": str(exact),
                        "rho_squared": [str(rho2.lo), str(rho2.hi)],
                        "dynamics": "attracting" if stable else "repelling"})
    return records


def run():
    results = crosscheck()
    check([ok for ok, _, _ in results] == [True]*6 + [False]*3, "wrong inclusion")
    # Exact Newton step onto the boundary, despite zero derivative norm.
    ok, norm, _ = krawczyk(({(1,): 1, (0,): -1},), (0,), 1)
    check(not ok and norm == 0, "non-strict inclusion accepted")
    names = ["EP2", "EP3", "clock", "clock", "clock", "clock", "wide EP2", "wide EP3", "scalar EP2"]
    records = [{"system": name, "centre": list(map(str, c)), "radius": str(r), "norm": str(norm),
                "image": list(map(str, bounds)), "included": int(ok)}
               for name, (_, c, r), (ok, norm, bounds) in zip(names, CASES, results, strict=True)]
    return {"cases": records, "EP": exceptional_points(), "clocks": clocks()}
