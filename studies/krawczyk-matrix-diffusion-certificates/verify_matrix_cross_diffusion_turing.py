#!/usr/bin/env python3
"""Exact rational dispersion, sharp ratio, and general Hurwitz mode oracle."""
from fractions import Fraction as Q
from itertools import product
from math import comb


checks = 0


def require(condition, message):
    global checks
    if not condition:
        raise ArithmeticError(message)
    checks += 1


def matrix(rows):
    if any(type(x) not in (int, Q) for row in rows for x in row):
        raise TypeError("matrix entries must be exact rational numbers")
    if not rows or any(len(row) != len(rows) for row in rows):
        raise ValueError("expected nonempty square matrix")
    return tuple(tuple(Q(x) for x in row) for row in rows)


def eye(n):
    return matrix([[int(i == j) for j in range(n)] for i in range(n)])


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def pencil(j, d, q):
    return tuple(tuple(x-q*y for x, y in zip(a, b)) for a, b in zip(j, d))


def det2(m):
    (a, b), (c, d) = m
    return a*d-b*c


def dispersion(j, d):
    """(A,B,C) for det(J-qD)=A*q^2-B*q+C."""
    (a, b), (c, e) = j
    (u, v), (w, z) = d
    return det2(d), a*z+e*u-b*w-c*v, det2(j)


def delta(abc, q):
    a, b, c = abc
    return a*q*q-b*q+c


def mode2_class(j, d, q):
    t = trace(j)-q*trace(d)
    determinant = delta(dispersion(j, d), q)
    if t > 0 or determinant < 0:
        return "unstable"
    if t < 0 and determinant > 0:
        return "stable"
    return "marginal"


def band_exists(j, d):
    """Normally elliptic two-channel diffusion and Hurwitz reactions."""
    a, b, c = dispersion(j, d)
    if not (trace(j) < 0 and c > 0 and trace(d) > 0 and a > 0):
        raise ValueError("requires Hurwitz J and positive-stable D")
    return b > 0 and b*b > 4*a*c


def diagonal_ratio(j, d1, d2):
    (a, b), (c, d) = j
    if not (a > 0 and d < 0 and trace(j) < 0 and det2(j) > 0 and d1 > 0 and d2 > 0):
        raise ValueError("ratio theorem hypotheses")
    s = a*d2+d*d1
    return s > 0 and s*s > 4*d1*d2*det2(j)


def ratio_above_surd(j, rho):
    # rho_*=(sqrt(Delta)+sqrt(-bc))^2/a^2. Compare the expanded
    # surd using two signed rational inequalities, without taking roots.
    (a, b), (c, d) = j
    determinant = det2(j)
    x = a*a*rho-determinant+b*c
    return x > 0 and x*x > -4*determinant*b*c


def charpoly(m):
    """Descending monic coefficients by Faddeev-LeVerrier over Q."""
    n = len(m)
    b = eye(n)
    coeff = [Q(1)]
    for k in range(1, n+1):
        t = matmul(m, b)
        c = -trace(t)/k
        coeff.append(c)
        b = tuple(tuple(t[i][j]+(c if i == j else 0) for j in range(n))
                  for i in range(n))
    require(all(x == 0 for row in b for x in row), "Cayley-Hamilton residual")
    return tuple(coeff)


# Ascending polynomials in an auxiliary positive infinitesimal epsilon.
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(p, q):
    out = [Q(0)]*max(len(p), len(q))
    for r in (p, q):
        for i, x in enumerate(r):
            out[i] += x
    return trim(out)


def scale(p, a):
    return trim([a*x for x in p])


def mul(p, q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return trim(out)


def poly_det(m):
    if not m:
        return (Q(1),)
    out = (Q(0),)
    for j, p in enumerate(m[0]):
        if p != (0,):
            sub = [row[:j]+row[j+1:] for row in m[1:]]
            out = add(out, scale(mul(p, poly_det(sub)), (-1)**j))
    return out


def shifted_coefficients(coefficients):
    # p(s+epsilon): coefficient of s^(n-i) is a polynomial in epsilon.
    n = len(coefficients)-1
    return [tuple(coefficients[i-k]*comb(n-i+k, k) for k in range(i+1))
            for i in range(n+1)]


def hurwitz_minors(coefficients):
    n = len(coefficients)-1
    p = shifted_coefficients(coefficients)
    h = [[p[2*j-i+1] if 0 <= 2*j-i+1 <= n else (Q(0),)
          for j in range(n)] for i in range(n)]
    return [poly_det([row[:k] for row in h[:k]]) for k in range(1, n+1)]


def germ_sign(p):
    return next((1 if x > 0 else -1 for x in p if x != 0), 0)


def mode_class(coefficients):
    """Exact Routh-Hurwitz test, including singular and imaginary-axis cases.

    If all ordinary leading Hurwitz minors are positive, strictly stable.
    Else, if p(s+epsilon) is Hurwitz for all sufficiently small epsilon>0,
    the original spectrum lies in the closed left half-plane. Otherwise
    at least one root has strictly positive real part.
    """
    minors = hurwitz_minors(coefficients)
    if all(p[0] > 0 for p in minors):
        return "stable"
    if all(germ_sign(p) > 0 for p in minors):
        return "marginal"
    return "unstable"


def mode(j, d, q):
    if type(q) not in (int, Q) or q < 0:
        raise ValueError("expected nonnegative rational mode")
    return mode_class(charpoly(pencil(j, d, q)))


def eval_poly(p, x):
    value = Q(0)
    for a in reversed(p):
        value = value*x+a
    return value


def interpolate_integer_nodes(values):
    """Newton forward differences at 0,1,... with exact Q coefficients."""
    p, basis = (Q(0),), (Q(1),)
    row = list(values)
    for k in range(len(values)):
        p = add(p, scale(basis, row[0]))
        row = [b-a for a, b in zip(row, row[1:])]
        basis = scale(mul(basis, (-Q(k), Q(1))), Q(1, k+1))
    return p


def hurwitz_band_polynomials(j, d):
    """Return h[k][ell](q)=[epsilon^ell] H_(k+1)(q,epsilon).

    A Hurwitz k-minor has total degree <=k(k+1)/2 since the entry
    a_i(q,epsilon) has degree <=i. Exact interpolation suffices.
    Nonzero coefficient polynomials define every possible band endpoint.
    """
    n = len(j)
    degree = n*(n+1)//2
    samples = [hurwitz_minors(charpoly(pencil(j, d, Q(q)))) for q in range(degree+1)]
    result = []
    for k in range(1, n+1):
        bound = k*(k+1)//2
        row = []
        for ell in range(bound+1):
            values = [m[k-1][ell] if ell < len(m[k-1]) else Q(0) for m in samples]
            p = interpolate_integer_nodes(values[:bound-ell+1])
            require(all(eval_poly(p, Q(q)) == value for q, value in enumerate(values)),
                    "Hurwitz coefficient degree bound")
            row.append(p)
        result.append(tuple(row))
    return tuple(result)


def band_mode(polynomials, q):
    minors = [tuple(eval_poly(p, q) for p in row) for row in polynomials]
    if all(p[0] > 0 for p in minors):
        return "stable"
    return ("marginal" if all(germ_sign(p) > 0 for p in minors) else "unstable")



def symmetric_inertia_2(a, b, c):
    """Inertia of [[a,b],[b,c]] by congruence, with a>0."""
    if a <= 0:
        raise ValueError("positive leading pivot required")
    pivot = c-b*b/a
    return (1+int(pivot > 0), int(pivot < 0), int(pivot == 0))


def verify_band(label, j, d, lo, hi, minimum, qstar):
    abc = dispersion(j, d)
    a, b, c = abc
    require(trace(j) < 0 and c > 0 and trace(d) > 0 and a > 0, "band hypotheses")
    require((a, b, c) == (a, a*(lo+hi), a*lo*hi), "factor identity")
    require(qstar == b/(2*a) == (lo+hi)/2, "determinant minimizer")
    require(minimum == c-b*b/(4*a) == delta(abc, qstar), "minimum")
    require(band_exists(j, d) and 0 < lo < hi and minimum < 0, "open band")
    require(mode(j, d, Q(0)) == "stable", "homogeneous stable")
    for q, expected in ((lo/2, "stable"), (lo, "marginal"), (qstar, "unstable"),
                        (hi, "marginal"), (hi+1, "stable")):
        require(det2(pencil(j, d, q)) == delta(abc, q), "pencil determinant")
        require(mode(j, d, q) == mode2_class(j, d, q) == expected, "Hurwitz mode sign")
        # Exact symmetric Schur surrogate of the mode, signature (+,-,0).
        wanted = {"stable": (2, 0, 0), "marginal": (1, 0, 1), "unstable": (1, 1, 0)}
        require(symmetric_inertia_2(-trace(pencil(j, d, q)), Q(0), delta(abc, q))
                == wanted[expected], "mode signature")
    require(symmetric_inertia_2(a, -b/2, c) == (1, 1, 0), "band Schur inertia")
    print(label, "det coeff A,B,C =", abc, "band", lo, hi, "q* =", qstar,
          "minimum =", minimum)


def block_diagonal(a, b):
    n, m = len(a), len(b)
    return tuple(tuple(row)+(Q(0),)*m for row in a) + tuple((Q(0),)*n+tuple(row) for row in b)


def complexification(a, omega):
    n = len(a)
    return tuple(tuple(row)+tuple(-omega*int(i == j) for j in range(n))
                 for i, row in enumerate(a)) + tuple(
                     tuple(omega*int(i == j) for j in range(n))+tuple(row)
                     for i, row in enumerate(a))


def general_dimension(j, d):
    # n=3 stationary crossing with an additional decaying channel.
    j3 = block_diagonal(j, matrix([[-2]]))
    d3 = block_diagonal(d, matrix([[1]]))
    for q, expected in ((Q(0), "stable"), (Q(1, 4), "marginal"),
                        (Q(5, 8), "unstable"), (Q(1), "marginal"), (Q(2), "stable")):
        require(mode(j3, d3, q) == expected, "n=3 classification")
    # n=4 genuine oscillatory instability: eigenvalues of B(q) +/- i.
    j4 = complexification(j, Q(1))
    d4 = block_diagonal(d, d)
    for q, expected in ((Q(0), "stable"), (Q(1, 4), "marginal"),
                        (Q(5, 8), "unstable"), (Q(1), "marginal"), (Q(2), "stable")):
        require(mode(j4, d4, q) == expected, "n=4 oscillatory classification")
    for jn, dn in ((j3, d3), (j4, d4)):
        h = hurwitz_band_polynomials(jn, dn)
        for q in (Q(0), Q(1, 8), Q(1, 4), Q(3, 8), Q(5, 8), Q(1), Q(11, 8)):
            require(band_mode(h, q) == mode(jn, dn, q), "symbolic-in-q Hurwitz decision")
        require(any(eval_poly(row[0], Q(1, 4)) == 0 for row in h)
                and any(eval_poly(row[0], Q(1)) == 0 for row in h), "band endpoint zeros")
    p = charpoly(pencil(j4, d4, Q(5, 8)))
    require(p == (1, Q(33, 4), Q(1145, 64), Q(231, 64), Q(4981, 256)),
            "oscillatory characteristic polynomial")
    require(p[-1] > 0 and trace(pencil(j4, d4, Q(5, 8))) < 0, "trace/det false safe")
    # Repeated, zero, pure imaginary, and positive-axis controls.
    for p, expected in (((1, 0, 1), "marginal"), ((1, 0, 0), "marginal"),
                        ((1, -2, 1), "unstable"), ((1, 2, 1), "stable"),
                        ((1, -1, 1), "unstable"), ((1, 0, -1), "unstable")):
        require(mode_class(tuple(map(Q, p))) == expected, "degenerate Hurwitz control")
    print("n=3 and n=4 exact Hurwitz band replay; oscillatory trace/det false-safe killed")


def main():
    j = matrix([[2, 1], [-7, -3]])
    d = matrix([[1, 0], [0, 4]])
    require(trace(j) == -1 and det2(j) == 1 and charpoly(j) == (1, 1, 1), "J stable")
    verify_band("diagonal", j, d, Q(1, 4), Q(1), Q(-9, 16), Q(5, 8))
    # Alternate witness (different J, D); exact graph hit/miss.
    jp = matrix([[7, 15], [Q(-21, 2), -10]])
    dp = matrix([[1, 0], [0, 10]])
    verify_band("alternate witness", jp, dp, Q(5, 2), Q(7, 2), Q(-5, 2), Q(3))
    require(all(mode(jp, dp, Q(q)) == "stable" for q in (0, 2, 4)), "C4 modes")
    require(mode(jp, dp, Q(3)) == "unstable" and
            all(mode(jp, dp, Q(q)) == "stable" for q in (0, 1, 4)), "C6 modes")
    # Determinant minimization and maximal growth differ. For the positive
    # eigenvalue lambda(q), implicit differentiation gives lambda'=0 iff
    # 5*lambda+8*q-5=0; substitution yields 12*q^2+40*q-25=0.
    growth_stationary = lambda q: 12*q*q+40*q-25
    require(growth_stationary(Q(1, 2)) < 0 < growth_stationary(Q(9, 16)),
            "maximal-growth q rational bracket")
    require(growth_stationary(Q(5, 8)) > 0, "determinant minimum differs from growth maximum")
    # Verify expansion by degree-2 interpolation at three points.
    for q in map(Q, (0, 1, 2)):
        lam = 1-8*q/5
        require(lam*lam+(1+5*q)*lam+delta(dispersion(j, d), q) ==
                -Q(3, 25)*growth_stationary(q), "stationary growth polynomial")
    # A concrete admissible nonuniform mode for the new witness.
    require(mode(j, d, Q(1, 2)) == "unstable", "scaled two-vertex graph eigenvalue")

    # Expanded exact threshold is 2+sqrt(7)/2.
    # The square-root comparison is always sign guarded.
    lo, hi = Q(33, 10), Q(10, 3)
    require(not ratio_above_surd(j, lo) and ratio_above_surd(j, hi), "ratio bracket")
    require(not diagonal_ratio(j, 1, lo) and diagonal_ratio(j, 1, hi), "ratio decision")
    # A rational threshold: J=[[1,1],[-4,-3]], Delta=1, -bc=4, rho*=9.
    jr = matrix([[1, 1], [-4, -3]])
    dr = matrix([[1, 0], [0, 9]])
    require(dispersion(jr, dr) == (9, 6, 1), "double-root threshold")
    require(not band_exists(jr, dr) and mode(jr, dr, Q(1, 3)) == "marginal",
            "threshold equality is neutral")
    require(symmetric_inertia_2(Q(9), Q(-3), Q(1)) == (1, 0, 1), "null Schur pivot")
    positive = dispersion(jr, matrix([[1, 0], [0, 8]]))
    require(symmetric_inertia_2(positive[0], -positive[1]/2, positive[2]) == (2, 0, 0),
            "positive Schur pivot")

    reverse = matrix([[4, 0], [0, 1]])
    a, b, c = dispersion(j, reverse)
    require(b < 0 and b*b > 4*a*c and not band_exists(j, reverse),
            "negative B rejects negative-q roots")
    require(symmetric_inertia_2(a, -b/2, c) == (1, 1, 0), "indefinite form alone insufficient")
    # Exact bounded cross-check of independent sign-guarded forms.
    cases = 0
    for a, dneg, b, cneg in product(range(1, 5), range(2, 7), range(1, 5), range(1, 8)):
        m = matrix([[a, b], [-cneg, -dneg]])
        if trace(m) >= 0 or det2(m) <= 0:
            continue
        for d1, d2 in product((Q(1, 2), Q(1), Q(2)), (Q(1, 2), Q(1), Q(3), Q(9), Q(30))):
            diag = matrix([[d1, 0], [0, d2]])
            # Independent factorization of the squared ratio polynomial.
            determinant = det2(m)
            rho = d2/d1
            require((a*rho-dneg)**2-4*rho*determinant ==
                    (a*a*rho-determinant-b*cneg)**2/(a*a)
                    -4*determinant*b*cneg/(a*a), "ratio polynomial identity")
            require(band_exists(m, diag) == diagonal_ratio(m, d1, d2)
                    == ratio_above_surd(m, rho), "ratio equivalence")
            cases += 1
    print("sharp ratio rho*=2+sqrt(7)/2 in (33/10,10/3); rational equality rho*=9;",
          cases, "exact ratio cases")

    symmetric = matrix([[1, Q(1, 2)], [Q(1, 2), 1]])
    skew = matrix([[1, Q(1, 2)], [Q(-1, 2), 1]])
    require(symmetric[0][0] > 0 and det2(symmetric) > 0, "symmetric SPD")
    require(skew[0][1]+skew[1][0] == 0 and skew[0][0] == skew[1][1] == 1,
            "skew diffusion symmetric part I")
    verify_band("equal diagonals symmetric cross", j, symmetric, Q(2, 3), Q(2), Q(-1, 3), Q(4, 3))
    verify_band("equal diagonals skew cross", j, skew, Q(2, 5), Q(2), Q(-4, 5), Q(6, 5))
    weak = matrix([[1, Q(1, 10)], [Q(1, 10), 1]])
    require(matmul(j, weak) != matmul(weak, j) and not band_exists(j, weak),
            "noncommutation insufficient")

    # Scalar equal diffusion: coefficients nonnegative, positive constant.
    for m in (j, jp, jr, matrix([[-1, 2], [-3, -1]])):
        for c in (Q(0), Q(1, 10), Q(1), Q(10)):
            equal = matrix([[c, 0], [0, c]])
            require(dispersion(m, equal) == (c*c, c*trace(m), det2(m)), "scalar identity")
            require(c*c >= 0 and -c*trace(m) >= 0 and det2(m) > 0, "scalar sign proof")
            for q in (Q(0), Q(1, 4), Q(5, 8), Q(1), Q(100)):
                require(mode(m, equal, q) == "stable", "equal diffusion negative control")

    # Degenerate diffusion: one immobile component gives a half-line band.
    degenerate = matrix([[0, 0], [0, 1]])
    require(dispersion(j, degenerate) == (0, 2, 1), "degree-one dispersion")
    for q, expected in ((Q(1, 4), "stable"), (Q(1, 2), "marginal"), (Q(1), "unstable")):
        require(mode2_class(j, degenerate, q) == mode(j, degenerate, q) == expected,
                "singular diffusion half-line")
    # Out-of-scope anti-diffusion illustrates why the trace test is necessary.
    anti = matrix([[-1, 0], [0, -1]])
    require(det2(pencil(j, anti, Q(2))) > 0 and
            mode2_class(j, anti, Q(2)) == mode(j, anti, Q(2)) == "unstable",
            "positive trace grows despite positive determinant")
    general_dimension(j, d)
    print(f"PASS: {checks} exact checks; strict growth including marginal controls")


if __name__ == "__main__":
    main()
