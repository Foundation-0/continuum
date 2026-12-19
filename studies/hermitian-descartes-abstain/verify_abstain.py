"""Exact checks over Gaussian rationals in dimensions two and three."""

from fractions import Fraction as Q
from itertools import permutations


def check(condition, label):
    if not condition:
        raise ValueError(label)


def pair(z):
    return z if isinstance(z, tuple) else (Q(z), Q(0))


def mul(z, w):
    a, b = pair(z)
    c, d = pair(w)
    return a*c - b*d, a*d + b*c


def total(values):
    return tuple(map(sum, zip(*values)))


def product(a, b):
    return [[total(mul(x, y) for x, y in zip(row, col))
             for col in zip(*b)] for row in a]


def determinant(a):
    terms = []
    for p in permutations(range(len(a))):
        inversions = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        term = (-1)**inversions
        for row, j in zip(a, p):
            term = mul(term, row[j])
        terms.append(term)
    return total(terms)


def fl(a):
    n = len(a)
    indices = range(n)
    b = [[int(i == j) for j in indices] for i in indices]
    result = []
    for k in range(1, n+1):
        t = product(a, b)
        x, y = total(t[i][i] for i in indices)
        check(y == 0, "nonreal trace")
        e = Q(x, k)
        result.append(e)
        b = [[((e if i == j else 0) - x, -y)
              for j, (x, y) in enumerate(row)] for i, row in enumerate(t)]
    check(all(z == (0, 0) for row in b for z in row), "terminal residual")
    check(determinant(a) == (result[-1], 0), "determinant")
    return result


def verdict(matrix):
    e = fl(matrix)
    a, b = e[:2]
    disc = a*a - 4*b
    if len(e) == 3:
        c = e[2]
        disc = 18*a*b*c - 4*a**3*c + a*a*b*b - 4*b**3 - 27*c*c
    if not e[-1] or disc < 0:
        return "ABSTAIN"
    signs = [True] + [x > 0 for x in e if x]
    count = sum(x != y for x, y in zip(signs, signs[1:]))
    return "PD" if not count else "ND" if count == len(e) else "indefinite"


def orbit(d):
    return [[1+d, 1-d, 0], [1-d, 1+d, 0], [0, 0, Q(1, 100)]]


def shifted(a, d):
    return [[x + d*(i == j) for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def main():
    for s, expected in [(1, "indefinite"), (-1, "PD")]:
        w = -Q(3, 13)*(1 + Q(s, 2**51))
        a = [[Q(8, 5), -1, 0], [-1, Q(8, 5), -Q(3, 5)], [0, -Q(3, 5), Q(3, 5)+w]]
        det = fl(a)[2]
        check(det == Q(-9*s, 56294995342131200), "cycle")
        check(det / Q(39, 25) == Q(-3*s, 29273397577908224), "margin")
        check(verdict(a) == expected, "cycle inertia")

    exact = orbit(Q(1, 2**54))
    check(fl(exact)[2] == Q(1, 450359962737049600), "orbital")
    check(verdict(exact) == "PD" and verdict(orbit(0)) == "ABSTAIN", "rounding")
    cliff = orbit(Q(1, 2**50))
    check(verdict(cliff) == "PD", "Wilkinson")
    check([verdict(shifted(cliff, Q(s, 2**40))) for s in (-1, 1)]
          == ["indefinite", "PD"], "uncertain inertia")
    check(verdict([[Q(1, 2), 0], [0, Q(1, 2)]]) == "PD", "equilateral")
    check(verdict([[1, 0], [0, 0]]) == "ABSTAIN", "collinear")
    check(fl([[3, (1, 2)], [(1, -2), 4]]) == [7, 7], "Hermitian")
    j = [[0, 1], [0, 0]]
    check(product(j, j) == [[(0, 0)]*2]*2 and fl(j) == [0, 0], "Jordan")
    trap = [[(1, 2), 1], [1, (1, -2)]]
    check(fl(trap) == [2, 4] and verdict(trap) == "ABSTAIN", "broken PT")
    for s in (-3, 3):
        x = [[1, 0, 0], [1, 2, 0], [0, 1, s]]
        gram = product(x, list(zip(*x)))
        check(determinant(x) == (2*s, 0), "orientation")
        check(gram == [list(map(pair, row)) for row in
                       [[1, 1, 0], [1, 5, 2], [0, 2, 10]]], "Gram")
        check(fl(gram) == [16, 60, 36], "Gram invariants")
    print("PASS")


if __name__ == "__main__":
    main()
