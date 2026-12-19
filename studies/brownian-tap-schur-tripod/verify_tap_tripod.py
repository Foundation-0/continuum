"""Independent rational checks. Node zero is grounded, taps are one-based."""
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import prod


def require(ok, context):
    if not ok:
        raise ValueError(context)


def eliminate(matrix, rhs):
    """Gauss-Jordan with row pivoting. Return determinant and solution columns."""
    n = len(matrix)
    rows = [list(map(Q, a + b)) for a, b in zip(matrix, rhs, strict=True)]
    determinant = Q(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return Q(0), None
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            determinant *= -1
        scale = rows[j][j]
        determinant *= scale
        rows[j] = [x / scale for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j], strict=True)]
    return determinant, [row[n:] for row in rows]


def det(a):
    return eliminate(a, [[] for _ in a])[0]


def check_chain(steps, taps):
    steps = list(map(Q, steps))
    nodes = range(1, len(steps) + 1)
    require(all(r > 0 for r in steps), steps)
    require(taps and list(taps) == sorted(set(taps)) and set(taps) <= set(nodes), taps)
    hidden = [i for i in nodes if i not in taps]
    k = [[Q(0)] * (len(steps) + 1) for _ in range(len(steps) + 1)]
    for i, r in enumerate(steps, 1):
        k[i][i] += 1 / r
        k[i-1][i-1] += 1 / r
        k[i][i-1] -= 1 / r
        k[i-1][i] -= 1 / r
    minor, extension = eliminate([[k[i][j] for j in hidden] for i in hidden],
                                 [[-k[i][j] for j in taps] for i in hidden])
    require(minor > 0, (steps, taps, minor))
    schur = [[k[i][j] + sum(k[i][a] * row[b] for a, row in zip(hidden, extension, strict=True))
              for b, j in enumerate(taps)] for i in taps]

    clock = list(accumulate(steps, initial=Q(0)))
    t = [clock[i] for i in taps]
    gram = [[min(x, y) for y in t] for x in t]
    gaps = [x - y for x, y in zip(t, [0] + t[:-1], strict=True)]
    indices = range(len(t))
    gram_det, inverse = eliminate(gram, [[i == j for j in indices] for i in indices])
    weights = [1 / r for r in gaps] + [0]
    precision = [[weights[i] + weights[i+1] if i == j else
                  -weights[max(i, j)] if abs(i-j) == 1 else 0
                  for j in indices] for i in indices]
    require(gram_det == prod(gaps) and inverse == precision == schur, (steps, taps))
    v = [Q(i*i + 1) for i in indices]
    energy = sum((v[i] - (v[i-1] if i else 0))**2 / gaps[i] for i in indices)
    for slack in (-1, 0, 1):
        augmented = [gram[i] + [v[i]] for i in indices] + [v + [energy + slack]]
        require(det(augmented) == gram_det * slack, (steps, taps, slack))
    return energy


def tripod():
    def distances(arms, power):
        return [[0 if i == j else (x+y)**power for j, y in enumerate(arms)]
                for i, x in enumerate(arms)]

    def cm(squared):
        return det([[0, 1, 1, 1, 1]] + [[1] + row for row in squared])

    path_sq = distances([0, Q(1), Q(1), Q(1)], 2)
    resistance = distances([0, Q(1), Q(1, 2), Q(1, 3)], 1)
    leaves = range(1, 4)
    gram = [[(path_sq[0][i] + path_sq[0][j] - path_sq[i][j]) / 2
             for j in leaves] for i in leaves]
    values = sum(map(sum, gram)), det(gram), cm(resistance), cm(path_sq)
    require(values == (-3, -4, Q(4, 3), -32), values)
    print("Tripod", *values)


def bures():
    # P = diag(4, 1), Q = diag(1, 4), Z = [[5, 3], [3, 5]] / 2.
    # Bures midpoint of the commuting pair: (P + Q + 2 sqrt(PQ)) / 4 = 9I/4,
    # since sqrt(PQ) = diag(2, 2).
    require((4 + 1 + 2*2) == 9 and (1 + 4 + 2*2) == 9, "Bures midpoint")
    z = [[Q(5, 2), Q(3, 2)], [Q(3, 2), Q(5, 2)]]
    # Eigenvalues 4 and 1 on (1, 1) and (1, -1), so tr sqrt(Z) = 3 and
    # d_B^2(9I/4, Z) = 9/2 + 5 - 2*(3/2)*3 = 1/2.
    require([sum(row) for row in z] == [4, 4], "Z eigenvalue 4")
    require([z[0][0] - z[0][1], z[1][0] - z[1][1]] == [1, -1], "Z eigenvalue 1")
    require(Q(9, 2) + 5 - 9 == Q(1, 2), "d_B^2(M, Z)")
    # sqrt(P) Z sqrt(P) = [[10, 3], [3, 5/2]] has trace 25/2 and
    # determinant 16, so (tr sqrt(sqrt(P) Z sqrt(P)))^2 = 25/2 + 2*4 = 41/2
    # and d_B^2(P, Z) = 5 + 5 - 2*sqrt(41/2) = 10 - sqrt(82). The same holds
    # for Q by symmetry, and d_B^2(P, Q) = (2-1)^2 + (1-2)^2 = 2.
    a = [[Q(10), Q(3)], [Q(3), Q(5, 2)]]
    require(a[0][0] + a[1][1] == Q(25, 2) and det(a) == 16, "sqrt(P) Z sqrt(P)")
    require(Q(25, 2) + 8 == Q(41, 2) and 4 * Q(41, 2) == 82, "d_B^2(P, Z)")
    # The CAT(0) midpoint inequality would need 1/2 <= 10 - sqrt(82) - 1/2,
    # that is sqrt(82) <= 9. It fails because 82 > 81.
    require(82 > 81, "Bures midpoint inequality fails")
    print("Bures midpoint counterexample: 82 > 81")


if __name__ == "__main__":
    alphabet = (Q(1, 2), Q(2, 3), Q(3, 2))
    chains = subsets = 0
    for n in range(1, 5):
        for steps in product(alphabet, repeat=n):
            chains += 1
            for size in range(1, n+1):
                for taps in combinations(range(1, n+1), size):
                    check_chain(steps, taps)
                    subsets += 1
    require((chains, subsets) == (120, 1434), (chains, subsets))
    require(check_chain(alphabet, (1, 2, 3)) == Q(19, 2), "shift energy")
    print(chains, "chains,", subsets, "tap sets,", 3 * subsets, "augmented determinants")
    tripod()
    bures()
