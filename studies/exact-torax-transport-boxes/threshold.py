"""Recover the limiting entry of G from the full six-dimensional pencil."""
from fractions import Fraction as Q


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def det(rows):
    a = [list(row) for row in rows]
    result = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            result = -result
            a[j], a[pivot] = a[pivot], a[j]
        result *= a[j][j]
        for i in range(j + 1, len(a)):
            c = Q(a[i][j], a[j][j])
            a[i] = [x - c*y for x, y in zip(a[i], a[j])]
    return result


def polynomial(h):
    return 2097152 - 5472256*h - 5481472*h**2 - 513872*h**3 - 7385*h**4


def verify_identity():
    # B = 8A at maximum conductances. Order all electrons, then all ions.
    b = [[0]*6 for _ in range(6)]
    for field, conductance in ((0, 14), (3, 15)):
        for j in range(field, field + 2):
            b[j][j] += conductance
            b[j+1][j+1] += conductance
            b[j][j+1] -= conductance
            b[j+1][j] -= conductance
    for j in range(3):
        b[j][j] += 2
        b[j+3][j+3] += 3
        b[j][j+3], b[j+3][j] = -1, -2

    # Cramer's rule. Degree at most ten after clearing the two denominators.
    for n in range(11):
        h = Q(n, 10)
        m = [[64*(i == j) + h*b[i][j] for j in range(6)] for i in range(6)]
        replaced = [row[:] for row in m]
        for i in range(6):
            replaced[i][4] = 64*(i == 4) - 7*h*b[i][4]
        x = 4096 + 320*h + 4*h**2
        y = 4096 + 5888*h + 2110*h**2
        require(det(replaced)*x*y == 8*polynomial(h)*det(m), "centre ion identity")


def main():
    verify_identity()
    scale = 1 << 24
    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (lo + hi)//2
        if polynomial(Q(mid, scale)) > 0:
            lo = mid
        else:
            hi = mid
    split = Q(64, 231)
    require(polynomial(Q(lo, scale)) > 0 > polynomial(Q(hi, scale)), "root")
    require(split < Q(lo, scale), "no gain")
    row = 1 - Q(split, 8 + Q(1, 4)*split)
    require(row < Q(31, 32), "row sum")
    print("G ceiling", lo, hi, scale, "split", split, "row", row)


if __name__ == "__main__":
    main()
