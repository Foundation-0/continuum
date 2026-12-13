"""Exact recovery and switching on the subspace of fixed total heat."""

from fractions import Fraction as Q
from itertools import product


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in transpose(b)]
            for row in a]


def combine(*terms):
    return [[sum(c * a[i][j] for c, a in terms) for j in range(2)]
            for i in range(2)]


def det(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def psd(a):
    return a[0][1] == a[1][0] and min(a[0][0], a[1][1], det(a)) >= 0


def spectrum(a, lo, hi):
    require(a[0][0] + a[1][1] == lo + hi and det(a) == lo * hi,
            "unexpected pair of eigenvalues")


def line(faces):
    """Flux across face i is left * x[i] - right * x[i+1]."""
    n = len(faces) + 1
    loss = [[0] * n for _ in range(n)]
    mix = [[int(i == j) for j in range(n)] for i in range(n)]
    for i, (left, right) in enumerate(faces):
        for j, k in ((i, left), (i + 1, -right)):
            loss[i][j] += k
            loss[i + 1][j] -= k
    for i, j in product(range(2), repeat=2):
        mix[i][j] = Q(1, 2)
    require(mul(mix, mix) == mix == [list(col) for col in transpose(mix)],
            "core average must be an orthogonal projection")
    require(all(sum(col) == 0 for col in transpose(loss)) and
            all(sum(col) == 1 for col in transpose(mix)), "heat balance")
    return loss, mix


def recovery():
    loss, mix = line([(1, 1), (2, 2), (1, 1)])
    basis = [[1, 0], [1, 0], [0, 1], [-2, -1]]
    require(mul(mix, basis) == basis and all(sum(c) == 0 for c in transpose(basis)),
            "recovered space")
    norm = mul(transpose(basis), basis)
    image = mul(mix, mul(loss, basis))
    h = [image[0], image[2]]
    require(mul(basis, h) == image, "compressed generator")
    spectrum(h, 1, 4)
    step = combine((1, [[1, 0], [0, 1]]), (-Q(1, 8), h))
    spectrum(step, Q(1, 2), Q(7, 8))

    # Volumes of the contracted path. Enumerate every cut up to half the volume.
    volumes = [2, 1, 1]
    weights = [2, 1]
    cuts = []
    for side in product((0, 1), repeat=3):
        size = sum(v * x for v, x in zip(volumes, side))
        if 0 < size <= 2:
            cut = sum(w for j, w in enumerate(weights) if side[j] != side[j + 1])
            cuts.append(Q(cut, size))
    degree = max(Q(d, v) for d, v in zip([2, 3, 1], volumes))
    cheeger = Q(min(cuts) * min(cuts), 2 * degree)
    for faces in [[(0, 0), (2, 2), (0, 0)], [(0, 0), (0, 0), (1, 1)]]:
        edge, _ = line(faces)
        form = mul(transpose(basis), mul(edge, basis))
        require(psd(form) and det(form) == 0, "Weyl minima")
    # Unit conductances at both interfaces, tested on (2,2,-1,-3).
    trial = mul(basis, [[2], [-1]])
    unit, _ = line([(1, 1)] * 3)
    single = mul(transpose(basis), mul(unit, basis))
    require(psd(combine((10, single), (-7, norm))), "single endpoint lower bound")
    rayleigh = Q(mul(transpose(trial), mul(unit, trial))[0][0],
                 mul(transpose(trial), trial)[0][0])
    require(cheeger == Q(1, 6) and rayleigh == Q(13, 18), "path comparisons")
    print(f"mix eigen=1,4 factor=7/8 Weyl=0 Cheeger={cheeger} single=7/10..{rayleigh}")

    # Invert the compressed operator independently of the two face currents.
    adj = [[h[1][1], -h[0][1]], [-h[1][0], h[0][0]]]
    compliance = combine((Q(1, det(h)), mul(norm, adj)))
    flows = [[sum(col[:i]) for col in transpose(basis)] for i in (2, 3)]

    def energy(k):
        return mul(transpose(flows), mul([[k, 0], [0, 1]], flows))

    m, t = energy(1), energy(2)
    require(energy(Q(1, 2)) == compliance, "face compliance identity")
    for ceiling, target in [(Q(2), Q(1)), (Q(6), Q(5, 4)), (Q(7, 4), Q(24, 25))]:
        denominator = combine((ceiling * target, norm), (-1, m))
        numerator = combine((ceiling, m), (-1, t))
        require(denominator[0][0] > 0 and det(denominator) > 0, "C undefined")
        slack = combine((1, denominator), (-1, numerator))
        require(psd(slack), "C exceeds one")
        actual = combine((target, norm), (-1, compliance))
        if ceiling >= max(weights):
            require(det(slack) == 0 and psd(actual), "secant saturation")
            tag = "Cmax=1"
        else:
            require(actual[0][0] < 0, "false ceiling should overstate gap")
            tag = "rejected"
        scaled = [value * ceiling.denominator * target.denominator
                  for value in (*slack[0], slack[1][1])]
        require(all(value.denominator == 1 for value in scaled), "uncleared slack")
        print(f"mix M={ceiling.numerator}/{ceiling.denominator} "
              f"S={target.numerator}/{target.denominator} {tag} slack=" +
              ",".join(map(str, scaled)))


def switching():
    # u=(1,1,-2), v=(1,-1,0). The projection removes v after each step.
    basis = [[1, 1], [1, -1], [-2, 0]]
    coords = [[Q(1, 2), Q(1, 2), 0], [Q(1, 2), Q(-1, 2), 0]]
    require(mul(coords, basis) == [[1, 0], [0, 1]], "switching coordinates")
    end = Q(2, 5)
    rates = []
    for a, c, d in product((1, Q(5, 4)), (-3, -2), (6, 7)):
        loss, mix = line([(a, a), (c, d)])
        # Linearise the alternative nonlinear second flux at (2, 1).
        derivative = d - d * (1 - Q(c, d))
        base = [[2], [2], [1]]
        fixed, _ = line([(a, a), (d, d)])
        require(derivative == c and mul(mix, base) == base and
                mul(fixed, base) == [[0], [d], [-d]], "reference state")
        k = mul(coords, mul(loss, basis))
        require(mul(basis, k) == mul(loss, basis), "mean-zero restriction")
        trace = k[0][0] + k[1][1]
        require(trace == 2 * a + c + d and det(k) == a * (c + 2 * d), "invariants")
        # For all 0 < h <= end. See the sign decomposition in MIX.md.
        require(det(k) > 0 and trace - end * det(k) > 0 and
                2 - 2 * end * a > 0 and 2 - end * (c + d) >= 0 and a * c < 0,
                "frozen Schur test")
        mixed = mul(coords, mul(mix, mul(loss, basis)))
        require(mixed[1] == [0, 0] and 2 * mixed[0][0] == c + 2 * d, "mixed rate")
        rates.append(mixed[0][0])
        if (a, c, d) == (1, -2, 7):
            step = combine((1, [[1, 0], [0, 1]]), (-end, k))
            spectrum(step, -Q(3, 5), -Q(1, 5))
            require(1 - end * mixed[0][0] == -Q(7, 5), "alternating growth")
            eig = mul(basis, [[1, 1], [-3, -2]])
            require(mul(loss, eig) == mul(eig, [[3, 0], [0, 4]]) and
                    mul(transpose(eig), eig)[0][1] != 0, "non-normality")

    threshold = Q(2, max(rates))
    factor = max(abs(1 - h * rate) for h in (Q(1, 8), Q(5, 16)) for rate in rates)
    require(threshold == Q(1, 3) and factor == Q(7, 8), "uniform mixed bound")
    print(f"switch limit={threshold} factor={factor} h={end} frozen=-3/5,-1/5 mixed=-7/5")


if __name__ == "__main__":
    recovery()
    switching()
