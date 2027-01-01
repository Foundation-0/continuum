"""Exact finite equilibrium, observation and shell certificates."""

from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path


def check(condition, label):
    if not condition:
        raise ValueError(label)


def reject_invalid(function, label):
    try:
        function()
    except ValueError as error:
        check(str(error) == label, "wrong rejection")
    else:
        raise ValueError("invalid input accepted: " + label)


def dot(a, b):
    check(len(a) == len(b), "dot dimensions")
    return sum(x * y for x, y in zip(a, b))


def tr(a):
    return tuple(zip(*a, strict=True))


def mv(a, v):
    return tuple(dot(row, v) for row in a)


def mm(a, b):
    return tuple(mv(tr(b), row) for row in a)


def table(n, m, entry):
    return tuple(tuple(entry(i, j) for j in range(m)) for i in range(n))


def diag(values):
    return table(len(values), len(values), lambda i, j: values[i] if i == j else 0)


def eye(n):
    return diag((1,) * n)


def shifted(a, c=1, scale=1):
    """c I - scale A."""
    return table(len(a), len(a), lambda i, j: c * (i == j) - scale * a[i][j])


def det(a):
    rows = [list(row) for row in a]
    result = Q(1)
    for i in range(len(a)):
        pivot = next((k for k in range(i, len(a)) if rows[k][i]), None)
        if pivot is None:
            return Q(0)
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            result = -result
        result *= rows[i][i]
        for k in range(i + 1, len(a)):
            factor = Q(rows[k][i], rows[i][i])
            for j in range(i, len(a)):
                rows[k][j] -= factor * rows[i][j]
    return result


def sign(x):
    return "+" if x > 0 else "-" if x < 0 else "0"


def leading(a):
    return "".join(sign(det([row[:k] for row in a[:k]]))
                   for k in range(1, len(a) + 1))


def compose(f, t):
    return tuple(f[x] for x in t)


def factors(labels, target):
    return len(set(zip(labels, target, strict=True))) == len(set(labels))


def partitions(n, word=(0,)):
    if len(word) == n:
        yield word
    else:
        for a in range(max(word) + 2):
            yield from partitions(n, word + (a,))


def powers(t):
    ids = tuple(range(len(t)))
    check(tuple(sorted(t)) == ids and len(t) > 0, "permutation")
    out = [ids]
    while compose(out[-1], t) != ids:
        out.append(compose(out[-1], t))
    return out


class Observation:
    def __init__(self, t, labels, weights=None):
        self.t = t
        self.orbit = powers(t)
        n = len(t)
        if weights is None:
            weights = (1,) * n
        check(len(weights) == n and min(weights) > 0, "positive weights")
        check(compose(weights, t) == weights, "stationarity")
        self.mu = tuple(Q(w, sum(weights)) for w in weights)
        alphabet = sorted(set(labels))
        k = len(alphabet)
        check(len(labels) == n, "labels")
        self.y = y = tuple(alphabet.index(a) for a in labels)
        self.future = compose(y, t)
        self.closed = factors(y, self.future)
        self.lift = table(n, k, lambda x, i: int(y[x] == i))
        self.p = p = mv(tr(self.lift), self.mu)
        self.avg = table(k, n, lambda i, x: self.lift[x][i] * self.mu[x] / p[i])
        check(mm(self.avg, self.lift) == eye(k), "conditional lift")
        wl = compose(self.lift, t)
        self.P = P = mm(self.avg, wl)
        joint = mm(diag(p), P)
        check(tuple(map(sum, joint)) == tuple(map(sum, tr(joint))) == p,
              "joint marginals")
        self.H = sum(p[i] * (1 - dot(row, row)) for i, row in enumerate(P))
        self.delta = 1 - sum(map(max, tr(joint)))
        self.flow = Q(sum(abs(joint[i][j] - joint[j][i])
                          for i in range(k) for j in range(k)), 2)
        self.B = B = table(n, k, lambda x, i: wl[x][i] - P[y[x]][i])
        self.adj = table(k, n, lambda i, x: B[x][i] * self.mu[x] / p[i])
        self.D = mm(self.adj, B)
        reverse = table(k, k, lambda i, j: joint[j][i] / p[i])
        check(self.D == shifted(mm(reverse, P)), "weighted Gram")
        check(mm(self.avg, B) == table(k, k, lambda i, j: 0), "hidden residual")
        check(self.H == sum(w * dot(b, b) for w, b in zip(self.mu, B)), "entropy")
        check((self.H > 0) == (self.delta > 0) == (not self.closed), "split signs")
        check((self.H == 0) == (self.delta == 0) == self.closed, "exact closure")
        check(self.closed == factors(self.future, y), "predecessor")
        check(self.closed == all(not any(row) for row in B), "fiber residual")

    def energy(self, rho):
        check(min(rho) >= 0 and dot(self.mu, rho) == 1, "density")
        return sum(dot(self.p, [(r - 1)**2 for r in mv(self.avg, compose(rho, u))])
                   for u in self.orbit) / len(self.orbit)

    def test_decoders(self):
        y = self.y
        n = len(y)
        m = len(self.orbit)
        phase = [compose(y, self.orbit[-k]) for k in range(m)]
        check(all(compose(phase[(k + 1) % m], self.t) == phase[k]
                  for k in range(m)), "phase conservation")
        check(all(factors(y, g) for g in phase) == self.closed, "phase decoding")
        cycle = tuple(map(min, tr(self.orbit)))
        check(compose(cycle, self.t) == cycle, "orbit invariant")
        check(factors(y, cycle) == all(factors(y, tuple(a == c for a in cycle))
                                        for c in set(cycle)), "all invariants")
        check(factors(y, tuple(zip(cycle, self.future))) ==
              (factors(y, cycle) and self.closed), "joint decoder")
        check(self.energy((1,) * n) == 0, "reference equilibrium")
        # For this sum of squares, zero on a basis of the kernel suffices.
        # Test differences of point laws in each fiber over the entire period.
        visible = [compose(y, u) for u in self.orbit]
        descends = all(all(g[x] == g[z] for g in visible)
                       for x in range(n) for z in range(x) if y[x] == y[z])
        check(descends == self.closed, "law descent")
        if self.closed:
            for x in range(n):
                rho = tuple(Q(int(u == x), self.mu[u]) for u in range(n))
                check(self.energy(rho) == 1 / self.p[y[x]] - 1, "closed law value")
        else:
            j = next(i for i, col in enumerate(tr(self.B)) if any(col))
            rho = tuple(1 + row[j] for row in self.B)
            check(mv(self.avg, rho) == (1,) * len(self.p), "hidden perturbation")
            pushed = compose(rho, self.orbit[-1])
            check(mv(self.avg, pushed) == tuple(1 + row[j] for row in self.D),
                  "transported deviation")
            check(self.energy(rho) == self.energy(pushed) > 0, "law obstruction")

    def test_windows(self):
        words = [(a,) for a in self.y]
        bound = len(words) - len(set(words)) + 1
        stable = False
        for length in range(1, bound + 2):
            nxt = compose(words, self.t)
            extended = [a + (b[-1],) for a, b in zip(words, nxt)]
            closed = factors(words, nxt)
            check(closed == (len(set(words)) == len(set(extended))), "window size")
            check(not stable or closed, "window persistence")
            if length == bound:
                check(closed, "window bound")
            stable, words = closed, extended
        check(stable, "finite stabilization")


def finite_tests():
    cases = 0
    for n in range(1, 5):
        for t in permutations(range(n)):
            mass = tuple(1 + min(col) for col in tr(powers(t)))
            for labels in partitions(n):
                for weights in ((1,) * n, mass):
                    o = Observation(t, labels, weights)
                    o.test_decoders()
                    o.test_windows()
                    check(n >= 3 or o.closed, "minimal split")
                    check(n >= 4 or o.closed or o.flow == 0, "minimal current with split")
                    cases += 1
    check(cases == 790, "enumeration")
    reject_invalid(lambda: Observation((1, 1), (0, 1)), "permutation")
    reject_invalid(lambda: Observation((1, 0), (0, 1), (1, 2)), "stationarity")
    reject_invalid(lambda: Observation((0, 1), (0, 1), (1, 0)), "positive weights")
    # A reversal changes column maxima to row maxima on this cycle.
    labels = (0, 0, 0, 1, 0, 1, 2)
    seven = Observation((1, 2, 3, 4, 5, 6, 0), labels)
    backward = Observation(seven.orbit[-1], labels)
    check((seven.delta, backward.delta) == (Q(2, 7), Q(3, 7)), "decoder orientation")
    check((seven.H, backward.H) == (Q(3, 7), Q(5, 14)), "entropy orientation")
    check(mm(diag(seven.p), seven.P) ==
          tuple(tuple(Q(a, 7) for a in row) for row in ((2, 2, 0), (1, 0, 1), (1, 0, 0))),
          "asymmetric joint")
    seven.test_decoders()
    three = Observation((1, 2, 0), (0, 0, 1))
    check(three.P == ((Q(1, 2), Q(1, 2)), (1, 0)), "three states")
    check((three.H, three.delta, three.flow) == (Q(1, 3), Q(1, 3), 0), "balance")
    check(shifted(mm(tr(three.P), three.P)) != three.D, "unweighted adjoint")
    unequal = Observation((1, 2, 3, 0), (0, 0, 0, 1))
    check((unequal.H, unequal.delta) == (Q(1, 3), Q(1, 4)), "unequal defects")
    four = Observation((1, 2, 3, 0), (0, 0, 1, 2))
    check((four.H, four.delta, four.flow) == (Q(1, 4), Q(1, 4), Q(3, 4)), "flow")
    check(not factors((0, 0), (0, 1)) and Observation((0, 1), (0, 0)).closed,
          "identity hides scalar")
    e, a = diag((1, 0)), ((0, 1), (0, 0))
    check(mm(a, e) == mm(mm(e, a), e) != mm(e, a), "one block is insufficient")
    print("C1/C3 PASS  395 permutation-partition pairs, two weight rules, minimality")


def prefix_tests():
    states = tuple(product(range(2), repeat=4))
    t = tuple(states.index((b, c, a, d)) for a, b, c, d in states)
    d_bit = tuple(x[3] for x in states)
    check(compose(d_bit, t) == d_bit, "conserved bit")
    check(Observation(t, (0,) * 16).closed, "constant control")
    observations = []
    for r in range(1, 5):
        o = Observation(t, tuple(x[:r] for x in states))
        o.test_decoders()
        observations.append(o)
        check(len(o.orbit) == 3 and len(o.p) == 2**r, "prefix dimensions")
        check(o.H == o.delta == (Q(1, 2) if r < 3 else 0), "threshold")
        check(all(row.count(1) == 1 for row in o.P)
              if r >= 3 else all(row.count(Q(1, 2)) == 2 for row in o.P), "rows")
        if r < 3:
            v = tuple((-1)**(i % 2) for i in range(len(o.p)))
            check(mv(o.D, v) == v and not any(mv(o.P, v)), "saturated direction")
            rho = tuple(1 + (-1)**x[r] for x in states)
            check(mv(o.avg, rho) == (1,) * len(o.p) and o.energy(rho) == Q(r, 3),
                  "conserved mean")
            pr = o.P if r == 1 else mm(o.P, o.P)
            check(pr == (o.p,) * len(o.p) == mm(mm(o.P, o.P), o.P), "mixing")
            check(pr != eye(len(o.p)), "memory loss")
    check([o.closed for o in observations] == [False, False, True, True], "R star")
    check(not factors(observations[2].y, d_bit), "commuting but hidden")
    ad = Observation(t, tuple((x[0], x[3]) for x in states))
    check(factors(ad.y, d_bit) and not ad.closed, "decoded despite split")
    for d in (0, 1):
        ids = tuple(x for x in range(len(t)) if d_bit[x] == d)
        restricted = tuple(ids.index(t[x]) for x in ids)
        for r in (2, 3):
            sliced = Observation(restricted, tuple(states[x][:r] for x in ids))
            sliced.test_decoders()
            check(sliced.closed == (r == 3), "invariant slice")
    print("C1/C3 PASS  R*=3  H=Delta=(1/2,1/2,0,0)  cycle means 1/3,2/3")
    return observations


def tail(n):
    return table(n, n, lambda i, j: Q(5, 2) if i == j else -int(abs(i - j) == 1))


def tail_column(n):
    return tuple(Q(2**i * (4**(n + 1 - i) - 1), 4**(n + 1) - 1)
                 for i in range(1, n + 1))


def eliminate(n, shift=0):
    q = Q(0)
    for _ in range(n):
        pivot = Q(5, 2) - shift - q
        check(pivot > 0, "tail pivot")
        q = 1 / pivot
    return q


def full_form(head, n, shift=0):
    d = len(head)

    def entry(i, j):
        if max(i, j) < d:
            value = head[i][j]
        elif i == j:
            value = Q(5, 2)
        else:
            value = -int(abs(i - j) == d)
        return value - shift * (i == j)

    return table((n + 1) * d, (n + 1) * d, entry)


def norm2(rows, weights):
    return dot(weights, [dot(x, x) for x in rows])


def packet(o, m, n):
    """Build the actual growing or losing packet in label and hidden coordinates."""
    u = tuple((8 * (-1)**i, (-1)**i) for i in range(len(o.p)))
    f = tuple(tuple(2 * a for a in mv(tr(m), row)) for row in u)
    hidden = mm(o.B, u)
    check(not any(any(row) for row in mm(o.avg, hidden)), "tail in kernel")
    h = tuple(tuple(tuple(c * a for a in row) for row in hidden) for c in tail_column(n))
    input_energy = norm2(f, o.p)
    for i, row in enumerate(tail(n)):
        for j, c in enumerate(row):
            input_energy += c * dot(o.mu, [dot(x, y) for x, y in zip(h[i], h[j])])
    returned = mm(o.adj, h[0])
    check(returned == mm(o.avg, compose(h[0], o.orbit[-1])), "true density return")
    out = [tuple(2 * a + b for a, b in zip(mv(m, x), y)) for x, y in zip(f, returned)]
    check(dot(o.p, [dot(x, y) for x, y in zip(u, out)]) == input_energy, "adjoint")
    check(norm2(u, o.p) == 65, "direction norm")
    # The raw link moves a packet to the next site with weight four times larger.
    raw = [tuple(a + b/2 for a, b in zip(mv(m, x), y)) for x, y in zip(f, returned)]
    output_energy = 4 * norm2(raw, o.p)
    check(output_energy == norm2(out, o.p), "site scaling")
    return output_energy - input_energy


def planar_tests(observations):
    u, inv = ((1, 4), (0, 1)), ((1, -4), (0, 1))
    d = diag((Q(1, 2), Q(1, 4)))
    m = mm(mm(inv, d), mm(u, d))
    check(m == ((Q(1, 4), Q(1, 4)), (0, Q(1, 16))), "ordered product")
    check(mm(inv, u) == eye(2) and m != mm(mm(d, inv), mm(d, u)), "order")
    gram = mm(m, tr(m))
    check(gram != mm(tr(m), m), "non-normal")
    head = shifted(gram, scale=4)
    check(leading(head) == "++", "isolated head")
    for n in range(1, 13):
        g = eliminate(n)
        col = tail_column(n)
        check(g == col[0] == Q(2 * (4**n - 1), 4**(n + 1) - 1) < Q(1, 2),
              "reciprocal tail")
        check(mv(tail(n), col) == (1,) + (0,) * (n - 1), "tail solve")
    data = (
        (2, Q(10, 21), Q(925, 112896), Q(1387, 1344), 12548, -Q(1834423, 1806336)),
        (3, Q(42, 85), -Q(1891, 1849600), -Q(145, 1088), -1569, Q(790773, 5918720)),
    )
    for n, g, target, loss, lower, gain in data:
        check(eliminate(n) == g, "tail fraction")
        schur = shifted(gram, 1 - g, 4)
        check(det(schur) == target and schur[0][0] > 0, "Schur determinant")
        check(dot((8, 1), mv(schur, (8, 1))) == loss, "rational test direction")
        check(det(full_form(head, n)) == det(tail(n))**2 * target, "full determinant")
        for endpoint in (lower, lower + 1):
            shift = Q(endpoint, 10**6)
            matrix = full_form(head, n, shift)
            reduced = shifted(gram, 1 - shift - eliminate(n, shift), 4)
            shifted_tail = shifted(tail(n), -shift, -1)  # C - shift I
            check(det(matrix) == det(shifted_tail)**2 * det(reduced), "shift all blocks")
            if endpoint == lower:
                check(leading(matrix) == "+" * len(matrix), "full lower bracket")
                check(leading(reduced) == "++", "reduced lower")
            else:
                check(det(matrix) < 0 and leading(reduced) == "+-", "full upper bracket")
        check((loss < 0) == (gain > 0) == (n == 3), "transient sign")
        for r, o in enumerate(observations, 1):
            difference = packet(o, m, n)
            if r <= 2:
                check(difference == gain, "packet gain")
            else:
                check(difference < 0 and not any(map(any, o.D)), "decoupled packet")
    check(leading(shifted(gram, 1 - eliminate(3))) == "++", "lost weight mutation")
    check([sign(det(((1, -1), (-1, c)))) for c in (Q(1, 2), 1, 2)] ==
          ["-", "0", "+"], "scalar boundary")
    print("C2 PASS  full gaps in (12548,12549),(-1569,-1568) / 10^6  packet signs -,+")


def triple(z):
    s = Q(7, 3)
    u = ((1, s, s*s/2), (0, 1, s), (0, 0, 1))
    inv = ((1, -s, s*s/2), (0, 1, -s), (0, 0, 1))
    x, y = z**11, z**4
    d = diag((x, y, z))
    m = mm(mm(inv, d), mm(u, d))
    check(mm(inv, u) == eye(3), "triple inverse")
    check(m == ((x*x, s*y*(x-y), s*s*z*(x+z-2*y)/2),
                (0, y*y, s*z*(y-z)), (0, 0, z*z)), "triple entries")
    return m


def triple_slack(z, weight):
    m = triple(z)
    return shifted(mm(tr(m), m), scale=weight)


def certificate(weight):
    # Interpolate the transformed determinant at integers 0,...,64.
    samples = [det(triple_slack(Q(i, i+1), weight)) * (i+1)**64 for i in range(65)]
    result = [Q(0)] * 65
    basis = [Q(1)]
    for k in range(65):
        for i, b in enumerate(basis):
            result[i] += samples[0] * b
        samples = [b - a for a, b in zip(samples, samples[1:])]
        basis = [(a - k*b) / (k+1) for a, b in zip([0]+basis, basis+[0])]
    w = Q(7, 5)
    check(sum(c * w**i for i, c in enumerate(result)) ==
          (1+w)**64 * det(triple_slack(w/(1+w), weight)), "extra interpolation point")
    return "".join(map(sign, result))


def dwell_tests():
    base = Q(32, 33)
    check(4 / (1 - Q(1, 4)**2 * Q(1, 2)) == Q(128, 31), "hidden reserve")
    for b, run in ((4, 26), (Q(128, 31), 25)):
        check(certificate(b) == "+"*run + "-"*(56-run) + "+"*8 + "-", "Descartes runs")
        pivots = [leading(triple_slack(base**k, b)) for k in (0, 1, 10, 31, 32)]
        check(pivots == ["-+-", "--+", "++-", "++-", "+++"], "dwell signs")
        check(pivots[1][-1] == "+" and pivots[1][0] == "-", "determinant trap")
        for k in range(1, 34):
            a = triple_slack(base**k, b)
            check((leading(a) == "+++") == (k >= 32), "integer cross-check")
            check(det(a) != 0, "integer nonsingularity")
    for n in (2, 3):
        for k in (31, 32):
            m = triple(base**k)
            reduced = shifted(mm(m, tr(m)), 1 - eliminate(n) / 16, 4)
            check((leading(reduced) == "+++") == (k == 32), "coupled boundary")
    check(leading(triple_slack(base**31, 1)) == "+++", "unweighted control")
    print("C2 PASS  transformed signs 26/30/8/1 and 25/31/8/1  first safe dwell 32")


def measurement_controls():
    hits = misses = 1
    check((Q(hits, hits + misses), 1 - Q(2*misses, hits + misses)) ==
          (Q(1, 2), 0), "counting units")
    t = (1, 2, 0)
    base = Observation(t, (0, 0, 1))
    for q, r in product(range(32), repeat=2):
        banks = tuple((x - (q << 3) - q - r) & 31 for x in range(32))
        check(sorted(banks) == list(range(32)), "fixed translation")
    for shift in range(32):
        o = Observation(t, tuple((x - shift) & 31 for x in base.y))
        check((base.H, base.delta, base.closed) == (o.H, o.delta, o.closed),
              "relabeling")
    print("Measurement controls PASS  paired counts and fixed relabelings")


def source_checks():
    root = Path(__file__).resolve().parent / "refs"
    if not root.is_dir():
        print("Local quotations SKIP  no reference directory")
        return
    anchors = {
        "continuum_pr101/pr101.diff": {
            74: "can entropy be considered a local artifact of the equilibrium principle then",
            96: "the boundary between what a system or observer can resolve and what is averaged out.",
        },
        "continuum_pr101/pr101_files/README.md": {
            3: "exploratory source",
            17: "the strongest proved statement, a counterexample, or the exact obstruction",
        },
        "continuum_pr101/sync4_verify/continuum_REPORT.md": {
            208: "the even lift",
            222: "If it is monotone, it is constant.",
            269: "Error or bug | Change of basis or ansatz | Dual or inverse view | Certificate",
        },
        "continuum_pr101/ship_work/physics0_draft/studies/finite-resolution-equilibrium/REPORT.md": {
            37: "the initial hidden part",
        },
        "orda_aska_portal/raw/sense_22_full.diff": {78: "1 - (2*M_13) / (H_13 + M_13)"},
        "orda_aska_portal/raw/kernels_51_full.diff": {3690: "(xs - (q << 3) - q - r) & 31"},
        "twopass_analytic/TWOPASS_ANALYTIC_THEOREMS.md": {
            4: "$R=U^{-1}DU$ and $M=RD$",
            213: "$J=KC+y^2AB$",
            318: "two disjoint windows",
            324: "$(7/3,7/3,49/18)$",
        },
        "ns388_gr390_frontier/NS388_GR390_ANALYTIC_FRONTIER.md": {
            33: "Commutation **also** requires",
            44: "transposed **whole** two-pass map",
            74: "The integer threshold is **32**.",
            101: "from the Schur margin",
            105: "925/112896",
            106: "-1891/1849600",
            191: "26, 30, 8, 1",
        },
    }
    for path, entries in anchors.items():
        lines = (root / path).read_text(encoding="utf-8").split("\n")
        for number, fragment in entries.items():
            check(number <= len(lines) and fragment in lines[number-1], f"{path}:{number}")
    print("Local quotations PASS ", sum(map(len, anchors.values())), "line anchors")


def main():
    finite_tests()
    observations = prefix_tests()
    planar_tests(observations)
    dwell_tests()
    measurement_controls()
    source_checks()
    print("PASS  exact finite synthesis  NO_FORCED_LINK")


if __name__ == "__main__":
    main()
