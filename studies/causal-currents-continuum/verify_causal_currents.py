"""Recompute the exact witnesses and emit canonical JSON."""
from fractions import Fraction as F
from math import prod
import json


class Checks:
    def __init__(self):
        self.total = 0
        self.killed = []

    def require(self, condition, label):
        if not condition:
            raise ValueError(label)
        self.total += 1

    def kill(self, name, mutant_survives):
        self.require(not mutant_survives, "survived: " + name)
        self.killed.append(name)


def matrix(*rows):
    return tuple(tuple(map(F, row)) for row in rows)


def diag(a, b):
    return matrix((a, 0), (0, b))


I = diag(1, 1)
Q = matrix((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
A = F(3, 20)


def transpose(x):
    return tuple(zip(*x, strict=True))


def dot(u, v):
    return sum((a*b for a, b in zip(u, v, strict=True)), F(0))


def mul(x, y):
    return tuple(tuple(dot(row, col) for col in transpose(y)) for row in x)


def apply(x, v):
    return tuple(dot(row, v) for row in x)


def add(x, y, scale=1):
    return tuple(tuple(a+scale*b for a, b in zip(u, v, strict=True))
                 for u, v in zip(x, y, strict=True))


def det(x):
    (a, b), (c, d) = x
    return a*d-b*c


def inv(x):
    (a, b), (c, d) = x
    t = det(x)
    if not t:
        raise ValueError("singular inverse")
    return matrix((d/t, -b/t), (-c/t, a/t))


def norm2(x):
    return sum(dot(row, row) for row in x)


def current(x):
    return norm2(add(mul(Q, x), mul(x, Q), -1))


def push(b, x):
    return mul(mul(b, x), transpose(b))


def pulse(x):
    return mul(x, inv(add(x, I, A)))


def undriven(check):
    check.require(mul(Q, transpose(Q)) == I and det(Q) == 1, "rotation")
    x = diag(100, 1)
    trace = []
    for t in range(6):
        u, v = x[0][0], x[1][1]
        value = current(x)
        check.require(value == F(32, 25)*(u-v)**2, "commutator formula")
        check.require(u > v >= 1-A, "invariant interval")
        if t:
            check.require(value < trace[-1], "strict decay")
        trace.append(value)
        x = pulse(x)
        check.require(x == diag(u/(u+A), v/(v+A)), "diagonal pulse")
    check.require(trace[0] == F(313632, 25), "initial current")
    check.require(trace[-1] == F(7585651084492800000000,
                                 2008394004806202552975962273881), "final current")
    ratio = trace[0] // trace[-1]
    check.require(ratio == 3321516486847, "decay factor")
    fixed = diag(1-A, 1-A)
    check.require(pulse(fixed) == fixed and current(fixed) == 0, "scalar fixed point")
    check.kill("split scalar", current(diag(1-A, 1-A+F(1, 100))) == 0)
    check.kill("wrong fixed point", pulse(I) == I)
    u, v, a = F(1, 10), F(1, 5), F(1, 2)
    after = v/(v+a)-u/(u+a)
    check.require(after == F(5, 42) > v-u, "small-coordinate expansion")
    check.require(current(diag(u, v)) < current(diag(u/(u+a), v/(v+a))),
                  "counterexample current")
    check.require(abs(1/u-1/v)*a == abs((u+a)/u-(v+a)/v), "reciprocal contraction")
    return dict(trace_sq=trace, decay_floor=ratio, fixed_current=current(fixed),
                expansion_gaps=[v-u, after])


def solve(rows):
    """Gauss-Jordan elimination of a nonsingular rational augmented system."""
    rows = [list(row) for row in rows]
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            raise ValueError("nonunique system")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j, row in enumerate(rows):
            if i != j:
                rows[j] = [x-row[i]*y for x, y in zip(row, rows[i], strict=True)]
    return tuple(row[-1] for row in rows)


def symmetric(v):
    a, b, c = v
    return matrix((a, b), (b, c))


def coords(x):
    return x[0][0], x[0][1], x[1][1]


def steady(d, forward, check):
    # K = S^{-1} satisfies K = C + A B K B^T.
    r = inv(d)
    b, c = (mul(Q, r), I) if forward else (mul(r, Q), push(r, I))
    basis = [symmetric(v) for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    cols = [coords(add(x, push(b, x), -A)) for x in basis]
    k = symmetric(solve(transpose(cols + [coords(c)])))
    s = inv(k)
    check.require(s[0][0] > 0 and det(s) > 0 and s == transpose(s), "positive definite")
    actual = push(Q, pulse(push(d, s))) if forward else push(d, pulse(push(Q, s)))
    check.require(actual == s, "nonlinear fixed point")
    return s


def driven(check):
    d = diag(2, F(1, 2))
    f, r = (steady(d, order, check) for order in (True, False))
    null = [steady(I, order, check) for order in (True, False)]
    delta = norm2(add(f, r, -1))
    check.require(delta > 0 and current(f) > 0 and current(r) > 0, "driven gap")
    check.require(null[0] == null[1] == diag(1-A, 1-A), "identity control")
    check.require(current(d) > 0 and current(diag(2, 2)) == 0, "linear order")
    scalar = diag(2, 2)
    check.require(push(Q, pulse(push(scalar, I))) != push(scalar, pulse(push(Q, I))),
                  "scalar scaling need not commute with nonlinear pulse")
    check.kill("erase drive", null[0] != null[1])
    check.kill("swap drive axes", push(Q, pulse(push(diag(F(1, 2), 2), f))) == f)
    return dict(forward=f, reverse=r, delta_sq=delta, currents_sq=[current(f), current(r)],
                null_delta_sq=norm2(add(*null, -1)))


def ring(p, q, expected, check):
    a, b, c = map(F, p)
    d, e, f = map(F, q)
    trees = b*c+d*e+d*c, c*a+e*f+e*a, a*b+f*d+f*b
    z = sum(trees)
    pi = tuple(t/z for t in trees)
    gamma = a*b*c/(d*e*f)
    j = (a*b*c-d*e*f)/z
    check.require((gamma, pi, j) == expected, "ring witness")
    check.require(min(pi) > 0 and sum(pi) == 1, "stationary probabilities")
    fw = (pi[0]*a, pi[1]*b, pi[2]*c)
    bw = (pi[1]*d, pi[2]*e, pi[0]*f)
    edges = tuple(x-y for x, y in zip(fw, bw))
    check.require(edges == (j,)*3, "edge currents")
    check.require(all(edges[i]-edges[i-1] == 0 for i in range(3)), "divergence")
    activity = [x+y for x, y in zip(fw, bw)]
    quadratic = sum((x-y)**2/(x+y) for x, y in zip(fw, bw))
    check.require(quadratic*sum(activity) >= 9*j*j, "activity bound")
    check.require((quadratic == 0) == (j == 0) == (gamma == 1), "cycle condition")
    return dict(gamma=gamma, pi=pi, loop=j, quadratic=quadratic)


def network(check):
    bb = diag(3, 4)
    bi = matrix((-2, -1), (-1, -3))
    ii = matrix((5, -2), (-2, 6))
    response = mul(inv(ii), transpose(bi))
    reduced = add(bb, mul(bi, response), -1)
    k = F(41, 26)
    check.require(reduced == matrix((k, -k), (-k, k)), "Schur matrix")
    check.kill("omit elimination", bb == reduced)
    bad = add(bb, mul(bi, mul(inv(matrix((6, -2), (-2, 6))), transpose(bi))), -1)
    check.kill("change interior pivot", apply(bad, (1, 1)) == (0, 0))
    for v in [(1, 0), (1, 1), (F(-3, 7), F(5, 2))]:
        i = apply(reduced, v)
        check.require(sum(i) == 0, "charge")
        u, w = (-x for x in apply(response, v))
        a, b = v
        energy = 2*(a-u)**2+(a-w)**2+(b-u)**2+3*(b-w)**2+2*(u-w)**2
        check.require(dot(v, i) == k*(a-b)**2 == energy >= 0, "Dirichlet energy")
    return dict(conductance=k, response=reduced)


def rejection(check):
    x = p = F(1)
    eps = F(1, 2)
    half = p-eps*x/2
    proposal = half-eps*(x+eps*half)/2
    changes = [(r*r-p*p)/2 for r in (proposal, -p)]
    check.require(changes == [F(-855, 2048), 0], "rejected energy")
    return changes


def barrier(r):
    mean = sum(r, F(0))/len(r)
    return tuple(min(F(0), x-mean) if x <= 0 else x-mean for x in r)


def horizons(check):
    u = matrix((F(3, 5),), (F(4, 5),))
    p = add(I, mul(u, transpose(u)), -1)
    x, y = (F(1), F(0)), (F(16, 25), F(-12, 25))
    check.require(det(p) == 0 and mul(p, p) == p, "projection")
    check.require(x != y and apply(p, x) == apply(p, y) == apply(p, (4, 4)) == y,
                  "projective collision")
    full = add(p, I, F(1, 25))
    check.require(det(full) != 0, "full rank control")
    check.kill("restore rank", apply(full, x) == apply(full, y))
    r = (F(0), F(0), F(-1, 2), F(-1, 2))
    s = tuple(t-F(1, 4) for t in r)
    check.require(r != s and barrier(r) == barrier(s) == (0, 0, F(-1, 4), F(-1, 4)),
                  "clamped collision")
    check.kill("change one coordinate", barrier((s[0]-1, *s[1:])) == barrier(r))
    fast = F(7, 3), F(-11, 5)
    other = fast[::-1]
    gate = diag(0, 0)
    check.require(fast != other and apply(gate, fast) == apply(gate, other) == (0, 0),
                  "gate collision")
    check.kill("open gate", apply(I, fast) == apply(I, other))
    return dict(projection=p, image=y, barrier_inputs=[r, s], barrier_image=barrier(s),
                proposals=[fast, other], gate_image=apply(gate, fast))


def main():
    check = Checks()
    db = ring((2, 3, 1), (3, 1, 2), (1, (F(3, 11), F(2, 11), F(6, 11)), 0), check)
    ness = ring((3, 2, 2), (1, 1, 1),
                (12, (F(7, 26), F(5, 13), F(9, 26)), F(11, 26)), check)
    check.kill("perturb balanced rate", prod((2, 3, 2)) == prod((3, 1, 2)))
    cert = dict(undriven=undriven(check), driven=driven(check), balanced=db,
                circulating=ness, network=network(check), rejection=rejection(check),
                horizons=horizons(check))
    check.require(len(set(check.killed)) >= 8, "mutation coverage")
    cert.update(total_checks=check.total, failures=0, mutants_killed=check.killed)
    print(json.dumps(cert, default=lambda x: f"{x.numerator}/{x.denominator}",
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
