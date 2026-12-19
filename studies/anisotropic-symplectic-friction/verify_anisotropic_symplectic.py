"""Exact regression witnesses for companion dynamics and the harmonic oscillator."""

from fractions import Fraction as F
import hashlib
import json


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def rational(value):
    return f"{value.numerator}/{value.denominator}"


class Checks:
    def __init__(self):
        self.counts = {}

    def __call__(self, name, condition):
        if not condition:
            raise ArithmeticError(name)
        self.counts[name] = self.counts.get(name, 0) + 1


def apply(matrix, state):
    x, y = state
    return tuple(a * x + b * y for a, b in matrix)


def det(matrix):
    (a, b), (c, d) = matrix
    return a * d - b * c


def companion(u, b):
    return ((1 - u + b, -b), (1, 0))


def jury(check):
    count = 0
    for k in (F(1), F(1, 2), F(64), F(100), F(7, 3)):
        for step in (F(1, 64), F(1, 32), F(1, 16), F(3, 7), F(1, 100)):
            for b in (F(-2), F(-1), F(-1, 2), F(0), F(1, 4), F(1, 2),
                      F(3, 4), F(49, 64), F(15, 16), F(1), F(2)):
                u = k * step
                matrix = companion(u, b)
                t = matrix[0][0]
                d = det(matrix)
                check("determinant", d == b)
                check("endpoints", 1 - t + d == u and 1 + t + d == 2 * (1 + b) - u)
                stable = abs(d) < 1 and 1 - t + d > 0 and 1 + t + d > 0
                check("jury", stable == (b < 1 and 0 < u < 2 * (1 + b)))
                count += stable
    return count


def trajectory(k, step, drag, n):
    x = old = (F(1), F(1))
    yield x
    for _ in range(n):
        force = apply(k, x)
        new = tuple(a - step * f + b * (a - c)
                    for a, c, f, b in zip(x, old, force, drag))
        old, x = x, new
        yield x


def loss(k, x):
    return sum(a * b for a, b in zip(x, apply(k, x)))


def friction(check):
    rows = []
    for root in (4, 8, 10):
        kappa = root ** 2
        k = ((1, 0), (0, kappa))
        s = F(1, root)
        u = s * s
        d = 1 - u
        critical = (1 - s) ** 2
        check("critical", (d + critical) ** 2 == 4 * critical)
        x = (critical, critical + d)
        y = (d, F(0))
        check("exact_stop", apply(companion(u, critical), x)[0] == 0
              and apply(companion(1, 0), y)[0] == 0)
        for b in [F(i, 16) for i in range(-16, 33)] + [critical, critical / 2]:
            a = apply(companion(u, b), x)[0]
            c = apply(companion(1, b), y)[0]
            check("uniform_bound", 2 * (a*a + c*c) == (d*critical)**2 + (a-c)**2
                  and (d*critical)**2 > 0)
        path = list(trajectory(k, u, (critical, 0), 25))
        for _, transverse in path[1:]:
            check("deadbeat", transverse == 0)
        base = loss(k, path[-1])
        ratios = {}
        for label, drag in (("critical", (critical, critical)), ("zero", (0, 0)),
                            ("half", (F(1, 2), F(1, 2))), ("swapped", (0, critical))):
            end = list(trajectory(k, u, drag, 25))[-1]
            ratio = loss(k, end) / base
            check("finite_comparison", ratio > 1)
            ratios[label] = rational(ratio)
        rows.append(dict(kappa=kappa, critical=rational(critical), ratios=ratios,
                         loss_25=rational(base), min_squared_norm=rational((d*critical)**2 / 2)))
    k = ((1, 0), (0, 64))
    for b, pattern in ((0, (1, -1)), (1, (1, -1, -1, 1))):
        for n, (_, y) in enumerate(trajectory(k, F(1, 32), (0, b), 30)):
            check("marginal", y == pattern[n % len(pattern)])
    for n, (x, _) in enumerate(trajectory(k, F(1, 40), (0, 0), 30)):
        check("slow_mode", x == F(39, 40)**n)
    return rows


def rotation(check):
    q = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    qt = tuple(zip(*q))
    drag = F(49, 64)
    for k in (1, 64):
        for v in ((1, 0), (0, 1), (2, -3)):
            a, b = apply(q, v)
            check("orthogonal", apply(qt, (a, b)) == v)
            force = apply(qt, (a, k*b))
            check("equal_curvature", (force == v) == (k == 1))
            aligned = apply(qt, (drag*a, 0))
            check("restored_drag", apply(q, aligned) == (drag*a, 0))
            check("axis_mixing", apply(q, (drag*v[0], 0)) != (drag*a, 0))
    tilted = ((F(65, 2), F(-63, 2)), (F(-63, 2), F(65, 2)))
    k = ((1, 0), (0, 64))
    def final(matrix):
        return loss(matrix, list(trajectory(matrix, F(1, 64), (drag, 0), 25))[-1])
    ratio = final(tilted) / final(k)
    check("rotated_loss", ratio > 1)
    return rational(ratio)


def verlet(h, k, state):
    q, p = state
    half = p - h*k*q/2
    q = q + h*half
    return q, half - h*k*q/2


def energy(k, state):
    q, p = state
    return p*p + k*q*q


def oscillator(check):
    rows = []
    for h, w in ((F(1, 2), F(1)), (F(-2, 3), F(3, 2)), (F(0), F(1)),
                 (F(1), F(0)), (F(2), F(1)), (F(5, 2), F(1))):
        k = w*w
        shadow = k*(1 - h*h*k/4)
        factor = 1 + h*h*k
        check("area", det((verlet(h, k, (1, 0)), verlet(h, k, (0, 1)))) == 1)
        check("cutoff", (shadow > 0) == (w != 0 and abs(h*w) < 2))
        start = (F(1), F(2, 3))
        state = explicit = implicit = start
        for n in range(1, 41):
            q, p = verlet(h, k, state)
            a, b = verlet(h, k, (q, -p))
            check("reversal", (a, -b) == state)
            state = q, p
            check("shadow", energy(shadow, state) == energy(shadow, start))
            if h*w == 2:
                check("boundary_shear", q == (-1)**n * (start[0] - n*h*start[1]))
            x, y = explicit
            explicit = x + h*y, y - h*k*x
            x, y = implicit
            implicit = (x + h*y)/factor, (y - h*k*x)/factor
            check("explicit", energy(k, explicit) == factor**n * energy(k, start))
            check("implicit", energy(k, implicit)*factor**n == energy(k, start))
        if abs(h*w) > 2:
            check("unstable", abs(q) > 1000)
        rows.append(dict(h=rational(h), omega=rational(w), stiffness=rational(shadow),
                         state_40=list(map(rational, state)), factor=rational(factor)))
    return rows


def main():
    check = Checks()
    cert = dict(stable_cases=jury(check), friction=friction(check),
                rotated_ratio=rotation(check), oscillators=oscillator(check))
    cert.update(counts=check.counts, checks=sum(check.counts.values()), failures=0)
    cert["cert_sha256"] = hashlib.sha256(canonical(cert)).hexdigest()
    with open("ANISOTROPIC_SYMPLECTIC_CERT.json", "w", encoding="ascii") as output:
        json.dump(cert, output, sort_keys=True, indent=2)
        output.write("\n")
    for key in ("checks", "failures", "cert_sha256"):
        print(f"{key.upper()}={cert[key]}")


if __name__ == "__main__":
    main()
