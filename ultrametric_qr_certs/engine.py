"""Cross-check each integer field of the C stream against the rational implementation."""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from random import Random
from subprocess import run

from quantisation import Tree, gamma


def cases():
    rng = Random(8419)
    for xyz in product(range(4), repeat=3):
        yield Tree(2, 2), Q(1), xyz, [1, 2, 3, 4], [2, 1, 3, 4]

    # Exercise every pair on the four-leaf simplex with denominator two.
    small = [m for m in product(range(3), repeat=4) if sum(m) == 2]
    for mu, nu in product(small, repeat=2):
        yield Tree(2, 2), Q(1, 2), (3, 0, 1), mu, nu

    # Prefix masses just below and above 1/2 with denominator 2^55.
    mu = [0] * 32
    mu[0], mu[1], mu[16], mu[17] = 2**54 - 2, 1, 2**54, 1
    yield Tree(2, 5), Q(1), (0, 1, 16), mu, mu[16:] + mu[:16]

    # Probe both sides and exact ties across all cuts, including deep
    # discrepancies which leave coarser masses identical.
    for p, depth in ((2, 8), (3, 4), (5, 3)):
        tree = Tree(p, depth)
        n = tree.size
        for k in range(depth):
            mu = [rng.randrange(1, 2**31) for _ in range(n)]
            nu = mu.copy()
            nu[0] -= 1
            nu[n // p ** (k + 1)] += 1
            for sign in (-1, 0, 1):
                r = Q(1, p**k) + sign * Q(1, 2**55)
                xyz = tuple(rng.randrange(n) for _ in range(3))
                yield tree, r, xyz, mu, nu

    limit = 2**63 - 1
    yield Tree(2, 1), Q(2**64 - 1), (1, 0, 1), [limit, 0], [0, limit]
    bank = [rng.randrange(1, 256) for _ in range(10240)] + [0] * 6144
    yield Tree(2, 14), Q(1, 128), (0, 10239, 16383), bank, bank[1:] + bank[:1]


def line(fields):
    return (" ".join(map(str, fields)) + "\n").encode("ascii")


def fixture():
    rng = Random(2971)
    inputs, outputs = [], []
    for tree, r, (x, y, z), mu, nu in cases():
        n = tree.size
        # C uses the same payoff units. Differences can span all 32 bits.
        rows = [(rng.getrandbits(32), rng.getrandbits(32)) for _ in range(n)]
        if n == 2:
            rows = [(0, 1), (2**32 - 1, 0)]
        fields = [tree.p, n, r.numerator, r.denominator, x, y, z]
        for a, b, row in zip(mu, nu, rows, strict=True):
            fields.extend((a, b, *row))
        inputs.append(line(fields))

        total = sum(mu)
        a = tuple(Q(v, total) for v in mu)
        b = tuple(Q(v, total) for v in nu)
        cells = tree.cells(r)
        projected = tree.quantise(a, r)
        mass = [projected[c[0]] * total for c in cells]
        loss = max(max(col) - max(col[c[0]] for c in cells) for col in zip(*rows))
        bound = gamma(rows, cells)
        xy, yz, xz = (tree.distance(i, j) for i, j in ((x, y), (y, z), (x, z)))
        if xz > max(xy, yz) or loss > bound:
            raise ArithmeticError("invalid reference certificate")
        outputs.append(line([n * xy, n * yz, n * xz, n * tree.hat(a, b), bound, loss, *mass]))
    return len(inputs), line([len(inputs)]) + b"".join(inputs), b"".join(outputs)


def parity(executables):
    count, data, expected = fixture()
    # Keep the payload well formed apart from each deliberate fault.
    row = b" 1 1 0 1"
    header = b"1 2 2 1 1 0 1 1"
    invalid = (
        b"1 4 4 1 1 0 1 1" + row * 4, b"1 2 3 1 1 0 1 1" + row * 3,
        b"1 2 32768 1 1 0 1 1" + row * 32768,
        b"1 2 2 0 1 0 1 1" + row * 2, b"1 2 2 1 0 0 1 1" + row * 2,
        b"1 2 2 1 1 0 2 0" + row * 2, header + b" 1 0 0 0" + row,
        header + b" 9223372036854775807 9223372036854775807 0 1" + row,
        header + b" 1 1 4294967296 0" + row,
        b"1 2 2 18446744073709551617 1 0 1 1" + row * 2,
        header + b" 1 1 -1 0" + row, b"0 junk", data[:-4] + b"x",
    )
    if len(executables) != 2:
        raise ValueError("expected both C builds")
    for exe in executables:
        proc = run([exe], input=data, capture_output=True)
        if proc.returncode or proc.stderr or proc.stdout != expected:
            raise ArithmeticError(f"C parity failure ({proc.returncode}) {proc.stderr!r}")
        for bad in invalid:
            proc = run([exe], input=bad, capture_output=True)
            if proc.returncode != 1 or proc.stderr != b"Invalid certificate input\n":
                raise ArithmeticError(f"C input rejection failed ({proc.returncode}) {proc.stderr!r}")
    return dict(queries=count, malformed=len(invalid), sha256=sha256(expected).hexdigest())
