"""Exact prefix trees and finite expected-payoff games. Leaves are in prefix order."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod


def exact(x):
    if type(x) not in (int, Q):
        raise ValueError("expected an integer or Fraction")
    return x


def probability(mu, n):
    if len(mu) != n or any(exact(x) < 0 for x in mu) or sum(mu) != 1:
        raise ValueError("invalid probability vector")


def check_cover(cells, n):
    seen = set()
    for cell in cells:
        if not cell:
            raise ValueError("empty cell")
        for x in cell:
            if type(x) is not int or x < 0 or x >= n or x in seen:
                raise ValueError("invalid or repeated leaf")
            seen.add(x)
    if len(seen) != n:
        raise ValueError("missing leaf")


@dataclass(frozen=True)
class Tree:
    p: int
    depth: int

    def __post_init__(self):
        if type(self.p) is not int or self.p not in (2, 3, 5):
            raise ValueError("expected radix 2, 3 or 5")
        if type(self.depth) is not int or self.depth < 0:
            raise ValueError("invalid depth")

    @property
    def size(self):
        return self.p ** self.depth

    def distance(self, x, y):
        n = self.size
        if any(type(i) is not int or not 0 <= i < n for i in (x, y)):
            raise ValueError("invalid leaf")
        if x == y:
            return Q(0)
        # Remove suffix digits until the two prefixes coincide.
        while x != y:
            x //= self.p
            y //= self.p
            n //= self.p
        return Q(1, n)

    def cells(self, r, *, closed=False):
        """Open balls by default. The closed cut is for the joint modulus omega."""
        if exact(r) < 0 or (not closed and r == 0):
            raise ValueError("invalid radius")
        width = self.size
        for k in range(self.depth):
            d = Q(1, self.p ** k)
            if d < r or (closed and d == r):
                break
            width //= self.p
        return tuple(tuple(range(i, i + width)) for i in range(0, self.size, width))

    def validate(self, cells, r):
        check_cover(cells, self.size)
        if {frozenset(c) for c in cells} != {frozenset(c) for c in self.cells(r)}:
            raise ValueError("partition differs from the open ball cut")

    def quantise(self, mu, r):
        """Embed the pushforward back in X via each cell's least leaf."""
        probability(mu, self.size)
        out = [Q(0)] * self.size
        for c in self.cells(r):
            out[c[0]] = sum(mu[i] for i in c)
        return tuple(out)

    def hat(self, mu, nu):
        """Largest open cut with unequal masses, or zero for equal measures."""
        probability(mu, self.size)
        probability(nu, self.size)
        for k in range(self.depth):
            width = self.p ** (self.depth - k - 1)
            for start in range(0, self.size, width):
                block = slice(start, start + width)
                if sum(mu[block]) != sum(nu[block]):
                    return Q(1, self.p ** k)
        return Q(0)


def gamma(rows, cells):
    """Row x is the pure response at x against each pure opponent tuple."""
    if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("empty or ragged payoff matrix")
    check_cover(cells, len(rows))
    for row in rows:
        for value in row:
            exact(value)
    return max(max(col) - min(col) for cell in cells
               for col in zip(*(rows[x] for x in cell)))


def expectation(payoffs, profile):
    """Product extension of one player's table indexed by pure tuples."""
    return sum(value * prod(mu[x] for mu, x in zip(profile, point, strict=True))
               for point, value in payoffs.items())


class Game:
    """A complete table per player, with a common finite action space."""

    def __init__(self, tree, tables):
        self.tree = tree
        self.players = len(tables)
        if not self.players:
            raise ValueError("empty game")
        points = tuple(product(range(tree.size), repeat=self.players))
        self.tables = []
        for table in tables:
            if table.keys() != set(points):
                raise ValueError("expected every pure profile exactly once")
            self.tables.append({point: exact(table[point]) for point in points})

    def responses(self, i):
        """All opponent tuples in lexicographic order, own index omitted."""
        rows = [[] for _ in range(self.tree.size)]
        for point, value in self.tables[i].items():
            rows[point[i]].append(value)
        return rows

    def omega(self, i, r):
        # Closed product balls for the sup metric are Cartesian products.
        labels = {x: c[0] for c in self.tree.cells(r, closed=True) for x in c}
        ranges = {}
        for point, value in self.tables[i].items():
            key = tuple(labels[x] for x in point)
            lo, hi = ranges.get(key, (value, value))
            ranges[key] = min(lo, value), max(hi, value)
        return max(hi - lo for lo, hi in ranges.values())

    def certify(self, profile, r):
        """Reject a non-equilibrium of the restriction. Return sharp full gains."""
        if len(profile) != self.players:
            raise ValueError("wrong number of strategies")
        cells = self.tree.cells(r)
        reps = {c[0] for c in cells}
        for mu in profile:
            probability(mu, self.tree.size)
            if any(mass and x not in reps for x, mass in enumerate(mu)):
                raise ValueError("outside the restriction")

        result = []
        for i, table in enumerate(self.tables):
            current = expectation(table, profile)
            response = [0] * self.tree.size
            for point, value in table.items():
                response[point[i]] += value * prod(
                    mu[point[j]] for j, mu in enumerate(profile) if j != i)
            if max(response[x] for x in reps) != current:
                raise ValueError("profitable restricted deviation")
            bound = gamma(self.responses(i), cells)
            gain = max(response) - current
            modulus = self.omega(i, r)
            if not 0 <= gain <= bound <= modulus:
                raise ArithmeticError("regret certificate failed")
            result.append(dict(gain=gain, gamma=bound, omega=modulus))
        return result


def validate_cut(distances, cells, r):
    """Independent verifier for untrusted small finite metrics and partitions."""
    n = len(distances)
    if exact(r) <= 0 or not n or any(len(row) != n for row in distances):
        raise ValueError("invalid radius or distance table")
    check_cover(cells, n)
    label = {x: c[0] for c in cells for x in c}
    for x, y in product(range(n), repeat=2):
        d = exact(distances[x][y])
        if d < 0 or (d == 0) != (x == y) or d != distances[y][x]:
            raise ValueError("invalid distance")
        if (d < r) != (label[x] == label[y]):
            raise ValueError("wrong cut")
    for x, y, z in product(range(n), repeat=3):
        if distances[x][z] > max(distances[x][y], distances[y][z]):
            raise ValueError("strong triangle violated")
