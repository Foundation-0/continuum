"""Independent finite checks for paths, triangle incidence, signs and margins."""

import hashlib
import json
from fractions import Fraction as Q


checks = 0


def require(condition, context):
    global checks
    checks += 1
    if not condition:
        raise ValueError(context)


def digest(data):
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def changes(row):
    return sum(a != b for a, b in zip(row, row[1:]))


def paths():
    counts = {}
    deltas = set()
    for n in (*range(1, 11), 16, 32, 64, 128):
        masks = (range(1 << (n + 1)) if n <= 10 else
                 [int(digest([n, i]), 16) for i in range(64)])
        for mask in masks:
            row = [(mask >> i) & 1 for i in range(n + 1)]
            before = changes(row)
            require(before % 2 == (row[0] != row[-1]), "endpoint parity")
            if row[0] != row[-1]:
                require(before > 0, "missing seam")
            for k in range(n + 1):
                row[k] ^= 1
                delta = changes(row) - before
                row[k] ^= 1
                if k in (0, n):
                    require(abs(delta) == 1, "endpoint flip")
                else:
                    require(delta in (-2, 0, 2), "interior flip")
                    deltas.add(delta)
        for m in range(n):
            row = [int(i > m) for i in range(n + 1)]
            require(changes(row) == 1, "single transition")
            require(changes(row[:m+1]) + changes(row[m+1:]) == 0, "deleted edge")
            require(Q(row[m+1] - row[m]) / Q(1, n) == n, "step slope")
        counts[str(n)] = len(masks)
    require(deltas == {-2, 0, 2}, "sharpness")
    points = [(Q(i, 30), i >= 20) for i in (*range(11), *range(20, 31))]
    slope = max(abs(a-b) / abs(x-y) for x, a in points for y, b in points if x != y)
    require(slope == 3, "separated components")
    return {"labelings": counts, "interior_deltas": sorted(deltas), "gap_slope": str(slope)}


def mesh(n):
    vertices = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    triangles = []
    for i, j in vertices:
        if i+j < n:
            triangles.append(((i, j), (i+1, j), (i, j+1)))
        if i+j+1 < n:
            triangles.append(((i+1, j+1), (i+1, j), (i, j+1)))
    require(len(triangles) == n*n, "triangle count")
    incidence = {}
    for triangle in triangles:
        for a, b in zip(triangle, triangle[1:] + triangle[:1]):
            edge = tuple(sorted((a, b)))
            incidence[edge] = incidence.get(edge, 0) + 1
    for (a, b), multiplicity in incidence.items():
        outer = (a[0] == b[0] == 0 or a[1] == b[1] == 0 or sum(a) == sum(b) == n)
        require(multiplicity == (1 if outer else 2), "edge multiplicity")
    return vertices, triangles, incidence


def weights(n, v):
    return (n-sum(v), *v)


def allowed(n, v):
    return [r for r, w in enumerate(weights(n, v)) if w]


def winner(scores):
    return max(range(3), key=scores.__getitem__)


def colorings(n, vertices):
    options = {v: allowed(n, v) for v in vertices}
    if n <= 3:
        size = 1
        for choices in options.values():
            size *= len(choices)
        for index in range(size):
            color = {}
            for v, choices in options.items():
                index, digit = divmod(index, len(choices))
                color[v] = choices[digit]
            yield color
        return
    for scales in ((1, 1, 1), (3, 2, 1), (2, 5, 9)):
        yield {v: winner([a*b for a, b in zip(weights(n, v), scales)]) for v in vertices}
    for seed in range(8):
        yield {v: choices[int(digest([seed, n, v]), 16) % len(choices)]
               for v, choices in options.items()}


def census(triangles, incidence, color):
    doors = {(a, b): {color[a], color[b]} == {0, 1} for a, b in incidence}
    bulk = sum(doors[e] for e in incidence if incidence[e] == 2)
    outer = sum(doors[e] for e in incidence if incidence[e] == 1)
    pan = total = 0
    for triangle in triangles:
        colors = [color[v] for v in triangle]
        rainbow = len(set(colors)) == 3
        count = colors.count(0) * colors.count(1)
        require(count == 1 if rainbow else count in (0, 2), "local door count")
        pan += rainbow
        total += count
    require(total == outer + 2*bulk, "incidence identity")
    require(pan % 2 == outer % 2, "boundary parity")
    return pan, outer


def margin(p):
    a, b, _ = sorted(p, reverse=True)
    return a-b


def distance(p, r):
    return sum(abs(a-b) for a, b in zip(p, r))


def margins(n, vertices, incidence):
    points = {v: tuple(Q(x, n) for x in weights(n, v)) for v in vertices}
    jumps = stable = 0
    for a, b in incidence:
        p, r = points[a], points[b]
        d = distance(p, r)
        require(d == Q(2, n), "mesh L1 length")
        require(abs(margin(p)-margin(r)) <= d, "top-two margin")
        require(abs((p[0]-p[1])-(r[0]-r[1])) <= d, "signed margin")
        if winner(p) != winner(r):
            jumps += 1
            require(1/d == Q(n, 2), "unit jump slope")
        if d < max(margin(p), margin(r)):
            stable += 1
            require(winner(p) == winner(r), "label stability")
    return {"edges": len(incidence), "jumps": jumps, "stable_pairs": stable}


def grids():
    results = {}
    for n in (1, 2, 3, 4, 8, 16, 24):
        vertices, triangles, incidence = mesh(n)
        histogram = {}
        for color in colorings(n, vertices):
            require(all(color[v] in allowed(n, v) for v in vertices), "boundary rule")
            pan, outer = census(triangles, incidence, color)
            bottom = changes([color[i, 0] for i in range(n+1)])
            require(bottom == outer and bottom % 2 == 1, "bottom doors")
            require(pan >= 1 and pan % 2 == 1, "rainbow parity")
            histogram[str(pan)] = histogram.get(str(pan), 0) + 1
        results[str(n)] = {"rainbow_histogram": histogram, **margins(n, vertices, incidence)}
        if n == 2:
            broken = {v: 0 if v == (0, 0) else 1 if v == (2, 0) else 2 for v in vertices}
            violations = [v for v in vertices if broken[v] not in allowed(n, v)]
            require(violations == [(1, 0)], "single violation")
            require(census(triangles, incidence, broken) == (0, 0), "broken boundary")
    return results


def det(m):
    a, b, c, d = m
    return a*d-b*c


def walls():
    results = {}
    for name, a, b, root in (
        ("half", (1, 0, 0, 1), (1, 0, 0, -1), Q(1, 2)),
        ("three_fifths", (5, 2, 0, 3), (1, 4, 0, -2), Q(3, 5)),
        ("irrational", (1, 0, 0, 1), (1, 1, 2, 1), None),
    ):
        def value(t):
            return det([(1-t)*x + t*y for x, y in zip(a, b)])

        require(det(a) > 0 > det(b), "orientation")
        if root is not None:
            require(value(root) == 0, "specified root")
        hits = []
        for q in (1, 2, 3, 5, 10, 31, 100, 1000):
            values = [det([(q-i)*x + i*y for x, y in zip(a, b)]) for i in range(q+1)]
            for i, z in enumerate(values):
                require(z == q*q*value(Q(i, q)), "cleared determinant")
            require(changes([z > 0 for z in values]) % 2 == 1, "sign parity")
            i = next(i for i in range(q) if values[i] > 0 >= values[i+1])
            lo, hi = Q(i, q), Q(i+1, q)
            require(abs(int(value(lo) > 0)-int(value(hi) > 0))/(hi-lo) == q, "wall slope")
            if 0 in values:
                hits.append(q)
            require((0 in values) == (root is not None and q % root.denominator == 0),
                    "singular sample")
            for depth in range(12):
                mid = (lo+hi)/2
                if value(mid) > 0:
                    lo = mid
                else:
                    hi = mid
                require(value(lo) > 0 >= value(hi), "nested bracket")
                require(hi-lo == Q(1, q*2**(depth+1)), "bracket width")
        results[name] = {"singular_meshes": hits, "last_bracket": [str(lo), str(hi)]}
    require(all(det((100+i, 0, 0, 100+i)) > 0 for i in range(101)), "positive path")
    return results


def hard_jumps():
    slopes = {}
    for n in (1, 2, 3, 10, 100, 10000, 10**12):
        p = (Q(1, 2), Q(1, 2), 0)
        r = (Q(n-1, 2*n), Q(n+1, 2*n), 0)
        d = distance(p, r)
        require(sum(p) == sum(r) == 1 and min(r) >= 0, "simplex")
        require(d == Q(1, n) == abs(margin(p)-margin(r)), "sharp soft bound")
        jump = abs((1-2*winner(p)) - (1-2*winner(r)))
        require(jump == 2 and jump/d == 2*n, "hard jump")
        slopes[str(n)] = str(jump/d)
    return slopes


def main():
    cert = {"paths": paths(), "grids": grids(), "walls": walls(), "hard_slopes": hard_jumps()}
    cert.update(checks=checks, failures=0)
    cert["cert_sha256"] = digest(cert)
    with open("BOUNDARY_LEAKAGE_CERT.json", "w", encoding="utf-8", newline="\n") as out:
        json.dump(cert, out, sort_keys=True, indent=2)
        out.write("\n")
    print(f"checks={checks} failures=0 cert_sha256={cert['cert_sha256']}")


if __name__ == "__main__":
    main()
