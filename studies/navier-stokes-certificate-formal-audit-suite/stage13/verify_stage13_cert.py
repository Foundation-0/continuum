#!/usr/bin/env python3
"""CPU signed-front certificate and small rational box replay. No nsorbit imports.

Default: T0 checks and synthetic suite. --box FILE: symmetric interval family
with fixed cross terms and last b coordinates free. See the accompanying report.
"""
import ast
import hashlib
import json
from itertools import product
import sys
import tomllib
from fractions import Fraction as Q
from pathlib import Path
from math import lcm

ZERO = Q(0)
BITS = 90
SHIFT = Q(round(Q(1 << 116, 10**19)), 1 << 116)
SOURCE = '975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142'


def require(ok, message):
    if not ok:
        print(message, file=sys.stderr)
        raise SystemExit(1)


def read_constants():
    import os
    repo_base = os.environ.get("NS_REPO_BASE")
    if not repo_base:
        # Standalone mode: use assumed hardcoded T0 constants.
        return dict(c=Q(3, 50), tau=400, t=1000, c_mu=Q(1, 10), mu=1, k=48, m=19)
    base = Path(repo_base)
    repo = base
    src = repo / 'navier-stokes/certificate/nsorbit'
    old = src
    for folder in (src,):
        files = {str(f.relative_to(folder)): f.read_bytes() for f in folder.rglob('*')
                 if f.suffix in ('.cu', '.cuh', '.py')}
        lines = sorted(hashlib.sha256(b).hexdigest() + '\n' for b in files.values())
        require(len(files) == 153 and hashlib.sha256(''.join(lines).encode()).hexdigest() == SOURCE,
                'T0 source drift')
        if folder == src:
            first = files
        else:
            require(files == first, 'source paths differ')

    def assignments(file):
        data = first[file].decode()
        return {node.targets[0].id: ast.get_source_segment(data, node.value)
                for node in ast.parse(data).body if isinstance(node, ast.Assign)
                and isinstance(node.targets[0], ast.Name)}

    def rational(text):
        node = ast.parse(text, mode='eval').body
        require(isinstance(node, ast.Call) and node.func.id == 'Fraction'
                and not node.keywords and 1 <= len(node.args) <= 2
                and all(type(a.value) is int for a in node.args), 'bad rational token')
        return Q(*(a.value for a in node.args))

    constants = assignments('checks/clauses.py')
    params = ast.parse(constants['INSTANCE_VALUES'], mode='eval').body
    vals = {k.value: rational(ast.unparse(v)) for k, v in zip(params.keys, params.values, strict=True)}
    require(vals == dict(c=Q(3, 50), tau=400, t=1000, c_mu=Q(1, 10), mu=1, k=48, m=19)
            and rational(constants['WEIGHT_MAX']) == Q(39, 50), 'wrong theorem constants')
    ca = assignments('count/assembly.py')
    cc = assignments('count/count.py')
    num = assignments('elimination/numeric.py')
    require(ca['SHIFT'] == assignments('count/tree_stage.py')['SHIFT'] == '1e-19'
            and ca['SHIFT_MAX'] == cc['SHIFT_MAX'] == '1e-15'
            and ca['RETRY_FACTOR'] == cc['RETRY_FACTOR'] == '10 ** 4'
            and ca['GROUP_BOUNDS'] == '[0, 1]' and cc['ENVELOPE_MARGIN'] == 'Q(1, 2 ** 19)'
            and cc['PI_BELOW'] == 'Q(314159265358979, 10 ** 14)'
            and num['BITS'] == str(BITS) and num['SHIFT_STEP'] == '100.0'
            and num['LARGEST_MARGIN'] == '19', 'bad shift or precision')
    # This binade has ulp 2^-116.
    require(Q(1, 1 << 64) <= SHIFT < Q(1, 1 << 63)
            and abs(SHIFT - Q(ca['SHIFT'])) < Q(1, 1 << 117), 'bad binary64 shift')
    for file, need in {
        'checks/clauses.py': ('copies == 0', 'Fraction(70568)', 'Fraction(152642)',
                              '(n - k <= 65536 or k >= 5723) and n < 2 ** 18'),
        'elimination/factor.py': ('pass_rows_x=65536', '0 < k <= min(n, 65536)',
                                  'sur[:k] < delta', 'bits=90, delta=1e-21, block=512'),
        'cells/leaf_setup.py': ('l_star: int = 78',),
        'cells/elimination.py': ('eps < 1e-17', 'n_rows < 8192', '0 <= excess < 2. ** -20'),
        'count/count.py': ('final["n_neg"] == final["b"] == final["b_index"] == index_summary["b"]',
                           'H.shape == L.shape == (2 * k, 2 * k)'),
        'final.py': ('count["n_neg"] == count["b"] == count["b_independent"] >= k',),
    }.items():
        require(all(value in first[file].decode() for value in need), file)
    audit = repo / 'navier-stokes-certificate-audit/LIMITS.md'
    require('l = 0 to 78, so 79 blocks' in audit.read_text(), 'block count')
    listing = tomllib.loads((repo / 'navier-stokes-certificate-julia/status/stages.toml').read_text())
    summary = {s['id']: tuple(sum(p[key] for p in s['part']) for key in ('proved', 'conditions'))
               for s in listing['stage']}
    require(summary['13'] == (0, 64) and tuple(map(sum, zip(*summary.values()))) == (328, 866)
            and sum(summary[str(i)][1] for i in range(7, 15)) == 524, 'stage counts')
    return vals


def matrix(n):
    return [[ZERO] * n for _ in range(n)]


def symmetric(a):
    n = len(a)
    return all(len(r) == n for r in a) and all(
        a[i][j] == a[j][i] for i in range(n) for j in range(i))


def power_scale(a, e):
    return [[v * Q(2) ** (e[i] + e[j]) if v else ZERO for j, v in enumerate(row)]
            for i, row in enumerate(a)]


def grid(x, bits):
    if bits is None:
        return x
    m = 1 << bits
    return Q(round(x * m), m)


class Reject(Exception):
    """A failed sufficient test alone says nothing about the PDE."""


def propose(a, k, shift, bits):
    """Untrusted. Compute rational LDL, then quantize columns, weights and separator."""
    z = [row[:] for row in a]
    n = len(z)
    cols = []
    for j in range(k):
        d = z[j][j] - shift
        if not d:
            raise Reject('zero pivot')
        support = [i for i in range(j + 1, n) if z[i][j]]
        col = {i: z[i][j] / d for i in support}
        for i in support:
            for l in support:
                z[i][l] -= col[i] * z[j][l]
        col[j] = Q(1)
        cols.append((grid(d, bits), {i: grid(v, bits) for i, v in col.items()}))
    return cols, [[grid(v, bits) for v in r[k:]] for r in z[k:]]


def replay(a, k, shift, cols, tail):
    """Recompute the entire signed Gram identity and its row debts."""
    n = len(a)
    if not (0 < k <= n and shift > 0 and symmetric(a) and len(cols) == k
            and len(tail) == n-k and symmetric(tail)):
        raise Reject('front shape')
    res = [r[:] for r in a]
    for j in range(k):
        res[j][j] -= shift
    for d, col in cols:
        if not d or any(not 0 <= i < n for i in col):
            raise Reject('bad signed column')
        for i, u in col.items():
            for j, v in col.items():
                res[i][j] -= d * u * v
    for i, row in enumerate(tail, k):
        for j, v in enumerate(row, k):
            res[i][j] -= v
    loss = [sum(map(abs, row), ZERO) for row in res]
    if max(loss[:k]) >= shift:
        raise Reject('pivot residual')
    out = [r[:] for r in tail]
    for i, debt in enumerate(loss[k:]):
        out[i][i] -= debt
    return out, sum(d < 0 for d, _ in cols), shift - max(loss[:k]), max(loss)


def free_slice(a, b):
    """Check -A_ff PSD. A zero diagonal forces a zero row in a PSD matrix."""
    z = [[-v for v in r[len(a)-b:]] for r in a[len(a)-b:]]
    strict = True
    for i in range(b):
        d = z[i][i]
        if d < 0 or (not d and any(z[i][i+1:])):
            raise Reject('free plane')
        if not d:
            strict = False
            continue
        nz = [j for j in range(i+1, b) if z[i][j]]
        for j in nz:
            for l in nz:
                z[j][l] -= z[j][i] * z[i][l] / d
    return strict


def envelope(a, upper, b):
    n = len(a)
    if not (n and 0 <= b <= n and len(upper) == n and symmetric(a) and symmetric(upper)
            and all((x <= y if i == j else x == y)
                    for i in range(n) for j, (x, y) in enumerate(zip(a[i], upper[i])))):
        raise Reject('bad diagonal interval')
    return free_slice(upper, b)


def sweep(a, b, sizes, shift=SHIFT, bits=BITS):
    """Each early block owns its pivot rows. Shared columns go to the root."""
    if not sizes or sum(sizes) != len(a) or min(sizes) <= 0:
        raise Reject('pivot coverage')
    nneg, start, gap, worst = 0, 0, shift, ZERO
    work = [r[:] for r in a]
    for k in sizes:
        piv = list(range(start, start+k))
        keep = [i for i in range(start+k, len(a)) if any(work[i][j] for j in piv)]
        ix = piv + keep
        f = [[work[i][j] if i < start+k or j < start+k else ZERO for j in ix] for i in ix]
        s, count, slack, maximum = replay(f, k, shift, *propose(f, k, shift, bits))
        for i, ii in enumerate(keep):
            for j, jj in enumerate(keep):
                work[ii][jj] += s[i][j]
        start += k
        nneg += count
        gap, worst = min(gap, slack), max(worst, maximum)
    if nneg != b:
        raise Reject('signed count')
    return gap, worst


def safe_shift(a):
    """Finite fallback for arbitrary rational symmetric matrices, including nullity."""
    d = lcm(*(x.denominator for row in a for x in row))
    m = max(1, max(abs(int(x*d)) for row in a for x in row))
    return min(SHIFT, Q(1, 2*d*(len(a)*m)**(len(a)-1)))


def naive(a, u, n):
    """Natural symmetric interval LDL in the given order. Endpoints are exact."""
    t = [[(a[i][j], u[i][j]) for j in range(n)] for i in range(n)]
    for j in range(n-1):
        if t[j][j][0] <= 0:
            return t[j][j]
        for r in range(j+1, n):
            for c in range(j+1, n):
                terms = [x*y/z for x in t[r][j] for y in t[j][c] for z in t[j][j]]
                lo, hi = t[r][c]
                t[r][c] = lo - max(terms), hi - min(terms)
    return t[-1][-1]


def build(h, g, a, values):
    k = int(values['k'])
    z = matrix(12 + 2*k + 3)
    grade = [-g, 0, g]*4 + [g]*k + [-g]*k + [0]*3
    pi_min = Q(314159265358979, 10**14)
    require(1 >= values['c'] * values['mu']**2/(4*pi_min)
            and Q(1, 8192) >= 1/(4*pi_min*values['t']), 'global leaf')
    for i in range(k):
        x, y = 12+i, 12+k+i
        z[x][x], z[y][y] = Q(-1), -Q(1, 8192)
        z[x][x] += 3
        z[x][y] = z[y][x] = Q(1, 4)
    for j in range(108, 111):
        z[j][j] = -Q(1, 8)
    for i, (port, sign) in enumerate(((108, 1), (108, 1), (110, -1), (109, 1))):
        if i != 1:
            z[12+i][port] = z[port][12+i] = Q(sign, 8)
        mat = [[a, Q(1), Q(1)], [Q(1), 2+h, Q(2)], [Q(1), Q(2), 2+h]]
        for l, row in enumerate(mat):
            r = 3*i+l
            z[r][3*i:3*i+3] = row
            for c, v in ((12+i, 1), (60+i, 1), (port, sign)):
                z[r][c] = z[c][r] = Q(v, 32 if l == 0 else 16)
    return power_scale(z, grade), [-e for e in grade]


def robust(a, upper, b, sizes):
    """Decide a symmetric entry box. Off-diagonal uncertainty is slaved only.

    Only signs incident on uncertain off-diagonals matter. The two opposite
    sign vectors give the same vertex. See the common Schur lower bound proof.
    """
    n = len(a)
    if not (0 <= b <= n and n and n == len(upper) and symmetric(a) and symmetric(upper)):
        raise Reject('invalid symmetric family')
    edges = []
    for i in range(n):
        for j in range(i+1):
            if a[i][j] > upper[i][j]:
                raise Reject('inverted interval')
            if a[i][j] != upper[i][j] and i != j:
                if i >= n-b:
                    raise Reject('uncertain cross or free off-diagonal')
                edges.append((i, j))
    strict = free_slice(upper, b)
    active = sorted({v for edge in edges for v in edge})
    minimum, maximum, count, exact = None, ZERO, 0, 0
    for bits in product((0, 1), repeat=max(0, len(active)-1)):
        sides = dict(zip(active, (0, *bits)))
        corner = [r[:] for r in a]
        for i, j in edges:
            if sides[i] != sides[j]:
                corner[i][j] = corner[j][i] = upper[i][j]
        try:
            gap, loss = sweep(corner, b, sizes)
        except Reject:
            try:
                gap, loss = sweep(corner, b, sizes, safe_shift(corner), None)
            except Reject as err:
                raise Reject(f'corner {sides}: {err}') from err
            exact += 1
        count += 1
        minimum = gap if minimum is None else min(minimum, gap)
        maximum = max(maximum, loss)
    return count, exact, strict, minimum, maximum


def offdiagonal_test():
    for b in (1, 2):
        n = 3+b
        low, high = matrix(n), matrix(n)
        for f, value in ((low, Q(3, 4)), (high, Q(5, 4))):
            for i in range(3):
                for j in range(3):
                    f[i][j] = Q(3, 2) - int(i == 0) if i == j else value
            f[0][3] = f[3][0] = Q(1)
            f[3][3] = Q(-1)
        count, _, strict, bound, _ = robust(low, high, b, [1, n-1])
        require(count == 4 and bound > Q(1, 2**64) and strict == (b == 1), 'interval vertices')
        if b == 1:
            # The slaved leading block kills (-3,1,1), coupled to the border.
            require([r[0]*(-3)+r[1]+r[2] for r in low] == [0, 0, 0, -3], 'null coupling')
            for bits in (90, 180):
                try:
                    sweep(low, b, [n], SHIFT, bits)
                except Reject as err:
                    require(str(err) == 'pivot residual', 'unexpected precision test')
                else:
                    raise SystemExit(1)
            require(sweep(low, b, [n], SHIFT, 192)[1] < Q(1, 2**70), 'refinement')
            order = [3, 0, 1, 2]
            reordered = [[low[i][j] for j in order] for i in order]
            require(sweep(reordered, b, [n])[1] < Q(1, 2**90), 'border-first pivot')
        # The row-charged Schur block is all ones, rank one.
        for i in range(3):
            for j in range(3):
                charged = (low[i][j]+high[i][j])/2 - Q(int(i == j), 2)
                require(charged + low[i][3]*low[j][3] == 1, 'row loss')
        # Enlarge one off-diagonal beyond 3/2. A bad vertex is attainable.
        high[0][1] = high[1][0] = Q(7, 4)
        try:
            robust(low, high, b, [n])
        except Reject as err:
            require('signed count' in str(err), 'unexpected corner rejection')
        else:
            raise SystemExit(1)


def check_examples():
    a, u = [[Q(1), Q(1)], [Q(1), Q(3, 2)]], [[Q(2), Q(2)], [Q(2), Q(5, 2)]]
    require(naive(a, u, 2) == (Q(-5, 2), Q(2)), 'shared-parameter counterexample')
    for m in (a, u):
        require(m[0][1] - m[0][0] == 0 and m[1][1]-2*m[0][1]+m[0][0] == Q(1, 2), 'shear')
    null = [[Q(1), ZERO], [ZERO, ZERO]]
    require(not envelope(null, null, 1) and sweep(null, 1, [2], safe_shift(null), None)[0] > 0,
            'nonpositive slice')
    # Real and imaginary coordinates grouped separately.
    herm = [[Q(v) for v in row] for row in
            ((2, 0, 0, -1), (0, -1, 1, 0), (0, 1, 2, 0), (-1, 0, 0, -1))]
    require(sweep(herm, 2, [4])[0] > 0, 'complex multiplicity')
    # Reject a forged pair of signs even though the total count is unchanged.
    factors, sep = propose(herm, 4, SHIFT, BITS)
    forged = [(-d if j < 2 else d, col) for j, (d, col) in enumerate(factors)]
    try:
        replay(herm, 4, SHIFT, forged, sep)
    except Reject as ex:
        require(str(ex) == 'pivot residual', 'unexpected rejection')
    else:
        raise SystemExit(1)


def suite():
    v = read_constants()
    check_examples()
    offdiagonal_test()
    digest, blocked = hashlib.sha256(), 0
    sizes = [3]*4 + [99]
    b = int(v['k']) + 1 + 2
    for p, g in ((1, 0), (20, 12), (50, 40)):
        h = Q(1, 2**p)
        pair = []
        for a in (Q(1, 2), Q(1)):
            raw, exponents = build(h, g, a, v)
            for row in raw:
                digest.update((','.join(map(str, row))+'\n').encode('ascii'))
            pair.append(power_scale(raw, exponents))
        lo, hi = pair
        require(naive(lo, hi, 3) == (h-1/h, h+1), 'interval failure')
        require(envelope(lo, hi, b), 'strict free plane')
        gap, worst = sweep(lo, b, sizes)
        require(gap > Q(1, 2**64) and ZERO < worst < Q(1, 2**88), 'slack budget')
        for case, explanation in enumerate(('signed count', 'free plane', 'signed count', 'signed count')):
            bad, top = [row[:] for row in lo], [row[:] for row in hi]
            for m in (bad, top):
                if case == 0:
                    m[59][59] = Q(-1024)
                elif case == 1:
                    m[107][107] *= -1
                elif case == 3:
                    for j in range(len(m)):
                        m[j][59] = m[59][j] = ZERO
            try:
                claimed = b - int(case == 2)
                envelope(bad, top, claimed)
                sweep(bad, claimed, sizes)
            except Reject as ex:
                require(str(ex) == explanation, 'rejection at wrong gate')
                blocked += 1
            else:
                raise SystemExit(1)
    require(blocked == 12, 'missing controls')
    import os
    source_mode = "LOCAL_SOURCE_CHECKED" if os.environ.get("NS_REPO_BASE") else "ASSUMED_NOT_CHECKED"
    print(f"T0 {source_mode} files=153 k={int(v['k'])} l_max=78 shift=1e-19 bits={BITS} global={2*int(v['k'])}")
    print('minimal=2,3 null=strict0/shifted1 complex=2+2')
    print(f'synthetic n=111 b={b} inertia={111-b},{b},0 families=3 naive_fail=3 rejected={blocked}/12')
    print('endpoints_sha256=' + digest.hexdigest())


def check_box(path):
    def no_decimal(_):
        raise ValueError('use rational strings')
    def unique(pairs):
        if len(dict(pairs)) != len(pairs):
            raise ValueError('duplicate key')
        return dict(pairs)
    doc = json.loads(Path(path).read_text(), parse_float=no_decimal,
                     parse_constant=no_decimal, object_pairs_hook=unique)
    require(type(doc) is dict and set(doc) == {'lower', 'upper', 'exponents', 'b', 'fronts'}, 'schema')
    b, e, schedule = doc['b'], doc['exponents'], doc['fronts']
    require(type(e) is list and type(schedule) is list and type(b) is int
            and all(type(t) is int for t in e + schedule), 'integer indices')
    def read(rows):
        if not (type(rows) is list and len(rows) == len(e)
                and all(type(r) is list and len(r) == len(e) and all(type(x) in (str, int)
                        for x in r) for r in rows)):
            raise ValueError('matrix shape')
        return power_scale([[Q(x) for x in row] for row in rows], e)
    m, u = read(doc['lower']), read(doc['upper'])
    count, exact, strict, gap, loss = robust(m, u, b, schedule)
    print(f'box PASS vertices={count} exact_fallbacks={exact} nonpositive={b} '
          f'free_strict={strict} min_vertex_slack={gap} max_loss={loss}')


if __name__ == '__main__':
    try:
        if len(sys.argv) == 1:
            suite()
        elif len(sys.argv) == 3 and sys.argv[1] == '--box':
            check_box(sys.argv[2])
        else:
            require(False, 'usage: verify_stage13_cert.py [--box FILE]')
    except (OSError, ArithmeticError, ValueError, Reject) as error:
        require(False, str(error))
