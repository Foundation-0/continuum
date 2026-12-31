"""Exact replay of resolution, slice and contraction examples."""
import argparse
import ast
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = 'c0ec219c4647ad6a50f6c6ef2a4b7742f86a92991f15683a006017f695a828e2'


class Rejected(ValueError):
    pass


def require(condition, label):
    if not condition:
        raise Rejected(label)


def equal(x, y, label):
    require(x == y, label)


def forbidden(value):
    raise Rejected('nonintegral JSON token')


def parse(raw):
    def distinct(items):
        result = dict(items)
        equal(len(result), len(items), 'duplicate key')
        return result
    return json.loads(raw, parse_float=forbidden, parse_constant=forbidden,
                      object_pairs_hook=distinct)


def bind(raw):
    equal(sha256(raw).hexdigest(), PIN, 'scalar fixture changed')


def audit():
    for file in (Path(__file__).name, 'run_r4.py'):
        tree = ast.parse((HERE / file).read_bytes(), filename=file)
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), 'elidable check')
            if isinstance(node, ast.Constant):
                require(type(node.value) in (int, str, bytes, bool, type(None)), 'literal')
            if isinstance(node, ast.Name):
                require(node.id not in ('float', 'complex', 'eval', 'exec'), 'conversion')
            if isinstance(node, ast.Import):
                require(all(item.name in ('argparse', 'ast', 'json', 'sys', 'subprocess')
                            for item in node.names), 'import')
            if isinstance(node, ast.ImportFrom):
                require(node.module in ('collections', 'copy', 'fractions', 'functools',
                                        'hashlib', 'itertools', 'pathlib'), 'module')


def polynomial(y, z, w, r, gap=F(1)):
    require(gap > 0 and r > 0 and min(y, z, w) >= 0, 'sign')
    p, k = y + (z-gap)*r + w*r*r, z + 2*w*r
    require(p < 0, 'ball')
    require(k < gap, 'derivative')
    require(w*r*r <= y, 'small radius')
    return p, k


def scalar_row(row):
    y, z, v, w, r, p, k = (F(row[t]) for t in ('Y0', 'Z0', 'Z1', 'Z2', 'r', 'p', 'kappa'))
    require(0 <= z < 1 and v >= 0, 'finite block')
    equal(polynomial(y, z+v, w, r), (p, k), 'stored margins')
    model = row['model']
    if model == 'Kolmogorov':
        near, far, shift = (F(row[t]) for t in ('near', 'far', 'shift'))
        equal((row['core'], row['box']), ([11, 7], [26, 16]), 'physical modes')
        require(max(near, far)+shift <= v, 'vorticity columns')
        return 0
    n = row['cutoff']+1
    par = row['parameters']
    tail, cross, h, inv = (F(row[t]) for t in
                            ('tail_inverse', 'spill_upper', 'kernel_upper', 'inverse_upper'))
    require(inv >= tail > 0 and min(cross, h) >= 0, 'operator signs')
    if model == 'KS':
        nu = F(par['viscosity'])
        gap = 2*n*(nu*n*n-1)
        curvature = inv
    else:
        equal(model, 'SH', 'family')
        q = F(row.get('wave', '1'))
        require(q*n > 1, 'tail branch')
        gap = ((q*n)**2-1)**2-F(par['mu'])
        coeff = row['center_numerators']
        equal(len(coeff), n, 'center width')
        a = {i: F(coeff[abs(i)], row['center_denominator']) for i in range(1-n, n)}
        b = F(par['nu2'])
        def norm(seq):
            return sum(F(33, 32)**abs(i)*abs(x) for i, x in seq.items())
        kernel = Counter({i: 2*b*x for i, x in a.items()})
        for i, x in a.items():
            for j, yj in a.items():
                kernel[i+j] -= 3*x*yj
        require(norm(kernel) <= h, 'cubic kernel')
        curvature = inv*(abs(b)+3*(norm(a)+r))
    equal(gap*tail, 1, 'inverse tail')
    # Recompute with the separately rounded column bounds.
    polynomial(gap*y, gap*max(z, cross)+h, gap*curvature, r, gap)
    return int(cross+tail*h > v)


def pde(rows):
    equal(Counter(r['model'] for r in rows.values()),
          {'KS': 12, 'SH': 3, 'Kolmogorov': 1}, 'row families')
    rounded = sum(scalar_row(r) for r in rows.values())
    equal(rounded, 7, 'separate rounding')
    # A two-coordinate quadratic residual with exact derivative columns.
    # F=(u+v^2-1/8, 4v+u^2), base (1/8,0), A=diag(1,1/4).
    y, z, w, r = F(1, 256), F(1, 16), F(1), F(1, 128)
    polynomial(4*y, 4*z, 4*w, r, F(4))
    for i, j in product(range(-4, 5), repeat=2):
        if abs(i)+abs(j) <= 4:
            u, v = F(1, 8)+i*r/4, j*r/4
            require(v*v+u*u/4 < r and max(2*abs(v), abs(u)/2) <= z+2*w*r,
                    'quadratic map')
    return rounded


@lru_cache(maxsize=256)
def log_interval(x):
    """Natural logarithm, using powers of two and a geometric tail."""
    require(x > 0, 'positive logarithm')
    def unit(y):
        t = (y-1)/(y+1)
        require(0 <= t <= F(1, 3), 'log range')
        n = 22
        part = 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
        return part, part+2*t**(2*n+1)/((2*n+1)*(1-t*t))
    k = x.numerator.bit_length()-x.denominator.bit_length()
    y = x/F(2)**k
    if y < 1:
        k -= 1
        y *= 2
    a, b = unit(y)
    c, d = unit(F(2))
    return a+min(k*c, k*d), b+max(k*c, k*d)


def factor(p, q):
    """exp(total mass times divergence) for integer observed counts."""
    equal(sum(p), sum(q), 'mass')
    out = F(1)
    for a, b in zip(p, q, strict=True):
        require(type(a) is int and a >= 0 and b >= 0, 'counts')
        if a:
            require(b > 0, 'absolute continuity')
            out *= F(a, b)**a
    require(out >= 1, 'divergence')
    return out


def profile(p, q, multiplier=F(1)):
    size = sum(p)
    distance = sum(abs(x-y) for x, y in zip(p, q, strict=True))/F(size)
    ref = sum(y for x, y in zip(p, q, strict=True) if x > y)/F(size)
    d, h = distance/2, 2*ref-1
    lower = distance**2/2 + distance**4/36 + 2*d*d*(3*h+2*d)**2/9
    lo, hi = log_interval(factor(p, q))
    require(multiplier*lower*size <= lo, 'binary lower bound')
    return distance, lo/size, hi/size


def trajectory(counts, labels, move, steps):
    # Rows and columns are source and destination. Lift each source uniformly.
    n, b = len(counts), max(labels)+1
    equal(sorted(move), list(range(n)), 'permutation')
    edges = [labels[i]*b+labels[move[i]] for i in range(n)]
    K = [F(edges.count(k), labels.count(k//b)) for k in range(b*b)]
    def marginal():
        return [sum(counts[i] for i in range(n) if labels[i] == j) for j in range(b)]
    q = marginal()
    start = q
    fm = rb = F(1)
    for _ in range(steps):
        p = marginal()
        joint = [sum(counts[i] for i in range(n) if edges[i] == k) for k in range(b*b)]
        expected = [p[k//b]*val for k, val in enumerate(K)]
        ref = [q[k//b]*val for k, val in enumerate(K)]
        m = factor(joint, expected)
        equal(factor(joint, ref), factor(p, q)*m, 'forward conditional')
        next_law = [0]*n
        for i, dest in enumerate(move):
            next_law[dest] = counts[i]
        counts = next_law
        p1 = marginal()
        q1 = [sum(ref[i::b]) for i in range(b)]
        reverse = [val*p1[k % b]/q1[k % b] if val else F(0)
                   for k, val in enumerate(ref)]
        back = factor(joint, reverse)
        equal(factor(joint, ref), factor(p1, q1)*back, 'reverse conditional')
        fm *= m
        rb *= back
        equal(fm, rb*factor(p1, q1), 'terminal ledger')
        profile(p1, q1)
        # The opposite physical step uses the inverse map and a fresh uniform lift.
        inv = [F(edges.count(k)*p1[k % b], labels.count(k % b)) for k in range(b*b)]
        mm = factor(joint, inv)
        def apparent(law):
            value = F(1)
            for a, x in enumerate(law):
                if x:
                    value *= F(labels.count(a), x)**x
            return value
        equal(apparent(p1)*m, apparent(p)*mm, 'signed entropy')
        q = q1
    return start, marginal(), q, fm, rb


def entropy():
    trials = 0
    for labels in ((0, 0, 1), (0, 0, 1, 1), (0, 0, 1, 2)):
        n = len(labels)
        for perm in permutations(range(n)):
            for counts in ([1]*n, [1]+[0]*(n-1), list(range(1, n+1))):
                trajectory(counts, labels, perm, 4)
                trials += 1
    _, p, q, m, b = trajectory([1, 1, 0], (0, 0, 1), (0, 2, 1), 2)
    equal((p, q, m, b), ([2, 0], [F(3, 2), F(1, 2)], 2, F(9, 8)), 'echo')
    # Local Pinsker sharpness and the optimal quartic coefficient.
    for n in (5, 13, 37):
        e, lo, hi = profile([n+1, n-1], [n, n])
        require(e**2/2 < lo <= hi < e**2/2 + e**4/10, 'two-way split')
        e, lo, hi = profile([3*n+2, 3*n-2], [3*n-1, 3*n+1])
        require(hi < e**2/2+e**4/36+e**6/50, 'fourth order')
    # Exact difference of logarithmic rates via exponentiated integer scores.
    equal(F(3, 4)/F(1, 4), F(3), 'extremal transfer')
    for x in (F(1, 5), F(1, 2), F(9, 10)):
        equal(1-x*(1-x)*(4+4*(2*x-1)**2), (2*x-1)**4, 'log curvature')
    return trials

def maxwell(c, x, p, q, dp, dq, sign=1):
    a = 1+c*c*x*x
    lhs = (dp+c*(q+x*dq))**2 + (dq-c*(p+x*dp))**2
    rhs = (a*(dp*dp+dq*dq)-sign*2*c*(p*dq-q*dp)
           + c*c*(p*p+q*q+2*x*(p*dp+q*dq)))
    equal(lhs, rhs, 'Maxwell cross term')


def area(j, lam, s, loss=F(0)):
    x, y = 1+lam-s, 1+lam/3+s
    require(y > 0 and loss >= 0, 'area signs')
    c = j/(2*y)
    require(2*c*j+loss <= 2*x+2*c*c*y, 'axial constraint')
    require(j*j+2*y*loss <= 4*x*y, 'area slack')


def axial(lam, charge, c, C, d):
    s, b = charge**2, c**2
    Y = 1+lam/3+s
    equal(b*Y, 1+lam-s, 'extremality')
    equal(C+d, 1+b, 'smooth poles')
    require(min(C, C+d) > 0, 'shape')
    # All polynomial comparisons below have degree at most four before
    # division. Endpoints also test the regularity and potential gauge.
    for i in range(-8, 9):
        x = F(i, 8)
        a = 1+b*x*x
        g = (1-x*x)*(C+d*x*x)
        gp = 2*(d-C)*x-4*d*x**3
        gpp = 2*(d-C)-12*d*x*x
        equal(a*gpp-2*b*x*gp+2*b*g, 2*lam*a*a-2*s*(1+b)**2, 'slice equation')
        f = g/a
        p, q = charge*(1+b)*x/a, charge*c*(x*x-1)/a
        dp = charge*(1+b)*(1-b*x*x)/(a*a)
        dq = charge*(1+b)*2*c*x/(a*a)
        maxwell(c, x, p, q, dp, dq)
        equal((dp+c*(q+x*dq), dq-c*(p+x*dp)), (charge, 0), 'flux equality')
        equal(dp**2+dq**2, s*(1+b)**2/a**2, 'Maxwell energy')
        # Gravitational and electromagnetic moment combined are a derivative.
        # An antiderivative will be identified by its numerator below.
        z = C+s*(1+b)
        equal(c*f/a+p*dq-q*dp,
              c*((z+lam*x*x)*a-2*b*x*(z*x+lam*x**3/3))/a**2, 'total moment')
        if abs(i) == 8:
            equal((f, gp/a, p, q), (0, -2*x, x*charge, 0), 'endpoint')
        else:
            require(f > 0, 'interior')
    j = 2*c*(C+s*(1+b)+lam/3)/(1+b)
    equal(j, 2*c*Y, 'integrated spin')
    area(j, lam, s)
    return j


def sync(outer, inner, spin, charge, omega, m, e):
    require(outer > inner > 0, 'distinct horizons')
    equal(outer*inner, spin**2+charge**2, 'root product')
    for r in (outer, inner):
        equal(omega*(r*r+spin*spin), spin*m+e*charge*r, 'horizon frequency')
    equal((omega*(outer+inner), spin*m+omega*charge**2), (e*charge, 0), 'resonance')


def geometry():
    for data, value in (((5, 0, F(3, 2), 7, F(-15, 4)), 8),
                        ((3, 1, 1, 3, -1), 6), ((0, 1, 0, 1, 0), 0),
                        ((3, -1, -1, 3, -1), -6)):
        equal(axial(*map(F, data)), value, 'sharp family')
    sync(*map(F, (2, 1, 1, 1, 1, -1, 3)))
    for a, b in product(range(1, 5), range(5)):
        sigma = F(3, 2)
        slope = 1-sigma*(3-F(b, a))
        equal(slope < 0, sigma*(3*a-b) > a, 'twist sign')
    # A trace-free involution with a noncommuting trace-free partner.
    n = [[F(i == j)*(1 if i < 2 else -1) for j in range(4)] for i in range(4)]
    f = [[F(j == (i+2) % 4) for j in range(4)] for i in range(4)]
    diff = [[x-y for x, y in zip(u, v)] for u, v in zip(n, f)]
    equal(sum(diff[i][j]*diff[j][k]*diff[k][i]
              for i, j, k in product(range(4), repeat=3)), 0, 'cubic trace')
    equal(sum(F(i, 4)**3 for i in (3, -1, -1, -1)), F(3, 8), 'active clock')


def tuned(weights, gamma, claimed):
    L = len(weights)
    corr = [sum(a*b for a, b in zip(weights, weights[j:])) for j in range(L)]
    require(min(weights) > 0 and max(corr[2:]) <= corr[1], 'window overlap')
    lower = (gamma*sum(weights)**2/L-corr[0]+corr[1])/corr[1]
    equal(lower, claimed, 'window gap')
    require(lower > 0, 'positive gap')


def graph(diagonal):
    # K(4,4) lift, off diagonal preserves the sheet.
    rows = [[diagonal if i == j else 1 for i in range(4)] for j in range(4)]
    for i, j in product(range(4), repeat=2):
        equal(sum(a*b for a, b in zip(rows[i], rows[j])), 4*int(i == j), 'lift spectrum')
    cut = 2*sum(a < 0 for row in rows for a in row)
    equal(cut, (4-2)*8*8//16, 'bisection')
    equal(F(cut, 8), 1, 'expansion')
    equal((1+F(2, 4))/2, F(3, 4), 'lazy contraction')


def projected_pair(c, s):
    equal(c*c+s*s, 1, 'symplectic rotation')
    equal(1-c*c, s*s, 'lost area')
    x, y = (2, -1), (1, 3)
    u = [c*a+s*b for a, b in zip(x, y)]
    v = [-s*a+c*b for a, b in zip(x, y)]
    equal([c*a-s*b for a, b in zip(u, v)], list(x), 'echo')
    require(c*c < 1, 'strict contraction')


def observer(h, p, q, gain):
    require(0 < h < 1 and p > 0 and q > 0, 'channel')
    def mse(w):
        return (1-h*w)**2*p+q*w*w
    equal(mse(1/h) > mse(1), q > h*h*p*(1-h)/(1+h), 'noise threshold')
    equal((h*h*p+q)*gain, h*p, 'optimality')
    equal(mse(1)-mse(gain), (h*h*p+q)*(1-gain)**2, 'risk')


def coupled():
    states = [t for t in product(range(2), repeat=4) if t[0]^t[1] == t[2]^t[3]]
    def update(m, g, b, h):
        return m^b, g^b, h, b
    perm = [states.index(update(*t)) for t in states]
    for t in states:
        equal(update(*update(*t))[:2], (t[1], t[0]), 'two-step exchange')
    p, end, pred, _, _ = trajectory([1, 3]+[0]*6,
                                     [2*m+g for m, g, _, _ in states], perm, 2)
    equal((p, end, pred), ([4, 0, 0, 0], [4, 0, 0, 0], [2, 0, 0, 2]), 'feedback')
    # Two layers, internal edge weight two and interlayer weight one.
    # Exact inverse on the three zero-mean eigenvectors.
    modes = [([1, 1, -1, -1], 2), ([1, -1, 1, -1], 4), ([1, -1, -1, 1], 6)]
    def lap(v):
        return [3*x-2*v[i^1]-v[i^2] for i, x in enumerate(v)]
    for v, k in modes:
        equal(lap(v), [k*x for x in v], 'Poisson spectrum')
    for t, u in product((F(0), F(1, 3), F(1, 2)), repeat=2):
        rho = [(1+t)**2, (1-t)**2, (2+u)**2, (2-u)**2]
        pot = [sum(v[i]*sum(a*b for a, b in zip(rho, v))/(4*k)
                   for v, k in modes) for i in range(4)]
        equal(lap(pot), [x-sum(rho)/4 for x in rho], 'constraint')
        equal(sum(pot[:2])/2-F(1-4, 4), (t*t-u*u)/4, 'geometric correction')

def closure(x, y, leak_scale=1):
    # Full and reduced maps are evaluated separately.
    def step(u, v):
        return u+v*v, 4*v+u*u
    top, _ = step(x, y)
    keep, lost = step(x, F(0))
    equal((top-keep, -lost), (y*y, -leak_scale*x*x), 'two directions')
    # Midpoint ambiguity for a one-site quadratic observation.
    equal(((x+y)**2+(x-y)**2)/2-x*x, y*y, 'mean response')


def log_transfer(k, scores, signed_rates):
    # Integer tangent rates. The product exponentiates minus the rate error.
    equal(sum(signed_rates), 0, 'tangency')
    exp_rate = F(1)
    for x, v in zip(scores, signed_rates, strict=True):
        exp_rate *= x**v
    bound = (max(scores)/min(scores))**(sum(abs(d) for d in signed_rates)//2)
    require(1/bound <= exp_rate <= bound, 'rate inequality')
    if k:
        equal(exp_rate, bound**k, 'rate equality')


def sharpened_area(c, j, X, Y, residual):
    require(Y > 0 and residual >= 0, 'loss signs')
    equal(2*c*Y, j, 'optimal weight')
    require(2*c*j <= 2*X+2*Y*c*c+residual, 'projected constraint')
    require(j*j <= 4*X*Y+2*Y*residual, 'projected area')


def operator_checks():
    for i, j in product(range(-3, 4), repeat=2):
        closure(F(i, 3), F(j, 2))
    scores = (F(1, 6), F(1, 2), F(1, 3))
    log_transfer(-1, scores, (2, -2, 0))
    log_transfer(1, scores, (-2, 2, 0))
    log_transfer(0, scores, (1, 1, -2))
    sharpened_area(*map(F, (1, 6, 2, 3, 2)))
    # A symmetric two-level operator with nonzero return and a separated tail.
    # Its lower eigenpair is (1,(2,-1)) and the tail diagonal is five.
    a, b, c, e = map(F, (2, 2, 5, 1))
    equal(a-b*b/(c-e), e, 'Schur reduction')
    equal(a*a+b*b-a*a, b*b, 'compression variance')
    equal(2*b, c-e, 'tail norm equality')
    for p, q in product(range(1, 6), repeat=2):
        lo, _ = log_interval(F(p, q))
        require((2*p+4*q)*(p*lo-p+q) >= 3*(p-q)**2, 'scalar log tangent')

WEIGHTS = (73, 102, 113, 116, 113, 102, 73)


def attacks(rows):
    def reject(fun, *args):
        try:
            fun(*args)
        except Rejected:
            return
        raise Rejected('accepted control for '+fun.__name__)

    def leaves(obj):
        for key in obj if isinstance(obj, dict) else range(len(obj)):
            val = obj[key]
            if isinstance(val, (dict, list)):
                yield from leaves(val)
            else:
                yield obj, key, val
    altered = deepcopy(rows)
    def encode():
        return (json.dumps(altered, sort_keys=True, indent=2)+'\n').encode()
    bind(encode())
    pins = 0
    for obj, key, val in leaves(altered):
        obj[key] = val+1 if type(val) is int else val+'!'
        reject(bind, encode())
        obj[key] = val
        pins += 1
    semantic = 0
    for row in rows.values():
        for field in ('p', 'kappa', 'r', 'Y0', 'Z0', 'Z1', 'Z2'):
            bad = dict(row)
            bad[field] = '0' if field == 'r' else '1'
            reject(scalar_row, bad)
            semantic += 1
        if 'cutoff' in row:
            reject(scalar_row, dict(row, cutoff=row['cutoff']+1))
            reject(scalar_row, dict(row, spill_upper='2'))
        else:
            reject(scalar_row, dict(row, shift='1'))
            reject(scalar_row, dict(row, near='1'))
        semantic += 2
    controls = [
        (closure, (F(1), F(1), -1)),
        (log_transfer, (0, (F(1, 3), F(2, 3)), (1, -2))),
        (log_transfer, (1, (F(1, 3), F(2, 3)), (1, -1))),
        (sharpened_area, tuple(map(F, (1, 6, 2, 3, 1)))),
        (sharpened_area, tuple(map(F, (2, 6, 2, 3, 2)))),
        (polynomial, (F(0), F(0), F(3, 4), F(1))),
        (polynomial, (F(0), F(0), F(1, 2), F(1))),
        (polynomial, (F(1), F(0), F(0), F(1))),
        (polynomial, (F(1), F(0), F(0), F(2), F(0))),
        (profile, ([4, 2], [3, 3], 2)),
        (trajectory, ([1, 1, 0], [0, 0, 1], [0, 1, 1], 1)),
        (factor, ([1, 0], [0, 1])),
        (parse, (b'{"a":1,"a":2}',)),
        (parse, (b'[1e1]',)),
        (parse, (b'[NaN]',)),
        (maxwell, tuple(map(F, (1, 0, 1, 1, 0, 1, -1)))),
        (area, tuple(map(F, (7, 3, 1)))),
        (area, tuple(map(F, (6, 3, 1, 1)))),
        (axial, tuple(map(F, (3, 1, 1, 2, -1)))),
        (axial, tuple(map(F, (3, 1, 1, 4, -2)))),
        (sync, tuple(map(F, (2, 1, 1, 1, 1, 1, 3)))),
        (graph, (1,)),
        (projected_pair, (F(3, 5), F(3, 5))),
        (tuned, (WEIGHTS, F(11, 29), F(1, 2))),
        (tuned, ((10, 1, 10), F(11, 29), F(1, 2))),
        (observer, (F(1, 2), F(1), F(1), F(1))),
    ]
    for fun, args in controls:
        reject(fun, *args)
    return pins, semantic+len(controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutations', action='store_true')
    opts = parser.parse_args()
    audit()
    raw = (HERE / 'radii.json').read_bytes()
    bind(raw)
    rows = parse(raw)
    result = {'scalar_rows': len(rows), 'separate_rounding': pde(rows),
              'four_step_trials': entropy()}
    geometry()
    operator_checks()
    coupled()
    graph(-1)
    projected_pair(F(3, 5), F(4, 5))
    tuned(WEIGHTS, F(11, 29), F(997151, 3256120))
    for q in (F(1, 16), F(1, 12), F(1, 4), F(1)):
        observer(F(1, 2), F(1), q, F(1, 2)/(F(1, 4)+q))
    result.update(regular_profiles=4, graph_expansion=1, lazy_radius='3/4',
                  window_lower='997151/3256120', status='pass')
    if opts.mutations:
        result['pinned_mutations'], result['independent_controls'] = attacks(rows)
    print(json.dumps(result, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()

