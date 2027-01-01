#!/usr/bin/env python3
"""Exact rational flat-space Barnes-Rivers stability check for weighted log-curvature actions.

The Fourier Hessian is built directly on the ten covariant metric components with
gauge-invariant Barnes-Rivers spin-2 and spin-0 projectors. All arithmetic uses
fractions.Fraction; no floating point and no bare assert statements appear.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json
import numpy as np


def require(flag, label):
    if not flag:
        raise ArithmeticError(label)


I = range(4)
eta = np.diag([-1, 1, 1, 1]).astype(object)
pairs = list(combinations(I, 2))
basis = []
for i, j in combinations_with_replacement(I, 2):
    h = np.zeros((4, 4), dtype=object)
    h[i, j] = h[j, i] = F(1)
    basis.append(h)


def tr(h):
    return (eta @ h).trace()


def dot(h, g):
    return (h @ eta @ g @ eta).trace()


def linear(h, k):
    def ri(i, j, l, m):
        return F(1, 2) * (k[l] * k[j] * h[i, m] + k[m] * k[i] * h[j, l]
                           - k[m] * k[j] * h[i, l] - k[l] * k[i] * h[j, m])
    ric = np.array([[sum(eta[i, i] * ri(i, j, i, m) for i in I)
                     for m in I] for j in I], dtype=object)
    block = np.array([[2 * ri(i, j, l, m) * eta[l, l] * eta[m, m] for l, m in pairs]
                      for i, j in pairs], dtype=object)
    R = tr(ric)
    require(block.trace() == R, 'two-form trace')
    require((block @ block).trace() == sum(ri(*a) ** 2 * np.prod([eta[i, i] for i in a])
            for a in product(I, repeat=4)), 'ordered pair norm')
    return ric, R, block, ric - F(1, 2) * eta * R


def check_box(k):
    k = np.array(list(map(F, k)), dtype=object)
    z = k @ eta @ k
    w = np.outer(k, k) / z
    t = eta - w

    def proj(h):
        s = t * dot(t, h) / 3
        return t @ eta @ h @ eta @ t - s, s

    def harmonic(h):
        return h @ eta @ k - k * tr(h) / 2

    for e in np.eye(4, dtype=object):
        g = np.outer(k, e) + np.outer(e, k)
        require(all(not np.any(a) for a in (*proj(g), *linear(g, k))), 'gauge kernel')
        require(np.array_equal(harmonic(g), z * e), 'harmonic gauge fixing')
    images = [linear(h, k) for h in basis]
    ranks = [0, 0]
    for h, (r, R, B, G) in zip(basis, images):
        q, s = proj(h)
        for idx, p in enumerate([q, s]):
            ranks[idx] += dot(p, h) / dot(h, h)
            require(np.array_equal(proj(p)[idx], p) and not np.any(proj(p)[1 - idx]), 'projectors')
            lift = p + w * tr(p)
            a, b, c, d = linear(lift, k)
            require(not np.any(harmonic(lift)) and np.array_equal(a, -z * lift / 2), 'de Donder Ricci')
            require(np.array_equal(linear(p, k)[0], a), 'gauge invariance')
            if np.any(p):
                require(np.any(a) and ((b != 0) == bool(idx)), 'physical curvature')
        for f, (u, V, C, H) in zip(basis, images):
            spin, scalar = dot(f, q), dot(f, s)
            eh = -dot(f, G)
            terms = [R * V, dot(r, u), (B @ C).trace()]
            require(eh == z * (spin / 2 - scalar) and eh == -dot(h, H), 'Einstein Hessian')
            require(terms == [3 * z * z * scalar, z * z * (spin / 4 + scalar), z * z * (spin + scalar)],
                    'block Hessians')
            require(terms[0] - 4 * terms[1] + terms[2] == 0, 'Euler density')
    require(ranks == [5, 1], 'ranks')
    return str(z)


def poles(weights):
    x, y, u = weights
    c = x + y + u
    a = x - u
    b = y + 4 * u
    require(c != 0, 'no Einstein term')
    k = np.array([F(1), 0, 0, 0], dtype=object)
    out = []
    for h in [np.diag([0, 1, -1, 0]).astype(object), np.diag([-3, 1, 1, 1]).astype(object)]:
        r, R, B, G = linear(h, k)
        second = x * R ** 2 + y * dot(r, r) + u * (B @ B).trace()
        first = -c * dot(h, G)
        out.append(None if not second else F(first, second))
    expected_spin = None if b == 0 else F(-2 * c, b)
    expected_scalar = None if 3 * a + b == 0 else F(c, 3 * a + b)
    require(out == [expected_spin, expected_scalar], 'general weight formula')
    return [str(v) for v in out], [str(expected_spin), str(expected_scalar)]

nonneg = [(0, 1, 0), (1, 1, 1), (1, 0, 0), (0, 0, 1), (2, 3, 4), (3, 1, 2), (5, 0, 2)]
signed = [(1, -4, 1), (2, -5, 1)]
results = {}
for w in nonneg + signed:
    got, expected = poles(w)
    results[str(w)] = dict(beta_m2_spin=got[0], beta_m2_scalar=got[1])
    x, y, u = w
    c, a, b = x + y + u, x - u, y + 4 * u
    if min(w) >= 0 and c > 0 and b > 0:
        require(got[0] != 'None' and F(got[0]) < 0 and F(got[1]) > 0, 'opposite signs')

require(results[str((0, 1, 0))] == dict(beta_m2_spin='-2', beta_m2_scalar='1'), 'repaired 4x4')
require(results[str((1, 1, 1))] == dict(beta_m2_spin='-6/5', beta_m2_scalar='3/5'), 'three-block')
require(results[str((1, -4, 1))] == dict(beta_m2_spin='None', beta_m2_scalar='None'),
        'topological cancellation: ' + repr(results[str((1, -4, 1))]))

boxes = [check_box(k) for k in [(1, 0, 0, 0), (3, 1, 1, 0), (1, 2, 0, 1), (0, 1, 0, 0)]]
print(json.dumps(dict(verdict='CONFIRMED_INSTABILITY', boxes=boxes,
    physical_ranks=[5, 1], gauge_rank=4, metric_bilinears_per_box=100,
    weights=results, formula=dict(a='x-u', b='y+4u', c='x+y+u',
        beta_m2_spin='-2c/b', beta_m2_scalar='c/(3a+b)')), sort_keys=True))
