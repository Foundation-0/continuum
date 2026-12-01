#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
verify_pi_dichotomy.py - exact-arithmetic verifier for the packing-vs-covering
pi-rationality classification formalised in the `PiDichotomy` Lean library.

Scope and invariants:
  - Python standard library only; runs under `python3 -I` (isolated mode).
  - No floats (no float literals, no float() calls) and no `/` operator: all values
    are integers, Fractions, or exact elements of Z[phi], Q(sqrt 5), Q(sqrt 2, sqrt 5)
    and Z[sqrt 2]. No bare `assert`: every check raises a coded VerifierError.
  - Packing and covering parameters are computed from explicit coordinates:
      * S^2 / S^3 polytopes: every facet of the convex hull is enumerated directly from
        the vertex set by exact gift-wrapping; each facet is checked to be a supporting
        hyperplane, and completeness is certified by ridge pairing (every ridge lies in
        exactly two facets). The covering radius is the largest facet circumradius, so
        the covering value is two-sided: attained at a facet normal (lower bound) and
        not exceeded anywhere (complete facet list, upper bound).
      * root systems: exact Cartan inversion and explicit root/hole enumeration;
      * Leech lattice: the full 196,560-vector minimal shell built from the Golay code.
  - Lean audit: nested-comment lexer, forbidden-token scan, extraction of every public
    theorem, and an exact set match against `VerifyAxioms.lean` and (live mode) the
    `#print axioms` output of `lake env lean VerifyAxioms.lean`.
  - Ten negative controls, each routed through a production validator, must fail
    with their named error codes.
"""

import ast
import json
import math
import os
import re
import subprocess
import sys
from fractions import Fraction
from itertools import combinations, permutations, product


class VerifierError(Exception):
    def __init__(self, code: str, message: str):
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def check_cond(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifierError(code, message)


# ============================================================================
# Exact arithmetic (no `/` operator anywhere)
# ============================================================================

def q_make(num: int, den: int = 1) -> Fraction:
    check_cond(den != 0, "ERR_ZERO_DENOMINATOR", "zero denominator in q_make")
    return Fraction(num, den)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    check_cond(b != 0, "ERR_ZERO_DIVISION", "division by zero in q_div")
    a = Fraction(a)
    b = Fraction(b)
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


class Q5:
    """Exact element a + b*sqrt(5) of Q(sqrt 5)."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return Q5(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Q5(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self):
        nrm = self.a * self.a - 5 * self.b * self.b
        check_cond(nrm != 0, "ERR_Q5_ZERO_INV", "inverting zero in Q(sqrt 5)")
        return Q5(q_div(self.a, nrm), q_div(-self.b, nrm))

    def div(self, o):
        return self * o.inv()

    def __eq__(self, o):
        return isinstance(o, Q5) and self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __repr__(self):
        return f"{self.a} + {self.b}*sqrt5"

    def sign(self) -> int:
        lhs = self.a * self.a
        rhs = 5 * self.b * self.b
        if self.a >= 0 and self.b >= 0:
            return 0 if (self.a == 0 and self.b == 0) else 1
        if self.a <= 0 and self.b <= 0:
            return -1
        if self.a > 0:
            return 1 if lhs > rhs else -1
        return -1 if lhs > rhs else 1


class Q25:
    """Exact element c0 + c2*sqrt2 + c5*sqrt5 + c10*sqrt10 of Q(sqrt 2, sqrt 5)."""
    __slots__ = ("c0", "c2", "c5", "c10")

    def __init__(self, c0, c2=0, c5=0, c10=0):
        self.c0 = Fraction(c0)
        self.c2 = Fraction(c2)
        self.c5 = Fraction(c5)
        self.c10 = Fraction(c10)

    def __add__(self, o):
        return Q25(self.c0 + o.c0, self.c2 + o.c2, self.c5 + o.c5, self.c10 + o.c10)

    def __sub__(self, o):
        return Q25(self.c0 - o.c0, self.c2 - o.c2, self.c5 - o.c5, self.c10 - o.c10)

    def __mul__(self, o):
        a0, a2, a5, a10 = self.c0, self.c2, self.c5, self.c10
        b0, b2, b5, b10 = o.c0, o.c2, o.c5, o.c10
        return Q25(
            a0 * b0 + 2 * a2 * b2 + 5 * a5 * b5 + 10 * a10 * b10,
            a0 * b2 + a2 * b0 + 5 * a5 * b10 + 5 * a10 * b5,
            a0 * b5 + a5 * b0 + 2 * a2 * b10 + 2 * a10 * b2,
            a0 * b10 + a10 * b0 + a2 * b5 + a5 * b2,
        )

    def inv(self):
        y = Q25(self.c0, -self.c2, self.c5, -self.c10)
        p = self * y
        z = Q25(p.c0, p.c2, -p.c5, -p.c10)
        d = (p * z).c0
        check_cond(d != 0, "ERR_Q25_ZERO_INV", "inverting zero in Q(sqrt 2, sqrt 5)")
        num = y * z
        return Q25(q_div(num.c0, d), q_div(num.c2, d), q_div(num.c5, d), q_div(num.c10, d))

    def div(self, o):
        return self * o.inv()

    def __eq__(self, o):
        return isinstance(o, Q25) and (self.c0, self.c2, self.c5, self.c10) == (o.c0, o.c2, o.c5, o.c10)

    def __hash__(self):
        return hash((self.c0, self.c2, self.c5, self.c10))

    def __repr__(self):
        return f"{self.c0} + {self.c2}*sqrt2 + {self.c5}*sqrt5 + {self.c10}*sqrt10"

    def sign(self) -> int:
        s_a = Q5(self.c0, self.c5).sign()
        s_b = Q5(self.c2, self.c10).sign()
        if s_a >= 0 and s_b >= 0:
            return 0 if (s_a == 0 and s_b == 0) else 1
        if s_a <= 0 and s_b <= 0:
            return -1
        d0 = self.c0 * self.c0 + 5 * self.c5 * self.c5 - 2 * self.c2 * self.c2 - 10 * self.c10 * self.c10
        d5 = 2 * self.c0 * self.c5 - 4 * self.c2 * self.c10
        s_d = Q5(d0, d5).sign()
        return s_d if s_a > 0 else -s_d


class ZSqrt2:
    """Exact element a + b*sqrt(2) of Z[sqrt 2]."""
    __slots__ = ("a", "b")

    def __init__(self, a: int, b: int = 0):
        self.a = a
        self.b = b

    def __add__(self, o):
        return ZSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return ZSqrt2(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return ZSqrt2(-self.a, -self.b)

    def __mul__(self, o):
        return ZSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def conj(self):
        return ZSqrt2(self.a, -self.b)

    def __eq__(self, o):
        return isinstance(o, ZSqrt2) and self.a == o.a and self.b == o.b

    def is_pos(self) -> bool:
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a > 0:
            return self.a * self.a > 2 * self.b * self.b
        if self.b > 0:
            return 2 * self.b * self.b > self.a * self.a
        return False


# ---- Z[phi] integer arithmetic: (a, b) represents a + b*phi, phi^2 = phi + 1 ----

PHI = (0, 1)
PHI_INV = (-1, 1)      # phi - 1
PHI_SQ = (1, 1)        # phi + 1
PHI_INV_SQ = (2, -1)   # 2 - phi
SQRT5 = (-1, 2)        # 2 phi - 1


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zneg(x):
    return (-x[0], -x[1])


def zmul(x, y):
    t = x[1] * y[1]
    return (x[0] * y[0] + t, x[0] * y[1] + x[1] * y[0] + t)


def zsign(x) -> int:
    """Exact sign of a + b*phi = ((2a + b) + b*sqrt5) / 2."""
    u = 2 * x[0] + x[1]
    v = x[1]
    if u >= 0 and v >= 0:
        return 0 if (u == 0 and v == 0) else 1
    if u <= 0 and v <= 0:
        return -1
    if u > 0:
        return 1 if u * u > 5 * v * v else -1
    return 1 if 5 * v * v > u * u else -1


def zdot(u, v):
    a = 0
    b = 0
    for (x0, x1), (y0, y1) in zip(u, v):
        t = x1 * y1
        a += x0 * y0 + t
        b += x0 * y1 + x1 * y0 + t
    return (a, b)


def zvec(*coords):
    return tuple(c if isinstance(c, tuple) else (c, 0) for c in coords)


def zvsub(u, v):
    return tuple(zsub(a, b) for a, b in zip(u, v))


def zvsum(vectors):
    acc = vectors[0]
    for v in vectors[1:]:
        acc = tuple(zadd(a, b) for a, b in zip(acc, v))
    return acc


def zscale(s, v):
    return tuple(zmul(s, a) for a in v)


def z_to_q5(x) -> Q5:
    """a + b*phi = (a + b/2) + (b/2)*sqrt5."""
    return Q5(Fraction(2 * x[0] + x[1], 2), Fraction(x[1], 2))


def zphi_over(a: int, b: int, q: int) -> Q5:
    """The Lean parameter (a + b*phi) / q as an element of Q(sqrt 5)."""
    return z_to_q5((a, b)).div(Q5(q))


def zdet(rows):
    k = len(rows)
    if k == 1:
        return rows[0][0]
    acc = (0, 0)
    for j in range(k):
        entry = rows[0][j]
        if entry != (0, 0):
            minor = [row[:j] + row[j + 1:] for row in rows[1:]]
            term = zmul(entry, zdet(minor))
            acc = zadd(acc, term) if j % 2 == 0 else zsub(acc, term)
    return acc


def zcross(vectors):
    """Generalised cross product of n-1 vectors in Z[phi]^n (orthogonal to all of them)."""
    n = len(vectors) + 1
    out = []
    for i in range(n):
        minor = [v[:i] + v[i + 1:] for v in vectors]
        d = zdet(minor)
        out.append(d if i % 2 == 0 else zneg(d))
    return tuple(out)


# ============================================================================
# Exact convex-hull facet enumeration (gift-wrapping with ridge pairing)
# ============================================================================

def support_face(points, idxs, base, c):
    """If <c, x> <= <c, base> (or >=) on all of idxs, return (tight set, outward c); else None."""
    h = zdot(c, points[base])
    pos = False
    neg = False
    tight = []
    for w in idxs:
        s = zsign(zsub(zdot(c, points[w]), h))
        if s > 0:
            pos = True
        elif s < 0:
            neg = True
        else:
            tight.append(w)
    if pos and neg:
        return None
    if pos:
        c = tuple(zneg(x) for x in c)
    return frozenset(tight), c


def facet_from_tuple(points, idxs, normals, tup):
    """Hyperplane through the points `tup` inside the flat orthogonal to `normals`, if supporting."""
    base = points[tup[0]]
    dirs = [zvsub(points[t], base) for t in tup[1:]]
    c = zcross(list(normals) + dirs)
    if all(x == (0, 0) for x in c):
        return None
    sup = support_face(points, idxs, tup[0], c)
    if sup is None:
        return None
    return sup[0], sup[1], tuple(tup)


def wrap_across(points, idxs, normals, facet, ridge_span, nbrs):
    """Gift-wrapping step: the unique other facet through the ridge spanned by `ridge_span`."""
    seen = set()
    order = []
    for r in ridge_span:
        for w in sorted(nbrs[r]):
            if w in idxs and w not in facet and w not in seen:
                seen.add(w)
                order.append(w)
    order += [w for w in sorted(idxs) if w not in facet and w not in seen]
    for w in order:
        res = facet_from_tuple(points, idxs, normals, tuple(ridge_span) + (w,))
        if res is not None:
            return res
    raise VerifierError("ERR_HULL_WRAP", f"no facet across ridge {sorted(ridge_span)}")


def verify_ridge_pairing(ridge_users: dict) -> None:
    bad = [sorted(r) for r, users in ridge_users.items() if len(users) != 2]
    check_cond(not bad, "ERR_HULL_RIDGE_PAIRING", f"ridges not in exactly two facets: {bad[:3]}")


def hull_facets(points, idxs, normals, k, nbrs):
    """
    All facets of conv(points[idxs]), a k-dimensional polytope whose direction space is the
    orthogonal complement of `normals`. Returns {facet vertex set: (outward normal, span)}.
    Each facet is a verified supporting hyperplane; completeness is certified by checking
    that every ridge (computed recursively) lies in exactly two facets.
    """
    idxs = frozenset(idxs)
    if k == 1:
        check_cond(len(idxs) == 2, "ERR_HULL_SEGMENT", f"segment with {len(idxs)} vertices")
        return {frozenset([i]): (None, (i,)) for i in idxs}
    q0 = min(idxs)
    order = [w for w in sorted(nbrs[q0]) if w in idxs] + [w for w in sorted(idxs) if w != q0 and w not in nbrs[q0]]
    first = None
    for combo in combinations(order, k - 1):
        first = facet_from_tuple(points, idxs, normals, (q0,) + combo)
        if first is not None:
            break
    check_cond(first is not None, "ERR_HULL_NO_FACET", "no initial supporting hyperplane")
    facets = {first[0]: (first[1], first[2])}
    queue = [first[0]]
    ridge_users = {}
    pos = 0
    while pos < len(queue):
        facet = queue[pos]
        pos += 1
        c_f = facets[facet][0]
        ridges = hull_facets(points, facet, list(normals) + [c_f], k - 1, nbrs)
        for ridge, (_, span) in ridges.items():
            users = ridge_users.setdefault(ridge, [])
            users.append(facet)
            if len(users) == 1:
                nxt = wrap_across(points, idxs, normals, facet, span, nbrs)
                if nxt[0] not in facets:
                    facets[nxt[0]] = (nxt[1], nxt[2])
                    queue.append(nxt[0])
    verify_ridge_pairing(ridge_users)
    return facets


def edge_structure(points):
    """Maximal inner product between distinct vertices and the corresponding neighbour sets."""
    n = len(points)
    best = None
    pairs = []
    for i in range(n):
        for j in range(i + 1, n):
            d = zdot(points[i], points[j])
            if best is None or zsign(zsub(d, best)) > 0:
                best = d
                pairs = [(i, j)]
            elif d == best:
                pairs.append((i, j))
    nbrs = [set() for _ in range(n)]
    for i, j in pairs:
        nbrs[i].add(j)
        nbrs[j].add(i)
    return best, nbrs


# ============================================================================
# pi-rationality predicates (Niven; Q(sqrt 5) extension) and the four classes
# ============================================================================

def cheb_hom(n: int, p: int, q: int) -> int:
    """q^n * C_n(p/q) for the Chebyshev-type C_n(2 cos x) = 2 cos(n x)."""
    c0, c1 = 2, p
    for _ in range(n - 1):
        c0, c1 = c1, p * c1 - q * q * c0
    return c1 if n >= 1 else c0


def is_pi_rational_rat(val: Fraction) -> bool:
    """Niven: t = 2 cos(theta) rational with theta/pi rational iff t in {-2, -1, 0, 1, 2}."""
    return val.denominator == 1 and abs(val.numerator) <= 2


def is_pi_rational_sq_rat(val: Fraction) -> bool:
    """t^2 = 4 cos^2(theta) rational: pi-rational iff t^2 in {0, 1, 2, 3, 4}."""
    return val.denominator == 1 and 0 <= val.numerator <= 4


def is_pi_rational_q5(t: Q5) -> bool:
    """
    t = 2 cos(theta) in Q(sqrt 5) with theta/pi rational: t rational (Niven) or
    t = (+-1 +- sqrt5)/2 (the conjugates of 2 cos(pi/5)); 2 cos(2 pi k/n) has degree
    phi(n)/2, and the only quadratic case inside Q(sqrt 5) is n in {5, 10}.
    """
    if t.b == 0:
        return is_pi_rational_rat(t.a)
    return abs(t.a) == Fraction(1, 2) and abs(t.b) == Fraction(1, 2)


def is_pi_rational_sq_q5(u: Q5) -> bool:
    """u = t^2: 2 cos(2 theta) = u - 2, and theta/pi is rational iff 2 theta/pi is."""
    return is_pi_rational_q5(u - Q5(2))


def dichotomy_class(pack_rational: bool, cov_rational: bool) -> str:
    if pack_rational:
        return "Class I" if cov_rational else "Class II"
    return "Class IV" if cov_rational else "Class III"


# ============================================================================
# Section 1: AST hygiene of this file (no floats, no bare asserts, no `/`)
# ============================================================================

def audit_self_ast(script_path: str) -> dict:
    with open(script_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=script_path)
    asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
    floats = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float))
    float_calls = sum(1 for n in ast.walk(tree)
                      if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float")
    divs = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Div))
    check_cond(asserts == 0, "ERR_AST_BARE_ASSERT", f"{asserts} bare assert statement(s)")
    check_cond(floats + float_calls == 0, "ERR_AST_FLOAT_FOUND", f"{floats} float literal(s), {float_calls} float() call(s)")
    check_cond(divs == 0, "ERR_AST_DIV_FOUND", f"{divs} true-division operator(s)")
    return {"bare_asserts": 0, "float_literals": 0, "float_calls": 0, "ast_div_nodes": 0}


# ============================================================================
# Section 2: S^1 polygons and the regular families alpha_d, beta_d, gamma_d
# ============================================================================

# (N, t_pack = 2 cos(2 pi/N), t_cov^2 = 4 cos^2(pi/N)) for the Chebyshev cross-check
NGON_CHEBYSHEV_TABLE = ((3, -1, 1), (4, 0, 2), (6, 1, 3))


def verify_ngon_chebyshev(table=NGON_CHEBYSHEV_TABLE) -> list:
    """t_pack = 2cos(2 pi/N) satisfies C_N(t) = 2, and t_cov^2 - 2 = 2cos(2 pi/N) = t_pack."""
    for n_sides, t_pack, t_cov_sq in table:
        check_cond(cheb_hom(n_sides, t_pack, 1) == 2, "ERR_S1_NGON", f"C_{n_sides}({t_pack}) != 2")
        check_cond(t_cov_sq - 2 == t_pack, "ERR_S1_NGON", f"N={n_sides}: t_cov^2 - 2 != t_pack")
    return [row[0] for row in table]


REGULAR_FAMILY_CLASS_I = {"alpha": [2], "beta": [2, 4], "gamma": [2, 4]}


def verify_regular_families(d_max: int = 40, expected=None) -> dict:
    """alpha_d: t = -2/d, 2/d; beta_d: t = 0, t^2 = 4/d; gamma_d: t = (2d-4)/d, t^2 = 4/d."""
    expected = REGULAR_FAMILY_CLASS_I if expected is None else expected
    found = {"alpha": [], "beta": [], "gamma": []}
    for d in range(2, d_max + 1):
        cov_sq = q_make(4, d)
        rows = {
            "alpha": (is_pi_rational_rat(q_make(-2, d)), is_pi_rational_rat(q_make(2, d))),
            "beta": (is_pi_rational_rat(q_make(0, 1)), is_pi_rational_sq_rat(cov_sq)),
            "gamma": (is_pi_rational_rat(q_make(2 * d - 4, d)), is_pi_rational_sq_rat(cov_sq)),
        }
        for fam, (pk, cv) in rows.items():
            if dichotomy_class(pk, cv) == "Class I":
                found[fam].append(d)
    check_cond(found == expected, "ERR_CLASSIFICATION_MISMATCH", f"regular families Class I: {found}")
    return found


# ============================================================================
# Section 3: S^2 and S^3 polytopes from explicit vertices (full facet enumeration)
# ============================================================================

def signed_perms(base, perms, sign_positions=None):
    """All sign choices on the nonzero entries of `base`, placed by each permutation."""
    out = set()
    nz = [i for i, x in enumerate(base) if x != (0, 0)] if sign_positions is None else sign_positions
    for signs in product((1, -1), repeat=len(nz)):
        v = list(base)
        for i, s in zip(nz, signs):
            v[i] = v[i] if s == 1 else zneg(v[i])
        for p in perms:
            out.add(tuple(v[p[i]] for i in range(len(base))))
    return out


def all_perms(n):
    return list(permutations(range(n)))


def even_perms(n):
    return [p for p in permutations(range(n))
            if sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j]) % 2 == 0]


def cyclic_perms(n):
    return [tuple((i + s) % n for i in range(n)) for s in range(n)]


def build_s2_polytopes() -> dict:
    tet = [zvec(1, 1, 1), zvec(1, -1, -1), zvec(-1, 1, -1), zvec(-1, -1, 1)]
    octa = sorted(signed_perms(zvec(1, 0, 0), all_perms(3)))
    cube = sorted(signed_perms(zvec(1, 1, 1), [(0, 1, 2)]))
    ico = sorted(signed_perms(zvec(0, 1, PHI), cyclic_perms(3)))
    dod = sorted(signed_perms(zvec(1, 1, 1), [(0, 1, 2)]) | signed_perms(zvec(0, PHI_INV, PHI), cyclic_perms(3)))
    cubo = sorted(signed_perms(zvec(1, 1, 0), all_perms(3)))
    return {"tetrahedron": (tet, []), "octahedron": (octa, []), "cube": (cube, []),
            "icosahedron": (ico, []), "dodecahedron": (dod, []), "cuboctahedron": (cubo, [])}


def build_s3_polytopes() -> dict:
    ones5 = zvec(1, 1, 1, 1, 1)
    five_cell = [tuple((4, 0) if j == i else (-1, 0) for j in range(5)) for i in range(5)]
    a4 = [tuple((1, 0) if k == i else ((-1, 0) if k == j else (0, 0)) for k in range(5))
          for i in range(5) for j in range(5) if i != j]
    sixteen = sorted(signed_perms(zvec(1, 0, 0, 0), all_perms(4)))
    eight = sorted(signed_perms(zvec(1, 1, 1, 1), [(0, 1, 2, 3)]))
    twentyfour = sorted(signed_perms(zvec(1, 1, 0, 0), all_perms(4)))
    v120 = sorted(signed_perms(zvec(2, 0, 0, 0), all_perms(4)) | signed_perms(zvec(1, 1, 1, 1), [(0, 1, 2, 3)])
                  | signed_perms(zvec(PHI, 1, PHI_INV, 0), even_perms(4)))
    return {"5-cell": (five_cell, [ones5]), "16-cell": (sixteen, []), "8-cell": (eight, []),
            "24-cell": (twentyfour, []), "A4 root shell": (a4, [ones5]), "600-cell V120": (v120, [])}


def q(a, b=1):
    return Q5(q_make(a, b))


# name -> (vertices, facets, facet circumradius types, t_pack, t_cov^2, class); values in Q(sqrt 5)
POLYTOPE_EXPECTED = {
    "tetrahedron": (4, 4, 1, q(-2, 3), q(4, 9), "Class III"),
    "octahedron": (6, 8, 1, q(0), q(4, 3), "Class II"),
    "cube": (8, 6, 1, q(2, 3), q(4, 3), "Class III"),
    "icosahedron": (12, 20, 1, Q5(0, q_make(2, 5)), zphi_over(12, 16, 15), "Class III"),
    "dodecahedron": (20, 12, 1, Q5(0, q_make(2, 3)), zphi_over(12, 16, 15), "Class III"),
    "cuboctahedron": (12, 14, 2, q(1), q(2), "Class I"),
    "5-cell": (5, 5, 1, q(-1, 2), q(1, 4), "Class III"),
    "16-cell": (8, 16, 1, q(0), q(1), "Class I"),
    "8-cell": (16, 8, 1, q(1), q(1), "Class I"),
    "24-cell": (24, 24, 1, q(1), q(2), "Class I"),
    "A4 root shell": (20, 30, 2, q(1), q(5, 3), "Class II"),
    "600-cell V120": (120, 600, 1, zphi_over(0, 1, 1), zphi_over(2, 3, 2), "Class II"),
    "120-cell V600": (600, 120, 1, zphi_over(-1, 3, 2), zphi_over(2, 3, 2), "Class III"),
}


def verify_polytope(name, points, normals, expected):
    """Two-sided packing/covering computation for conv(points) from its complete facet list."""
    n_vert, n_facets, n_types, t_pack_exp, t_cov_sq_exp, cls_exp = expected
    check_cond(len(set(points)) == n_vert, "ERR_POLY_VERTEX_COUNT", f"{name}: {len(set(points))} vertices")
    r2 = zdot(points[0], points[0])
    check_cond(all(zdot(p, p) == r2 for p in points), "ERR_POLY_NORM", f"{name}: vertices not on one sphere")
    best, nbrs = edge_structure(points)
    dim = len(points[0]) - len(normals)
    facets = hull_facets(points, range(len(points)), normals, dim, nbrs)
    check_cond(len(facets) == n_facets, "ERR_POLY_FACET_COUNT", f"{name}: {len(facets)} facets")
    deepest = None
    radii = set()
    for facet, (c, span) in facets.items():
        h = zdot(c, points[span[0]])
        check_cond(zsign(h) > 0, "ERR_POLY_ORIGIN_NOT_INTERIOR", f"{name}: facet through the origin")
        cc = zdot(c, c)
        # facet circumradius^2 = r2 - h^2/|c|^2 (all tight vertices lie on this small sphere)
        radii.add(z_to_q5(r2) - z_to_q5(zmul(h, h)).div(z_to_q5(cc)))
        if deepest is None or zsign(zsub(zmul(zmul(h, h), deepest[1]), zmul(deepest[0], cc))) < 0:
            deepest = (zmul(h, h), cc)
    check_cond(len(radii) == n_types, "ERR_POLY_FACET_TYPES", f"{name}: {len(radii)} facet circumradii")
    t_pack = Q5(2) * z_to_q5(best).div(z_to_q5(r2))
    t_cov_sq = Q5(4) * z_to_q5(deepest[0]).div(z_to_q5(zmul(deepest[1], r2)))
    check_cond(t_pack == t_pack_exp, "ERR_POLY_PACK", f"{name}: t_pack = {t_pack}")
    check_cond(t_cov_sq == t_cov_sq_exp, "ERR_POLY_COVER", f"{name}: t_cov^2 = {t_cov_sq}")
    cls = dichotomy_class(is_pi_rational_q5(t_pack), is_pi_rational_sq_q5(t_cov_sq))
    check_cond(cls == cls_exp, "ERR_CLASSIFICATION_MISMATCH", f"{name}: {cls} != {cls_exp}")
    return {"vertices": len(points), "facets": len(facets), "facet_types": len(radii),
            "t_pack": repr(t_pack), "t_cov_sq": repr(t_cov_sq), "class": cls}, facets


def verify_zphi_norm_obstruction(a: int, b: int, q_den: int, d: int, label: str) -> int:
    """Lean `not_piRationalSqZPhi_of_norm_coprime`: d | q, d > 1 and gcd(N(a + b phi), d) = 1."""
    check_cond(q_den > 0 and d > 1 and q_den % d == 0, "ERR_ZPHI_NORM_OBSTRUCTION",
               f"{label}: d={d} is not a proper divisor of q={q_den}")
    nm = a * a + a * b - b * b
    check_cond(math.gcd(nm, d) == 1, "ERR_ZPHI_NORM_OBSTRUCTION", f"{label}: gcd(N={nm}, {d}) != 1")
    return nm


def zphisqrt2_norm(ax: int, bx: int, ay: int, by: int) -> int:
    """Absolute norm of (ax + bx phi) + (ay + by phi) sqrt2 down to Z."""
    x2 = zmul((ax, bx), (ax, bx))
    y2 = zmul((ay, by), (ay, by))
    rel = zsub(x2, zadd(y2, y2))
    return rel[0] * rel[0] + rel[0] * rel[1] - rel[1] * rel[1]


def verify_zphisqrt2_recip_obstruction(ax: int, bx: int, ay: int, by: int, label: str) -> int:
    """Lean `not_piRationalSqRecip_of_nonunit`: the reciprocal covering value is not a unit."""
    nm = zphisqrt2_norm(ax, bx, ay, by)
    check_cond(abs(nm) != 1, "ERR_ZPHISQRT2_NONUNIT_OBSTRUCTION", f"{label}: norm {nm} is a unit")
    return nm


def to25(x) -> Q25:
    return Q25(Fraction(2 * x[0] + x[1], 2), 0, Fraction(x[1], 2), 0)


def dot25(u, v) -> Q25:
    s = Q25(0)
    for a, b in zip(u, v):
        s = s + a * b
    return s


# H4 Coxeter matrix of the flag chamber walls (opposite the V, E, F, C rays)
H4_COXETER_EXPECTED = ((1, 3, 2, 2), (3, 1, 3, 2), (2, 3, 1, 5), (2, 2, 5, 1))
COXETER_FACTORS = {(0, 0): 2, (1, 0): 3, (2, 0): 4, (3, 0): 6, (1, 1): 5}


def verify_h4_chamber(v120, v600u, cell, expected=H4_COXETER_EXPECTED):
    """
    The cone spanned by the vertex/edge/face/cell rays of one 600-cell flag is a Coxeter
    chamber (dihedral angles pi/m with the H4 diagram), and its wall reflections preserve
    V120 and V600, so every point of S^3 can be moved into it (classical Coxeter theory).
    """
    va, vb, vc, vd = [v120[i] for i in cell]
    rays = [va, zvsum([va, vb]), zvsum([va, vb, vc]), zvsum([va, vb, vc, vd])]
    walls = []
    for i in range(4):
        n = zcross([rays[j] for j in range(4) if j != i])
        walls.append(n if zsign(zdot(n, rays[i])) > 0 else tuple(zneg(x) for x in n))
    coxeter = []
    for i in range(4):
        row = []
        for j in range(4):
            g = zdot(walls[i], walls[j])
            lhs = zmul((4, 0), zmul(g, g))
            base = zmul(zdot(walls[i], walls[i]), zdot(walls[j], walls[j]))
            m = 1 if i == j else 0
            for factor, order in COXETER_FACTORS.items():
                if i != j and zsign(g) <= 0 and lhs == zmul(factor, base):
                    m = order
            row.append(m)
        coxeter.append(tuple(row))
    check_cond(tuple(coxeter) == tuple(expected), "ERR_H4_COXETER", f"chamber Coxeter matrix {coxeter}")
    for n in walls:
        nn = zdot(n, n)
        for pts in (v120, v600u):
            image = {tuple(zsub(zmul(nn, x), zmul(zmul((2, 0), zdot(p, n)), y)) for x, y in zip(p, n)) for p in pts}
            check_cond(image == {zscale(nn, p) for p in pts}, "ERR_H4_REFLECTION", "wall reflection does not preserve the vertex set")
    return rays


def verify_polar_point(y, pts, expected_active, label):
    """max_v <y, v> = 1 over the unit vertices pts, attained exactly expected_active times."""
    signs = [(dot25(y, v) - Q25(1)).sign() for v in pts]
    check_cond(max(signs) <= 0, "ERR_V720_POLAR", f"{label}: a vertex exceeds the polar bound")
    active = signs.count(0)
    check_cond(active == expected_active, "ERR_V720_FACET", f"{label}: {active} active vertices")
    return active


V720_EXPECTED_W = Q25(q_make(13, 2), q_make(-5, 2), q_make(-1, 2), q_make(-1, 2))
V720_MINPOLY = (1, -26, 221, -626, 151)


def verify_v720(v120, v600u, cell, cell_index, expected_w=V720_EXPECTED_W, minpoly=V720_MINPOLY,
                expected_winner="bisect_V_E", expected_active=(1, 5)) -> dict:
    """Covering of V720 = V120 U V600 (normalised) inside the H4 chamber, in Q(sqrt 2, sqrt 5)."""
    rays_z = verify_h4_chamber(v120, v600u, cell)
    half = Q25(q_make(1, 2))
    norm_rc = Q25(0, 3, 0, 1)  # |V600 vertex| = 3 sqrt2 + sqrt10 in these coordinates
    check_cond(norm_rc * norm_rc == to25(zdot(v600u[0], v600u[0])), "ERR_V720_NORM_RC", "V600 radius mismatch")
    v120_25 = [tuple(to25(c) * half for c in v) for v in v120]
    v600_25 = [tuple(to25(c).div(norm_rc) for c in w) for w in v600u]
    hat_v = v120_25[cell[0]]
    hat_c = v600_25[cell_index]
    rays = [(name, tuple(to25(c) for c in r)) for name, r in zip("VEFC", rays_z)]
    for _, r in rays:
        dv = dot25(r, hat_v)
        dc = dot25(r, hat_c)
        check_cond(all((dot25(r, v) - dv).sign() <= 0 for v in v120_25)
                   and all((dot25(r, w) - dc).sign() <= 0 for w in v600_25),
                   "ERR_H4_CHAMBER_DOM", "chamber representative is not maximal on a ray")
    # vertices of {y in chamber : <y, hat_v> <= 1, <y, hat_c> <= 1}: scaled rays and 2-face bisectors
    cands = []
    for name, r in rays:
        dv, dc = dot25(r, hat_v), dot25(r, hat_c)
        m = dv if (dv - dc).sign() >= 0 else dc
        cands.append((f"ray_{name}", tuple(x.div(m) for x in r)))
    for (ni, ri), (nj, rj) in combinations(rays, 2):
        vi, ci, vj, cj = dot25(ri, hat_v), dot25(ri, hat_c), dot25(rj, hat_v), dot25(rj, hat_c)
        det = vi * cj - vj * ci
        if det.sign() != 0:
            a = (cj - vj).div(det)
            b = (vi - ci).div(det)
            if a.sign() > 0 and b.sign() > 0:
                cands.append((f"bisect_{ni}_{nj}", tuple(a * x + b * y for x, y in zip(ri, rj))))
    best_name, best_y = cands[0]
    for name, y in cands[1:]:
        if (dot25(y, y) - dot25(best_y, best_y)).sign() > 0:
            best_name, best_y = name, y
    check_cond(best_name == expected_winner, "ERR_V720_WINNER", f"deepest chamber point {best_name}")
    act = (verify_polar_point(best_y, v120_25, expected_active[0], "V120"),
           verify_polar_point(best_y, v600_25, expected_active[1], "V600"))
    w = dot25(best_y, best_y).div(Q25(4))
    check_cond(w == expected_w, "ERR_V720_W_MISMATCH", f"w = {w}")
    val = Q25(0)
    for coeff in minpoly:
        val = val * w + Q25(coeff)
    check_cond(val == Q25(0), "ERR_V720_MINPOLY", "w fails its minimal polynomial")
    nm = verify_zphisqrt2_recip_obstruction(7, -1, -2, -1, "V720_cov")
    return {"deepest_point": best_name, "active": list(act), "w": repr(w), "norm": nm, "class": "Class III"}


def verify_polytopes() -> dict:
    out = {}
    for name, (pts, normals) in build_s2_polytopes().items():
        out[name] = verify_polytope(name, pts, normals, POLYTOPE_EXPECTED[name])[0]
    v120 = None
    v120_facets = None
    for name, (pts, normals) in build_s3_polytopes().items():
        out[name], facets = verify_polytope(name, pts, normals, POLYTOPE_EXPECTED[name])
        if name == "600-cell V120":
            v120, v120_facets = pts, facets
    cells = [tuple(sorted(f)) for f in v120_facets]
    v600u = [zvsum([v120[i] for i in cell]) for cell in cells]
    out["120-cell V600"] = verify_polytope("120-cell V600", v600u, [], POLYTOPE_EXPECTED["120-cell V600"])[0]
    out["V720"] = verify_v720(v120, v600u, cells[0], 0)
    # Lean norm obstructions on the parameters used in Polytopes.lean
    out["lean_norms"] = {
        "icosaDodCovAlpha": verify_zphi_norm_obstruction(12, 16, 15, 3, "I/D cov"),
        "h4CovAlpha": verify_zphi_norm_obstruction(2, 3, 2, 2, "V120/V600 cov"),
        "v600PackAlpha": verify_zphi_norm_obstruction(-1, 3, 2, 2, "V600 pack"),
    }
    return out


# ============================================================================
# Section 4: simply-laced root systems A_n, D_n, E_6, E_7, E_8
# ============================================================================

def mat_inv_exact(mat):
    """Exact Gauss-Jordan inversion over Q."""
    n = len(mat)
    aug = [[Fraction(mat[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        check_cond(piv is not None, "ERR_SINGULAR_MATRIX", "singular Cartan matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [q_div(x, pv) for x in aug[col]]
        for r in range(n):
            f = aug[r][col]
            if r != col and f != 0:
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def verify_cartan_inverse(cartan, inv, label: str) -> None:
    n = len(cartan)
    for i in range(n):
        for j in range(n):
            s = sum((Fraction(cartan[i][k]) * inv[k][j] for k in range(n)), Fraction(0))
            check_cond(s == int(i == j), "ERR_CARTAN_INVERSE_MISMATCH", f"{label}: (C * C^-1)[{i},{j}] = {s}")


def cartan_a(n: int):
    return [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(n)] for i in range(n)]


def cartan_d(n: int):
    c = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n - 2):
        c[i][i + 1] = c[i + 1][i] = -1
    c[n - 3][n - 1] = c[n - 1][n - 3] = -1
    return c


def cartan_e(n: int):
    c = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for u, w in [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6), (6, 7), (7, 8)][: n - 1]:
        c[u - 1][w - 1] = c[w - 1][u - 1] = -1
    return c


def simply_laced_node_values(name: str, cartan, marks) -> list:
    """Alcove node values t_k^2 = 2 m_k^2 / (C^-1)_kk from an exactly inverted Cartan matrix."""
    n = len(cartan)
    inv = mat_inv_exact(cartan)
    verify_cartan_inverse(cartan, inv, name)
    ip = [sum(marks[i] * cartan[i][j] for i in range(n)) for j in range(n)]
    check_cond(sum(m * x for m, x in zip(marks, ip)) == 2 and min(ip) >= 0, "ERR_HIGHEST_ROOT",
               f"{name}: marks are not those of the highest root")
    return [q_div(Fraction(2 * marks[k] * marks[k]), inv[k][k]) for k in range(n)]


def verify_ade_classification_claim(name: str, cartan, marks, claimed_class: str) -> Fraction:
    """Production validator: the claimed class of a root shell must match the exact computation."""
    t2 = min(simply_laced_node_values(name, cartan, marks))
    cls = dichotomy_class(True, is_pi_rational_sq_rat(t2))
    check_cond(cls == claimed_class, "ERR_CLASSIFICATION_MISMATCH", f"{name}: computed {cls}, claimed {claimed_class}")
    return t2


def verify_unique_minimum(values, index: int, label: str) -> None:
    check_cond(all(v > values[index] for k, v in enumerate(values) if k != index), "ERR_E8_UNIQUE_MIN",
               f"{label}: node {index + 1} is not the strict minimum")


def verify_pi_rational_rat_claim(val: Fraction, claimed: bool, label: str) -> None:
    """Production validator for a claim about a rational t = 2 cos(theta)."""
    if claimed:
        check_cond(is_pi_rational_rat(val), "ERR_NONMONIC_OBSTRUCTION", f"{label}: t = {val} is not in {{-2..2}} (Niven)")
    else:
        check_cond(not is_pi_rational_rat(val), "ERR_UNEXPECTED_PI_RATIONAL", f"{label}: t = {val} is pi-rational")


def e8_roots():
    roots = [tuple(v) for i, j in combinations(range(8), 2) for si, sj in product((-2, 2), repeat=2)
             for v in [[si if k == i else (sj if k == j else 0) for k in range(8)]]]
    roots += [s for s in product((-1, 1), repeat=8) if s.count(-1) % 2 == 0]
    return roots


def verify_root_hole(roots, hole, hole_norm2: int, expected) -> Fraction:
    """t^2 = 4 <h, r>^2 / (|h|^2 |r|^2) at the hole, with the number of nearest roots (norm 8)."""
    dots = [sum(a * b for a, b in zip(hole, r)) for r in roots]
    md = max(dots)
    got = (len(roots), md, dots.count(md), q_make(4 * md * md, hole_norm2 * 8))
    check_cond(got == expected, "ERR_ROOT_HOLE", f"(roots, max dot, active, t^2) = {got}")
    return got[3]


def verify_ade_root_systems(
    max_n: int = 40,
    a_cartan_fn=cartan_a,
    d_cartan_fn=cartan_d,
    expected_class_i=([2, 3, 7], [3, 4, 8]),
    expected_exceptional=None,
) -> dict:
    a_class_i = []
    for n in range(2, max_n + 1):
        h = (n + 1) // 2
        t2 = q_make(2 * (n + 1), h * (n + 1 - h))
        if n <= 20:
            check_cond(min(simply_laced_node_values(f"A_{n}", a_cartan_fn(n), [1] * n)) == t2, "ERR_AN_FORMULA", f"A_{n}")
        if is_pi_rational_sq_rat(t2):
            a_class_i.append(n)
    d_class_i = [3]  # D_3 = A_3
    for n in range(4, max_n + 1):
        t2 = q_make(8, n)
        if n <= 20:
            nodes = simply_laced_node_values(f"D_{n}", d_cartan_fn(n), [1] + [2] * (n - 3) + [1, 1])
            check_cond(min(nodes) == t2 and nodes[n - 1] == t2, "ERR_DN_FORMULA", f"D_{n}")
        if is_pi_rational_sq_rat(t2):
            d_class_i.append(n)
    check_cond((a_class_i, d_class_i) == expected_class_i, "ERR_CLASSIFICATION_MISMATCH",
               f"A_n / D_n Class I: {a_class_i}, {d_class_i}")
    t2_e6 = verify_ade_classification_claim("E_6", cartan_e(6), [1, 2, 2, 3, 2, 1], "Class II")
    t2_e7 = verify_ade_classification_claim("E_7", cartan_e(7), [2, 2, 3, 4, 3, 2, 1], "Class II")
    t2_e8 = verify_ade_classification_claim("E_8", cartan_e(8), [2, 3, 4, 6, 5, 4, 3, 2], "Class I")
    nodes_e8 = simply_laced_node_values("E_8", cartan_e(8), [2, 3, 4, 6, 5, 4, 3, 2])
    verify_unique_minimum(nodes_e8, 0, "E_8")
    exc_exp = (q_make(3, 2), q_make(4, 3), q_make(2), q_make(9, 4)) if expected_exceptional is None else expected_exceptional
    check_cond((t2_e6, t2_e7, t2_e8, nodes_e8[1]) == exc_exp,
               "ERR_EXCEPTIONAL_T2", f"E6/E7/E8/shallow t^2 = {t2_e6}, {t2_e7}, {t2_e8}, {nodes_e8[1]}")
    verify_pi_rational_rat_claim(q_make(3, 2), False, "E_8 shallow hole t")
    e8 = e8_roots()
    e7 = [r for r in e8 if sum(r) == 0]
    e6 = [r for r in e8 if r[0] == r[1] == r[2]]
    holes = {
        "E8_deep": verify_root_hole(e8, (2, 0, 0, 0, 0, 0, 0, 0), 4, (240, 4, 14, q_make(2))),
        "E8_shallow": verify_root_hole(e8, (2, 2, 2, 2, 2, 2, 2, -2), 32, (240, 12, 8, q_make(9, 4))),
        "E7_minuscule": verify_root_hole(e7, (3, 3, -1, -1, -1, -1, -1, -1), 24, (126, 8, 27, q_make(4, 3))),
        "E6_minuscule": verify_root_hole(e6, (2, 2, 2, 0, 0, 0, 0, 0), 12, (72, 6, 16, q_make(3, 2))),
    }
    return {"A_n_class_I_2_to_40": a_class_i, "D_n_class_I_3_to_40": d_class_i,
            "E6_t_cov_sq": str(t2_e6), "E7_t_cov_sq": str(t2_e7), "E8_t_cov_sq": str(t2_e8),
            "E8_shallow_t_sq": str(nodes_e8[1]), "explicit_holes": {k: str(v) for k, v in holes.items()}}


# ============================================================================
# Section 5: Leech lattice minimal shell (196,560 vectors from the Golay code)
# ============================================================================

GOLAY_GENERATOR = 0b101011100011
GOLAY_WEIGHTS = {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}


def build_golay24(gen: int = GOLAY_GENERATOR):
    basis = []
    for i in range(12):
        w = gen << i
        basis.append(w | ((bin(w).count("1") & 1) << 23))
    words = [0]
    for b in basis:
        words = words + [c ^ b for c in words]
    weights = {}
    for c in words:
        weights[bin(c).count("1")] = weights.get(bin(c).count("1"), 0) + 1
    check_cond(weights == GOLAY_WEIGHTS, "ERR_G24_WEIGHTS", f"weight enumerator {weights}")
    return words


def leech_ip_histogram(u, golay):
    """Exact distribution of <u, v> over the 196,560 minimal vectors (coordinates scaled by sqrt 8)."""
    hist = {}

    def add(val, cnt=1):
        hist[val] = hist.get(val, 0) + cnt

    for i, j in combinations(range(24), 2):            # shape (+-4, +-4, 0^22)
        for si, sj in product((-4, 4), repeat=2):
            add(si * u[i] + sj * u[j])
    for c in golay:                                     # shape (+-2^8, 0^16), even minus signs
        if bin(c).count("1") == 8:
            dp = {(0, 0): 1}
            for i in range(24):
                if (c >> i) & 1:
                    nxt = {}
                    for (par, s), cnt in dp.items():
                        nxt[(par, s + 2 * u[i])] = nxt.get((par, s + 2 * u[i]), 0) + cnt
                        nxt[(1 - par, s - 2 * u[i])] = nxt.get((1 - par, s - 2 * u[i]), 0) + cnt
                    dp = nxt
            for (par, s), cnt in dp.items():
                if par == 0:
                    add(s, cnt)
    total = sum(u)
    for c in golay:                                     # shape (-+3, +-1^23) from codewords
        base = total - 2 * sum(u[i] for i in range(24) if (c >> i) & 1)
        for j in range(24):
            add(base + (4 * u[j] if (c >> j) & 1 else -4 * u[j]))
    return hist


LEECH_SHELL_HISTOGRAM = {-32: 1, -16: 4600, -8: 47104, 0: 93150, 8: 47104, 16: 4600, 32: 1}


def sphere_moments(dim: int, count: int) -> list:
    """Exact E_{S^(dim-1)}[t^(2k)] for k < count."""
    moms = [Fraction(1)]
    for k in range(1, count):
        moms.append(moms[-1] * q_make(2 * k - 1, dim + 2 * k - 2))
    return moms


def verify_design_moments(hist, norm2: int, design_degree: int) -> int:
    """Even moments of <v0, v>/|v|^2 match S^23 through `design_degree`, and fail at the next even degree."""
    total = sum(hist.values())
    moms = sphere_moments(24, design_degree + 2)
    for k in range(design_degree + 2):
        emp = q_div(sum((cnt * q_make(d, norm2) ** (2 * k) for d, cnt in hist.items()), Fraction(0)), Fraction(total))
        if 2 * k <= design_degree:
            check_cond(emp == moms[k], "ERR_LEECH_DESIGN", f"moment {2 * k}: {emp} != {moms[k]}")
        else:
            check_cond(emp != moms[k], "ERR_LEECH_DESIGN_STRENGTH", f"moment {2 * k} unexpectedly matches")
    return design_degree


def eval_leech_design_cert(q_coeffs) -> Fraction:
    """E_{S^23}[(2t - 1) Q(t)^2] for deg Q <= 5, which must be positive."""
    check_cond(len(q_coeffs) <= 6, "ERR_DESIGN_DEGREE", "certificate degree exceeds the 11-design range")
    moms = sphere_moments(24, 7)
    mom = [moms[i >> 1] if i % 2 == 0 else Fraction(0) for i in range(12)]
    exp_val = Fraction(0)
    for i, a in enumerate(q_coeffs):
        for j, b in enumerate(q_coeffs):
            exp_val += a * b * (2 * mom[i + j + 1] - mom[i + j])
    check_cond(exp_val > 0, "ERR_DESIGN_CERT_NONPOSITIVE", f"E[f] = {exp_val} <= 0")
    return exp_val


def verify_leech_point(golay, u, norm2: int, expected) -> Fraction:
    """(max <u, v>, number of maximisers, t^2 = 4 max^2 / (|u|^2 * 32)) over the full shell."""
    hist = leech_ip_histogram(u, golay)
    md = max(hist)
    got = (md, hist[md], q_make(4 * md * md, norm2 * 32))
    check_cond(got == expected, "ERR_LEECH_POINT", f"(max, active, t^2) = {got}")
    return got[2]


LEECH_DESIGN_LOWER = Fraction(1)     # degree-9 certificate: t_cov^2 > 1
LEECH_TYPE3_UPPER = Fraction(3, 2)   # Type-3 point: t_cov^2 <= 3/2


def verify_leech_decoupling_claim(t2_claim: Fraction) -> Fraction:
    """A claimed spherical covering value must lie in (1, 3/2]; then it is not pi-rational."""
    check_cond(LEECH_DESIGN_LOWER < t2_claim, "ERR_LEECH_DECOUPLING_VIOLATION", f"{t2_claim} <= 1 contradicts the design bound")
    check_cond(t2_claim <= LEECH_TYPE3_UPPER, "ERR_LEECH_DECOUPLING_VIOLATION", f"{t2_claim} > 3/2 contradicts the Type-3 bound")
    return t2_claim


def verify_leech_decoupling(expected_hist=LEECH_SHELL_HISTOGRAM, expected_cert=None) -> dict:
    golay = build_golay24()
    v0 = [4, 4] + [0] * 22
    hist = leech_ip_histogram(v0, golay)
    check_cond(hist == expected_hist, "ERR_LEECH_HIST", f"inner-product distribution {hist}")
    strength = verify_design_moments(hist, 32, 10)
    cert = eval_leech_design_cert([0, -1, -1, 12, 20])
    cert_exp = q_make(5, 4368) if expected_cert is None else expected_cert
    check_cond(cert == cert_exp, "ERR_LEECH_CERT_VALUE", f"E[f] = {cert}")
    t2_deep = verify_leech_point(golay, [4] + [0] * 23, 16, (16, 46, q_make(2)))
    t2_type3 = verify_leech_point(golay, [5] + [1] * 23, 48, (24, 552, q_make(3, 2)))
    dodecad = next(c for c in golay if bin(c).count("1") == 12)
    t2_dodecad = verify_leech_point(golay, [2 * ((dodecad >> i) & 1) for i in range(24)], 48, (24, 552, q_make(3, 2)))
    verify_leech_decoupling_claim(t2_type3)
    return {"shell_size": sum(hist.values()), "design_strength": strength, "design_certificate": str(cert),
            "deep_hole_t_sq": str(t2_deep), "type3_t_sq": str(t2_type3), "dodecad_t_sq": str(t2_dodecad),
            "spherical_interval": "(1, 3/2]"}


# ============================================================================
# Section 6: Galois-conjugate escape witnesses in Z[sqrt 2]
# ============================================================================

def check_galois_escape_zsqrt2(x: ZSqrt2, label: str) -> None:
    """|sigma(x)| > 2 for the conjugate sigma, which rules out x = 2 cos(rational * pi)."""
    y = x.conj()
    check_cond((y - ZSqrt2(2)).is_pos() or (-y - ZSqrt2(2)).is_pos(), "ERR_GALOIS_ESCAPE_OBSTRUCTION",
               f"{label}: |sigma(x)| <= 2")


def verify_galois_witness(x: ZSqrt2, b: int, c: int, lo: int, hi: int, shift: int, label: str) -> None:
    """x^2 + b x + c = 0, lo < x < hi, and the conjugate of x - shift escapes [-2, 2]."""
    check_cond(x * x + ZSqrt2(b) * x + ZSqrt2(c) == ZSqrt2(0), "ERR_GALOIS_MINPOLY", f"{label}: minimal polynomial")
    check_cond((x - ZSqrt2(lo)).is_pos() and (ZSqrt2(hi) - x).is_pos(), "ERR_GALOIS_INTERVAL", f"{label}: interval")
    check_galois_escape_zsqrt2(x - ZSqrt2(shift), label)


def verify_galois_escape() -> dict:
    verify_galois_witness(ZSqrt2(-1, 1), 2, -1, -2, 2, 0, "monicDeg2Witness")
    verify_galois_witness(ZSqrt2(3, -1), -6, 7, 0, 4, 2, "monicDeg4Witness")
    return {"deg2_witness": "t = -1 + sqrt2", "deg4_witness": "t^2 = 3 - sqrt2"}


# ============================================================================
# Section 7: Lean 4.36.0 project audit (static + live)
# ============================================================================

LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_MODULES = (
    "PiDichotomy/ChebyshevObstruction.lean",
    "PiDichotomy/Polytopes.lean",
    "PiDichotomy/RootSystems.lean",
    "PiDichotomy/LeechDecoupling.lean",
    "PiDichotomy/UniversalTheorem.lean",
)
LEAN_FILES = ("PiDichotomy.lean",) + LEAN_MODULES + ("VerifyAxioms.lean",)
FORBIDDEN_LEAN_TOKENS = (
    "sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "Classical",
    "ofReduceBool", "trustCompiler", "set_option", "partial", "opaque", "sorryAx",
    "noncomputable", "macro_rules", "elab", "run_cmd",
)
PERMITTED_AXIOM_SETS = ((), ("propext",), ("Quot.sound",), ("Quot.sound", "propext"))  # sorted tuples


def strip_lean_comments(src: str) -> str:
    """Remove nested `/- ... -/` block comments and `--` line comments; string literals are kept."""
    out = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 0
            while i < n:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                    if depth == 0:
                        break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            if depth != 0:
                raise VerifierError("ERR_LEAN_UNTERMINATED_COMMENT", "unterminated block comment")
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            if j >= n:
                raise VerifierError("ERR_LEAN_UNTERMINATED_STRING", "unterminated string literal")
            out.append(src[i:j + 1])
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def scan_forbidden_tokens(code: str) -> list:
    return [tok for tok in FORBIDDEN_LEAN_TOKENS
            if re.search(r"(?<![A-Za-z0-9_'])" + re.escape(tok) + r"(?![A-Za-z0-9_'])", code)]


def extract_public_theorems(code: str) -> list:
    """Fully qualified names of all non-private `theorem` declarations (namespace-aware)."""
    scopes = []
    names = []
    for line in code.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([\w.]+)", line)
        m_sec = re.match(r"^\s*section\b", line)
        m_end = re.match(r"^\s*end\b", line)
        m_thm = re.match(r"^\s*(?:@\[[^\]]*\]\s*)?(private\s+|protected\s+)?theorem\s+([\w.']+)", line)
        if m_ns:
            scopes.append(m_ns.group(1))
        elif m_sec:
            scopes.append("")
        elif m_end:
            check_cond(bool(scopes), "ERR_LEAN_SCOPE", "`end` without an open namespace/section")
            scopes.pop()
        elif m_thm and m_thm.group(1) != "private ":
            names.append(".".join([s for s in scopes if s] + [m_thm.group(2)]))
    return names


def parse_and_validate_axiom_output(output_text: str) -> dict:
    """Parse `#print axioms` output into {theorem: axioms}; only the four permitted sets are allowed."""
    result = {}
    for line in re.sub(r"\n[ \t]+", " ", output_text).splitlines():
        line = line.strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        m_deps = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if m_none:
            result[m_none.group(1)] = ()
        elif m_deps:
            axioms = tuple(sorted(tok.strip() for tok in m_deps.group(2).split(",")))
            check_cond(axioms in PERMITTED_AXIOM_SETS, "ERR_FORBIDDEN_AXIOM", f"{m_deps.group(1)} uses {list(axioms)}")
            result[m_deps.group(1)] = axioms
        elif line:
            raise VerifierError("ERR_AXIOM_OUTPUT_UNPARSED", f"unexpected output line: {line[:120]}")
    return result


def default_run_cmd(cmd, cwd):
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)
    return proc.returncode, proc.stdout, proc.stderr


def read_text(track_dir: str, rel: str) -> str:
    full = os.path.join(track_dir, rel)
    check_cond(os.path.isfile(full), "ERR_MISSING_LEAN_FILE", f"missing {rel}")
    with open(full, "r", encoding="utf-8") as fh:
        return fh.read()


def audit_lean_project(track_dir: str, live_lean: bool, run_cmd=None) -> dict:
    tc = read_text(track_dir, "lean-toolchain").strip()
    check_cond(tc == LEAN_TOOLCHAIN, "ERR_LEAN_TOOLCHAIN", f"toolchain {tc}")
    manifest = json.loads(read_text(track_dir, "lake-manifest.json"))
    check_cond(manifest.get("packages") == [] and manifest.get("name") == "PiDichotomy", "ERR_LEAN_DEPS",
               "lake-manifest.json must have no packages and name PiDichotomy")
    lakefile = strip_lean_comments(read_text(track_dir, "lakefile.toml"))
    check_cond("require" not in lakefile and 'name = "PiDichotomy"' in lakefile, "ERR_LEAN_DEPS",
               "lakefile.toml must declare PiDichotomy without dependencies")
    theorems = []
    for rel in LEAN_FILES:
        code = strip_lean_comments(read_text(track_dir, rel))
        hits = scan_forbidden_tokens(code)
        check_cond(not hits, "ERR_FORBIDDEN_LEAN_TOKEN", f"{rel}: forbidden token(s) {hits}")
        if rel in LEAN_MODULES:
            theorems += extract_public_theorems(code)
    check_cond(len(theorems) == len(set(theorems)), "ERR_LEAN_DUPLICATE_THEOREM", "duplicate theorem names")
    audited = re.findall(r"#print\s+axioms\s+(\S+)", strip_lean_comments(read_text(track_dir, "VerifyAxioms.lean")))
    check_cond(sorted(audited) == sorted(theorems), "ERR_AXIOM_AUDIT_SET_MISMATCH",
               f"VerifyAxioms.lean differs: missing {sorted(set(theorems) - set(audited))[:5]}, "
               f"extra {sorted(set(audited) - set(theorems))[:5]}")
    summary = {"lean_files_checked": len(LEAN_FILES), "public_theorems": len(theorems),
               "forbidden_tokens_scanned": len(FORBIDDEN_LEAN_TOKENS)}
    if not live_lean:
        summary["axiom_verification_mode"] = "static_only"
        return summary
    run_cmd = default_run_cmd if run_cmd is None else run_cmd
    rc, out, err = run_cmd(["lake", "build"], track_dir)
    check_cond(rc == 0, "ERR_LAKE_BUILD_FAILED", f"lake build RC={rc}: {err[-300:]}")
    check_cond("warning" not in (out + err).lower(), "ERR_LEAN_BUILD_WARNING", "lake build reported warnings")
    rc, out, err = run_cmd(["lake", "env", "lean", "VerifyAxioms.lean"], track_dir)
    check_cond(rc == 0, "ERR_VERIFY_AXIOMS_FAILED", f"VerifyAxioms RC={rc}: {err[-300:]}")
    parsed = parse_and_validate_axiom_output(out)
    check_cond(sorted(parsed) == sorted(theorems), "ERR_AXIOM_AUDIT_SET_MISMATCH",
               f"live output differs: missing {sorted(set(theorems) - set(parsed))[:5]}, "
               f"extra {sorted(set(parsed) - set(theorems))[:5]}")
    histogram = {}
    for axioms in parsed.values():
        key = "[" + ", ".join(axioms) + "]"
        histogram[key] = histogram.get(key, 0) + 1
    summary.update({"axiom_verification_mode": "live_lean", "lake_build_rc": 0, "verify_axioms_rc": 0,
                    "theorems_audited": len(parsed), "axiom_sets": histogram})
    return summary


# ============================================================================
# Section 8: negative controls (each must fail inside a production validator)
# ============================================================================

def expect_failure(name: str, expected_code: str, fn) -> str:
    try:
        fn()
    except VerifierError as exc:
        check_cond(exc.code == expected_code, "ERR_CONTROL_WRONG_CODE", f"{name}: expected {expected_code}, got {exc.code}")
        return f"{name}->{expected_code}"
    raise VerifierError("ERR_CONTROL_UNEXPECTED_PASS", f"{name}: negative control passed (expected {expected_code})")


def negative_controls() -> list:
    bad_inv = mat_inv_exact(cartan_e(6))
    bad_inv[0][0] = bad_inv[0][0] + q_make(1, 3)
    controls = [
        ("NC01_CLAIM_A5_CLASS_I", "ERR_CLASSIFICATION_MISMATCH",
         lambda: verify_ade_classification_claim("A_5", cartan_a(5), [1] * 5, "Class I")),
        ("NC02_CLAIM_D6_CLASS_I", "ERR_CLASSIFICATION_MISMATCH",
         lambda: verify_ade_classification_claim("D_6", cartan_d(6), [1, 2, 2, 2, 1, 1], "Class I")),
        ("NC03_CLAIM_E8_SHALLOW_PI_RATIONAL", "ERR_NONMONIC_OBSTRUCTION",
         lambda: verify_pi_rational_rat_claim(q_make(3, 2), True, "E_8 shallow hole t")),
        ("NC04_CLAIM_NORM_OBSTRUCTION_FOR_PI_OVER_4", "ERR_ZPHI_NORM_OBSTRUCTION",
         lambda: verify_zphi_norm_obstruction(4, 0, 2, 2, "t^2 = 4/2 (pi/4)")),
        ("NC05_CLAIM_UNIT_RECIPROCAL_OBSTRUCTED", "ERR_ZPHISQRT2_NONUNIT_OBSTRUCTION",
         lambda: verify_zphisqrt2_recip_obstruction(1, 0, 0, 0, "w = 1 (pi/3)")),
        ("NC06_CLAIM_RATIONAL_T_ESCAPES", "ERR_GALOIS_ESCAPE_OBSTRUCTION",
         lambda: check_galois_escape_zsqrt2(ZSqrt2(1, 0), "t = 1")),
        ("NC07_PERTURB_LEECH_CERTIFICATE", "ERR_DESIGN_CERT_NONPOSITIVE",
         lambda: eval_leech_design_cert([0, 0, 1])),
        ("NC08_CONFLATE_LEECH_DEEP_HOLE_WITH_SHELL", "ERR_LEECH_DECOUPLING_VIOLATION",
         lambda: verify_leech_decoupling_claim(q_make(2))),
        ("NC09_PERTURB_E6_CARTAN_INVERSE", "ERR_CARTAN_INVERSE_MISMATCH",
         lambda: verify_cartan_inverse(cartan_e(6), bad_inv, "E_6 perturbed")),
        ("NC10_CLASSICAL_CHOICE_AXIOM", "ERR_FORBIDDEN_AXIOM",
         lambda: parse_and_validate_axiom_output("'PiDichotomy.t' depends on axioms: [propext, Classical.choice]\n")),
    ]
    return [expect_failure(name, code, fn) for name, code, fn in controls]


# ============================================================================
# Entry point
# ============================================================================

def main(argv=None, run_cmd=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    track_dir = os.path.dirname(os.path.abspath(__file__))
    summary = {
        "ast_hygiene": audit_self_ast(os.path.abspath(__file__)),
        "s1_ngon_chebyshev": verify_ngon_chebyshev(),
        "regular_families_class_I": verify_regular_families(),
        "polytopes": verify_polytopes(),
        "ade_root_systems": verify_ade_root_systems(),
        "leech": verify_leech_decoupling(),
        "galois_escape": verify_galois_escape(),
        "lean_audit": audit_lean_project(track_dir, "--static-lean" not in argv, run_cmd),
        "negative_controls": negative_controls(),
        "verdict": "PASS",
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
