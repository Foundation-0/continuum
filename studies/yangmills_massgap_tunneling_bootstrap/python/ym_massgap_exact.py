"""Pure-stdlib zero-float exact rational verifier for 2D Yang-Mills mass gap and 1D tunneling.

Independently verifies:
  1. 2D Yang-Mills O(dx) x O(dy) Weyl-algebra dual lower bounds (A1, E, B1, B2)
     via exact Graded Diagonal Congruence Bareiss PD checks + explicit Weyl-algebra identity
     D + D^dagger == 0 (zero RREF, zero floating-point operations).
  2. Exact-Q Bazley-Fox + Machin pi + Taylor sin + Gershgorin inflation + Newton-Schulz +
     rank-r deflation certificates for 2D YM strip, E1(A1), E2(A1), and 10 1D double-well sectors.
  3. Exact-Q 2D and 1D unnormalized Hermite variational upper bounds, 2x2 Courant-Fischer,
     and Temple-Kato lower bounds, certifying the unconditional 2D YM mass gap E1 - E0 > 0
     and strictly positive 1D instanton tunneling splittings for a in {1, 3/2, 2, 5/2, 3}.
"""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path


# =============================================================================
# Zero-float rational parsing, formatting & Graded Diagonal Bareiss PD check
# =============================================================================

def parse_frac(s: str) -> Fraction:
    if not isinstance(s, str) or not s:
        raise ValueError(f"Expected non-empty rational string, got {s!r}")
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError(f"Invalid rational string: {s!r}")
        p = int(parts[0])
        q = int(parts[1])
        if q <= 0:
            raise ValueError(f"Non-positive denominator in {s!r}")
        return Fraction(p, q)
    return Fraction(int(s), 1)


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def rat_to_dec10(q: Fraction, round_up: bool = False) -> str:
    """Pure-integer 10-decimal-place floor (or ceil) string, zero float operations."""
    scale = 10**10
    p = q.numerator * scale
    d = q.denominator
    if round_up:
        scaled = -((-p) // d)
    else:
        scaled = p // d
    neg = scaled < 0
    if neg:
        scaled = -scaled
    ip = scaled // scale
    fp = scaled % scale
    sign = "-" if neg else ""
    return f"{sign}{ip}.{fp:010d}"


def rat_to_sci12(q: Fraction, round_up: bool = False) -> str:
    """Pure-integer 12-significant-digit scientific string for positive rationals, zero floats."""
    if q <= 0:
        raise ValueError(f"Expected positive rational for sci12, got {q}")
    p = q.numerator
    d = q.denominator
    exp = 0
    while p >= 10 * d:
        d *= 10
        exp += 1
    while p < d:
        p *= 10
        exp -= 1
    scale = 10**12
    num = p * scale
    if round_up:
        val = (num + d - 1) // d
    else:
        val = num // d
    if val >= 10 * scale:
        val //= 10
        exp += 1
    lead = val // scale
    frac = val % scale
    sign = "+" if exp >= 0 else "-"
    return f"{lead}.{frac:012d}e{sign}{abs(exp):02d}"


def _min_sq_root_mult(den: int) -> int:
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    res = 1
    rem = den
    for p in small_primes:
        if rem == 1:
            break
        e = 0
        while rem % p == 0:
            rem //= p
            e += 1
        if e > 0:
            res *= p ** ((e + 1) // 2)
    if rem > 1:
        r = math.isqrt(rem)
        res *= r if r * r == rem else rem
    return res


def graded_bareiss_is_pd_q(mat: list[list[Fraction]]) -> bool:
    """Exact zero-float strict PD check via Graded Diagonal Congruence + Bareiss elimination."""
    n = len(mat)
    if n == 0:
        return False
    for i in range(n):
        if len(mat[i]) != n:
            raise ValueError("Non-square matrix in PD check")
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                raise ValueError(f"Asymmetric matrix at ({i},{j})")

    # Positive diagonal congruence s_i > 0 clearing denominators while keeping bit-widths small
    s_num = [_min_sq_root_mult(mat[i][i].denominator) for i in range(n)]
    for i in range(n):
        si = s_num[i]
        row_i = mat[i]
        for j in range(i + 1, n):
            dij = row_i[j].denominator
            if dij == 1:
                continue
            g = math.gcd(dij, si * s_num[j])
            rem = dij // g
            if rem > 1:
                s_num[j] *= rem

    A = [[(mat[i][j].numerator * (s_num[i] * s_num[j] // mat[i][j].denominator)) for j in range(n)]
         for i in range(n)]

    # Remove common powers of 2 per row/col (s_i -> s_i / 2^shift > 0)
    for i in range(n):
        if A[i][i] <= 0:
            return False
        v2_diag = (A[i][i] & -A[i][i]).bit_length() - 1
        shift = v2_diag // 2
        for j in range(n):
            if j != i and A[i][j] != 0:
                v2_off = (A[i][j] & -A[i][j]).bit_length() - 1
                if v2_off < shift:
                    shift = v2_off
        if shift > 0:
            for j in range(n):
                if j == i:
                    A[i][i] >>= (2 * shift)
                else:
                    A[i][j] >>= shift
                    A[j][i] >>= shift

    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = A[i][j] * piv - aik * A[k][j]
                if num % prev != 0:
                    raise RuntimeError("Exact Bareiss divisibility invariant violated")
                A[i][j] = num // prev
        prev = piv
    return True


def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    r, k, c = len(A), len(B), len(B[0])
    out = [[Fraction(0)] * c for _ in range(r)]
    for i in range(r):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(c):
                    if Bt[j]:
                        oi[j] += a * Bt[j]
    return out


# =============================================================================
# 1. Exact O(dx) x O(dy) Weyl-Algebra Dual Certificate Verifier
# =============================================================================

def p_add(p1: dict, p2: dict, sc: Fraction = Fraction(1, 1)) -> dict:
    out = dict(p1)
    for k, v in p2.items():
        nv = out.get(k, Fraction(0, 1)) + sc * v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def _mul_U_left(p: dict) -> dict:
    out: dict = {}
    for (a, b, c), v in p.items():
        k1 = (a, b + 1, c)
        out[k1] = out.get(k1, Fraction(0, 1)) + v
        if a > 0:
            k2 = (a, b, c)
            out[k2] = out.get(k2, Fraction(0, 1)) + v * (2 * a)
    return {k: v for k, v in out.items() if v}


def _mul_K_left(p: dict, d: int) -> dict:
    out: dict = {}
    for (a, b, c), v in p.items():
        binom = 1
        for j in range(b + 1):
            coeff = v * binom * (1 << (b - j))
            key = (a, j, c + 1)
            out[key] = out.get(key, Fraction(0, 1)) + coeff
            binom = binom * (b - j) // (j + 1)
        if a >= 1:
            k_u = (a - 1, b + 1, c)
            out[k_u] = out.get(k_u, Fraction(0, 1)) + v * (-4 * a)
            k_c = (a - 1, b, c)
            out[k_c] = out.get(k_c, Fraction(0, 1)) + v * (-(4 * a * (a - 1) + 2 * d * a))
    return {k: v for k, v in out.items() if v}


def mul_s1(p1: dict, p2: dict, d: int) -> dict:
    out: dict = {}
    for (a, b, c), v1 in p1.items():
        cur = {k: v * v1 for k, v in p2.items()}
        for _ in range(c):
            cur = _mul_K_left(cur, d)
        for _ in range(b):
            cur = _mul_U_left(cur)
        if a:
            cur = {(ka + a, kb, kc): kv for (ka, kb, kc), kv in cur.items()}
        out = p_add(out, cur)
    return out


def dag_s1(p: dict, d: int) -> dict:
    out: dict = {}
    for (a, b, c), v in p.items():
        cur = {(a, 0, 0): v}
        for _ in range(b):
            u_cur = _mul_U_left(cur)
            nxt: dict = {}
            for k, val in u_cur.items():
                nxt[k] = nxt.get(k, Fraction(0, 1)) - val
            for k, val in cur.items():
                nxt[k] = nxt.get(k, Fraction(0, 1)) - d * val
            cur = {k: val for k, val in nxt.items() if val}
        for _ in range(c):
            cur = _mul_K_left(cur, d)
        out = p_add(out, cur)
    return out


def mul_sv1(ps: dict, pv: dict, d: int) -> dict:
    out: dict = {}
    for kind in (0, 1):
        sub = {(a, b, c): v for (a, b, c, kd), v in pv.items() if kd == kind}
        if not sub:
            continue
        prod = mul_s1(ps, sub, d)
        for (a, b, c), v in prod.items():
            out[(a, b, c, kind)] = out.get((a, b, c, kind), Fraction(0, 1)) + v
    return {k: v for k, v in out.items() if v}


def _push_v_left_past_s(kind: int, ps: dict) -> dict:
    out: dict = {}
    for (a, b, c), v in ps.items():
        if kind == 0:
            binom = 1
            for j in range(b + 1):
                sign = -1 if ((b - j) % 2 == 1) else 1
                coeff = v * binom * sign
                k0 = (a, j, c, 0)
                out[k0] = out.get(k0, Fraction(0, 1)) + coeff
                if c >= 1:
                    k1 = (a, j, c - 1, 1)
                    out[k1] = out.get(k1, Fraction(0, 1)) + coeff * (2 * c)
                binom = binom * (b - j) // (j + 1)
        else:
            binom = 1
            for j in range(b + 1):
                coeff = v * binom
                k1 = (a, j, c, 1)
                out[k1] = out.get(k1, Fraction(0, 1)) + coeff
                binom = binom * (b - j) // (j + 1)
            if a >= 1:
                binom = 1
                for j in range(b + 1):
                    sign = -1 if ((b - j) % 2 == 1) else 1
                    coeff = v * (2 * a) * binom * sign
                    k0 = (a - 1, j, c, 0)
                    out[k0] = out.get(k0, Fraction(0, 1)) + coeff
                    if c >= 1:
                        k1 = (a - 1, j, c - 1, 1)
                        out[k1] = out.get(k1, Fraction(0, 1)) + coeff * (2 * c)
                    binom = binom * (b - j) // (j + 1)
    return {k: v for k, v in out.items() if v}


def mul_vs1(pv: dict, ps: dict, d: int) -> dict:
    out: dict = {}
    for kind in (0, 1):
        sub = {(a, b, c): v for (a, b, c, kd), v in pv.items() if kd == kind}
        if not sub:
            continue
        pushed = _push_v_left_past_s(kind, ps)
        prod = mul_sv1(sub, pushed, d)
        out = p_add(out, prod)
    return out


def inner_vv1(pv1: dict, pv2: dict, d: int) -> dict:
    out: dict = {}
    for k1 in (0, 1):
        sub1 = {(a, b, c): v for (a, b, c, kd), v in pv1.items() if kd == k1}
        if not sub1:
            continue
        s1dag = dag_s1(sub1, d)
        sgn1 = Fraction(1, 1) if k1 == 0 else Fraction(-1, 1)
        for k2 in (0, 1):
            sub2 = {(a, b, c): v for (a, b, c, kd), v in pv2.items() if kd == k2}
            if not sub2:
                continue
            mid = mul_s1(s1dag, sub2, d)
            pushed = _push_v_left_past_s(k1, mid)
            for kp in (0, 1):
                tk = {(a, b, c): v * sgn1 for (a, b, c, kd), v in pushed.items() if kd == kp}
                if not tk:
                    continue
                if kp == 0 and k2 == 0:
                    contr = {(1, 0, 0): Fraction(1, 1)}
                elif kp == 0 and k2 == 1:
                    contr = {(0, 1, 0): Fraction(1, 1)}
                elif kp == 1 and k2 == 0:
                    contr = {(0, 1, 0): Fraction(1, 1), (0, 0, 0): Fraction(d, 1)}
                else:
                    contr = {(0, 0, 1): Fraction(-1, 1)}
                out = p_add(out, mul_s1(tk, contr, d))
    return out


def inner_1d(p1: dict, p2: dict, is_v: bool, d: int) -> dict:
    return inner_vv1(p1, p2, d) if is_v else mul_s1(dag_s1(p1, d), p2, d)


def mul_op2_left_s(H: dict, op: dict, tx: int, ty: int, dx: int, dy: int) -> dict:
    out: dict = {}
    for (hx, hy), hv in H.items():
        for (ox, oy), ov in op.items():
            px = mul_sv1({hx: Fraction(1)}, {ox: Fraction(1)}, dx) if tx else mul_s1({hx: Fraction(1)}, {ox: Fraction(1)}, dx)
            py = mul_sv1({hy: Fraction(1)}, {oy: Fraction(1)}, dy) if ty else mul_s1({hy: Fraction(1)}, {oy: Fraction(1)}, dy)
            c = hv * ov
            for mx, vx in px.items():
                for my, vy in py.items():
                    key = (mx, my)
                    nv = out.get(key, Fraction(0, 1)) + c * vx * vy
                    if nv:
                        out[key] = nv
                    elif key in out:
                        del out[key]
    return out


def mul_op2_right_s(op: dict, H: dict, tx: int, ty: int, dx: int, dy: int) -> dict:
    out: dict = {}
    for (ox, oy), ov in op.items():
        for (hx, hy), hv in H.items():
            px = mul_vs1({ox: Fraction(1)}, {hx: Fraction(1)}, dx) if tx else mul_s1({ox: Fraction(1)}, {hx: Fraction(1)}, dx)
            py = mul_vs1({oy: Fraction(1)}, {hy: Fraction(1)}, dy) if ty else mul_s1({oy: Fraction(1)}, {hy: Fraction(1)}, dy)
            c = ov * hv
            for mx, vx in px.items():
                for my, vy in py.items():
                    key = (mx, my)
                    nv = out.get(key, Fraction(0, 1)) + c * vx * vy
                    if nv:
                        out[key] = nv
                    elif key in out:
                        del out[key]
    return out


def dag_s2(p: dict, dx: int, dy: int) -> dict:
    out: dict = {}
    for (mx, my), v in p.items():
        px = dag_s1({mx: Fraction(1)}, dx)
        py = dag_s1({my: Fraction(1)}, dy)
        for kx, vx in px.items():
            for ky, vy in py.items():
                key = (kx, ky)
                nv = out.get(key, Fraction(0, 1)) + v * vx * vy
                if nv:
                    out[key] = nv
                elif key in out:
                    del out[key]
    return out


def inner_op2(op1: dict, op2: dict, tx: int, ty: int, dx: int, dy: int) -> dict:
    out: dict = {}
    for (m1x, m1y), v1 in op1.items():
        for (m2x, m2y), v2 in op2.items():
            px = inner_1d({m1x: Fraction(1)}, {m2x: Fraction(1)}, tx == 1, dx)
            py = inner_1d({m1y: Fraction(1)}, {m2y: Fraction(1)}, ty == 1, dy)
            c = v1 * v2
            for kx, vx in px.items():
                for ky, vy in py.items():
                    key = (kx, ky)
                    nv = out.get(key, Fraction(0, 1)) + c * vx * vy
                    if nv:
                        out[key] = nv
                    elif key in out:
                        del out[key]
    return out


def _parse_poly2(terms: list, tx: int = 0, ty: int = 0) -> dict:
    ex_x = 4 if tx == 1 else 3
    ex_y = 4 if ty == 1 else 3
    out: dict = {}
    for item in terms:
        if len(item) != 3:
            raise ValueError("Invalid Weyl polynomial term")
        mx = tuple(int(x) for x in item[0])
        my = tuple(int(y) for y in item[1])
        if len(mx) != ex_x or len(my) != ex_y:
            raise ValueError(f"Monomial arity mismatch: {mx}, {my}")
        if any(x < 0 for x in mx) or any(y < 0 for y in my):
            raise ValueError("Negative exponent in Weyl monomial")
        if tx == 1 and mx[3] not in (0, 1):
            raise ValueError("Invalid vector kind in x")
        if ty == 1 and my[3] not in (0, 1):
            raise ValueError("Invalid vector kind in y")
        v = parse_frac(item[2])
        if v:
            key = (mx, my)
            nv = out.get(key, Fraction(0, 1)) + v
            if nv:
                out[key] = nv
            elif key in out:
                del out[key]
    return out


def verify_weyl_sector(sec: dict, expected_meta: dict) -> tuple[Fraction, int]:
    name = sec["name"]
    dx = int(sec["dx"])
    dy = int(sec["dy"])
    sym_xy = bool(sec["sym_xy"])
    if (dx, dy, sym_xy) != (expected_meta["dx"], expected_meta["dy"], expected_meta["sym_xy"]):
        raise ValueError(f"Sector {name} metadata mismatch: {(dx, dy, sym_xy)}")
    H_op = _parse_poly2(sec["H_terms"], 0, 0)
    if H_op != expected_meta["H"]:
        raise ValueError(f"Sector {name} Hamiltonian does not match canonical operator")
    E_lb = parse_frac(sec["E_lb"])

    def canon_m(m: tuple) -> tuple:
        mx, my = m
        return (my, mx) if (sym_xy and my < mx) else (mx, my)

    def reduce_sym(poly: dict) -> dict:
        if not sym_xy:
            return poly
        out: dict = {}
        for m, v in poly.items():
            cm = canon_m(m)
            nv = out.get(cm, Fraction(0, 1)) + v
            if nv:
                out[cm] = nv
            elif cm in out:
                del out[cm]
        return out

    R = dict(reduce_sym(H_op))
    id_m = ((0, 0, 0), (0, 0, 0))
    R[id_m] = R.get(id_m, Fraction(0, 1)) - E_lb

    blocks = sec["blocks"]
    if not blocks:
        raise ValueError(f"Sector {name} has no PSD blocks")

    for blk in blocks:
        kind = blk["kind"]
        if kind not in ("M", "K"):
            raise ValueError(f"Invalid block kind {kind!r} in {name}")
        tx = int(blk["tx"])
        ty = int(blk["ty"])
        if tx not in (0, 1) or ty not in (0, 1):
            raise ValueError(f"Invalid tx/ty in {name}")
        ops = [_parse_poly2(op_terms, tx, ty) for op_terms in blk["ops"]]
        n = len(ops)
        Q = [[parse_frac(s) for s in row] for row in blk["Q"]]
        Yt = [[parse_frac(s) for s in row] for row in blk["Yt"]]
        if len(Q) != n or n == 0:
            raise ValueError(f"Q row count mismatch in {name}/{blk['name']}")
        d = len(Yt)
        if d == 0 or any(len(row) != d for row in Q):
            raise ValueError(f"Q/Yt dimension mismatch in {name}/{blk['name']}")
        if not graded_bareiss_is_pd_q(Yt):
            raise ValueError(f"Yt failed exact PD check in {name}/{blk['name']}")

        # Lift Y = Q * Yt * Q^T (guaranteed symmetric PSD!)
        Qt = [[Q[i][j] for i in range(n)] for j in range(d)]
        Yb = mat_mul_q(mat_mul_q(Q, Yt), Qt)

        if kind == "K":
            comms = [
                p_add(mul_op2_left_s(H_op, op, tx, ty, dx, dy),
                      mul_op2_right_s(op, H_op, tx, ty, dx, dy), Fraction(-1, 1))
                for op in ops
            ]
        else:
            comms = []

        for i in range(n):
            if Yb[i][i]:
                p_ii = reduce_sym(inner_op2(ops[i], comms[i] if kind == "K" else ops[i], tx, ty, dx, dy))
                for m, v in p_ii.items():
                    R[m] = R.get(m, Fraction(0, 1)) - Yb[i][i] * v
            for j in range(i + 1, n):
                if Yb[i][j]:
                    if kind == "K":
                        p_ij = reduce_sym(inner_op2(ops[i], comms[j], tx, ty, dx, dy))
                        p_ji = reduce_sym(inner_op2(ops[j], comms[i], tx, ty, dx, dy))
                    else:
                        p_ij = reduce_sym(inner_op2(ops[i], ops[j], tx, ty, dx, dy))
                        p_ji = reduce_sym(inner_op2(ops[j], ops[i], tx, ty, dx, dy))
                    yij = Yb[i][j]
                    for m, v in p_ij.items():
                        R[m] = R.get(m, Fraction(0, 1)) - yij * v
                    for m, v in p_ji.items():
                        R[m] = R.get(m, Fraction(0, 1)) - yij * v

    S_poly = _parse_poly2(sec["S"], 0, 0)
    Ax_poly = _parse_poly2(sec["Ax"], 0, 0)
    Ay_poly = _parse_poly2(sec["Ay"], 0, 0)

    cas_x = {
        ((1, 0, 1), (0, 0, 0)): Fraction(1, 1),
        ((0, 2, 0), (0, 0, 0)): Fraction(1, 1),
        ((0, 1, 0), (0, 0, 0)): Fraction(dx - 2, 1),
    }
    cas_y = {
        ((0, 0, 0), (1, 0, 1)): Fraction(1, 1),
        ((0, 0, 0), (0, 2, 0)): Fraction(1, 1),
        ((0, 0, 0), (0, 1, 0)): Fraction(dy - 2, 1),
    }

    D = {m: v for m, v in R.items() if v}
    if S_poly:
        comm_hs = reduce_sym(p_add(mul_op2_left_s(H_op, S_poly, 0, 0, dx, dy),
                                   mul_op2_right_s(S_poly, H_op, 0, 0, dx, dy), Fraction(-1, 1)))
        for m, v in comm_hs.items():
            D[m] = D.get(m, Fraction(0, 1)) - v
    if Ax_poly:
        px = reduce_sym(mul_op2_right_s(Ax_poly, cas_x, 0, 0, dx, dy))
        for m, v in px.items():
            D[m] = D.get(m, Fraction(0, 1)) - v
    if Ay_poly:
        py = reduce_sym(mul_op2_right_s(Ay_poly, cas_y, 0, 0, dx, dy))
        for m, v in py.items():
            D[m] = D.get(m, Fraction(0, 1)) - v
    D = {m: v for m, v in D.items() if v}

    D_dag = reduce_sym(dag_s2(D, dx, dy))
    resid = p_add(D, D_dag)
    if resid:
        raise ValueError(f"Weyl-algebra dual identity failed for {name}: {len(resid)} nonzero terms")
    return E_lb, len(blocks)


# =============================================================================
# 2. Exact-Q Bazley-Fox + Machin pi + Taylor sin + Gershgorin + Newton-Schulz
# =============================================================================

def atan_interval_q(inv_q: int, n_terms: int) -> tuple[Fraction, Fraction]:
    inv_q2 = Fraction(1, inv_q * inv_q)
    s = Fraction(0)
    term = Fraction(1, inv_q)
    for k in range(n_terms):
        t = term / (2 * k + 1)
        s = s + t if k % 2 == 0 else s - t
        term *= inv_q2
    rem = term / (2 * n_terms + 1)
    return (s, s + rem) if n_terms % 2 == 0 else (s - rem, s)


def machin_pi_interval_q() -> tuple[Fraction, Fraction]:
    a_lo, a_hi = atan_interval_q(5, 12)
    b_lo, b_hi = atan_interval_q(239, 5)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def _floor_dyadic(q: Fraction, shift: int) -> Fraction:
    D = 1 << shift
    return Fraction((q.numerator * D) // q.denominator, D)


def _ceil_dyadic(q: Fraction, shift: int) -> Fraction:
    D = 1 << shift
    return Fraction(-((-q.numerator * D) // q.denominator), D)


def _nearest_dyadic(q: Fraction, shift: int) -> Fraction:
    D = 1 << shift
    num = q.numerator * D
    den = q.denominator
    if num >= 0:
        r = (2 * num + den) // (2 * den)
    else:
        r = -((2 * (-num) + den) // (2 * den))
    return Fraction(r, D)


def sin_interval_0_halfpi_q(th_lo: Fraction, th_hi: Fraction, n_terms: int = 10) -> tuple[Fraction, Fraction]:
    def ev(th: Fraction) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        p = th
        fact = 1
        for k in range(n_terms):
            t = p / fact
            s = s + t if k % 2 == 0 else s - t
            p = p * th * th
            fact *= (2 * k + 2) * (2 * k + 3)
        rem = p / fact
        return (s, s + rem) if n_terms % 2 == 0 else (s - rem, s)
    return ev(th_lo)[0], ev(th_hi)[1]


def sin_table_q(M: int, pi_lo: Fraction, pi_hi: Fraction) -> list[tuple[Fraction, Fraction]]:
    half = M // 2
    base = [(Fraction(0), Fraction(0))] * (half + 1)
    base[half] = (Fraction(1), Fraction(1))
    for r in range(1, half):
        lo, hi = sin_interval_0_halfpi_q(Fraction(r, M) * pi_lo, Fraction(r, M) * pi_hi, 10)
        base[r] = (_floor_dyadic(lo, 34), _ceil_dyadic(hi, 34))
    tbl = []
    for r in range(2 * M):
        q = r % (2 * M)
        if q <= half:
            tbl.append(base[q])
        elif q <= M:
            tbl.append(base[M - q])
        elif q <= M + half:
            lo, hi = base[q - M]
            tbl.append((-hi, -lo))
        else:
            lo, hi = base[2 * M - q]
            tbl.append((-hi, -lo))
    return tbl


def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_scale(c, a): return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])
def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def cos_cell_table_q(L: Fraction, M: int, K_max: int, pi_lo: Fraction, pi_hi: Fraction, sin_tbl) -> dict:
    inv_pi = (Fraction(1) / pi_hi, Fraction(1) / pi_lo)
    h = L / M
    tbl = {}
    for i in range(M):
        tbl[(0, i)] = (h, h)
    for k in range(1, K_max + 1):
        coeff = iv_scale(L / k, inv_pi)
        for i in range(M):
            s1 = sin_tbl[(k * (i + 1)) % (2 * M)]
            s0 = sin_tbl[(k * i) % (2 * M)]
            tbl[(k, i)] = iv_mul(coeff, iv_sub(s1, s0))
    return tbl


def dw_cell_min_q(x0: Fraction, x1: Fraction, a_q: Fraction) -> Fraction:
    if x0 <= a_q <= x1:
        return Fraction(0)
    v0 = (x0 * x0 - a_q * a_q) ** 2
    v1 = (x1 * x1 - a_q * a_q) ** 2
    return v0 if v0 < v1 else v1


def verify_bf_cert(
    cert: dict,
    expected_kind: str,
    expected_r_deflate: int,
    pi_m_lo: Fraction,
    pi_m_hi: Fraction,
    expected_a: Fraction | None = None,
    strip_mu: Fraction | None = None,
) -> Fraction:
    name = cert["name"]
    kind = cert["kind"]
    if kind != expected_kind:
        raise ValueError(f"BF {name} kind mismatch: {kind} != {expected_kind}")
    a_q = parse_frac(cert["a"])
    if expected_a is not None and a_q != expected_a:
        raise ValueError(f"BF {name} barrier a mismatch: {a_q} != {expected_a}")
    L_q = parse_frac(cert["L"])
    M = int(cert["M"])
    K = int(cert["K"])
    eps_q = parse_frac(cert["eps"])
    mu_q = parse_frac(cert["mu"])
    r_def = int(cert["r_deflate"])
    if r_def != expected_r_deflate:
        raise ValueError(f"BF {name} r_deflate mismatch: {r_def} != {expected_r_deflate}")
    if L_q <= 0 or eps_q <= 0 or M < 4 or M % 2 != 0 or K < 1:
        raise ValueError(f"BF {name} invalid domain parameters")

    # Verify pi enclosure against independent Machin bounds
    pi_lo = parse_frac(cert["pi_lo"])
    pi_hi = parse_frac(cert["pi_hi"])
    if pi_lo <= 0 or pi_lo > pi_m_lo or pi_hi < pi_m_hi:
        raise ValueError(f"BF {name} pi interval [{pi_lo}, {pi_hi}] does not enclose Machin pi")

    sin_tbl = sin_table_q(M, pi_lo, pi_hi)
    I1 = cos_cell_table_q(L_q, M, 2 * K + 2, pi_lo, pi_hi, sin_tbl)
    h = L_q / M

    if kind in ("dw_even", "dw_odd", "ym_strip"):
        d = K
        G_mid = [[Fraction(0)] * d for _ in range(d)]
        G_rad = [[Fraction(0)] * d for _ in range(d)]
        for m1 in range(d):
            for m2 in range(m1, d):
                acc = (Fraction(0), Fraction(0))
                for i in range(M):
                    if kind == "ym_strip":
                        vmin = L_q * L_q * (i * h) * (i * h)
                    else:
                        vmin = dw_cell_min_q(i * h, (i + 1) * h, a_q)
                    inv_v = Fraction(1) / (vmin + eps_q)
                    if kind == "dw_odd":
                        c_ab = iv_scale(Fraction(1, 2), iv_sub(I1[(abs(m1 - m2), i)], I1[(m1 + m2 + 1, i)]))
                    else:
                        c_ab = iv_scale(Fraction(1, 2), iv_add(I1[(abs(m1 - m2), i)], I1[(m1 + m2, i)]))
                    acc = iv_add(acc, iv_scale(inv_v, c_ab))
                mid = (acc[0] + acc[1]) / 2
                rad = (acc[1] - acc[0]) / 2
                G_mid[m1][m2] = G_mid[m2][m1] = mid
                G_rad[m1][m2] = G_rad[m2][m1] = rad
        if kind == "dw_odd":
            W_diag = [L_q / 2 for _ in range(d)]
            Lam_lo = [(pi_lo * pi_lo / (L_q * L_q)) * Fraction(2 * m + 1, 2) ** 2 - eps_q for m in range(d)]
            tail_lo = (pi_lo * pi_lo / (L_q * L_q)) * Fraction(2 * K + 1, 2) ** 2 - eps_q
        else:
            W_diag = [L_q if m == 0 else L_q / 2 for m in range(d)]
            Lam_lo = [(pi_lo * pi_lo / (L_q * L_q)) * m * m - eps_q for m in range(d)]
            tail_lo = (pi_lo * pi_lo / (L_q * L_q)) * K * K - eps_q
        if kind in ("dw_even", "dw_odd"):
            if L_q <= a_q or (L_q * L_q - a_q * a_q) ** 2 <= mu_q:
                raise ValueError(f"BF {name} outer barrier cutoff failed")
    elif kind == "ym_2d_A1":
        if strip_mu is None or strip_mu < mu_q:
            raise ValueError(f"BF {name} strip bound {strip_mu} < mu {mu_q}")
        if L_q**4 <= mu_q:
            raise ValueError(f"BF {name} outer corner L^4 <= mu")
        basis = [(m, n) for m in range(K + 1) for n in range(m, K + 1) if m * m + n * n <= K * K]
        d = len(basis)
        w1 = [L_q if m == 0 else L_q / 2 for m in range(K + 1)]
        W_diag = [w1[m] * w1[m] if m == n else 2 * w1[m] * w1[n] for (m, n) in basis]
        Lam_lo = [(pi_lo * pi_lo / (L_q * L_q)) * (m * m + n * n) - eps_q for (m, n) in basis]
        tail_lo = (pi_lo * pi_lo / (L_q * L_q)) * (K * K + 1) - eps_q

        # Exact dyadic midpoint+radius propagation (pure rational, zero float!)
        J1_mr = {}
        for m1 in range(K + 1):
            for m2 in range(K + 1):
                for i in range(M):
                    lo, hi = iv_scale(Fraction(1, 2), iv_add(I1[(abs(m1 - m2), i)], I1[(m1 + m2, i)]))
                    mid = (lo + hi) / 2
                    rad = (hi - lo) / 2
                    mid_r = _nearest_dyadic(mid, 34)
                    J1_mr[(m1, m2, i)] = (mid_r, rad + abs(mid - mid_r))
        inv_v = [[Fraction(1) / ((i * h) ** 2 * (j * h) ** 2 + eps_q) for j in range(M)] for i in range(M)]
        P_mr = {}
        for p1 in range(K + 1):
            for p2 in range(p1, K + 1):
                arr = []
                for j in range(M):
                    sm, sr = Fraction(0), Fraction(0)
                    for i in range(M):
                        mj, rj = J1_mr[(p1, p2, i)]
                        w = inv_v[i][j]
                        sm += w * mj
                        sr += w * rj
                    arr.append((sm, sr))
                P_mr[(p1, p2)] = P_mr[(p2, p1)] = arr
        G_mid = [[Fraction(0)] * d for _ in range(d)]
        G_rad = [[Fraction(0)] * d for _ in range(d)]
        for a, (ma, na) in enumerate(basis):
            ta = [(ma, na)] if ma == na else [(ma, na), (na, ma)]
            for b in range(a, d):
                mb, nb = basis[b]
                tb = [(mb, nb)] if mb == nb else [(mb, nb), (nb, mb)]
                sm, sr = Fraction(0), Fraction(0)
                for (p1, q1) in ta:
                    for (p2, q2) in tb:
                        prow = P_mr[(p1, p2)]
                        for j in range(M):
                            m1_v, r1_v = prow[j]
                            m2_v, r2_v = J1_mr[(q1, q2, j)]
                            sm += m1_v * m2_v
                            sr += abs(m1_v) * r2_v + abs(m2_v) * r1_v + r1_v * r2_v
                G_mid[a][b] = G_mid[b][a] = sm
                G_rad[a][b] = G_rad[b][a] = sr
    else:
        raise ValueError(f"Unknown BF kind {kind!r}")

    if tail_lo <= mu_q:
        raise ValueError(f"BF {name} cosine tail cutoff failed: {tail_lo} <= {mu_q}")

    G_up = [[parse_frac(s) for s in row] for row in cert["G_up"]]
    K_q = [[parse_frac(s) for s in row] for row in cert["K_q"]]
    if len(G_up) != d or len(K_q) != d:
        raise ValueError(f"BF {name} G_up/K_q size mismatch")
    for i in range(d):
        if len(G_up[i]) != d or len(K_q[i]) != d:
            raise ValueError(f"BF {name} non-square G_up/K_q")
        for j in range(i + 1, d):
            if G_up[i][j] != G_up[j][i]:
                raise ValueError(f"BF {name} asymmetric G_up")
            if K_q[i][j] != K_q[j][i]:
                raise ValueError(f"BF {name} asymmetric K_q")

    # Exact Gershgorin diagonal-dominance proof that G_up >= G_exact!
    for a in range(d):
        diag_margin = G_up[a][a] - G_mid[a][a]
        req = G_rad[a][a]
        for b in range(d):
            if b != a:
                req += G_rad[a][b] + abs(G_up[a][b] - G_mid[a][b])
        if diag_margin < req:
            raise ValueError(f"BF {name} Gershgorin upper bound failed at row {a}")

    if not graded_bareiss_is_pd_q(G_up):
        raise ValueError(f"BF {name} G_up failed exact PD check")

    # Newton-Schulz exact lower bound: Y = 2*K_q - K_q*G_up*K_q <= G_up^{-1} <= G_exact^{-1}
    KG = mat_mul_q(K_q, G_up)
    KGK = mat_mul_q(KG, K_q)
    Y_q = [[2 * K_q[i][j] - KGK[i][j] for j in range(d)] for i in range(d)]
    H_def = [[W_diag[i] * W_diag[j] * Y_q[i][j] for j in range(d)] for i in range(d)]
    for i in range(d):
        H_def[i][i] += W_diag[i] * (Lam_lo[i] - mu_q)

    deflators = cert["deflators"]
    if len(deflators) > r_def:
        raise ValueError(f"BF {name} too many deflators: {len(deflators)} > {r_def}")
    for df in deflators:
        c_q = parse_frac(df["c"])
        if c_q <= 0:
            raise ValueError(f"BF {name} non-positive deflation scalar c={c_q}")
        u_q = [parse_frac(s) for s in df["u"]]
        if len(u_q) != d:
            raise ValueError(f"BF {name} deflator vector dimension mismatch")
        for p in range(d):
            for q in range(d):
                H_def[p][q] += c_q * u_q[p] * u_q[q]

    if not graded_bareiss_is_pd_q(H_def):
        raise ValueError(f"BF {name} deflated matrix failed exact PD check")
    return mu_q


# =============================================================================
# 3. Exact-Q 2D & 1D Unnormalized Hermite Variational & Temple-Kato
# =============================================================================

def _dyadic_frac(man: int, sh: int) -> Fraction:
    return Fraction(man << sh, 1) if sh >= 0 else Fraction(man, 1 << (-sh))


def _parse_herm_2d_vec(entries: list, px: int, py: int, sym_mode: int) -> dict[tuple[int, int], Fraction]:
    if not entries:
        raise ValueError("Empty 2D Hermite vector")
    out: dict[tuple[int, int], Fraction] = {}
    for item in entries:
        if len(item) != 4:
            raise ValueError("Invalid 2D Hermite entry")
        m, n, man, sh = int(item[0]), int(item[1]), int(item[2]), int(item[3])
        if m < 0 or n < 0:
            raise ValueError("Negative Hermite index")
        if m % 2 != px or n % 2 != py:
            raise ValueError(f"2D Hermite parity violation at ({m},{n}), expected ({px},{py})")
        if (m, n) in out:
            raise ValueError(f"Duplicate 2D Hermite mode ({m},{n})")
        out[(m, n)] = _dyadic_frac(man, sh)
    if sym_mode != 0:
        for (m, n), v in out.items():
            if sym_mode == -1 and m == n and v != 0:
                raise ValueError(f"Antisymmetric mode has nonzero diagonal ({m},{m})")
            if out.get((n, m), Fraction(0)) != sym_mode * v:
                raise ValueError(f"2D Hermite exchange symmetry violation at ({m},{n})")
    return out


def _apply_ym_2d(vd: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
    def apply_1d(d_in: dict, axis: int, is_p2: bool) -> dict:
        out: dict = {}
        s = -1 if is_p2 else 1
        for (m, n), c in d_in.items():
            if not c:
                continue
            k = m if axis == 0 else n
            for dk, fac in ((2, Fraction(s, 4)), (0, Fraction(2 * k + 1, 2)), (-2, Fraction(s * k * (k - 1), 1))):
                nk = k + dk
                if nk < 0 or not fac:
                    continue
                key = (nk, n) if axis == 0 else (m, nk)
                out[key] = out.get(key, Fraction(0)) + c * fac
        return {k: v for k, v in out.items() if v}

    p1 = apply_1d(vd, 0, True)
    p2 = apply_1d(vd, 1, True)
    xy = apply_1d(apply_1d(vd, 0, False), 1, False)
    out = dict(p1)
    for add_d in (p2, xy):
        for k, v in add_d.items():
            out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def _inner_2d_herm(d1: dict, d2: dict, w1: list[int]) -> Fraction:
    s = Fraction(0)
    for k, v1 in d1.items():
        v2 = d2.get(k)
        if v2:
            s += w1[k[0]] * w1[k[1]] * v1 * v2
    return s


def _parse_herm_1d_vec(entries: list, parity: int) -> dict[int, Fraction]:
    if not entries:
        raise ValueError("Empty 1D Hermite vector")
    out: dict[int, Fraction] = {}
    for item in entries:
        if len(item) != 3:
            raise ValueError("Invalid 1D Hermite entry")
        n, man, sh = int(item[0]), int(item[1]), int(item[2])
        if n < 0 or n % 2 != parity:
            raise ValueError(f"1D Hermite parity violation at n={n}, expected parity={parity}")
        if n in out:
            raise ValueError(f"Duplicate 1D Hermite index n={n}")
        out[n] = _dyadic_frac(man, sh)
    return out


def _apply_dw_1d(vd: dict[int, Fraction], alpha: int, a_q: Fraction) -> dict[int, Fraction]:
    inv_a = Fraction(1, alpha)
    a_f = Fraction(alpha, 1)

    def app_x2(d_in: dict[int, Fraction]) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}
        for n, c in d_in.items():
            if not c:
                continue
            for dn, fac in ((2, Fraction(1, 4)), (0, Fraction(2 * n + 1, 2)), (-2, Fraction(n * (n - 1), 1))):
                nn = n + dn
                if nn >= 0 and fac:
                    out[nn] = out.get(nn, Fraction(0)) + c * fac * inv_a
        return {k: v for k, v in out.items() if v}

    def app_p2(d_in: dict[int, Fraction]) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}
        for n, c in d_in.items():
            if not c:
                continue
            for dn, fac in ((2, Fraction(-1, 4)), (0, Fraction(2 * n + 1, 2)), (-2, Fraction(-n * (n - 1), 1))):
                nn = n + dn
                if nn >= 0 and fac:
                    out[nn] = out.get(nn, Fraction(0)) + c * fac * a_f
        return {k: v for k, v in out.items() if v}

    x2v = app_x2(vd)
    x4v = app_x2(x2v)
    p2v = app_p2(vd)
    a2 = a_q * a_q
    a4 = a2 * a2
    keys = set(vd) | set(p2v) | set(x2v) | set(x4v)
    out: dict[int, Fraction] = {}
    for n in keys:
        val = (p2v.get(n, Fraction(0)) + x4v.get(n, Fraction(0))
               - 2 * a2 * x2v.get(n, Fraction(0)) + a4 * vd.get(n, Fraction(0)))
        if val:
            out[n] = val
    return out


def _inner_1d_herm(d1: dict[int, Fraction], d2: dict[int, Fraction], w1: list[int]) -> Fraction:
    s = Fraction(0)
    for k, v1 in d1.items():
        v2 = d2.get(k)
        if v2:
            s += w1[k] * v1 * v2
    return s


# =============================================================================
# Top-level verification driver
# =============================================================================

def verify_all(results_dir: Path) -> dict:
    pi_m_lo, pi_m_hi = machin_pi_interval_q()

    # --- Part A: 2D Yang-Mills Mass Gap ---
    ym_doc = json.loads((results_dir / "ym_massgap_certs.json").read_text(encoding="utf-8"))
    if ym_doc.get("schema") != "yangmills_massgap_cert_v1":
        raise ValueError(f"Invalid YM schema: {ym_doc.get('schema')}")

    H_ym = {
        ((0, 0, 1), (0, 0, 0)): Fraction(1, 1),
        ((0, 0, 0), (0, 0, 1)): Fraction(1, 1),
        ((1, 0, 0), (1, 0, 0)): Fraction(1, 1),
    }
    H_b1 = {
        ((0, 0, 1), (0, 0, 0)): Fraction(1, 1),
        ((0, 0, 0), (0, 0, 1)): Fraction(1, 1),
        ((2, 0, 0), (0, 0, 0)): Fraction(1, 4),
        ((0, 0, 0), (2, 0, 0)): Fraction(1, 4),
        ((1, 0, 0), (1, 0, 0)): Fraction(-1, 2),
    }
    expected_sectors = {
        "A1_O1xO1": {"dx": 1, "dy": 1, "sym_xy": True,  "H": H_ym},
        "E_O3xO1":  {"dx": 3, "dy": 1, "sym_xy": False, "H": H_ym},
        "B1_O3xO3": {"dx": 3, "dy": 3, "sym_xy": True,  "H": H_b1},
        "B2_O3xO3": {"dx": 3, "dy": 3, "sym_xy": True,  "H": H_ym},
    }
    weyl_res_list = []
    weyl_lb_map: dict[str, Fraction] = {}
    for sec in ym_doc["weyl_sectors"]:
        sname = sec["name"]
        if sname not in expected_sectors or sname in weyl_lb_map:
            raise ValueError(f"Unexpected or duplicate Weyl sector {sname!r}")
        E_lb, n_blks = verify_weyl_sector(sec, expected_sectors[sname])
        weyl_lb_map[sname] = E_lb
        weyl_res_list.append({
            "name": sname,
            "dx": int(sec["dx"]),
            "dy": int(sec["dy"]),
            "sym_xy": bool(sec["sym_xy"]),
            "E_lb": frac_str(E_lb),
            "E_lb_dec10": rat_to_dec10(E_lb, round_up=False),
            "blocks_pd": n_blks,
            "weyl_residual_terms": 0,
        })
    if set(weyl_lb_map.keys()) != set(expected_sectors.keys()):
        raise ValueError("Missing required Weyl sectors")

    bf_ym = ym_doc["box_bf"]
    strip_mu = verify_bf_cert(bf_ym["strip"], "ym_strip", 0, pi_m_lo, pi_m_hi)
    a1_e1_bf_lb = verify_bf_cert(bf_ym["A1_E1"], "ym_2d_A1", 1, pi_m_lo, pi_m_hi, strip_mu=strip_mu)
    a1_e2_bf_lb = verify_bf_cert(bf_ym["A1_E2"], "ym_2d_A1", 2, pi_m_lo, pi_m_hi, strip_mu=strip_mu)

    h2 = ym_doc["herm_2d"]
    if int(h2["alpha"]) != 1:
        raise ValueError(f"Expected 2D Hermite alpha=1, got {h2['alpha']}")
    v_a1_0 = _parse_herm_2d_vec(h2["A1_E0"], 0, 0, +1)
    v_a1_1 = _parse_herm_2d_vec(h2["A1_E1"], 0, 0, +1)
    v_e_0 = _parse_herm_2d_vec(h2["E_E0"], 1, 0, 0)
    v_b1_0 = _parse_herm_2d_vec(h2["B1_E0"], 0, 0, -1)
    v_b2_0 = _parse_herm_2d_vec(h2["B2_E0"], 1, 1, +1)
    a1_e1_rr_ub = parse_frac(h2["A1_E1_rr_ub"])

    max_idx = max(max(m, n) for d in (v_a1_0, v_a1_1, v_e_0, v_b1_0, v_b2_0) for (m, n) in d) + 6
    w1 = [1] * (max_idx + 1)
    for k in range(1, len(w1)):
        w1[k] = w1[k - 1] * 2 * k

    def rayleigh_and_var_2d(v: dict) -> tuple[dict, Fraction, Fraction, Fraction]:
        Hv = _apply_ym_2d(v)
        nrm = _inner_2d_herm(v, v, w1)
        if nrm <= 0:
            raise ValueError("Zero-norm 2D Hermite vector")
        eta = _inner_2d_herm(v, Hv, w1) / nrm
        res = {k: Hv.get(k, Fraction(0)) - eta * v.get(k, Fraction(0)) for k in set(Hv) | set(v)}
        sig2 = _inner_2d_herm(res, res, w1) / nrm
        return Hv, nrm, eta, sig2

    Hv_a1_0, _, e0_a1_ub, sig2_a1_0 = rayleigh_and_var_2d(v_a1_0)
    Hv_a1_1, _, e1_a1_eta, sig2_a1_1 = rayleigh_and_var_2d(v_a1_1)
    _, _, e0_e_ub, _ = rayleigh_and_var_2d(v_e_0)
    _, _, e0_b1_ub, _ = rayleigh_and_var_2d(v_b1_0)
    _, _, e0_b2_ub, _ = rayleigh_and_var_2d(v_b2_0)

    # 2x2 Courant-Fischer upper bound for E1(A1) <= a1_e1_rr_ub: S2 > 0 and mu*S2 - T2 > 0
    S2 = [
        [_inner_2d_herm(v_a1_0, v_a1_0, w1), _inner_2d_herm(v_a1_0, v_a1_1, w1)],
        [_inner_2d_herm(v_a1_1, v_a1_0, w1), _inner_2d_herm(v_a1_1, v_a1_1, w1)],
    ]
    T2 = [
        [_inner_2d_herm(v_a1_0, Hv_a1_0, w1), _inner_2d_herm(v_a1_0, Hv_a1_1, w1)],
        [_inner_2d_herm(v_a1_1, Hv_a1_0, w1), _inner_2d_herm(v_a1_1, Hv_a1_1, w1)],
    ]
    M2 = [[a1_e1_rr_ub * S2[i][j] - T2[i][j] for j in range(2)] for i in range(2)]
    if not graded_bareiss_is_pd_q(S2):
        raise ValueError("2x2 A1 Rayleigh-Ritz overlap S2 not PD")
    if not graded_bareiss_is_pd_q(M2):
        raise ValueError("2x2 A1 Courant-Fischer upper bound mu*S2 - T2 not PD")

    # Exact Kato lower bound for E1(A1) using a1_e2_bf_lb <= E2(A1)
    if e1_a1_eta >= a1_e2_bf_lb:
        raise ValueError(f"E1(A1) eta {e1_a1_eta} >= E2(A1) bound {a1_e2_bf_lb}")
    e1_a1_tk_lb = e1_a1_eta - sig2_a1_1 / (a1_e2_bf_lb - e1_a1_eta)
    e1_a1_lb = e1_a1_tk_lb if e1_a1_tk_lb > a1_e1_bf_lb else a1_e1_bf_lb

    # Exact Temple-Kato lower bound for E0(A1) using e1_a1_lb <= E1(A1)
    if e0_a1_ub >= e1_a1_lb:
        raise ValueError(f"E0(A1) eta {e0_a1_ub} >= E1(A1) bound {e1_a1_lb}")
    e0_a1_tk_lb = e0_a1_ub - sig2_a1_0 / (e1_a1_lb - e0_a1_ub)
    e0_a1_lb = e0_a1_tk_lb if e0_a1_tk_lb > weyl_lb_map["A1_O1xO1"] else weyl_lb_map["A1_O1xO1"]

    e0_e_lb = weyl_lb_map["E_O3xO1"]
    e0_b1_lb = weyl_lb_map["B1_O3xO3"]
    e0_b2_lb = weyl_lb_map["B2_O3xO3"]

    # UNCONDITIONAL D4 sector ordering verification!
    if not (e0_a1_lb <= e0_a1_ub < e0_e_lb <= e0_e_ub):
        raise ValueError("Failed strict separation E0(A1) < E0(E)")
    if not (e0_e_ub < a1_e1_bf_lb and e0_e_ub < e1_a1_lb <= a1_e1_rr_ub):
        raise ValueError("Failed unconditional E0(E) < E1(A1)")
    if not (e0_e_ub < e0_b1_lb <= e0_b1_ub):
        raise ValueError("Failed unconditional E0(E) < min(E0(B1), E0(A2))")
    if not (e0_e_ub < e0_b2_lb <= e0_b2_ub):
        raise ValueError("Failed unconditional E0(E) < min(E0(B2), E0(A2))")

    gap_ym_lb = e0_e_lb - e0_a1_ub
    gap_ym_ub = e0_e_ub - e0_a1_lb
    if gap_ym_lb <= 0 or gap_ym_ub < gap_ym_lb:
        raise ValueError("2D YM mass gap bracket invalid")

    # --- Part B: 1D Double-Well Instanton Tunneling ---
    dw_doc = json.loads((results_dir / "dw_tunneling_certs.json").read_text(encoding="utf-8"))
    if dw_doc.get("schema") != "dw_tunneling_cert_v1":
        raise ValueError(f"Invalid DW schema: {dw_doc.get('schema')}")
    expected_barriers = [Fraction(1, 1), Fraction(3, 2), Fraction(2, 1), Fraction(5, 2), Fraction(3, 1)]
    barriers = dw_doc["barriers"]
    if len(barriers) != len(expected_barriers):
        raise ValueError(f"Expected {len(expected_barriers)} DW barriers, got {len(barriers)}")

    dw_results = []
    for item, exp_a in zip(barriers, expected_barriers):
        a_q = parse_frac(item["a"])
        if a_q != exp_a:
            raise ValueError(f"DW barrier order/value mismatch: {a_q} != {exp_a}")
        alpha = int(item["alpha"])
        if alpha < 1:
            raise ValueError(f"Invalid Hermite alpha={alpha}")
        beta_e = verify_bf_cert(item["bf_even"], "dw_even", 1, pi_m_lo, pi_m_hi, expected_a=a_q)
        beta_o = verify_bf_cert(item["bf_odd"], "dw_odd", 1, pi_m_lo, pi_m_hi, expected_a=a_q)

        ve = _parse_herm_1d_vec(item["even_vec"], 0)
        vo = _parse_herm_1d_vec(item["odd_vec"], 1)
        max_n = max(max(ve.keys()), max(vo.keys())) + 6
        w1_dw = [1] * (max_n + 1)
        for k in range(1, len(w1_dw)):
            w1_dw[k] = w1_dw[k - 1] * 2 * k

        def eval_1d(v: dict[int, Fraction], beta: Fraction) -> tuple[Fraction, Fraction]:
            Hv = _apply_dw_1d(v, alpha, a_q)
            nrm = _inner_1d_herm(v, v, w1_dw)
            if nrm <= 0:
                raise ValueError("Zero-norm 1D Hermite vector")
            eta = _inner_1d_herm(v, Hv, w1_dw) / nrm
            if eta >= beta:
                raise ValueError(f"DW a={a_q} Rayleigh {eta} >= excited bound {beta}")
            res = {k: Hv.get(k, Fraction(0)) - eta * v.get(k, Fraction(0)) for k in set(Hv) | set(v)}
            sig2 = _inner_1d_herm(res, res, w1_dw) / nrm
            lb = eta - sig2 / (beta - eta)
            return lb, eta

        e0_lb, e0_ub = eval_1d(ve, beta_e)
        e1_lb, e1_ub = eval_1d(vo, beta_o)
        gap_lb = e1_lb - e0_ub
        gap_ub = e1_ub - e0_lb
        if gap_lb <= 0 or gap_ub < gap_lb:
            raise ValueError(f"DW a={a_q} tunneling gap not strictly positive: [{gap_lb}, {gap_ub}]")

        dw_results.append({
            "a": frac_str(a_q),
            "beta_even_lb": frac_str(beta_e),
            "beta_odd_lb": frac_str(beta_o),
            "E0_even_dec10": [rat_to_dec10(e0_lb, False), rat_to_dec10(e0_ub, True)],
            "E1_odd_dec10": [rat_to_dec10(e1_lb, False), rat_to_dec10(e1_ub, True)],
            "gap_sci12": [rat_to_sci12(gap_lb, False), rat_to_sci12(gap_ub, True)],
            "gap_strictly_positive": True,
        })

    return {
        "schema": "yangmills_massgap_tunneling_receipt_v1",
        "ym_2d": {
            "weyl_sectors": weyl_res_list,
            "box_bf": {
                "strip_mu": frac_str(strip_mu),
                "A1_E1_lb": frac_str(a1_e1_bf_lb),
                "A1_E2_lb": frac_str(a1_e2_bf_lb),
            },
            "herm_2d": {
                "E0_A1_ub_dec10": rat_to_dec10(e0_a1_ub, True),
                "E0_A1_tk_lb_dec10": rat_to_dec10(e0_a1_tk_lb, False),
                "E1_A1_rr_ub": frac_str(a1_e1_rr_ub),
                "E1_A1_tk_lb_dec10": rat_to_dec10(e1_a1_tk_lb, False),
                "E0_E_ub_dec10": rat_to_dec10(e0_e_ub, True),
                "E0_B1_ub_dec10": rat_to_dec10(e0_b1_ub, True),
                "E0_B2_ub_dec10": rat_to_dec10(e0_b2_ub, True),
            },
            "unconditional_ordering_verified": True,
            "E0_dec10": [rat_to_dec10(e0_a1_lb, False), rat_to_dec10(e0_a1_ub, True)],
            "E1_dec10": [rat_to_dec10(e0_e_lb, False), rat_to_dec10(e0_e_ub, True)],
            "mass_gap_dec10": [rat_to_dec10(gap_ym_lb, False), rat_to_dec10(gap_ym_ub, True)],
        },
        "dw_1d_tunneling": dw_results,
        "status": "ALL_CERTIFICATES_VERIFIED",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Zero-float exact rational verifier.")
    parser.add_argument("--verify-all", type=Path, required=True, help="Path to results/ directory")
    args = parser.parse_args()
    receipt = verify_all(args.verify_all)
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
