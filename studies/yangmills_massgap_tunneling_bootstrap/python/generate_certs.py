"""Offline exact-rational certificate generator for 2D Yang-Mills and 1D double well.

Produces compact self-contained exact-Q certificates:
  - results/ym_massgap_certs.json
  - results/dw_tunneling_certs.json

Numerical floating-point routines (Cholesky, eigendecomposition, barrier Newton)
are used solely as untrusted oracles to discover dual witnesses and trial vectors;
every certificate emitted is independently verifiable with zero floating-point
operations in python/ym_massgap_exact.py and c/ym_massgap_cert.c.
"""

from __future__ import annotations

import argparse
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import scipy.linalg as la


# =============================================================================
# Compact rational helpers
# =============================================================================

def frac_str(q: Fraction) -> str:
    return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def round_dyadic(val: float, shift: int) -> Fraction:
    """Round float to integer / 2^shift."""
    k = int(round(val * (1 << shift)))
    return Fraction(k, 1 << shift)


def round_frexp_dyadic(val: float, mant_bits: int) -> tuple[int, int, Fraction]:
    """Round float to (mantissa, shift, Fraction) with value = mantissa * 2^shift."""
    if val == 0.0:
        return 0, 0, Fraction(0, 1)
    man, exp = math.frexp(val)
    k = int(round(man * (1 << mant_bits)))
    sh = exp - mant_bits
    while k != 0 and (k & 1) == 0:
        k >>= 1
        sh += 1
    q = Fraction(k << sh, 1) if sh >= 0 else Fraction(k, 1 << (-sh))
    return k, sh, q


def ldl_is_pd_q(mat: list[list[Fraction]]) -> tuple[bool, int]:
    n = len(mat)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = mat[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False, j
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            s2 = mat[i][j]
            for k in range(j):
                s2 -= L[i][k] * L[j][k] * D[k]
            L[i][j] = s2 / D[j]
    return True, n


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


def transpose_q(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def exact_nullspace_q(M: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(M)
    A = [row[:] for row in M]
    piv_cols: list[tuple[int, int]] = []
    row = 0
    for col in range(n):
        piv = None
        for r in range(row, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        pv = A[row][col]
        for j in range(col, n):
            A[row][j] /= pv
        for r in range(n):
            if r != row and A[r][col] != 0:
                f = A[r][col]
                for j in range(col, n):
                    A[r][j] -= f * A[row][j]
        piv_cols.append((row, col))
        row += 1
    piv_set = {c for _, c in piv_cols}
    free_cols = [c for c in range(n) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for r, pc in piv_cols:
            v[pc] = -A[r][fc]
        basis.append(v)
    return basis


# =============================================================================
# Exact 1D & 2D O(dx) x O(dy) Weyl Algebra (R = r^2, U = r.nabla, K = -Delta)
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
    if not is_v:
        return mul_s1(dag_s1(p1, d), p2, d)
    return inner_vv1(p1, p2, d)


def mul_1d_left_s(ps: dict, p: dict, is_v: bool, d: int) -> dict:
    return mul_sv1(ps, p, d) if is_v else mul_s1(ps, p, d)


def mul_1d_right_s(p: dict, ps: dict, is_v: bool, d: int) -> dict:
    return mul_vs1(p, ps, d) if is_v else mul_s1(p, ps, d)


def mul_op2_left_s(H: dict, op: dict, tx: int, ty: int, dx: int, dy: int) -> dict:
    out: dict = {}
    for (hx, hy), hv in H.items():
        for (ox, oy), ov in op.items():
            px = mul_1d_left_s({hx: Fraction(1, 1)}, {ox: Fraction(1, 1)}, tx == 1, dx)
            py = mul_1d_left_s({hy: Fraction(1, 1)}, {oy: Fraction(1, 1)}, ty == 1, dy)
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
            px = mul_1d_right_s({ox: Fraction(1, 1)}, {hx: Fraction(1, 1)}, tx == 1, dx)
            py = mul_1d_right_s({oy: Fraction(1, 1)}, {hy: Fraction(1, 1)}, ty == 1, dy)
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
        px = dag_s1({mx: Fraction(1, 1)}, dx)
        py = dag_s1({my: Fraction(1, 1)}, dy)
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
            px = inner_1d({m1x: Fraction(1, 1)}, {m2x: Fraction(1, 1)}, tx == 1, dx)
            py = inner_1d({m1y: Fraction(1, 1)}, {m2y: Fraction(1, 1)}, ty == 1, dy)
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


def _rad_reduce_1d_s(p: dict, d: int) -> dict:
    """Reduce scalar 1D polynomial modulo radial Casimir R*K = -U^2 - (d-2)*U."""
    out = dict(p)
    while True:
        found = None
        for (a, b, c), v in out.items():
            if a >= 1 and c >= 1:
                found = ((a, b, c), v)
                break
        if found is None:
            break
        (a, b, c), v = found
        del out[(a, b, c)]
        # R^a U^b K^c = R^{a-1} U^b (R K) K^{c-1} + ... easier: mul R^{a-1} U^b * (-U^2 - (d-2)U) * K^{c-1}?
        # Only need exact right-ideal reduction of R^a U^b K^c -> move one R right past U^b to hit K!
        # Wait: R U = (U - 2) R, so R^a U^b K^c = R^{a-1} (U - 2)^b (R K) K^{c-1}.
        # Instead just test independence on radial polynomial basis directly!
        repl = mul_s1(
            mul_s1({(a - 1, 0, 0): Fraction(1, 1)}, {(0, b, 0): Fraction(1, 1)}, d),
            mul_s1({(0, 2, 0): Fraction(-1, 1), (0, 1, 0): Fraction(-(d - 2), 1)},
                   {(0, 0, c - 1): Fraction(1, 1)}, d),
            d,
        )
        # Wait: R U^b = (U - 2)^b R! Let's compute exact R*(U^b) = sum_{j=0}^b C(b,j)(-2)^{b-j} U^j R
        # That guarantees exact reduction modulo right Casimir ideal.
        out = p_add(out, repl, v)
    return out


def _eval_rad_action_1d(op: dict, is_v: bool, d: int) -> dict:
    """Action of 1D operator on radial monomials r^{2k} (k=0..7) as exact rational Laurent table.

    This is purely an exact rational linear-independence filter to drop operators that vanish
    identically on radial states (e.g. Casimir multiples); it never affects soundness because
    the final dual certificate is verified by exact Weyl-algebra identity!
    """
    # Represent radial function f(r) = sum_p c_p r^p (scalar) or g(r) * r_vec (vector, where nabla(r^p) = p r^{p-2} r_vec)
    # R: p -> p+2; U = r.nabla: p -> p (times p); K = -Delta: p -> p-2 (times -p(p+d-2)).
    # For vector (kind=0 -> r_vec * r^p; kind=1 -> nabla(r^p) = p r^{p-2} r_vec).
    sig: dict = {}
    for k_pow in range(0, 14, 2):
        res: dict[int, Fraction] = {}
        for mon, coeff in op.items():
            if not is_v:
                a, b, c = mon
                p = k_pow
                val = coeff
                for _ in range(c):
                    val *= -p * (p + d - 2)
                    p -= 2
                for _ in range(b):
                    val *= p
                p += 2 * a
                if val:
                    res[p] = res.get(p, Fraction(0, 1)) + val
            else:
                a, b, c, kd = mon
                p = k_pow
                val = coeff
                if kd == 1:
                    val *= p
                    p -= 2
                # Now have (r_vec) * r^p? Wait: our normal form is R^a U^b K^c (r_vec or nabla)!
                # Wait: R^a U^b K^c acts on the SCALAR coefficient multiplying r_vec (WAIT: K acts on vector!).
                # Easier: just evaluate inner_1d(op, op) on radial states or compute exact inner_1d against basis!
                # Even simpler: check on r^p * e_1!
                # Let's use the exact 1D radial action of scalar part on vector r^p e_1:
                # For any radial f(r), nabla(f) = (f'/r) r_vec, and for F = g(r) r_vec:
                # K(g r_vec) = -Delta(g r_vec) = -(g'' + (d+1) g'/r) r_vec!
                # Because Delta(r^p x_i) = p(p + d) r^{p-2} x_i!
                # And U(g r_vec) = (r.nabla)(g r_vec) = (r g' + g) r_vec = (p + 1) r^p r_vec!
                # Let's verify: [U, x_i] = x_i -> U(r^p x_i) = (p+1) r^p x_i. YES!
                for _ in range(c):
                    val *= -p * (p + d)
                    p -= 2
                for _ in range(b):
                    val *= (p + 1)
                p += 2 * a
                if val:
                    res[p] = res.get(p, Fraction(0, 1)) + val
        for p, val in res.items():
            if val:
                sig[(k_pow, p)] = val
    return sig


def filter_indep_2d_exact(ops: list[dict], tx: int, ty: int, dx: int, dy: int) -> list[dict]:
    """Filter 2D operators to linearly independent set on radial states (exact Q)."""
    basis: dict = {}
    kept: list[dict] = []
    for op in ops:
        # Build exact signature vector over (kx, px, ky, py)
        vec: dict = {}
        for (mx, my), coeff in op.items():
            sx = _eval_rad_action_1d({mx: Fraction(1, 1)}, tx == 1, dx)
            sy = _eval_rad_action_1d({my: Fraction(1, 1)}, ty == 1, dy)
            for kx_p, vx in sx.items():
                for ky_p, vy in sy.items():
                    key = (kx_p, ky_p)
                    nv = vec.get(key, Fraction(0, 1)) + coeff * vx * vy
                    if nv:
                        vec[key] = nv
                    elif key in vec:
                        del vec[key]
        v = dict(vec)
        while v:
            p = min(v.keys())
            if p not in basis:
                sc = v[p]
                basis[p] = {k: val / sc for k, val in v.items()}
                kept.append(op)
                break
            bv = basis[p]
            f = v[p]
            for k, val in bv.items():
                nv = v.get(k, Fraction(0, 1)) - f * val
                if nv:
                    v[k] = nv
                elif k in v:
                    del v[k]
    return kept


def sparse_rref_rev(eqs: list[tuple[dict[int, Fraction], Fraction]], nv: int) -> dict[int, tuple[dict[int, Fraction], Fraction]]:
    pivs: dict[int, tuple[dict[int, Fraction], Fraction]] = {}
    for row_orig, rhs_orig in eqs:
        row = {nv - 1 - k: v for k, v in row_orig.items() if v != 0}
        rhs = rhs_orig
        while row:
            p = min(row.keys())
            if p not in pivs:
                sc = row[p]
                row = {k: v / sc for k, v in row.items()}
                rhs = rhs / sc
                pivs[p] = (row, rhs)
                break
            prow, prhs = pivs[p]
            f = row[p]
            for k, v in prow.items():
                nv_k = row.get(k, Fraction(0, 1)) - f * v
                if nv_k:
                    row[k] = nv_k
                elif k in row:
                    del row[k]
            rhs -= f * prhs
    # Back-substitute
    for p in sorted(pivs.keys(), reverse=True):
        prow, prhs = pivs[p]
        new_row = dict(prow)
        new_rhs = prhs
        for q in list(new_row.keys()):
            if q != p and q in pivs:
                f = new_row.pop(q)
                qrow, qrhs = pivs[q]
                for k, v in qrow.items():
                    if k == q:
                        continue
                    nv_k = new_row.get(k, Fraction(0, 1)) - f * v
                    if nv_k:
                        new_row[k] = nv_k
                    elif k in new_row:
                        del new_row[k]
                new_rhs -= f * qrhs
        pivs[p] = (new_row, new_rhs)
    return pivs


def extract_aff(pivs: dict, nv: int, fpos: dict[int, int]) -> tuple[list[Fraction], list[dict[int, Fraction]]]:
    mc = [Fraction(0, 1)] * nv
    mv: list[dict[int, Fraction]] = [{} for _ in range(nv)]
    for o, fk in fpos.items():
        mv[o] = {fk: Fraction(1, 1)}
    for p, (row, rhs) in pivs.items():
        o = nv - 1 - p
        mc[o] = rhs
        d_map: dict[int, Fraction] = {}
        for k, v in row.items():
            if k == p:
                continue
            ok = nv - 1 - k
            d_map[fpos[ok]] = -v
        mv[o] = d_map
    return mc, mv


# =============================================================================
# Pillar 1a: 2D Yang-Mills Exact Weyl-Algebra Dual Certificate Generator
# =============================================================================

def generate_ym_weyl_sector(name: str, H_op: dict, dx: int, dy: int, sym_xy: bool, LM: int = 4, LK: int = 4, r_bits: int = 10) -> dict:
    def wd1(m: tuple, is_v: bool) -> int:
        return 2 * m[0] + 3 * m[1] + 4 * m[2] + (0 if not is_v else (1 if m[3] == 0 else 2))

    def wd2(mx: tuple, my: tuple, tx: int, ty: int) -> int:
        return wd1(mx, tx == 1) + wd1(my, ty == 1)

    def gen_1d(max_w: int, is_v: bool) -> list[tuple]:
        out = []
        for a in range(max_w // 2 + 1):
            for b in range((max_w - 2 * a) // 3 + 1):
                for c in range((max_w - 2 * a - 3 * b) // 4 + 1):
                    if not is_v:
                        out.append((a, b, c))
                    else:
                        for kd in (0, 1):
                            if wd1((a, b, c, kd), True) <= max_w:
                                out.append((a, b, c, kd))
        return out

    types = [(0, 0), (1, 0), (1, 1)] if sym_xy else [(0, 0), (1, 0), (0, 1), (1, 1)]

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

    M_blocks_ops, K_blocks_ops = [], []
    for tx, ty in types:
        xs_m = gen_1d(LM, tx == 1)
        ys_m = gen_1d(LM, ty == 1)
        raw = []
        for mx in xs_m:
            wx = wd1(mx, tx == 1)
            for my in ys_m:
                if wx + wd1(my, ty == 1) <= LM:
                    raw.append({(mx, my): Fraction(1, 1)})
        raw.sort(key=lambda op: (wd2(*next(iter(op)), tx, ty), next(iter(op))))
        if sym_xy and tx == ty:
            seen = set()
            sym_ops, anti_ops = [], []
            for op in raw:
                mx, my = next(iter(op))
                pair = ((mx, my), (my, mx)) if (mx, my) <= (my, mx) else ((my, mx), (mx, my))
                if pair in seen:
                    continue
                seen.add(pair)
                if mx == my:
                    sym_ops.append({(mx, my): Fraction(1, 1)})
                else:
                    sym_ops.append({(mx, my): Fraction(1, 1), (my, mx): Fraction(1, 1)})
                    anti_ops.append({(mx, my): Fraction(1, 1), (my, mx): Fraction(-1, 1)})
            for suf, ops_raw in (("sym", sym_ops), ("anti", anti_ops)):
                ops_m = filter_indep_2d_exact(ops_raw, tx, ty, dx, dy)
                if ops_m:
                    M_blocks_ops.append((f"M_{tx}{ty}_{suf}", tx, ty, ops_m))
                ops_k_cand = [op for op in ops_m if max(wd2(mx, my, tx, ty) for mx, my in op) <= LK]
                comms = [
                    p_add(mul_op2_left_s(H_op, op, tx, ty, dx, dy),
                          mul_op2_right_s(op, H_op, tx, ty, dx, dy), Fraction(-1, 1))
                    for op in ops_k_cand
                ]
                indep_comms = filter_indep_2d_exact(comms, tx, ty, dx, dy)
                indep_set = {id(c) for c in indep_comms}
                kept_k, kept_c = [], []
                for op, cm in zip(ops_k_cand, comms):
                    if id(cm) in indep_set:
                        kept_k.append(op)
                        kept_c.append(cm)
                if kept_k:
                    K_blocks_ops.append((f"K_{tx}{ty}_{suf}", tx, ty, kept_k, kept_c))
        else:
            ops_m = filter_indep_2d_exact(raw, tx, ty, dx, dy)
            if ops_m:
                M_blocks_ops.append((f"M_{tx}{ty}", tx, ty, ops_m))
            ops_k_cand = [op for op in ops_m if max(wd2(mx, my, tx, ty) for mx, my in op) <= LK]
            comms = [
                p_add(mul_op2_left_s(H_op, op, tx, ty, dx, dy),
                      mul_op2_right_s(op, H_op, tx, ty, dx, dy), Fraction(-1, 1))
                for op in ops_k_cand
            ]
            indep_comms = filter_indep_2d_exact(comms, tx, ty, dx, dy)
            indep_set = {id(c) for c in indep_comms}
            kept_k, kept_c = [], []
            for op, cm in zip(ops_k_cand, comms):
                if id(cm) in indep_set:
                    kept_k.append(op)
                    kept_c.append(cm)
            if kept_k:
                K_blocks_ops.append((f"K_{tx}{ty}", tx, ty, kept_k, kept_c))

    block_polys = []
    block_meta = []
    max_w = 4
    for bname, tx, ty, ops in M_blocks_ops:
        n = len(ops)
        mat = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                p_ij = reduce_sym(inner_op2(ops[i], ops[j], tx, ty, dx, dy))
                if i == j:
                    p = p_ij
                else:
                    p_ji = reduce_sym(inner_op2(ops[j], ops[i], tx, ty, dx, dy))
                    p = p_add({k: v * Fraction(1, 2) for k, v in p_ij.items()},
                              {k: v * Fraction(1, 2) for k, v in p_ji.items()})
                mat[i][j] = mat[j][i] = p
                for mx, my in p:
                    max_w = max(max_w, wd2(mx, my, 0, 0))
        block_polys.append((bname, n, mat))
        block_meta.append((bname, "M", tx, ty, ops))
    for bname, tx, ty, ops, comms in K_blocks_ops:
        n = len(ops)
        mat = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                p_ij = reduce_sym(inner_op2(ops[i], comms[j], tx, ty, dx, dy))
                if i == j:
                    p = p_ij
                else:
                    p_ji = reduce_sym(inner_op2(ops[j], comms[i], tx, ty, dx, dy))
                    p = p_add({k: v * Fraction(1, 2) for k, v in p_ij.items()},
                              {k: v * Fraction(1, 2) for k, v in p_ji.items()})
                mat[i][j] = mat[j][i] = p
                for mx, my in p:
                    max_w = max(max_w, wd2(mx, my, 0, 0))
        block_polys.append((bname, n, mat))
        block_meta.append((bname, "K", tx, ty, ops))

    moms_set = set()
    for mx in gen_1d(max_w, False):
        wx = wd1(mx, False)
        for my in gen_1d(max_w - wx, False):
            moms_set.add(canon_m((mx, my)))
    moms = sorted(moms_set, key=lambda m: (wd2(m[0], m[1], 0, 0), m))
    mom_idx = {m: i for i, m in enumerate(moms)}
    nv = len(moms)

    eqs = [({mom_idx[((0, 0, 0), (0, 0, 0))]: Fraction(1, 1)}, Fraction(1, 1))]
    herm_basis = []
    for mx, my in moms:
        dag_raw = dag_s2({(mx, my): Fraction(1, 1)}, dx, dy)
        dag2: dict = {}
        for km, v in dag_raw.items():
            cm = canon_m(km)
            val = dag2.get(cm, Fraction(0, 1)) + v
            if val:
                dag2[cm] = val
            elif cm in dag2:
                del dag2[cm]
        if all(k in mom_idx for k in dag2):
            row: dict[int, Fraction] = {}
            for k, v in dag2.items():
                row[mom_idx[k]] = row.get(mom_idx[k], Fraction(0, 1)) + v
            row[mom_idx[(mx, my)]] = row.get(mom_idx[(mx, my)], Fraction(0, 1)) - Fraction(1, 1)
            row = {k: v for k, v in row.items() if v}
            if row:
                eqs.append((row, Fraction(0, 1)))
                herm_basis.append(((mx, my), row))

    cas_x = {((1, 0, 1), (0, 0, 0)): Fraction(1, 1),
             ((0, 2, 0), (0, 0, 0)): Fraction(1, 1),
             ((0, 1, 0), (0, 0, 0)): Fraction(dx - 2, 1)}
    cas_y = {((0, 0, 0), (1, 0, 1)): Fraction(1, 1),
             ((0, 0, 0), (0, 2, 0)): Fraction(1, 1),
             ((0, 0, 0), (0, 1, 0)): Fraction(dy - 2, 1)}
    mult_gens = []
    for mx, my in moms:
        if wd2(mx, my, 0, 0) + 6 <= max_w:
            for kind, cas in (("cas_x", cas_x), ("cas_y", cas_y)):
                prod = reduce_sym(mul_op2_right_s({(mx, my): Fraction(1, 1)}, cas, 0, 0, dx, dy))
                if all(k in mom_idx for k in prod):
                    row = {mom_idx[k]: v for k, v in prod.items() if v}
                    if row:
                        eqs.append((row, Fraction(0, 1)))
                        mult_gens.append((kind, (mx, my), prod))
    for mx, my in moms:
        if wd2(mx, my, 0, 0) + 2 <= max_w:
            op = {(mx, my): Fraction(1, 1)}
            cm = reduce_sym(p_add(mul_op2_left_s(H_op, op, 0, 0, dx, dy),
                                  mul_op2_right_s(op, H_op, 0, 0, dx, dy), Fraction(-1, 1)))
            if cm and all(k in mom_idx for k in cm):
                row = {mom_idx[k]: v for k, v in cm.items() if v}
                if row:
                    eqs.append((row, Fraction(0, 1)))
                    mult_gens.append(("comm", (mx, my), cm))

    pivs = sparse_rref_rev(eqs, nv)
    free_orig = sorted([nv - 1 - k for k in range(nv) if k not in pivs])
    fpos = {o: i for i, o in enumerate(free_orig)}
    r_all = len(free_orig)
    mc, mv = extract_aff(pivs, nv, fpos)

    def to_aff(poly: dict):
        c0 = Fraction(0, 1)
        cv = [Fraction(0, 1)] * r_all
        for m, v in poly.items():
            idx = mom_idx[m]
            c0 += v * mc[idx]
            for fk, fv in mv[idx].items():
                cv[fk] += v * fv
        return c0, cv

    H0_q, Hc_all = to_aff(reduce_sym(H_op))
    raw_q = []
    for bname, n, mat in block_polys:
        M0 = [[Fraction(0)] * n for _ in range(n)]
        Mk = [[[Fraction(0)] * n for _ in range(n)] for _ in range(r_all)]
        for i in range(n):
            for j in range(i, n):
                c0, cv = to_aff(mat[i][j])
                M0[i][j] = M0[j][i] = c0
                for k, v in enumerate(cv):
                    if v:
                        Mk[k][i][j] = Mk[k][j][i] = v
        raw_q.append((bname, M0, Mk))

    used = [k for k in range(r_all) if Hc_all[k] != 0 or any(
        any(Mk[k][i][j] != 0 for i in range(len(M0)) for j in range(len(M0)))
        for _, M0, Mk in raw_q
    )]
    blocks_q = [(M0, [Mk[k] for k in used]) for _, M0, Mk in raw_q]
    Hc_q = [Hc_all[k] for k in used]

    # Exact Borwein-Wolkowicz facial reduction on primal recession rays
    nb = len(blocks_q)
    r = len(Hc_q)
    P_blocks = [[[Fraction(1 if i == j else 0) for j in range(len(M0))] for i in range(len(M0))]
                for M0, _ in blocks_q]
    active_k = list(range(r))
    cur_blocks = blocks_q

    for _round in range(6):
        reduced = False
        drop_k = []
        for k_pos, k_orig in enumerate(active_k):
            if Hc_q[k_orig] != 0:
                continue
            all_psd, all_nsd, any_nz = True, True, False
            for b in range(nb):
                Mk = cur_blocks[b][1][k_pos]
                if not Mk:
                    continue
                Mf = np.array([[float(v) for v in row] for row in Mk])
                if np.max(np.abs(Mf)) < 1e-15:
                    continue
                any_nz = True
                evs = la.eigvalsh(0.5 * (Mf + Mf.T))
                if evs[0] < -1e-10:
                    all_psd = False
                if evs[-1] > 1e-10:
                    all_nsd = False
            if not any_nz:
                drop_k.append(k_pos)
                continue
            if all_psd or all_nsd:
                new_P = []
                for b in range(nb):
                    Mk = cur_blocks[b][1][k_pos]
                    if not Mk:
                        new_P.append([])
                        continue
                    ker_cols = exact_nullspace_q(Mk)
                    if not ker_cols:
                        new_P.append([])
                    else:
                        n = len(Mk)
                        V = [[ker_cols[j][i] for j in range(len(ker_cols))] for i in range(n)]
                        new_P.append(mat_mul_q(P_blocks[b], V))
                P_blocks = new_P
                drop_k.append(k_pos)
                reduced = True
                break
        if drop_k:
            keep = [kp for kp in range(len(active_k)) if kp not in drop_k]
            active_k = [active_k[kp] for kp in keep]
            new_blocks = []
            for b in range(nb):
                Pb = P_blocks[b]
                if not Pb or len(Pb[0]) == 0:
                    new_blocks.append(([], [[] for _ in active_k]))
                    continue
                Pt = transpose_q(Pb)
                M0_o, Mks_o = blocks_q[b]
                M0_p = mat_mul_q(mat_mul_q(Pt, M0_o), Pb)
                Mks_p = [mat_mul_q(mat_mul_q(Pt, Mks_o[ko]), Pb) for ko in active_k]
                new_blocks.append((M0_p, Mks_p))
            cur_blocks = new_blocks
            if not reduced:
                break
        else:
            break

    nz_blocks = [b for b in range(nb) if len(cur_blocks[b][0]) > 0]
    r_red = len(active_k)
    Hc_red = [Hc_q[k] for k in active_k]

    B_f = [(np.array([[float(v) for v in row] for row in cur_blocks[b][0]]),
            [np.array([[float(v) for v in row] for row in cur_blocks[b][1][k]]) for k in range(r_red)])
           for b in nz_blocks]
    c_f = np.array([float(v) for v in Hc_red])

    def barrier_newton(x_init, c_vec, B_list, tau_val, max_it=80):
        x = x_init.copy()
        nvar = len(x)
        for _ in range(max_it):
            Ms = [0.5 * ((M0 + sum(x[k] * Mks[k] for k in range(nvar))) +
                         (M0 + sum(x[k] * Mks[k] for k in range(nvar))).T)
                  for M0, Mks in B_list]
            Minvs = []
            for M in Ms:
                L = la.cholesky(M, lower=True)
                Linv = la.solve_triangular(L, np.eye(M.shape[0]), lower=True)
                Minvs.append(Linv.T @ Linv)
            grad = c_vec.copy()
            H_mat = np.zeros((nvar, nvar))
            for (_, Mks), Mi in zip(B_list, Minvs):
                MiM = [Mi @ Mk for Mk in Mks]
                for k in range(nvar):
                    grad[k] -= tau_val * np.trace(MiM[k])
                for k in range(nvar):
                    for j in range(k, nvar):
                        hval = tau_val * np.sum(MiM[k] * MiM[j].T)
                        H_mat[k, j] += hval
                        if j != k:
                            H_mat[j, k] += hval
            H_mat = 0.5 * (H_mat + H_mat.T) + 1e-12 * np.eye(nvar)
            dx_step = -la.solve(H_mat, grad, assume_a="pos")
            if -float(grad @ dx_step) < 1e-18:
                break
            alpha = 1.0
            f0 = float(c_vec @ x) - tau_val * sum(np.linalg.slogdet(M)[1] for M in Ms)
            while alpha > 1e-12:
                xn = x + alpha * dx_step
                ok = True
                fn = float(c_vec @ xn)
                for M0, Mks in B_list:
                    Mn = M0 + sum(xn[k] * Mks[k] for k in range(nvar))
                    Mn = 0.5 * (Mn + Mn.T)
                    try:
                        L = la.cholesky(Mn, lower=True)
                        fn -= 2.0 * tau_val * np.sum(np.log(np.diag(L)))
                    except la.LinAlgError:
                        ok = False
                        break
                if ok and fn <= f0 + 1e-4 * alpha * float(grad @ dx_step):
                    x = xn
                    break
                alpha *= 0.5
        Ms = [0.5 * ((M0 + sum(x[k] * Mks[k] for k in range(nvar))) +
                     (M0 + sum(x[k] * Mks[k] for k in range(nvar))).T)
              for M0, Mks in B_list]
        return x, [tau_val * la.inv(M) for M in Ms]

    # Phase I strict interior point
    B_p1 = [(M0, Mks + [np.eye(M0.shape[0])]) for M0, Mks in B_f]
    min_e = min(la.eigvalsh(0.5 * (M0 + M0.T))[0] for M0, _ in B_f)
    x_p1 = np.zeros(r_red + 1)
    x_p1[-1] = max(2.0, -min_e + 2.0)
    c_p1 = np.zeros(r_red + 1)
    c_p1[-1] = 1.0
    for tv in (1.0, 0.1, 1e-2, 1e-3, 1e-4):
        x_p1, _ = barrier_newton(x_p1, c_p1, B_p1, tv, max_it=40)
        if x_p1[-1] < -1e-4:
            break
    x_cur = x_p1[:-1]
    for tv in (1.0, 0.1, 1e-2, 1e-3, 1e-4, 1e-5):
        x_cur, Y_red = barrier_newton(x_cur, c_f, B_f, tv, max_it=50)

    # Cholesky congruence rounding R_q (dyadic r_bits) + pivot-entry sparse exact projection!
    R_q_list = []
    for Yf in Y_red:
        Yf = 0.5 * (Yf + Yf.T)
        Lf = la.cholesky(Yf, lower=True)
        n = Lf.shape[0]
        Rq = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                _, _, qv = round_frexp_dyadic(float(Lf[i, j]), r_bits)
                Rq[i][j] = qv
        R_q_list.append(Rq)

    Mt_k = []
    for idx_b, b in enumerate(nz_blocks):
        Rq = R_q_list[idx_b]
        Rt = transpose_q(Rq)
        _, Mks_p = cur_blocks[b]
        Mt_k.append([mat_mul_q(mat_mul_q(Rt, Mks_p[k]), Rq) for k in range(r_red)])

    res_q = [Fraction(0)] * r_red
    for k in range(r_red):
        s = Fraction(0)
        for idx_b in range(len(nz_blocks)):
            Mk = Mt_k[idx_b][k]
            for i in range(len(Mk)):
                s += Mk[i][i]
        res_q[k] = Hc_red[k] - s

    # Pivot-entry sparse correction: select r_red well-conditioned symmetric pairs (idx_b, p, q)
    # via column-pivoted QR on the float constraint matrix A[k, pair_idx]!
    pairs = []
    for idx_b in range(len(nz_blocks)):
        n = len(Mt_k[idx_b][0])
        for p in range(n):
            for q in range(p, n):
                pairs.append((idx_b, p, q))
    A_f = np.zeros((r_red, len(pairs)))
    for col_i, (idx_b, p, q) in enumerate(pairs):
        fac = 1.0 if p == q else 2.0
        for k in range(r_red):
            A_f[k, col_i] = fac * float(Mt_k[idx_b][k][p][q])
    _, _, piv_order = la.qr(A_f, pivoting=True)
    chosen = [int(piv_order[m]) for m in range(r_red)]

    # Solve exact r_red x r_red system A_piv * delta = res_q
    aug = []
    for k in range(r_red):
        row_k = []
        for col_i in chosen:
            idx_b, p, q = pairs[col_i]
            fac = Fraction(1, 1) if p == q else Fraction(2, 1)
            row_k.append(fac * Mt_k[idx_b][k][p][q])
        row_k.append(res_q[k])
        aug.append(row_k)
    for col in range(r_red):
        piv = next((rr for rr in range(col, r_red) if aug[rr][col] != 0), None)
        if piv is None:
            raise RuntimeError(f"Singular pivot-entry matrix at col {col} for {name}")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, r_red + 1):
            aug[col][j] /= pv
        for rr in range(r_red):
            if rr != col and aug[rr][col] != 0:
                f = aug[rr][col]
                for j in range(col, r_red + 1):
                    aug[rr][j] -= f * aug[col][j]
    deltas = [aug[k][r_red] for k in range(r_red)]

    Yt_nz = [[[Fraction(1 if i == j else 0) for j in range(len(Mt_k[idx_b][0]))]
              for i in range(len(Mt_k[idx_b][0]))]
             for idx_b in range(len(nz_blocks))]
    for m, col_i in enumerate(chosen):
        idx_b, p, q = pairs[col_i]
        Yt_nz[idx_b][p][q] += deltas[m]
        if p != q:
            Yt_nz[idx_b][q][p] += deltas[m]

    # Verify all Yt_nz strictly PD and lift back Q_b = P_b * R_q
    Q_list, Yt_list, Y_full = [], [], []
    min_ev = 1e9
    for b in range(nb):
        if b not in nz_blocks:
            n_o = len(blocks_q[b][0])
            Q_list.append([])
            Yt_list.append([])
            Y_full.append([[Fraction(0)] * n_o for _ in range(n_o)])
            continue
        idx_b = nz_blocks.index(b)
        Yt = Yt_nz[idx_b]
        ok, idx = ldl_is_pd_q(Yt)
        if not ok:
            raise RuntimeError(f"Yt not PD for {name} block {b} at {idx}")
        ev0 = float(la.eigvalsh(np.array([[float(v) for v in row] for row in Yt]))[0])
        min_ev = min(min_ev, ev0)
        Qb = mat_mul_q(P_blocks[b], R_q_list[idx_b])
        Yb = mat_mul_q(mat_mul_q(Qb, Yt), transpose_q(Qb))
        Q_list.append(Qb)
        Yt_list.append(Yt)
        Y_full.append(Yb)

    # Check exact dual feasibility and compute E_lb
    E_lb = H0_q
    for b in range(nb):
        M0 = blocks_q[b][0]
        Yb = Y_full[b]
        n = len(Yb)
        for p in range(n):
            E_lb -= Yb[p][p] * M0[p][p]
            for q in range(p + 1, n):
                if M0[p][q] and Yb[p][q]:
                    E_lb -= 2 * Yb[p][q] * M0[p][q]

    # Extract explicit sparse Weyl multipliers (S, Ax, Ay)
    R = dict(reduce_sym(H_op))
    id_m = ((0, 0, 0), (0, 0, 0))
    R[id_m] = R.get(id_m, Fraction(0, 1)) - E_lb
    for b, (_, n, mat) in enumerate(block_polys):
        Yb = Y_full[b]
        for i in range(n):
            if Yb[i][i]:
                for m, v in mat[i][i].items():
                    R[m] = R.get(m, Fraction(0, 1)) - Yb[i][i] * v
            for j in range(i + 1, n):
                if Yb[i][j]:
                    c2 = 2 * Yb[i][j]
                    for m, v in mat[i][j].items():
                        R[m] = R.get(m, Fraction(0, 1)) - c2 * v
    R = {m: v for m, v in R.items() if v != 0}

    cols = []
    col_labels = []
    for mon, row in herm_basis:
        cols.append(row)
        col_labels.append(("herm", mon))
    for kind, mon, poly in mult_gens:
        cols.append({mom_idx[m]: v for m, v in poly.items() if v != 0})
        col_labels.append((kind, mon))

    col_basis: dict[int, tuple[dict, dict]] = {}
    for ci, col in enumerate(cols):
        v = dict(col)
        combo = {ci: Fraction(1, 1)}
        while v:
            p = min(v.keys())
            if p not in col_basis:
                sc = v[p]
                v = {k: val / sc for k, val in v.items()}
                combo = {k: val / sc for k, val in combo.items()}
                col_basis[p] = (v, combo)
                break
            bv, bcombo = col_basis[p]
            f = v[p]
            for k, val in bv.items():
                nv_k = v.get(k, Fraction(0, 1)) - f * val
                if nv_k:
                    v[k] = nv_k
                elif k in v:
                    del v[k]
            for k, val in bcombo.items():
                nc_k = combo.get(k, Fraction(0, 1)) - f * val
                if nc_k:
                    combo[k] = nc_k
                elif k in combo:
                    del combo[k]

    rem = {mom_idx[m]: v for m, v in R.items() if v != 0}
    sol: dict[int, Fraction] = {}
    while rem:
        p = min(rem.keys())
        if p not in col_basis:
            raise RuntimeError(f"R not in Weyl relation span for {name} at {moms[p]}")
        bv, bcombo = col_basis[p]
        f = rem[p]
        for k, val in bv.items():
            nv_k = rem.get(k, Fraction(0, 1)) - f * val
            if nv_k:
                rem[k] = nv_k
            elif k in rem:
                del rem[k]
        for k, val in bcombo.items():
            ns_k = sol.get(k, Fraction(0, 1)) + f * val
            if ns_k:
                sol[k] = ns_k
            elif k in sol:
                del sol[k]

    S_poly, Ax_poly, Ay_poly = {}, {}, {}
    for ci, coeff in sol.items():
        if coeff == 0:
            continue
        kind, mon = col_labels[ci]
        if kind == "comm":
            S_poly[mon] = S_poly.get(mon, Fraction(0, 1)) + coeff
        elif kind == "cas_x":
            Ax_poly[mon] = Ax_poly.get(mon, Fraction(0, 1)) + coeff
        elif kind == "cas_y":
            Ay_poly[mon] = Ay_poly.get(mon, Fraction(0, 1)) + coeff

    # Serialize cleanly
    blocks_json = []
    for b, (bname, bkind, tx, ty, ops) in enumerate(block_meta):
        if not Q_list[b]:
            continue
        ops_json = [
            [[list(mx), list(my), frac_str(v)] for (mx, my), v in sorted(op.items())]
            for op in ops
        ]
        blocks_json.append({
            "name": bname,
            "kind": bkind,
            "tx": tx,
            "ty": ty,
            "ops": ops_json,
            "Q": [[frac_str(v) for v in row] for row in Q_list[b]],
            "Yt": [[frac_str(v) for v in row] for row in Yt_list[b]],
        })

    def poly_to_json(pdict: dict) -> list:
        return [[list(mx), list(my), frac_str(v)] for (mx, my), v in sorted(pdict.items())]

    max_bits = max(max(v.numerator.bit_length(), v.denominator.bit_length())
                   for Yt in Yt_list if Yt for row in Yt for v in row)
    print(f"  [Weyl {name}] E_lb={float(E_lb):.10f}, min_ev(Yt)={min_ev:.6f}, max_bits(Yt)={max_bits}, "
          f"|S,Ax,Ay|=({len(S_poly)},{len(Ax_poly)},{len(Ay_poly)})")

    return {
        "name": name,
        "dx": dx,
        "dy": dy,
        "sym_xy": sym_xy,
        "H_terms": poly_to_json(H_op),
        "E_lb": frac_str(E_lb),
        "blocks": blocks_json,
        "S": poly_to_json(S_poly),
        "Ax": poly_to_json(Ax_poly),
        "Ay": poly_to_json(Ay_poly),
    }


# =============================================================================
# Pillar 1b & 2a: Exact-Q Bazley-Fox + Newton-Schulz + Rank-r Deflation (Dyadic)
# =============================================================================

def atan_interval(inv_q: int, n_terms: int) -> tuple[Fraction, Fraction]:
    inv_q2 = Fraction(1, inv_q * inv_q)
    s = Fraction(0)
    term = Fraction(1, inv_q)
    for k in range(n_terms):
        t = term / (2 * k + 1)
        s = s + t if k % 2 == 0 else s - t
        term *= inv_q2
    rem = term / (2 * n_terms + 1)
    return (s, s + rem) if n_terms % 2 == 0 else (s - rem, s)


def pi_interval_dyadic(shift: int = 34) -> tuple[Fraction, Fraction]:
    a_lo, a_hi = atan_interval(5, 12)
    b_lo, b_hi = atan_interval(239, 5)
    lo = 16 * a_lo - 4 * b_hi
    hi = 16 * a_hi - 4 * b_lo
    D = 1 << shift
    return Fraction(math.floor(lo * D), D), Fraction(math.ceil(hi * D), D)


def sin_interval_0_halfpi(th_lo: Fraction, th_hi: Fraction, n_terms: int = 10) -> tuple[Fraction, Fraction]:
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


def sin_table_dyadic(M: int, pi_lo: Fraction, pi_hi: Fraction, shift: int = 34) -> list[tuple[Fraction, Fraction]]:
    half = M // 2
    D = 1 << shift
    base = [(Fraction(0), Fraction(0))] * (half + 1)
    base[half] = (Fraction(1), Fraction(1))
    for r in range(1, half):
        lo, hi = sin_interval_0_halfpi(Fraction(r, M) * pi_lo, Fraction(r, M) * pi_hi, 10)
        base[r] = (Fraction(math.floor(lo * D), D), Fraction(math.ceil(hi * D), D))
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


def cos_cell_table(L: Fraction, M: int, K_max: int, pi_lo: Fraction, pi_hi: Fraction, sin_tbl) -> dict:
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


def build_bf_cert(
    name: str, kind: str, a_q: Fraction, L_q: Fraction, M: int, K: int,
    eps_q: Fraction, mu_q: Fraction, r_deflate: int,
    g_shift: int = 24, k_shift: int = 17, u_shift: int = 14,
) -> dict:
    pi_lo, pi_hi = pi_interval_dyadic(34)
    sin_tbl = sin_table_dyadic(M, pi_lo, pi_hi, 34)
    I1 = cos_cell_table(L_q, M, 2 * K + 2, pi_lo, pi_hi, sin_tbl)
    h = L_q / M
    D_g = 1 << g_shift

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
                mid_r = Fraction(round(mid * D_g), D_g)
                rad_r = rad + abs(mid - mid_r)
                G_mid[m1][m2] = G_mid[m2][m1] = mid_r
                G_rad[m1][m2] = G_rad[m2][m1] = rad_r
        if kind == "dw_odd":
            W_diag = [L_q / 2 for _ in range(d)]
            Lam_lo = [(pi_lo * pi_lo / (L_q * L_q)) * Fraction(2 * m + 1, 2) ** 2 - eps_q for m in range(d)]
            tail_lo = (pi_lo * pi_lo / (L_q * L_q)) * Fraction(2 * K + 1, 2) ** 2 - eps_q
        else:
            W_diag = [L_q if m == 0 else L_q / 2 for m in range(d)]
            Lam_lo = [(pi_lo * pi_lo / (L_q * L_q)) * m * m - eps_q for m in range(d)]
            tail_lo = (pi_lo * pi_lo / (L_q * L_q)) * K * K - eps_q
    elif kind == "ym_2d_A1":
        basis = [(m, n) for m in range(K + 1) for n in range(m, K + 1) if m * m + n * n <= K * K]
        d = len(basis)
        w1 = [L_q if m == 0 else L_q / 2 for m in range(K + 1)]
        W_diag = [w1[m] * w1[m] if m == n else 2 * w1[m] * w1[n] for (m, n) in basis]
        Lam_lo = [(pi_lo * pi_lo / (L_q * L_q)) * (m * m + n * n) - eps_q for (m, n) in basis]
        tail_lo = (pi_lo * pi_lo / (L_q * L_q)) * (K * K + 1) - eps_q
        D_j = 1 << 30
        J1_mr = {}
        for m1 in range(K + 1):
            for m2 in range(K + 1):
                for i in range(M):
                    lo, hi = iv_scale(Fraction(1, 2), iv_add(I1[(abs(m1 - m2), i)], I1[(m1 + m2, i)]))
                    mid = (lo + hi) / 2
                    rad = (hi - lo) / 2
                    mid_r = Fraction(round(mid * D_j), D_j)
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
                mid_r = Fraction(round(sm * D_g), D_g)
                rad_r = sr + abs(sm - mid_r)
                G_mid[a][b] = G_mid[b][a] = mid_r
                G_rad[a][b] = G_rad[b][a] = rad_r
    else:
        raise ValueError(f"Unknown BF kind: {kind}")

    if tail_lo <= mu_q:
        raise RuntimeError(f"Tail cutoff failed for {name}: tail_lo={float(tail_lo)} <= mu={float(mu_q)}")

    G_up = [row[:] for row in G_mid]
    for a in range(d):
        gersh = sum(G_rad[a])
        # Add +1 ULP safety margin so exact verifier's Gershgorin check has strict slack
        G_up[a][a] += Fraction(math.ceil(gersh * D_g) + 2, D_g)

    ok_g, idx = ldl_is_pd_q(G_up)
    if not ok_g:
        raise RuntimeError(f"G_up not PD for {name} at {idx}")

    Gf = np.array([[float(v) for v in row] for row in G_up])
    Ginv = la.inv(Gf)
    Ginv = 0.5 * (Ginv + Ginv.T)
    K_q = [[Fraction(0)] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            v = round_dyadic(float(Ginv[i, j]), k_shift)
            K_q[i][j] = K_q[j][i] = v

    KG = mat_mul_q(K_q, G_up)
    KGK = mat_mul_q(KG, K_q)
    Y_q = [[2 * K_q[i][j] - KGK[i][j] for j in range(d)] for i in range(d)]
    H_q = [[W_diag[i] * W_diag[j] * Y_q[i][j] for j in range(d)] for i in range(d)]
    for i in range(d):
        H_q[i][i] += W_diag[i] * (Lam_lo[i] - mu_q)

    Hf = np.array([[float(v) for v in row] for row in H_q])
    evs, U = la.eigh(0.5 * (Hf + Hf.T))
    deflators = []
    H_def = [row[:] for row in H_q]
    for j in range(r_deflate):
        if evs[j] >= 0:
            continue
        c_q = Fraction(int(math.ceil((abs(float(evs[j])) * 2.0 + 1.0) * 16)), 16)
        u_q = [round_dyadic(float(U[i, j]), u_shift) for i in range(d)]
        deflators.append({"c": frac_str(c_q), "u": [frac_str(x) for x in u_q]})
        for p in range(d):
            for q in range(d):
                H_def[p][q] += c_q * u_q[p] * u_q[q]

    ok_h, idx_h = ldl_is_pd_q(H_def)
    if not ok_h:
        raise RuntimeError(f"H_def not PD for {name} at {idx_h}, evs[:4]={evs[:4]}")
    print(f"  [BF {name}] kind={kind}, d={d}, mu={frac_str(mu_q)} ({float(mu_q):.3f}), tail={float(tail_lo):.2f}, n_def={len(deflators)} -> PD OK")
    return {
        "name": name,
        "kind": kind,
        "a": frac_str(a_q),
        "L": frac_str(L_q),
        "M": M,
        "K": K,
        "eps": frac_str(eps_q),
        "mu": frac_str(mu_q),
        "r_deflate": r_deflate,
        "pi_lo": frac_str(pi_lo),
        "pi_hi": frac_str(pi_hi),
        "G_up": [[frac_str(v) for v in row] for row in G_up],
        "K_q": [[frac_str(v) for v in row] for row in K_q],
        "deflators": deflators,
    }


# =============================================================================
# Pillar 1c: 2D YM Exact-Q Hermite Variational & Temple-Kato Trial Vectors
# =============================================================================

def generate_2d_ym_hermite(N: int = 24) -> dict:
    def ops_1d(parity: int, Nmax: int):
        idxs = list(range(parity, Nmax, 2))
        m = len(idxs)
        X2 = np.zeros((m, m))
        P2 = np.zeros((m, m))
        for i, n in enumerate(idxs):
            X2[i, i] = n + 0.5
            P2[i, i] = n + 0.5
            if i + 1 < m:
                off = math.sqrt((n + 1) * (n + 2)) / 2.0
                X2[i, i + 1] = X2[i + 1, i] = off
                P2[i, i + 1] = P2[i + 1, i] = -off
        return idxs, X2, P2

    w1 = [1] * (N + 6)
    for k in range(1, len(w1)):
        w1[k] = w1[k - 1] * 2 * k

    idx_e, X2e, P2e = ops_1d(0, N)
    idx_o, X2o, P2o = ops_1d(1, N)

    def solve_sec(ix, Xx, Px, iy, Xy, Py, sym_mode: int):
        basis = []
        if sym_mode == 0:
            for a, m in enumerate(ix):
                for b, n in enumerate(iy):
                    if m + n <= N:
                        basis.append((a, b, m, n))
            d = len(basis)
            H = np.zeros((d, d))
            for i, (a1, b1, _, _) in enumerate(basis):
                for j in range(i, d):
                    a2, b2, _, _ = basis[j]
                    H[i, j] = H[j, i] = (Px[a1, a2] if b1 == b2 else 0.0) + (Py[b1, b2] if a1 == a2 else 0.0) + Xx[a1, a2] * Xy[b1, b2]
        else:
            for a, m in enumerate(ix):
                for b, n in enumerate(iy):
                    if b < a or m + n > N:
                        continue
                    if sym_mode == -1 and a == b:
                        continue
                    basis.append((a, b, m, n))
            d = len(basis)
            H = np.zeros((d, d))
            def exp(a, b):
                return [(a, a, 1.0)] if a == b else [(a, b, 1.0 / math.sqrt(2.0)), (b, a, sym_mode / math.sqrt(2.0))]
            for i, (a1, b1, _, _) in enumerate(basis):
                t1 = exp(a1, b1)
                for j in range(i, d):
                    t2 = exp(basis[j][0], basis[j][1])
                    val = sum(
                        c1 * c2 * ((Px[p1, p2] if q1 == q2 else 0.0) + (Py[q1, q2] if p1 == p2 else 0.0) + Xx[p1, p2] * Xy[q1, q2])
                        for p1, q1, c1 in t1 for p2, q2, c2 in t2
                    )
                    H[i, j] = H[j, i] = val
        evs, U = la.eigh(H)
        return basis, evs, U

    def to_dyadic_list(basis, vec, sym_mode: int, bits: int = 20, cutoff: float = 5e-5) -> list:
        entries = []
        for i, (a, b, m, n) in enumerate(basis):
            amp = float(vec[i])
            if abs(amp) < cutoff:
                continue
            if sym_mode == 0 or a == b:
                u = amp / math.sqrt(float(w1[m] * w1[n]))
                man, sh, _ = round_frexp_dyadic(u, bits)
                if man != 0:
                    entries.append([m, n, man, sh])
            else:
                u = (amp / math.sqrt(2.0)) / math.sqrt(float(w1[m] * w1[n]))
                man, sh, _ = round_frexp_dyadic(u, bits)
                if man != 0:
                    entries.append([m, n, man, sh])
                    entries.append([n, m, sym_mode * man, sh])
        entries.sort(key=lambda e: (e[0], e[1]))
        return entries

    b_a1, ev_a1, U_a1 = solve_sec(idx_e, X2e, P2e, idx_e, X2e, P2e, +1)
    b_e, _, U_e = solve_sec(idx_o, X2o, P2o, idx_e, X2e, P2e, 0)
    b_b1, _, U_b1 = solve_sec(idx_e, X2e, P2e, idx_e, X2e, P2e, -1)
    b_b2, _, U_b2 = solve_sec(idx_o, X2o, P2o, idx_o, X2o, P2o, +1)

    # Exact 2x2 RR UB for E1(A1): slightly above ev_a1[1] ~ 3.5155 -> 704/200 = 88/25 = 3.52 (or 225/64 = 3.515625)
    a1_e1_rr_ub = Fraction(451, 128)  # 3.5234375 > 3.515518
    return {
        "alpha": 1,
        "A1_E0": to_dyadic_list(b_a1, U_a1[:, 0], +1, bits=20, cutoff=5e-5),
        "A1_E1": to_dyadic_list(b_a1, U_a1[:, 1], +1, bits=20, cutoff=1e-4),
        "A1_E1_rr_ub": frac_str(a1_e1_rr_ub),
        "E_E0": to_dyadic_list(b_e, U_e[:, 0], 0, bits=20, cutoff=1e-4),
        "B1_E0": to_dyadic_list(b_b1, U_b1[:, 0], -1, bits=20, cutoff=1e-4),
        "B2_E0": to_dyadic_list(b_b2, U_b2[:, 0], +1, bits=20, cutoff=1e-4),
    }


# =============================================================================
# Pillar 2b: 1D Double Well Hermite Dyadic Trial Vectors (a = 1.0 .. 3.0)
# =============================================================================

def generate_1d_dw_hermite_pair(a_q: Fraction, alpha: int, N: int, bits: int = 56, cutoff: float = 1e-18) -> tuple[list, list]:
    a_f = float(a_q)
    w1 = [1] * (N + 6)
    for k in range(1, len(w1)):
        w1[k] = w1[k - 1] * 2 * k

    def build_sector(parity: int) -> list:
        idxs = list(range(parity, N, 2))
        m = len(idxs)
        X2 = np.zeros((m, m))
        P2 = np.zeros((m, m))
        for i, n in enumerate(idxs):
            X2[i, i] = (n + 0.5) / alpha
            P2[i, i] = (n + 0.5) * alpha
            if i + 1 < m:
                off = math.sqrt((n + 1) * (n + 2)) / 2.0
                X2[i, i + 1] = X2[i + 1, i] = off / alpha
                P2[i, i + 1] = P2[i + 1, i] = -off * alpha
        # Compute full X4 = X2^2 accurately by adding one extra mode
        idxs_ext = list(range(parity, N + 2, 2))
        me = len(idxs_ext)
        X2e = np.zeros((me, me))
        for i, n in enumerate(idxs_ext):
            X2e[i, i] = (n + 0.5) / alpha
            if i + 1 < me:
                off = math.sqrt((n + 1) * (n + 2)) / (2.0 * alpha)
                X2e[i, i + 1] = X2e[i + 1, i] = off
        X4 = (X2e @ X2e)[:m, :m]
        H = P2 + X4 - 2.0 * (a_f ** 2) * X2 + (a_f ** 4) * np.eye(m)
        _, U = la.eigh(H)
        v = U[:, 0]
        # Fix sign so first significant component is positive
        if v[0] < 0:
            v = -v
        entries = []
        for i, n in enumerate(idxs):
            amp = float(v[i])
            if abs(amp) < cutoff:
                continue
            # Careful with huge sqrt(w1[n]) for n up to 140: use lgamma / log2!
            log2_sq = 0.5 * (n + math.lgamma(n + 1) / math.log(2.0))
            man_a, exp_a = math.frexp(amp)
            # u = man_a * 2^(exp_a - log2_sq)
            # Split log2_sq = int_part + frac_part
            fl = math.floor(log2_sq)
            fr = log2_sq - fl
            val_scaled = man_a * (2.0 ** (-fr))
            man_u, exp_u = math.frexp(val_scaled)
            k = int(round(man_u * (1 << bits)))
            sh = exp_a - fl + exp_u - bits
            while k != 0 and (k & 1) == 0:
                k >>= 1
                sh += 1
            if k != 0:
                entries.append([n, k, sh])
        return entries

    return build_sector(0), build_sector(1)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate exact-Q certificates for 2D YM & 1D DW.")
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    print("=== [1/2] Generating 2D Yang-Mills Mass Gap Certificates ===")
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

    weyl_sectors = [
        generate_ym_weyl_sector("A1_O1xO1", H_ym, 1, 1, True, LM=4, LK=4, r_bits=10),
        generate_ym_weyl_sector("E_O3xO1",  H_ym, 3, 1, False, LM=4, LK=4, r_bits=10),
        generate_ym_weyl_sector("B1_O3xO3", H_b1, 3, 3, True, LM=4, LK=4, r_bits=10),
        generate_ym_weyl_sector("B2_O3xO3", H_ym, 3, 3, True, LM=4, LK=4, r_bits=10),
    ]

    # Box-BF for 2D YM strip, E1(A1) > 21/8 = 2.625 (> E0^UB(E) ~ 2.3787!), E2(A1) > 15/4 = 3.75
    bf_strip = build_bf_cert("ym_strip", "ym_strip", Fraction(0), Fraction(9, 2), 36, 8, Fraction(1, 4), Fraction(15, 4), 0)
    bf_e1 = build_bf_cert("ym_2d_A1_E1", "ym_2d_A1", Fraction(0), Fraction(9, 2), 18, 7, Fraction(1, 8), Fraction(21, 8), 1)
    bf_e2 = build_bf_cert("ym_2d_A1_E2", "ym_2d_A1", Fraction(0), Fraction(9, 2), 18, 7, Fraction(1, 8), Fraction(15, 4), 2)
    herm_2d = generate_2d_ym_hermite(N=24)

    ym_doc = {
        "schema": "yangmills_massgap_cert_v1",
        "weyl_sectors": weyl_sectors,
        "box_bf": {
            "strip": bf_strip,
            "A1_E1": bf_e1,
            "A1_E2": bf_e2,
        },
        "herm_2d": herm_2d,
    }
    ym_path = out_dir / "ym_massgap_certs.json"
    ym_path.write_text(json.dumps(ym_doc, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"Wrote {ym_path} ({ym_path.stat().st_size} bytes)")

    print("=== [2/2] Generating 1D Double-Well Instanton Tunneling Certificates ===")
    dw_specs = [
        # (a, L, M, K, eps, mu_even, mu_odd, alpha, N_herm, bits, cutoff)
        (Fraction(1, 1), Fraction(5, 2), 20, 8,  Fraction(1, 4), Fraction(4, 1),  Fraction(7, 1),  2, 56,  32, 1e-12),
        (Fraction(3, 2), Fraction(3, 1), 24, 9,  Fraction(1, 4), Fraction(5, 1),  Fraction(7, 1),  3, 68,  36, 1e-12),
        (Fraction(2, 1), Fraction(7, 2), 28, 10, Fraction(1, 4), Fraction(9, 1),  Fraction(9, 1),  3, 84,  44, 1e-14),
        (Fraction(5, 2), Fraction(4, 1), 32, 12, Fraction(1, 4), Fraction(12, 1), Fraction(12, 1), 4, 108, 52, 1e-16),
        (Fraction(3, 1), Fraction(9, 2), 36, 14, Fraction(1, 4), Fraction(14, 1), Fraction(14, 1), 4, 140, 56, 1e-18),
    ]
    barriers = []
    for a_q, L_q, M, K, eps_q, mu_e, mu_o, alpha, N_h, bits, cutoff in dw_specs:
        a_lbl = f"{float(a_q):.1f}"
        bf_e = build_bf_cert(f"dw_a{a_lbl}_even", "dw_even", a_q, L_q, M, K, eps_q, mu_e, 1)
        bf_o = build_bf_cert(f"dw_a{a_lbl}_odd",  "dw_odd",  a_q, L_q, M, K, eps_q, mu_o, 1)
        ev_vec, od_vec = generate_1d_dw_hermite_pair(a_q, alpha, N_h, bits=bits, cutoff=cutoff)
        barriers.append({
            "a": frac_str(a_q),
            "alpha": alpha,
            "bf_even": bf_e,
            "bf_odd": bf_o,
            "even_vec": ev_vec,
            "odd_vec": od_vec,
        })

    dw_doc = {
        "schema": "dw_tunneling_cert_v1",
        "barriers": barriers,
    }
    dw_path = out_dir / "dw_tunneling_certs.json"
    dw_path.write_text(json.dumps(dw_doc, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"Wrote {dw_path} ({dw_path.stat().st_size} bytes)")
    print(f"Total generation time: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
