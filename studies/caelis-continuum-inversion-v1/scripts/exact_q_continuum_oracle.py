#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Zero-shared-code Exact-Q & Symbolic Oracle for Continuum Cayley-Menger Factorization (Gate K1).

Verifies with zero floating-point literals or operations in the AST:
  1. Brute-force O(N^p) p-simplex Gram determinants vs O(N d^2) Continuum Spectral Moments e_p(S)
     for p = 1, 2, 3, 4 and dimensional vanishing e_p(S) == 0 for p > d.
  2. Per-node O(N^m) Cayley-Menger marginals vs O(N d^2) Faddeev-LeVerrier quadratic forms u^T B_m(S) u
     for m = 0, 1, 2, 3, plus Cayley-Hamilton B_d(S) == 0.
  3. Per-pair O(N^3) Cayley-Menger & cyclic triple contractions vs O(N d^2) covariance projections.
  4. Exact Thomson-Schur DtN / Resolvent Generating Function identity:
     det(I + lam S) * u^T (I + lam S)^{-1} u == u^T adj(I + lam S) u == sum_{m=0}^{d-1} lam^m u^T B_m(S) u,
     and discrete 3-body Schur conditioning det G_{ijk} == det G_{ij} * (G_{ijk} / G_{ij}).
  5. Exact O(N^d) -> O(N d^2) Chiral Krylov-Jacobian Determinant det(U^T F):
     Cauchy-Binet oriented d-simplex sum, S_N permutation invariance, SO(d) invariance,
     O(d) \\ SO(d) reflection sign-flip, and unsigned Gram blindness on enantiomeric pairs.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys
from typing import Sequence


def check_true(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"Exact-Q oracle gate failed: {msg}")


def check_eq(lhs: object, rhs: object, msg: str) -> None:
    if lhs != rhs:
        raise ValueError(f"Exact-Q mismatch ({msg}): lhs={lhs!r} != rhs={rhs!r}")


VecQ = tuple[Fraction, ...]
MatQ = tuple[tuple[Fraction, ...], ...]

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


def dot_q(u: VecQ, v: VecQ) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), ZERO)


def mat_zero(r: int, c: int) -> MatQ:
    return tuple(tuple(ZERO for _ in range(c)) for _ in range(r))


def mat_eye(d: int) -> MatQ:
    return tuple(tuple(ONE if i == j else ZERO for j in range(d)) for i in range(d))


def mat_add(a: MatQ, b: MatQ) -> MatQ:
    return tuple(tuple(x + y for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def mat_sub(a: MatQ, b: MatQ) -> MatQ:
    return tuple(tuple(x - y for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def mat_scale(s: Fraction, a: MatQ) -> MatQ:
    return tuple(tuple(s * x for x in r) for r in a)


def mat_transpose(a: MatQ) -> MatQ:
    if not a:
        return ()
    return tuple(tuple(a[i][j] for i in range(len(a))) for j in range(len(a[0])))


def mat_mul(a: MatQ, b: MatQ) -> MatQ:
    bt = mat_transpose(b)
    return tuple(tuple(dot_q(ra, cb) for cb in bt) for ra in a)


def mat_vec(a: MatQ, u: VecQ) -> VecQ:
    return tuple(dot_q(r, u) for r in a)


def quad_form(u: VecQ, a: MatQ) -> Fraction:
    return dot_q(u, mat_vec(a, u))


def mat_trace(a: MatQ) -> Fraction:
    return sum((a[i][i] for i in range(len(a))), ZERO)


def det_exact(m: MatQ) -> Fraction:
    """Exact Gaussian elimination over Q without floats."""
    n = len(m)
    if n == 0:
        return ONE
    grid = [list(row) for row in m]
    sign = ONE
    for col in range(n):
        piv = None
        for r in range(col, n):
            if grid[r][col] != ZERO:
                piv = r
                break
        if piv is None:
            return ZERO
        if piv != col:
            grid[col], grid[piv] = grid[piv], grid[col]
            sign = -sign
        p_val = grid[col][col]
        for r in range(col + 1, n):
            if grid[r][col] != ZERO:
                factor = grid[r][col] / p_val
                for c in range(col, n):
                    grid[r][c] -= factor * grid[col][c]
    prod = sign
    for i in range(n):
        prod *= grid[i][i]
    return prod


def inv_exact(m: MatQ) -> MatQ:
    """Exact Gauss-Jordan inverse over Q."""
    n = len(m)
    aug = [list(m[i]) + [ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != ZERO:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in inv_exact")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p_val = aug[col][col]
        for c in range(2 * n):
            aug[col][c] /= p_val
        for r in range(n):
            if r != col and aug[r][col] != ZERO:
                factor = aug[r][col]
                for c in range(2 * n):
                    aug[r][c] -= factor * aug[col][c]
    return tuple(tuple(aug[i][n + j] for j in range(n)) for i in range(n))


def adjugate_exact(m: MatQ) -> MatQ:
    """Exact cofactor transpose over Q (valid even for singular matrices)."""
    n = len(m)
    if n == 1:
        return ((ONE,),)
    out = [[ZERO for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = tuple(
                tuple(m[r][c] for c in range(n) if c != j)
                for r in range(n)
                if r != i
            )
            sign = ONE if ((i + j) % 2 == 0) else -ONE
            out[j][i] = sign * det_exact(minor)
    return tuple(tuple(r) for r in out)


def gram_matrix(vecs: Sequence[VecQ]) -> MatQ:
    return tuple(tuple(dot_q(u, v) for v in vecs) for u in vecs)


def continuum_covariance(vecs: Sequence[VecQ], weights: Sequence[Fraction]) -> MatQ:
    """S = sum_{j=1}^N w_j u_j u_j^T in Q^{d x d} (O(N d^2) continuum operator)."""
    d = len(vecs[0])
    acc = [[ZERO for _ in range(d)] for _ in range(d)]
    for u, w in zip(vecs, weights):
        for a in range(d):
            wua = w * u[a]
            for b in range(d):
                acc[a][b] += wua * u[b]
    return tuple(tuple(r) for r in acc)


def faddeev_leverrier(s_mat: MatQ, max_order: int) -> tuple[list[Fraction], list[MatQ]]:
    """Compute elementary symmetric polynomials e_0..e_{max_order} and adjugate sequence B_0..B_{max_order}.

    Recurrence (valid over any characteristic-0 field):
      B_0 = I_d,  e_0 = 1
      e_p = (1 / p) * tr(S * B_{p-1})        for p >= 1
      B_p = e_p * I_d - S * B_{p-1}          for p >= 1
    """
    d = len(s_mat)
    eye = mat_eye(d)
    e_list: list[Fraction] = [ONE]
    b_list: list[MatQ] = [eye]
    for p in range(1, max_order + 1):
        sb_prev = mat_mul(s_mat, b_list[p - 1])
        ep = mat_trace(sb_prev) / Fraction(p, 1)
        bp = mat_sub(mat_scale(ep, eye), sb_prev)
        e_list.append(ep)
        b_list.append(bp)
    return e_list, b_list


def pythagorean_unit_vectors(d: int, n: int, seed_int: int) -> list[VecQ]:
    """Deterministic exact rational vectors ON THE UNIT SPHERE S^{d-1}(Q) via Cayley stereographic projection!

    For any q in Q^{d-1}, u = ((1 - ||q||^2)/(1 + ||q||^2), 2 q / (1 + ||q||^2)) satisfies ||u||_2^2 == 1 identically in Q!
    """
    vecs: list[VecQ] = []
    state = seed_int
    for idx in range(n):
        q_coords: list[Fraction] = []
        for c in range(d - 1):
            state = (1103515245 * state + 12345 + 17 * idx + 31 * c) % 2147483647
            num = (state % 11) - 5
            den = ((state // 13) % 5) + 1
            q_coords.append(Fraction(num, den))
        q_norm_sq = sum((x * x for x in q_coords), ZERO)
        denom = ONE + q_norm_sq
        first = (ONE - q_norm_sq) / denom
        rest = tuple((Fraction(2, 1) * x) / denom for x in q_coords)
        u = (first,) + rest
        check_eq(dot_q(u, u), ONE, f"unit sphere norm check idx={idx}")
        vecs.append(u)
    return vecs


def general_rational_vectors(d: int, n: int, seed_int: int) -> list[VecQ]:
    """Deterministic general rational vectors in Q^d (varied norms/radii)."""
    vecs: list[VecQ] = []
    state = seed_int
    for idx in range(n):
        coords: list[Fraction] = []
        for c in range(d):
            state = (1664525 * state + 1013904223 + 19 * idx + 7 * c) % 2147483647
            num = (state % 13) - 6
            den = ((state // 17) % 4) + 1
            coords.append(Fraction(num, den))
        if all(x == ZERO for x in coords):
            coords[0] = ONE
        vecs.append(tuple(coords))
    return vecs


def rational_cayley_so_d(d: int, seed_int: int) -> MatQ:
    """Exact rational Q in SO(d, Q) via Q = (I - A)^{-1} (I + A) for skew-symmetric A in Q^{d x d}."""
    a_grid = [[ZERO for _ in range(d)] for _ in range(d)]
    state = seed_int
    for i in range(d):
        for j in range(i + 1, d):
            state = (1103515245 * state + 12345) % 2147483647
            val = Fraction((state % 7) - 3, ((state // 11) % 4) + 2)
            a_grid[i][j] = val
            a_grid[j][i] = -val
    a_mat = tuple(tuple(r) for r in a_grid)
    eye = mat_eye(d)
    q_mat = mat_mul(inv_exact(mat_sub(eye, a_mat)), mat_add(eye, a_mat))
    check_eq(mat_mul(mat_transpose(q_mat), q_mat), eye, "Q^T Q == I_d")
    check_eq(det_exact(q_mat), ONE, "det Q == +1")
    return q_mat


def householder_reflection_q(v: VecQ) -> MatQ:
    """Exact rational improper reflection R_v = I - 2 (v v^T) / ||v||^2 in O(d, Q) \\ SO(d, Q)."""
    d = len(v)
    nsq = dot_q(v, v)
    check_true(nsq > ZERO, "Householder vector must be nonzero")
    eye = mat_eye(d)
    vv = tuple(tuple(Fraction(2, 1) * v[i] * v[j] / nsq for j in range(d)) for i in range(d))
    r_mat = mat_sub(eye, vv)
    check_eq(mat_mul(mat_transpose(r_mat), r_mat), eye, "R^T R == I_d")
    check_eq(det_exact(r_mat), -ONE, "det R == -1")
    return r_mat


def factorial_q(p: int) -> Fraction:
    out = 1
    for k in range(2, p + 1):
        out *= k
    return Fraction(out, 1)


def verify_all_identities() -> dict[str, object]:
    checks = 0

    # 1. Global & Per-Node Faddeev-LeVerrier Simplex Factorization across sphere & general configs
    configs = [
        ("sphere_d3_n7", pythagorean_unit_vectors(3, 7, 101), [Fraction(1, 7)] * 7),
        (
            "weighted_d3_n6",
            general_rational_vectors(3, 6, 202),
            [Fraction(1, 12), Fraction(1, 6), Fraction(1, 4), Fraction(1, 6), Fraction(5, 24), Fraction(1, 8)],
        ),
        ("sphere_d4_n6", pythagorean_unit_vectors(4, 6, 303), [Fraction(k + 1, 21) for k in range(6)]),
        ("general_d2_n5", general_rational_vectors(2, 5, 404), [Fraction(1, 5)] * 5),
    ]

    for name, vecs, weights in configs:
        d = len(vecs[0])
        n = len(vecs)
        s_mat = continuum_covariance(vecs, weights)
        e_list, b_list = faddeev_leverrier(s_mat, max_order=4)

        # Cayley-Hamilton check: B_d(S) == 0_{d x d}
        if d <= 4:
            check_eq(b_list[d], mat_zero(d, d), f"{name}: Cayley-Hamilton B_d(S) == 0")
            checks += 1

        # Characteristic polynomial check: det(I_d + lam * S) == sum_{p=0}^d lam^p e_p(S)
        for lam in (Fraction(1, 3), Fraction(-2, 5), Fraction(3, 2), Fraction(7, 4)):
            lhs_det = det_exact(mat_add(mat_eye(d), mat_scale(lam, s_mat)))
            rhs_poly = sum(((lam**p) * e_list[p] for p in range(d + 1)), ZERO)
            check_eq(lhs_det, rhs_poly, f"{name}: det(I + lam S) at lam={lam}")
            checks += 1

        # Global p-simplex brute-force O(N^p) vs O(N d^2) e_p(S) for p = 1..4
        for p in (1, 2, 3, 4):
            brute_ordered = ZERO
            for tup in itertools.product(range(n), repeat=p):
                w_prod = ONE
                for idx in tup:
                    w_prod *= weights[idx]
                g_sub = gram_matrix([vecs[idx] for idx in tup])
                brute_ordered += w_prod * det_exact(g_sub)
            check_eq(brute_ordered / factorial_q(p), e_list[p], f"{name}: global p={p} ordered sum == e_p(S)")
            checks += 1

            brute_comb = ZERO
            for comb in itertools.combinations(range(n), p):
                w_prod = ONE
                for idx in comb:
                    w_prod *= weights[idx]
                brute_comb += w_prod * det_exact(gram_matrix([vecs[idx] for idx in comb]))
            check_eq(brute_comb, e_list[p], f"{name}: global p={p} comb sum == e_p(S)")
            checks += 1

            if p > d:
                check_eq(e_list[p], ZERO, f"{name}: dimensional vanishing p={p} > d={d}")
                checks += 1

        # Per-node O(N^m) marginal vs u_i^T B_m(S) u_i for m = 0, 1, 2, 3
        for m in (0, 1, 2, 3):
            for i, u in enumerate(vecs):
                brute_node = ZERO
                for tup in itertools.product(range(n), repeat=m):
                    w_prod = ONE
                    for idx in tup:
                        w_prod *= weights[idx]
                    brute_node += w_prod * det_exact(gram_matrix((u,) + tuple(vecs[idx] for idx in tup)))
                fast_node = quad_form(u, b_list[m])
                check_eq(brute_node / factorial_q(m), fast_node, f"{name}: node={i} m={m} u^T B_m(S) u")
                checks += 1

        # Per-pair O(N^3) marginal vs O(N d^2) Schur-covariance formula
        su_vecs = [mat_vec(s_mat, u) for u in vecs]
        usu_diag = [dot_q(u, su) for u, su in zip(vecs, su_vecs)]
        tr_s = mat_trace(s_mat)
        for i in range(n):
            ui = vecs[i]
            ni_sq = dot_q(ui, ui)
            for j in range(n):
                uj = vecs[j]
                nj_sq = dot_q(uj, uj)
                gij = dot_q(ui, uj)
                brute_pair_det = sum(
                    (weights[k] * det_exact(gram_matrix((ui, uj, vecs[k]))) for k in range(n)),
                    ZERO,
                )
                brute_pair_tri = sum(
                    (weights[k] * gij * dot_q(ui, vecs[k]) * dot_q(vecs[k], uj) for k in range(n)),
                    ZERO,
                )
                ui_s_uj = dot_q(ui, su_vecs[j])
                fast_pair_tri = gij * ui_s_uj
                fast_pair_det = (
                    (ni_sq * nj_sq - gij * gij) * tr_s
                    - nj_sq * usu_diag[i]
                    + Fraction(2, 1) * gij * ui_s_uj
                    - ni_sq * usu_diag[j]
                )
                check_eq(brute_pair_tri, fast_pair_tri, f"{name}: pair=({i},{j}) triple contraction")
                check_eq(brute_pair_det, fast_pair_det, f"{name}: pair=({i},{j}) det contraction")
                checks += 2

        # Thomson-Schur DtN Resolvent Generating Function Identity:
        # det(I + lam S) * u^T (I + lam S)^{-1} u == u^T adj(I + lam S) u == sum_{m=0}^{d-1} lam^m u^T B_m(S) u
        for lam in (Fraction(1, 3), Fraction(2, 5)):
            m_lam = mat_add(mat_eye(d), mat_scale(lam, s_mat))
            det_lam = det_exact(m_lam)
            check_true(det_lam != ZERO, f"{name}: I + lam S invertible")
            inv_lam = inv_exact(m_lam)
            adj_lam = adjugate_exact(m_lam)
            for i, u in enumerate(vecs):
                lhs_thomson = det_lam * quad_form(u, inv_lam)
                mid_adj = quad_form(u, adj_lam)
                rhs_gen = sum(((lam**m) * quad_form(u, b_list[m]) for m in range(d)), ZERO)
                check_eq(lhs_thomson, mid_adj, f"{name}: Thomson-Schur == adjugate node={i}")
                check_eq(lhs_thomson, rhs_gen, f"{name}: Thomson-Schur == Cayley-Menger GF node={i}")
                # Also verify bordered matrix determinant identity:
                # det [[I + lam S, u], [u^T, ||u||^2]] == det(I + lam S) * (||u||^2 - u^T (I + lam S)^{-1} u)
                bordered = tuple(
                    tuple(list(m_lam[r]) + [u[r]]) for r in range(d)
                ) + (tuple(list(u) + [dot_q(u, u)]),)
                schur_scalar = dot_q(u, u) - quad_form(u, inv_lam)
                check_eq(det_exact(bordered), det_lam * schur_scalar, f"{name}: bordered Schur DtN det node={i}")
                checks += 3

    # 2. Discrete 3-Body Schur Conditioning Identity: det G_{ijk} == det G_{ij} * ||P_{span(u_i,u_j)^perp} u_k||^2
    vecs_3b = general_rational_vectors(4, 6, 505)
    for i, j, k in itertools.combinations(range(6), 3):
        ui, uj, uk = vecs_3b[i], vecs_3b[j], vecs_3b[k]
        g2 = gram_matrix((ui, uj))
        det_g2 = det_exact(g2)
        check_true(det_g2 > ZERO, "independent pair for Schur test")
        g2_inv = inv_exact(g2)
        c_vec = (dot_q(ui, uk), dot_q(uj, uk))
        alpha, beta = mat_vec(g2_inv, c_vec)
        proj_perp = tuple(uk[c] - alpha * ui[c] - beta * uj[c] for c in range(4))
        check_eq(dot_q(ui, proj_perp), ZERO, "orthogonality to u_i")
        check_eq(dot_q(uj, proj_perp), ZERO, "orthogonality to u_j")
        schur_prod = det_g2 * dot_q(proj_perp, proj_perp)
        check_eq(det_exact(gram_matrix((ui, uj, uk))), schur_prod, "discrete 3-body Schur volume identity")
        checks += 3

    # 3. Chiral Krylov-Jacobian Determinant det(U^T F): O(N^d) -> O(N d^2), S_N inv, SO(d) inv, O(d)\SO(d) flip!
    for d in (3, 4):
        n = 7
        vecs_ch = general_rational_vectors(d, n, 707 + d)
        weights_ch = [Fraction(1, n)] * n

        def compute_krylov_features(vs: Sequence[VecQ]) -> MatQ:
            s_op = continuum_covariance(vs, weights_ch)
            # f_{j, r} = u_j^T S^r u_j for r = 0..d-1
            s_pows: list[MatQ] = [mat_eye(d)]
            for _ in range(1, d):
                s_pows.append(mat_mul(s_pows[-1], s_op))
            return tuple(tuple(quad_form(u, s_pows[r]) for r in range(d)) for u in vs)

        def compute_chiral_det_fast(vs: Sequence[VecQ]) -> Fraction:
            f_mat = compute_krylov_features(vs)
            # M = U^T F = sum_j u_j f_j^T in Q^{d x d}
            m_mat = [[ZERO for _ in range(d)] for _ in range(d)]
            for u, f_row in zip(vs, f_mat):
                for a in range(d):
                    for b in range(d):
                        m_mat[a][b] += u[a] * f_row[b]
            return det_exact(tuple(tuple(r) for r in m_mat))

        f_base = compute_krylov_features(vecs_ch)
        det_fast = compute_chiral_det_fast(vecs_ch)
        check_true(det_fast != ZERO, f"d={d}: generic chiral Krylov-Jacobian determinant nonzero")

        # Cauchy-Binet O(N^d) oriented d-simplex expansion check
        brute_chiral = ZERO
        for comb in itertools.combinations(range(n), d):
            u_mat = mat_transpose(tuple(vecs_ch[idx] for idx in comb))
            f_sub = tuple(f_base[idx] for idx in comb)
            brute_chiral += det_exact(u_mat) * det_exact(f_sub)
        check_eq(det_fast, brute_chiral, f"d={d}: Cauchy-Binet oriented d-simplex expansion == det(U^T F)")
        checks += 2

        # S_N permutation invariance (test odd & even permutations!)
        for perm in ((1, 0, 2, 3, 4, 5, 6), (3, 1, 6, 0, 5, 2, 4)):
            vecs_perm = [vecs_ch[p] for p in perm]
            check_eq(compute_chiral_det_fast(vecs_perm), det_fast, f"d={d}: S_N permutation invariance perm={perm}")
            checks += 1

        # SO(d) proper rotation invariance
        q_so = rational_cayley_so_d(d, 808 + d)
        vecs_rot = [mat_vec(q_so, u) for u in vecs_ch]
        check_eq(compute_chiral_det_fast(vecs_rot), det_fast, f"d={d}: SO(d) proper rotation exact invariance")
        checks += 1

        # O(d) \ SO(d) improper reflection: chiral det flips sign, while ALL unsigned Gram/Cayley-Menger invariants are blind!
        r_ref = householder_reflection_q(vecs_ch[0])
        vecs_mirror = [mat_vec(r_ref, u) for u in vecs_ch]
        check_eq(compute_chiral_det_fast(vecs_mirror), -det_fast, f"d={d}: O(d)\\SO(d) mirror enantiomer exact sign flip")
        check_eq(gram_matrix(vecs_mirror), gram_matrix(vecs_ch), f"d={d}: unsigned Gram 100% blind to mirror enantiomer")
        checks += 2

    # 4. Self-audit AST: verify zero float literals or float() calls in this oracle file
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"Forbidden float literal in Exact-Q oracle AST: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError("Forbidden float() call in Exact-Q oracle AST")
        if isinstance(node, ast.Assert):
            raise ValueError("Forbidden bare assert in Exact-Q oracle AST (R4)")
    checks += 1

    # 5. Optional independent SymPy polynomial ring verification (if available in env)
    sympy_checked = False
    try:
        import sympy as sp  # type: ignore[import-not-found]

        # Symbolic 3x3 generic symmetric S: verify 6 * e_3(S) == (tr S)^3 - 3(tr S)tr(S^2) + 2 tr(S^3)
        s00, s01, s02, s11, s12, s22, lam_sym = sp.symbols("s00 s01 s02 s11 s12 s22 lam")
        s_sym = sp.Matrix([[s00, s01, s02], [s01, s11, s12], [s02, s12, s22]])
        tr1 = sp.trace(s_sym)
        tr2 = sp.trace(s_sym * s_sym)
        tr3 = sp.trace(s_sym * s_sym * s_sym)
        char_poly = sp.Poly((sp.eye(3) + lam_sym * s_sym).det(), lam_sym)
        e3_sym = char_poly.nth(3)
        check_eq(sp.expand(6 * e3_sym - (tr1**3 - 3 * tr1 * tr2 + 2 * tr3)), 0, "SymPy 6*e_3(S) polynomial identity")
        sympy_checked = True
        checks += 1
    except ImportError:
        sympy_checked = False

    payload = {
        "gate": "K1_EXACT_Q_CONTINUUM_ORACLE",
        "passed": True,
        "exact_checks": checks,
        "zero_floats_in_ast": True,
        "zero_bare_asserts": True,
        "sympy_symbolic_crosscheck": sympy_checked,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


if __name__ == "__main__":
    res = verify_all_identities()
    print(json.dumps(res, indent=2, sort_keys=True))
    sys.exit(0 if res["passed"] else 1)
