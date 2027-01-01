#!/usr/bin/env python3
"""Exact int/Fraction verifier: synthetic coarse-graining examples, not NS388 operators.

Finite examples tested (zero floats, zero bare asserts):
  A. Finite-resolution entropy identity      H(Pi Phi mu) - H(mu) = D(Phi mu || Pi Phi mu) >= 0
  B. Nested-resolution chain rule            D(mu||Pi2 mu) = D(mu||Pi1 mu) + D(Pi1 mu||Pi2 mu)
  C. Commutation defect                      R mu = (pi Phi - Phi_macro pi) mu = pi Phi (mu - Pi mu)
     with exact L1 bound ||R mu||_1 <= ||mu - Pi mu||_1
  D. Discrete Mori-Zwanzig memory identity   Pi U^{t+1} = sum_s [Pi U (Q U)^s Pi] U^{t-s} + Pi U (Q U)^t Q
  E. Resolution-horizon masking paradox      macro entropy monotone/contractive while sub-grid
     shear amplifies by > 1 (finite permutation instance + exact Q^2 non-normal ratchet)
  F. Early-warning witness                   commutation defect / hidden-entropy witness fires
     strictly BEFORE macro energy explosion (exact crossover index computed in-script)
  G. Obstruction boundaries                  finite-resolution macro entropy is periodic
     (monotone => constant) and bounded by ln(#cells): it cannot explode
  H. NO_FORCED_LINK registry                 every cross-family vocabulary overlap that is NOT
     an exact shared operator, marked with its reason

Exact log arithmetic: every entropy/KL quantity is a rational-coefficient sum of ln(p) over
primes p. Sign and equality of such sums are decided exactly by clearing denominators and
comparing two big integers (unique factorization); no floating point is used anywhere.

Modes: default prints the full report incl. the 3-mode self-check; --inner prints only the
exact-check report (used by the self-check subprocesses). Exit 0 pass, 1 fail, 2 CLI error.
"""
from __future__ import annotations

import ast
import os
from fractions import Fraction
import subprocess
import sys
from pathlib import Path

SCRIPT_PATH = Path(__file__).resolve()

# ---------------------------------------------------------------------------
# exact log-sum arithmetic over ln(prime), coefficients in Fraction
# ---------------------------------------------------------------------------

def factorint(n: int) -> dict[int, int]:
    """Prime factorization of integer n >= 1 as {prime: exponent}."""
    out: dict[int, int] = {}
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            out[d] = out.get(d, 0) + 1
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out


def ls_ln_int(n: int) -> dict[int, Fraction]:
    """ln(n) for integer n >= 1 as a log-sum."""
    if n < 1:
        raise ValueError("ln of non-positive integer")
    return {p: Fraction(e) for p, e in factorint(n).items()}


def ls_ln_frac(x: Fraction) -> dict[int, Fraction]:
    """ln(x) for positive rational x."""
    if x <= 0:
        raise ValueError("ln of non-positive rational")
    a = ls_ln_int(x.numerator)
    b = ls_ln_int(x.denominator)
    out = dict(a)
    for p, c in b.items():
        out[p] = out.get(p, Fraction(0)) - c
    return {p: c for p, c in out.items() if c != 0}


def ls_add(a: dict[int, Fraction], b: dict[int, Fraction]) -> dict[int, Fraction]:
    out = dict(a)
    for p, c in b.items():
        out[p] = out.get(p, Fraction(0)) + c
    return {p: c for p, c in out.items() if c != 0}


def ls_scale(a: dict[int, Fraction], c: Fraction) -> dict[int, Fraction]:
    return {p: c * v for p, v in a.items() if c * v != 0}


def ls_neg(a: dict[int, Fraction]) -> dict[int, Fraction]:
    return {p: -v for p, v in a.items()}


def ls_sub(a: dict[int, Fraction], b: dict[int, Fraction]) -> dict[int, Fraction]:
    return ls_add(a, ls_neg(b))


def ls_is_zero(a: dict[int, Fraction]) -> bool:
    return all(v == 0 for v in a.values())


def ls_sign(a: dict[int, Fraction]) -> int:
    """Exact sign of sum c_p ln(p): clear denominators, compare two big integers."""
    items = [(p, c) for p, c in a.items() if c != 0]
    if not items:
        return 0
    den = 1
    for _, c in items:
        den = den * c.denominator // _gcd(den, c.denominator)
    pos = 1
    neg = 1
    for p, c in items:
        m = c * den
        if m.denominator != 1:
            raise ValueError("coefficient not integral after clearing")
        k = m.numerator
        if k > 0:
            pos *= p ** k
        elif k < 0:
            neg *= p ** (-k)
    if pos > neg:
        return 1
    if pos < neg:
        return -1
    return 0


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def entropy(law: list[Fraction]) -> dict[int, Fraction]:
    """H(law) = -sum p ln p as an exact log-sum (0 ln 0 = 0)."""
    total: dict[int, Fraction] = {}
    for p in law:
        if p < 0:
            raise ValueError("negative probability")
        if p == 0:
            continue
        total = ls_add(total, ls_scale(ls_ln_frac(p), -p))
    return total


def kl(mu: list[Fraction], nu: list[Fraction]) -> dict[int, Fraction]:
    """D(mu||nu) = sum mu_i ln(mu_i/nu_i) as an exact log-sum."""
    total: dict[int, Fraction] = {}
    for a, b in zip(mu, nu):
        if a == 0:
            continue
        if b <= 0:
            raise ValueError("KL support violation")
        total = ls_add(total, ls_scale(ls_sub(ls_ln_frac(a), ls_ln_frac(b)), a))
    return total


def ls_render(a: dict[int, Fraction]) -> str:
    """Deterministic rendering, e.g. '1/2*ln2 - 1/3*ln3'; zero as '0'."""
    if ls_is_zero(a):
        return "0"
    parts = []
    for p in sorted(a):
        c = a[p]
        parts.append(f"{c}*ln{p}")
    return " + ".join(parts).replace("+ -", "- ")


def frac_render(x: Fraction) -> str:
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"

# ---------------------------------------------------------------------------
# finite-set laws, permutations, block coarse-graining
# ---------------------------------------------------------------------------

def apply_perm(law: list[Fraction], perm: list[int]) -> list[Fraction]:
    out = [Fraction(0)] * len(law)
    for i, j in enumerate(perm):
        out[j] += law[i]
    return out


def block_average(law: list[Fraction], blocks: list[list[int]]) -> list[Fraction]:
    out = [Fraction(0)] * len(law)
    for blk in blocks:
        avg = sum((law[i] for i in blk), Fraction(0)) / len(blk)
        for i in blk:
            out[i] = avg
    return out


def block_masses(law: list[Fraction], blocks: list[list[int]]) -> list[Fraction]:
    return [sum((law[i] for i in blk), Fraction(0)) for blk in blocks]


def even_lift(masses: list[Fraction], blocks: list[list[int]], n: int) -> list[Fraction]:
    out = [Fraction(0)] * n
    for m, blk in zip(masses, blocks):
        for i in blk:
            out[i] = m / len(blk)
    return out


def l1(law: list[Fraction]) -> Fraction:
    return sum((abs(x) for x in law), Fraction(0))


def l2sq(law: list[Fraction]) -> Fraction:
    return sum((x * x for x in law), Fraction(0))


def cat_map_perm(mod: int) -> list[int]:
    """Arnold cat map (x,y) -> (x+y, x+2y) mod `mod` on states idx = x*mod + y."""
    n = mod * mod
    perm = [0] * n
    for x in range(mod):
        for y in range(mod):
            nx = (x + y) % mod
            ny = (x + 2 * y) % mod
            perm[x * mod + y] = nx * mod + ny
    return perm


def perm_order(perm: list[int], cap: int = 256) -> int:
    cur = list(range(len(perm)))
    for t in range(1, cap + 1):
        cur = [perm[i] for i in cur]
        if cur == list(range(len(perm))):
            return t
    raise ValueError("permutation order exceeds cap")


def cells_blocks(mod: int, cell: int) -> list[list[int]]:
    """Partition Z/mod^2 into cell x cell blocks (cell divides mod)."""
    blocks: list[list[int]] = []
    nb = mod // cell
    for bx in range(nb):
        for by in range(nb):
            blk = []
            for x in range(bx * cell, (bx + 1) * cell):
                for y in range(by * cell, (by + 1) * cell):
                    blk.append(x * mod + y)
            blocks.append(blk)
    return blocks

# ---------------------------------------------------------------------------
# exact rational linear algebra (Fraction matrices)
# ---------------------------------------------------------------------------

def mat_identity(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[Fraction(0)] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = Fraction(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            out[i][j] = s
    return out


def mat_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_add(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_eq(A: list[list[Fraction]], B: list[list[Fraction]]) -> bool:
    return all(a == b for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def mat_pow(A: list[list[Fraction]], e: int) -> list[list[Fraction]]:
    out = mat_identity(len(A))
    for _ in range(e):
        out = mat_mul(out, A)
    return out


def block_proj_matrix(blocks: list[list[int]], n: int) -> list[list[Fraction]]:
    """Pi as a linear map on Q^n: block average."""
    P = [[Fraction(0)] * n for _ in range(n)]
    for blk in blocks:
        w = Fraction(1, len(blk))
        for i in blk:
            for j in blk:
                P[i][j] = w
    return P

# ---------------------------------------------------------------------------
# check registry
# ---------------------------------------------------------------------------

CHECKS: dict[str, bool] = {}
VALUES: dict[str, str] = {}


def check(name: str, ok: bool, value: str = "") -> None:
    CHECKS[name] = bool(ok)
    if value:
        VALUES[name] = value


# ---------------------------------------------------------------------------
# A/B/C: finite-resolution entropy identities on exact instances
# ---------------------------------------------------------------------------

def commutation_defect(mu, perm, blocks):
    """R mu via both formulas plus the hidden part; all exact Fractions."""
    n = len(mu)
    nb = len(blocks)
    masses = block_masses(mu, blocks)
    phi_macro = [[Fraction(0)] * nb for _ in range(nb)]
    for b in range(nb):
        point = [Fraction(1 if i == b else 0) for i in range(nb)]
        lifted = even_lift(point, blocks, n)
        moved = apply_perm(lifted, perm)
        bm = block_masses(moved, blocks)
        for b2 in range(nb):
            phi_macro[b2][b] = bm[b2]
    phi_mu = apply_perm(mu, perm)
    pi_phi_masses = block_masses(phi_mu, blocks)
    phi_macro_pi = [
        sum((phi_macro[b2][b] * masses[b] for b in range(nb)), Fraction(0))
        for b2 in range(nb)
    ]
    r_defect = [a - b for a, b in zip(pi_phi_masses, phi_macro_pi)]
    pi_mu = block_average(mu, blocks)
    hidden = [a - b for a, b in zip(mu, pi_mu)]
    r_hidden = block_masses(apply_perm(hidden, perm), blocks)
    return r_defect, r_hidden, hidden, phi_mu, pi_mu


def run_identity_checks() -> None:
    # Instance 1 (equality case): Z/4, blocks = pairs, middle-swap, tilted law.
    n = 4
    blocks = [[0, 1], [2, 3]]
    perm = [0, 2, 1, 3]  # swaps states 1 and 2
    e = Fraction(1, 2)
    mu = [(1 + e) / 4, (1 - e) / 4, (1 + e) / 4, (1 - e) / 4]

    r_def, r_hid, hidden, phi_mu, pi_mu = commutation_defect(mu, perm, blocks)
    pi_phi_mu = block_average(phi_mu, blocks)

    # Thm 1.1: H(Pi Phi mu) - H(mu) = D(Phi mu || Pi Phi mu)
    lhs = ls_sub(entropy(pi_phi_mu), entropy(mu))
    rhs = kl(phi_mu, pi_phi_mu)
    check("A1_entropy_gain_identity", ls_is_zero(ls_sub(lhs, rhs)),
          f"H(PiPhiMu)-H(Mu) = {ls_render(lhs)}")
    check("A4_permutation_invariance",
          ls_is_zero(ls_sub(entropy(phi_mu), entropy(mu))))

    # Instance 2 (strict case): point mass transported by a 4-cycle.
    mu2 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    rot = [1, 2, 3, 0]
    phi_mu2 = apply_perm(mu2, rot)
    pi_phi_mu2 = block_average(phi_mu2, blocks)
    d2 = kl(phi_mu2, pi_phi_mu2)
    lhs2 = ls_sub(entropy(pi_phi_mu2), entropy(mu2))
    check("B1_strict_gain_identity", ls_is_zero(ls_sub(lhs2, d2)),
          f"D = {ls_render(d2)}")

    # Nonnegativity on BOTH instances (equality case and strict case).
    check("A2_entropy_gain_nonneg",
          ls_sign(rhs) >= 0 and ls_sign(d2) >= 0,
          f"signs = {ls_sign(rhs)}, {ls_sign(d2)}")
    check("B2_strict_gain_positive", ls_sign(d2) > 0, f"sign(D) = {ls_sign(d2)}")
    # Equality iff resolved, on BOTH instances (matched nulls).
    eq1 = ls_is_zero(rhs) == (phi_mu == pi_phi_mu)
    eq2 = ls_is_zero(d2) == (phi_mu2 == pi_phi_mu2)
    check("A3_equality_iff_resolved", eq1 and eq2,
          f"equality-instance:{eq1} strict-instance:{eq2}")

    # Load-bearing hypothesis: Phi must be a PERMUTION. Exact counterexample for a
    # non-invertible collapse map on uniform Z/4: H(Phi mu) != H(mu), and the gain
    # identity fails (gain = -ln2 < 0 while D = +ln2 > 0).
    collapse = [0, 0, 0, 0]
    mu_u = [Fraction(1, 4)] * 4
    phi_mu_c = apply_perm(mu_u, collapse)
    pi_phi_c = block_average(phi_mu_c, blocks)
    gain_c = ls_sub(entropy(pi_phi_c), entropy(mu_u))
    d_c = kl(phi_mu_c, pi_phi_c)
    check("A6_permutation_hypothesis_load_bearing",
          ls_sign(gain_c) == -1 and ls_sign(d_c) == 1
          and not ls_is_zero(ls_sub(gain_c, d_c))
          and not ls_is_zero(ls_sub(entropy(phi_mu_c), entropy(mu_u))),
          f"non-invertible Phi: gain = {ls_render(gain_c)}, D = {ls_render(d_c)}")

    # Thm 1.2 chain rule: nested resolutions on Z/8, blocks of 2 inside blocks of 4.
    fine = [[0, 1], [2, 3], [4, 5], [6, 7]]
    coarse = [[0, 1, 2, 3], [4, 5, 6, 7]]
    mu3 = [Fraction(1, 8)] * 8
    mu3[0] = Fraction(1, 2)
    mu3[1] = Fraction(1, 4)
    mu3[2] = Fraction(1, 8)
    mu3[3] = Fraction(1, 8)
    s = sum(mu3, Fraction(0))
    mu3 = [x / s for x in mu3]
    pi1 = block_average(mu3, fine)
    pi2 = block_average(mu3, coarse)
    d_total = kl(mu3, pi2)
    d_fine = kl(mu3, pi1)
    d_step = kl(pi1, pi2)
    check("C1_chain_rule", ls_is_zero(ls_sub(d_total, ls_add(d_fine, d_step))),
          f"D(mu||Pi2) = {ls_render(d_total)}")
    # quadratic twin: |mu|^2 - |Pi mu|^2 = |mu - Pi mu|^2
    diff = [a - b for a, b in zip(mu3, pi1)]
    twin_lhs = l2sq(mu3) - l2sq(pi1)
    twin_rhs = l2sq(diff)
    check("C2_quadratic_twin", twin_lhs == twin_rhs,
          f"|mu|^2-|Pi mu|^2 = {frac_render(twin_lhs)}")

    # Thm 2.1 commutation defect: identity on two instances.
    r2_def, r2_hid, hidden2, _, _ = commutation_defect(mu2, rot, blocks)
    check("D1_defect_identity",
          r_def == r_hid and r2_def == r2_hid,
          f"R mu = {[frac_render(x) for x in r_def]}")
    # L1 bound at the equality case (pinned: bound is tight here).
    check("D2_defect_l1_bound_equality_case",
          l1(r_def) <= l1(hidden) and l1(r_def) == l1(hidden),
          f"||R||_1={frac_render(l1(r_def))} = ||hidden||_1={frac_render(l1(hidden))}")
    # Strict instance: a within-block swap cancels the hidden part in block mass,
    # so the bound is strict: the inequality direction is discriminating.
    mu3b = [Fraction(3, 4), Fraction(1, 4), Fraction(0), Fraction(0)]
    swap_in = [1, 0, 2, 3]
    r3_def, r3_hid, hidden3, _, _ = commutation_defect(mu3b, swap_in, blocks)
    check("D3_defect_identity_strict_case", r3_def == r3_hid,
          f"R mu = {[frac_render(x) for x in r3_def]}")
    check("D4_defect_l1_bound_strict_case",
          l1(r3_def) < l1(hidden3),
          f"||R||_1={frac_render(l1(r3_def))} < ||hidden||_1={frac_render(l1(hidden3))}")

# ---------------------------------------------------------------------------
# D: discrete Mori-Zwanzig memory identity on exact rational linear maps
# ---------------------------------------------------------------------------

def run_mori_zwanzig_checks() -> None:
    n = 4
    blocks = [[0, 1], [2, 3]]
    Pi = block_proj_matrix(blocks, n)
    I = mat_identity(n)
    Q = mat_sub(I, Pi)
    # mixing shear map (does not preserve blocks)
    U = [
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(1)],
    ]
    ok_all = True
    for t in range(0, 6):
        # lhs: Pi U^{t+1}
        lhs = mat_mul(Pi, mat_pow(U, t + 1))
        # rhs: sum_{s=0}^{t} [Pi U (Q U)^s Pi] U^{t-s} + Pi U (Q U)^t Q
        rhs = [[Fraction(0)] * n for _ in range(n)]
        PiU = mat_mul(Pi, U)
        QU = mat_mul(Q, U)
        for s in range(0, t + 1):
            term = mat_mul(mat_mul(mat_mul(PiU, mat_pow(QU, s)), Pi), mat_pow(U, t - s))
            rhs = mat_add(rhs, term)
        tail = mat_mul(mat_mul(PiU, mat_pow(QU, t)), Q)
        rhs = mat_add(rhs, tail)
        if not mat_eq(lhs, rhs):
            ok_all = False
    check("E1_mori_zwanzig_identity", ok_all, "verified t=0..5")
    # per-step defect R = Pi U Q: zero for block-preserving U, nonzero for mixing U
    R_mix = mat_mul(Pi, mat_mul(U, Q))
    # block-commuting U (Pi U = U Pi): each block matrix has equal row/col sums
    h = Fraction(1, 2)
    U_pres = [
        [Fraction(1), h, Fraction(0), Fraction(0)],
        [h, Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), h],
        [Fraction(0), Fraction(0), h, Fraction(1)],
    ]
    R_pres = mat_mul(Pi, mat_mul(U_pres, Q))
    zero_mat = [[Fraction(0)] * n for _ in range(n)]
    # Pi U Q = Pi U - Pi U Pi. Vanishing means ker(Pi) is U-invariant,
    # not that U commutes with Pi. Noncommuting zero-defect counterexample.
    m = (1, 1, 0, 0)
    hvec = (1, -1, 0, 0)
    U_tri = [[Fraction(i == j) + Fraction(hvec[i] * m[j], 2)
              for j in range(n)] for i in range(n)]
    R_tri = mat_mul(Pi, mat_mul(U_tri, Q))
    identity = all(mat_eq(mat_mul(Pi, mat_mul(V, Q)),
                          mat_sub(mat_mul(Pi, V), mat_mul(mat_mul(Pi, V), Pi)))
                   for V in (U_pres, U, U_tri))
    check("E2_defect_kernel_invariance_not_commutation",
          identity and mat_eq(R_pres, zero_mat) and not mat_eq(R_mix, zero_mat)
          and mat_eq(R_tri, zero_mat) and not mat_eq(mat_mul(Pi, U_tri), mat_mul(U_tri, Pi)),
          "Pi U Q = Pi U - Pi U Pi; noncommuting U can have zero defect")

# ---------------------------------------------------------------------------
# E: resolution-horizon masking paradox
# ---------------------------------------------------------------------------

def run_masking_finite() -> None:
    """Finite permutation instance: macro entropy monotone window while sub-grid
    shear (hidden KL / hidden L1) amplifies; periodicity obstruction verified."""
    best = None
    for mod, cell in ((4, 2), (6, 2), (6, 3)):
        perm = cat_map_perm(mod)
        n = mod * mod
        try:
            order = perm_order(perm)
        except ValueError:
            continue
        blocks = cells_blocks(mod, cell)
        nb = len(blocks)
        starts = []
        # resolved starts: uniform on a single cell
        for b in range(nb):
            law = [Fraction(0)] * n
            for i in blocks[b]:
                law[i] = Fraction(1, len(blocks[b]))
            starts.append(("celluniform", b, law))
        # point-mass starts
        for st in (0, n // 2, n - 1):
            law = [Fraction(0)] * n
            law[st] = Fraction(1)
            starts.append(("pointmass", st, law))
        for tag, idx, mu0 in starts:
            laws = [mu0]
            cur = mu0
            for _ in range(order):
                cur = apply_perm(cur, perm)
                laws.append(cur)
            # exact periodicity of the state
            if laws[order] != laws[0]:
                continue
            Hs = [entropy(block_masses(lw, blocks)) for lw in laws]
            Ds = [kl(lw, block_average(lw, blocks)) for lw in laws]
            h1 = [l1([a - b for a, b in zip(lw, block_average(lw, blocks))]) for lw in laws]
            # resolved start?
            resolved0 = ls_is_zero(Ds[0])
            # sub-grid shear appears/amplifies
            shear_pos = any(ls_sign(d) > 0 for d in Ds[1:])
            h_ampl = any(h1[t + 1] > h1[t] for t in range(order))
            # monotone window (either direction) of length >= 2
            signs = [ls_sign(ls_sub(Hs[t + 1], Hs[t])) for t in range(order)]
            window = 0
            best_window = 0
            for sgn in (1, -1):
                run = 0
                for s in signs:
                    if s == sgn:
                        run += 1
                        best_window = max(best_window, run)
                    else:
                        run = 0
            window = best_window
            # reversal exists (some strict decrease after a strict increase or vice versa)
            reversal = (1 in signs) and (-1 in signs)
            # macro entropy bounded by ln(#cells)
            bound = ls_ln_int(nb)
            bounded = all(ls_sign(ls_sub(bound, h)) >= 0 for h in Hs)
            # periodic return of resolved entropy
            periodic_H = ls_is_zero(ls_sub(Hs[order], Hs[0]))
            score = (resolved0, shear_pos, h_ampl, window >= 2, reversal, bounded, periodic_H)
            if best is None or sum(score) > sum(best[0]):
                best = (score, mod, cell, tag, idx, order, window,
                        ls_render(Ds[1]), frac_render(h1[1]), frac_render(max(h1)))
    if best is None:
        check("F0_finite_instance_found", False)
        return
    score, mod, cell, tag, idx, order, window, d1, h1v, hmax = best
    check("F1_resolved_start", score[0], f"mod={mod} cell={cell} start={tag}{idx}")
    check("F2_subgrid_shear_appears", score[1], f"D(mu_1||Pi mu_1) = {d1}")
    check("F3_hidden_l1_amplifies_gt1", score[2], f"hidden L1 step1 = {h1v}, max = {hmax}")
    check("F4_macro_monotone_window_ge2", score[3], f"window = {window} steps")
    check("F5_reversal_within_period", score[4], f"period = {order}")
    check("F6_macro_entropy_bounded", score[5], f"H <= ln({(mod//cell)**2}) all t")
    check("F7_resolved_entropy_periodic", score[6], f"H(Pi mu_T) = H(Pi mu_0), T = {order}")


def run_masking_ratchet_q2() -> None:
    """Exact Q^2 non-normal ratchet: macro closure EXACT (defect 0) while sub-grid
    shear amplifies by 9/4 > 1 and total energy by 5/4 > 1."""
    half = Fraction(1, 2)
    # A = [[1/2, 1], [0, -1/2]]; pi(x) = (x1 + x2)/2
    def A(x):
        return (half * x[0] + x[1], -half * x[1])

    def pi(x):
        return (x[0] + x[1]) / 2

    x0 = (Fraction(0), Fraction(1))
    # macro closure: pi(A x) == (1/2) pi(x) exactly, hence defect 0 at every step
    closure_ok = True
    defect_zero = True
    x = x0
    macro_e = []
    for _ in range(9):
        ax = A(x)
        if pi(ax) != half * pi(x):
            closure_ok = False
        if pi(ax) - half * pi(x) != Fraction(0):
            defect_zero = False
        macro_e.append(pi(x) ** 2)
        x = ax
    check("G1_macro_closure_exact", closure_ok)
    check("G2_defect_zero_all_steps", defect_zero, "delta_emg = 0 for t=0..8")
    # macro energy strictly contractive: ratio exactly 1/4 per step
    ratios_ok = all(macro_e[t + 1] * 4 == macro_e[t] for t in range(len(macro_e) - 1))
    check("G3_macro_energy_contractive_quarter", ratios_ok,
          f"E_macro(0) = {frac_render(macro_e[0])}, ratio = 1/4 exact")
    # sub-grid shear amplification > 1 (exact 9/4) and total energy 5/4 > 1
    def shear2(x):
        d = (x[0] - x[1]) / 2
        return d * d + d * d

    ax0 = A(x0)
    s_ratio = shear2(ax0) / shear2(x0)
    e_ratio = (ax0[0] ** 2 + ax0[1] ** 2) / (x0[0] ** 2 + x0[1] ** 2)
    check("G4_subgrid_shear_amplifies", s_ratio == Fraction(9, 4),
          f"shear ratio = {frac_render(s_ratio)} (pinned exact, >1)")
    check("G5_total_energy_amplifies", e_ratio == Fraction(5, 4),
          f"energy ratio = {frac_render(e_ratio)} (pinned exact, >1)")
    check("G6_defect_blind_boundary", defect_zero and s_ratio > 1,
          "delta_emg = 0 YET sub-grid shear x9/4: defect alone is blind")
    # One-step transient characterization (pinned exactly): eigenvalues +-1/2
    # (trace 0, det -1/4, spectral radius 1/2 < 1); shear2 trajectory
    # 1/2, 9/8, 1/32, 9/128 decays below its initial value from t = 2.
    # Sustained amplification lives in the feedback instance (checks H1-H6).
    traj_shear = []
    x = x0
    for _ in range(4):
        traj_shear.append(shear2(x))
        x = A(x)
    pinned_traj = [Fraction(1, 2), Fraction(9, 8), Fraction(1, 32), Fraction(9, 128)]
    trace = Fraction(1, 2) + Fraction(-1, 2)
    det = Fraction(1, 2) * Fraction(-1, 2) - Fraction(1) * Fraction(0)
    eig_pinned = (trace == 0 and det == Fraction(-1, 4)
                  and Fraction(1, 2) ** 2 + det == 0
                  and Fraction(-1, 2) ** 2 + det == 0)
    check("G7_one_step_transient_pinned",
          traj_shear == pinned_traj and traj_shear[2] < traj_shear[0] and eig_pinned,
          f"shear2 traj = {[frac_render(v) for v in traj_shear]}, "
          f"eigenvalues +-1/2 (spectral radius 1/2 < 1)")

# ---------------------------------------------------------------------------
# F: early-warning witness strictly before macro energy explosion
# ---------------------------------------------------------------------------

def run_early_warning() -> None:
    """Feedback cascade on Q^2: m' = m/2 + s/64, s' = 2s (sub-grid shear feeds the
    macro scale with gain 1/64, the pressure-feedback shape). pi(m,s) = m,
    fitted macro law T_macro(m) = m/2. Witness: commutation defect delta(t)."""
    gain = Fraction(1, 64)
    half = Fraction(1, 2)

    def step(x):
        m, s = x
        return (half * m + gain * s, 2 * s)

    x = (Fraction(1), Fraction(1, 64))
    traj = [x]
    for _ in range(14):
        x = step(x)
        traj.append(x)
    macro_e = [m * m for m, _ in traj]
    # exact crossover index n*: first t with E(t+1) >= E(t)
    n_star = None
    for t in range(len(macro_e) - 1):
        if macro_e[t + 1] >= macro_e[t]:
            n_star = t
            break
    check("H1_crossover_pinned", n_star == 6, f"n* = {n_star} (pinned exact)")
    if n_star is None:
        return
    # macro energy strictly decreasing before n*
    decreasing = all(macro_e[t + 1] < macro_e[t] for t in range(n_star))
    check("H2_macro_contractive_before_crossover", decreasing,
          f"E strictly decreasing t=0..{n_star}")
    # witness: defect delta(t) = |pi(T x_t) - T_macro(pi x_t)| = s_t/64 > 0, ratio exactly 2
    deltas = []
    for (m, s) in traj:
        nxt = step((m, s))
        deltas.append(abs(nxt[0] - half * m))
    witness_positive = all(d > 0 for d in deltas)
    ratio_two = all(deltas[t + 1] == 2 * deltas[t] for t in range(len(deltas) - 1))
    check("H3_witness_positive_growing", witness_positive and ratio_two,
          f"delta(0) = {frac_render(deltas[0])}, ratio = 2 exact")
    # witness fires strictly before macro explosion
    fires_at = 0 if deltas[0] > 0 else 1
    check("H4_witness_strictly_before_explosion", fires_at < n_star,
          f"witness fires at t={fires_at} < n*={n_star}")
    # sub-grid shear amplifies by exactly 4 per step (energy) from t=0
    shear_e = [s * s for _, s in traj]
    shear_ratio = all(shear_e[t + 1] == 4 * shear_e[t] for t in range(len(shear_e) - 1))
    check("H5_subgrid_shear_quadruples", shear_ratio and shear_e[1] > shear_e[0],
          f"shear energy ratio = 4 > 1 exact")
    # explosion after crossover: E grows for 4 steps past n* and ends far above the
    # masking-window minimum
    post_growth = all(macro_e[n_star + k + 1] > macro_e[n_star + k]
                      for k in range(0, 4) if n_star + k + 1 < len(macro_e))
    window_min = min(macro_e[: n_star + 1])
    explosion_ratio = macro_e[-1] / window_min
    exploded = explosion_ratio == Fraction(8006765785964089, 763400617984)
    check("H6_macro_explosion_after_crossover", post_growth and exploded,
          f"E(end)/E(window min) = {frac_render(explosion_ratio)} (pinned exact)")

# ---------------------------------------------------------------------------
# G: repeated-forgetting monotone entropy (Obstruction A): guaranteed instance
# ---------------------------------------------------------------------------

def run_repeated_forgetting() -> None:
    """mu_{t+1} = Pi Phi mu_t: macro entropy gain is exactly D(Phi mu_t || Pi Phi mu_t) >= 0
    (monotone by construction) while the pre-forgetting hidden shear is nonzero."""
    n = 4
    blocks = [[0, 1], [2, 3]]
    perm = [1, 2, 3, 0]
    mu = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    ok_identity = True
    ok_nonneg = True
    ok_strict = False
    hidden_nonzero = False
    for _ in range(6):
        phi_mu = apply_perm(mu, perm)
        pi_phi_mu = block_average(phi_mu, blocks)
        gain = ls_sub(entropy(pi_phi_mu), entropy(mu))
        d = kl(phi_mu, pi_phi_mu)
        if not ls_is_zero(ls_sub(gain, d)):
            ok_identity = False
        if ls_sign(d) < 0:
            ok_nonneg = False
        if ls_sign(d) > 0:
            ok_strict = True
        hidden = [a - b for a, b in zip(phi_mu, pi_phi_mu)]
        if l1(hidden) > 0:
            hidden_nonzero = True
        mu = pi_phi_mu
    check("I1_forgetting_gain_identity", ok_identity)
    check("I2_forgetting_gain_nonneg", ok_nonneg)
    check("I3_forgetting_strict_then_fixed", ok_strict)
    check("I4_hidden_shear_invisible_in_macro_law", hidden_nonzero,
          "pre-forgetting hidden L1 > 0 while macro law gains entropy monotonically")

# ---------------------------------------------------------------------------
# H: NO_FORCED_LINK registry (zero vocabulary smuggling)
# ---------------------------------------------------------------------------

NO_FORCED_LINK_REGISTRY = [
    ("continuum-local-resolution-operator",
     "NO_FORCED_LINK: studies/equilibrium-resolution-obstructions/REPORT.md section 4.2 "
     "defines block coarse-graining and uniform lift; no connection to an NS388 "
     "operator is established here."),
    ("continuum-equilibrium-entropy-operator",
     "NO_FORCED_LINK: studies/equilibrium-resolution-obstructions/REPORT.md sections 4.1-4.4 "
     "define coarse entropy and relative-entropy identities with a many-step budget; "
     "no connection to an NS388 operator is established here."),
    ("ns388-shell-cascade-discrete-map",
     "NO_FORCED_LINK: Family 388 shell cascades are smooth-cutoff PDE constructions "
     "with unspecified constants; no iterable discrete shell-to-shell operator exists."),
    ("ns388-pressure-feedback-threshold",
     "NO_FORCED_LINK: pressure-feedback gains are soft exponent choices ('a power', "
     "mu^-2 losses); no exact numeric threshold exists to bridge to."),
    ("ns388-mod10007-certificate",
     "NO_FORCED_LINK: the only fully discrete object in Family 388 (Paper III mod-10007 "
     "integer-minor certificate, output table d=4785/2802/5721) is a polynomial-ideal "
     "membership certificate; it shares no operator with coarse-graining."),
    ("ns390-focused-wave-stabilization",
     "NO_FORCED_LINK: Family 390 IV stabilization is an analytic local value+gradient "
     "measurement construction at foci; no discrete iterable operator was extracted; "
     "vocabulary overlap ('focus', 'stabilization') is not a mathematical link."),
    ("delta_emg-zero-implies-no-cascade",
     "NO_FORCED_LINK (falsified): exact instance G shows delta_emg = 0 with sub-grid "
     "shear amplification 9/4 > 1; defect-zero does not imply absence of a ratchet."),
    ("macro-entropy-explosion-finite-resolution",
     "NO_FORCED_LINK (obstruction): on finite resolution spaces macro entropy is "
     "periodic and bounded by ln(#cells); it cannot explode (checks F6/F7)."),
    ("pinsker-sqrt-2D-cross-type-bound",
     "NO_FORCED_LINK for pure int/Fraction verifiers: ||R mu||_1 <= sqrt(2 D(mu||Pi mu)) "
     "compares a rational against a log-sum; e^(rational) is transcendental, so the "
     "cross-type comparison is not decidable by bigint products. The exact-arithmetic "
     "boundary is the L1<=L1 form (checks D2/D4) plus the quadratic twin (check C2)."),
    ("sustained-ratchet-reading-of-G-instance",
     "NO_FORCED_LINK (falsified reading): the Q^2 ratchet instance G is a ONE-STEP "
     "non-normal transient (eigenvalues +-1/2, spectral radius 1/2 < 1, shear2 trajectory "
     "1/2, 9/8, 1/32, 9/128 pinned in check G7); sustained amplification exists only in "
     "the feedback instance H (shear x4/step, checks H1-H6)."),
]

SYNTHETIC_EXAMPLE_REGISTRY = [
    ("commutation-defect-formalism",
     "SYNTHETIC_EXAMPLE (exact identity, checks D1/D2/G/H): the thesis delta_emg proposal "
     "d(pi T, T_macro pi) and the finite-resolution defect R = (pi Phi - Phi_macro pi) "
     "have a similar operator shape; the finite example uses a defect/hidden-"
     "entropy witness, not derived from NS388."),
    ("mori-zwanzig-memory-as-feedback",
     "SYNTHETIC_EXAMPLE (exact identity, check E1/E2): the per-step defect R = Pi U Q and the "
     "memory terms [Pi U (Q U)^s Pi] are the exact discrete form of sub-grid -> macro "
     "feedback in this synthetic model; no NS388 pressure operator is used."),
    ("masking-paradox",
     "SYNTHETIC_EXAMPLE (exact instance, checks F/G): macro-observable entropy can look "
     "monotone/contractive while sub-grid shear amplifies by > 1."),
    ("early-warning-witness",
     "SYNTHETIC_EXAMPLE (exact instance, check H): the commutation-defect witness fires "
     "strictly before macro energy explosion (exact crossover index n*)."),
]


def run_registry_checks() -> None:
    ok = True
    for name, _ in NO_FORCED_LINK_REGISTRY:
        if not name or not isinstance(name, str):
            ok = False
    for name, _ in SYNTHETIC_EXAMPLE_REGISTRY:
        if not name:
            ok = False
    check("J1_registry_wellformed", ok,
          f"{len(NO_FORCED_LINK_REGISTRY)} NO_FORCED_LINK, {len(SYNTHETIC_EXAMPLE_REGISTRY)} SYNTHETIC_EXAMPLE")
    # every registry entry must carry an explicit reason string
    reasons_ok = all(len(reason) > 40 for _, reason in NO_FORCED_LINK_REGISTRY)
    reasons_ok = reasons_ok and all(len(reason) > 40 for _, reason in SYNTHETIC_EXAMPLE_REGISTRY)
    check("J2_registry_reasons_present", reasons_ok)

# ---------------------------------------------------------------------------
# AST hygiene and leak scan (self)
# ---------------------------------------------------------------------------

BANNED_TOKENS = (
    "/" + "home" + "/",
    "/" + "Users" + "/",
    "Mis" + "tral",
    "Vi" + "be",
    "S" + "OP-",
    "E" + "XP-",
    "K" + "G-",
    "AU" + "DIT-",
)

BANNED_IMPORTS = ("math", "cmath", "random", "numpy", "scipy", "torch", "sympy")


def run_hygiene_checks() -> None:
    src = SCRIPT_PATH.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=SCRIPT_PATH.name)
    bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    check("K1_zero_bare_asserts", len(bare_asserts) == 0)
    float_literals = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, float)
    ]
    check("K2_zero_float_literals", len(float_literals) == 0)
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_IMPORTS:
                    bad_imports.append(alias.name)
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in BANNED_IMPORTS:
                bad_imports.append(node.module)
    check("K3_no_banned_imports", len(bad_imports) == 0)
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    check("K4_no_float_calls", len(float_calls) == 0)
    leaks = [tok for tok in BANNED_TOKENS if tok in src]
    check("K5_zero_host_or_internal_leaks", len(leaks) == 0,
          f"leaks: {leaks}" if leaks else "clean")

# ---------------------------------------------------------------------------
# report
# ---------------------------------------------------------------------------

def run_all_exact_checks() -> None:
    CHECKS.clear()
    VALUES.clear()
    run_identity_checks()
    run_mori_zwanzig_checks()
    run_masking_finite()
    run_masking_ratchet_q2()
    run_early_warning()
    run_repeated_forgetting()
    run_registry_checks()
    run_hygiene_checks()


def render_report(include_selfcheck: bool, selfcheck_lines: list[str],
                  selfcheck_ok: bool) -> str:
    lines = []
    lines.append("CONTINUUM-NS388 CONVERGENCE EXACT VERIFIER")
    lines.append("arithmetic: pure int/Fraction; log-sums over ln(prime) decided by bigint comparison")
    for name in sorted(CHECKS):
        status = "PASS" if CHECKS[name] else "FAIL"
        line = f"CHECK {name} {status}"
        if name in VALUES:
            line += f" | {VALUES[name]}"
        lines.append(line)
    total = len(CHECKS)
    passed = sum(1 for v in CHECKS.values() if v)
    lines.append(f"SUMMARY {passed}/{total} checks passed")
    lines.append(f"NO_FORCED_LINK boundaries: {len(NO_FORCED_LINK_REGISTRY)}")
    lines.append(f"SYNTHETIC_EXAMPLE entries: {len(SYNTHETIC_EXAMPLE_REGISTRY)}")
    if include_selfcheck:
        lines.extend(selfcheck_lines)
    overall = (passed == total) and (selfcheck_ok or not include_selfcheck)
    lines.append(f"OVERALL {'PASS' if overall else 'FAIL'}")
    return "\n".join(lines) + "\n"

# ---------------------------------------------------------------------------
# 3-mode self-check
# ---------------------------------------------------------------------------

MODES = [
    ["-I", "-B"],
    ["-I", "-O", "-B"],
    ["-I", "-B", "-W", "error"],
]


def run_selfcheck() -> tuple[list[str], bool]:
    lines = []
    ok = True
    outputs: list[bytes] = []
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    for mode in MODES:
        cmd = [sys.executable, *mode, str(SCRIPT_PATH), "--inner"]
        proc = subprocess.run(cmd, capture_output=True, env=env, timeout=120)
        tag = " ".join(mode)
        if proc.returncode != 0:
            ok = False
            lines.append(f"SELFCHECK mode [{tag}] rc={proc.returncode} FAIL")
        if proc.stderr != b"":
            ok = False
            lines.append(f"SELFCHECK mode [{tag}] stderr={len(proc.stderr)}B FAIL")
        outputs.append(proc.stdout)
        lines.append(f"SELFCHECK mode [{tag}] rc={proc.returncode} "
                     f"stderr={len(proc.stderr)}B stdout={len(proc.stdout)}B")
    if len(set(outputs)) != 1:
        ok = False
        lines.append("SELFCHECK byte-identical stdout across 3 modes FAIL")
    else:
        lines.append("SELFCHECK byte-identical stdout across 3 modes PASS")
    cache = SCRIPT_PATH.parent / "__pycache__"
    if cache.exists():
        ok = False
        lines.append("SELFCHECK pycache absent FAIL")
    else:
        lines.append("SELFCHECK pycache absent (PYCACHE=0) PASS")
    lines.append(f"SELFCHECK overall {'PASS' if ok else 'FAIL'}")
    return lines, ok

# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main(argv: list[str]) -> int:
    if len(argv) > 2 or (len(argv) == 2 and argv[1] not in ("--inner", "--selfcheck")):
        sys.stderr.write("usage: verify_continuum_ns388_convergence.py [--inner|--selfcheck]\n")
        return 2
    inner = len(argv) == 2 and argv[1] == "--inner"
    run_all_exact_checks()
    if inner:
        sys.stdout.write(render_report(include_selfcheck=False, selfcheck_lines=[],
                                       selfcheck_ok=True))
        return 0 if all(CHECKS.values()) else 1
    selfcheck_lines, selfcheck_ok = run_selfcheck()
    sys.stdout.write(render_report(include_selfcheck=True, selfcheck_lines=selfcheck_lines,
                                   selfcheck_ok=selfcheck_ok))
    exact_ok = all(CHECKS.values())
    return 0 if (exact_ok and selfcheck_ok) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
