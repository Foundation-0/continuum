"""Empirical binary64 eigvalsh cliff audit & exact rational certificate generator.

SCOPE: This module uses NumPy/SciPy (binary64) SOLELY for:
  1. Measuring empirical binary64 eigvalsh silent PSD flip rates (monomial vs
     orthogonal polynomial congruence) against the exact Q/Z oracle in
     ym_ortho_exact.py.
  2. Finding numerical interior-point primal/dual SDP points and variational
     trial vectors that are then rounded and repaired in EXACT Q, so that
     every exported certificate is 100% independently verified without floats
     by ym_ortho_exact.py AND by the zero-float ISO C11 verifier.

This module is NEVER imported by ym_ortho_exact.py or by `run_study.py --verify-only`.
"""

from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time

import numpy as np
from scipy.linalg import eigh, qr as scipy_qr
from scipy.stats import binomtest, fisher_exact

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

import ym_ortho_exact as yme


# ============================================================================
# Exact Hypothesis Testing Helpers (McNemar + Fisher + Holm-Bonferroni)
# ============================================================================

def exact_mcnemar_pvalue(b, c):
    """Exact two-sided McNemar p-value on discordant counts (b, c)."""
    n = b + c
    if n == 0:
        return 1.0
    return float(binomtest(min(b, c), n, 0.5, alternative="two-sided").pvalue)


def exact_fisher_pvalue(f1, n1, f2, n2):
    """Exact two-sided Fisher's exact test comparing flip counts f1/n1 vs f2/n2."""
    table = [[f1, n1 - f1], [f2, n2 - f2]]
    return float(fisher_exact(table, alternative="two-sided").pvalue)


def holm_bonferroni(pvals):
    """Holm-Bonferroni step-down adjusted p-values (preserving input order)."""
    m = len(pvals)
    if m == 0:
        return []
    order = sorted(range(m), key=lambda i: pvals[i])
    adj = [0.0] * m
    running_max = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, pvals[idx] * (m - rank))
        if val > running_max:
            running_max = val
        adj[idx] = running_max
    return adj


def cond_log10_fp64(A):
    """Symmetric binary64 condition number log10(|lam_max| / |lam_min|)."""
    eigs = np.linalg.eigvalsh(A)
    lmin = float(eigs[0])
    lmax = float(eigs[-1])
    if lmin <= 0.0:
        return None, lmin
    return float(math.log10(lmax / lmin)), lmin


# ============================================================================
# Exact Linear Solver (Q) for Sparse Pivoted-QR Exact Dual Repair
# ============================================================================

def exact_solve_linear_q(A_q, b_q):
    n = len(b_q)
    aug = [A_q[i][:] + [b_q[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise RuntimeError(f"Singular exact repair matrix at col {col}")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1, 1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def pack_lower_tri(C_q):
    nb = len(C_q)
    return [yme.frac_to_str(C_q[i][j]) for i in range(nb) for j in range(i + 1)]


def pack_sym_upper(Y_q):
    nb = len(Y_q)
    return [yme.frac_to_str(Y_q[i][j]) for i in range(nb) for j in range(i, nb)]


# ============================================================================
# Part 1: 1D Orthogonal-Polynomial Cliff Audit (K = 6..20, Both Systems)
# ============================================================================

def run_1d_ortho_cliff_audit():
    """Head-to-head 1D monomial vs orthogonal bases across K in {6,8,10,12,14,16,18,20}
    on quartic_g1 and double_well_mu-5, plus matched well-conditioned controls.
    """
    systems = [
        {
            "name": "quartic_g1",
            "mu": Fraction(1, 1),
            "g": Fraction(1, 1),
            "E_center": Fraction(1392351641530, 10**12),
            "m2_center": Fraction(305813650718, 10**12),
            "slope": Fraction(0, 1),
            "herm_alpha": Fraction(1, 2),
            "cheb_R": Fraction(5, 2),
            "leg_R": Fraction(5, 2),
            "boxes": {
                6:  (Fraction(4, 100),   Fraction(12, 1000)),
                8:  (Fraction(2, 1000),  Fraction(2, 1000)),
                10: (Fraction(25, 10**5), Fraction(15, 10**5)),
                12: (Fraction(2, 10**4), Fraction(8, 10**6)),
                14: (Fraction(7, 10**6), Fraction(6, 10**7)),
                16: (Fraction(1, 10**6), Fraction(4, 10**7)),
                18: (Fraction(25, 10**9), Fraction(22, 10**9)),
                20: (Fraction(5, 10**9), Fraction(25, 10**10)),
                22: (Fraction(1, 10**9), Fraction(5, 10**10)),
            },
        },
        {
            "name": "double_well_mu-5",
            "mu": Fraction(-5, 1),
            "g": Fraction(1, 1),
            "E_center": Fraction(-341014276, 10**8),
            "m2_center": Fraction(202444913, 10**8),
            "slope": Fraction(12, 10),
            "herm_alpha": Fraction(1, 1),
            "cheb_R": Fraction(4, 1),
            "leg_R": Fraction(4, 1),
            "boxes": {
                6:  (Fraction(25, 100), Fraction(12, 100)),
                8:  (Fraction(15, 100), Fraction(8, 100)),
                10: (Fraction(10, 100), Fraction(5, 100)),
                12: (Fraction(5, 100),  Fraction(2, 100)),
                14: (Fraction(2, 100),  Fraction(1, 100)),
                16: (Fraction(1, 100),  Fraction(5, 1000)),
                18: (Fraction(5, 1000), Fraction(2, 1000)),
                20: (Fraction(3, 1000), Fraction(1, 1000)),
                22: (Fraction(2, 1000), Fraction(8, 10000)),
            },
        },
    ]

    bases = ["mono", "herm_dyadic", "herm_isqrt", "cheb", "leg"]
    Ks = [6, 8, 10, 12, 14, 16, 18, 20, 22]
    nE, nm2 = 20, 10  # 200 grid points per (system, K) => 3,600 total frontier points

    rows = []
    exact_verify_samples = []
    # Track discordant pairs for McNemar tests (mono flipped, ortho didn't) vs (mono didn't, ortho did)
    p_entries = []  # (row_idx, basis, test_type, p_raw)

    for sys_cfg in systems:
        sname = sys_cfg["name"]
        mu = sys_cfg["mu"]
        g = sys_cfg["g"]
        E_c = sys_cfg["E_center"]
        m2_c = sys_cfg["m2_center"]
        slope = sys_cfg["slope"]
        alpha = sys_cfg["herm_alpha"]
        R_ch = sys_cfg["cheb_R"]
        R_le = sys_cfg["leg_R"]

        for K in Ks:
            dE_s, dm2_s = sys_cfg["boxes"][K]
            C_map = {
                "mono": None,
                "herm_dyadic": yme.hermite_basis(K, alpha, "dyadic"),
                "herm_isqrt": yme.hermite_basis(K, alpha, "isqrt"),
                "cheb": yme.chebyshev_basis(K, R_ch),
                "leg": yme.legendre_basis(K, R_le),
            }
            flips = {b: 0 for b in bases}
            false_pos = {b: 0 for b in bases}
            false_neg = {b: 0 for b in bases}
            discord_b = {b: 0 for b in bases if b != "mono"}  # mono flipped & ortho ok
            discord_c = {b: 0 for b in bases if b != "mono"}  # mono ok & ortho flipped
            kappas = {b: [] for b in bases}
            exact_congruence_matches = 0
            exact_feasible_count = 0
            npts = 0
            flipped_samples = []
            nonflipped_samples = []

            for i in range(nE):
                u = Fraction(2 * i - (nE - 1), nE - 1)
                E = E_c + u * dE_s
                m2_r = m2_c + slope * (u * dE_s)
                for j in range(nm2):
                    v = Fraction(2 * j - (nm2 - 1), nm2 - 1)
                    m2 = m2_r + v * dm2_s
                    if m2 <= 0:
                        continue
                    npts += 1
                    m = yme.moments_anharmonic(E, m2, mu, g, K)
                    H = yme.build_hankel_full(m, K)
                    evH, odH = yme.split_even_odd(H)
                    ex_mono = yme.exact_ldlt_strict_pd(evH)[0] and yme.exact_ldlt_strict_pd(odH)[0]
                    if ex_mono:
                        exact_feasible_count += 1

                    # Exact congruence check across all orthogonal bases on every point
                    all_ex_ok = True
                    fp_ok_map = {}
                    for b in bases:
                        M = H if C_map[b] is None else yme.mat_congruence_q(C_map[b], H)
                        if b != "mono":
                            evM, odM = yme.split_even_odd(M)
                            ex_b = yme.exact_ldlt_strict_pd(evM)[0] and yme.exact_ldlt_strict_pd(odM)[0]
                            if ex_b != ex_mono:
                                all_ex_ok = False
                        Af = np.array([[float(x) for x in r] for r in M], dtype=np.float64)
                        lk, lmin = cond_log10_fp64(Af)
                        fp_ok = lmin > 0.0
                        fp_ok_map[b] = fp_ok
                        if lk is not None and ex_mono:
                            kappas[b].append(lk)
                        if fp_ok != ex_mono:
                            flips[b] += 1
                            if fp_ok and not ex_mono:
                                false_pos[b] += 1
                            else:
                                false_neg[b] += 1
                    if all_ex_ok:
                        exact_congruence_matches += 1
                    else:
                        raise RuntimeError(f"Exact congruence invariance violated at {sname} K={K}")

                    mono_flipped = (fp_ok_map["mono"] != ex_mono)
                    for b in bases:
                        if b == "mono":
                            continue
                        b_flipped = (fp_ok_map[b] != ex_mono)
                        if mono_flipped and not b_flipped:
                            discord_b[b] += 1
                        elif (not mono_flipped) and b_flipped:
                            discord_c[b] += 1

                    pt_rec = {
                        "system": sname,
                        "mu": yme.frac_to_str(mu),
                        "g": yme.frac_to_str(g),
                        "K": K,
                        "E": yme.frac_to_str(E),
                        "m2": yme.frac_to_str(m2),
                        "herm_alpha": yme.frac_to_str(alpha),
                        "cheb_R": yme.frac_to_str(R_ch),
                        "leg_R": yme.frac_to_str(R_le),
                        "exact_pd": ex_mono,
                        "mono_fp64_flipped": mono_flipped,
                    }
                    if mono_flipped and len(flipped_samples) < 5:
                        flipped_samples.append(pt_rec)
                    elif (not mono_flipped) and len(nonflipped_samples) < 5:
                        nonflipped_samples.append(pt_rec)

            # Keep up to 6 representative points per (system, K) for independent Python & C11 exact replay
            exact_verify_samples.extend(flipped_samples[:3] + nonflipped_samples[:3])

            row_idx = len(rows)
            stats_by_basis = {}
            for b in bases:
                entry = {
                    "flips": flips[b],
                    "false_pos": false_pos[b],
                    "false_neg": false_neg[b],
                    "flip_rate": round(flips[b] / npts, 6),
                    "median_log10_kappa": round(float(np.median(kappas[b])), 3) if kappas[b] else None,
                    "max_log10_kappa": round(float(np.max(kappas[b])), 3) if kappas[b] else None,
                }
                if b != "mono":
                    pm = exact_mcnemar_pvalue(discord_b[b], discord_c[b])
                    pf = exact_fisher_pvalue(flips["mono"], npts, flips[b], npts)
                    entry["mcnemar_b"] = discord_b[b]
                    entry["mcnemar_c"] = discord_c[b]
                    entry["mcnemar_p_raw"] = pm
                    entry["fisher_p_raw"] = pf
                    p_entries.append((row_idx, b, "mcnemar", pm))
                    p_entries.append((row_idx, b, "fisher", pf))
                stats_by_basis[b] = entry

            rows.append({
                "system": sname,
                "K": K,
                "n_points": npts,
                "exact_feasible": exact_feasible_count,
                "exact_congruence_matches": exact_congruence_matches,
                "exact_congruence_mismatches": npts - exact_congruence_matches,
                "bases": stats_by_basis,
            })

    # Compute pooled totals per system + global pooled + Holm-Bonferroni across all (row, basis) tests
    mcnemar_entries = [e for e in p_entries if e[2] == "mcnemar"]
    fisher_entries = [e for e in p_entries if e[2] == "fisher"]
    mcnemar_adj = holm_bonferroni([e[3] for e in mcnemar_entries])
    fisher_adj = holm_bonferroni([e[3] for e in fisher_entries])
    for (ridx, b, _, _), pa in zip(mcnemar_entries, mcnemar_adj):
        rows[ridx]["bases"][b]["mcnemar_p_holm"] = pa
    for (ridx, b, _, _), pa in zip(fisher_entries, fisher_adj):
        rows[ridx]["bases"][b]["fisher_p_holm"] = pa

    # Matched well-conditioned interior controls (shifted +0.5*I on K=18,20 monomial ground state)
    controls = []
    for sys_cfg in systems:
        sname = sys_cfg["name"]
        m = yme.moments_anharmonic(sys_cfg["E_center"], sys_cfg["m2_center"], sys_cfg["mu"], sys_cfg["g"], 20)
        H = yme.build_hankel_full(m, 20)
        # Control: well-conditioned diagonal-shifted H + 1*I at K=10 (strictly PD, low kappa)
        m10 = yme.moments_anharmonic(sys_cfg["E_center"], sys_cfg["m2_center"], sys_cfg["mu"], sys_cfg["g"], 10)
        H10 = yme.build_hankel_full(m10, 10)
        for i in range(11):
            H10[i][i] += Fraction(1, 1)
        ev10, od10 = yme.split_even_odd(H10)
        ex10 = yme.exact_ldlt_strict_pd(ev10)[0] and yme.exact_ldlt_strict_pd(od10)[0]
        Af = np.array([[float(x) for x in r] for r in H10], dtype=np.float64)
        lk, lmin = cond_log10_fp64(Af)
        controls.append({
            "system": sname,
            "control": "shifted_H_plus_I_K10",
            "exact_pd": ex10,
            "fp64_pd": lmin > 0.0,
            "flipped": (lmin > 0.0) != ex10,
            "log10_kappa": round(lk, 3) if lk is not None else None,
        })

    # Pooled summary by system
    pooled = {}
    for sname in ("quartic_g1", "double_well_mu-5"):
        srows = [r for r in rows if r["system"] == sname]
        tot_n = sum(r["n_points"] for r in srows)
        tot_agree = sum(r["exact_congruence_matches"] for r in srows)
        b_tot = {}
        for b in bases:
            fsum = sum(r["bases"][b]["flips"] for r in srows)
            b_tot[b] = {"flips": fsum, "n": tot_n, "rate": round(fsum / tot_n, 6)}
            if b != "mono":
                bsum = sum(r["bases"][b]["mcnemar_b"] for r in srows)
                csum = sum(r["bases"][b]["mcnemar_c"] for r in srows)
                b_tot[b]["mcnemar_b"] = bsum
                b_tot[b]["mcnemar_c"] = csum
                b_tot[b]["mcnemar_p"] = exact_mcnemar_pvalue(bsum, csum)
                b_tot[b]["fisher_p"] = exact_fisher_pvalue(b_tot["mono"]["flips"], tot_n, fsum, tot_n)
        pooled[sname] = {
            "n_points": tot_n,
            "exact_congruence_matches": tot_agree,
            "exact_congruence_mismatches": tot_n - tot_agree,
            "bases": b_tot,
        }

    return {
        "scope": "empirical_fp64_audit_with_exact_q_ground_truth",
        "Ks": Ks,
        "bases": bases,
        "rows": rows,
        "pooled": pooled,
        "matched_controls": controls,
        "exact_verify_samples": exact_verify_samples,
    }


# ============================================================================
# Part 2: 1D Bareiss Bit-Width & Timing Benchmarks (Global vs Graded)
# ============================================================================

def run_1d_bareiss_benchmarks():
    configs = [
        ("quartic_g1", Fraction(1, 1), Fraction(1, 1), Fraction(139235164, 10**8), Fraction(30581365, 10**8), Fraction(1, 2), Fraction(5, 2)),
        ("double_well_mu-5", Fraction(-5, 1), Fraction(1, 1), Fraction(-341014276, 10**8), Fraction(202444913, 10**8), Fraction(1, 1), Fraction(4, 1)),
    ]
    Ks = [6, 8, 10, 12, 14, 16, 18, 20]
    bnames = ["mono", "herm_none", "herm_dyadic", "herm_isqrt", "cheb", "leg"]
    rows = []
    for sname, mu, g, E, m2, alpha, R in configs:
        for K in Ks:
            m = yme.moments_anharmonic(E, m2, mu, g, K)
            H = yme.build_hankel_full(m, K)
            C_map = {
                "mono": None,
                "herm_none": yme.hermite_basis(K, alpha, "none"),
                "herm_dyadic": yme.hermite_basis(K, alpha, "dyadic"),
                "herm_isqrt": yme.hermite_basis(K, alpha, "isqrt"),
                "cheb": yme.chebyshev_basis(K, R),
                "leg": yme.legendre_basis(K, R),
            }
            for b in bnames:
                M = H if C_map[b] is None else yme.mat_congruence_q(C_map[b], H)
                ev, od = yme.split_even_odd(M)
                t0 = time.perf_counter()
                ok_g, lbits, eb_g, pb_g = yme.exact_bareiss_pd(ev)
                ok_go, _, _, pb_go = yme.exact_bareiss_pd(od)
                dt_global_ms = (time.perf_counter() - t0) * 1000.0

                t1 = time.perf_counter()
                ok_d, dbits, eb_d, pb_d = yme.graded_diag_bareiss_pd(ev)
                ok_do, _, _, pb_do = yme.graded_diag_bareiss_pd(od)
                dt_graded_ms = (time.perf_counter() - t1) * 1000.0

                if not (ok_g and ok_go and ok_d and ok_do):
                    raise RuntimeError(f"Ground state failed exact Bareiss at {sname} K={K} {b}")
                Af = np.array([[float(x) for x in r] for r in M], dtype=np.float64)
                lk, _ = cond_log10_fp64(Af)
                rows.append({
                    "system": sname,
                    "K": K,
                    "basis": b,
                    "log10_kappa_fp64": round(lk, 3) if lk is not None else None,
                    "global_lcm_bits_even": lbits,
                    "global_entry_bits_even": eb_g,
                    "global_max_piv_bits_even": pb_g,
                    "global_max_piv_bits_odd": pb_go,
                    "graded_diag_bits_even": dbits,
                    "graded_entry_bits_even": eb_d,
                    "graded_max_piv_bits_even": pb_d,
                    "graded_max_piv_bits_odd": pb_do,
                    "piv_bit_ratio_graded_over_global": round(pb_d / max(1, pb_g), 4),
                    "py_global_ms": round(dt_global_ms, 3),
                    "py_graded_ms": round(dt_graded_ms, 3),
                })
    return {
        "scope": "exact_bit_widths_and_python_timing_reference",
        "ground_state_points": [
            {"system": s, "mu": yme.frac_to_str(mu), "g": yme.frac_to_str(g),
             "E": yme.frac_to_str(E), "m2": yme.frac_to_str(m2),
             "herm_alpha": yme.frac_to_str(a), "cheb_R": yme.frac_to_str(R)}
            for s, mu, g, E, m2, a, R in configs
        ],
        "rows": rows,
    }


# ============================================================================
# Part 3: Generic Interior-Point Barrier Newton + Exact Congruence Dual Repair
# ============================================================================

def phase1_barrier_newton(blocks_f, r, y_init):
    sblocks = []
    min_ev0 = 1e9
    for bn, nb, M0_f, Mk_f in blocks_f:
        M0 = M0_f + np.tensordot(y_init, Mk_f, axes=([0], [0]))
        d = np.sqrt(np.maximum(np.diag(M0), 1e-6))
        invd = 1.0 / d
        sM0 = M0_f * np.outer(invd, invd)
        sMk = Mk_f * np.outer(invd, invd)[None, :, :]
        sblocks.append((bn, nb, sM0, sMk))
        Mcur = sM0 + np.tensordot(y_init, sMk, axes=([0], [0]))
        ev = np.linalg.eigvalsh(0.5 * (Mcur + Mcur.T))
        min_ev0 = min(min_ev0, float(ev[0]))

    if min_ev0 > 1e-7:
        return y_init.copy(), min_ev0

    z = np.zeros(r + 1, dtype=np.float64)
    z[:r] = y_init
    z[r] = max(0.1, -min_ev0 + 0.1)
    ablocks = []
    for bn, nb, sM0, sMk in sblocks:
        aMk = np.zeros((r + 1, nb, nb), dtype=np.float64)
        aMk[:r] = sMk
        aMk[r] = np.eye(nb, dtype=np.float64)
        ablocks.append((bn, nb, sM0, aMk))

    c_p1 = np.zeros(r + 1, dtype=np.float64)
    c_p1[r] = 1.0
    mu = 0.5
    for _ in range(25):
        for _ in range(40):
            grad = c_p1.copy()
            Hess = np.zeros((r + 1, r + 1), dtype=np.float64)
            for _, nb, sM0, aMk in ablocks:
                M = sM0 + np.tensordot(z, aMk, axes=([0], [0]))
                L = np.linalg.cholesky(0.5 * (M + M.T))
                Minv = np.linalg.solve(L.T, np.linalg.solve(L, np.eye(nb)))
                MinvMk = np.einsum("ij,kjl->kil", Minv, aMk)
                for k in range(r + 1):
                    grad[k] -= mu * float(np.trace(MinvMk[k]))
                for k in range(r + 1):
                    for l in range(k, r + 1):
                        v = mu * float(np.sum(MinvMk[k] * MinvMk[l].T))
                        Hess[k, l] += v
                        if k != l:
                            Hess[l, k] += v
            hd = np.sqrt(np.maximum(np.diag(Hess), 1e-300))
            Hn = Hess / np.outer(hd, hd)
            dz = -np.linalg.solve(Hn + 1e-12 * np.eye(r + 1), grad / hd) / hd
            if float(-grad @ dz) < 1e-18:
                break
            alpha = 1.0
            f_cur = float(c_p1 @ z)
            for _, _, sM0, aMk in ablocks:
                M = sM0 + np.tensordot(z, aMk, axes=([0], [0]))
                L = np.linalg.cholesky(0.5 * (M + M.T))
                f_cur -= mu * 2.0 * float(np.sum(np.log(np.diag(L))))
            while alpha > 1e-12:
                zn = z + alpha * dz
                ok = True
                f_new = float(c_p1 @ zn)
                for _, _, sM0, aMk in ablocks:
                    M = sM0 + np.tensordot(zn, aMk, axes=([0], [0]))
                    try:
                        L = np.linalg.cholesky(0.5 * (M + M.T))
                    except np.linalg.LinAlgError:
                        ok = False
                        break
                    f_new -= mu * 2.0 * float(np.sum(np.log(np.diag(L))))
                if ok and f_new <= f_cur + 1e-4 * alpha * float(grad @ dz):
                    z = zn
                    break
                alpha *= 0.5
            if z[r] < -1e-6:
                return z[:r], -z[r]
        mu *= 0.25
        if z[r] < -1e-6:
            return z[:r], -z[r]
    return z[:r], -z[r]


def extract_exact_congruence_dual_cert(meta, r, H0_q, Hc_q, blocks_q, y_init, mu_target, c_bits=18, y_bits=54):
    """Find barrier-Newton optimum, round triangular congruences C_b ~ L_b^{-1},
    perform row-normalized column-pivoted QR sparse exact Q repair, and return
    a verified zero-float exact JSON-serializable certificate dictionary + diagnostics.
    """
    blocks_f = [
        (
            bn,
            nb,
            np.array([[float(x) for x in row] for row in M0], dtype=np.float64),
            np.array([[[float(x) for x in row] for row in Mk[k]] for k in range(r)], dtype=np.float64),
        )
        for bn, nb, M0, Mk in blocks_q
    ]
    c_obj = np.array([float(x) for x in Hc_q], dtype=np.float64)
    y, margin = phase1_barrier_newton(blocks_f, r, y_init)
    if margin <= 0.0:
        raise RuntimeError(f"Phase-I barrier Newton failed: margin={margin:.3e}")

    mu = 1.0
    while True:
        for _ in range(80):
            grad = c_obj.copy()
            Hess = np.zeros((r, r), dtype=np.float64)
            for _, nb, M0_f, Mk_f in blocks_f:
                M = M0_f + np.tensordot(y, Mk_f, axes=([0], [0]))
                L = np.linalg.cholesky(0.5 * (M + M.T))
                Minv = np.linalg.solve(L.T, np.linalg.solve(L, np.eye(nb)))
                MinvMk = np.einsum("ij,kjl->kil", Minv, Mk_f)
                for k in range(r):
                    grad[k] -= mu * float(np.trace(MinvMk[k]))
                for k in range(r):
                    for l in range(k, r):
                        v = mu * float(np.sum(MinvMk[k] * MinvMk[l].T))
                        Hess[k, l] += v
                        if k != l:
                            Hess[l, k] += v
            hd = np.sqrt(np.maximum(np.diag(Hess), 1e-300))
            Hn = Hess / np.outer(hd, hd)
            try:
                dyn = -np.linalg.solve(Hn + 1e-14 * np.eye(r), grad / hd)
            except np.linalg.LinAlgError:
                dyn = -np.linalg.solve(Hn + 1e-10 * np.eye(r), grad / hd)
            dy = dyn / hd
            if float(-grad @ dy) < 1e-26:
                break
            alpha = 1.0
            f_cur = float(c_obj @ y)
            for _, _, M0_f, Mk_f in blocks_f:
                M = M0_f + np.tensordot(y, Mk_f, axes=([0], [0]))
                L = np.linalg.cholesky(0.5 * (M + M.T))
                f_cur -= mu * 2.0 * float(np.sum(np.log(np.diag(L))))
            while alpha > 1e-12:
                yn = y + alpha * dy
                ok = True
                f_new = float(c_obj @ yn)
                for _, _, M0_f, Mk_f in blocks_f:
                    M = M0_f + np.tensordot(yn, Mk_f, axes=([0], [0]))
                    try:
                        L = np.linalg.cholesky(0.5 * (M + M.T))
                    except np.linalg.LinAlgError:
                        ok = False
                        break
                    f_new -= mu * 2.0 * float(np.sum(np.log(np.diag(L))))
                if ok and f_new <= f_cur + 1e-4 * alpha * float(grad @ dy):
                    y = yn
                    break
                alpha *= 0.5
        if mu <= mu_target * 1.001:
            break
        mu = max(mu_target, mu * 0.2)

    # Record monomial vs congruent conditioning diagnostics at y*
    C_q_list, tblocks_q, Yt_f_list = [], [], []
    block_cond_diag = []
    for bi, (bn, nb, M0_q, Mk_q) in enumerate(blocks_q):
        _, _, M0_f, Mk_f = blocks_f[bi]
        M = M0_f + np.tensordot(y, Mk_f, axes=([0], [0]))
        M = 0.5 * (M + M.T)
        lk_raw, lmin_raw = cond_log10_fp64(M)
        L = np.linalg.cholesky(M)
        Linv = np.linalg.solve(L, np.eye(nb))
        Cq = [[Fraction(0, 1)] * nb for _ in range(nb)]
        Cf = np.zeros((nb, nb), dtype=np.float64)
        for i in range(nb):
            rm = float(np.max(np.abs(Linv[i, :i + 1])))
            sh = int(math.floor(math.log2(rm))) - c_bits if rm > 0.0 else 0
            for j in range(i + 1):
                sc = int(round(Linv[i, j] * (2.0 ** (-sh))))
                if i == j and sc == 0:
                    sc = 1
                fr = Fraction(sc << sh, 1) if sh >= 0 else Fraction(sc, 1 << (-sh))
                Cq[i][j] = fr
                Cf[i, j] = float(fr)
        tM0_q = yme.mat_congruence_q(Cq, M0_q)
        tMk_q = [yme.mat_congruence_q(Cq, Mk_q[k]) for k in range(r)]
        tblocks_q.append((bn, nb, tM0_q, tMk_q))
        C_q_list.append(Cq)

        tM_f = Cf @ M @ Cf.T
        tM_f = 0.5 * (tM_f + tM_f.T)
        lk_cong, _ = cond_log10_fp64(tM_f)
        A_m = np.linalg.solve(Cf.T, Linv.T).T
        Yt_f = 0.5 * mu * (A_m.T @ A_m + (A_m.T @ A_m).T)
        lk_Y, _ = cond_log10_fp64(Yt_f)
        Yt_f_list.append(Yt_f)
        block_cond_diag.append({
            "block": bn,
            "size": nb,
            "raw_monomial_log10_kappa": round(lk_raw, 3) if lk_raw is not None else None,
            "congruent_M_log10_kappa": round(lk_cong, 4) if lk_cong is not None else None,
            "congruent_Y_log10_kappa": round(lk_Y, 4) if lk_Y is not None else None,
        })

    entries = [
        (bi, i, j, 1 if i == j else 2)
        for bi, (_, nb, _, _) in enumerate(tblocks_q)
        for i in range(nb)
        for j in range(i, nb)
    ]
    A_f = np.zeros((r, len(entries)), dtype=np.float64)
    for k in range(r):
        for idx, (bi, i, j, w) in enumerate(entries):
            A_f[k, idx] = float(tblocks_q[bi][3][k][i][j]) * w
    A_norm = A_f / np.maximum(np.linalg.norm(A_f, axis=1, keepdims=True), 1e-300)
    _, _, piv = scipy_qr(A_norm, pivoting=True)
    bidx = list(piv[:r])
    A_bq = [
        [tblocks_q[entries[idx][0]][3][k][entries[idx][1]][entries[idx][2]] * entries[idx][3] for idx in bidx]
        for k in range(r)
    ]
    Y0_q = [
        [
            [Fraction(int(round(float(Yt[i, j]) * (1 << y_bits))), 1 << y_bits) for j in range(Yt.shape[0])]
            for i in range(Yt.shape[0])
        ]
        for Yt in Yt_f_list
    ]
    for Yq in Y0_q:
        for i in range(len(Yq)):
            for j in range(i + 1, len(Yq)):
                Yq[j][i] = Yq[i][j]

    rho_q = [
        Hc_q[k] - sum(yme.mat_inner_q(Y0_q[bi], tblocks_q[bi][3][k]) for bi in range(len(tblocks_q)))
        for k in range(r)
    ]
    delta = exact_solve_linear_q(A_bq, rho_q)
    Y_ex = [[row[:] for row in Yq] for Yq in Y0_q]
    for mi, idx in enumerate(bidx):
        bi, i, j, _ = entries[idx]
        Y_ex[bi][i][j] += delta[mi]
        if i != j:
            Y_ex[bi][j][i] += delta[mi]

    E_lo = H0_q - sum(yme.mat_inner_q(Y_ex[bi], tblocks_q[bi][2]) for bi in range(len(tblocks_q)))
    cert = dict(meta)
    cert["r"] = r
    cert["E_lo"] = yme.frac_to_str(E_lo)
    cert["E_lo_dec12"] = yme.frac_to_dec_str(E_lo, 12)
    cert["blocks"] = [
        {
            "name": blocks_q[bi][0],
            "size": blocks_q[bi][1],
            "C_lower": pack_lower_tri(C_q_list[bi]),
            "Ytilde_upper": pack_sym_upper(Y_ex[bi]),
        }
        for bi in range(len(blocks_q))
    ]
    # Immediately self-verify zero-float!
    E_chk, min_piv, nblks = yme.verify_kms_dual_cert(cert)
    if E_chk != E_lo:
        raise RuntimeError("Self-verification mismatch")
    return cert, block_cond_diag, float(min_piv), nblks


# ============================================================================
# Part 4: Generate 1D Certified Brackets (quartic_g1 + double_well_mu-5)
# ============================================================================

def generate_1d_hermite_rr_cert(mu, g, parity, omega, D, bits=24):
    S, H = yme.build_1d_hermite_rr_matrices(mu, g, parity, omega, D)
    Sf = np.diag([float(x) for x in S])
    Hf = np.array([[float(x) for x in row] for row in H], dtype=np.float64)
    evals, evecs = eigh(Hf, Sf)
    v = evecs[:, 0]
    v = v / np.max(np.abs(v))
    vq = [Fraction(int(round(float(x) * (1 << bits))), 1 << bits) for x in v]
    n = D + 1
    num = sum(vq[i] * H[i][j] * vq[j] for i in range(n) for j in range(n))
    den = sum(vq[i] * S[i] * vq[i] for i in range(n))
    E_hi = num / den
    cert = {
        "mu": yme.frac_to_str(mu),
        "g": yme.frac_to_str(g),
        "parity": parity,
        "omega": yme.frac_to_str(omega),
        "D": D,
        "trial_vector": [yme.frac_to_str(x) for x in vq],
        "E_hi": yme.frac_to_str(E_hi),
        "E_hi_dec12": yme.frac_to_dec_str(E_hi, 12),
    }
    yme.verify_1d_hermite_rr_cert(cert)
    return cert, float(evals[0])


def generate_1d_brackets():
    # High-precision reference N=80 HO diagonalization
    def ref_1d_spectrum(mu_f, g_f, N=80):
        X = np.zeros((N, N))
        D = np.zeros((N, N))
        for n in range(N - 1):
            rt = math.sqrt((n + 1) / 2.0)
            X[n, n + 1] = X[n + 1, n] = rt
            D[n, n + 1] = rt
            D[n + 1, n] = -rt
        Hmat = -(D @ D) + mu_f * (X @ X) + g_f * (X @ X @ X @ X)
        evals, evecs = eigh(Hmat)
        return evals, evecs, X, D

    def gibbs_1d_init(mu_f, g_f, fmoms, beta=0.25):
        evals, evecs, X, D = ref_1d_spectrum(mu_f, g_f, N=70)
        ws = np.exp(-beta * (evals[:20] - evals[0]))
        ws /= np.sum(ws)
        Xp = [np.eye(70)]
        Dp = [np.eye(70)]
        for _ in range(20):
            Xp.append(Xp[-1] @ X)
            Dp.append(Dp[-1] @ D)
        y0 = np.zeros(len(fmoms), dtype=np.float64)
        for k, (a, c) in enumerate(fmoms):
            Op = Xp[a] @ Dp[c]
            y0[k] = sum(ws[s] * float(evecs[:, s] @ (Op @ evecs[:, s])) for s in range(20))
        return y0, evals

    # 1. quartic_g1
    r_q, fm_q, H0_q, Hc_q, blks_q = yme.build_1d_kms_exact(Fraction(1, 1), Fraction(1, 1), 5, 6)
    y0_q, ev_q = gibbs_1d_init(1.0, 1.0, fm_q, beta=0.25)
    q_dual, _, _, _ = extract_exact_congruence_dual_cert(
        {"dim": 1, "system": "quartic_g1", "mu": "1", "g": "1", "LM": 5, "LK": 6},
        r_q, H0_q, Hc_q, blks_q, y0_q, mu_target=1e-7, c_bits=20, y_bits=56,
    )
    q_rr, _ = generate_1d_hermite_rr_cert(Fraction(1, 1), Fraction(1, 1), 0, Fraction(2, 1), 14)

    # 2. double_well_mu-5 E0 & E1
    r_dw, fm_dw, H0_dw, Hc_dw, blks_dw = yme.build_1d_kms_exact(Fraction(-5, 1), Fraction(1, 1), 7, 7)
    y0_dw, ev_dw = gibbs_1d_init(-5.0, 1.0, fm_dw, beta=0.25)
    dw_dual, _, _, _ = extract_exact_congruence_dual_cert(
        {"dim": 1, "system": "double_well_mu-5", "mu": "-5", "g": "1", "LM": 7, "LK": 7},
        r_dw, H0_dw, Hc_dw, blks_dw, y0_dw, mu_target=1e-7, c_bits=20, y_bits=56,
    )
    dw_e0_rr, _ = generate_1d_hermite_rr_cert(Fraction(-5, 1), Fraction(1, 1), 0, Fraction(2, 1), 16)
    dw_e1_rr, _ = generate_1d_hermite_rr_cert(Fraction(-5, 1), Fraction(1, 1), 1, Fraction(2, 1), 16)

    # 3. Double-well K=22 exact two-island tunneling scan around E1
    # Scan E in [-3.2540, -3.2490] step 0.0002 (26 E-slices) along exact ridge m2 ~ 2.21888 + 1.22*(E + 3.25068)
    K_isl = 22
    C_he22 = yme.hermite_basis(K_isl, Fraction(1, 1), "dyadic")
    e1_feasible = []
    e1_slices = []
    for ei in range(-32540, -32488, 2):
        E = Fraction(ei, 10000)
        m2_r = 2.2188768 + 1.22 * (ei / 10000.0 + 3.2506754)
        hits = []
        for dm in range(-18, 19):
            m2 = Fraction(int(round(m2_r * 100000)) + dm * 20, 100000)
            m = yme.moments_anharmonic(E, m2, Fraction(-5, 1), Fraction(1, 1), K_isl)
            H = yme.build_hankel_full(m, K_isl)
            evH, odH = yme.split_even_odd(H)
            ok = yme.exact_ldlt_strict_pd(evH)[0] and yme.exact_ldlt_strict_pd(odH)[0]
            if ok:
                M_he = yme.mat_congruence_q(C_he22, H)
                evM, odM = yme.split_even_odd(M_he)
                if not (yme.exact_ldlt_strict_pd(evM)[0] and yme.exact_ldlt_strict_pd(odM)[0]):
                    raise RuntimeError("K=22 congruence mismatch")
                hits.append(m2)
        if hits:
            e1_feasible.append((E, hits[0]))
        e1_slices.append({"E": yme.frac_to_str(E), "n_hits": len(hits)})

    E1_isl_lo = min(e for e, _ in e1_feasible)
    E1_isl_hi = max(e for e, _ in e1_feasible)
    E0_lo = yme.str_to_frac(dw_dual["E_lo"])
    E0_hi = yme.str_to_frac(dw_e0_rr["E_hi"])
    E1_hi = yme.str_to_frac(dw_e1_rr["E_hi"])
    dE_lo = E1_isl_lo - E0_hi
    dE_hi = E1_hi - E0_lo

    # Also verify clean forbidden tunneling gap at K=20 (E in [-3.395, -3.265] step 0.01)
    gap_grid_witnesses = []
    for ei in range(-3395, -3260, 10):
        E = Fraction(ei, 1000)
        m2_r = 2.02445 + 1.22 * (ei / 1000.0 + 3.41014)
        m2 = Fraction(int(round(m2_r * 1000)), 1000)
        m = yme.moments_anharmonic(E, m2, Fraction(-5, 1), Fraction(1, 1), 20)
        H = yme.build_hankel_full(m, 20)
        evH, odH = yme.split_even_odd(H)
        ok = yme.exact_ldlt_strict_pd(evH)[0] and yme.exact_ldlt_strict_pd(odH)[0]
        if ok:
            raise RuntimeError(f"Unexpected survivor in K=20 tunneling gap at E={E}")
        gap_grid_witnesses.append({"E": yme.frac_to_str(E), "m2": yme.frac_to_str(m2), "K": 20, "exact_pd": False})

    return {
        "quartic_g1": {
            "E0_ref_N80": round(float(ev_q[0]), 12),
            "unconditional_kms_dual_cert": q_dual,
            "unconditional_hermite_rr_cert": q_rr,
            "bracket_width_dec12": yme.frac_to_dec_str(
                yme.str_to_frac(q_rr["E_hi"]) - yme.str_to_frac(q_dual["E_lo"]), 12
            ),
        },
        "double_well_mu-5": {
            "E0_ref_N80": round(float(ev_dw[0]), 12),
            "E1_ref_N80": round(float(ev_dw[1]), 12),
            "DeltaE_ref_N80": round(float(ev_dw[1] - ev_dw[0]), 12),
            "unconditional_E0_kms_dual_cert": dw_dual,
            "unconditional_E0_hermite_rr_cert": dw_e0_rr,
            "unconditional_E1_hermite_rr_cert": dw_e1_rr,
            "E0_bracket_width_dec12": yme.frac_to_dec_str(E0_hi - E0_lo, 12),
            "tunneling_K22_E1_island": {
                "scope": "exact_rational_grid_scan_on_D_4_ridge_with_unconditional_E0_and_E1_hi",
                "K": K_isl,
                "E1_island_lo": yme.frac_to_str(E1_isl_lo),
                "E1_island_lo_dec12": yme.frac_to_dec_str(E1_isl_lo, 12),
                "E1_island_hi": yme.frac_to_str(E1_isl_hi),
                "E1_island_hi_dec12": yme.frac_to_dec_str(E1_isl_hi, 12),
                "DeltaE_bracket_lo": yme.frac_to_str(dE_lo),
                "DeltaE_bracket_lo_dec12": yme.frac_to_dec_str(dE_lo, 12),
                "DeltaE_bracket_hi": yme.frac_to_str(dE_hi),
                "DeltaE_bracket_hi_dec12": yme.frac_to_dec_str(dE_hi, 12),
                "feasible_witnesses": [
                    {"E": yme.frac_to_str(e), "m2": yme.frac_to_str(m2)} for e, m2 in e1_feasible[:6]
                ],
                "gap_ridge_infeasible_witnesses": gap_grid_witnesses,
            },
        },
    }


# ============================================================================
# Part 5: 2D Yang-Mills Reference Spectrum, Exact Certs & FP64 Cliff Audit
# ============================================================================

def solve_2d_ym_variational_ref(m2_f, g_f, N_even=30, omega=1.7):
    """Independent high-precision 2D D4-symmetric harmonic-oscillator variational solver."""
    N = 2 * N_even
    X = np.zeros((N, N), dtype=np.float64)
    D = np.zeros((N, N), dtype=np.float64)
    s_x = 1.0 / math.sqrt(2.0 * omega)
    s_d = math.sqrt(omega / 2.0)
    for n in range(N - 1):
        rt = math.sqrt(n + 1)
        X[n, n + 1] = X[n + 1, n] = s_x * rt
        D[n, n + 1] = s_d * rt
        D[n + 1, n] = -s_d * rt
    X2 = X @ X
    P2 = -(D @ D)
    ev = np.arange(0, N, 2)
    X2e = X2[np.ix_(ev, ev)]
    P2e = P2[np.ix_(ev, ev)]
    A1 = P2e + m2_f * X2e
    pairs = [(i, j) for i in range(N_even) for j in range(i, N_even)]
    dim = len(pairs)
    Hmat = np.zeros((dim, dim), dtype=np.float64)
    for i1, (a1, b1) in enumerate(pairs):
        n1 = 1.0 if a1 == b1 else math.sqrt(0.5)
        t1 = [(a1, b1)] if a1 == b1 else [(a1, b1), (b1, a1)]
        for i2 in range(i1, dim):
            a2, b2 = pairs[i2]
            n2 = 1.0 if a2 == b2 else math.sqrt(0.5)
            t2 = [(a2, b2)] if a2 == b2 else [(a2, b2), (b2, a2)]
            val = 0.0
            for p1, q1 in t1:
                for p2, q2 in t2:
                    if q1 == q2:
                        val += A1[p1, p2]
                    if p1 == p2:
                        val += A1[q1, q2]
                    val += g_f * X2e[p1, p2] * X2e[q1, q2]
            Hmat[i1, i2] = Hmat[i2, i1] = val * n1 * n2
    evals, evecs = eigh(Hmat)
    # Build 2D ground-state coefficient matrix C0[i, j]
    C0 = np.zeros((N, N), dtype=np.float64)
    psi0 = evecs[:, 0]
    for idx, (i, j) in enumerate(pairs):
        if i == j:
            C0[2 * i, 2 * i] = psi0[idx]
        else:
            C0[2 * i, 2 * j] = C0[2 * j, 2 * i] = psi0[idx] * math.sqrt(0.5)
    Xp = [np.eye(N)]
    Dp = [np.eye(N)]
    for _ in range(36):
        Xp.append(Xp[-1] @ X)
        Dp.append(Dp[-1] @ D)

    def exp_val(a, b, c, d):
        OpX = Xp[a] @ Dp[c]
        OpY = Xp[b] @ Dp[d]
        return float(np.sum(C0 * (OpX @ C0 @ OpY.T)))

    m20 = exp_val(2, 0, 0, 0)
    m22 = exp_val(2, 2, 0, 0)
    p2x = -exp_val(0, 0, 2, 0)
    vir_lhs = 2.0 * (2.0 * p2x)
    vir_rhs = 2.0 * m2_f * (2.0 * m20) + 4.0 * g_f * m22
    e_vir = 2.0 * m2_f * (2.0 * m20) + 3.0 * g_f * m22
    return {
        "E0": float(evals[0]),
        "m20": m20,
        "m22": m22,
        "virial_residual": abs(vir_lhs - vir_rhs),
        "energy_virial_residual": abs(float(evals[0]) - e_vir),
        "exp_val": exp_val,
    }


def generate_2d_hermite_rr_cert(m2, g, omega, D_max, bits=22):
    S, H, pairs = yme.build_2d_hermite_rr_matrices(m2, g, omega, D_max)
    Sf = np.diag([float(x) for x in S])
    Hf = np.array([[float(x) for x in row] for row in H], dtype=np.float64)
    evals, evecs = eigh(Hf, Sf)
    v = evecs[:, 0]
    v = v / np.max(np.abs(v))
    vq = [Fraction(int(round(float(x) * (1 << bits))), 1 << bits) for x in v]
    dim = len(pairs)
    num = sum(vq[i] * H[i][j] * vq[j] for i in range(dim) for j in range(dim))
    den = sum(vq[i] * S[i] * vq[i] for i in range(dim))
    E_hi = num / den
    cert = {
        "m2": yme.frac_to_str(m2),
        "g": yme.frac_to_str(g),
        "omega": yme.frac_to_str(omega),
        "D_max": D_max,
        "dim": dim,
        "trial_vector": [yme.frac_to_str(x) for x in vq],
        "E_hi": yme.frac_to_str(E_hi),
        "E_hi_dec12": yme.frac_to_dec_str(E_hi, 12),
    }
    yme.verify_2d_hermite_rr_cert(cert)
    return cert, float(evals[0])


def generate_2d_ym_certs_and_audit():
    refs = {}
    certs = {}
    weyl_cond_audit = {}

    for label, m2_q, g_q, levels, rr_D in [
        ("massive_YM_m1_g1", Fraction(1, 1), Fraction(1, 1), [(3, 4, False, 1e-6), (4, 5, False, 1e-6)], 10),
        ("pure_YM_m0_g1", Fraction(0, 1), Fraction(1, 1), [(5, 5, True, 1e-6)], 12),
    ]:
        ref = solve_2d_ym_variational_ref(float(m2_q), float(g_q), N_even=30, omega=1.7)
        refs[label] = ref
        rr_cert, _ = generate_2d_hermite_rr_cert(m2_q, g_q, Fraction(3, 2), rr_D)

        dual_certs = []
        for LM, LK, do_facial, mu_t in levels:
            r, fm, H0, Hc, blks = yme.build_2d_kms_d4_exact(m2_q, g_q, LM, LK)
            dropped = []
            if do_facial:
                r, fm, Hc, blks, dropped = yme.exact_diagonal_facial_reduce(fm, Hc, blks)
            y_gs = np.array([ref["exp_val"](*m) for m in fm], dtype=np.float64)
            meta = {
                "dim": 2,
                "system": label,
                "m2": yme.frac_to_str(m2_q),
                "g": yme.frac_to_str(g_q),
                "LM": LM,
                "LK": LK,
                "facial_reduce": do_facial,
                "facial_dropped_rays": dropped,
            }
            dcert, bdiag, min_piv, nblks = extract_exact_congruence_dual_cert(
                meta, r, H0, Hc, blks, y_gs, mu_target=mu_t, c_bits=18, y_bits=54
            )
            dual_certs.append(dcert)
            weyl_cond_audit[f"{label}_LM{LM}_LK{LK}"] = bdiag

        best_dual = dual_certs[-1]
        E_lo = yme.str_to_frac(best_dual["E_lo"])
        E_hi = yme.str_to_frac(rr_cert["E_hi"])
        if not (float(E_lo) <= ref["E0"] <= float(E_hi)):
            raise RuntimeError(f"Containment failed for {label}: {float(E_lo)} <= {ref['E0']} <= {float(E_hi)}")

        certs[label] = {
            "hamiltonian": "p_x^2 + p_y^2 + x^2 + y^2 + x^2 y^2" if m2_q == 1 else "p_x^2 + p_y^2 + x^2 y^2",
            "m2": yme.frac_to_str(m2_q),
            "g": yme.frac_to_str(g_q),
            "reference_variational_N_even30": {
                "E0": round(ref["E0"], 12),
                "m20": round(ref["m20"], 12),
                "m22": round(ref["m22"], 12),
                "virial_residual": ref["virial_residual"],
                "energy_virial_residual": ref["energy_virial_residual"],
            },
            "unconditional_dual_certs": dual_certs,
            "unconditional_2d_hermite_rr_cert": rr_cert,
            "best_E_lo_dec12": yme.frac_to_dec_str(E_lo, 12),
            "best_E_hi_dec12": yme.frac_to_dec_str(E_hi, 12),
            "bracket_width_dec12": yme.frac_to_dec_str(E_hi - E_lo, 12),
            "reference_contained_strictly": True,
        }

    # Part 5B: 2D D4-Symmetric Position Moment Matrix binary64 Flip Audit
    # Across D in {4, 5, 6, 7} (dim = 9, 12, 16, 20), 60 exact rational near-boundary
    # moment matrices per (system, D) => 480 total 2D moment matrices!
    # Plus matched well-conditioned controls (H + I at D=4).
    pos_rows = []
    pos_verify_samples = []
    p_entries_2d = []
    bases_2d = ["mono", "herm_dyadic", "cheb"]

    for label, m2_q, g_q, h_scale, c_scale in [
        ("massive_YM_m1_g1", Fraction(1, 1), Fraction(1, 1), Fraction(3, 4), Fraction(5, 2)),
        ("pure_YM_m0_g1", Fraction(0, 1), Fraction(1, 1), Fraction(1, 1), Fraction(7, 2)),
    ]:
        ref = refs[label]
        # Precompute true ground-state rationalized position moments <x^{2a} y^{2b}> up to a+b <= 14
        # Wait: N_even=30 gives N=60, X^14 is well converged! Let's compute <x^{2a} y^{2b}> for a+b <= 14.
        # Keep denominator 2^18 for fast exact Q LDL^T (exact rational moments!).
        base_moms = {}
        for a in range(17):
            for b in range(a, 17 - a):
                val = ref["exp_val"](2 * a, 2 * b, 0, 0)
                base_moms[(a, b)] = Fraction(int(round(val * (1 << 18))), 1 << 18)

        for D in [4, 5, 6, 7, 8]:
            pairs, C_he = yme.build_2d_d4_position_congruence(D, "herm_dyadic", h_scale)
            _, C_ch = yme.build_2d_d4_position_congruence(D, "cheb", c_scale)
            n = len(pairs)

            # Build exact base moment matrix H0
            def build_pos_mat(mom_dict):
                H = [[Fraction(0, 1)] * n for _ in range(n)]
                for i, (a1, b1) in enumerate(pairs):
                    t1 = ((a1, b1),) if a1 == b1 else ((a1, b1), (b1, a1))
                    for j in range(i, n):
                        a2, b2 = pairs[j]
                        t2 = ((a2, b2),) if a2 == b2 else ((a2, b2), (b2, a2))
                        s = Fraction(0, 1)
                        for p1, q1 in t1:
                            for p2, q2 in t2:
                                u, v = p1 + p2, q1 + q2
                                key = (u, v) if u <= v else (v, u)
                                s += mom_dict[key]
                        H[i][j] = H[j][i] = s
                return H

            H0 = build_pos_mat(base_moms)
            # Measure exact min eigenvalue in well-conditioned Hermite basis to set calibrated boundary perturbations
            H0_he = yme.mat_congruence_q(C_he, H0)
            H0_he_f = np.array([[float(x) for x in r] for r in H0_he], dtype=np.float64)
            w_he, U_he = eigh(H0_he_f)
            # Construct a clean rational direction Delta_M = C_he^{-1} (u u^T) C_he^{-T} or simply perturb
            # the highest-degree pure-axis / diagonal moment OR small rational rank-1 shift on H0!
            # Wait: perturbing the underlying 2D moment table directly preserves exact 2D Hankel/moment structure!
            # Specifically, scale the top pure-axis moment (0, 2D) and/or add exact delta * I in Hermite basis
            # -> wait: shifting the true physical moment distribution by mixing a small deterministic
            # rational weight eps * (delta_x(r) delta_y(0) + delta_x(0) delta_y(r)) / 2 (with eps positive OR negative)
            # produces EXACT 2D D4 moment matrices crossing the PSD boundary cleanly!
            # Check: moment of 0.5*(delta_{(r,0)} + delta_{(0,r)}) for x^{2u} y^{2v}:
            #   if u==0 and v==0: 1; if u==0 and v>0: 0.5 * r^{2v}; if u>0 and v==0: 0.5 * r^{2u}; else 0!
            # Even better: also mix eps2 * delta_{(s,s)} (moment s^{2u+2v})!
            # Let's build 60 deterministic rational perturbations (eps_axis, eps_diag) spanning both PD and non-PD!
            flips = {b: 0 for b in bases_2d}
            false_pos = {b: 0 for b in bases_2d}
            false_neg = {b: 0 for b in bases_2d}
            disc_b = {b: 0 for b in bases_2d if b != "mono"}
            disc_c = {b: 0 for b in bases_2d if b != "mono"}
            kappas = {b: [] for b in bases_2d}
            ex_agree = 0
            ex_feas = 0
            npts = 60

            # Calibrate eps scale around exact boundary using 1D binary search on negative delta_diag weight
            r_pt = Fraction(2, 1) if m2_q == 1 else Fraction(5, 2)
            # Probe threshold eps_star where H0 + eps * M_atom crosses PD
            def make_perturbed_H(eps_q, s_q):
                md = dict(base_moms)
                for (u, v) in md:
                    if u == 0 and v == 0:
                        continue
                    atom = (s_q ** (2 * (u + v)))
                    md[(u, v)] = md[(u, v)] + eps_q * atom
                return build_pos_mat(md)

            # Find approximate critical negative eps where H0_he crosses 0 in Hermite basis
            # Compute M_atom in float Hermite basis
            md_atom = {(u, v): (Fraction(0, 1) if (u == 0 and v == 0) else (r_pt ** (2 * (u + v)))) for (u, v) in base_moms}
            Ma_he = yme.mat_congruence_q(C_he, build_pos_mat(md_atom))
            Ma_he_f = np.array([[float(x) for x in r] for r in Ma_he], dtype=np.float64)
            # Generalized eigenvalue of (H0_he_f, -Ma_he_f) or just scan eps_scale so ~50% are PD and ~50% non-PD!
            # Check sign of min eig of H0_he_f + eps * Ma_he_f for eps < 0
            lo_e, hi_e = -1.0, 0.0
            for _ in range(30):
                mid = 0.5 * (lo_e + hi_e)
                ev_m = float(np.linalg.eigvalsh(H0_he_f + mid * Ma_he_f)[0])
                if ev_m > 0.0:
                    hi_e = mid
                else:
                    lo_e = mid
            eps_crit = 0.5 * (lo_e + hi_e)
            # Make 60 exact rational perturbations spanning [2.0 * eps_crit, -0.5 * eps_crit] around eps_crit
            # (strictly half on each side of the exact boundary!)
            pow2_scale = max(16, int(math.ceil(-math.log2(max(abs(eps_crit), 1e-12)))) + 10)
            pow2_scale = min(pow2_scale, 36)
            denom_e = 1 << pow2_scale
            saved_flip = 0
            saved_ok = 0

            for idx_p in range(npts):
                # t in [-1.0, +1.5] around eps_crit (if eps_crit < 0, eps = eps_crit * (1 - t) -> positive margin for t > 0)
                frac_t = (2 * idx_p - (npts - 1)) / float(npts - 1)  # in [-1, 1]
                eps_f = eps_crit * (1.0 - 0.8 * frac_t)
                eps_q = Fraction(int(round(eps_f * denom_e)), denom_e)
                H = make_perturbed_H(eps_q, r_pt)
                M_he = yme.mat_congruence_q(C_he, H)
                M_ch = yme.mat_congruence_q(C_ch, H)

                ex_m = yme.exact_ldlt_strict_pd(H)[0]
                ex_h = yme.exact_ldlt_strict_pd(M_he)[0]
                ex_c = yme.exact_ldlt_strict_pd(M_ch)[0]
                if not (ex_m == ex_h == ex_c):
                    raise RuntimeError(f"2D exact congruence invariance violated at {label} D={D}")
                ex_agree += 1
                if ex_m:
                    ex_feas += 1

                fp_ok_map = {}
                for b, mat in (("mono", H), ("herm_dyadic", M_he), ("cheb", M_ch)):
                    Af = np.array([[float(x) for x in r] for r in mat], dtype=np.float64)
                    lk, lmin = cond_log10_fp64(Af)
                    fp_ok = lmin > 0.0
                    fp_ok_map[b] = fp_ok
                    if lk is not None and ex_m:
                        kappas[b].append(lk)
                    if fp_ok != ex_m:
                        flips[b] += 1
                        if fp_ok and not ex_m:
                            false_pos[b] += 1
                        else:
                            false_neg[b] += 1

                mflip = (fp_ok_map["mono"] != ex_m)
                for b in ("herm_dyadic", "cheb"):
                    bflip = (fp_ok_map[b] != ex_m)
                    if mflip and not bflip:
                        disc_b[b] += 1
                    elif (not mflip) and bflip:
                        disc_c[b] += 1

                # Save compact sample for independent Python & C11 exact replay (D <= 7 keeps JSON compact!)
                if (D <= 6 and not mflip and saved_ok < 1) or (D == 7 and ((mflip and saved_flip < 1) or (not mflip and saved_ok < 1))):
                    pos_verify_samples.append({
                        "system": label,
                        "D": D,
                        "size": n,
                        "herm_scale": yme.frac_to_str(h_scale),
                        "cheb_scale": yme.frac_to_str(c_scale),
                        "exact_pd": ex_m,
                        "mono_fp64_flipped": mflip,
                        "H_upper": pack_sym_upper(H),
                    })
                    if mflip:
                        saved_flip += 1
                    else:
                        saved_ok += 1

            ridx = len(pos_rows)
            bstats = {}
            for b in bases_2d:
                ent = {
                    "flips": flips[b],
                    "false_pos": false_pos[b],
                    "false_neg": false_neg[b],
                    "flip_rate": round(flips[b] / npts, 6),
                    "median_log10_kappa": round(float(np.median(kappas[b])), 3) if kappas[b] else None,
                    "max_log10_kappa": round(float(np.max(kappas[b])), 3) if kappas[b] else None,
                }
                if b != "mono":
                    pm = exact_mcnemar_pvalue(disc_b[b], disc_c[b])
                    pf = exact_fisher_pvalue(flips["mono"], npts, flips[b], npts)
                    ent["mcnemar_b"] = disc_b[b]
                    ent["mcnemar_c"] = disc_c[b]
                    ent["mcnemar_p_raw"] = pm
                    ent["fisher_p_raw"] = pf
                    p_entries_2d.append((ridx, b, "mcnemar", pm))
                    p_entries_2d.append((ridx, b, "fisher", pf))
                bstats[b] = ent

            pos_rows.append({
                "system": label,
                "D": D,
                "matrix_dim": n,
                "n_points": npts,
                "exact_feasible": ex_feas,
                "exact_congruence_matches": ex_agree,
                "exact_congruence_mismatches": npts - ex_agree,
                "bases": bstats,
            })

    mc2 = [e for e in p_entries_2d if e[2] == "mcnemar"]
    fi2 = [e for e in p_entries_2d if e[2] == "fisher"]
    for (ridx, b, _, _), pa in zip(mc2, holm_bonferroni([e[3] for e in mc2])):
        pos_rows[ridx]["bases"][b]["mcnemar_p_holm"] = pa
    for (ridx, b, _, _), pa in zip(fi2, holm_bonferroni([e[3] for e in fi2])):
        pos_rows[ridx]["bases"][b]["fisher_p_holm"] = pa

    # Matched well-conditioned 2D control: H0(D=4) + 1*I
    controls_2d = []
    for label, m2_q, g_q in (("massive_YM_m1_g1", Fraction(1, 1), Fraction(1, 1)), ("pure_YM_m0_g1", Fraction(0, 1), Fraction(1, 1))):
        ref = refs[label]
        pairs, _ = yme.build_2d_d4_position_congruence(4, "herm_dyadic", Fraction(1, 1))
        n = len(pairs)
        H = [[Fraction(0, 1)] * n for _ in range(n)]
        for i, (a1, b1) in enumerate(pairs):
            t1 = ((a1, b1),) if a1 == b1 else ((a1, b1), (b1, a1))
            for j in range(i, n):
                a2, b2 = pairs[j]
                t2 = ((a2, b2),) if a2 == b2 else ((a2, b2), (b2, a2))
                s = Fraction(0, 1)
                for p1, q1 in t1:
                    for p2, q2 in t2:
                        val = ref["exp_val"](2 * (p1 + p2), 2 * (q1 + q2), 0, 0)
                        s += Fraction(int(round(val * (1 << 16))), 1 << 16)
                if i == j:
                    s += Fraction(1, 1)
                H[i][j] = H[j][i] = s
        ex = yme.exact_ldlt_strict_pd(H)[0]
        Af = np.array([[float(x) for x in r] for r in H], dtype=np.float64)
        lk, lmin = cond_log10_fp64(Af)
        controls_2d.append({
            "system": label,
            "control": "shifted_H2D_plus_I_D4",
            "matrix_dim": n,
            "exact_pd": ex,
            "fp64_pd": lmin > 0.0,
            "flipped": (lmin > 0.0) != ex,
            "log10_kappa": round(lk, 3) if lk is not None else None,
        })

    # Pooled 2D summary
    pooled_2d = {}
    for label in ("massive_YM_m1_g1", "pure_YM_m0_g1"):
        srows = [r for r in pos_rows if r["system"] == label]
        tot_n = sum(r["n_points"] for r in srows)
        tot_ag = sum(r["exact_congruence_matches"] for r in srows)
        bt = {}
        for b in bases_2d:
            fs = sum(r["bases"][b]["flips"] for r in srows)
            bt[b] = {"flips": fs, "n": tot_n, "rate": round(fs / tot_n, 6)}
            if b != "mono":
                bs = sum(r["bases"][b]["mcnemar_b"] for r in srows)
                cs = sum(r["bases"][b]["mcnemar_c"] for r in srows)
                bt[b]["mcnemar_b"] = bs
                bt[b]["mcnemar_c"] = cs
                bt[b]["mcnemar_p"] = exact_mcnemar_pvalue(bs, cs)
                bt[b]["fisher_p"] = exact_fisher_pvalue(bt["mono"]["flips"], tot_n, fs, tot_n)
        pooled_2d[label] = {
            "n_points": tot_n,
            "exact_congruence_matches": tot_ag,
            "exact_congruence_mismatches": tot_n - tot_ag,
            "bases": bt,
        }

    audit_2d = {
        "scope": "empirical_fp64_audit_with_exact_q_ground_truth",
        "position_moment_audit": {
            "Ds": [4, 5, 6, 7, 8],
            "bases": bases_2d,
            "rows": pos_rows,
            "pooled": pooled_2d,
            "matched_controls": controls_2d,
            "exact_verify_samples": pos_verify_samples,
        },
        "weyl_kms_block_conditioning": weyl_cond_audit,
    }
    return certs, audit_2d


def generate_all(results_dir):
    results_dir = Path(results_dir)
    results_dir.mkdir(parents=True, exist_ok=True)
    t_all = time.perf_counter()

    print("[1/4] Running 1D orthogonal-polynomial cliff audit (K=6..20, 3200 frontier pts)...")
    t0 = time.perf_counter()
    audit_1d = run_1d_ortho_cliff_audit()
    (results_dir / "ortho_1d_cliff_audit.json").write_text(json.dumps(audit_1d, indent=2) + "\n", encoding="utf-8")
    print(f"      Done in {time.perf_counter() - t0:.2f}s")

    print("[2/4] Running 1D exact Bareiss bit-width & timing benchmarks (global vs graded)...")
    t0 = time.perf_counter()
    bareiss_1d = run_1d_bareiss_benchmarks()
    (results_dir / "bareiss_1d_benchmarks.json").write_text(json.dumps(bareiss_1d, indent=2) + "\n", encoding="utf-8")
    print(f"      Done in {time.perf_counter() - t0:.2f}s")

    print("[3/4] Generating exact 1D brackets (quartic_g1 + double_well_mu-5 E0/E1/DeltaE)...")
    t0 = time.perf_counter()
    brackets_1d = generate_1d_brackets()
    (results_dir / "brackets_1d_certs.json").write_text(json.dumps(brackets_1d, indent=2) + "\n", encoding="utf-8")
    print(f"      Done in {time.perf_counter() - t0:.2f}s")

    print("[4/4] Generating exact 2D Yang-Mills certs (massive + pure flat-valley) & 2D FP64 audit...")
    t0 = time.perf_counter()
    certs_2d, audit_2d = generate_2d_ym_certs_and_audit()
    (results_dir / "ym_2d_certs.json").write_text(json.dumps(certs_2d, indent=2) + "\n", encoding="utf-8")
    (results_dir / "ym_2d_fp64_audit.json").write_text(json.dumps(audit_2d, indent=2) + "\n", encoding="utf-8")
    print(f"      Done in {time.perf_counter() - t0:.2f}s")

    summary = {
        "study": "yangmills_orthogonal_bootstrap",
        "exact_1d_brackets": {
            "quartic_g1_E0": [
                brackets_1d["quartic_g1"]["unconditional_kms_dual_cert"]["E_lo_dec12"],
                brackets_1d["quartic_g1"]["unconditional_hermite_rr_cert"]["E_hi_dec12"],
            ],
            "quartic_g1_E0_ref": brackets_1d["quartic_g1"]["E0_ref_N80"],
            "double_well_mu-5_E0": [
                brackets_1d["double_well_mu-5"]["unconditional_E0_kms_dual_cert"]["E_lo_dec12"],
                brackets_1d["double_well_mu-5"]["unconditional_E0_hermite_rr_cert"]["E_hi_dec12"],
            ],
            "double_well_mu-5_E0_ref": brackets_1d["double_well_mu-5"]["E0_ref_N80"],
            "double_well_mu-5_E1_hi_unconditional": brackets_1d["double_well_mu-5"]["unconditional_E1_hermite_rr_cert"]["E_hi_dec12"],
            "double_well_mu-5_DeltaE_K22": [
                brackets_1d["double_well_mu-5"]["tunneling_K22_E1_island"]["DeltaE_bracket_lo_dec12"],
                brackets_1d["double_well_mu-5"]["tunneling_K22_E1_island"]["DeltaE_bracket_hi_dec12"],
            ],
            "double_well_mu-5_DeltaE_ref": brackets_1d["double_well_mu-5"]["DeltaE_ref_N80"],
        },
        "exact_2d_ym_brackets": {
            "massive_YM_m1_g1_E0": [
                certs_2d["massive_YM_m1_g1"]["best_E_lo_dec12"],
                certs_2d["massive_YM_m1_g1"]["best_E_hi_dec12"],
            ],
            "massive_YM_m1_g1_E0_ref": certs_2d["massive_YM_m1_g1"]["reference_variational_N_even30"]["E0"],
            "pure_YM_m0_g1_E0": [
                certs_2d["pure_YM_m0_g1"]["best_E_lo_dec12"],
                certs_2d["pure_YM_m0_g1"]["best_E_hi_dec12"],
            ],
            "pure_YM_m0_g1_E0_ref": certs_2d["pure_YM_m0_g1"]["reference_variational_N_even30"]["E0"],
        },
        "pooled_1d_cliff": audit_1d["pooled"],
        "pooled_2d_cliff": audit_2d["position_moment_audit"]["pooled"],
    }
    (results_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"ALL GENERATED in {time.perf_counter() - t_all:.2f}s")
    for p in sorted(results_dir.glob("*.json")):
        print(f"  {p.name:32s} {p.stat().st_size:8d} B")


if __name__ == "__main__":
    base = Path(__file__).resolve().parent.parent / "results"
    generate_all(base)
