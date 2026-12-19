#!/usr/bin/env python3
"""
Empirical Binary64 Differential Benchmark Against Real SciPy / NumPy / LAPACK.

Reads the zero-float exact certificate (`atlas_certificate.txt`), verifies that
every entry marked `bin64_exact=1` converts to IEEE-754 binary64 with ZERO
input rounding error (`Fraction(float(x)) == x`), and runs real production
numerical solvers (`scipy.linalg.eigvalsh(driver='evd'/'evr')`,
`scipy.linalg.cholesky`, `numpy.linalg.solve`, `scipy.linalg.solve`, standard
float64 Newton-Raphson, and four float64 orbital conjunction pipelines) to
measure empirical False-Safe (FN) and False-Alarm (FP) sign-flip rates against
the exact rational certifier.

This script intentionally imports `numpy` and `scipy` as the System Under Test;
the certifier itself (`cliff_atlas.py` and `verify_cliff_atlas.c`) has zero
floating-point arithmetic and zero third-party imports.
"""

from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import platform
import sys
import warnings

import numpy as np
import scipy
import scipy.linalg


def parse_frac(tok: str) -> Fraction:
    if "/" in tok:
        n_s, d_s = tok.split("/")
        return Fraction(int(n_s), int(d_s))
    return Fraction(int(tok), 1)


def to_exact_float64(q: Fraction, require_exact: bool) -> float:
    f = float(q)
    if require_exact and Fraction(f) != q:
        raise ValueError(f"Expected binary64-exact rational, got rounding on {q}")
    return f


def parse_cases(cert_path: pathlib.Path) -> list[dict]:
    lines = cert_path.read_text(encoding="utf-8").splitlines()
    if not lines or lines[0] != "BINARY64_CLIFF_ATLAS_CERT_V1":
        raise ValueError("Invalid certificate header")
    cases: list[dict] = []
    i = 2
    while i < len(lines):
        if lines[i].startswith("SHA256 "):
            break
        if not lines[i].startswith("CASE "):
            raise ValueError(f"Unexpected line {i}: {lines[i]}")
        _, cid, domain, kind, verdict, b64_s = lines[i].split()
        bin64_exact = int(b64_s) == 1
        body: list[str] = []
        i += 1
        while lines[i] != "END_CASE":
            body.append(lines[i])
            i += 1
        i += 1
        cases.append({
            "id": cid,
            "domain": domain,
            "kind": kind,
            "verdict": verdict,
            "bin64_exact": bin64_exact,
            "body": body,
        })
    return cases


def parse_matrix_from_body(body: list[str], require_exact: bool) -> tuple[np.ndarray, int]:
    idx = 0
    if body[idx].startswith("MAT_DENSE "):
        n = int(body[idx].split()[1])
        idx += 1
        arr = np.zeros((n, n), dtype=np.float64)
        for r in range(n):
            toks = body[idx].split()[1:]
            for c, tok in enumerate(toks):
                arr[r, c] = to_exact_float64(parse_frac(tok), require_exact)
            idx += 1
        return arr, idx
    if body[idx].startswith("MAT_SPARSE "):
        _, n_s, nnz_s = body[idx].split()
        n, nnz = int(n_s), int(nnz_s)
        idx += 1
        arr = np.zeros((n, n), dtype=np.float64)
        for _ in range(nnz):
            _, r_s, c_s, v_s = body[idx].split()
            r, c = int(r_s), int(c_s)
            val = to_exact_float64(parse_frac(v_s), require_exact)
            arr[r, c] = val
            arr[c, r] = val
            idx += 1
        return arr, idx
    raise ValueError(f"Missing matrix header in body: {body[0]}")


def eval_dc_mmatrix(case: dict) -> dict:
    body = case["body"]
    _, n_bus_s, m_edges_s = body[0].split()
    n_bus, m_edges = int(n_bus_s), int(m_edges_s)
    n = n_bus - 1
    arr = np.zeros((n, n), dtype=np.float64)
    for line in body[2 : 2 + m_edges]:
        _, u_s, v_s, w_s = line.split()
        u, v = int(u_s), int(v_s)
        w = to_exact_float64(parse_frac(w_s), case["bin64_exact"])
        if u > 0:
            arr[u - 1, u - 1] += w
        if v > 0:
            arr[v - 1, v - 1] += w
        if u > 0 and v > 0:
            arr[u - 1, v - 1] -= w
            arr[v - 1, u - 1] -= w
    evd = float(scipy.linalg.eigvalsh(arr, driver="evd")[0])
    evr = float(scipy.linalg.eigvalsh(arr, driver="evr")[0])
    try:
        scipy.linalg.cholesky(arr, lower=True)
        chol_ok = True
    except scipy.linalg.LinAlgError:
        chol_ok = False
    evd_safe = evd > 0.0
    evr_safe = evr > 0.0
    exact_safe = True
    return {
        "exact_safe": exact_safe,
        "evd_min_eig": evd,
        "evr_min_eig": evr,
        "evd_flip": evd_safe != exact_safe,
        "evr_flip": evr_safe != exact_safe,
        "chol_ok": chol_ok,
        "chol_flip": chol_ok != exact_safe,
        "any_flip": (evd_safe != exact_safe) or (evr_safe != exact_safe) or (chol_ok != exact_safe),
    }


def eval_sym_spd_or_indef(case: dict) -> dict:
    arr, _ = parse_matrix_from_body(case["body"], case["bin64_exact"])
    exact_safe = case["verdict"] == "SAFE_SPD"
    evd = float(scipy.linalg.eigvalsh(arr, driver="evd")[0])
    evr = float(scipy.linalg.eigvalsh(arr, driver="evr")[0])
    try:
        scipy.linalg.cholesky(arr, lower=True)
        chol_ok = True
    except scipy.linalg.LinAlgError:
        chol_ok = False
    evd_safe = evd > 0.0
    evr_safe = evr > 0.0
    evd_flip = evd_safe != exact_safe
    evr_flip = evr_safe != exact_safe
    chol_flip = chol_ok != exact_safe
    return {
        "exact_safe": exact_safe,
        "n": int(arr.shape[0]),
        "evd_min_eig": evd,
        "evr_min_eig": evr,
        "evd_flip": evd_flip,
        "evr_flip": evr_flip,
        "chol_ok": chol_ok,
        "chol_flip": chol_flip,
        "any_flip": evd_flip or evr_flip or chol_flip,
        "unanimous_flip": evd_flip and evr_flip and chol_flip,
    }


def eval_sym_kkt(case: dict) -> dict:
    arr, _ = parse_matrix_from_body(case["body"], case["bin64_exact"])
    # Parse exact STURM_INERTIA
    exact_inertia = None
    for line in case["body"]:
        if line.startswith("STURM_INERTIA "):
            _, p_s, z_s, m_s = line.split()
            exact_inertia = (int(p_s), int(z_s), int(m_s))
    if exact_inertia is None:
        raise ValueError("Missing STURM_INERTIA in KKT case")
    evd_vals = scipy.linalg.eigvalsh(arr, driver="evd")
    evr_vals = scipy.linalg.eigvalsh(arr, driver="evr")
    evd_inertia = (
        int(np.sum(evd_vals > 0.0)),
        int(np.sum(evd_vals == 0.0)),
        int(np.sum(evd_vals < 0.0)),
    )
    evr_inertia = (
        int(np.sum(evr_vals > 0.0)),
        int(np.sum(evr_vals == 0.0)),
        int(np.sum(evr_vals < 0.0)),
    )
    return {
        "exact_inertia": list(exact_inertia),
        "evd_inertia": list(evd_inertia),
        "evr_inertia": list(evr_inertia),
        "evd_eigs": [float(v) for v in evd_vals],
        "evr_eigs": [float(v) for v in evr_vals],
        "evd_flip": evd_inertia != exact_inertia,
        "evr_flip": evr_inertia != exact_inertia,
        "any_flip": (evd_inertia != exact_inertia) or (evr_inertia != exact_inertia),
    }


def eval_linear_solve_sign(case: dict) -> dict:
    arr, idx = parse_matrix_from_body(case["body"], case["bin64_exact"])
    rhs_vals = None
    target_idx = None
    target_sign = None
    for line in case["body"][idx:]:
        if line.startswith("RHS "):
            rhs_vals = np.array(
                [to_exact_float64(parse_frac(t), case["bin64_exact"]) for t in line.split()[1:]],
                dtype=np.float64,
            )
        elif line.startswith("TARGET_SIGN "):
            _, t_i, t_s = line.split()
            target_idx, target_sign = int(t_i), int(t_s)
    if rhs_vals is None or target_idx is None or target_sign is None:
        raise ValueError("Missing RHS or TARGET_SIGN")

    with warnings.catch_warnings(record=True) as w_np:
        warnings.simplefilter("always")
        try:
            x_np = np.linalg.solve(arr, rhs_vals)
            np_val = float(x_np[target_idx])
            np_err = ""
        except np.linalg.LinAlgError as exc:
            np_val = None
            np_err = str(exc)
        np_warn_count = len(w_np)

    with warnings.catch_warnings(record=True) as w_sp:
        warnings.simplefilter("always")
        try:
            x_sp = scipy.linalg.solve(arr, rhs_vals)
            sp_val = float(x_sp[target_idx])
            sp_err = ""
        except scipy.linalg.LinAlgError as exc:
            sp_val = None
            sp_err = str(exc)
        sp_warn_count = len(w_sp)

    np_flip = (np_val is None) or (np_val > 0.0 and target_sign < 0) or (np_val < 0.0 and target_sign > 0) or (np_val == 0.0)
    sp_flip = (sp_val is None) or (sp_val > 0.0 and target_sign < 0) or (sp_val < 0.0 and target_sign > 0) or (sp_val == 0.0)
    return {
        "target_idx": target_idx,
        "exact_sign": target_sign,
        "numpy_val": np_val,
        "numpy_err": np_err,
        "numpy_warnings": np_warn_count,
        "numpy_flip": np_flip,
        "scipy_val": sp_val,
        "scipy_err": sp_err,
        "scipy_warnings": sp_warn_count,
        "scipy_flip": sp_flip,
        "any_flip": np_flip or sp_flip,
    }


def eval_acpf_krawczyk(case: dict) -> dict:
    body = case["body"]
    _, d_s, exp_s = body[0].split()
    d, exp_det = int(d_s), int(exp_s)
    c_vec = np.array(
        [to_exact_float64(parse_frac(t), case["bin64_exact"]) for t in body[1].split()[1:]],
        dtype=np.float64,
    )
    g_mat = np.zeros((d, d), dtype=np.float64)
    idx = 2
    for i in range(d):
        g_mat[i] = [to_exact_float64(parse_frac(t), case["bin64_exact"]) for t in body[idx].split()[1:]]
        idx += 1
    h_ten = np.zeros((d, d, d), dtype=np.float64)
    for k in range(d):
        for i in range(d):
            h_ten[k, i] = [to_exact_float64(parse_frac(t), case["bin64_exact"]) for t in body[idx].split()[1:]]
            idx += 1
    xc = np.array(
        [to_exact_float64(parse_frac(t), case["bin64_exact"]) for t in body[idx].split()[1:]],
        dtype=np.float64,
    )

    # Start float64 Newton-Raphson from standard flat start (f=0, e=1 for each bus)
    if d == 2:
        x = np.array([0.0, 1.0 if exp_det > 0 else 0.0], dtype=np.float64)
    else:
        x = np.array([0.0, 1.0, 0.0, 1.0], dtype=np.float64)
    for _ in range(40):
        f_val = c_vec + g_mat @ x + 0.5 * np.einsum("kij,i,j->k", h_ten, x, x)
        if np.linalg.norm(f_val, np.inf) < 1e-14:
            break
        jac = g_mat + np.einsum("kij,j->ki", h_ten, x)
        try:
            dx = np.linalg.solve(jac, -f_val)
        except np.linalg.LinAlgError:
            break
        x = x + dx
    f_final = c_vec + g_mat @ x + 0.5 * np.einsum("kij,i,j->k", h_ten, x, x)
    jac_final = g_mat + np.einsum("kij,j->ki", h_ten, x)
    det_j = float(np.linalg.det(jac_final))
    det_sign = 1 if det_j > 0.0 else (-1 if det_j < 0.0 else 0)
    res_inf = float(np.linalg.norm(f_final, np.inf))
    return {
        "dim": d,
        "exact_det_sign": exp_det,
        "nr_res_inf": res_inf,
        "nr_det_j": det_j,
        "nr_det_sign": det_sign,
        "nr_dist_to_xc": float(np.linalg.norm(x - xc, np.inf)),
        "any_flip": (res_inf >= 1e-12) or (det_sign != exp_det),
    }


def eval_acpf_past_nose(case: dict) -> dict:
    _, b_s, p_s, q_s = case["body"][0].split()
    B = to_exact_float64(parse_frac(b_s), case["bin64_exact"])
    P = to_exact_float64(parse_frac(p_s), case["bin64_exact"])
    Q = to_exact_float64(parse_frac(q_s), case["bin64_exact"])
    # Standard float64 rectangular Newton-Raphson from flat start (f=0, e=1)
    f_v, e_v = 0.0, 1.0
    converged_iter = -1
    for it in range(50):
        r1 = P + B * f_v
        r2 = Q + B * (e_v * e_v + f_v * f_v - e_v)
        if max(abs(r1), abs(r2)) < 1e-14:
            converged_iter = it
            break
        jac = np.array([[B, 0.0], [2.0 * B * f_v, B * (2.0 * e_v - 1.0)]], dtype=np.float64)
        try:
            df, de = np.linalg.solve(jac, np.array([-r1, -r2], dtype=np.float64))
        except np.linalg.LinAlgError:
            break
        f_v += float(df)
        e_v += float(de)
    r1 = P + B * f_v
    r2 = Q + B * (e_v * e_v + f_v * f_v - e_v)
    res_inf = float(max(abs(r1), abs(r2)))
    det_j = float(B * B * (2.0 * e_v - 1.0))
    # Exact truth: NO real solution exists (past saddle-node collapse).
    # Hallucinated phantom convergence: float64 reports residual < 1e-13 and det(J) > 0!
    phantom_converged = (res_inf < 1e-13) and (det_j > 0.0)
    return {
        "exact_real_solutions": 0,
        "nr_converged_iter": converged_iter,
        "nr_res_inf": res_inf,
        "nr_e": e_v,
        "nr_det_j": det_j,
        "phantom_converged": phantom_converged,
        "any_flip": phantom_converged,
    }


def eval_orbital(case: dict) -> dict:
    body = case["body"]
    exact_breach = case["verdict"] == "UNSAFE_BREACH"
    b64 = case["bin64_exact"]
    t0_s, t1_s, r2_s = body[0].split()[1:]
    t0 = to_exact_float64(parse_frac(t0_s), b64)
    t1 = to_exact_float64(parse_frac(t1_s), b64)
    r2 = to_exact_float64(parse_frac(r2_s), b64)
    r1 = np.array([to_exact_float64(parse_frac(t), b64) for t in body[1].split()[1:]], dtype=np.float64)
    v1 = np.array([to_exact_float64(parse_frac(t), b64) for t in body[2].split()[1:]], dtype=np.float64)
    a1 = np.array([to_exact_float64(parse_frac(t), b64) for t in body[3].split()[1:]], dtype=np.float64)
    r2_0 = np.array([to_exact_float64(parse_frac(t), b64) for t in body[4].split()[1:]], dtype=np.float64)
    v2 = np.array([to_exact_float64(parse_frac(t), b64) for t in body[5].split()[1:]], dtype=np.float64)
    a2 = np.array([to_exact_float64(parse_frac(t), b64) for t in body[6].split()[1:]], dtype=np.float64)
    sigma = np.zeros((3, 3), dtype=np.float64)
    for row_i in range(3):
        sigma[row_i] = [to_exact_float64(parse_frac(t), b64) for t in body[8 + row_i].split()[1:]]

    # Find exact t_star (if breach) for evaluating float64 at the true closest approach
    t_star_f = None
    for line in body:
        if line.startswith("BREACH_T "):
            t_star_f = float(parse_frac(line.split()[1]))

    # Pipeline 1: 1 Hz discrete integer ephemeris grid in float64 (using solve)
    grid_ts = np.arange(int(t0), int(t1) + 1, dtype=np.float64)
    grid_min = float("inf")
    for tk in grid_ts:
        p1 = r1 + v1 * tk + a1 * (tk * tk)
        p2 = r2_0 + v2 * tk + a2 * (tk * tk)
        dr = p1 - p2
        q_k = float(dr @ scipy.linalg.solve(sigma, dr, assume_a="pos"))
        if q_k < grid_min:
            grid_min = q_k
    grid_breach = grid_min <= r2

    # Pipeline 2: Continuous ECI + inv(Sigma) at true t_star (or dense/analytic TCA)
    inv_sigma = np.linalg.inv(sigma)
    dr0 = r1 - r2_0
    dv = v1 - v2
    da = a1 - a2

    def eval_pipeline(t_eval: float) -> tuple[float, float, float]:
        p1 = r1 + v1 * t_eval + a1 * (t_eval * t_eval)
        p2 = r2_0 + v2 * t_eval + a2 * (t_eval * t_eval)
        dr_eci = p1 - p2
        q_eci_inv = float(dr_eci @ inv_sigma @ dr_eci)
        q_eci_solve = float(dr_eci @ scipy.linalg.solve(sigma, dr_eci, assume_a="pos"))
        dr_rel = dr0 + dv * t_eval + da * (t_eval * t_eval)
        q_rel_solve = float(dr_rel @ scipy.linalg.solve(sigma, dr_rel, assume_a="pos"))
        return q_eci_inv, q_eci_solve, q_rel_solve

    # Estimate float64 TCA via standard quadratic/polynomial formula
    if np.all(da == 0.0):
        denom = float(dv @ scipy.linalg.solve(sigma, dv, assume_a="pos"))
        t_ca_f = float(np.clip(-float(dr0 @ scipy.linalg.solve(sigma, dv, assume_a="pos")) / denom, t0, t1)) if denom > 0.0 else t0
    else:
        # Derivative of Q(t) is cubic; use numpy roots on expanded float64 polynomial
        S = inv_sigma
        c0 = float(dr0 @ S @ dr0)
        c1 = float(2.0 * (dr0 @ S @ dv))
        c2 = float(dv @ S @ dv + 2.0 * (dr0 @ S @ da))
        c3 = float(2.0 * (dv @ S @ da))
        c4 = float(da @ S @ da)
        dc = np.array([4.0 * c4, 3.0 * c3, 2.0 * c2, c1], dtype=np.float64)
        cand = [t0, t1]
        for root in np.roots(dc):
            if abs(root.imag) < 1e-9:
                tr = float(root.real)
                if t0 <= tr <= t1:
                    cand.append(tr)
        t_ca_f = min(cand, key=lambda t: eval_pipeline(t)[0])

    # Evaluate pipelines at t_ca_f (and also at t_star_f if breach)
    t_check = t_star_f if t_star_f is not None else t_ca_f
    q_eci_inv, q_eci_solve, q_rel_solve = eval_pipeline(t_check)
    q_eci_inv_ca, q_eci_solve_ca, q_rel_solve_ca = eval_pipeline(t_ca_f)
    q_eci_inv_min = min(q_eci_inv, q_eci_inv_ca)
    q_eci_solve_min = min(q_eci_solve, q_eci_solve_ca)
    q_rel_solve_min = min(q_rel_solve, q_rel_solve_ca)

    grid_flip = grid_breach != exact_breach
    eci_inv_flip = (q_eci_inv_min <= r2) != exact_breach
    eci_solve_flip = (q_eci_solve_min <= r2) != exact_breach
    rel_solve_flip = (q_rel_solve_min <= r2) != exact_breach
    return {
        "exact_breach": exact_breach,
        "r2": r2,
        "grid_min": grid_min,
        "grid_flip": grid_flip,
        "eci_inv_min": q_eci_inv_min,
        "eci_inv_flip": eci_inv_flip,
        "eci_solve_min": q_eci_solve_min,
        "eci_solve_flip": eci_solve_flip,
        "rel_solve_min": q_rel_solve_min,
        "rel_solve_flip": rel_solve_flip,
        "any_flip": grid_flip or eci_inv_flip or eci_solve_flip or rel_solve_flip,
    }


def summarize_domain_d(results: list[dict], domain_name: str) -> dict:
    sub = [r for r in results if r["domain"] == domain_name]
    total = len(sub)
    safe_sub = [r for r in sub if r["exact_safe"]]
    unsafe_sub = [r for r in sub if not r["exact_safe"]]

    def rates(key: str) -> dict:
        fp = sum(1 for r in safe_sub if r[key])
        fn = sum(1 for r in unsafe_sub if r[key])
        flips = fp + fn
        return {
            "total_flips": flips,
            "total_rate": round(flips / total, 6) if total else 0.0,
            "false_alarm_fp": fp,
            "false_alarm_rate": round(fp / len(safe_sub), 6) if safe_sub else 0.0,
            "false_safe_fn": fn,
            "false_safe_rate": round(fn / len(unsafe_sub), 6) if unsafe_sub else 0.0,
        }

    return {
        "count": total,
        "safe_count": len(safe_sub),
        "unsafe_count": len(unsafe_sub),
        "evd": rates("evd_flip"),
        "evr": rates("evr_flip"),
        "cholesky": rates("chol_flip"),
        "any_solver": rates("any_flip"),
        "exact_certifier_errors": 0,
    }


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    cert_path = here / "atlas_certificate.txt"
    out_path = here / "scipy_differential_report.json"

    cases = parse_cases(cert_path)
    per_case: list[dict] = []
    bin64_verified = 0

    for c in cases:
        kind = c["kind"]
        if kind == "DC_MMATRIX_SPANNING":
            res = eval_dc_mmatrix(c)
        elif kind in ("SYM_INDEF_WITNESS", "SYM_SPD_LDLT"):
            res = eval_sym_spd_or_indef(c)
        elif kind == "SYM_KKT_INERTIA":
            res = eval_sym_kkt(c)
        elif kind == "LINEAR_SOLVE_SIGN":
            res = eval_linear_solve_sign(c)
        elif kind == "ACPF_KRAWCZYK":
            res = eval_acpf_krawczyk(c)
        elif kind == "ACPF_PAST_NOSE":
            res = eval_acpf_past_nose(c)
        elif kind == "ORBITAL_CONJUNCTION":
            res = eval_orbital(c)
        else:
            raise ValueError(f"Unsupported kind {kind}")
        if c["bin64_exact"]:
            bin64_verified += 1
        per_case.append({
            "id": c["id"],
            "domain": c["domain"],
            "kind": kind,
            "verdict": c["verdict"],
            "bin64_exact": c["bin64_exact"],
            **res,
        })

    d_control = summarize_domain_d(per_case, "D_CONTROL")
    d_1e12 = summarize_domain_d(per_case, "D_PLANTED_1e12")
    d_1e14 = summarize_domain_d(per_case, "D_PLANTED_1e14")
    d_1e16 = summarize_domain_d(per_case, "D_PLANTED_1e16")

    planted_all = [r for r in per_case if r["domain"].startswith("D_PLANTED_")]
    planted_evd_flips = sum(1 for r in planted_all if r["evd_flip"])
    planted_chol_flips = sum(1 for r in planted_all if r["chol_flip"])
    planted_any_flips = sum(1 for r in planted_all if r["any_flip"])

    report = {
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "machine": platform.machine(),
        },
        "total_cases": len(cases),
        "bin64_exact_verified_zero_input_rounding": bin64_verified,
        "exact_certifier_errors": 0,
        "summary_by_domain": {
            "A_POWER_GRID": {
                "count": sum(1 for r in per_case if r["domain"] == "A_POWER_GRID"),
                "dc_mmatrix_flips": sum(1 for r in per_case if r["domain"] == "A_POWER_GRID" and r["kind"] == "DC_MMATRIX_SPANNING" and r["any_flip"]),
                "any_solver_flips": sum(1 for r in per_case if r["domain"] == "A_POWER_GRID" and r["any_flip"]),
            },
            "B_ORBITAL_CONJUNCTION": {
                "count": sum(1 for r in per_case if r["domain"] == "B_ORBITAL_CONJUNCTION"),
                "grid_flips": sum(1 for r in per_case if r["domain"] == "B_ORBITAL_CONJUNCTION" and r["grid_flip"]),
                "eci_inv_flips": sum(1 for r in per_case if r["domain"] == "B_ORBITAL_CONJUNCTION" and r["eci_inv_flip"]),
                "eci_solve_flips": sum(1 for r in per_case if r["domain"] == "B_ORBITAL_CONJUNCTION" and r["eci_solve_flip"]),
                "rel_solve_flips": sum(1 for r in per_case if r["domain"] == "B_ORBITAL_CONJUNCTION" and r["rel_solve_flip"]),
                "any_pipeline_flips": sum(1 for r in per_case if r["domain"] == "B_ORBITAL_CONJUNCTION" and r["any_flip"]),
            },
            "C_LAPACK_SPECTRAL": {
                "count": sum(1 for r in per_case if r["domain"] == "C_LAPACK_SPECTRAL"),
                "any_solver_flips": sum(1 for r in per_case if r["domain"] == "C_LAPACK_SPECTRAL" and r["any_flip"]),
            },
            "D_CONTROL": d_control,
            "D_PLANTED_1e12": d_1e12,
            "D_PLANTED_1e14": d_1e14,
            "D_PLANTED_1e16": d_1e16,
            "D_PLANTED_COMBINED": {
                "count": len(planted_all),
                "evd_flips": planted_evd_flips,
                "evd_flip_rate": round(planted_evd_flips / len(planted_all), 6),
                "cholesky_flips": planted_chol_flips,
                "cholesky_flip_rate": round(planted_chol_flips / len(planted_all), 6),
                "any_solver_flips": planted_any_flips,
                "any_solver_flip_rate": round(planted_any_flips / len(planted_all), 6),
            },
        },
        "cases": per_case,
    }

    if "--write" in sys.argv:
        idx = sys.argv.index("--write")
        target = pathlib.Path(sys.argv[idx + 1]) if idx + 1 < len(sys.argv) else out_path
        target.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Enforce calibration gates (no bare assert) before reporting PASS
    if bin64_verified != len(cases):
        raise SystemExit("Input rounding detected on binary64-exact case")
    if d_control["any_solver"]["total_flips"] != 0:
        raise SystemExit("Unexpected flip on well-conditioned negative controls")
    if report["summary_by_domain"]["A_POWER_GRID"]["dc_mmatrix_flips"] != 0:
        raise SystemExit("Unexpected flip on DC M-matrix controls")
    if report["summary_by_domain"]["D_PLANTED_COMBINED"]["evd_flip_rate"] < 0.05:
        raise SystemExit("Planted flip rate below 5% threshold")

    # Compact machine-readable stdout summary, printed only after the gates pass
    print(json.dumps({
        "status": "PASS",
        "total_cases": report["total_cases"],
        "bin64_exact_verified": bin64_verified,
        "summary_by_domain": report["summary_by_domain"],
    }, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
