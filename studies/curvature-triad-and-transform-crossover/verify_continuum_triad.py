#!/usr/bin/env python3
"""Deterministic CPU-only verifier for studies/curvature-triad-and-transform-crossover.

Strictly separates:
  1. exact_q_witnesses (100% zero-float pure-Z/Q witnesses from exact_triad_witnesses.py).
  2. live_stdlib_crossover_checks (deterministic pure-stdlib floating-point simulations of
     dense rank-1 ActGram-EF + Had.16.3 vs localized burst 2-regime Haar vs DCT-II).
  3. checks (named booleans derived from 1 and 2; overall_passed is all(checks), never a literal).

Figures from external datasets or models (olfactory spaces, Juno, Planck, GW150914, CHIME, NDBC,
transformer SQNR tables, and so on) are NOT computed here, so they are not in the receipt and no check
depends on them. STUDY_REPORT.md section 4 lists them as not reproduced.

Exit codes: 0 on PASS/WROTE/JSON, 2 on invalid input, tampered receipt, or CLI error.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import exact_triad_witnesses as etw  # noqa: E402


SCHEMA_VERSION = "continuum.curvature-triad-and-transform-crossover.v1"
DEFAULT_RECEIPT_PATH = SCRIPT_DIR / "continuum_triad_receipt.json"


def _quantize_bits(vec: list[float], bits: int) -> tuple[list[float], int]:
    level = (1 << (bits - 1)) - 1
    max_abs = max(abs(v) for v in vec)
    if max_abs <= 1e-12:
        return [0.0] * len(vec), 0
    scale = max_abs / float(level)
    out: list[float] = []
    oob = 0
    for v in vec:
        q = round(v / scale)
        if q < -level or q > level:
            oob += 1
            q = max(-level, min(level, q))
        out.append(float(q) * scale)
    return out, oob


def _sqnr_db(sig: list[float], err: list[float]) -> float:
    p_sig = sum(x * x for x in sig)
    p_err = sum(e * e for e in err)
    if p_err <= 1e-30:
        return 120.0
    return 10.0 * math.log10(p_sig / p_err)


def _cholesky_lower(mat: list[list[float]]) -> list[list[float]]:
    n = len(mat)
    low = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            acc = mat[i][j] - sum(low[i][k] * low[j][k] for k in range(j))
            if i == j:
                etw.require_ok(acc > 1e-12, "CHOL_NOT_SPD", f"non-SPD pivot at {i}")
                low[i][j] = math.sqrt(acc)
            else:
                low[i][j] = acc / low[j][j]
    return low


def _invert_lower(mat: list[list[float]]) -> list[list[float]]:
    n = len(mat)
    inv = [[0.0] * n for _ in range(n)]
    for j in range(n):
        inv[j][j] = 1.0 / mat[j][j]
        for i in range(j + 1, n):
            inv[i][j] = -sum(mat[i][k] * inv[k][j] for k in range(j, i)) / mat[i][i]
    return inv


def run_live_crossover_simulations() -> dict[str, Any]:
    """Compute live pure-stdlib dense-slab ActGram-EF + Had.16.3 vs localized/continuous crossovers.

    Returns float64 figures only; pass/fail is decided by evaluate_checks().
    """
    # A. Dense correlated neural slab + rank-1 sink (8 groups of 16 = 128 cols)
    n = 128
    n_grp = 8
    v_dir = [1.0 / math.sqrt(float(n)) for _ in range(n)]
    h_mat = [[(64.0 * v_dir[i] * v_dir[j]) + (0.04 if i == j else 0.0) for j in range(n)] for i in range(n)]
    rev_h = [[h_mat[n - 1 - i][n - 1 - j] for j in range(n)] for i in range(n)]
    c_inv = _invert_lower(_cholesky_lower(rev_h))
    l_chol = [[c_inv[n - 1 - j][n - 1 - i] for j in range(n)] for i in range(n)]
    inv_l_diags = [
        _invert_lower([[l_chol[g * 16 + i][g * 16 + j] for j in range(16)] for i in range(16)])
        for g in range(n_grp)
    ]

    had163 = [[(1.0 if ch == "+" else -1.0) / 4.0 for ch in row] for row in etw.HAD_16_3_STR]
    rows_w: list[list[float]] = []
    for r in range(16):
        row = [0.25 * math.sin(0.7 * (r + 1) + 0.31 * (c + 1)) + 0.15 * math.cos(0.4 * r - 0.19 * c) for c in range(n)]
        for g in range(n_grp):
            row[g * 16 + ((r * 3 + g) % 16)] += 2.2 * ((-1) ** r)
        rows_w.append(row)

    sig_e = sum(w[i] * h_mat[i][j] * w[j] for w in rows_w for i in range(n) for j in range(n))
    err_c = 0.0
    err_had_ef = 0.0
    for w in rows_w:
        wq_c: list[float] = []
        for g in range(n_grp):
            qg, oob = _quantize_bits(w[g * 16 : (g + 1) * 16], 4)
            etw.require_ok(oob == 0, "CONTIG_OOB", "contig OOB")
            wq_c.extend(qg)
        dc = [w[i] - wq_c[i] for i in range(n)]
        err_c += sum(dc[i] * h_mat[i][j] * dc[j] for i in range(n) for j in range(n))

        w_work = list(w)
        wq = [0.0] * n
        for g in range(n_grp):
            c0, c1 = g * 16, (g + 1) * 16
            blk = w_work[c0:c1]
            rot = [sum(had163[i][j] * blk[j] for j in range(16)) for i in range(16)]
            rot_q, oob_r = _quantize_bits(rot, 4)
            etw.require_ok(oob_r == 0, "HAD_EF_OOB", "had ef OOB")
            qb = [sum(had163[j][i] * rot_q[j] for j in range(16)) for i in range(16)]
            wq[c0:c1] = qb
            diff_g = [blk[k] - qb[k] for k in range(16)]
            inv_ld = inv_l_diags[g]
            tmp = [sum(diff_g[k] * inv_ld[j][k] for k in range(16)) for j in range(16)]
            if c1 < n:
                for r_fut in range(c1, n):
                    w_work[r_fut] -= sum(tmp[k] * l_chol[r_fut][c0 + k] for k in range(16))
        de = [w[i] - wq[i] for i in range(n)]
        err_had_ef += sum(de[i] * h_mat[i][j] * de[j] for i in range(n) for j in range(n))

    sqnr_contig = 10.0 * math.log10(sig_e / max(err_c, 1e-30))
    sqnr_had_ef = 10.0 * math.log10(sig_e / max(err_had_ef, 1e-30))

    # B. Continuous Turing-band field vs localized burst crossover (d=16, 4.0 bpw)
    d = 16
    sylv16 = [[float(v) / 4.0 for v in row] for row in etw._sylvester_int_matrix(d)]
    haar_raw, haar_n2 = etw._haar_unnorm_int_matrix(d)
    haar16 = [[float(haar_raw[r][c]) / math.sqrt(float(haar_n2[r])) for c in range(d)] for r in range(d)]
    dct16 = [
        [
            (math.sqrt(1.0 / d) if k == 0 else math.sqrt(2.0 / d) * math.cos(math.pi * (2 * j + 1) * k / (2.0 * d)))
            for j in range(d)
        ]
        for k in range(d)
    ]

    turing_wave = [
        math.cos(math.pi * (2 * j + 1) * 2 / (2.0 * d)) + 0.45 * math.cos(math.pi * (2 * j + 1) * 3 / (2.0 * d))
        for j in range(d)
    ]
    burst = [3.5, -2.0, 2.5, -1.5] + [0.04 * math.sin(0.5 * i) for i in range(12)]

    def eval_unif(basis: list[list[float]], sig: list[float]) -> float:
        c = [sum(basis[r][k] * sig[k] for k in range(d)) for r in range(d)]
        qc, oob = _quantize_bits(c, 4)
        etw.require_ok(oob == 0, "UNIF_OOB", "uniform OOB")
        rec = [sum(basis[r][k] * qc[r] for r in range(d)) for k in range(d)]
        return _sqnr_db(sig, [sig[i] - rec[i] for i in range(d)])

    def eval_2reg(basis: list[list[float]], sig: list[float]) -> float:
        c = [sum(basis[r][k] * sig[k] for k in range(d)) for r in range(d)]
        order = sorted(range(d), key=lambda idx: abs(c[idx]), reverse=True)
        hi = set(order[:8])
        hq, oh = _quantize_bits([c[i] for i in range(d) if i in hi], 6)
        lq, ol = _quantize_bits([c[i] for i in range(d) if i not in hi], 2)
        etw.require_ok(oh == 0 and ol == 0, "REG2_OOB", "2-reg OOB")
        ih, il = iter(hq), iter(lq)
        qc = [next(ih) if i in hi else next(il) for i in range(d)]
        rec = [sum(basis[r][k] * qc[r] for r in range(d)) for k in range(d)]
        return _sqnr_db(sig, [sig[i] - rec[i] for i in range(d)])

    turing_h16 = eval_unif(sylv16, turing_wave)
    turing_dct = eval_unif(dct16, turing_wave)
    burst_h16 = eval_2reg(sylv16, burst)
    burst_haar = eval_2reg(haar16, burst)

    return {
        "dense_slab_contig_db": round(sqnr_contig, 4),
        "dense_slab_had163_actgram_ef_db": round(sqnr_had_ef, 4),
        "dense_slab_lift_db": round(sqnr_had_ef - sqnr_contig, 4),
        "turing_wave_h16_db": round(turing_h16, 4),
        "turing_wave_dct2_db": round(turing_dct, 4),
        "turing_wave_dct2_lift_db": round(turing_dct - turing_h16, 4),
        "localized_burst_h16_db": round(burst_h16, 4),
        "localized_burst_haar16_db": round(burst_haar, 4),
        "localized_burst_haar16_lift_db": round(burst_haar - burst_h16, 4),
    }


# Pinned live figures (dB, float64, deterministic, no RNG). The verifier recomputes every one of these
# and compares to the pin within LIVE_FIGURE_TOL_DB, independently of the stored receipt.
LIVE_FIGURE_TOL_DB = 0.005
EXPECTED_LIVE_FIGURES: dict[str, float] = {
    "dense_slab_contig_db": 25.7749,
    "dense_slab_had163_actgram_ef_db": 40.1212,
    "dense_slab_lift_db": 14.3463,
    "turing_wave_h16_db": 17.9614,
    "turing_wave_dct2_db": 34.181,
    "turing_wave_dct2_lift_db": 16.2196,
    "localized_burst_h16_db": 25.599,
    "localized_burst_haar16_db": 33.5406,
    "localized_burst_haar16_lift_db": 7.9416,
}


def _live_checks(live: dict[str, Any]) -> dict[str, bool]:
    checks: dict[str, bool] = {}
    for key, pin in EXPECTED_LIVE_FIGURES.items():
        val = live.get(key)
        ok = isinstance(val, float) and math.isfinite(val) and abs(val - pin) <= LIVE_FIGURE_TOL_DB
        checks[f"live_figure_{key}_matches_pin"] = bool(ok)
    checks["live_extra_keys_absent"] = set(live) == set(EXPECTED_LIVE_FIGURES)

    def get(key: str) -> float:
        val = live.get(key)
        return val if isinstance(val, float) and math.isfinite(val) else float("nan")

    checks["live_dense_slab_lift_gt_8db"] = get("dense_slab_lift_db") > 8.0
    checks["live_turing_dct2_lift_gt_4db"] = get("turing_wave_dct2_db") - get("turing_wave_h16_db") > 4.0
    checks["live_burst_haar_lift_gt_4db"] = get("localized_burst_haar16_db") - get("localized_burst_h16_db") > 4.0
    return checks


def _exact_checks(exact: dict[str, Any]) -> dict[str, bool]:
    """Named booleans over the exact-witness result; each compares a computed value to an expected one."""
    m1 = exact["cat_minus1_ultrametric"]
    c0 = exact["cat_0_euclidean_and_tensor"]
    p1 = exact["cat_plus1_s3_and_kirchhoff"]
    xf = exact["transform_basis_separations"]
    return {
        "exact_pure_q_zero_float": exact["pure_q_zero_float"] is True,
        "exact_padic_z8_gromov_delta_0": m1["padic_z8_gromov_delta_q"] == "0",
        "exact_c4_gromov_delta_1": m1["c4_cycle_gromov_delta_q"] == "1",
        "exact_kozyrev_78_eigenfunctions": m1["kozyrev_vladimirov_eigenfunctions_verified"] == 78,
        "exact_tripod_det_g_minus4": c0["cat0_tripod"]["det_G"] == -4,
        "exact_s3_orth_excess_quarter": p1["cat1_s3_orth_excess_pi2_sq"] == "1/4",
        "exact_s3_anti_excess_4": p1["cat1_s3_anti_excess_pi2_sq"] == "4",
        "exact_kirchhoff_tree_vs_loop": p1["kirchhoff_tree_vs_loop_cut_survival"] == ["0", "1/2"],
        "exact_had16_3_minimax_t6": xf["had16_3_minimax_t6_q"] == "-3/7",
        "exact_r5_tamper_kills_6": exact["r5_tamper_kills_count"] == 6,
    }


def evaluate_checks(exact: dict[str, Any], live: dict[str, Any]) -> dict[str, bool]:
    """All named checks. overall_passed is derived from these, never written as a literal."""
    checks = _exact_checks(exact)
    checks.update(_live_checks(live))
    return checks


def assemble_receipt(exact: dict[str, Any], live: dict[str, Any]) -> dict[str, Any]:
    """Seal exact + live results with derived checks. overall_passed may be False; see build_receipt."""
    checks = evaluate_checks(exact, live)
    core: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "study_slug": "curvature-triad-and-transform-crossover",
        "execution_profile": "cpu_only_stdlib_offline",
        "arithmetic_scope_note": "exact_q_witnesses uses int/Fraction only (0 floats, 0 ast.Div); live_stdlib_crossover_checks uses deterministic IEEE-754 float64 with no RNG.",
        "not_reproduced_note": "Figures from external datasets or models are not computed here and are not in this receipt; see STUDY_REPORT.md section 4.",
        "exact_q_witnesses": exact,
        "live_stdlib_crossover_checks": live,
        "live_figure_tolerance_db": LIVE_FIGURE_TOL_DB,
        "checks": checks,
        "overall_passed": all(checks.values()),
    }
    try:
        payload_sha = etw.sha256_bytes(etw.canonical_json_bytes(core))
    except ValueError as exc:
        raise etw.TriadError("RECEIPT_NONFINITE", f"receipt is not canonical JSON: {exc}") from exc
    sealed = dict(core)
    sealed["payload_sha256"] = payload_sha
    sealed["certificate_sha256"] = etw.sha256_bytes(etw.canonical_json_bytes(sealed))
    return sealed


def build_receipt() -> dict[str, Any]:
    """Compute exact pure-Q witnesses and live simulations, derive checks, seal SHA-256. Refuses on any failed check."""
    exact = etw.run_all_exact_witnesses(run_tamper_controls=True)
    live = run_live_crossover_simulations()
    sealed = assemble_receipt(exact, live)
    failed = sorted(k for k, v in sealed["checks"].items() if not v)
    etw.require_ok(not failed, "CHECKS_FAILED", "failed checks: " + ", ".join(failed))
    return sealed


def validate_receipt(receipt: Any) -> None:
    """Validate receipt schema, SHA-256 chain, invariants, and exact recomputation parity."""
    etw.require_ok(isinstance(receipt, dict), "RECEIPT_TYPE", "receipt must be JSON object")
    etw.require_ok(receipt.get("schema_version") == SCHEMA_VERSION, "RECEIPT_SCHEMA", "schema_version mismatch")
    checks = receipt.get("checks")
    etw.require_ok(
        isinstance(checks, dict) and bool(checks) and all(isinstance(v, bool) for v in checks.values()),
        "RECEIPT_CHECKS",
        "checks must be a non-empty object of booleans",
    )
    etw.require_ok(
        receipt.get("overall_passed") is all(checks.values()),
        "RECEIPT_OVERALL_DERIVE",
        "overall_passed does not equal all(checks)",
    )
    etw.require_ok(receipt.get("overall_passed") is True, "RECEIPT_OVERALL", "overall_passed must be True")

    payload_sha = receipt.get("payload_sha256")
    cert_sha = receipt.get("certificate_sha256")
    etw.require_ok(etw.is_hex64(payload_sha), "RECEIPT_PAYLOAD_HEX", "payload_sha256 must be 64-hex")
    etw.require_ok(etw.is_hex64(cert_sha), "RECEIPT_CERT_HEX", "certificate_sha256 must be 64-hex")

    unsigned = {k: v for k, v in receipt.items() if k not in ("payload_sha256", "certificate_sha256")}
    etw.require_ok(payload_sha == etw.sha256_bytes(etw.canonical_json_bytes(unsigned)), "RECEIPT_PAYLOAD_SHA", "payload_sha256 mismatch")
    with_payload = dict(unsigned)
    with_payload["payload_sha256"] = payload_sha
    etw.require_ok(cert_sha == etw.sha256_bytes(etw.canonical_json_bytes(with_payload)), "RECEIPT_CERT_SHA", "certificate_sha256 mismatch")

    recomputed = build_receipt()
    etw.require_ok(
        etw.canonical_json_bytes(receipt) == etw.canonical_json_bytes(recomputed),
        "RECEIPT_DRIFT",
        "on-disk receipt diverges from fresh deterministic recomputation",
    )


def format_canonical_receipt_json(receipt: dict[str, Any]) -> str:
    validate_receipt(receipt)
    return json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"


def check_receipt_file(cert_path: Path) -> dict[str, Any]:
    raw_text = etw.read_strict_utf8_text(cert_path)
    loaded = etw.strict_json_loads(raw_text)
    validate_receipt(loaded)
    etw.require_ok(raw_text == format_canonical_receipt_json(loaded), "RECEIPT_FORMAT", "receipt JSON formatting is not canonical")
    return loaded


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify curvature triad and universal sparse-transform crossover witnesses."
    )
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--check", action="store_true", help="Validate on-disk receipt against fresh recomputation.")
    mode.add_argument("--write", action="store_true", help="Recompute and write canonical receipt JSON.")
    mode.add_argument("--json", action="store_true", help="Print canonical receipt JSON to stdout.")
    parser.add_argument("--cert-path", type=Path, default=DEFAULT_RECEIPT_PATH, help="Receipt file path.")
    args = parser.parse_args(argv)

    try:
        if args.write:
            receipt = build_receipt()
            formatted = format_canonical_receipt_json(receipt)
            args.cert_path.write_text(formatted, encoding="utf-8", newline="\n")
            print(f"WROTE {args.cert_path.name} certificate_sha256={receipt['certificate_sha256']}")
            return 0
        if args.json:
            receipt = build_receipt()
            sys.stdout.write(format_canonical_receipt_json(receipt))
            return 0
        receipt = check_receipt_file(args.cert_path)
        print(f"PASS {args.cert_path.name} certificate_sha256={receipt['certificate_sha256']}")
        return 0
    except etw.TriadError as exc:
        sys.stderr.write(f"FAIL {exc.code}: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
