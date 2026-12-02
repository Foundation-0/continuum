#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 The ContinuumCore Authors
"""Zero-Shared-Code Exact-Q Oracle & Two-Tier Firewall Verifier for ContinuumCore.

Delegates all verification rules, interval/constructive arithmetic checks, Lean static
scanners, import-graph checks, and live axiom checks directly to `continuum_core_gate.py`
(single source of truth; zero duplicated check logic).

Arithmetic uses `fractions.Fraction` and `int` ONLY (zero `float`, zero bare `assert`).
Live Lean 4.36.0 build and `#print axioms` verification execute in an isolated temporary
directory so `core/` remains 100% free of `.lake/` artifacts, binaries, and `__pycache__`.

Run 3x -I clean:
  python3 -I -B verify_continuum_core.py
  python3 -I -O -B verify_continuum_core.py
  python3 -I -B -W error verify_continuum_core.py
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Callable, Dict, List, Sequence, Tuple

_CORE_DIR = Path(__file__).resolve().parent
if str(_CORE_DIR) not in sys.path:
    sys.path.insert(0, str(_CORE_DIR))

import continuum_core_gate as gate  # noqa: E402

EXPECTED_DECL_COUNTS = {
    "ContinuumCore/RatQ.lean": 213,
    "ContinuumCore/ConstructiveReal.lean": 122,
    "ContinuumCore/SinEnclosure.lean": 18,
    "ContinuumCore/ContinuumBridge.lean": 91,
}
EXPECTED_TOTAL_DECLS = 444
CORE_MODULE_FILES = (
    "ContinuumCore/RatQ.lean",
    "ContinuumCore/ConstructiveReal.lean",
    "ContinuumCore/SinEnclosure.lean",
    "ContinuumCore/ContinuumBridge.lean",
    "ContinuumCore.lean",
)
D4_ROOTS: Tuple[Tuple[int, int, int, int], ...] = (
    (1, 1, 0, 0), (1, -1, 0, 0), (-1, 1, 0, 0), (-1, -1, 0, 0),
    (1, 0, 1, 0), (1, 0, -1, 0), (-1, 0, 1, 0), (-1, 0, -1, 0),
    (1, 0, 0, 1), (1, 0, 0, -1), (-1, 0, 0, 1), (-1, 0, 0, -1),
    (0, 1, 1, 0), (0, 1, -1, 0), (0, -1, 1, 0), (0, -1, -1, 0),
    (0, 1, 0, 1), (0, 1, 0, -1), (0, -1, 0, 1), (0, -1, 0, -1),
    (0, 0, 1, 1), (0, 0, 1, -1), (0, 0, -1, 1), (0, 0, -1, -1),
)


def _reject_dup_keys(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        gate.require(k not in out, "ERR_JSON_DUPLICATE_KEY", f"duplicate JSON key {k!r}")
        out[k] = v
    return out


def _reject_float(_raw: str) -> Any:
    raise gate.VerificationError("ERR_JSON_FLOAT_FORBIDDEN", "floating-point literal in strict JSON")


def load_json_strict(path: Path) -> Any:
    raw = read_utf8_lf(path)
    return json.loads(raw, object_pairs_hook=_reject_dup_keys, parse_float=_reject_float)


def read_utf8_lf(path: Path) -> str:
    data = path.read_bytes()
    gate.require(b"\r" not in data, "ERR_CRLF_OR_CR_PRESENT", f"CR byte found in {path.name}")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise gate.VerificationError("ERR_INVALID_UTF8", f"{path.name}: {exc}") from exc


def expect_fail(fn: Callable[[], Any], expected_code: str, label: str) -> Dict[str, Any]:
    try:
        fn()
    except gate.VerificationError as exc:
        if exc.code != expected_code:
            raise gate.VerificationError(
                "NEG_WRONG_ERROR_CODE",
                f"{label}: expected {expected_code}, got {exc.code} ({exc.detail})",
            ) from exc
        return {
            "control": label,
            "expected_code": expected_code,
            "caught": True,
            "detail": exc.detail,
        }
    raise gate.VerificationError(
        "NEG_CONTROL_UNEXPECTEDLY_PASSED",
        f"{label}: expected failure {expected_code}, but call succeeded",
    )


# =============================================================================
# Section 1: Outward-Sound Exact Rational Interval & RegReal Arithmetic
# =============================================================================

def verify_interval_and_regreal() -> Dict[str, Any]:
    test_ivs = [
        gate.IntervalQ(Fraction(-5, 2), Fraction(-1, 3)),
        gate.IntervalQ(Fraction(-3, 4), Fraction(2, 5)),
        gate.IntervalQ(Fraction(0, 1), Fraction(7, 3)),
        gate.IntervalQ(Fraction(1, 4), Fraction(9, 4)),
        gate.IntervalQ(Fraction(3, 1), Fraction(3, 1)),
    ]
    checked_pairs = 0
    for iv1 in test_ivs:
        mid1 = (iv1.lo + iv1.hi) / 2
        gate.require_contains(iv1, mid1, "ERR_MIDPOINT_OUTSIDE")
        pts1 = (iv1.lo, mid1, iv1.hi)
        sq1 = gate.isq(iv1)
        gate.require(sq1.lo >= 0, "ERR_ISQ_NEGATIVE_LO", f"isq({iv1}).lo={sq1.lo} < 0")
        for x in pts1:
            gate.require_contains(sq1, x * x, "ERR_ISQ_UNSOUND")
            gate.require_contains(gate.ineg(iv1), -x, "ERR_INEG_UNSOUND")
        if iv1.lo > 0:
            inv1 = gate.iinv(iv1)
            for x in pts1:
                gate.require_contains(inv1, Fraction(1, 1) / x, "ERR_IINV_UNSOUND")
        for iv2 in test_ivs:
            mid2 = (iv2.lo + iv2.hi) / 2
            pts2 = (iv2.lo, mid2, iv2.hi)
            s_iv = gate.iadd(iv1, iv2)
            d_iv = gate.isub(iv1, iv2)
            p_iv = gate.imul(iv1, iv2)
            gate.require(s_iv.width == iv1.width + iv2.width, "ERR_IADD_WIDTH", "width mismatch")
            gate.require(d_iv.width == iv1.width + iv2.width, "ERR_ISUB_WIDTH", "width mismatch")
            for x in pts1:
                for y in pts2:
                    gate.require_contains(s_iv, x + y, "ERR_IADD_UNSOUND")
                    gate.require_contains(d_iv, x - y, "ERR_ISUB_UNSOUND")
                    gate.require_contains(p_iv, x * y, "ERR_IMUL_UNSOUND")
                    checked_pairs += 1

    # Exercise RegReal arithmetic (regreal_add, regreal_neg, check_regular)
    seq_a = lambda n: gate.pi_machin_tower(n).lo
    seq_b = lambda n: gate.pi_machin_tower(n).hi
    reg_sum = gate.regreal_add(seq_a, seq_b)
    reg_neg = gate.regreal_neg(seq_a)
    reg_diff = gate.regreal_add(seq_a, reg_neg)
    reg_checks = gate.check_regular([reg_sum(n) for n in range(5)])
    reg_checks += gate.check_regular([reg_neg(n) for n in range(5)])
    for n in range(5):
        gate.require(abs(reg_diff(n)) <= Fraction(1, n + 1), "ERR_REGREAL_ADD_NEG", f"n={n}")
    return {
        "intervals_tested": len(test_ivs),
        "point_pairs_verified": checked_pairs,
        "regreal_pair_checks": reg_checks,
    }


# =============================================================================
# Section 2: Constructive Machin Rational pi Tower
# =============================================================================

def verify_machin_pi_tower() -> Dict[str, Any]:
    ivs = [gate.pi_machin_interval(k) for k in range(7)]
    gate.check_strictly_nested(ivs)
    for n in range(6):
        iv = gate.pi_machin_tower(n)
        gate.check_width_rate(iv, n)
        gate.check_strict_bracket(Fraction(3, 1), iv, Fraction(22, 7), "ERR_PI_TOWER_COARSE_BOUNDS")
    gate.check_strict_bracket(Fraction(223, 71), ivs[2], Fraction(22, 7), "ERR_ARCHIMEDES_K2_FAILED")
    gate.check_strict_bracket(Fraction(314159, 100000), ivs[2], Fraction(31416, 10000), "ERR_PI_5DIGITS_K2_FAILED")
    gate.check_strict_bracket(
        Fraction(314159265358979323, 10**17),
        ivs[6],
        Fraction(314159265358979324, 10**17),
        "ERR_PI_17DIGITS_K6_FAILED",
    )
    reg_pairs = gate.check_regular([gate.pi_machin_tower(n).lo for n in range(6)])
    return {
        "levels_checked": len(ivs),
        "reg_pairs_checked": reg_pairs,
        "k2_archimedes_223_71_to_22_7": True,
        "k2_five_digits_certified": True,
        "k6_seventeen_digits_certified": True,
        "k2_width_lt_1e_6": ivs[2].width < Fraction(1, 10**6),
    }


# =============================================================================
# Section 3: Maclaurin Sine & Steklov Rational Coupling Enclosure
# =============================================================================

def verify_steklov_and_sin_enclosure() -> Dict[str, Any]:
    # 1. Maclaurin sine partial-sum bracket check_sin_bracket across x in [0, 1] and n in {2, 3, 4}
    sin_checks = 0
    for num in (0, 1, 3, 7, 10):
        x = Fraction(num, 10)
        for n in (2, 3, 4):
            s_val = gate.sin_partial(x, n)
            gate.check_sin_bracket(x, s_val)
            sin_checks += 1

    # 2. Exact defect-ratio sandwich checks across rational t in (0, 3)
    sandwich_pts = 0
    for num in (1, 2, 5, 10, 20, 29):
        t = Fraction(num, 10)
        s_lo = t * (Fraction(1, 1) - t / 3)
        s_hi = t * (Fraction(1, 1) - t / 3 + Fraction(2, 45) * t * t)
        for s in (s_lo, (s_lo + s_hi) / 2, s_hi):
            lo, ratio, hi = gate.check_steklov_sandwich(t, s)
            gate.require(lo <= ratio <= hi, "ERR_STEKLOV_SANDWICH_POST", f"ratio={ratio}")
            sandwich_pts += 1

    # 3. Constructive Steklov enclosure & coupling membership for k=2,3,4 and N >= N0, k >= N0
    cases_checked = 0
    enclosure_checks = 0
    for d in (1, 2, 3, 5):
        for eps in (Fraction(1, 2), Fraction(1, 10), Fraction(1, 100)):
            n0 = gate.steklov_modulus(d, eps)
            k_list = (2, 3, 4, n0) if eps == Fraction(1, 2) else (2, 3, 4)
            for k in k_list:
                pi_iv = gate.pi_machin_tower(k)
                r_iv = gate.riesz_limit_interval(d, pi_iv)
                for N in (n0, 2 * n0):
                    g_iv = gate.steklov_coupling_interval(d, N, pi_iv)
                    gate.require(r_iv.lo <= g_iv.lo, "ERR_STEKLOV_BELOW_RIESZ", "gLo < rLo")
                    gap = g_iv.hi - r_iv.lo
                    gate.check_eps_close(
                        g_iv.hi,
                        r_iv.lo,
                        Fraction(1, k + 1) + Fraction(2, N),
                        "ERR_STEKLOV_THEORETICAL_BOUND",
                    )
                    gate.check_eps_close(g_iv.hi, r_iv.lo, eps, "ERR_STEKLOV_EPS_BOUND")
                    cases_checked += 1

                    # Verify actual Maclaurin coupling lies inside g_iv for candidate p in pi_iv
                    if k <= 4 and N == n0:
                        mid_p = (pi_iv.lo + pi_iv.hi) / 2
                        for p in (pi_iv.lo, mid_p, pi_iv.hi):
                            for trunc_n in (2, 3, 4):
                                g_at = gate.steklov_coupling_at(d, N, p, trunc_n)
                                gate.check_coupling_enclosed(g_iv, pi_iv, p, g_at)
                                gate.check_eps_close(g_at, r_iv.lo, eps, "ERR_STEKLOV_AT_EPS_BOUND")
                                enclosure_checks += 1

    return {
        "sin_bracket_checks": sin_checks,
        "sandwich_points_verified": sandwich_pts,
        "modulus_cases_verified": cases_checked,
        "coupling_enclosure_checks": enclosure_checks,
    }


# =============================================================================
# Section 4: Bruhat-Tits Schur Recurrence & Pinch Dichotomy
# =============================================================================

def verify_bruhat_tits_limit() -> Dict[str, Any]:
    subcrit_cases = [
        (2, Fraction(0, 1), Fraction(1, 10)),
        (2, Fraction(1, 1), Fraction(1, 50)),
        (3, Fraction(2, 1), Fraction(1, 20)),
        (5, Fraction(7, 2), Fraction(1, 10)),
    ]
    checked = 0
    for p, rho, eps in subcrit_cases:
        l0 = gate.bruhat_tits_modulus(p, rho, eps)
        r_inf = Fraction(p, 1) / (Fraction(p, 1) - rho)
        for L in (0, 1, 2, l0, l0 + 3):
            r_l = gate.schur_res(p, rho, L)
            q = rho / Fraction(p, 1)
            gate.check_schur_cleared(p, rho, L, r_l)
            gate.require(r_inf - r_l == r_inf * (q ** L), "ERR_BRUHAT_GAP_ID", f"L={L}")
            if L >= l0:
                gate.check_eps_close(r_l, r_inf, eps, "ERR_BRUHAT_CONVERGENCE")
            checked += 1

    pinch_checked = 0
    for p, rho in ((2, Fraction(2, 1)), (2, Fraction(3, 1)), (3, Fraction(3, 1)), (5, Fraction(7, 1))):
        for L in range(10):
            r_l = gate.schur_res(p, rho, L)
            gate.check_pinch_lower(p, rho, L, r_l)
            if rho == Fraction(p, 1):
                gate.require(r_l == Fraction(L, 1), "ERR_BRUHAT_CRITICAL_EXACT", "R_L(p,p) != L")
            pinch_checked += 1

    return {"subcritical_checks": checked, "pinch_checks": pinch_checked}


# =============================================================================
# Section 5: Unified Bridge Oracles (Obstructions, Plucker SOS, Lumpability, D4, Krein)
# =============================================================================

def verify_bridge_oracles() -> Dict[str, Any]:
    obstruction_pts = 0
    for num in range(-20, 21):
        for den in range(1, 9):
            x = Fraction(num, den)
            gate.check_no_rational_root(1, 1, x)
            gate.check_no_rational_root(1, 1, 2 * x)
            gate.require(4 * x * x - 2 * x - 1 != 0, "ERR_V120_RATIONAL_ROOT", f"root {x}")
            obstruction_pts += 1

    kahler_pts = 0
    vals = (Fraction(-3, 2), Fraction(0, 1), Fraction(1, 3), Fraction(2, 1))
    for i in range(64):
        w = (
            vals[i % 4],
            vals[(i // 4) % 4],
            vals[(i // 16) % 4],
            vals[(i + 1) % 4],
            vals[(i + 2) % 4],
            vals[(i * 3 + 1) % 4],
            vals[(i * 5 + 2) % 4],
            vals[(i * 7 + 3) % 4],
        )
        lhs, rhs = gate.plucker_terms(w)
        gate.check_plucker_identity(lhs, rhs)
        gate.require(lhs >= 0, "ERR_PLUCKER_NONNEG", f"idx={i}")
        kahler_pts += 1

    r = Fraction(1, 4)
    s = Fraction(1, 3)
    P = [
        [Fraction(1, 2), Fraction(1, 4), r / 2, r / 2],
        [Fraction(1, 5), Fraction(11, 20), r / 3, 2 * r / 3],
        [s / 2, s / 2, Fraction(1, 3), Fraction(1, 3)],
        [s / 4, 3 * s / 4, Fraction(1, 6), Fraction(1, 2)],
    ]
    gate.check_lumpable_rows(P, r, s)
    st = (Fraction(3, 5), Fraction(7, 11))
    vec4 = gate.block_lift(st)
    for _ in range(8):
        vec4 = gate.chain_apply(P, vec4)
        st = gate.lump_step(r, s, st)
        gate.check_lift_matches_quotient(vec4, st)

    gate.check_d4_moments(D4_ROOTS)

    v0 = (Fraction(3, 2), Fraction(-5, 7))
    v = v0
    for _ in range(6):
        v = gate.krein_boost(Fraction(3, 4), v)
        gate.check_krein_invariant(v0, v)

    gate.require(gate.classify_axiom_profile(["propext", "Quot.sound"]) == "Tier0_PureConstructive", "ERR_CLS_T0", "t0")
    gate.require(gate.classify_axiom_profile(["propext", "Classical.choice", "Quot.sound"]) == "Tier1_Classical", "ERR_CLS_T1", "t1")
    gate.require(gate.classify_axiom_profile(["propext", "sorryAx"]) == "Rejected_Unsound", "ERR_CLS_REJ", "rej")
    return {
        "obstruction_grid_points": obstruction_pts,
        "kahler_plucker_sos_points": kahler_pts,
        "lumpability_steps_verified": 8,
        "d4_roots_verified": len(D4_ROOTS),
        "krein_boost_steps_verified": 6,
    }


# =============================================================================
# Section 6: Two-Tier Firewall, Hygiene, Import Graph & Isolated Live Lean Audit
# =============================================================================

def audit_workspace_cleanliness(track_root: Path) -> None:
    for root, dirs, files in os.walk(track_root, followlinks=False):
        root_p = Path(root)
        gate.require(not root_p.is_symlink(), "ERR_SYMLINK_FORBIDDEN", str(root_p))
        for d in dirs:
            dp = root_p / d
            gate.require(not dp.is_symlink(), "ERR_SYMLINK_FORBIDDEN", str(dp))
            gate.require(d != ".lake", "ERR_STRAY_LAKE_DIR", str(dp))
            gate.require(d != "__pycache__", "ERR_STRAY_PYCACHE", str(dp))
        for fname in files:
            fp = root_p / fname
            gate.require(not fp.is_symlink(), "ERR_SYMLINK_FORBIDDEN", str(fp))
            lower = fname.lower()
            gate.require(not lower.endswith((".pyc", ".olean", ".ilean", ".so", ".o")), "ERR_BINARY_ARTIFACT", str(fp))
            raw = fp.read_bytes()
            gate.require(not raw.startswith(b"\x7fELF"), "ERR_ELF_BINARY", str(fp))
            text = read_utf8_lf(fp)
            gate.audit_no_home_paths(str(fp.relative_to(track_root)), text)


def audit_workspace_firewall(core_dir: Path, run_live_lean: bool) -> Dict[str, Any]:
    track_root = core_dir.parent
    bridge_dir = track_root / "analytic-bridge"

    audit_workspace_cleanliness(track_root)

    # 1. Python SPDX check across all 3 scripts
    for py_name in ("continuum_core_gate.py", "verify_continuum_core.py", "test_continuum_core_gate.py"):
        py_path = core_dir / py_name
        gate.require(py_path.is_file(), "ERR_MISSING_PY_SCRIPT", py_name)
        gate.audit_spdx_header(py_name, read_utf8_lf(py_path))

    # 2. Tier-0 toolchain, lakefile, lake-manifest
    tc_path = core_dir / "lean-toolchain"
    gate.require(tc_path.is_file(), "ERR_MISSING_TOOLCHAIN", "core/lean-toolchain missing")
    toolchain = read_utf8_lf(tc_path).strip()
    gate.require(toolchain == "leanprover/lean4:v4.36.0", "ERR_WRONG_TOOLCHAIN", f"got {toolchain!r}")

    gate.audit_tier0_lakefile(read_utf8_lf(core_dir / "lakefile.toml"))
    gate.audit_tier0_lake_manifest(load_json_strict(core_dir / "lake-manifest.json"))

    # 3. Tier-0 Lean static scan, SPDX, import-graph parity & declaration extraction
    found_lean = sorted(
        str(p.relative_to(core_dir))
        for p in list(core_dir.glob("*.lean")) + list((core_dir / "ContinuumCore").glob("*.lean"))
    )
    expected_lean = sorted((*CORE_MODULE_FILES, "VerifyAxioms.lean"))
    gate.require(found_lean == expected_lean, "ERR_TIER0_LEAN_FILE_SET", f"{found_lean} != {expected_lean}")

    actual_graph: Dict[str, List[str]] = {}
    expected_decls: List[str] = []
    per_file_counts: Dict[str, int] = {}
    for rel in CORE_MODULE_FILES:
        text = read_utf8_lf(core_dir / rel)
        gate.audit_spdx_header(rel, text)
        stripped = gate.audit_tier0_lean_source(rel, text)
        actual_graph[gate.lean_module_name(rel)] = gate.extract_lean_imports(stripped)
        if rel != "ContinuumCore.lean":
            decls = gate.extract_public_decls(rel, stripped)
            per_file_counts[rel] = len(decls)
            gate.require(len(decls) == EXPECTED_DECL_COUNTS[rel], "ERR_DECL_COUNT_MISMATCH", f"{rel}: {len(decls)}")
            expected_decls.extend(decls)

    gate.require(len(expected_decls) == EXPECTED_TOTAL_DECLS, "ERR_TOTAL_DECL_COUNT", f"{len(expected_decls)}")
    model = gate.parse_core_import_model(read_utf8_lf(core_dir / "ContinuumCore/ContinuumBridge.lean"))
    gate.check_import_graph(actual_graph, model)

    ax_src = read_utf8_lf(core_dir / "VerifyAxioms.lean")
    gate.audit_spdx_header("VerifyAxioms.lean", ax_src)
    listed = gate.audit_verify_axioms_source(ax_src, list(actual_graph), expected_decls)
    gate.require(len(listed) == EXPECTED_TOTAL_DECLS, "ERR_VERIFY_AXIOMS_COUNT", f"{len(listed)}")

    # 4. Tier-1 isolated spec validation
    gate.require(bridge_dir.is_dir(), "ERR_MISSING_ANALYTIC_BRIDGE", "analytic-bridge/ directory missing")
    bridge_tc = read_utf8_lf(bridge_dir / "lean-toolchain").strip()
    gate.require(bridge_tc == toolchain, "ERR_TIER1_TOOLCHAIN_MISMATCH", f"{bridge_tc!r} != {toolchain!r}")
    spec_revs = gate.audit_tier1_lakefile_spec(read_utf8_lf(bridge_dir / "lakefile.toml.spec"))
    t1_manifest = load_json_strict(bridge_dir / "TIER1_MANIFEST.json")
    gate.audit_tier1_manifest(t1_manifest, toolchain, spec_revs)
    bridge_lean_files = list(bridge_dir.rglob("*.lean"))
    gate.require(
        len(bridge_lean_files) == 0,
        "ERR_TIER1_UNBUILT_LEAN_FILES",
        f"spec-only analytic-bridge/ must not contain .lean files, found {bridge_lean_files}",
    )

    live_summary: Dict[str, Any] = {"live_lean_run": False}
    if run_live_lean:
        env = dict(os.environ)
        with tempfile.TemporaryDirectory(prefix="ccore_lean_") as tmp_dir:
            iso_core = Path(tmp_dir) / "core"
            (iso_core / "ContinuumCore").mkdir(parents=True, exist_ok=True)
            for fname in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", *expected_lean):
                dst = iso_core / fname
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(core_dir / fname, dst)

            build_proc = subprocess.run(
                ["lake", "build"],
                cwd=str(iso_core),
                capture_output=True,
                text=True,
                check=False,
                env=env,
            )
            gate.audit_lake_build_result(build_proc.returncode, build_proc.stdout, build_proc.stderr)

            ax_proc = subprocess.run(
                ["lake", "env", "lean", "VerifyAxioms.lean"],
                cwd=str(iso_core),
                capture_output=True,
                text=True,
                check=False,
                env=env,
            )
            gate.require(
                ax_proc.returncode == 0,
                "ERR_VERIFY_AXIOMS_FAILED",
                f"VerifyAxioms.lean rc={ax_proc.returncode}: {ax_proc.stderr[-300:]}",
            )
            gate.require(
                ax_proc.stderr.strip() == "",
                "ERR_VERIFY_AXIOMS_STDERR",
                f"unexpected stderr: {ax_proc.stderr[-300:]}",
            )
            audited, axioms_seen = gate.audit_verify_axioms_stdout(
                ax_proc.stdout, expected_decls, "Tier0_PureConstructive"
            )
            gate.require(audited == EXPECTED_TOTAL_DECLS, "ERR_VERIFY_AXIOMS_LIVE_COUNT", f"{audited}")
            live_summary = {
                "live_lean_run": True,
                "isolated_build": True,
                "lake_build": "PASS_0_WARNINGS",
                "audited_declarations": audited,
                "axioms_seen": list(axioms_seen),
                "tier_verdict": "Tier0_PureConstructive",
            }

    return {
        "tier0_lean_files": len(expected_lean),
        "per_file_decls": per_file_counts,
        "tier0_packages": 0,
        "tier1_manifest_valid": True,
        "zero_leak_firewall": "PASS",
        **live_summary,
    }


# =============================================================================
# Section 7: 14 Domain-Valid Adversarial Controls (Deep Production Paths)
# =============================================================================

def run_negative_controls(core_dir: Path) -> List[Dict[str, Any]]:
    pi_ok = gate.pi_machin_tower(2)
    enc_ok = gate.steklov_coupling_interval(1, 8, pi_ok)
    mid_p = (pi_ok.lo + pi_ok.hi) / 2
    g_ok = gate.steklov_coupling_at(1, 8, mid_p, 2)
    t_ok = Fraction(1, 2)
    s_lo = t_ok * (Fraction(1, 1) - t_ok / 3)
    s_hi = t_ok * (Fraction(1, 1) - t_ok / 3 + Fraction(2, 45) * t_ok * t_ok)

    r = Fraction(1, 4)
    s = Fraction(1, 3)
    P_ok = [
        [Fraction(1, 2), Fraction(1, 4), r / 2, r / 2],
        [Fraction(1, 5), Fraction(11, 20), r / 3, 2 * r / 3],
        [s / 2, s / 2, Fraction(1, 3), Fraction(1, 3)],
        [s / 4, 3 * s / 4, Fraction(1, 6), Fraction(1, 2)],
    ]
    P_bad = [list(row) for row in P_ok]
    P_bad[0][0], P_bad[0][1] = Fraction(1, 2), Fraction(1, 5)
    P_bad[0][2] = Fraction(3, 10)  # row sum remains 1, breaks block stay sum

    w_sample = (Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5), Fraction(6), Fraction(7), Fraction(8))
    lhs_ok, rhs_ok = gate.plucker_terms(w_sample)

    ax_src = read_utf8_lf(core_dir / "VerifyAxioms.lean")
    expected_decls: List[str] = []
    for rel in CORE_MODULE_FILES[:-1]:
        expected_decls.extend(gate.extract_public_decls(rel, gate.strip_lean_comments(read_utf8_lf(core_dir / rel))))

    bad_t1 = load_json_strict(core_dir.parent / "analytic-bridge/TIER1_MANIFEST.json")
    bad_t1["pinned_revisions"] = {"mathlib": "0" * 40}

    return [
        expect_fail(
            lambda: gate.check_steklov_sandwich(t_ok, s_lo - Fraction(1, 1000)),
            "ERR_STEKLOV_S_BELOW_BRACKET",
            "NEG-01_steklov_s_below_bracket",
        ),
        expect_fail(
            lambda: gate.check_steklov_sandwich(t_ok, s_hi + Fraction(1, 1000)),
            "ERR_STEKLOV_S_ABOVE_BRACKET",
            "NEG-02_steklov_s_above_bracket",
        ),
        expect_fail(
            lambda: gate.check_coupling_enclosed(enc_ok, pi_ok, mid_p, g_ok + Fraction(1, 10)),
            "ERR_STEKLOV_COUPLING_OUTSIDE_ENCLOSURE",
            "NEG-03_steklov_coupling_tampered",
        ),
        expect_fail(
            lambda: gate.check_strictly_nested([pi_ok, gate.pi_machin_interval(1)]),
            "ERR_NOT_STRICTLY_NESTED",
            "NEG-04_reversed_pi_tower_rejected",
        ),
        expect_fail(
            lambda: gate.check_regular([Fraction(0, 1), Fraction(2, 1)]),
            "ERR_NOT_REGULAR",
            "NEG-05_nonregular_cauchy_seq_rejected",
        ),
        expect_fail(
            lambda: gate.check_schur_cleared(2, Fraction(1, 1), 3, Fraction(6, 4)),
            "ERR_BRUHAT_CLEARED_ID",
            "NEG-06_schur_cleared_mismatch",
        ),
        expect_fail(
            lambda: gate.check_lumpable_rows(P_bad, r, s),
            "ERR_LUMP_ROW_A_STAY",
            "NEG-07_nonlumpable_stochastic_row",
        ),
        expect_fail(
            lambda: gate.check_lift_matches_quotient([Fraction(1), Fraction(2), Fraction(3), Fraction(3)], (Fraction(1), Fraction(3))),
            "ERR_LUMP_EVOLUTION_DRIFT",
            "NEG-08_lump_evolution_drift",
        ),
        expect_fail(
            lambda: gate.check_plucker_identity(lhs_ok, rhs_ok + 1),
            "ERR_PLUCKER_SOS_MISMATCH",
            "NEG-09_plucker_sos_tampered",
        ),
        expect_fail(
            lambda: gate.audit_verify_axioms_source(ax_src, [gate.lean_module_name(r) for r in CORE_MODULE_FILES], expected_decls + ["ContinuumCore.Phantom"]),
            "ERR_VERIFY_AXIOMS_MISSING_DECL",
            "NEG-10_verify_axioms_missing_decl",
        ),
        expect_fail(
            lambda: gate.audit_verify_axioms_stdout("'T1' depends on axioms: [propext, Classical.choice]\n", ["T1"], "Tier0_PureConstructive"),
            "ERR_TIER_CONFLATION",
            "NEG-11_live_stdout_classical_choice_rejected",
        ),
        expect_fail(
            lambda: gate.audit_verify_axioms_stdout("'T1' does not depend on any axioms\n", ["T1", "T2"], "Tier0_PureConstructive"),
            "ERR_AXIOM_OUTPUT_NAME_MISMATCH",
            "NEG-12_live_stdout_missing_decl_rejected",
        ),
        expect_fail(
            lambda: gate.audit_tier0_lean_source("Opaque.lean", "opaque hiddenVal : Nat\n"),
            "ERR_TIER0_LEAN_ESCAPE",
            "NEG-13_opaque_escape_rejected",
        ),
        expect_fail(
            lambda: gate.audit_tier1_manifest(bad_t1, "leanprover/lean4:v4.36.0", [bad_t1["pinned_revisions"]["mathlib"].replace("0", "f")]),
            "ERR_TIER1_PIN_MISMATCH",
            "NEG-14_tier1_unmatched_pin_rejected",
        ),
    ]


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="ContinuumCore exact-Q oracle")
    parser.add_argument("--skip-lean", action="store_true", help="Skip isolated live lake build / VerifyAxioms")
    parser.add_argument("--json", action="store_true", help="Emit JSON report")
    args = parser.parse_args(argv)

    core_dir = Path(__file__).resolve().parent
    report = {
        "schema": "continuum_core.oracle.v2",
        "arithmetic": "exact_Q_Fraction_zero_float",
        "interval_and_regreal": verify_interval_and_regreal(),
        "machin_pi_tower": verify_machin_pi_tower(),
        "steklov_and_sin_enclosure": verify_steklov_and_sin_enclosure(),
        "bruhat_tits_limit": verify_bruhat_tits_limit(),
        "bridge_oracles": verify_bridge_oracles(),
        "firewall_and_lean_audit": audit_workspace_firewall(core_dir, run_live_lean=not args.skip_lean),
        "negative_controls": run_negative_controls(core_dir),
        "verdict": "PASS",
    }
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        fw = report["firewall_and_lean_audit"]
        sk = report["steklov_and_sin_enclosure"]
        br = report["bruhat_tits_limit"]
        bo = report["bridge_oracles"]
        print(
            "PASS | ContinuumCore Exact-Q Oracle | "
            f"intervals={report['interval_and_regreal']['point_pairs_verified']} | "
            f"sin_enclosure={sk['sin_bracket_checks']}+{sk['coupling_enclosure_checks']} | "
            f"steklov={sk['modulus_cases_verified']} | "
            f"bruhat={br['subcritical_checks']}+{br['pinch_checks']} | "
            f"bridge_pts={bo['obstruction_grid_points']}+{bo['kahler_plucker_sos_points']} | "
            f"neg_controls={len(report['negative_controls'])}/{len(report['negative_controls'])} | "
            f"lean_audited={fw.get('audited_declarations', 'skipped')} | "
            f"axioms={fw.get('axioms_seen', 'skipped')}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
