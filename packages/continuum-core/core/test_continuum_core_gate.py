#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 The ContinuumCore Authors
"""Mutation-hardened boundary and negative-control suite for continuum_core_gate.py.

Zero bare asserts, zero floats (fractions.Fraction and int only).
Exercises every guard, edge boundary, and parser path in continuum_core_gate.py.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
from typing import Any, Callable, Dict, List

_CORE_DIR = Path(__file__).resolve().parent
if str(_CORE_DIR) not in sys.path:
    sys.path.insert(0, str(_CORE_DIR))

import continuum_core_gate as gate  # noqa: E402


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAIL: {msg}")


def expect_err(fn: Callable[[], Any], expected_code: str, label: str) -> None:
    try:
        fn()
    except gate.VerificationError as exc:
        if exc.code != expected_code:
            raise RuntimeError(f"{label}: expected {expected_code}, got {exc.code} ({exc.detail})") from exc
        return
    raise RuntimeError(f"{label}: expected {expected_code}, but succeeded")


_VALID_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
_TC = "leanprover/lean4:v4.36.0"


def valid_tier1_manifest() -> Dict[str, Any]:
    return {
        "schema": "continuum_core.lean_tier_manifest.v1",
        "tier": "Tier1_Classical",
        "toolchain": _TC,
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "forbidden_axioms": ["sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"],
        "tier0_local_deps": ["../core"],
        "one_way_import_policy": {
            "tier1_imports_tier0": True,
            "tier0_imports_tier1": False,
            "tier0_packages_must_be_empty": True,
        },
        "pinned_revisions": {"mathlib": _VALID_REV},
        "clean_room_attestation": {
            "zero_vendored_third_party_code": True,
            "zero_noncommercial_inputs": True,
            "license": "Apache-2.0",
        },
        "flagship_bridges": [f"AnalyticBridge.B{i}" for i in range(8)],
    }


def valid_lump_matrix() -> List[List[Fraction]]:
    return [
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(1, 5), Fraction(11, 20), Fraction(1, 12), Fraction(1, 6)],
        [Fraction(1, 6), Fraction(1, 6), Fraction(1, 3), Fraction(1, 3)],
        [Fraction(1, 12), Fraction(1, 4), Fraction(1, 6), Fraction(1, 2)],
    ]


def valid_d4_roots() -> List[List[int]]:
    roots: List[List[int]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = si
                    v[j] = sj
                    roots.append(v)
    return roots


def test_intervals_and_reals() -> None:
    check(gate.ceil_nat_q(Fraction(0, 1)) == 0, "ceil 0")
    check(gate.ceil_nat_q(Fraction(-3, 2)) == 0, "ceil neg")
    check(gate.ceil_nat_q(Fraction(4, 2)) == 2, "ceil exact")
    check(gate.ceil_nat_q(Fraction(5, 2)) == 3, "ceil frac")

    pt = gate.IntervalQ(Fraction(2, 1), Fraction(2, 1))
    check(pt.width == 0 and pt.contains(Fraction(2, 1)), "point interval")
    check(not pt.contains(Fraction(3, 2)) and not pt.contains(Fraction(5, 2)), "outside point")
    expect_err(lambda: gate.IntervalQ(Fraction(3, 2), Fraction(1, 2)), "ERR_INVALID_INTERVAL_ORDER", "inv iv")

    a = gate.IntervalQ(Fraction(-2, 1), Fraction(3, 1))
    b = gate.IntervalQ(Fraction(-5, 1), Fraction(4, 1))
    check(gate.iadd(a, b) == gate.IntervalQ(Fraction(-7, 1), Fraction(7, 1)), "iadd")
    check(gate.ineg(a) == gate.IntervalQ(Fraction(-3, 1), Fraction(2, 1)), "ineg")
    check(gate.isub(a, b) == gate.IntervalQ(Fraction(-6, 1), Fraction(8, 1)), "isub")
    check(gate.imul(a, b) == gate.IntervalQ(Fraction(-15, 1), Fraction(12, 1)), "imul")

    inv_pt = gate.iinv(pt)
    check(inv_pt == gate.IntervalQ(Fraction(1, 2), Fraction(1, 2)), "iinv point")
    expect_err(lambda: gate.iinv(gate.IntervalQ(Fraction(0, 1), Fraction(1, 1))), "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL", "lo==0")
    expect_err(lambda: gate.iinv(gate.IntervalQ(Fraction(-1, 2), Fraction(1, 2))), "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL", "lo<0")

    check(gate.isq(gate.IntervalQ(Fraction(0, 1), Fraction(2, 1))) == gate.IntervalQ(Fraction(0, 1), Fraction(4, 1)), "isq nonneg")
    check(gate.isq(gate.IntervalQ(Fraction(-3, 1), Fraction(0, 1))) == gate.IntervalQ(Fraction(0, 1), Fraction(9, 1)), "isq nonpos")
    check(gate.isq(gate.IntervalQ(Fraction(-3, 1), Fraction(2, 1))) == gate.IntervalQ(Fraction(0, 1), Fraction(9, 1)), "isq straddle")

    gate.require_contains(a, Fraction(-2, 1), "ERR_TEST")
    gate.require_contains(a, Fraction(3, 1), "ERR_TEST")
    expect_err(lambda: gate.require_contains(a, Fraction(-3, 1), "ERR_TEST"), "ERR_TEST", "below lo")
    expect_err(lambda: gate.require_contains(a, Fraction(4, 1), "ERR_TEST"), "ERR_TEST", "above hi")

    iv0 = gate.IntervalQ(Fraction(0, 1), Fraction(4, 1))
    iv1 = gate.IntervalQ(Fraction(1, 1), Fraction(3, 1))
    gate.check_strictly_nested([iv0, iv1])
    expect_err(lambda: gate.check_strictly_nested([iv0, gate.IntervalQ(Fraction(0, 1), Fraction(3, 1))]), "ERR_NOT_STRICTLY_NESTED", "eq lo")
    expect_err(lambda: gate.check_strictly_nested([iv0, gate.IntervalQ(Fraction(1, 1), Fraction(4, 1))]), "ERR_NOT_STRICTLY_NESTED", "eq hi")

    gate.check_width_rate(gate.IntervalQ(Fraction(0, 1), Fraction(1, 3)), 2)
    expect_err(lambda: gate.check_width_rate(gate.IntervalQ(Fraction(0, 1), Fraction(1, 2)), 2), "ERR_WIDTH_RATE_EXCEEDED", "rate")

    gate.check_strict_bracket(Fraction(-1, 1), iv0, Fraction(5, 1), "ERR_BRK")
    expect_err(lambda: gate.check_strict_bracket(Fraction(0, 1), iv0, Fraction(5, 1), "ERR_BRK"), "ERR_BRK", "brk lo")
    expect_err(lambda: gate.check_strict_bracket(Fraction(-1, 1), iv0, Fraction(4, 1), "ERR_BRK"), "ERR_BRK", "brk hi")

    cnt = gate.check_regular([Fraction(0, 1), Fraction(3, 2)])
    check(cnt == 4, "check_regular pair count")
    expect_err(lambda: gate.check_regular([Fraction(0, 1), Fraction(16, 10)]), "ERR_NOT_REGULAR", "not regular")

    fx = lambda n: Fraction(n, n + 1)
    fy = lambda n: Fraction(1, n + 2)
    check(gate.regreal_add(fx, fy)(1) == Fraction(3, 4) + Fraction(1, 5), "regreal_add")
    check(gate.regreal_neg(fx)(2) == -Fraction(2, 3), "regreal_neg")

    check(gate.arctan_sum(Fraction(1, 5), 2) == Fraction(1, 5) - Fraction(1, 375), "arctan_sum")
    check(gate.pi_machin_tower(1) == gate.pi_machin_interval(2), "pi_machin_tower")


def test_sin_steklov_and_bruhat() -> None:
    check(gate.sin_term(Fraction(1, 2), 0) == Fraction(1, 2), "sin_term 0")
    check(gate.sin_term(Fraction(1, 2), 2) == Fraction(1, 3840), "sin_term 2")
    check(gate.sin_partial(Fraction(1, 2), 2) == Fraction(1, 2) - Fraction(1, 48), "sin_partial 2")

    gate.check_sin_bracket(Fraction(0, 1), Fraction(0, 1))
    s_lo_1 = Fraction(1, 1) - Fraction(1, 6)
    s_hi_1 = s_lo_1 + Fraction(1, 120)
    gate.check_sin_bracket(Fraction(1, 1), s_lo_1)
    gate.check_sin_bracket(Fraction(1, 1), s_hi_1)
    expect_err(lambda: gate.check_sin_bracket(Fraction(-1, 10), Fraction(0, 1)), "ERR_SIN_X_NEGATIVE", "x<0")
    expect_err(lambda: gate.check_sin_bracket(Fraction(11, 10), Fraction(0, 1)), "ERR_SIN_X_SQ_GT_1", "x^2>1")
    expect_err(lambda: gate.check_sin_bracket(Fraction(1, 1), s_lo_1 - Fraction(1, 1000)), "ERR_SIN_BELOW_BRACKET", "s<lo")
    expect_err(lambda: gate.check_sin_bracket(Fraction(1, 1), s_hi_1 + Fraction(1, 1000)), "ERR_SIN_ABOVE_BRACKET", "s>hi")

    t_ok = Fraction(1, 2)
    sw_lo = t_ok * (Fraction(1, 1) - t_ok / 3)
    sw_hi = t_ok * (Fraction(1, 1) - t_ok / 3 + Fraction(2, 45) * t_ok * t_ok)
    lo1, r1, hi1 = gate.check_steklov_sandwich(t_ok, sw_lo)
    check(lo1 == Fraction(7, 6) and hi1 == Fraction(6, 5) and lo1 <= r1 <= hi1, "sandwich lo")
    lo2, r2, hi2 = gate.check_steklov_sandwich(t_ok, sw_hi)
    check(lo2 <= r2 <= hi2, "sandwich hi")
    expect_err(lambda: gate.check_steklov_sandwich(Fraction(0, 1), Fraction(1, 1)), "ERR_STEKLOV_T_NONPOS", "t==0")
    expect_err(lambda: gate.check_steklov_sandwich(Fraction(3, 1), Fraction(1, 1)), "ERR_STEKLOV_T_GE_3", "t==3")
    expect_err(lambda: gate.check_steklov_sandwich(Fraction(1, 2), Fraction(0, 1)), "ERR_STEKLOV_S_NONPOS", "s==0")
    expect_err(lambda: gate.check_steklov_sandwich(t_ok, sw_lo - Fraction(1, 1000)), "ERR_STEKLOV_S_BELOW_BRACKET", "s<sw_lo")
    expect_err(lambda: gate.check_steklov_sandwich(t_ok, sw_hi + Fraction(1, 1000)), "ERR_STEKLOV_S_ABOVE_BRACKET", "s>sw_hi")

    pi_iv = gate.IntervalQ(Fraction(3, 1), Fraction(4, 1))
    r_iv = gate.riesz_limit_interval(1, pi_iv)
    check(r_iv == gate.IntervalQ(Fraction(1, 8), Fraction(2, 9)), "riesz_limit_interval")
    expect_err(lambda: gate.riesz_limit_interval(0, pi_iv), "ERR_STEKLOV_D_LT_1", "d==0")
    expect_err(lambda: gate.riesz_limit_interval(1, gate.IntervalQ(Fraction(0, 1), Fraction(1, 1))), "ERR_PI_INTERVAL_NONPOS", "pi lo==0")

    enc = gate.steklov_coupling_interval(1, 4, pi_iv)
    check(enc.lo < enc.hi and r_iv.lo < enc.lo, "steklov_coupling_interval")
    expect_err(lambda: gate.steklov_coupling_interval(1, 3, pi_iv), "ERR_STEKLOV_N_LT_4D", "N<4d")

    g_at = gate.steklov_coupling_at(1, 4, Fraction(3, 1), 2)
    check(g_at > 0, "steklov_coupling_at")
    expect_err(lambda: gate.steklov_coupling_at(1, 4, Fraction(3, 1), 0), "ERR_STEKLOV_SIN_NONPOS", "n==0")

    gate.check_coupling_enclosed(enc, pi_iv, Fraction(3, 1), enc.lo)
    expect_err(lambda: gate.check_coupling_enclosed(enc, pi_iv, Fraction(5, 1), enc.lo), "ERR_PI_CANDIDATE_OUTSIDE", "p out")
    expect_err(
        lambda: gate.check_coupling_enclosed(enc, pi_iv, Fraction(3, 1), enc.hi + Fraction(1, 10)),
        "ERR_STEKLOV_COUPLING_OUTSIDE_ENCLOSURE",
        "g out",
    )

    check(gate.steklov_modulus(1, Fraction(1, 1)) == 5, "steklov_modulus eps=1")
    check(gate.steklov_modulus(2, Fraction(2, 1)) == 8, "steklov_modulus 4d")
    expect_err(lambda: gate.steklov_modulus(0, Fraction(1, 1)), "ERR_STEKLOV_D_LT_1", "mod d==0")
    expect_err(lambda: gate.steklov_modulus(1, Fraction(0, 1)), "ERR_EPS_NONPOS", "mod eps==0")

    gate.check_eps_close(Fraction(5, 4), Fraction(1, 1), Fraction(1, 4), "ERR_CLOSE")
    expect_err(lambda: gate.check_eps_close(Fraction(5, 4), Fraction(1, 1), Fraction(0, 1), "ERR_CLOSE"), "ERR_EPS_NONPOS", "close eps==0")
    expect_err(lambda: gate.check_eps_close(Fraction(6, 4), Fraction(1, 1), Fraction(1, 4), "ERR_CLOSE"), "ERR_CLOSE", "not close")

    check(gate.schur_res(2, Fraction(1, 1), 3) == Fraction(7, 4), "schur_res")
    check(gate.bruhat_tits_modulus(2, Fraction(0, 1), Fraction(1, 10)) == 1, "p=2,rho=0")
    check(gate.bruhat_tits_modulus(2, Fraction(1, 1), Fraction(1, 10)) == 20, "p=2,rho=1")
    expect_err(lambda: gate.bruhat_tits_modulus(1, Fraction(0, 1), Fraction(1, 10)), "ERR_BRUHAT_P_LT_2", "p==1")
    expect_err(lambda: gate.bruhat_tits_modulus(2, Fraction(-1, 10), Fraction(1, 10)), "ERR_BRUHAT_RHO_NEG", "rho<0")
    expect_err(lambda: gate.bruhat_tits_modulus(2, Fraction(2, 1), Fraction(1, 10)), "ERR_BRUHAT_CRITICAL_PINCH", "rho==p")
    expect_err(lambda: gate.bruhat_tits_modulus(2, Fraction(1, 1), Fraction(0, 1)), "ERR_EPS_NONPOS", "bruhat eps==0")

    gate.check_schur_cleared(2, Fraction(1, 1), 3, Fraction(7, 4))
    expect_err(lambda: gate.check_schur_cleared(2, Fraction(1, 1), 3, Fraction(6, 4)), "ERR_BRUHAT_CLEARED_ID", "cleared")

    gate.check_pinch_lower(2, Fraction(2, 1), 3, Fraction(3, 1))
    expect_err(lambda: gate.check_pinch_lower(2, Fraction(1, 1), 3, Fraction(3, 1)), "ERR_BRUHAT_NOT_PINCH", "not pinch")
    expect_err(lambda: gate.check_pinch_lower(2, Fraction(2, 1), 3, Fraction(2, 1)), "ERR_BRUHAT_PINCH_LOWER", "pinch lower")


def test_bridge_oracles() -> None:
    gate.check_no_rational_root(1, 1, Fraction(1, 1))
    expect_err(lambda: gate.check_no_rational_root(0, 1, Fraction(1, 1)), "ERR_QUADRATIC_RATIONAL_ROOT", "root")

    w = [Fraction(i + 1, 1) for i in range(8)]
    lhs, rhs = gate.plucker_terms(w)
    gate.check_plucker_identity(lhs, rhs)
    expect_err(lambda: gate.check_plucker_identity(lhs, rhs + 1), "ERR_PLUCKER_SOS_MISMATCH", "plucker")

    P = valid_lump_matrix()
    r = Fraction(1, 4)
    s = Fraction(1, 3)
    gate.check_lumpable_rows(P, r, s)
    P_zero = [list(row) for row in P]
    P_zero[0] = [Fraction(3, 4), Fraction(0, 1), Fraction(1, 4), Fraction(0, 1)]
    gate.check_lumpable_rows(P_zero, r, s)
    st = (Fraction(3, 5), Fraction(7, 11))
    lifted = gate.block_lift(st)
    check(lifted == [st[0], st[0], st[1], st[1]], "block_lift")
    lifted = gate.chain_apply(P, lifted)
    st = gate.lump_step(r, s, st)
    gate.check_lift_matches_quotient(lifted, st)
    expect_err(
        lambda: gate.check_lift_matches_quotient([lifted[0] + 1, lifted[1], lifted[2], lifted[3]], st),
        "ERR_LUMP_EVOLUTION_DRIFT",
        "drift",
    )

    P_neg = [list(row) for row in P]
    P_neg[3][2] = Fraction(-1, 6)
    expect_err(lambda: gate.check_lumpable_rows(P_neg, r, s), "ERR_LUMP_NEGATIVE_ENTRY", "neg entry")
    for row_idx, col_idx, code in [
        (0, 0, "ERR_LUMP_ROW_A_STAY"),
        (1, 1, "ERR_LUMP_ROW_A_STAY"),
        (0, 2, "ERR_LUMP_ROW_A_EXIT"),
        (1, 3, "ERR_LUMP_ROW_A_EXIT"),
        (2, 0, "ERR_LUMP_ROW_B_EXIT"),
        (3, 1, "ERR_LUMP_ROW_B_EXIT"),
        (2, 2, "ERR_LUMP_ROW_B_STAY"),
        (3, 3, "ERR_LUMP_ROW_B_STAY"),
    ]:
        P_bad = [list(row) for row in P]
        P_bad[row_idx][col_idx] += Fraction(1, 10)
        expect_err(lambda m=P_bad: gate.check_lumpable_rows(m, r, s), code, f"lump_{row_idx}_{col_idx}")

    roots = valid_d4_roots()
    gate.check_d4_moments(roots)
    expect_err(lambda: gate.check_d4_moments(roots[:-1]), "ERR_D4_ROOT_COUNT", "d4 count")
    bad_roots = [list(v) for v in roots]
    bad_roots[0] = [2, 0, 0, 0]
    expect_err(lambda: gate.check_d4_moments(bad_roots), "ERR_D4_ANISOTROPIC", "d4 aniso")

    v0 = (Fraction(3, 1), Fraction(5, 1))
    v1 = gate.krein_boost(Fraction(2, 1), v0)
    check(v1 == (Fraction(6, 1), Fraction(5, 2)), "krein_boost")
    gate.check_krein_invariant(v0, v1)
    expect_err(lambda: gate.check_krein_invariant(v0, (Fraction(6, 1), Fraction(3, 1))), "ERR_KREIN_FORM_DRIFT", "krein")


def test_tiers_manifests_and_lean() -> None:
    check(gate.classify_axiom_profile([]) == "Tier0_PureConstructive", "empty ax")
    check(gate.classify_axiom_profile(["propext", "Quot.sound"]) == "Tier0_PureConstructive", "t0 ax")
    check(gate.classify_axiom_profile(["Classical.choice"]) == "Tier1_Classical", "t1 ax")
    check(gate.classify_axiom_profile(["sorryAx"]) == "Rejected_Unsound", "unsound ax")
    check(gate.enforce_axiom_tier(["propext", "Quot.sound"], "Tier0_PureConstructive") == "Tier0_PureConstructive", "enf t0")
    check(gate.enforce_axiom_tier(["propext", "Classical.choice", "Quot.sound"], "Tier1_Classical") == "Tier1_Classical", "enf t1")
    expect_err(lambda: gate.enforce_axiom_tier(["propext", "sorryAx"], "Tier0_PureConstructive"), "ERR_UNSOUND_AXIOM", "unsound")
    expect_err(lambda: gate.enforce_axiom_tier(["propext", "Classical.choice"], "Tier0_PureConstructive"), "ERR_TIER_CONFLATION", "confl")
    expect_err(lambda: gate.enforce_axiom_tier(["propext"], "Tier9_Bogus"), "ERR_UNKNOWN_CLAIMED_TIER", "bogus tier")

    gate.audit_tier0_lake_manifest({"version": "1.3.0", "packages": []})
    expect_err(lambda: gate.audit_tier0_lake_manifest([]), "ERR_TIER0_MANIFEST_NOT_DICT", "not dict")
    expect_err(lambda: gate.audit_tier0_lake_manifest({}), "ERR_TIER0_MANIFEST_NO_PACKAGES", "no pkgs")
    expect_err(lambda: gate.audit_tier0_lake_manifest({"packages": "bad"}), "ERR_TIER0_MANIFEST_BAD_PACKAGES", "bad pkgs")
    expect_err(lambda: gate.audit_tier0_lake_manifest({"packages": [{"name": "m"}]}), "ERR_TIER0_NONEMPTY_PACKAGES", "nonempty")

    gate.audit_tier0_lakefile('name = "ContinuumCore"\n')
    expect_err(lambda: gate.audit_tier0_lakefile('[[require]]\nname = "m"\n'), "ERR_TIER0_LAKEFILE_REQUIRES", "requires")

    revs = gate.audit_tier1_lakefile_spec(f'rev = "{_VALID_REV}"\n')
    check(revs == [_VALID_REV], "spec revs")
    expect_err(lambda: gate.audit_tier1_lakefile_spec('name = "AnalyticBridge"\n'), "ERR_TIER1_NO_REV", "no rev")
    expect_err(lambda: gate.audit_tier1_lakefile_spec('rev = "v4.36.0"\n'), "ERR_TIER1_UNPINNED_REV", "tag rev")

    gate.audit_tier1_manifest(valid_tier1_manifest(), _TC, [_VALID_REV])
    expect_err(lambda: gate.audit_tier1_manifest([], _TC, [_VALID_REV]), "ERR_TIER1_NOT_DICT", "t1 not dict")
    for field, bad_val, code in [
        ("schema", "bad", "ERR_TIER1_SCHEMA"),
        ("tier", "Tier0_PureConstructive", "ERR_TIER1_TIER"),
        ("toolchain", "leanprover/lean4:v4.11.0", "ERR_TIER1_TOOLCHAIN"),
        ("allowed_axioms", ["propext"], "ERR_TIER1_ALLOWED_AXIOMS"),
        ("forbidden_axioms", ["sorryAx"], "ERR_TIER1_FORBIDDEN_AXIOMS"),
        ("tier0_local_deps", ["../wrong"], "ERR_TIER1_LOCAL_DEPS"),
        ("pinned_revisions", {}, "ERR_TIER1_NO_PINS"),
        ("pinned_revisions", {"mathlib": "0" * 40}, "ERR_TIER1_PIN_MISMATCH"),
        ("flagship_bridges", "not_a_list", "ERR_TIER1_BRIDGES_TYPE"),
        ("flagship_bridges", ["only_one"], "ERR_TIER1_BRIDGES_COUNT"),
    ]:
        m = valid_tier1_manifest()
        m[field] = bad_val
        expect_err(lambda m=m: gate.audit_tier1_manifest(m, _TC, [_VALID_REV]), code, f"t1_{field}")
    for subk, badv, code in [
        ("tier1_imports_tier0", False, "ERR_TIER1_POLICY_T1_T0"),
        ("tier0_imports_tier1", True, "ERR_TIER1_POLICY_T0_T1"),
        ("tier0_packages_must_be_empty", False, "ERR_TIER1_POLICY_EMPTY_PKGS"),
    ]:
        m = valid_tier1_manifest()
        m["one_way_import_policy"][subk] = badv
        expect_err(lambda m=m: gate.audit_tier1_manifest(m, _TC, [_VALID_REV]), code, f"pol_{subk}")
    for subk, badv, code in [
        ("zero_vendored_third_party_code", False, "ERR_TIER1_CLEAN_ROOM_VENDORED"),
        ("zero_noncommercial_inputs", False, "ERR_TIER1_CLEAN_ROOM_NC"),
        ("license", "GPL-3.0", "ERR_TIER1_LICENSE"),
    ]:
        m = valid_tier1_manifest()
        m["clean_room_attestation"][subk] = badv
        expect_err(lambda m=m: gate.audit_tier1_manifest(m, _TC, [_VALID_REV]), code, f"cln_{subk}")

    home_probe = "-- " + "/ho" + "me/user/x\n"
    users_probe = "-- " + "/Us" + "ers/user/x\n"
    gate.audit_no_home_paths("Ok.lean", "-- clean\n")
    expect_err(lambda: gate.audit_no_home_paths("H1.lean", home_probe), "ERR_RAW_HOME_PATH", "home")
    expect_err(lambda: gate.audit_no_home_paths("H2.lean", users_probe), "ERR_RAW_HOME_PATH", "users")

    gate.audit_spdx_header("Ok.py", "# 1\n# 2\n# 3\n# 4\n# SPDX-License-Identifier: Apache-2.0\n")
    expect_err(
        lambda: gate.audit_spdx_header("Bad.py", "# 1\n# 2\n# 3\n# 4\n# 5\n# SPDX-License-Identifier: Apache-2.0\n"),
        "ERR_MISSING_SPDX",
        "spdx line 6",
    )

    lean_sample = (
        "/- outer /- inner sorry -/ still comment -/\n"
        "-- line comment admit\n"
        'def s : String := "-- /- \\" sorry"\n'
        "def c : Char := '\\''\n"
        "def not_sorry : Nat := 1\n"
        "def x' : Nat := 2\n"
    )
    stripped = gate.strip_lean_comments(lean_sample)
    check(len(stripped.splitlines()) == 6 and "sorry" not in stripped.replace("not_sorry", ""), "strip comments")
    expect_err(lambda: gate.strip_lean_comments('def s := "unclosed\n'), "ERR_LEAN_UNTERMINATED_STRING", "unterm str")
    expect_err(lambda: gate.strip_lean_comments("/- unclosed /- nested -/\n"), "ERR_LEAN_UNTERMINATED_COMMENT", "unterm cmt")

    check(gate.extract_lean_imports("import A B\nimport C\n") == ["A", "B", "C"], "extract imports")

    gate.audit_tier0_lean_source("Ok.lean", "import ContinuumCore\nimport ContinuumCore.RatQ\n" + lean_sample)
    expect_err(lambda: gate.audit_tier0_lean_source("L1.lean", "import Mathlib\n"), "ERR_TIER0_IMPORTS_TIER1_LEAK", "mathlib")
    expect_err(lambda: gate.audit_tier0_lean_source("L2.lean", "import ContinuumCoreX\n"), "ERR_TIER0_IMPORTS_TIER1_LEAK", "prefix")
    for esc in ["theorem t : False := sorry\n", "opaque f : Nat\n", "#eval 1\n", "def g := Classical.propDecidable\n"]:
        expect_err(lambda e=esc: gate.audit_tier0_lean_source("E.lean", e), "ERR_TIER0_LEAN_ESCAPE", f"esc_{esc[:6]}")

    check(gate.lean_module_name("ContinuumCore/RatQ.lean") == "ContinuumCore.RatQ", "mod name")
    expect_err(lambda: gate.lean_module_name("ContinuumCore/RatQ.txt"), "ERR_LEAN_BAD_MODULE_PATH", "bad mod")

    bridge_ok = (
        'def coreModuleNames : List String := ["ContinuumCore.A", "ContinuumCore"]\n'
        "def coreImportTable : List (List Nat) := [[], [0]]\n"
    )
    model = gate.parse_core_import_model(bridge_ok)
    check(model == {"ContinuumCore.A": [], "ContinuumCore": ["ContinuumCore.A"]}, "parse model")
    gate.check_import_graph({"ContinuumCore": ["ContinuumCore.A"], "ContinuumCore.A": []}, model)
    expect_err(
        lambda: gate.parse_core_import_model("def coreImportTable : List (List Nat) := [[]]\n"),
        "ERR_IMPORT_MODEL_MISSING",
        "no names",
    )
    expect_err(
        lambda: gate.parse_core_import_model('def coreModuleNames : List String := ["A"]\n'),
        "ERR_IMPORT_MODEL_MISSING",
        "no table",
    )
    expect_err(
        lambda: gate.parse_core_import_model(
            'def coreModuleNames : List String := ["A", "B"]\ndef coreImportTable : List (List Nat) := [[]]\n'
        ),
        "ERR_IMPORT_MODEL_SHAPE",
        "shape",
    )
    expect_err(
        lambda: gate.parse_core_import_model(
            'def coreModuleNames : List String := {}\ndef coreImportTable : List (List Nat) := []\n'
        ),
        "ERR_IMPORT_MODEL_SHAPE",
        "names non-list",
    )
    expect_err(
        lambda: gate.parse_core_import_model(
            'def coreModuleNames : List String := []\ndef coreImportTable : List (List Nat) := {}\n'
        ),
        "ERR_IMPORT_MODEL_SHAPE",
        "table non-list",
    )
    expect_err(
        lambda: gate.parse_core_import_model(
            'def coreModuleNames : List String := ["A"]\n'
            "def coreImportTable : List (List Nat) :=[[]" + " []" * 5000
        ),
        "ERR_IMPORT_MODEL_MISSING",
        "linear malformed table",
    )
    expect_err(lambda: gate.check_import_graph({"ContinuumCore": []}, model), "ERR_IMPORT_MODEL_MODULES", "mods")
    expect_err(
        lambda: gate.check_import_graph({"ContinuumCore": [], "ContinuumCore.A": []}, model),
        "ERR_IMPORT_MODEL_EDGES",
        "edges",
    )

    decls_src = (
        "namespace ContinuumCore\n"
        "section Helper\n"
        "private theorem hid : True := trivial\n"
        "protected def vis : Nat := 1\n"
        "@[simp] abbrev a1 : Nat := 2\n"
        "theorem t1 : True := trivial\n"
        "end Helper\n"
        "end ContinuumCore\n"
    )
    decls = gate.extract_public_decls("M.lean", decls_src)
    check(decls == ["ContinuumCore.vis", "ContinuumCore.a1", "ContinuumCore.t1"], f"decls={decls}")
    expect_err(lambda: gate.extract_public_decls("M.lean", "  theorem ind : True := trivial\n"), "ERR_LEAN_INDENTED_DECL", "ind")
    expect_err(lambda: gate.extract_public_decls("M.lean", "end Foo\n"), "ERR_LEAN_NAMESPACE_UNDERFLOW", "underflow")
    expect_err(lambda: gate.extract_public_decls("M.lean", "namespace Foo\nend Bar\n"), "ERR_LEAN_NAMESPACE_MISMATCH", "mismatch")
    expect_err(lambda: gate.extract_public_decls("M.lean", "namespace Foo\n"), "ERR_LEAN_NAMESPACE_UNCLOSED", "unclosed")

    ax_src = "import ContinuumCore\n#print axioms ContinuumCore.vis\n#print axioms ContinuumCore.t1\n"
    listed = gate.audit_verify_axioms_source(ax_src, ["ContinuumCore"], ["ContinuumCore.vis", "ContinuumCore.t1"])
    check(listed == ["ContinuumCore.vis", "ContinuumCore.t1"], "verify axioms source")
    expect_err(
        lambda: gate.audit_verify_axioms_source("import Mathlib\n", ["ContinuumCore"], []),
        "ERR_VERIFY_AXIOMS_BAD_IMPORT",
        "bad imp",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_source("import ContinuumCore\ndef rogue := 1\n", ["ContinuumCore"], []),
        "ERR_VERIFY_AXIOMS_UNEXPECTED_COMMAND",
        "unexp cmd",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_source(
            "import ContinuumCore\n#print axioms A\n#print axioms A\n", ["ContinuumCore"], ["A"]
        ),
        "ERR_VERIFY_AXIOMS_DUPLICATE",
        "dup ax",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_source(
            "import ContinuumCore\n#print axioms A\n", ["ContinuumCore"], ["A", "B"]
        ),
        "ERR_VERIFY_AXIOMS_MISSING_DECL",
        "miss decl",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_source(
            "import ContinuumCore\n#print axioms A\n#print axioms B\n", ["ContinuumCore"], ["A"]
        ),
        "ERR_VERIFY_AXIOMS_UNKNOWN_DECL",
        "unk decl",
    )

    gate.audit_lake_build_result(0, "Build completed successfully (12 jobs).", "")
    expect_err(lambda: gate.audit_lake_build_result(1, "", "error"), "ERR_LAKE_BUILD_FAILED", "rc=1")
    expect_err(lambda: gate.audit_lake_build_result(0, "warning: unused\nBuild completed successfully.", ""), "ERR_LAKE_BUILD_WARNINGS", "warn")
    expect_err(lambda: gate.audit_lake_build_result(0, "ok", ""), "ERR_LAKE_BUILD_NO_SUCCESS", "no success")

    sample_out = (
        "'T1' does not depend on any axioms\n"
        "'T2' depends on axioms: [propext, Quot.sound]\n"
    )
    cnt, axs = gate.audit_verify_axioms_stdout(sample_out, ["T1", "T2"], "Tier0_PureConstructive")
    check(cnt == 2 and axs == ("Quot.sound", "propext"), "verify axioms stdout")
    expect_err(
        lambda: gate.audit_verify_axioms_stdout("'T1' depends on axioms: malformed\n", ["T1"], "Tier0_PureConstructive"),
        "ERR_AXIOM_LINE_UNPARSEABLE",
        "unparseable",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_stdout("'T1' depends on axioms: []\n", ["T1"], "Tier0_PureConstructive"),
        "ERR_AXIOM_LINE_EMPTY_ENTRY",
        "empty ax list",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_stdout(
            "'T1' does not depend on any axioms\n'T1' does not depend on any axioms\n",
            ["T1"],
            "Tier0_PureConstructive",
        ),
        "ERR_AXIOM_OUTPUT_DUPLICATE",
        "dup out",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_stdout(sample_out, ["T1", "T2", "T3"], "Tier0_PureConstructive"),
        "ERR_AXIOM_OUTPUT_NAME_MISMATCH",
        "name mismatch",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_stdout(
            "'T1' depends on axioms: [Classical.choice]\n", ["T1"], "Tier0_PureConstructive"
        ),
        "ERR_TIER_CONFLATION",
        "stdout conflation",
    )


def main() -> int:
    test_intervals_and_reals()
    test_sin_steklov_and_bruhat()
    test_bridge_oracles()
    test_tiers_manifests_and_lean()
    print("PASS | continuum_core_gate adversarial & boundary suite | all guards verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
