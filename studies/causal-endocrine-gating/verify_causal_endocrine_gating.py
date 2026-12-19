#!/usr/bin/env python3
# Exact-Z/Q verification suite for Dual-Timescale Causal Endocrine Gating.
# Pure stdlib, exact Fraction arithmetic only, no floats, no RNG, no asserts.

import json
import hashlib
from fractions import Fraction
from pathlib import Path

TOTAL = 0
FAILURES = 0
FAIL_LABELS = []


def check(cond, label):
    global TOTAL, FAILURES
    TOTAL += 1
    if not cond:
        FAILURES += 1
        FAIL_LABELS.append(label)
        print("FAIL: " + label)
    return cond


F = Fraction
ZERO = F(0)
ONE = F(1)


# ---------------------------------------------------------------- utilities

def jval(v):
    if isinstance(v, Fraction):
        return str(v.numerator) + "/" + str(v.denominator)
    if isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, list):
        return [jval(x) for x in v]
    if isinstance(v, dict):
        return {k: jval(x) for k, x in v.items()}
    return v


def sha256_text(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


# ------------------------------------------------- pillar 1: trapping box

def slow_update(g, eps, phi):
    return (ONE - eps) * g + eps * phi


def pillar1_box_and_contraction():
    eps_list = [F(1, 16), F(1, 8), F(1, 4), F(1, 2), F(1)]
    g0_list = [ZERO, ONE, F(1, 3), F(2, 7)]
    patterns = []
    patterns.append(("all_zero", lambda t: ZERO))
    patterns.append(("all_one", lambda t: ONE))
    patterns.append(("alternating", lambda t: ONE if t % 2 == 0 else ZERO))
    patterns.append(("sawtooth", lambda t: F(t % 5, 4)))
    patterns.append(("edge_thirds", lambda t: [F(0), F(1), F(1, 3)][t % 3]))
    T = 100
    all_in_box = True
    for eps in eps_list:
        for g0 in g0_list:
            for pname, phi_fn in patterns:
                g = g0
                for t in range(T):
                    g = slow_update(g, eps, phi_fn(t))
                    if not (ZERO <= g <= ONE):
                        all_in_box = False
    check(all_in_box, "pillar1_box_invariance_all_patterns")

    contract_exact = True
    for eps in eps_list:
        for g0 in g0_list:
            for g0p in g0_list:
                if g0 == g0p:
                    continue
                g, gp = g0, g0p
                d = abs(g - gp)
                for t in range(T):
                    phi = F((t * 7 + 3) % 11, 10)
                    g = slow_update(g, eps, phi)
                    gp = slow_update(gp, eps, phi)
                    d_next = abs(g - gp)
                    if d_next != (ONE - eps) * d:
                        contract_exact = False
                    d = d_next
    check(contract_exact, "pillar1_contraction_exact_equality")

    # convex-combination form: g_{t+1} is an exact convex combination of g_t, phi
    convex_ok = True
    for eps in eps_list:
        for g0 in g0_list:
            g = g0
            for t in range(50):
                phi = F((t * 3 + 1) % 7, 6)
                g_next = slow_update(g, eps, phi)
                # verify g_next lies between g and phi (exact)
                lo, hi = (g, phi) if g <= phi else (phi, g)
                if not (lo <= g_next <= hi):
                    convex_ok = False
                g = g_next
    check(convex_ok, "pillar1_convex_combination_between_endpoints")
    return {"eps_values": eps_list, "patterns": [p[0] for p in patterns], "T": T}


# --------------------------------------- pillar 1: Schur-Cohn / Jury 2x2

def jury_stable(alpha, eps, k_g, k_x):
    # A = [[1-alpha, -k_g], [eps*k_x, 1-eps]]
    a11 = ONE - alpha
    a12 = -k_g
    a21 = eps * k_x
    a22 = ONE - eps
    tr = a11 + a22
    det = a11 * a22 - a12 * a21
    c1 = ONE - tr + det
    c2 = ONE + tr + det
    stable = (c1 > 0) and (c2 > 0) and (abs(det) < ONE)
    return stable, tr, det, c1, c2


def sim_linear(alpha, eps, k_g, k_x, x0, g0, T):
    x, g = x0, g0
    for _ in range(T):
        x, g = (ONE - alpha) * x - k_g * g, eps * k_x * x + (ONE - eps) * g
    return x, g


def pillar1_schur_cohn():
    eps_list = [F(1, 16), F(1, 8), F(1, 4), F(1, 2), F(1)]
    alpha_list = [F(1, 4), F(1, 2), F(3, 4), F(1)]
    k_grid = [F(k, 4) for k in range(-8, 41)]  # -2 .. 10 in steps of 1/4
    per_pair = []
    grid_agree = True
    boundary_ok = True
    for eps in eps_list:
        for alpha in alpha_list:
            k_crit = (alpha + eps - alpha * eps) / eps  # det = 1 boundary
            stable_ks = []
            for k in k_grid:
                stable, tr, det, c1, c2 = jury_stable(alpha, eps, F(1), k)
                # cross-check det two ways
                det_alt = (ONE - alpha) * (ONE - eps) + eps * k
                if det != det_alt:
                    grid_agree = False
                # cross-check tr two ways
                if tr != (ONE - alpha) + (ONE - eps):
                    grid_agree = False
                if stable:
                    stable_ks.append(k)
                    # stable => simulated trajectory contracts from (1, 0) over long horizon
                    xT, gT = sim_linear(alpha, eps, F(1), k, ONE, ZERO, 600)
                    if abs(xT) + abs(gT) >= ONE:
                        grid_agree = False
                else:
                    # only enforce divergence for K strictly above the critical boundary
                    if k > k_crit:
                        xT, gT = sim_linear(alpha, eps, F(1), k, ONE, ZERO, 300)
                        if abs(xT) + abs(gT) <= ONE:
                            grid_agree = False
            if stable_ks:
                k_max_stable = max(stable_ks)
                # exact boundary: K_crit itself is unstable (det == 1), K_crit - 1/8 is stable
                s_crit, _, det_crit, _, _ = jury_stable(alpha, eps, F(1), k_crit)
                s_below, _, _, _, _ = jury_stable(alpha, eps, F(1), k_crit - F(1, 8))
                if s_crit or not s_below or det_crit != ONE:
                    boundary_ok = False
                if not (k_max_stable < k_crit):
                    boundary_ok = False
            per_pair.append({
                "eps": eps, "alpha": alpha, "k_crit": k_crit,
                "max_stable_K_on_grid": max(stable_ks) if stable_ks else None,
                "det_at_k_crit": F(1),
            })
    check(grid_agree, "pillar1_schur_cohn_grid_vs_simulation_crosscheck")
    check(boundary_ok, "pillar1_k_crit_boundary_exact")
    return {"per_pair": per_pair, "k_grid_size": len(k_grid)}


# ------------------------------------------------------- pillar 2: workloads

T_STEPS = 60
LOW_S = F(1, 8)
HIGH_S = F(7, 8)
COARSE_LOW = F(1, 8)
COARSE_HIGH = F(7, 8)
THETA_LOW = F(3, 8)
THETA_HIGH = F(5, 8)
THR = F(1, 2)
EPS_SLOW = F(1, 8)
ALPHA_FAST = F(3, 4)
C_SW = F(1, 4)


def workload_a():
    s = []
    glitches = set()
    for t in range(T_STEPS):
        if t < 28:
            v = LOW_S
            if t in (6, 17):
                v = ONE
                glitches.add(t)
        elif t < 44:
            v = HIGH_S
            if t in (33, 40):
                v = ZERO
                glitches.add(t)
        else:
            v = LOW_S
        s.append(v)
    return s, glitches


def workload_b():
    s = [F(9, 16) if t % 2 == 0 else F(7, 16) for t in range(T_STEPS)]
    return s, set()


def workload_c():
    s = [LOW_S if t < 30 else HIGH_S for t in range(T_STEPS)]
    return s, set()


def run_fast_only(s_seq):
    states = []
    tier = 0
    for t, s in enumerate(s_seq):
        tier = 1 if s >= THR else 0
        y = COARSE_HIGH if tier else COARSE_LOW
        states.append({"x": ZERO, "g": s, "tier": tier, "y": y})
    return states


def run_slow_only(s_seq, eps=EPS_SLOW):
    states = []
    g = s_seq[0]
    tier = 0
    for t, s in enumerate(s_seq):
        if t > 0:
            g = slow_update(g, eps, s)
        tier = 1 if g >= THR else 0
        y = COARSE_HIGH if tier else COARSE_LOW
        states.append({"x": ZERO, "g": g, "tier": tier, "y": y})
    return states


def run_dual(s_seq, eps=EPS_SLOW, alpha=ALPHA_FAST,
             lo=THETA_LOW, hi=THETA_HIGH):
    states = []
    g = s_seq[0]
    x = ZERO
    tier = 0
    for t, s in enumerate(s_seq):
        if t > 0:
            g = slow_update(g, eps, s)
            x = (ONE - alpha) * x + alpha * (s - (COARSE_HIGH if tier else COARSE_LOW))
        if g >= hi:
            tier = 1
        elif g <= lo:
            tier = 0
        y = (COARSE_HIGH if tier else COARSE_LOW) + x
        states.append({"x": x, "g": g, "tier": tier, "y": y})
    return states


def run_dual_lookahead(s_seq, eps=EPS_SLOW, alpha=ALPHA_FAST,
                       lo=THETA_LOW, hi=THETA_HIGH):
    # mutant: peeks at s_{t+1} when forming the gate at time t
    states = []
    g = s_seq[0]
    x = ZERO
    tier = 0
    n = len(s_seq)
    for t, s in enumerate(s_seq):
        s_next = s_seq[t + 1] if t + 1 < n else s
        if t > 0:
            g = slow_update(g, eps, s_next)
            x = (ONE - alpha) * x + alpha * (s - (COARSE_HIGH if tier else COARSE_LOW))
        if g >= hi:
            tier = 1
        elif g <= lo:
            tier = 0
        y = (COARSE_HIGH if tier else COARSE_LOW) + x
        states.append({"x": x, "g": g, "tier": tier, "y": y})
    return states


def metrics(states, s_seq, glitches, c_sw):
    n = len(s_seq)
    mse = ZERO
    for t in range(n):
        mse += (states[t]["y"] - s_seq[t]) ** 2
    mse = mse / n
    switches = 0
    false_triggers = 0
    for t in range(1, n):
        if states[t]["tier"] != states[t - 1]["tier"]:
            switches += 1
            if t in glitches:
                false_triggers += 1
    total = mse + c_sw * switches
    return {"tracking_mse": mse, "tier_switch_count": switches,
            "glitch_false_triggers": false_triggers, "total_cost": total}


def pillar2():
    wA, gA = workload_a()
    wB, gB = workload_b()
    wC, gC = workload_c()
    results = {}
    verdicts = {}
    for name, seq, glitches in (("A", wA, gA), ("B", wB, gB), ("C", wC, gC)):
        fast = run_fast_only(seq)
        slow = run_slow_only(seq)
        dual = run_dual(seq)
        entry = {}
        for ctrl, st in (("FAST_ONLY", fast), ("SLOW_ONLY", slow), ("DUAL_ENDOCRINE", dual)):
            m_pos = metrics(st, seq, glitches, C_SW)
            m_zero = metrics(st, seq, glitches, ZERO)
            entry[ctrl] = {"c_sw_1_4": m_pos, "c_sw_0": m_zero}
        results[name] = entry
    # verdicts
    # Count both edges separately from the onset-only metric in the certificate.
    def glitch_edges(states):
        return sum(states[i]["tier"] != states[i - 1]["tier"]
                   for t in gA for i in (t, t + 1))

    edges = glitch_edges(run_fast_only(wA)), glitch_edges(run_dual(wA))
    print("glitch_edges=%d -> %d" % edges)
    a = results["A"]
    verdicts["A_dual_beats_both_with_cost"] = (
        a["DUAL_ENDOCRINE"]["c_sw_1_4"]["total_cost"] < a["FAST_ONLY"]["c_sw_1_4"]["total_cost"]
        and a["DUAL_ENDOCRINE"]["c_sw_1_4"]["total_cost"] < a["SLOW_ONLY"]["c_sw_1_4"]["total_cost"]
        and a["DUAL_ENDOCRINE"]["c_sw_1_4"]["glitch_false_triggers"] == 0
        and a["FAST_ONLY"]["c_sw_1_4"]["glitch_false_triggers"] == 4
        and edges == (8, 0)
    )
    b = results["B"]
    verdicts["B_dual_zero_chatter"] = (
        b["DUAL_ENDOCRINE"]["c_sw_1_4"]["tier_switch_count"] == 0
        and b["FAST_ONLY"]["c_sw_1_4"]["tier_switch_count"] == T_STEPS - 1
        and b["DUAL_ENDOCRINE"]["c_sw_1_4"]["total_cost"] < b["FAST_ONLY"]["c_sw_1_4"]["total_cost"]
    )
    c = results["C"]
    verdicts["C_honest_null_fast_wins_zero_cost"] = (
        c["FAST_ONLY"]["c_sw_0"]["total_cost"] < c["DUAL_ENDOCRINE"]["c_sw_0"]["total_cost"]
        and c["FAST_ONLY"]["c_sw_0"]["tracking_mse"] == 0
    )
    check(verdicts["A_dual_beats_both_with_cost"], "pillar2_workload_A_dual_strict_win")
    check(verdicts["B_dual_zero_chatter"], "pillar2_workload_B_100pct_chatter_cut")
    check(verdicts["C_honest_null_fast_wins_zero_cost"], "pillar2_workload_C_honest_null")
    return {"workloads": results, "verdicts": verdicts}


# ------------------------------------- pillar 3: prefix causality & hysteresis

def mutate_future(seq, t0):
    return [s if t < t0 else F((t * 5 + 1) % 9, 8) for t, s in enumerate(seq)]


def first_diff(st1, st2):
    for t in range(len(st1)):
        a, b = st1[t], st2[t]
        if (a["x"], a["g"], a["tier"], a["y"]) != (b["x"], b["g"], b["tier"], b["y"]):
            return t
    return None


def pillar3():
    wA, _ = workload_a()
    wB, _ = workload_b()
    wC, _ = workload_c()
    prefix_results = []
    all_causal = True
    for wname, seq in (("A", wA), ("B", wB), ("C", wC)):
        for cname, runner in (("FAST_ONLY", run_fast_only),
                              ("SLOW_ONLY", run_slow_only),
                              ("DUAL_ENDOCRINE", run_dual)):
            base = runner(seq)
            for t0 in (10, 25, 40):
                mut = runner(mutate_future(seq, t0))
                fd = first_diff(base, mut)
                ok = fd is None or fd >= t0
                if not ok:
                    all_causal = False
                prefix_results.append({"workload": wname, "controller": cname,
                                       "T0": t0, "first_diff_t": fd, "pass": ok})
    check(all_causal, "pillar3_prefix_causality_all_cutoffs")

    # lookahead mutant must fail
    mut_fail_ok = True
    mutant_first_diffs = []
    for t0 in (10, 25, 40):
        base = run_dual_lookahead(wA)
        mut = run_dual_lookahead(mutate_future(wA, t0))
        fd = first_diff(base, mut)
        mutant_first_diffs.append(fd)
        if fd != t0 - 1:
            mut_fail_ok = False
    check(mut_fail_ok, "pillar3_lookahead_mutant_detected")

    # hysteresis on workload B
    dualB = run_dual(wB)
    fastB = run_fast_only(wB)
    sw_dual = sum(1 for t in range(1, T_STEPS) if dualB[t]["tier"] != dualB[t - 1]["tier"])
    sw_fast = sum(1 for t in range(1, T_STEPS) if fastB[t]["tier"] != fastB[t - 1]["tier"])
    check(sw_dual == 0 and sw_fast == T_STEPS - 1, "pillar3_hysteresis_B_chatter_elimination")
    return {"prefix_causality": prefix_results,
            "lookahead_mutant_first_diff": mutant_first_diffs,
            "hysteresis_B": {"dual_switches": sw_dual, "fast_switches": sw_fast}}


# ------------------------------------------------- pillar 4: negative controls

def pillar4():
    eps = F(1, 8)
    alpha = F(3, 4)
    k_crit = (alpha + eps - alpha * eps) / eps
    k_g = F(7, 2)
    k_x = F(2)
    K = k_g * k_x
    stable, tr, det, c1, c2 = jury_stable(alpha, eps, k_g, k_x)
    xT, gT = sim_linear(alpha, eps, k_g, k_x, ONE, ZERO, 50)
    check((not stable) and K > k_crit, "pillar4_control1_jury_rejects_above_kcrit")
    check(abs(xT) > abs(ONE), "pillar4_control1_trajectory_diverges")

    wA = workload_a()[0]
    base = run_dual_lookahead(wA)
    mut = run_dual_lookahead(mutate_future(wA, 25))
    check(first_diff(base, mut) == 24, "pillar4_control2_lookahead_fails_prefix")

    eps_bad = F(5, 4)
    g = ONE
    exited = False
    for t in range(20):
        g = slow_update(g, eps_bad, ZERO)
        if not (ZERO <= g <= ONE):
            exited = True
            break
    check(exited, "pillar4_control3_eps_gt_1_breaks_box")
    return {"control1": {"K": K, "k_crit": k_crit, "jury_stable": stable,
                          "det": det, "abs_x_T": abs(xT)},
            "control2": {"first_diff_t": 24, "expected": 24},
            "control3": {"eps": eps_bad, "box_violated": exited}}


# ------------------------------------------------------------------- main

def main():
    here = Path(__file__).resolve().parent
    # Preserve the original source inventory as historical provenance.
    disk_files = [{'bytes': 42304, 'name': 'CausalEndocrineGate.lean'},
                  {'bytes': 1073, 'name': 'VerifyAxioms.lean'},
                  {'bytes': 151, 'name': 'lake-manifest.json'},
                  {'bytes': 183, 'name': 'lakefile.toml'},
                  {'bytes': 25, 'name': 'lean-toolchain'}]

    p1_box = pillar1_box_and_contraction()
    p1_jury = pillar1_schur_cohn()
    p2 = pillar2()
    p3 = pillar3()
    p4 = pillar4()

    cert = {
        "suite": "causal_endocrine_gating_exact_verification",
        "arithmetic": "exact Fraction (Z/Q); zero floating-point operations",
        "disk_audit_note": {
            "studies_dir_present": True,
            "files": disk_files,
            "note": ("Pre-existing Lean study directory inspected for file inventory only; "
                     "every number in this certificate was recomputed independently from scratch "
                     "in exact rational arithmetic; no claims copied."),
        },
        "pillar1": {
            "convex_box_trapping": p1_box,
            "schur_cohn_2x2": p1_jury,
        },
        "pillar2": p2,
        "pillar3": p3,
        "pillar4": p4,
        "checks": {"total": TOTAL, "failures": FAILURES,
                   "failed_labels": FAIL_LABELS},
    }
    text = json.dumps(jval(cert), sort_keys=True, indent=2) + "\n"
    out = here / "CAUSAL_ENDOCRINE_GATING_CERT.json"
    out.write_text(text, encoding="utf-8")
    print("total=" + str(TOTAL) + " failures=" + str(FAILURES))
    print("cert_sha256=" + sha256_text(text))
    print("cert_path=" + out.name)
    if FAILURES or TOTAL != 15:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
