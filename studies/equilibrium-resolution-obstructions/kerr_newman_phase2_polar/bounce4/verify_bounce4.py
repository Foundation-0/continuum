"""Independent standard-library replay of the recorded summaries and algebra.

No solver import, compiler, network or floating-point CAS. Numerical records
are checked as records. Regenerate trajectories with solver_bounce4.py.
"""

import ast
import copy
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path

HOME = Path(__file__).resolve().parent
CASES = {
    "A": [0.9, 0.1, 30],
    "B": [0.5, 0.5, 100],
    "C": [0.2, 0.9, 100],
    "D": [0.0, 0.9, 100],
    "B3": [0.5, 0.5, 3],
    "C1": [0.2, 0.9, 1],
    "D1": [0.0, 0.9, 1],
    "C03": [0.2, 0.9, 0.3],
    "D03": [0.0, 0.9, 0.3],
}
GRIDS = {
    "A": [400, 560, 800, 1120],
    "B": [1120, 1600],
    "C": [1600, 2240],
    "D": [1120, 1600],
    "B3": [560, 800, 1120],
    "C1": [800, 1120],
    "D1": [800, 1120],
    "C03": [800, 1120, 1600],
    "D03": [800, 1120, 1600],
}
CASES.update(A1=[0.9, 0.1, 1], E1=[0.2, 0.1, 1], G1=[0.2, 0.5, 1], L1=[0.2, 0.7, 1])
GRIDS.update(A1=[800, 1120], E1=[800, 1120], G1=[800, 1120, 1600], L1=[800, 1120])
LAST = {"B": -1e-30, "C": -1e-26, "D": -1e-25}
OUTCOMES = {
    "A": "PPPPPPP",
    "B3": "FPPFFPP",
    "C1": "PPPFPPF",
    "D1": "PPPFPPF",
    "C03": "FFFFFPF",
    "D03": "FFFFFPF",
}
OUTCOMES.update(A1="PPPPPPP", E1="FFFFFFF", G1="FFPPFPF", L1="PPPFPPF")
CON = ["H", "M", "self", "selfpoint", "Hpoint", "Mpoint"]
PHYS = ["sigma2", "ric", "light", "twist", "area"]
WALL = [1, 1, -2, 6, 2, -1, 2, 3, 2, 1, -1, 1, 2, 3, 1, 3, 4, 3, 128, 27, 2, 4, 3]
# Signed peak coefficients, squared normalization, Hamiltonian matter,
# Hamiltonian sign, reflection centre, lapse weights, clock sign, source
# coefficients, matching constants, cubic growth coefficient, decay powers.


class Failure(ValueError):
    pass


def need(condition, why):
    if not condition:
        raise Failure(why)


def close(x, y, why, tol=2e-11):
    need(math.isfinite(x) and math.isfinite(y) and abs(x - y) <= tol * max(abs(y), 1e-290), why)


def flat_vacuum(E, shear_squared):
    need(0 <= E <= 1 and shear_squared <= 1, "flat vacuum cap")
    need(shear_squared == E, "flat vacuum Hamiltonian")
    need((shear_squared + E / 2) * F(2, 3) == E, "flat vacuum lapse")


def proof(w):
    # Unit diagonal trace-free pole, with the negative axial branch.
    a, b, c, n, matter, sg, rc, rd, ls, le, ks, hs, hb, hd, fa, fb, ma, mb, ga, gb, kr, kl, power = map(
        F, w
    )
    need(a == b and a + b + c == 0 and c < 0 and a * a + b * b + c * c == n == 6, "LRS")
    for r, e in [(F(1, 5), F(1, 13)), (F(-1, 3), F(0)), (F(2, 7), F(1, 7))]:
        norm = 1 - sg * r - matter * e
        need(norm + 2 * e == 1 + r and norm >= 0, "signed Hamiltonian")
        need((norm - 1) ** 2 <= (abs(r) + 2 * e) ** 2, "peak perturbation")
    # The shear bound is conditional. Both sides of one occur exactly.
    need(1 - sg * F(1, 5) > 1 and 1 - matter * F(1, 5) < 1, "no unconditional cap")
    for i in range(-6, 7):
        v = F(i, 7)
        sin, cos = 2 * v / (1 + v * v), (1 - v * v) / (1 + v * v)
        E = sin * sin
        K = ks * sin * cos
        need(K * K == E * (1 - E) and ks * (1 - 2 * E) == 2 * E - 1, "dimensionless clock")
        need((ls + le) / 2 * E == F(3, 2) * E and le == 1, "lapse potential")
        # Diagonal Kasner circle, written without square roots.
        p = [-v, 1 + v, v * (1 + v)]
        p = [x / (1 + v + v * v) for x in p]
        out = [rc / rd - x for x in p]
        need(sum(out) == 1 and sum(x * x for x in out) == 1, "reflection")
        need([rc / rd - x for x in out] == p, "involution")
    # d log L / dx on the vacuum solution. k_i/sqrt(6)=a_i/6.
    for t in [F(1, 4), F(2, 3), F(5, 4), F(11)]:
        sin, cos = 2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)
        for q in (a, b, c):
            left = (-(1 / t - 2 * t / (1 + t * t)) / 3 + 2 * q / n / t) * (1 + t * t) / 2
            need(left == (-cos / 3 + q / 3) / sin, "length derivative")
    # Polynomial identity for the signed RN shear ODE, on and off shell.
    # D * constraint' = 2 s c / 3 * constraint. Coefficient dictionaries
    # index (v,s,c,e,b). No sampling of the formal variables here.
    zero = (0,) * 5

    def var(j):
        return {tuple(int(i == j) for i in range(5)): F(1)}

    def add(*args):
        p = {}
        for arg in args:
            for k, val in arg.items():
                p[k] = p.get(k, 0) + val
        return {k: val for k, val in p.items() if val}

    def mul(*args):
        p = {zero: F(1)}
        for arg in args:
            if isinstance(arg, (int, F)):
                arg = {zero: F(arg)}
            p = add(
                *(
                    {tuple(i + j for i, j in zip(u, v)): x * y}
                    for u, x in p.items()
                    for v, y in arg.items()
                )
            )
        return p

    v, s, c, e, b = [var(i) for i in range(5)]
    sc = mul(s, c)
    D = add(mul(2 / hd, v, v), mul(1 / hd, s, s), b)
    defect = add(mul(v, v), mul(-1, s, s), mul(-3, e), mul(3, b))
    U = mul(1 / hd, add(v, mul(-1, sc)))
    V = add(mul(v, sc), mul(-hs, e), mul(hb, b))
    lhs = add(mul(2, v, V), mul(-2, sc, D), mul(6, U, add(e, mul(-2, b))))
    need(lhs == mul(F(2, 3), sc, defect), "RN constraint transport")
    # Rational parametrization H+z=t, H-z=3/t. After clearing
    # denominators the matching identity has degree < 16.
    for j in range(1, 25):
        t = F(j, 4)
        H = (t + 3 / t) / 2
        z = (t - 3 / t) / 2
        need(H * H - z * z == 3, "inner radical")
        G = (H - z) / (3 * (z * z + 2))
        fp = 2 * fa / (H * (1 + t * t))
        need((1 - z * fp) * G == fp and G / (1 + z * G) == fp, "matched differential")
        need(0 < 1 - z * fp < 3, "match bound")
        need(fb + (H - z) ** 2 / 3 == 3 * (1 + 1 / (t * t)), "primitive")
        need(H / (z * z + 2) <= F(3, 2) / H, "dominant weight")
    # exp(3*integral) = 2^4. Evaluate all cube-root coefficients cubed.
    need(ma / mb == F(4, 3) and fb == 3, "outer logarithm")
    dimless3 = (F(4, 3) / fb) ** 3 * 2 ** int(ma)
    physical3 = dimless3 * F(3, 2) ** 3
    need(ga / gb == physical3 == F(128, 27), "radius coefficient")
    need((F(4, 3) * 2 / 4) * F(3, 2) == 1, "trough coefficient")
    need(power == 3 and kr == 2 and kl == 4 and kl == 2 * kr, "RN decay")
    need(F(1, 8) / (physical3**2) == F(729, 131072), "Ric coefficient cubed")
    for R in (F(2), F(5), F(61)):
        need(physical3 * R ** (3 * int(power)) > R**3, "eventual growth")
        need(
            R ** (-int(kr) * 3) < R ** (-int(kr)) and R ** (-int(kl) * 3) < R ** (-int(kl)),
            "suppression",
        )
    # Outgoing LRS forced twist. B ~ d^-1/3, T_hom ~ d^2.
    r, z = F(2, 3), F(-1, 3)
    B = 1 - 2 * r
    T = 1 + r - z
    forced = B + r - 2 + 1
    need((B, T, forced, 2 * forced - 2) == (F(-1, 3), 2, F(-2, 3), F(-10, 3)), "forced twist")
    need(1 / (T - forced) == F(3, 8), "forced coefficient")
    # Error floor in the two different denominators.
    eps, term = F(1, 10**12), F(1, 10**14)
    need(eps / (eps + 2 * term) == F(50, 51) and eps / 2 < F(1, 10**10), "momentum")
    # Polynomial coefficient cancellation in the local angular momentum law.
    # Basis terms: NMR^2 AF, NMR^2 UY, derivative of Phi RNY, derivative of NR^2 B.
    ang_matter = (F(1), F(-1), F(1), F(0))
    ang_twist = (F(4), F(-4), F(0), F(1))
    need(tuple(a - b / 4 for a, b in zip(ang_matter, ang_twist)) == (0, 0, 1, F(-1, 4)), "spin flux")
    # Conditional cap, then what happens when positive curvature is retained.
    for E in (F(0), F(1, 9), F(1, 2), F(1)):
        flat_vacuum(E, E * sum(z * z for z in map(F, w[:3])) / n)
    # Exact RN decay constants as cubed expressions, all quantities rational.
    for Q, Ec, r in [(F(9, 10), 30, 20), (F(1, 2), 100, 40), (F(1, 5), 100, 3)]:
        area = r * r
        radius_next_cubed = physical3 * (Ec * r**3) ** 3
        area_next_cubed = radius_next_cubed**2
        need(area_next_cubed == physical3**2 * Ec**6 * area**9, "RN area")
        ric_sq = F(2) / (Ec * area) ** 2
        need((ric_sq**3 / 4) ** 3 / physical3**4 == 8 / (Ec**6 * area_next_cubed**2), "RN Ricci")
        light = Q**2 / (Ec * area**2)
        need(
            (light**3 / (Ec**2 * Q**4)) ** 3 / physical3**4 == Q**6 / (Ec**3 * area_next_cubed**2),
            "RN Maxwell",
        )
    for p0 in (F(0), F(1, 3), F(2, 3)):
        need((p0 - 1) * (-1 / (1 - p0)) == 1, "CFL exponent")

    # Exact centred derivative stencil moments.
    coeff = [F(6, 7), -F(15, 56), F(5, 63), -F(1, 56), F(1, 385), -F(1, 5544)]
    for k in range(13):
        need(sum(c * (j**k - (-j) ** k) for j, c in enumerate(coeff, 1)) == int(k == 1), "D12")


def gap(x, y):
    return abs(x - y) / abs(y) if y else (0 if not x else math.inf)


def seq(v):
    return v if type(v) is list else [v]


def compare(a, b, msg):
    need(a.keys() == b.keys(), msg)
    for key in b:
        x, y = seq(a[key]), seq(b[key])
        need(len(x) == len(y), msg)
        for a1, b1 in zip(x, y):
            close(a1, b1, msg)


def decisions(T):
    k = [x / math.sqrt(6) for x in (1, 1, -2)]
    factor = math.sqrt(2 / 3) * math.log(math.tan(0.3 * math.pi) / math.tan(0.2 * math.pi))
    tests = [
        0.99 < T["T1"] < 1.01,
        max(abs(x - y) for x, y in zip(T["T2"], k)) < 0.01,
        max(gap(x, math.exp(factor * y)) for x, y in zip(T["T3"], k)) < 0.01,
        T["T4"] < 0.01,
        max(T["T5"]) < 1.01,
        T["T6"][0] > T["T6"][1],
        T["T7"][1] >= 0.95,
    ]
    return "".join("P" if ok else "F" for ok in tests)


def rows(run, origin=2):
    return {r["d"]: r for r in run["samples"] if r["origin"] == origin}


def check_run(case, run):
    q, j, ec = CASES[case]
    first = run["samples"][0]
    need(first["d"] == -2 and first["origin"] == 2 and first["steps"] == 0, "initial event")
    for label, value in (("Q", q), ("J", j)):
        close(first[label], value, "initial " + label, 2e-9)
    need(max(first["H"], first["M"]) < 1e-7, "initial constraints")
    previous = -1
    for r in run["samples"]:
        need(all(math.isfinite(x) for x in r.values()), "finite samples")
        need(r["steps"] > previous and r["Nmax"] >= r["Npole"] > 0, "chronology/lapse")
        previous = r["steps"]
        need(
            0 <= r["twist"] <= 1.0000001 and r["area"] > 0 and r["light"] >= 0 and r["ric"] > 0,
            "physical sample",
        )
        need(r["sigma2"] > 0 and (q or r["light"] == 0), "vacuum light")
        need(0 <= r["self"] <= 1.00000001 and 0 <= r["selfpoint"] <= 1.00000001, "self ratios")
        close(r["Mabs"] / r["energy_terms"], r["M"], "energy-normalized M")
        close(r["Mabs"] / r["own_terms"], r["self"], "self-normalized M")
        need(r["H"] <= r["Hpoint"] + 1e-12 and r["M"] <= r["Mpoint"] + 1e-12, "normalization order")
        sin = math.sin(math.pi * r["d"])
        need(r["Nmax"] * ec * sin * sin <= 2.02, "lapse bound")
    z = rows(run)
    if case in LAST:
        need(run["third"] is None and not run["windows"] and max(z) == LAST[case], "unresolved crossing")
        need(
            all(-(10.0**-i) in z for i in range(3, 1 + round(-math.log10(-LAST[case])))),
            "signed offsets",
        )
        return
    need(0 in z and 0.9 in z and len(run["windows"]) >= 28, "registered coverage")
    W = {r["end"]: r for r in run["windows"]}
    need(list(W) == [d for d in z if d > 0], "every positive stop")
    for end, v in W.items():
        need(v["area"] > 0 and v["area"] <= z[end]["area"] * (1 + 1e-12), "area window")
        for k in ("sigma2", "ric", "light", *CON):
            need(v[k] >= 0 and v[k] >= z[end][k] * (1 - 1e-12), "maximum window")
    mid = [W[d] for d in (0.5, 0.6)]
    check = {k: max(a[k] for a in mid) for k in CON}
    compare(check, run["third"]["constraints"], "constraint summary")
    need(max(check[k] for k in ("H", "M", "Hpoint", "Mpoint")) < 0.001, "constraint window")
    pole = z[0.5]
    a, b = pole["sp0"] / math.sqrt(ec), pole["sz0"] / math.sqrt(ec)
    allrows = [z[0], *W.values()]
    actual = dict(
        T1=max(w["sigma2"] for w in mid) / ec,
        T2=[-a - b, a, b],
        T3=run["T3"],
        T4=pole["twist"],
        T5=[max(w[k] for w in allrows) / ec for k in PHYS[:3]],
        T6=[4 * math.pi * min(w["area"] for w in allrows), 4 * math.pi * z[-0.1]["area"]],
        T7=run["T7"],
    )
    compare(actual, run["third"]["T"], "T replay")
    compare(dict(T2=run["T2"]), dict(T2=actual["T2"]), "T2 independently")
    need(len(actual["T3"]) == 3 and min(actual["T3"]) > 0 and 0 <= actual["T7"][1] <= 1, "growth")
    need(actual["T7"][0] >= 0 and (actual["T7"][0] >= 0.02 or actual["T7"][1] == 1), "T7 bound")
    need(decisions(actual) == OUTCOMES[case], "classification " + case)
    if case == "A":
        need(1 < actual["T1"] < 1.000001 and 1.20e-8 < actual["T4"] < 1.3e-8, "A budget")
        need(4e-7 < actual["T5"][1] < 4.1e-7 and 1.45e-7 < actual["T5"][2] < 1.48e-7, "A curvature")
        need(8e-8 < actual["T7"][0] < 1e-7 and check["selfpoint"] > 0.4, "A residual")
        if rows(run, 3):
            need(max(rows(run, 3)) == -1e-12, "A later stops")
    if "fourth" in run:
        late = rows(run, 3)
        need(0.9 in late and 0 in late, "fourth coverage")
        z = late[0.5]
        a, b = z["sp0"] / math.sqrt(ec), z["sz0"] / math.sqrt(ec)
        actual = dict(
            F1=z["sigma2"] / ec,
            F2=[-a - b, a, b],
            F3=z["area"] / pole["area"],
            F4=z["twist"],
            F5=z["ric"] / ec,
            F6=z["light"] / ec,
        )
        compare(actual, run["fourth"], "fourth record")
        need(
            max(z["H"], z["M"]) < 1e-4 and abs(z["J"] - j) < 0.001 and abs(z["Q"] - q) < 1e-5,
            "fourth peak",
        )
    if case in ("C03", "D03"):
        late = rows(run, 3)
        need(0 in late and 0.5 in late and 0.9 in late, "fourth coverage")
        p = late[0.5]
        need(1 < p["sigma2"] / ec < 1.003 and -0.818 < p["sz0"] / math.sqrt(ec) < -0.816, "fourth rates")
        need(p["area"] > 1000 * pole["area"] and 0.02 < p["twist"] < 0.04, "fourth area and twist")
        need(0 < p["ric"] < pole["ric"] and p["light"] <= pole["light"], "fourth suppression")
        need(
            max(p["H"], p["M"]) < 1e-6 and abs(p["Q"] - q) < 1e-5 and abs(p["J"] - j) < 0.001,
            "fourth residual",
        )


def gaps(a, b):
    return {k: [gap(x, y) for x, y in zip(seq(a[k]), seq(b[k]), strict=True)] for k in a}


def check_case(case, obj):
    need(obj["parameters"] == CASES[case], "KN parameters")
    need(sorted(map(int, obj["grids"])) == GRIDS[case], "grid set")
    ordered = [obj["grids"][str(k)] for k in GRIDS[case]]
    for run in ordered:
        check_run(case, run)
    a, b = ordered[-2:]
    if case in LAST:
        need("relative" not in obj, "no synthetic T values")
        for d in (-1e-11, -1e-17, -1e-20, LAST[case]):
            left, right = rows(a)[d], rows(b)[d]
            need(max(gap(left[k], right[k]) for k in PHYS) < 0.01, "precursor agreement")
        fine = rows(b)
        need(fine[-1e-20]["W"] / fine[-1e-20]["C"] < 0.04, "far from turnover")
        need(abs(fine[LAST[case]]["J"] - CASES[case][1]) > 0.05, "retain failed spin check")
        proj = obj["projected"]
        u, v = [proj[str(n)] for n in GRIDS[case]]
        for run, raw in zip((u, v), (a, b)):
            final = run["samples"][-1]
            need(final["d"] == (-1e-20 if case == "B" else -1e-17), "projection cutoff")
            need(len(run["repairs"]) == len(run["samples"]) - 1, "repair count")
            repair = run["repairs"][-1]
            need(
                repair["count"] > 550 and max(repair["max_relative_F"], repair["max_relative_T"]) < 1e-5,
                "projection amplitude",
            )
            for sample in run["samples"]:
                need(
                    abs(sample["Q"] - CASES[case][0]) < 1e-7
                    and abs(sample["J"] - CASES[case][1]) < 1e-6,
                    "projection",
                )
            need(max(gap(final[k], rows(raw)[final["d"]][k]) for k in PHYS) < 0.01, "projected drift")
        need(max(gap(u["samples"][-1][k], v["samples"][-1][k]) for k in PHYS) < 0.01, "projected grids")
        return
    if case == "A":
        need(all(rows(r, 3) for r in ordered), "A extension")
        for name, ns in (("fine_half", (1120, 1600)), ("quarter", (560, 800))):
            study = obj[name]
            left, right = [study["grids"][str(n)] for n in ns]
            for r in (left, right):
                check_run(case, r)
            rel = gaps(left["third"]["T"], right["third"]["T"])
            compare(study["relative"], rel, "A auxiliary refinements")
            need(max(max(x) for x in rel.values()) < 0.01, "auxiliary grid gaps")
    rel = gaps(a["third"]["T"], b["third"]["T"])
    compare(obj["relative"], rel, "independent gaps")
    need(max(max(x) for x in rel.values()) < 0.01, "strict grid test")
    half = obj["half"]
    check_run(case, half["run"])
    coarse = obj["grids"][str(half["n"])]["third"]["T"]
    timed = gaps(half["run"]["third"]["T"], coarse)
    need(max(max(x) for x in timed.values()) < 0.01, "time-step comparison")
    compare(half["relative"], timed, "time-step gaps")
    if case in ("A1", "E1", "G1", "C03", "D03"):
        fg = gaps(a["fourth"], b["fourth"])
        compare(fg, obj["fourth_relative"], "fourth gaps")
        need(max(max(x) for x in fg.values()) < 0.01, "strict fourth grid test")
    if case in ("C03", "D03"):
        nominal = obj["grids"][str(half["n"])]["fourth"]
        timed_fourth = gaps(half["run"]["fourth"], nominal)
        need(max(max(x) for x in timed_fourth.values()) < 4e-5, "fourth time comparison")
        for d in (0, 0.5, 0.9):
            x, y = rows(a, 3)[d], rows(b, 3)[d]
            need(max(gap(x[k], y[k]) for k in PHYS + ["sp0", "sz0"]) < 0.01, "fourth grid test")


def check_rn(data):
    for c in "ABC":
        q, _, ec = CASES[c]
        a, b = data[c]
        for run in (a, b):
            need(
                run["first_trough"] > q and run["v"] > 0 and run["relative_energy_defect"] < 1e-7,
                "RN branch",
            )
            prev = run["first_trough"]
            for i, values in enumerate(run["peaks"]):
                k, r, ric, light = values[:4]
                need(k == i + 2 and r > prev, "RN growth")
                close(ric, math.sqrt(2) / (r * r * ec), "RN curvature")
                close(light, (q / r**2) ** 2 / ec, "RN light")
                if k < 4:
                    need(values[4] > r, "RN next trough")
                    prev = values[4]
                if k == 4:
                    r3 = run["peaks"][1][1]
                    # The cubic law is asymptotic. The least asymptotic case is Q=.2.
                    need(abs((r / (ec * r3**3)) ** 3 / (128 / 27) - 1) < 0.05, "RN cubic regime")
        for old, new in zip(a["peaks"], b["peaks"], strict=True):
            for x, y in zip(old, new, strict=True):
                close(x, y, "RN refinement", 2e-7)


def check_peer(probes):
    for name, profile in probes.items():
        n = int(name[1:])
        rows0 = [r for r in profile if "steps" in r]
        need(len(rows0) >= 6, "probe length")
        for k, r in enumerate(rows0, 4):
            close(r["d"], 10.0**-k, "probe order")
            close(r["cell"], math.pi * r["M_pole"] / (2 * n), "proper cell size")
            close(
                r["nominal_rel_step"],
                0.9 * math.sqrt(2 / 300) / (math.pi * r["d"] * (r["time"] + r["space"])),
                "peer relative step",
            )
            need(r["Nmax"] * 100 * math.sin(math.pi * r["d"]) ** 2 < 2.01, "probe lapse")
        if name.startswith("C"):
            need(rows0[-1]["Q_error"] > 0.2 and rows0[-1]["H_from_axis"] == 0, "C pole drift")
        else:
            need(rows0[5]["nominal_rel_step"] < 0.0005, "B CFL")
    need("constraint" in probes["C800"][-1]["status"], "actual stop")
    close(probes["C800"][-1]["d"], 1e-9, "C800 stop")


def mutations(data):
    """Change inputs to the same semantic tests. No hash comparison or schema failure counts as a kill."""
    kills = {}

    def challenge(group, fn, *args):
        try:
            fn(*args)
        except Failure:
            kills[group] = kills.get(group, 0) + 1
        else:
            raise Failure("survivor in " + group)

    for j in (1, 2, 10, 10**10):
        challenge("vacuum", flat_vacuum, F(1), 1 + F(1, j))
    for i in range(len(WALL)):
        bad = WALL.copy()
        bad[i] = -bad[i] if i in (0, 1, 2, 4, 5, 10, 11) else bad[i] + 1
        challenge("algebra", proof, bad)
    for case in OUTCOMES:
        obj = data["cases"][case]
        for label in obj["relative"]:
            bad = copy.deepcopy(obj)
            bad["relative"][label][0] += 0.012
            challenge("grid", check_case, case, bad)
        run = obj["grids"][str(GRIDS[case][-1])]
        for name, target in (
            ("H", 0.1),
            ("M", 0.1),
            ("self", 1.3),
            ("sigma2", 1e6),
            ("area", 1e100),
            ("ric", 1e6),
        ):
            bad = copy.deepcopy(run)
            next(r for r in bad["windows"] if r["end"] == 0.5)[name] = target
            challenge("window", check_run, case, bad)
        for name, target in (("Mabs", 1.0), ("sp0", 1.0), ("energy_terms", 1e6), ("twist", 1.1)):
            bad = copy.deepcopy(run)
            rows(bad)[0.5][name] = target
            challenge("frame", check_run, case, bad)
    for case in ("C03", "D03"):
        run = data["cases"][case]["grids"]["1600"]
        for k, x in (("twist", 0.8), ("ric", 9), ("light", 0.5), ("area", 1.0), ("sz0", 0.4)):
            bad = copy.deepcopy(run)
            rows(bad, 3)[0.5][k] = x
            challenge("fourth", check_run, case, bad)
    for case in "ABC":
        for idx in (1, 2, 3):
            bad = copy.deepcopy(data["RN"])
            bad[case][1]["peaks"][2][idx] *= 2
            challenge("spherical", check_rn, bad)
    for name in ("C800", "C1120", "B800"):
        for field in ("cell", "nominal_rel_step"):
            bad = copy.deepcopy(data["peer"])
            bad[name][2][field] *= 1.1
            challenge("CFL", check_peer, bad)
    for case in "BCD":
        obj = data["cases"][case]
        for field in ("Q", "J"):
            bad = copy.deepcopy(obj)
            bad["projected"][str(GRIDS[case][-1])]["samples"][-1][field] += 1
            challenge("conservation", check_case, case, bad)
    need(sum(kills.values()) >= 60, "mutation coverage")
    return kills


def main():
    expected = [HOME / f"BOUNCE4_RESULTS.json.part{i:02d}" for i in range(7)]
    need(sorted(HOME.glob("BOUNCE4_RESULTS.json.part*")) == expected, "data shard inventory")
    raw = b"".join(path.read_bytes() for path in expected)
    need(hashlib.sha256(raw).hexdigest() == "73afc4a14c640cf7c165272a68f01825076b8ed08cd08538068933a495d3d866", "reassembled data hash")
    data = json.loads(raw)
    for name in ("solver_bounce4.py", "verify_bounce4.py"):
        tree = ast.parse((HOME / name).read_text())
        need(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), "bare assert")
    proof(WALL)
    need(data["cases"].keys() == CASES.keys(), "coverage")
    for name in CASES:
        obj = data["cases"][name]
        check_case(name, obj)
        if name in OUTCOMES:
            worst = max(max(seq0) for seq0 in obj["relative"].values())
            print(f"{name:3s} {OUTCOMES[name]}  largest relative grid gap {worst:.7g}")
        else:
            print(f"{name:3s} unresolved  last signed offset {LAST[name]:g}")
    check_peer(data["peer"])
    check_rn(data["RN"])

    def T(key):
        return data["cases"][key]["grids"][str(GRIDS[key][-1])]["third"]["T"]

    need(T("A1")["T4"] < 1e-6 and T("E1")["T4"] > 0.5, "matched controls")
    need(T("G1")["T4"] < 0.01 and 0.07 < T("C1")["T4"] < T("L1")["T4"] < 0.1, "twist variation")
    need(T("D1")["T5"][1] > 45 * T("C1")["T5"][1], "Ricci difference")
    print("Exact identities and numerical record checks passed")
    counts = mutations(data)
    print(" ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    print(f"Mutations {sum(counts.values())} killed, 0 survivors")
    print("Data SHA-256", hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
