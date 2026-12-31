"""Checks for REPORT.md.  Standard library, g++ and MPFR; about half a minute on 4 cores.

Re-checks the stored tables, repeats the third bounce of (0.9, 0.1, 30) live from the stored slice at phase 2.001 (double and 67 digits), repeats the
moving-grid failure, the injections and the start of the conformal run live, and plants errors in data, formulas and solver source."""
import copy
import json
import math
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import constraint_norm as cn  # noqa: E402
import curvature_floor as cf  # noqa: E402
import solve_third_bounce as st  # noqa: E402

START, CHECK = (os.path.join(HERE, "data", f) for f in ("start_A_400.txt", "check_A_400_2.001.txt"))
START_B, CHECK_B = (os.path.join(HERE, "data", f) for f in ("start_B_800.txt", "check_B_800_2-1e-4.txt"))


class Failed(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Failed(what)


def near(a, b, tol):
    return abs(a - b) <= tol * abs(b)


def by(run):
    return {float("%.9g" % r["d"]): r for r in run if "ric" in r and "d" in r}


def numbers(t):
    """every number the registration uses"""
    return dict(T1=t["T1"], **{"T2_%d" % i: v for i, v in enumerate(t["T2"])}, **{"T3_%d" % i: v for i, v in enumerate(t["T3"])}, T4=t["T4"], s2=t["T5"]["sigma2"],
                ric=t["T5"]["ric"], light=t["T5"]["light"], area=t["T6"]["smallest_after_2"], area19=t["T6"]["at_1_9"], T7=t["T7"]["share_ok"])


def gap(a, b, skip=()):
    """Largest relative difference.  Runs restarted at 2.001 skip "light": it is largest at phase 2, which they do not see."""
    a, b = numbers(a), numbers(b)
    return max((abs(a[k] / b[k] - 1), k) for k in b if k not in skip)


# ------------------------------------------------------------------------------------------------ formulas
FORMULAS = dict(grow=lambda k: (math.tan(.3 * math.pi) / math.tan(.2 * math.pi))**(math.sqrt(2 / 3) * k), pole=cf.pole_curvature, next=cf.next_quiet, own=cn.own,
                canonical=cn.canonical, boost=cn.boost, floor=cf.trace_floor, crossing=cf.crossing)


def formulas(F):
    k = 1 / math.sqrt(6)
    need(near(F["grow"](k), (math.cos(.2 * math.pi) / math.cos(.3 * math.pi))**(2 / 3), 1e-14) and near(F["grow"](k)**2 * F["grow"](-2 * k), 1, 1e-14), "growth factors, volume restored")
    need(near(F["grow"](k), 1.23735, 1e-5) and near(F["grow"](-2 * k), .65315, 1e-5), "registered factors")
    # |Ric3| ~ length^-2 with length |sin x|^(-1/3) tan(x/2)^(1/3)
    for x in (.3, 1., 2., 3.):
        length = lambda y: (math.tan(y / 2) / math.sin(y))**(1 / 3)
        need(near(F["pole"](1., x), (length(1e-7) / length(x))**2, 1e-10), "cos^(4/3) law from the lengths")
    x, R = F["next"](1., 30.)
    need(near(F["pole"](1., math.pi - x), R, 1e-5) and near(30. * x * x, R, 1e-12), "pole curvature meets E")
    need(F["own"]((1e-14 + 1e-12, -1e-14)) > .9 and F["canonical"](0., 1e-12, 1.) == 1e-12 and near(F["canonical"](6., 4., 10.), .5, 1e-14), "0/0 of the own-terms ratio")
    H, M = F["boost"](.3, .2, .6)
    need(near(H * H / 4 - M * M, .3**2 / 4 - .2**2, 1e-12) and not near(H * H / 4 + M * M, .3**2 / 4 + .2**2, .1), "boosts keep H^2/4 - M^2, not the sum")
    # equality for an isotropic tensor, inequality otherwise
    need(near(F["floor"](2., .5, 0.), math.sqrt(3 * 1.), 1e-14) and F["floor"](2., .5, 0.) <= math.sqrt(9 + 0 + 0) and F["floor"](1., 0., 2.) == 0, "trace floor")
    d, E = F["crossing"](.01, 1e-5, 30.)
    need(near(1e-5 * (d / .01)**(-10 / 3), 1., 1e-12) and near(E, 30. * math.sin(math.pi * d)**2, 1e-12), "saturation of the d^(-10/3) law")


# ------------------------------------------------------------------------------------------------ stored tables
def stored(d, polar):
    T = d["third_bounce"]
    ladder = [T["double_%d" % n] for n in (400, 560, 800)]
    for t in T.values():
        need(all(t["passes"].values()) and len(t["passes"]) == 7, "T1 to T7 inside the registered limits")
        need(.99 < t["T1"] < 1.01 and all(abs(a - b) < .01 for a, b in zip(t["T2"], st.K)) and all(near(a, b, .01) for a, b in zip(t["T3"], st.GROW)), "T1 to T3")
        need(t["T4"] < .01 and max(t["T5"][k] for k in ("sigma2", "ric", "light")) < 1.01 and t["T6"]["smallest_after_2"] > t["T6"]["at_1_9"] and t["T7"]["share_ok"] >= .95, "T4 to T7")
        need(max(t["constraints"][k] for k in ("ham", "mom", "canonical")) < 1e-5 and t["constraints"]["own_terms"] > .99, "constraints from 2.4 to 2.6")
    a, b = gap(ladder[1], ladder[2]), gap(ladder[0], ladder[1])
    need(max(a, b)[0] < .002, "400, 560 and 800 points agree to 0.2%% on every number (%s)" % (max(a, b),))
    c = max(gap(T["long_%d" % n], T["double_%d" % n]) for n in (400, 560, 800) if "long_%d" % n in T)
    need(c[0] < .001 and all("long_%d" % n in T for n in (400, 560, 800)), "80-bit runs from the start")
    need(gap(T["mpfr67_400_from_2.001"], ladder[0], ("light",))[0] < .001 and gap(T["mpfr67_560_from_2.001"], ladder[1], ("light",))[0] < .001, "67 digits from 2.001")
    r = [T["double_%d" % n]["T5"]["ric_abs"] for n in (800, 1200, 1600)]
    need(near(r[1] / r[0], 1.030, .005) and near(r[2] / r[1], 1.054, .005), "the loss at 1200 and 1600 points, as reported")
    m = [d["moving"]["n=%d pace=0.02 cfl=0.9" % n]["ric"] for n in (400, 560, 800)]
    need(near(m[1] / m[2] - 1, .155, .02) and m[0] > m[1] > m[2] > 1.15 * r[0], "the 15% of the moving grid")
    s = [d["moving"]["n=400 pace=0.02 cfl=%s" % c]["ric"] for c in ("0.9", "0.45", "0.225", "0.1125")]
    need(all(y > 10 * x for x, y in zip(s, s[1:])), "smaller steps make the moving grid worse")
    s = [d["moving"][k]["ric"] for k in ("n=400 pace=0.02 cfl=0.9", "n=400 pace=0.01 cfl=0.45", "n=400 pace=0.005 cfl=0.225", "n=400 pace=0.0025 cfl=0.1125")]
    need(all(y < x for x, y in zip(s, s[1:])), "not when the pace shrinks with the step")
    f = [v["ric"] for v in d["frozen_cfl"].values()]
    need(len(f) >= 8 and max(f) / min(f) < 1.02, "the frozen grid under smaller steps")
    rows = by(d["rows"]["A_double_800"])
    R = rows[.1]["ric"] / cf.pole_curvature(1., .1 * math.pi)
    off = max(abs(rows[p]["ric"] / cf.pole_curvature(R, p * math.pi) - 1) for p in (.1, .2, .3, .4, .5, .6, .7, .8, .9))
    need(off < .005, "the cos^(4/3) law")
    x = d["phase2_crossing"]
    a, b = (by(x[k])[0.] for k in ("double", "mpfr67"))
    need(all(near(a[k], b[k], 1e-11) for k in ("ric", "s2", "area")), "crossing phase 2 in double and in 67 digits")
    U = d["unresolved"]
    need(all(u["broke_down"] and u["reached"] < 0 and u["tests"] is None for u in U.values()) and len(U) == 8, "no run at E_c = 100 crosses phase 2")
    need(0 < -U["B_double_1600"]["reached"] < 1e-20 and U["C_long_2400"]["reached"] > -2e-13, "how far they get")
    for n in (400, 1600):
        need(near(U["C_long_%d" % n]["reached"], U["C_double_%d" % n]["reached"], .5), "80 bits do not move the breakdown")
    C = d["clock"]
    w = {c: {round(-math.log10(-r["d"]), 6): r["Weq"] / r["C"] for r in C[c] if r["d"] < 0} for c in "ABC"}
    need(w["A"][11.] > .5 and w["B"][11.] < .003 and w["C"][11.] < .011 and max(w["A"].values()) > .99, "the clock at 2 - 1e-11")
    g = {n: d["bridge"]["B_%d" % n] for n in (800, 1600)}
    end = g[1600][-1]
    need(end["tau"] > 5e22 and max(r["ric"] for q in g.values() for r in q) < 1.5e-4 and max(max(r["ham"], r["mom"]) for r in g[1600]) < .01, "the conformal run")
    need(near(end["C"], g[1600][0]["C"], 1.1e-3) and end["Weq"] / end["C"] < .02 and end["K_eq"] > 0, "far from the largest slice, still expanding")
    for q in g[800][1:]:                                                             # the two grids at the same clock time
        z = min(g[1600], key=lambda r: abs(math.log(r["Weq"] / q["Weq"])))
        need(near(z["ric"], q["ric"], .01), "conformal run on two grids")
    width = math.sqrt(2 / 300)
    direct = by(d["rows"]["B_double_1600"])
    for k in (-1e-6, -1e-10, -1e-14):
        r = min(d["rows"]["B_double_1600"], key=lambda r: abs(math.log(max(-r["d"], 1e-99) / -k)))
        need(.8 < r["T_eq"] * -r["d"] * math.pi / width < 3, "proper time = w/(pi d)")
    need(len(direct) > 20, "rows of the direct run")
    P = {(r["tol"], r["k"]): r for r in d["polar"]}
    need(near(P[1e-9, 7]["ric"], P[1e-11, 7]["ric"], .001) and near(P[1e-11, 7]["ric"], 2.909e-5, .003) and P[1e-11, 8]["ham"] > .05, "the polar solver to 2 - 1e-7, lost at 2 - 1e-8")
    t = cf.table(polar)
    need(len(t) == 9 and all(q["ratio"] < .5 for q in t) and all(q["exact"] >= 1 for q in t), "upper estimate and trace floor in nine cases")
    need(all(q["ratio"] > .12 for q in t if q["case"][0] >= .5), "the five charged cases reach the estimate within a factor of 8")
    return ladder, m, end, t


# ------------------------------------------------------------------------------------------------ live
def third(kind="plain", pace2=0., cfl=.9, inject=0., exe=None):
    env = dict(RS=CHECK, RSD=.001, PACE2=pace2, CFL2=cfl)
    if exe is None:
        return by(st.call(kind, START, 400, env, cfl=cfl, inject=inject, at=.3, native=False))
    p = subprocess.run([exe, START, "400", ".9", ".001", ".02", "0", ".3", ".9"], env={k: str(v) for k, v in env.items()}, capture_output=True, text=True, timeout=30)
    return by(st.rows(p.stdout))


def live(r, want):
    """a run of the third bounce against the stored one"""
    need(.9 in r, "the run gets to 2.9")
    t = st.tests(list(r.values()), 30., want["T6"]["at_1_9"] / (4 * math.pi))
    a, b = numbers(t), numbers(want)
    for k in a:
        if k == "light":                                                             # largest at phase 2, before the restart
            continue
        need(near(a[k], b[k], .003 if k == "ric" else 2e-3 if k == "T4" else 1e-5), "live run, " + k)
    need(t["constraints"]["ham"] < 4e-6 and t["constraints"]["mom"] < 1e-7 and t["T7"]["worst"] < 6e-6, "live run, constraints and T7")
    return t


def injections(L):
    need(all(x["own"] > .999 for x in L), "the own-terms ratio is near 1 whatever is injected")
    c = [x["canonical"] for x in L]
    need(c[0] < 1e-6 and all(near((y - c[0]) / x["eps"], .2402, .02) for x, y in zip(L[1:], c[1:])), "the canonical residual is linear in the injection")
    need(all(abs(x["T1"] - 1 - 4 * x["canonical"] / (1 - 2 * x["canonical"])) < 3e-6 + .002 * x["canonical"] for x in L), "T1 - 1 = 4 C/(1 - 2 C)")
    need(all(abs(x["T1"] - 1) <= 4 * x["worst"] + x["bound"] for x in L), "exact bound on T1")


def bridge():
    r = st.call("plain", START_B, 800, dict(RS=CHECK_B, RSD=-1e-4, BRIDGE=1, BSTOP=.0065, BEV=40), native=False)
    need(len(r) >= 7 and all(near(x["C"], r[0]["C"], 1e-4) and max(x["ham"], x["mom"]) < .03 and x["ric"] < 1.5e-4 for x in r), "conformal run live")
    need(r[-1]["tau"] > 1e13 and r[-1]["Weq"] / r[-1]["C"] < .006, "conformal run live: proper time and clock")
    return r


# ------------------------------------------------------------------------------------------------ planted errors
def path(*keys, f):
    def change(d):
        for k in keys[:-1]:
            d = d[k]
        d[keys[-1]] = f(d[keys[-1]])
    return change


def data_mutants():
    up, T = (lambda x: x * 1.06), "third_bounce"
    out = [("T1", path(T, "double_800", "T1", f=up)), ("T2", path(T, "double_800", "T2", 0, f=up)), ("T2 sign", path(T, "double_560", "T2", 2, f=lambda x: -x)),
           ("T3", path(T, "double_800", "T3", 2, f=up)), ("T4", path(T, "double_800", "T4", f=up)), ("T5 sigma^2", path(T, "double_560", "T5", "sigma2", f=up)),
           ("T5 Ric3", path(T, "double_800", "T5", "ric", f=up)), ("T5 Ric3 at 400", path(T, "double_400", "T5", "ric", f=up)), ("T5 light", path(T, "double_800", "T5", "light", f=up)),
           ("T6", path(T, "double_800", "T6", "smallest_after_2", f=up)), ("T6 at 1.9", path(T, "double_800", "T6", "at_1_9", f=lambda x: x * 1e9)),
           ("T7", path(T, "double_400", "T7", "share_ok", f=lambda x: .9)), ("a failed test", path(T, "double_800", "passes", "T5", f=lambda x: False)),
           ("constraint", path(T, "double_800", "constraints", "ham", f=lambda x: .1)), ("67 digits", path(T, "mpfr67_400_from_2.001", "T5", "ric", f=up)),
           ("1600 points hidden", path(T, "double_1600", "T5", "ric_abs", f=lambda x: 1.216e-5)), ("80 bits", path(T, "long_400", "T5", "ric", f=up)),
           ("moving grid", path("moving", "n=560 pace=0.02 cfl=0.9", "ric", f=lambda x: 1.44e-5)), ("moving grid, small steps", path("moving", "n=400 pace=0.02 cfl=0.225", "ric", f=lambda x: 1.2e-5)),
           ("paced grid", path("moving", "n=400 pace=0.01 cfl=0.45", "ric", f=lambda x: 1.)), ("frozen grid", path("frozen_cfl", "n=800 pace=0 cfl=0.225", "ric", f=up)),
           ("phase 2 crossing", path("phase2_crossing", "mpfr67", f=lambda v: [dict(r, ric=r["ric"] * (1 + 1e-9)) for r in v])),
           ("a claimed crossing", path("unresolved", "B_double_1600", "reached", f=lambda x: .9)), ("claimed tests", path("unresolved", "C_long_2400", "tests", f=lambda x: dict(T1=1.))),
           ("breakdown", path("unresolved", "C_long_1600", "reached", f=lambda x: x * 1e-4)), ("clock", path("clock", "B", f=lambda v: [dict(r, Weq=r["Weq"] * 10) for r in v])),
           ("conserved C", path("bridge", "B_1600", -1, "C", f=lambda x: x * 1.01)), ("conformal curvature", path("bridge", "B_1600", 5, "ric", f=lambda x: 1.)),
           ("conformal constraint", path("bridge", "B_1600", 5, "mom", f=lambda x: .5)), ("proper time", path("bridge", "B_1600", -1, "tau", f=lambda x: x * 1e-3)),
           ("rows of the bounce", path("rows", "A_double_800", f=lambda v: [dict(r, ric=r["ric"] * (1.1 if r["d"] > .45 else 1)) for r in v])),
           ("polar solver", path("polar", f=lambda v: [dict(r, ric=r["ric"] * (1.01 if r["tol"] < 1e-10 else 1)) for r in v]))]
    return out


def formula_mutants():
    F = FORMULAS
    return [("growth", dict(grow=lambda k: F["grow"](k * 1.001))), ("4/3 to 2/3", dict(pole=lambda R, x: R * math.cos(x / 2)**(2 / 3))), ("x/2 to x", dict(pole=lambda R, x: R * abs(math.cos(x))**(4 / 3))),
            ("16 to 8", dict(next=lambda R, E: ((R / E)**1.5 / 4, R**3 / (8 * E**2)))), ("own terms without modulus", dict(own=lambda t: 0.)), ("H/2 to H", dict(canonical=lambda H, M, S: math.hypot(H, M) / S)),
            ("boost sign", dict(boost=lambda H, M, v: (F["boost"](H, M, v)[0], F["boost"](H, M, -v)[1]))), ("trace floor", dict(floor=lambda s, r, E: max(s + 2 * r - E, 0))),
            ("3/10 to 1/3", dict(crossing=lambda d, s, E: (d * s**(1 / 3), E * math.sin(math.pi * d * s**(1 / 3))**2)))]


SOURCE = [("light in the lapse", "+l.bn[i]+l.bp[i]+e/2);r[i]", "+l.bn[i]+l.bp[i]+e/3);r[i]"), ("sign of K", "return -Sin(2*rate_*p)/(2*rate_);", "return Sin(2*rate_*p)/(2*rate_);"),
          ("trace term", "1+N*rho-(R)1.5*e*N)/3", "1+N*rho-(R)1.4*e*N)/3"), ("growth of the volume", "r[MU][i]=N*k*mu+u4[i]", "r[MU][i]=(R)0.99*N*k*mu+u4[i]"),
          ("curvature", "rl*rl),rho", "2*rl*rl),rho"), ("wall", "return Ec*s*s;", "return (R)1.001*Ec*s*s;"), ("rate along the slice", "N*(k/3-f[SN][i]-f[SP][i])", "N*(k/3-f[SN][i]+f[SP][i])"),
          ("Runge-Kutta", "k1[j][i]+2*k2[j][i]+2*k3[j][i]", "k1[j][i]+2*k2[j][i]+k3[j][i]")]


def source_mutant(job):
    (name, a, b), want, where = job
    s = st.read("interior.cpp")
    if s.count(a) != 1:
        return name, "not planted"
    k = [m[0] for m in SOURCE].index(name)
    f = os.path.join(where, "m%d" % k)
    with open(f + ".cpp", "w") as h:
        h.write(s.replace(a, b))
    p = subprocess.run(["g++", "-O1", "-o", f, f + ".cpp"], capture_output=True, text=True)
    if p.returncode:
        return name, "does not compile"
    try:
        live(third(exe=f), want)
    except (Failed, subprocess.TimeoutExpired):
        return name, "caught"
    return name, "MISSED"


def main():
    d = json.loads(st.read("results_third_bounce.json"))
    polar = json.loads(st.read(cf.POLAR))
    formulas(FORMULAS)
    print("formulas: growth factors %.5f %.5f %.5f, cos^(4/3) law, cubic map, normalisation, trace floor" % tuple(st.GROW))
    # the premise about float64
    need(2. - 5e-18 == 2. and 5e-18 > sys.float_info.min, "float64")
    src = st.read("data", "pr102_phase_excerpt.txt")
    need("self.phi, self.T, self.i, self.v = -2 * np.pi / self.rate" in src and "angle = lambda d: -d * np.pi / I.rate" in src, "the peer's phase is counted from 2")
    print("float64: 2 - 5e-18 rounds to 2, but the peer's variable is the distance to 2, so this is not what stops the runs")
    ladder, m, end, t = stored(d, polar)
    print("|Ric3|/E_c after phase 2, grid frozen from 2.001: %s on 400, 560, 800 points" % " ".join("%.4e" % x["T5"]["ric"] for x in ladder))
    print("   1200 and 1600 points in double: %s (round-off at the pole suspected)" % " ".join("%.3e" % d["third_bounce"]["double_%d" % n]["T5"]["ric"] for n in (1200, 1600)))
    print("   grid moving: %s, 560 against 800: %.1f%%" % (" ".join("%.3e" % (x / 30) for x in m), 100 * (m[1] / m[2] - 1)))
    print("(0.5, 0.5, 100), conformal gauge: proper time %.1e at the equator, clock W/C = %.4f, largest |Ric3| %.2e" % (end["tau"], end["Weq"] / end["C"], max(r["ric"] for r in d["bridge"]["B_1600"])))
    print("quiet stretch: |Ric3|/E(d_s) = %s" % " ".join("%.4f" % q["ratio"] for q in t))
    for kind in ("plain", "mpfr"):
        st.binary(kind, native=False)
    want = ladder[0]
    with ThreadPoolExecutor(4) as pool:
        a = pool.submit(third)
        b = pool.submit(third, "mpfr")
        c = [pool.submit(third, "plain", .02, x) for x in (.9, .45)]
        e = pool.submit(bridge)
        L = cn.ladder()
        a, b, e, c = a.result(), b.result(), e.result(), [x.result() for x in c]
    ta, tb = live(a, want), live(b, want)
    print("live, 400 points from 2.001: T1 %.5f  T2 %.5f %.5f %.5f  T3 %.5f %.5f %.5f  T4 %.2e" % (ta["T1"], *ta["T2"], *ta["T3"], ta["T4"]))
    print("   |Ric3|/E_c %.3e in double, %.3e with 67 digits" % (ta["T5"]["ric"], tb["T5"]["ric"]))
    c = [max(x["top_ric"] for x in r.values()) for r in c]
    need(c[0] > 1.5e-5 and c[1] > 1e-4, "the moving grid fails live")
    print("live, moving grid: worse with half the step (more than 10 times: %s)" % (c[1] > 10 * c[0]))
    injections(L)
    print("live, injected 1e-3: own-terms ratio %.2f, canonical %.2e, T1 - 1 = %.2e" % (L[4]["own"], L[4]["canonical"], L[4]["T1"] - 1))
    print("live, conformal gauge: proper time %.0e in %d steps, constraints below 3%%" % (e[-1]["tau"], e[-1]["b_steps"]))
    caught = 0
    for name, change in data_mutants():
        x = copy.deepcopy(d)
        change(x)
        try:
            stored(x, polar)
        except Failed:
            caught += 1
            continue
        raise Failed("planted error not caught: " + name)
    for name, change in formula_mutants():
        try:
            formulas({**FORMULAS, **change})
        except Failed:
            caught += 1
            continue
        raise Failed("planted error not caught: " + name)
    for k, f in (("own", lambda v: .1), ("canonical", lambda v: 1e-7), ("T1", lambda v: 1.)):
        x = [dict(r, **{k: f(r[k])}) for r in L]
        try:
            injections(x)
        except Failed:
            caught += 1
            continue
        raise Failed("planted error not caught: injection " + k)
    with tempfile.TemporaryDirectory() as where, ThreadPoolExecutor(4) as pool:
        got = list(pool.map(source_mutant, [(s, want, where) for s in SOURCE]))
    need(all(v == "caught" for _, v in got), "planted errors in the solver: %s" % got)
    print("planted errors caught: %d in data and formulas, %d in the solver source" % (caught, len(got)))
    print("NOT shown: T1 to T7 for (0.5, 0.5, 100) and (0.2, 0.9, 100); no run crosses phase 2 there")
    print("PASS")


if __name__ == "__main__":
    try:
        main()
    except Failed as e:
        raise SystemExit("FAILED: %s" % e)
