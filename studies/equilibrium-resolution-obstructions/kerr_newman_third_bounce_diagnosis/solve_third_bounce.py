"""Third bounce of the charged, spinning clock-wall interior: compile, run, collect.

python solve_third_bounce.py run CASE N [double|long|mpfr]   one constant-K run from phase 0 to 2.9, grid frozen from 2.001
python solve_third_bounce.py bridge CASE N                   conformal-gauge run from 2 - 1e-4 (needs the checkpoint of a run)
python solve_third_bounce.py collect                         results_third_bounce.json from the stored run outputs in work/
CASE is A = (0.9, 0.1, 30), B = (0.5, 0.5, 100), C = (0.2, 0.9, 100).  Units G = c = M = 1.

interior.cpp is a port of the finite-difference solver of PR 102, so it is NOT independent of that solver.  The exact Kerr-Newman start slices are stored in
data/; generating new ones needs PR 102's own code, which is not part of this study.  Everything here needs only g++ and the standard library.
"""
import json
import math
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = {"A": (.9, .1, 30.), "B": (.5, .5, 100.), "C": (.2, .9, 100.)}
FLAGS = {"double": ["-ffast-math", "-fno-finite-math-only"], "long": ["-DLONGD", "-ffast-math", "-fno-finite-math-only"],
         "plain": [], "quad": ["-DQUAD"], "mpfr": ["-DMPFR"]}
# predictions of the registration, from the closed solution a_i ~ |sin x|^(-1/3) |tan(x/2)|^(+- sqrt(2/3) k_i)
K = (1 / math.sqrt(6), 1 / math.sqrt(6), -2 / math.sqrt(6))
GROW = [(math.tan(.3 * math.pi) / math.tan(.2 * math.pi))**(math.sqrt(2 / 3) * k) for k in K]


def binary(kind="double", where="work", native=True):
    out = os.path.join(HERE, where, "interior_" + kind)
    src = os.path.join(HERE, "interior.cpp")
    if not os.path.exists(out) or os.path.getmtime(out) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(out), exist_ok=True)
        subprocess.run(["g++", "-O3", *(["-march=native"] if native else []), *FLAGS[kind], "-o", out, src, "-lquadmath", "-lmpfr", "-lgmp"], check=True)
    return out


def rows(text):
    """Rows of a run.  A row with nan or inf, or one cut off by a time-out, ends the run there."""
    out = []
    for x in text.splitlines():
        if not x.startswith("{"):
            continue
        if "nan" in x or "inf" in x or not x.endswith("}"):
            break
        out.append(json.loads(x))
    return out


def call(kind, start_file, n, env=None, cfl=.9, pace=.02, inject=0., at=0., last=.9, where="work", native=True, timeout=1500):
    """One run of the compiled solver.  A crash or a time-out is an error, not an empty result."""
    e = {"PATH": os.environ.get("PATH", ""), **{k: str(v) for k, v in (env or {}).items()}}
    p = subprocess.run([binary(kind, where, native), start_file, str(n), str(cfl), ".001", str(pace), str(inject), str(at), str(last)],
                       env=e, capture_output=True, text=True, timeout=timeout)
    if p.returncode:
        raise SystemExit("solver failed: %d %s" % (p.returncode, p.stderr))
    return rows(p.stdout)


def tests(run, Ec, area19=None):
    """T1 to T7 from the rows of a run that covers phase 2 (or 2.001) to 2.9."""
    b = {float("%.9g" % r["d"]): r for r in run if "ric" in r and "d" in r}
    if .9 not in b:
        return None
    late = [r for r in b.values() if r["d"] > 0]
    mid = [b[d] for d in (.45, .5, .55, .6)]
    top = max(late, key=lambda r: r["top_ric"])
    if area19 is None:
        area19 = b[-.1]["area"]
    out = dict(T1=max(r["top_s2"] for r in mid) / Ec, T2=[b[.5][k] for k in ("k1", "k2", "k3")], T3=[b[.6][k] for k in ("g1", "g2", "g3")],
               T4=b[.5]["share"], T5=dict(sigma2=max(r["top_s2"] for r in late) / Ec, ric=top["top_ric"] / Ec, light=max(r["top_rho"] for r in late) / Ec,
                                          ric_abs=top["top_ric"], ric_phase=2 + top["top_ric_at"], ric_theta=top["top_ric_th"]),
               T6=dict(smallest_after_2=4 * math.pi * min(r["area_min"] for r in late), at_1_9=4 * math.pi * area19),
               T7=dict(worst=b[.6]["t7_worst"], share_ok=b[.6]["t7_ok"]),
               constraints=dict(ham=max(r["top_ham"] for r in mid), mom=max(r["top_mom"] for r in mid), canonical=max(r["top_cpoint"] for r in mid),
                                own_terms=max(r["top_own"] for r in mid)))
    out["passes"] = dict(T1=.99 < out["T1"] < 1.01, T2=all(abs(x - y) < .01 for x, y in zip(out["T2"], K)),
                         T3=all(abs(x / y - 1) < .01 for x, y in zip(out["T3"], GROW)), T4=out["T4"] < .01,
                         T5=max(out["T5"][k] for k in ("sigma2", "ric", "light")) < 1.01,
                         T6=out["T6"]["smallest_after_2"] > out["T6"]["at_1_9"], T7=out["T7"]["share_ok"] >= .95)
    return out


def read(*names):
    with open(os.path.join(HERE, *names)) as f:
        return f.read()


def load(name):
    return rows(read("work", name)) if os.path.exists(os.path.join(HERE, "work", name)) else []


SHORT = ("d", "s2", "ric", "rho", "share", "area", "ham", "mom", "own", "cslice", "cpoint", "dQ", "T_eq", "Nmax", "Weq", "C", "mom_abs", "th_ric", "steps")


def slim(run):
    return [{k: r[k] for k in SHORT if k in r} for r in run if "ric" in r]


def end_of(run):
    e = run[-1] if run else {}
    b = [r for r in run if "ric" in r]
    good = [r["d"] for r in b if r["ham"] < .05]
    return dict(reached=e.get("end"), broke_down=e.get("dead"), steps=e.get("steps"), last_row_with_ham_below_5pc=good[-1] if good else None)


def good_part(b):
    """A conformal run up to where C drifts by 0.1% or a constraint error reaches 5%.  What follows is numerical breakdown."""
    out = []
    for r in b:
        if abs(r["C"] / b[0]["C"] - 1) > 1e-3 or not max(r["ham"], r["mom"]) < .05:
            break
        out.append(r)
    return out


def collect():
    if not os.path.isdir(os.path.join(HERE, "work")):
        raise SystemExit("collect needs the stored run outputs in work/, which are not shipped; results_third_bounce.json already holds them")
    out = dict(units="G = c = M = 1; phases counted from 2; areas in T6 are full cross-sections, 'area' in rows is cross-section/4 pi",
               prediction=dict(T2=K, T3=GROW), third_bounce={}, rows={}, moving={}, frozen_cfl={}, unresolved={}, polar=[])
    area19 = None
    for tag, name in [("double_%d" % n, "A_k_%d.txt" % n) for n in (400, 560, 800, 1200, 1600)] + [("long_%d" % n, "A_l_%d.txt" % n) for n in (400, 560, 800)]:
        r = load(name)
        if r and "end" in r[-1]:
            t = tests(r, 30.)
            if t:
                out["third_bounce"][tag] = t
                area19 = [x for x in r if x.get("d") == -.1 or abs(x.get("d", 9) + .1) < 1e-9][0]["area"]
            if tag in ("double_800",):
                out["rows"]["A_" + tag] = slim(r)
    for tag, name in (("mpfr67_400_from_2.001", "m_A_400_0_.9_f_m.txt"), ("mpfr67_560_from_2.001", "m_A_560_0_.9_f_m.txt"), ("quad_800_from_2.001", "m_A_800_0_.9_f_q.txt")):
        r = load(name)
        if r:
            out["third_bounce"][tag] = tests(r, 30., area19)
    for f in sorted(os.listdir(os.path.join(HERE, "work"))):                       # m_A_<n>_<pace>_<cfl>_<binary>.txt and m_<pace>_<cfl>.txt
        p = f[:-4].split("_")
        if f.startswith("m_") and (len(p) == 3 or (p[1] == "A" and p[5] in ("", "f_d", "f") and len(p) <= 7)):
            n, pace, cfl = ("400", p[1], p[2]) if len(p) == 3 else p[2:5]
            if len(p) > 6 and p[6] not in ("d",):
                continue
            b = [r for r in load(f) if "ric" in r and "top_ric" in r]
            if not b or b[-1]["d"] < .9:
                continue
            m = max(b, key=lambda r: r["top_ric"])
            out["frozen_cfl" if float(pace) == 0 else "moving"]["n=%s pace=%g cfl=%g" % (n, float(pace), float(cfl))] = dict(
                ric=m["top_ric"], phase=2 + m["top_ric_at"], theta=m["top_ric_th"], steps=b[-1]["steps"])
    for tag, name in (("B_double_400", "B_d_400_.001.txt"), ("B_double_1600", "B_d_1600.txt"), ("C_double_400", "C_d_400_.001.txt"), ("C_long_400", "C_l_400_.001.txt"),
                      ("C_double_1600", "C_d_1600.txt"), ("C_long_1600", "C_sf_l_1600.txt"), ("C_double_2400", "C_d_2400.txt"), ("C_long_2400", "C_l_2400.txt")):
        r = load(name)
        out["unresolved"][tag] = dict(end_of(r), tests=tests(r, 100.) if r else None)
        out["rows"][tag] = slim(r)
    out["clock"] = dict(A=slim(load("A_w_400.txt")), B=slim(load("B_w_400.txt")), C=slim(load("C_clock.txt")))
    out["bridge"] = {}
    for n in (800, 1600):
        b = load("bj_B_%d.txt" % n)
        good = good_part(b)
        out["bridge"]["B_%d" % n] = good[::3] + good[-1:]
    for t in ("1e-9", "1e-11"):
        out["polar"] += load("polar_%s.txt" % t)
    out["phase2_crossing"] = {k: slim(load("x_z_%s.txt" % b)) for k, b in (("double", "d"), ("mpfr67", "m"))}
    out["phase2_crossing"]["double"] = [r for r in out["phase2_crossing"]["double"] if r["d"] <= 1.1e-18]
    with open(os.path.join(HERE, "results_third_bounce.json"), "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print({k: (v["T5"]["ric_abs"], v["passes"]) for k, v in out["third_bounce"].items() if v})


def main():
    a = sys.argv[1:]
    if a[:1] == ["collect"]:
        return collect()
    if len(a) < 3 or a[0] not in ("run", "bridge") or a[1] not in CASES:
        raise SystemExit(__doc__)
    case, n = a[1], int(a[2])
    f, ck = (os.path.join(HERE, "work", "%s_%s_%d" % (k, case, n)) for k in ("start", "check"))
    if not os.path.exists(f):
        raise SystemExit("no stored start slice for case %s on %d points in work/; the shipped slices live in data/ and new ones need the code of PR 102" % (case, n))
    if a[0] == "run":
        r = call(a[3] if len(a) > 3 else "double", f, n, dict(CK=ck))
        print(json.dumps(dict(end=r[-1], tests=tests(r, CASES[case][2])), indent=1))
    else:
        for r in good_part(call("double", f, n, dict(RS=ck + "_-1e-04", RSD=-1e-4, BRIDGE=1, BSTOP=1.5, BEV=20))):
            print(json.dumps(r))


if __name__ == "__main__":
    main()
