"""Checks for section 4 of THIRD_BOUNCE_CHECK.md: Ahrazzle's controls with a weaker wall at the third bounce (T1 to T7) and the fourth (F1 to F6).

The statements and the numbers THIRD and FOURTH are Ahrazzle's (bounce-4 report in #106); the solver is that of verify_third_bounce.py.
At the third bounce the points stand still from phase 2.001 on.  Towards the fourth they move until phase 3.001 and then stand still, and the
solver leaves out its correction at the pole.  280 and 400 points, about three minutes on four cores.
With "rows": Ahrazzle's prediction rows 1, 2 and 4 for the wall 0.31 (fourth-bounce replication in #106), 448 and 608 points, a few minutes.
"""
import os
import pickle
import sys
import tempfile
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_quiet_stretch as quiet  # noqa: E402
from verify_third_bounce import NAMES, Third, apart, follow, need, numbers, passes  # noqa: E402

CONTROLS = dict(A1=(.9, .1, 1.), C03=(.2, .9, .3), D03=(0., .9, .3), C1=(.2, .9, 1.), D1=(0., .9, 1.))
GRIDS = 400, 280
THIRD = dict(                                                         # T1; T2; T3; T4; T5: |Ric3|, light; T6; T7: share
    A1=[1.00610, .409154, .409154, -.818308, 1.23715, 1.23715, .653401, 7.639e-7, .018415, .003497, 969.147, 224.115, 1.],
    C1=[1.00442, .409149, .409150, -.818299, 1.23696, 1.23696, .653591, .077613, .0173346, .150914, 71166586., 2142.75, .75758],
    D1=[1.00247, .408080, .408090, -.816170, 1.23738, 1.23739, .653114, .075711, .862904, 0., 36658305., 1893.99, .85313],
    C03=[1.21340, .363702, .363702, -.727405, 1.24679, 1.24679, .642225, .043684, 1.02685, .233659, 969.079, 335.377, .17522],
    D03=[1.5528, .354576, .354576, -.709152, 1.24945, 1.24945, .639308, .062458, 1.5857, 0., 779.008, 297.013, .15083])
FAIL = dict(A1="", C1="T4 T7", D1="T4 T7", C03="T1 T2 T3 T4 T5 T7", D03="T1 T2 T3 T4 T5 T7")
FOURTH = dict(                                                        # F1; F2: along z, round the axis, along the slice; F3; F4; F5; F6
    A1=[1.00003, .408255, .408255, -.816510, 131978., 1.73931e-7, 3.27452e-5, 1.6299e-4],
    C03=[1.00183, .408460, .408458, -.816918, 2408.01, .0328581, .214772, .0637155],
    D03=[1.00239, .408441, .408438, -.816879, 1258.68, .0281292, .177277, 0.])
NAMED = "F1 F2 F2 F2 F3 F4 F5 F6".split()


def on(job):
    """Rows up to 2.9 as in verify_third_bounce.py with the points at rest, and the way from the state at 2.001 to phase 3.9."""
    name, n = job
    c = CONTROLS[name]
    with tempfile.TemporaryDirectory() as d:
        file = os.path.join(d, "state")
        _, rows, why, _ = follow(c + (n, .9), file)
        need(why == "reached the end", "%s: phase 2.9" % name)
        with open(file, "rb") as f:
            state = pickle.load(f)[0]
    I, late = Third(n, *c), {}
    I.y, I.phi, I.v, I.T, I.i = state
    I.y[11:], I.tip = 0, 0.
    with np.errstate(all="raise", under="ignore"):
        for d in (.5, 1.001, 1.4, 1.5, 1.6, 1.9) if name in FOURTH else ():
            bad = np.zeros(2)
            if d > 1.001:
                I.pace, I.v = 0., I.v * 0
            while I.phi < d * np.pi / I.rate:
                quiet.Interior.step(I, d * np.pi / I.rate, .9)
                if I.i % 3 == 0 or I.phi >= d * np.pi / I.rate:
                    bad = np.maximum(bad, I.errors()[:2])
            m = I.measure()
            late[d] = dict(here=np.array([m[k] for k in NAMES]), area=m["area"], rates=I.rates()[:, -1], bad=bad, dQ=m["flux"])
    return rows, late


def fourth(c, late):
    a, b = late[1.5], late[.5]
    return np.array([a["here"][0] / c[2], *a["rates"], a["area"] / b["area"], a["here"][4], a["here"][1] / c[2], a["here"][2] / c[2]])


def off(a, b):
    """largest relative difference; numbers that ought to be 0 count as they are"""
    a, b = np.array(a), np.array(b)
    return (abs(a - b) / np.where(b == 0, 1., abs(b))).max()


ROWS = dict(C031=(.2, .9, .31), D031=(0., .9, .31))


def rows():
    """rows 1 (F4 of C031), 2 (F5 of D031) and 4 (T7 of C031), with the conditions set for them.  The spin is built into the solver, so its
    error is not measured"""
    CONTROLS.update(ROWS)
    FOURTH.update(dict.fromkeys(ROWS))
    grids = 448, 608
    with Pool(4) as pool:
        r = pool.map(on, [(name, n) for name in ROWS for n in grids], chunksize=1)
    c, d = [fourth(ROWS["C031"], q[1]) for q in r[:2]], [fourth(ROWS["D031"], q[1]) for q in r[2:]]
    share = [numbers(ROWS["C031"], q[0])["T7"][0] for q in r[:2]]
    bad = max(v["bad"][:2].max() for q in r for run in q for v in run.values())
    charge = max(max(v["dQ"] for v in run.values()) for q in r for run in q)
    print("both constraint errors at most %.1e, charge error at most %.1e" % (bad, charge))
    for name, x, low, high in (("1: F4 of C031", [v[5] for v in c], .015, .06), ("2: F5 of D031", [v[6] for v in d], .08, .4), ("4: T7 of C031", share, .08, .5)):
        print("row %s: %.6f on %d points, %.6f on %d; band %g to %g" % (name, x[0], grids[0], x[1], grids[1], low, high))
        need(all(low <= v <= high for v in x) and off(x[:1], x[1:]) < .05 and bad < .05 and charge < .005, "row " + name)


def main():
    began = time.time()
    if "rows" in sys.argv:
        rows()
        return print("PASS (%.0f s)" % (time.time() - began))
    jobs = [(name, n) for name in CONTROLS for n in GRIDS]
    with Pool(4) as pool:
        runs = dict(zip(jobs, pool.map(on, jobs[::-1], chunksize=1)[::-1]))
    for name, c in CONTROLS.items():
        (r, late), (r2, late2) = [runs[name, n] for n in GRIDS]
        x, y = numbers(c, r), numbers(c, r2)
        ok, v = passes(x), np.concatenate([x["T1"], x["T2"], x["T3"], x["T4"], x["T5"][1:], x["T6"], x["T7"]])
        fails = " ".join(k for k, q in ok.items() if not q)
        bad = max(q["bad"][:2].max() for run in (r, r2) for d, q in run.items() if .3 < d < .7)
        print("%s = %s on %d and %d points, third bounce: %s" % (name, c, *GRIDS, " ".join("%.6g" % q for q in v)))
        most = off(v[:-1], THIRD[name][:-1]), abs(v[-1] - THIRD[name][-1])
        print("    off from Ahrazzle's by %.1e, T7 share by %.1e; grids %.1e; constraints %.0e; fails: %s" % (*most, apart(x, y), bad, fails or "none"))
        need(most[0] < .01 and most[1] < .005 and fails == FAIL[name] and bad < 1e-3, "%s at the third bounce" % name)
        if name not in FOURTH:
            continue
        v, w = fourth(c, late), fourth(c, late2)
        bad = max(q["bad"].max() for run in (late, late2) for d, q in run.items() if 1.3 < d < 1.7)
        print("    fourth bounce: %s" % " ".join("%.6g" % q for q in v))
        print("    off from Ahrazzle's by %.1e, most in %s; grids %.1e; constraints from 3.4 to 3.6: %.0e" % (off(v, FOURTH[name]), NAMED[np.argmax([off([p], [q]) for p, q in zip(v, FOURTH[name])])], off(w, v), bad), flush=True)
        need(off(v, FOURTH[name]) < .01 and off(w, v) < .05 and bad < .05, "%s at the fourth bounce" % name)
    print("PASS (%.0f s)" % (time.time() - began))


if __name__ == "__main__":
    main()
