"""Checks for THIRD_BOUNCE_CHECK.md: charged, spinning interiors through phase 2 and the third bounce (phase 2.5) to 2.9, full equations.

The statements T1 to T7 are Ahrazzle's (THIRD_BOUNCE_PREREGISTRATION.md in #106); the solver is that of verify_quiet_stretch_spin.py.
Without arguments: (0.9, 0.1, 30) on coarse grids, about six minutes.  With "full": the registered runs, about an hour and a half on four cores.
"""
import os
import pickle
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_quiet_stretch as quiet  # noqa: E402
from verify_quiet_stretch_spin import NAMES, OTHER, STOPS, Potential, need  # noqa: E402

CASES = [(.9, .1, 30.), (.5, .5, 100.), (.2, .9, 100.)]
AFTER = [10.**-k for k in range(20, 0, -1)] + [.2, .4, .5, .6, .8, .9]     # registered: phase - 2, where values are kept
TIME = np.sqrt(2 / 3) * np.log(np.tan(.3 * np.pi) / np.tan(.2 * np.pi))   # ln(length) grows by TIME * rate from 2.4 to 2.6 (closed solution)
HOLD = 1e-3                                                           # phase - 2 from which on the points stand still
RESOLVED = CASES[:1]                                                  # cases that two grids follow to phase 2.9
K0 = np.array([1, 1, -2]) / np.sqrt(6)                                # rates of a pole that contracts along z only

COARSE = 280, 240                                                     # grids of the fast mode
RECORD = dict(T1=[1.], T2=[.4082489, .4082494, -.8164983], T3=[1.237351, 1.237342, .653152], T4=[1.2199e-8], T5=[1., 4.0498e-7, 1.4674e-7],
              T6=[2.19051e12, 44743.7], T7=[1.])                      # (0.9, 0.1, 30), second attempt, 800 points
CLOSE = dict(T1=1e-5, T2=1e-4, T3=1e-4, T4=.01, T5=.01, T6=.005, T7=1e-9)
CROSSING = {-1e-10: [1.120e-5, 2.499e-5, 4.422e-6, 3.620e-5, .7449, 1.0473e13], 0.: [2.695e-7, 1.031e-5, 4.402e-6, 3.710e-6, .6608, 4.3306e19],
            1e-5: [2.502e-6, 1.011e-5, 4.292e-6, 9.193e-6, .2724, 2.2085e12]}    # the same run: sigma^2, |Ric3|, light, magnetic, twist share, cross-section


class Third(Potential):
    """Six passengers behind the eleven fields, carried along the normals of the slices.  0 to 2: growth of the lengths along z, round the axis
    and along the slice since phase 2.4.  3 to 5, set at phase 2.5: share of the cross-section between here and the pole, and the rates sn, sp."""
    MIRROR = Potential.MIRROR + (1,) * 6

    def start(self):
        super().start()
        self.y = np.concatenate([self.y, np.zeros((6, self.g.n))])

    def old(self, y):
        return super().old(y[:11])

    def rhs(self, y, p):
        r, N, e, dt = super().rhs(y, p)
        k, go = self.K(p) / 3, [self.b * (self.g.De @ f) for f in y[11:]]
        for i, s in enumerate((y[2], y[3], -y[2] - y[3])):
            go[i] = go[i] + N * (s + k)
        return np.concatenate([r, go]), N, e, dt

    def rates(self):
        """Along the slice, round the axis, along z, divided by sqrt(E_c)."""
        sn, sp = self.y[2:4] / np.sqrt(self.Ec)
        return np.array([-sn - sp, sp, sn])

    def below(self):
        """Share of the cross-section between each point and the pole."""
        f = self.y[4] * np.exp(-self.y[0])
        up = self.g.Jp @ f
        return up / (self.g.at[0] @ (self.g.J @ f + up))

    def errors(self):
        """Largest errors of the two constraints on the slice over the largest sum of the sizes of the terms of the energy constraint; the
        same point by point; the momentum error over the sum for its own terms."""
        g, De, Do = self.g, self.g.De, self.g.Do
        y = self.old(self.y)
        la, X, sn, sp, mu, Pz, w, h, S, G, pp = y
        N, s2, tw, en, ep, bn, bp, a2, eta, dt = self.lapse(y, self.phi)
        rho, dla, E, gi, sx = en + ep + bn + bp, De @ la, self.E(self.phi), np.sqrt(dt) / mu, -sn - sp
        deta = np.exp(X) * (g.q * (De @ X) - 2 * g.x)
        ddt = a2 * (deta + 2 * eta * dla)
        R = -(Do @ ddt - ddt * (De @ mu) / mu - a2 * dla * deta) / mu**2 - eta**2 * w**2 / (2 * mu**2)
        t = gi * np.array([De @ sx, (sx - sn) * dla, .5 * (sx - sp) * deta / eta, -g.q * S * w, -2 * Pz * G / mu, -2 * pp * h / mu])
        ham, mom, size, own = abs(R + E - s2 - 2 * rho), abs(t.sum(0)), abs(R) + E + s2 + 2 * rho, abs(t).sum(0)
        return np.array([ham.max() / size.max(), mom.max() / size.max(), (ham / size).max(), (mom / size).max(), mom.max() / own.max()])


def follow(job, keep=None):
    """Two lists of rows by phase: values there, largest values and constraint errors since the last row, smallest cross-section since then.
    From phase 2.001 on the grid points move as before in the first (first attempt) and stand still in the second.  keep = a file to continue from."""
    Q, a, Ec, n, cfl = job
    I, rows, idle, began, phases = Third(n, Q, a, Ec), {}, 0, time.time(), [-1.] + [-d for d in STOPS] + AFTER
    if keep and os.path.exists(keep):
        with open(keep, "rb") as f:
            (I.y, I.phi, I.v, I.T, I.i), rows, idle = pickle.load(f)
    mark, spent = None, max([r["sec"] for r in rows.values()], default=0.)

    def to(d, rows):
        nonlocal idle, mark
        angle = d * np.pi / I.rate
        before, top, bad, low = I.i, np.zeros(5), np.zeros(5), np.inf
        while I.phi < angle:
            quiet.Interior.step(I, angle, cfl)
            need(I.i < 300 * n / cfl, "too many steps")
            if I.i % 3 == 0 or I.phi >= angle:
                m = I.measure()
                top, low = np.maximum(top, [m[k] for k in NAMES]), min(low, m["area"])
                if d > 0:
                    bad = np.maximum(bad, I.errors())
        idle = idle + 1 if I.i - before < 3 else 0
        need(m["ham"] < .5, "the constraint is lost")
        r = rows[d] = dict(here=np.array([m[k] for k in NAMES]), top=top, bad=bad, low=low, area=m["area"], ham=m["ham"], dQ=m["flux"], C=m["C"],
                           steps=I.i, sec=spent + time.time() - began, rates=I.rates()[:, -1])
        if d == .4:
            I.y[11:] = 0
            mark = I.g.at @ I.y[0], I.g.at[0] @ I.y[1] / 2
        elif d == .5:
            I.y[14:] = I.below(), I.y[2], I.y[3]
        elif d == .6:
            grow, (share, sn, sp) = I.y[[13, 12, 11]], I.y[14:]
            off = abs(grow - TIME * np.array([-sn - sp, sp, sn]) / np.sqrt(Ec)).max(0)
            part = -np.diff(np.concatenate([[1.], (share[1:] + share[:-1]) / 2, [0.]]))    # each point stands for this part of it
            r.update(growth=np.exp(grow[:, -1]), off=off.max(), fits=part[off < .02].sum(),
                     metric=max(abs(I.g.at @ (I.y[0] - I.y[11]) - mark[0]).max(), abs(I.g.at[0] @ (I.y[1] / 2 - I.y[12]) - mark[1])))
    try:
        with np.errstate(all="raise", under="ignore"):
            for d in phases:
                if d * np.pi / I.rate <= I.phi or d > HOLD or idle > 2 and -1e-3 < d < 0:    # idle: time has run out, nothing changes
                    continue
                to(d, rows)
                if keep:
                    with open(keep, "wb") as f:
                        pickle.dump(((I.y, I.phi, I.v, I.T, I.i), rows, idle), f)
            state, still = (I.y, I.phi, I.v, I.T, I.i), dict(rows)
            for run, pace in ((rows, I.pace), (still, 0.)):
                (I.y, I.phi, I.v, I.T, I.i), I.pace = state, pace
                I.y, I.v = I.y.copy(), I.v * (pace > 0)
                for d in phases:
                    if d > HOLD:
                        to(d, run)
            return rows, still, "reached the end", I.phi * I.rate / np.pi
    except (np.linalg.LinAlgError, FloatingPointError, RuntimeError) as e:
        return rows, dict(rows), str(e) or type(e).__name__, I.phi * I.rate / np.pi


def numbers(c, rows):
    """Every number that T1 to T7 use."""
    near, all_ = [r for d, r in rows.items() if .4 < d < .7], [r for d, r in rows.items() if d >= 0]
    top = np.max([r["top"] for r in all_], 0)[:3] / c[2]
    return dict(T1=np.array([max([rows[.4]["here"][0]] + [r["top"][0] for r in near]) / c[2]]), T2=rows[.5]["rates"], T3=rows[.6]["growth"], T4=rows[.5]["here"][4:],
                T5=top, T6=np.array([min(r["low"] for r in all_), rows[-.1]["area"]]), T7=np.array([rows[.6]["fits"]]))


def passes(x):
    """The limits of the registration."""
    return dict(T1=.99 <= x["T1"][0] <= 1.01, T2=(abs(x["T2"] - K0) <= .01).all(), T3=(abs(x["T3"] / np.array([1.23735, 1.23735, .65315]) - 1) <= .01).all(),
                T4=x["T4"][0] < .01, T5=(x["T5"] < 1.01).all(), T6=x["T6"][0] > x["T6"][1], T7=x["T7"][0] >= .95)


def apart(a, b):
    return max((abs(a[k] - b[k]) / np.maximum(np.maximum(abs(a[k]), abs(b[k])), 1e-300)).max() for k in a)


def judge(c, fine, coarse):
    """None if the case is unresolved, else (counts, numbers, verdicts, difference of the grids, errors)."""
    if .9 not in fine or .9 not in coarse:
        return None
    a, b = numbers(c, fine), numbers(c, coarse)
    bad = np.max([r["bad"] for run in (fine, coarse) for d, r in run.items() if .3 < d < .7], 0)
    gap = apart(a, b)
    return gap < .05 and bad[:2].max() < .05, a, passes(a), gap, bad


def made_up():
    """The limits and the counting rule on invented runs with known answers."""
    c = .9, .1, 100.

    def run(change=None, skip=()):
        rows = {d: dict(here=np.array([.01, .01, .01, .01, .001]), top=np.array([.01] * 5), bad=np.zeros(5), low=50., area=60., rates=K0.copy()) for d in [-1., -.1, 0.] + AFTER if d not in skip}
        for d, v in ((.4, 90.), (.5, 100.), (.6, 90.)):
            if d in rows:
                rows[d]["here"][0] = rows[d]["top"][0] = v
        rows[-.1]["area"] = 40.
        if .6 in rows:
            rows[.6].update(growth=np.exp(TIME * K0), fits=1.)
        if change:
            d, key, i, v = change
            if i is None:
                rows[d][key] = v
            else:
                rows[d][key][i] = v
        return rows
    counts, x, ok, gap, bad = judge(c, run(), run())
    need(counts and all(ok.values()) and gap == 0, "the rule: a run that passes everything")
    for name, change in (("T1T5", (.5, "top", 0, 101.5)), ("T2", (.5, "rates", 1, .42)), ("T2", (.5, "rates", 2, -.80)), ("T3", (.6, "growth", 0, 1.25)), ("T3", (.6, "growth", 2, .66)), ("T4", (.5, "here", 4, .011)),
                         ("T5", (.01, "top", 1, 101.5)), ("T5", (.9, "top", 2, 102.)), ("T5", (0., "top", 0, 102.)), ("T6", (.01, "low", None, 39.)), ("T7", (.6, "fits", None, .94))):
        r = judge(c, run(change), run(change))
        need(r[0] and "".join(k for k, v in r[2].items() if not v) == name, "the rule: only %s fails" % name)
    low = run((.5, "top", 0, 50.))
    low[.5]["here"][0] = 50.
    for d in (.4, .6):
        low[d]["here"][0] = low[d]["top"][0] = 45.
    need([k for k, v in judge(c, low, low)[2].items() if not v] == ["T1"], "the rule: sigma^2 stays below E")
    for i, change in enumerate(((.5, "rates", 0, .38), (.01, "top", 1, .011), (.5, "here", 4, .0011), (.1, "low", None, 47.), (.5, "bad", 0, .06), (.6, "bad", 1, .06), (.4, "bad", 0, .06))):
        need(not judge(c, run(), run(change))[0], "the rule: a case that does not count (%d)" % i)
    need(all(judge(c, run(), run(change))[0] for change in ((.5, "rates", 0, .4), (.5, "bad", 2, .9), (.5, "bad", 4, .9), (.2, "bad", 0, .9))), "the rule: a case that counts all the same")
    need(judge(c, run(), run(skip=(.9,))) is None, "the rule: unresolved")
    print("the limits and the counting rule give the known answers on invented runs")


def carried():
    """The passengers and the shares, tested in the first contraction, where the slice is uneven: two rules for the points give the same values
    at the same place of the slice."""
    seen = []
    for rule in ({}, OTHER):
        I = Third(160, .5, .5, 100., **rule)
        I.y[14] = first = I.below()
        while I.phi < -1.6 * np.pi / I.rate:                          # phase 0.4
            quiet.Interior.step(I, -1.6 * np.pi / I.rate, .9)
        share, f = I.below(), I.y[4] * np.exp(-I.y[0]) * I.g.J1 * I.g.h
        need(abs(4 * np.pi * f.sum() / I.measure()["area"] - 1) < 1e-3 and abs(share[::-1] - (np.cumsum(f[::-1]) - f[::-1] / 2) / f.sum()).max() < 1e-3, "the shares of the cross-section against a plain sum")
        seen.append([np.interp(np.linspace(.02, .98, 49), share[::-1], v[::-1]) for v in I.y[11:15]] + [abs(I.y[14] - share).max(), abs(first - I.y[14]).max()])
    a, b = seen
    off = [abs(x - y).max() / np.ptp(x) for x, y in zip(a[:4], b[:4])]
    print("carried along the normals to phase 0.4: two rules for the points differ by %.0e at most; the shares themselves moved by %.2f, the points by %.2f and %.2f" % (max(off), a[4], a[5], b[5]))
    need(max(off) < 2e-3 and a[4] > .05 and min(a[5], b[5]) > .1, "passengers that follow the normals")


def show(c, n, run):
    rows, still, why, phase = run
    last = list(still.values())[-1]
    print("%s on %d points: %s, phase %s, %d steps" % (c, n, why, "2.9" if .9 in still else "2 %+.0e" % phase, last["steps"]))


def report(c, r):
    counts, x, ok, gap, bad = r
    for k in x:
        print("    %s %s  %s" % (k, "pass" if ok[k] else "FAIL", " ".join("%.6g" % v for v in x[k])))
    print("    %s: the grids differ by %.1e; errors from 2.4 to 2.6: energy %.0e, momentum %.0e; point by point %.0e, %.0e; momentum over its own terms %.0e" % (
        ("counts" if counts else "DOES NOT COUNT", gap) + tuple(bad)), flush=True)


def sound(c, rows, charge=1e-3):
    """Checks that are not part of the registration."""
    need(rows[.6]["metric"] < 1e-6, "%s: growth along the normals against the metric itself, at the pole and at the equator" % (c,))
    late = [rows[d]["C"] for d in rows if -.002 <= d <= 1e-4]
    need(np.ptp(late) < .002 * late[0], "%s: the wave equation of alpha sqrt(eta), which the solver does not know" % (c,))
    need(rows[.5]["dQ"] < charge, "%s: the charge" % (c,))


def full():
    """The registered runs: both attempts."""
    grids = {CASES[0]: (800, 560, 400), CASES[1]: (1120, 800), CASES[2]: (1120, 800)}
    jobs = [c + (n, .9) for c in CASES for n in grids[c]]
    with Pool(4) as pool:
        runs = dict(zip(jobs, pool.imap(follow, jobs, chunksize=1)))
    for c in CASES:
        a, b = [runs[c + (n, .9)] for n in grids[c][:2]]
        for n in grids[c]:
            show(c, n, runs[c + (n, .9)])
        for i, name in enumerate(("points move all the time (first attempt)", "points stand still from phase 2.001 on (second attempt)")):
            r = judge(c, a[i], b[i])
            if r:
                print("  " + name)
                report(c, r)
                sound(c, a[i])
                need(r[0] == (i == 1) and all(r[2].values()), "%s: counts in the second attempt only, and passes" % (c,))
        need((r is None) == (c not in RESOLVED), "%s: resolved or not" % (c,))


def fast(keep=("", "")):
    """(0.9, 0.1, 30) on coarse grids against the registered runs."""
    c = CASES[0]
    with Pool(2) as pool:
        a, b = pool.starmap(follow, [(c + (n, .9), k) for n, k in zip(COARSE, keep)], chunksize=1)
    for n, r in zip(COARSE, (a, b)):
        show(c, n, r)
    r = judge(c, a[1], b[1])
    need(r is not None, "both runs reach phase 2.9")
    report(c, r)
    sound(c, a[1], .1)                                                # the charge drifts on so few points
    need(r[0] and all(r[2].values()), "T1 to T7")
    need(abs(a[1][.6]["off"] / 7.554e-6 - 1) < .02, "largest difference from the closed solution, which comes from the time steps")
    x = r[1]
    for k, v in RECORD.items():
        off = (abs(x[k] - v) / abs(np.array(v))).max()
        need(off < CLOSE[k], "%s against the registered runs (off by %.1e)" % (k, off))
    for d, v in CROSSING.items():
        off = (abs(np.append(a[1][d]["here"], a[1][d]["area"]) - v) / np.array(v)).max()
        need(off < .03, "the slice at phase 2 %+.0e against the registered runs (off by %.1e)" % (d, off))


def main():
    began = time.time()
    made_up()
    carried()
    (full if "full" in sys.argv[1:] else fast)()
    print("PASS (%.0f s)" % (time.time() - began))


if __name__ == "__main__":
    main()
