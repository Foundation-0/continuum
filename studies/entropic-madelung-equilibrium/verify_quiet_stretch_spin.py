"""Checks for QUIET_STRETCH_SPIN.md: the interiors of CHARGE_AND_SPIN.md from phase 1.9 to 2, full equations.

The solver is that of verify_quiet_stretch.py with another variable for the twist, which makes the total spin J exact.
Without arguments: all nine cases on coarse grids, as far as those hold; about two minutes on four cores.  With "full": the registered runs, about two hours.
"""
import os
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_quiet_stretch as quiet  # noqa: E402
from verify_charge_and_spin import CASES, OTHER, Spinning, need  # noqa: E402


class Potential(Spinning):
    """The same interior with the twist carried by the potential of the spin density.  With A = A_phi/q in y[7] and Z in y[8]

        mu q S + 2 q Pz A = d/dc [ -2 J (3 c - c^3)/2 + q^2 Z ],

    and the equations make its time derivative a total derivative that vanishes at both ends.  So J is a constant of the solver."""
    MIRROR = 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1

    def start(self):
        I = Spinning(self.g.n, self.Q, self.a, self.Ec)              # the start in the old variables, with its checks
        self.y, self.phi, self.T, self.i, self.v = I.y, I.phi, I.T, I.i, I.v
        g, (mu, Pz, S) = self.g, self.y[[4, 5, 8]]
        A = I.spin()[1] / g.q
        self.J = -self.total(g.q * (mu * S + 2 * Pz * A)) / 2
        self.y[8] = -(g.Jp @ (g.q * (mu * S + 2 * Pz * A + 3 * self.J))) / g.q**2
        self.y[7] = A

    def old(self, y):
        """The fields of verify_quiet_stretch.py."""
        g, y = self.g, y.copy()
        Z, A = y[8], y[7]
        y[8] = (-3 * self.J + (g.raw(g.J1**3 * Z, -1, -1) - g.x * g.q * Z) / g.q - 2 * y[5] * A) / y[4]
        y[7] = g.q * (g.De @ A) - 2 * g.x * A
        return y

    def Dw(self, f):
        return self.g.Do @ f

    def Ds(self, f):
        return self.g.De @ f

    def rhs(self, y, p):
        g, A = self.g, y[7]
        f = self.old(y)
        r, N, e, dt = super().rhs(f, p)
        mu, Pz, w, S, G, pp = f[[4, 5, 6, 8, 9, 10]]
        F, eX = N / mu, np.exp(f[1])
        r[7] = F * eX * pp + self.b * (g.De @ A - 2 * g.x / g.q * A)
        r[8] = F * eX * (.5 * eX * w + 2 * A * G) + self.b / g.q * (mu * S + 2 * Pz * A)
        return r, N, e, dt

    def swap(name):                                                 # these work with the old fields
        def method(self, *a):
            y, self.y = self.y, self.old(self.y)
            try:
                return getattr(super(Potential, self), name)(*a)
            finally:
                self.y = y
        return method
    drift, measure = swap("drift"), swap("measure")


NAMES = "s2 ric rho mag share".split()
STOPS = [.1, .05, .02, .01, .005, .002] + [10.**-k for k in range(3, 41)] + [0.]    # 2 - phase, where values are kept
LIST = [.1, .01] + STOPS[6:]                                         # registered: where the runs are compared

RECORD = {                                                           # registered runs, finest grid, where the coarse grids of the fast mode still hold
    (0.9, 0.1, 30.0): (1e-05, [1.439e-05, 3.034e-05, 4.332e-06, 4.418e-05, 0.779]),
    (0.9, 0.1, 100.0): (1e-05, [1.158e-06, 2.125e-06, 7.153e-08, 2.858e-06, 0.8751]),
    (0.5, 0.5, 30.0): (1e-05, [0.004904, 0.008632, 0.0003148, 0.01245, 0.9382]),
    (0.5, 0.5, 100.0): (1e-05, [7.429e-05, 0.0001261, 1.191e-06, 0.0001807, 0.978]),
    (0.5, 0.5, 300.0): (0.001, [0.002961, 0.002919, 0.0007126, 0.002508, 0.002251]),
    (0.2, 0.9, 30.0): (0.01, [0.0296, 0.02904, 0.008163, 0.02415, 0.003472]),
    (0.2, 0.9, 100.0): (0.1, [9.549, 2.581, 0.1844, 3.638, 7.625e-07]),
    (0., 0.6, 30.0): (0.01, [0.03436, 0.06788, 0, 0.04774, 0.6285]),
    (0., 0.6, 100.0): (0.1, [9.551, 5.357, 0, 4.654, 5.451e-06])}


def follow(job):
    """rule: 0 = the potential, 1 = the same with another rule for the points, 2 = the old variables.  Largest values up to phases 1 and 1.9, then a row at every 2 - phase = d: values there, largest since the last row, area, errors."""
    Q, a, Ec, n, cfl, rule, last = job
    I, rows, idle = (Spinning if rule == 2 else Potential)(n, Q, a, Ec, **(OTHER if rule == 1 else {})), [], 0
    angle = lambda d: -d * np.pi / I.rate
    began, dJ, dQ = time.time(), 0., 0.
    try:
        with np.errstate(all="raise", under="ignore"):
            for d in [1.] + [d for d in STOPS if d >= last]:
                if idle > 2 and d:                                   # time has run out: nothing changes any more
                    continue
                before, top = I.i, np.zeros(5)
                while I.phi < angle(d):
                    quiet.Interior.step(I, angle(d), cfl)     # with its own limit on the steps, below
                    if I.i % 3 == 0 or I.phi >= angle(d):
                        m = I.measure()
                        top = np.maximum(top, [m[k] for k in NAMES])
                        dQ = max(dQ, m["flux"])
                        if rule == 2:
                            dJ = max(dJ, abs(I.spin()[0] / a - 1))
                idle = idle + 1 if I.i - before < 3 else 0
                if not m["ham"] < .5 or I.i > 108 * n / cfl:
                    break
                rows.append(dict(d=d, here=[m[k] for k in NAMES], top=list(top), area=m["area"], ham=m["ham"], C=m["C"], dJ=dJ, dQ=dQ,
                                 T=(I.T[0], I.T[1]), stretch=m["stretch"], steps=I.i, sec=time.time() - began))
    except (np.linalg.LinAlgError, FloatingPointError):
        pass
    return rows


FLOOR = 1e-6                                                         # registered: a curvature below E_c/10^6 counts as E_c/10^6


def value(c, row, floor):
    """The curvatures at a phase and the twist share."""
    v = np.array(row["here"])
    return np.append(np.maximum(v[:4], floor * c[2]), v[4])


def apart(x, y):
    return (abs(x - y) / np.maximum(y, 1e-300)).max()


def reached(c, pairs, floor=FLOOR, first=.1):
    """The phases that count: there and at all earlier ones the pairs of runs agree to 5%.  Where a run found time frozen it has no rows
    until the end, so those phases are left out."""
    pairs = [[{r["d"]: r for r in run} for run in pair] for pair in pairs]
    good, worst = [], 0.
    for d in [d for d in LIST if d <= first and any(d in run for pair in pairs for run in pair)]:
        if not all(d in run for pair in pairs for run in pair):
            if all(0. in run or d in run for pair in pairs for run in pair):
                continue
            break
        gap = max(apart(value(c, a[d], floor), value(c, b[d], floor)) for a, b in pairs)
        if gap > .05:
            break
        good.append(d)
        worst = max(worst, gap)
    return good, worst


def later(pairs):
    """Not the registered rule: the last phase where the pairs agree to 5%, small values included, and the phases before where they do not."""
    pairs = [[{r["d"]: r for r in run} for run in pair] for pair in pairs]
    both = [d for d in LIST if all(d in run for pair in pairs for run in pair)]
    off = [d for d in both if max(apart(np.array(a[d]["here"]), np.array(b[d]["here"])) for a, b in pairs) > .05]
    last = min(d for d in both if d not in off)
    return last, [d for d in off if d > last]


def judge(c, best, pairs, until=None):
    """What holds until the last phase that counts, or until the one given."""
    good, worst = reached(c, pairs)
    counts = bool(good)                                              # if not: outside the registered rule, from phase 1.99 on
    if not counts:
        good, worst = reached(c, pairs, first=.01)
    rows = {r["d"]: r for r in best}
    if until is not None:
        good = [d for d in LIST if d in rows and d >= until]
    end, late = good[-1], [r for r in best if good[-1] <= r["d"] < .1]
    before = np.max([r["top"] for r in best[:2]], 0)                 # since the start; best[1] is phase 1 to 1.9
    after = np.max([r["top"] for r in late], 0) if late else np.zeros(5)
    C = np.array([rows[d]["C"] for d in good if d <= .002])
    size = rows[end]["here"][1] * rows[end]["area"] / (4 * np.pi)
    strict = reached(c, pairs, 0., .1 if counts else .01)[0]
    exact = [d for d in good if rows[d]["dQ"] < .001]                # J is exact by construction
    return dict(counts=counts, end=end, strict=strict[-1] if strict else 1., charge=exact[-1] if exact else 1., here=np.array(rows[end]["here"]), before=before, since1=np.array(best[1]["top"]), after=after, share=after[4], size=size,
                A=after[:4].max() < c[2], B=(after[:4] <= before[:4]).all(), B1=(after[:4] <= np.array(best[1]["top"])[:4]).all(), C=after[4] > .5,
                worst=worst, ham=max(r["ham"] for r in best if r["d"] >= end), Q=rows[end]["dQ"], wave=np.ptp(C) / C[0] if len(C) else 0.,
                T=rows[end]["T"], stretch=rows[end]["stretch"], steps=rows[end]["steps"], area=rows[end]["area"])


def made_up():
    """The registered rule on invented runs with known answers."""
    c = .5, .5, 100.

    def run(change=lambda d: 1., phases=[1.] + STOPS, size=.01, light=1.):
        return [dict(d=d, here=[size * change(d)] * 2 + [size * light * change(d), size * change(d), .8 if d < 2e-4 else .3], ham=0., C=1., dQ=0., dJ=0.,
                     top=[50. if d == 1. else 9. if d == .05 else .01] * 4 + [.8 if d < 2e-4 else .3], area=8 * np.pi, T=(0, 0), stretch=1., steps=1) for d in phases]
    good = run()
    short = [d for d in [1.] + STOPS if d > 5e-6]
    for name, other, end in (
            ("6% off from 2 - 1e-7 on", run(lambda d: 1.06 if d < 2e-7 else 1.), 1e-6), ("4% off", run(lambda d: 1.04), 0.),
            ("off at 2 - 1e-6 only", run(lambda d: 2. if d == 1e-6 else 1.), 1e-5), ("breaks off", run(phases=short), 1e-5),
            ("off at a phase that is not on the list", run(lambda d: 2. if d == .005 else 1.), 0.), ("goes straight to the end", run(phases=short + [0.]), 0.)):
        for pairs in ([(good, other)], [(good, good), (good, other)]):
            j = judge(c, good, pairs)
            need(j["counts"] and j["end"] == end and j["A"] and j["B"] and j["C"] == (end < 2e-4), "the rule: " + name)
    j = judge(c, good, [(good, run(lambda d: 2. if d == .1 else 1.))])
    need(not j["counts"] and j["end"] == 0, "the rule: off at phase 1.9")
    need(abs(j["size"] - .02) < 1e-12 and j["after"][0] == 9. and later([(good, run(lambda d: 2. if d == 1e-6 else 1.))]) == (0., [1e-6]), "the numbers of the table")
    for size, end in ((4e-5, 0.), (6e-5, .1), (2e-4, .1)):           # E_c/10^6 = 1e-4: twice 6e-5 is above, twice 4e-5 is not
        need(judge(c, run(size=size), [(run(size=size), run(lambda d: 2. if d < .05 else 1., size=size))])["end"] == end, "the rule: small values")
    high, late = run(), run()
    high[2]["top"] = [101.] + [.01] * 4
    late[2]["top"] = [51.] + [.01] * 4
    need(not judge(c, high, [(high, high)])["A"] and not judge(c, late, [(late, late)])["B"], "parts A and B can fail")
    print("the registered rule gives the known answers on invented runs")


def same_rates():
    """The potential obeys the equations of the old variables: rates of S and h at phase 0.3 on 400 points, with the error of the differences."""
    I = Potential(400, .5, .5, 100.)
    need(abs(I.J - .5) < 1e-9, "the total spin")
    while I.phi < -1.7 * np.pi / I.rate:
        quiet.Interior.step(I, -1.7 * np.pi / I.rate, .9)
    y, p = I.y, I.phi
    rate = I.rhs(y, p)[0]
    old = Spinning.rhs(I, I.old(y), p)[0]
    h = 1e-6 * (abs(y).max(1) / abs(rate).max(1)).min()
    off = abs((I.old(y + h * rate) - I.old(y - h * rate)) / (2 * h) - old).max(1) / abs(old).max(1)
    print("the potential against the old variables, rates at phase 0.3: S off by %.0e, h by %.0e, the others by %.0e at most" % (off[8], off[7], np.delete(off, [7, 8]).max()))
    need(off[8] < 5e-6 and off[7] < 5e-7 and np.delete(off, [7, 8]).max() < 5e-8, "the two forms of the equations")


def show(d):
    return "2 - %.0e" % d if d else "2"


def line(c, j, end):
    print("%3g %3g %4g  %-9s" % (c + (show(end),)), " %8.3g %8.3g %8.3g %8.3g  %.3f " % tuple(j["here"]), " %6.4f %6.4f %6.4f %6.4f " % tuple(j["after"][:4] / c[2]),
          " %6.4f %6.4f %6.4f " % tuple(j["after"][[0, 1, 3]] / j["before"][[0, 1, 3]]), " %.3f " % j["after"][4], " %7.2g  %.0e %.0e %6d" % (j["size"], j["worst"], j["ham"], j["steps"]), flush=True)


HEAD = "  Q   a  E_c  until       sigma^2   |Ric3|    light magnetic  twist   largest since 1.9 / E_c            / before: s2, Ric, mag  twist     size  grids ham   steps"


def fast():
    """All nine cases on 400 and 320 points as far as these grids are good, against the values of the registered runs there."""
    jobs = [c + (n, .9, 0, RECORD[c][0]) for c in CASES for n in (400, 320)] + [(.5, .5, 30., 320, .9, 2, 1e-4)]
    with Pool(4) as pool:
        runs = dict(zip(jobs, pool.map(follow, jobs, chunksize=1)))
    print(HEAD)
    for c in CASES:
        d, want = RECORD[c]
        a, b = [runs[c + (n, .9, 0, d)] for n in (400, 320)]
        need(a[-1]["d"] == b[-1]["d"] == d, "%s: both runs get there" % (c,))
        j = judge(c, a, [(a, b)], d)
        line(c, j, d)
        need(j["A"] and j["B"], "%s: parts A and B" % (c,))
        need(d == .1 or .06 < j["after"][:4].max() / c[2] < .1, "%s: sigma^2 right after phase 1.9" % (c,))    # there E = .095 E_c
        gap = apart(j["here"], np.array(want))
        need(gap < {(0., .6, 30.): .02, (0., .6, 100.): .005}.get(c, .002), "%s: the values of the registered runs (off by %.4f)" % (c, gap))
        need(j["wave"] < 1e-3 and j["ham"] < .05, "%s: the wave equation of alpha sqrt(eta), and the constraint" % (c,))
        need(j["Q"] < 1e-3, "%s: the charge" % (c,))
    s2 = {r["d"]: r for r in runs[.9, .1, 100., 400, .9, 0, RECORD[.9, .1, 100.][0]]}[.1]["here"][0]
    need(abs(s2 / (100 * np.sin(.1 * np.pi)**2) - 1) < 5e-4, "sigma^2 = E at phase 1.9 where light and space curvature are tiny: the phase itself")
    a, b = [runs[(.5, .5, 30.) + k] for k in ((320, .9, 0, RECORD[.5, .5, 30.][0]), (320, .9, 2, 1e-4))]
    gap = apart(np.array({r["d"]: r for r in a}[1e-4]["here"]), np.array(b[-1]["here"]))
    print("in the old variables, (0.5, 0.5, 30) at phase 2 - 1e-4: off by %.0e, J by %.0e" % (gap, b[-1]["dJ"]))
    need(b[-1]["d"] == 1e-4 and gap < .01, "the old variables")


def full():
    """The registered runs and the registered rule."""
    kinds = [(800, .9, 0), (560, .9, 0), (560, .6, 1), (560, .9, 2), (400, .9, 0)]
    extra = [(.9, .1, 100., 1120, .9, 0, .05), (.5, .5, 300., 1120, .9, 0, .05)]    # not registered
    jobs = [c + k + (0.,) for c in CASES for k in kinds] + [(.2, .9, 100., 1120, .9, 0, 0.)] + extra
    jobs.sort(key=lambda j: -(j[3]**2 / j[4]) * (3 if j[2] == 30. or j[0] == .9 else 1))
    with Pool(4) as pool:
        runs = dict(zip(jobs, pool.imap(follow, jobs, chunksize=1)))
    report({j: r for j, r in runs.items() if j not in extra})
    for j in extra:
        a, b = [{r["d"]: r for r in runs[k]}[.1]["here"][1] for k in (j, j[:3] + (800, .9, 0, 0.))]
        print("not registered: |Ric3| of %s at phase 1.9 is %.4g on 1120 points, %.4g on 800" % (j[:3], a, b))
        need(abs(a / b - 1) < .01, "|Ric3| at phase 1.9 on more points")


def report(runs):
    print(HEAD)
    end, share = {}, {}
    for c in CASES:
        mine = {j[3:6]: r for j, r in runs.items() if j[:3] == c}
        a, b = [mine[n, .9, 0] for n in ((1120, 800) if (1120, .9, 0) in mine else (800, 560))]
        pairs = [(a, b), (mine[560, .9, 0], mine[560, .6, 1])]
        j = judge(c, a, pairs)
        end[c], share[c] = j["end"] if j["counts"] else None, j["after"][4]
        line(c, j, j["end"])
        last, off = later(pairs)
        old, _ = reached(c, [(mine[560, .9, 0], mine[560, .9, 2])], first=.1 if j["counts"] else .01)
        print("        %s; not by the rule: agreement at %s%s; old variables agree until %s" % (
            "by the registered rule" if j["counts"] else "DOES NOT COUNT, the grids differ at phase 1.9; from 1.99 on",
            show(last), ", but not at " + ", ".join(show(d) for d in off) if off else "", show(old[-1])))
        k = judge(c, a, pairs, last)
        need(j["A"] and j["B"] and k["A"] and k["B"], "%s: parts A and B" % (c,))
    counted = [c for c in CASES if end[c] is not None]
    need([c for c in CASES if end[c] is None] == [(.9, .1, 100.), (.5, .5, 300.)], "the two cases that do not count")
    print("A and B hold for the %d cases that count.  C: twist above 1/2 in" % len(counted), [c for c in counted if share[c] > .5])
    print("D: phase 2 reached in", [c for c in counted if end[c] == 0])
    need([c for c in counted if end[c] == 0] == CASES[:1], "D: one case")
    need([c for c in counted if share[c] > .5] == [CASES[0], CASES[2], CASES[3], CASES[7]], "C: four cases")
    return end, share


def main():
    began = time.time()
    made_up()
    same_rates()
    (full if "full" in sys.argv[1:] else fast)()
    print("PASS (%.0f s)" % (time.time() - began))


if __name__ == "__main__":
    main()
