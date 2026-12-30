"""The quiet stretch: what bounds |Ric3| there, without the empirical E_c/10^6.  Standard library only.

1. Exact.  R3 = sigma^2 + 2 rho - E is the trace of Ric3, so |Ric3| >= (sigma^2 + 2 rho - E)/sqrt(3) at every point.
2. Closed solution.  At a pole that contracts in the state (0, 0, 1) the lengths across the axis go like cos(x/2)^(-2/3), x = pi (phase - 2k), so
   |Ric3|(x) = R cos(x/2)^(4/3).  It meets E = E_c x^2 at x = (R/E_c)^(3/2)/4, which gives the map R -> R^3/(16 E_c^2) per bounce.
3. Horizon crossing.  Off the pole state (2/3, 2/3, -1/3) the twist share grows like d^(-10/3).  It saturates at d_s = d_1 share(d_1)^(3/10), where
   gradients enter the horizon, and curvature stops falling with E.  Estimate: R_quiet <~ E_c sin^2(pi d_s).  One input, the share at one phase.
"""
import json
import math
from solve_third_bounce import read

POLAR = "data/polar_results.json"


def trace_floor(s2, rho, E):
    return max(s2 + 2 * rho - E, 0.) / math.sqrt(3)


def pole_curvature(R, x):
    return R * math.cos(x / 2)**(4 / 3)


def next_quiet(R, Ec):
    """Where the pole curvature meets E before the next integer phase, x = pi (integer - phase), and its value there."""
    x = (R / Ec)**1.5 / 4
    return x, R**3 / (16 * Ec**2)


def crossing(d1, share, Ec):
    d = d1 * share**.3
    return d, Ec * math.sin(math.pi * d)**2


def cases(data):
    """Finest run of each of the nine cases."""
    best = {}
    for r in data["interior"]:
        k = (r["Q"], r["a"], r["Ec"])
        if k not in best or r["grids"][1] > best[k]["grids"][1]:
            best[k] = r
    return best


def table(data):
    out = []
    for c, r in cases(data).items():
        L = r["late"]
        pre = [x for x in L if x["twist"] < .1][-1]
        d, E = crossing(10**-pre["k"], pre["twist"], c[2])
        slope = math.log(L[-1]["ric"] / L[-3]["ric"]) / (math.log(10) * (L[-3]["k"] - L[-1]["k"]))
        exact = min(x["ric"] / trace_floor(x["sigma2"], 0., x["E"]) for x in L if x["sigma2"] > 1.001 * x["E"])
        out.append(dict(case=c, k=L[-1]["k"], ric=L[-1]["ric"], over_Ec=L[-1]["ric"] / c[2], slope=slope, settled=abs(slope) < .3, d_s=d, estimate=E, ratio=L[-1]["ric"] / E,
                        exact=exact, below_rule=L[-1]["ric"] < c[2] / 1e6))
    return out


def main():
    data = json.loads(read(POLAR))
    print("  case               until   |Ric3|/E_c  slope  d_s       E(d_s)     |Ric3|/E(d_s)  min |Ric3|/trace floor")
    T = table(data)
    for t in T:
        print("  %-18s 2-1e-%-3g %.2e  %+.2f  %.2e  %.2e  %.4f %s  %.2f" % (t["case"], t["k"], t["over_Ec"], t["slope"], t["d_s"], t["estimate"], t["ratio"], "settled" if t["settled"] else "falling", t["exact"]))
    v = {t["case"]: t["ric"] for t in T}
    p = lambda a, b: -math.log(v[b] / v[a]) / math.log(b[2] / a[2])
    print("  |Ric3| ~ E_c^-p at fixed (Q, a): p = %.2f for (0.9, 0.1), %.2f and %.2f for (0.5, 0.5)" % (
        p((.9, .1, 30.), (.9, .1, 100.)), p((.5, .5, 30.), (.5, .5, 100.)), p((.5, .5, 100.), (.5, .5, 300.))))
    R = json.loads(read("results_third_bounce.json"))["third_bounce"]["double_800"]["T5"]["ric_abs"]
    x, n = next_quiet(R, 30.)
    print("  prediction for (0.9, 0.1, 30) before phase 3: pole curvature meets E at 3 - %.1e, with |Ric3| = %.1e there" % (x / math.pi, n))


if __name__ == "__main__":
    main()
