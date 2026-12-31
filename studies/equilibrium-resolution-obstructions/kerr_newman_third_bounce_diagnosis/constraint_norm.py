"""How to normalise the momentum constraint: own terms, energy-constraint terms, or a combined residual.  Standard library and g++ only.

H = R3 + E - sigma^2 - 2 rho,   M_l = D_j(K^j_l - K delta^j_l) - 2 j_l,   both have dimension 1/length^2.
own        = |M| / sum |terms of M|                          0/0 where the slice becomes uniform
canonical  = sqrt(H^2/4 + |M|^2) / S,   S = sigma^2 + K^2/3 + |R3| + E + 2 rho      S >= sigma^2 > 0 at a bounce
C_mu = (G - T)_{mu nu} n^nu = (H/2, M) is a four-vector: rotations of the frame in the slice leave the residual alone, a boost mixes H/2 and M.
"""
import json
import math
import os
from solve_third_bounce import HERE, call, read


def own(terms):
    size = sum(abs(t) for t in terms)
    return abs(sum(terms)) / size if size else float("nan")


def canonical(H, M, S):
    return math.sqrt(H * H / 4 + M * M) / S


def zero_crossing(lam, eps=1e-12, T=1.):
    """Exact terms lam*T and -lam*T with an error eps: the constraint error stays eps while the terms shrink."""
    terms = (lam * T + eps, -lam * T)
    return own(terms), canonical(0., sum(terms), T)


def boost(H, M, v):
    g = 1 / math.sqrt(1 - v * v)
    a, b = g * (H / 2 + v * M), g * (M + v * H / 2)
    return 2 * a, b


INJECT = (0., 1e-6, 1e-5, 1e-4, 1e-3, 1e-2)


def ladder(kind="plain", native=False, inject=INJECT):
    """Positive control: sigma_z is multiplied by 1 + eps cos(2 theta) at phase 2.3 of (0.9, 0.1, 30), and the run goes on to 2.9."""
    out = []
    for e in inject:
        r = {float("%.9g" % x["d"]): x for x in call(kind, os.path.join(HERE, "data/start_A_400.txt"), 400, dict(RS=os.path.join(HERE, "data/check_A_400_2.001.txt"), RSD=.001),
                                                inject=e, at=.3, native=native) if "ric" in x}
        mid = [r[d] for d in (.45, .5, .55, .6)]
        out.append(dict(eps=e, ham=r[.5]["ham"], mom=r[.5]["mom"], own=r[.5]["own"], canonical=r[.5]["cpoint"], worst=max(x["top_cpoint"] for x in mid),
                        T1=max(x["top_s2"] for x in mid) / 30, k1=r[.5]["k1"], g1=r[.6]["g1"], T7=r[.6]["t7_worst"],
                        bound=(r[.5]["ric"] * math.sqrt(3) + 2 * r[.5]["rho"]) / 30, R3=r[.5]["ric"], mom_abs=r[.5]["mom_abs"], s2=r[.5]["s2"],
                        through=[(d, r[d]["own"], r[d]["cpoint"]) for d in sorted(r) if .1 <= d <= .9]))
    return out


def main():
    print("terms shrink by lam, error fixed at 1e-12:")
    for lam in (1., 1e-6, 1e-10, 1e-12, 1e-14):
        print("   lam %.0e  own %.3e  canonical %.3e" % (lam, *zero_crossing(lam)))
    L = ladder()
    print("(0.9, 0.1, 30), 400 points, no injection, through the bounce: phase, own, canonical")
    for d, a, b in L[0]["through"]:
        print("   %.2f  %.4f  %.2e" % (2 + d, a, b))
    print("injected   own       energy-norm(ham, mom)   canonical   T1-1       4C/(1-2C)")
    for x in L:
        print("   %.0e  %.5f   %.2e %.2e   %.2e   %+.2e   %.2e" % (x["eps"], x["own"], x["ham"], x["mom"], x["canonical"], x["T1"] - 1, 4 * x["canonical"] / (1 - 2 * x["canonical"])))
    x = L[0]
    print("|M| against its own natural scale sigma sqrt|Ric3| at 2.5: %.1e" % (x["mom_abs"] / math.sqrt(x["s2"] * x["R3"])))
    d = json.loads(read("results_third_bounce.json"))
    for c, run in (("(0.5, 0.5, 100)", "B_double_1600"), ("(0.2, 0.9, 100)", "C_double_1600")):
        r = [x for x in d["rows"][run] if abs(x["d"] + .5) < 1e-9][0]
        print("%s, second bounce (1.5; no run reaches 2.5): own %.3f, canonical %.1e" % (c, r["own"], r["cpoint"]))


if __name__ == "__main__":
    main()
