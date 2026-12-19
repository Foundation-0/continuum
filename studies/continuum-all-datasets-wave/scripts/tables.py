"""Render the measured tables from a replay without the original datasets."""

import json
from pathlib import Path
import sys


def table(header, body):
    print("| " + " | ".join(header) + " |")
    print("|---|" + "---:|"*(len(header)-1))
    for cells in body:
        print("| " + " | ".join(map(str, cells)) + " |")
    print()


def results(rows):
    print("# Measurements on the ordered clouds\n")
    print("See the [study protocol](README.md) for axes, hypotheses and decision rules. "
          "Each cell below gives the verdict and the Holm-adjusted p-value. "
          "The paired column tests a reduction in ordered-panel error with the quadratic map. "
          "The Haar column tests axis sparsity.\n")
    keys = ("anisotropy", "CAT", "spectrum", "HC", "quadratic", "paired", "wrap", "axis_sparsity")

    def verdict(t):
        return f'{t["verdict"]} {t["holm"]:.5f}'

    table(["Stream", "Anisotropy", "CAT", "Spectrum", "Cubic", "Quadratic",
           "Paired", "Fixed wrap", "Haar"],
          ([r["id"], *(verdict(r["tests"][k]) for k in keys)] for r in rows))
    print("## Geometry and spectral certificates\n")
    print("Gains and losses are normalized directed join gaps. Cancellation is their sum "
          "divided by the absolute net volume change. The final two columns are the certified "
          "lower bound and the sampled minimum of the normalized spectrum.\n")
    data = []
    for r in rows:
        g, c, s = r["geometry"], r["CAT"], r["spectrum"]
        data.append([r["id"], f'{g["PR_d"]:.4f}', f'{g["PR_d_after"]:.4f}',
                     f'{c["gain"]:.4f}', f'{c["loss"]:.4f}', f'{c["cancellation"]:.2f}×'
                     if c["cancellation"] is not None else "∞", f'{c["distance"]:.4f}',
                     f'{c["excess"]:.3g}', f'{c["inflation"]:.4f}',
                     f'{s["lower"]:.5f}', f'{s["minimum_grid"]:.5f}'])
    table(["Stream", "PR/d", "After Z10", "Gain", "Loss", "Cancellation", "Distance",
           "Excess", "Inflation", "Lower", "Grid"], data)
    print("## Single-thread measurements\n")
    print("Whitening errors are relative Frobenius errors against eigh. Times are medians "
          "of seven batches of ten calls after warm-up. Speedup is baseline time divided by "
          "Z10 time. Null times cover all 512 draws, including the auxiliary operator tests.\n")
    data = []
    for r in rows:
        g, a = r["geometry"], r["nulls"]
        data.append([r["id"], f'{g["thomson_error"]:.2e}', f'{g["z10_error"]:.2e}',
                     f'{g["ns_error"]:.2e}', f'{g["z10_us"]:.2f}', f'{g["eigh_us"]:.2f}',
                     f'{g["ns_us"]:.2f}', f'{g["speedup_vs_eigh"]:.2f}×',
                     f'{g["speedup_vs_ns"]:.2f}×', f'{a["core_seconds"]+a["aux_seconds"]:.4f}'])
    table(["Stream", "Thomson error", "Z10 error", "NS error", "Z10 µs", "eigh µs",
           "NS µs", "vs eigh", "vs NS", "Nulls s"], data)
    print("## Ordered reconstruction\n")
    print("Gains are percentages relative to the linear smoother at each map’s own "
          "stopping probability. The last columns report the clean full-resolvent "
          "cotype ratios and the geometric-to-Cesàro comparison for the quadratic arm.\n")
    data = []
    for r in rows:
        a, b = r["markov"]["p1"], r["markov"]["p2"]
        gains = [f'{100*m[arm][name]["gain"]:+.3f}' for m, name in
                 ((a, "HC"), (b, "quadratic")) for arm in ("clean", "spiked")]
        data.append([r["id"], *gains, f'{a["full_cotype"]:.4f}', f'{b["full_cotype"]:.4f}',
                     f'{b["geometric_over_cesaro"]:.4f}'])
    table(["Stream", "Cubic", "Cubic spiked", "Quadratic", "Quadratic spiked",
           "Cubic ratio", "Quadratic ratio", "G/W"], data)
    print("## Bit budgets and relative squared errors\n")
    print("The budget is the fixed wrapped payload. Plain uses the same rank and "
          "precision as the fixed arm. The remaining baselines may spend up to the budget. "
          "An error of one from the zero reconstruction means no better point fit. "
          "K counts the selected nonzero wrap indices.\n")
    data = []
    for r in rows:
        c = r["codec"]
        f, a = c["fixed"], c["adaptive_at_fixed_budget"]
        data.append([r["id"], c["rank95"], f["bits"], f["overhead"], f'{f["mse"]:.5f}',
                     f'{f["plain_mse"]:.5f}', f'{f["plain_budget_mse"]:.5f}',
                     f'{a["mse"]:.5f}', a["count"], f'{f["uniform_budget"][1]:.5f}',
                     f'{f["svd_budget"][1]:.5f}'])
    table(["Stream", "Rank 95%", "Bits", "Index bits", "Fixed", "Plain", "Best plain",
           "Adaptive", "K", "Uniform", "SVD32"], data)
    print("![Best attainable error by payload and stream](fixtures/pareto.svg)")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "fixtures/results.json"
    results(json.loads(path.read_text(encoding="utf-8"))["rows"])
