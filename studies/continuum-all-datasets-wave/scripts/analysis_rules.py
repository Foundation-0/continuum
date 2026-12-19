"""Decisions shared by the real study and the offline regressions."""

import math
import statistics


def best(points, budget):
    """An exact integer SSE tie is resolved by size, then in favor of no wraps."""
    feasible = (p for p in points if p["bits"] <= budget)
    return min(feasible, key=lambda p: (p["sse"], p["bits"], p["count"]), default=None)


def frontier(points):
    """Keep only strict distortion improvements in order of increasing payload."""
    curve = []
    for p in sorted(points, key=lambda x: (x["bits"], x["sse"], x["count"])):
        if not curve or p["sse"] < curve[-1]["sse"]:
            curve.append(p)
    return curve


def compare(samples, lower=False):
    """One-sided Monte Carlo comparison, counting ties and the observed row."""
    observed, *nulls = map(float, samples)
    if len(nulls) < 512 or not all(math.isfinite(v) for v in [observed, *nulls]):
        raise ValueError("need a finite observation and at least 512 draws")
    mean, sd = statistics.mean(nulls), statistics.stdev(nulls)
    direction = -1 if lower else 1
    tied_or_better = sum(direction*(v-observed) >= -1e-13 for v in nulls)
    return {"value": observed, "mean": mean, "sd": sd,
            "z": direction*(observed-mean)/sd if sd > 1e-14 else None,
            "exceed": tied_or_better, "p": (1+tied_or_better)/(1+len(nulls))}


def holm(tests):
    ordered = sorted(tests, key=lambda row: row["p"])
    adjusted = 0
    for i, row in enumerate(ordered):
        adjusted = max(adjusted, min(1, (len(ordered)-i)*row["p"]))
        row["holm"] = adjusted
        row["verdict"] = ("WIN" if adjusted < 0.02 and row["z"] is not None
                          and row["z"] >= 2 else "NULL")


def classify(rows):
    # A separate family across streams for each pre-specified statistic.
    for name in rows[0]["tests"]:
        holm([row["tests"][name] for row in rows])
    for row in rows:
        tests = row["tests"]
        if "paired" in tests and tests["paired"]["value"] <= 0:
            tests["paired"]["verdict"] = "NULL"
        fixed = row["codec"]["fixed"]
        if not fixed["beats_plain_budget"] or not fixed["beats_uniform"]:
            tests["wrap"]["verdict"] = "OBSTRUCTION"
        if row["geometry"]["prewhitened"]:
            tests["anisotropy"]["verdict"] = "OBSTRUCTION"
        for name, key in (("HC", "p1"), ("quadratic", "p2")):
            if any(row["markov"][key][condition][name]["gain"] <= 0
                   for condition in ("clean", "spiked")):
                tests[name]["verdict"] = "OBSTRUCTION"
    return {name: sum(r["tests"][name]["verdict"] == "WIN" for r in rows)
            for name in rows[0]["tests"]}
