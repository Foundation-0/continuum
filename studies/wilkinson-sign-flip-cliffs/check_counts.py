"""Recompute the SUMMARY.json counts from a RESULTS.json run and compare.

The replica hashes in verification.log record one environment's output
bytes. Binary64 LAPACK and ufunc results can differ in the last ulp on
other hardware, and the counts move with them: two CI runs of the same
code disagreed on 266 of 462 count comparisons. This script extracts
every count SUMMARY.json records from the RESULTS.json written by
run_all.py and reports any difference. It exits non-zero on a
difference, so it can gate a run in a known environment. CI runs it
for the report only.
"""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
mismatches = []
checked = 0


def compare(label, recomputed, recorded):
    global checked
    checked += 1
    if recomputed != recorded:
        mismatches.append(f"{label}: recomputed {recomputed!r}, SUMMARY.json {recorded!r}")


def check_exp1(results, summary):
    exp = results["exp1_ieee_powerflow"]
    recorded = summary["exp1_ieee_powerflow"]
    for bus in ("14", "30"):
        summaries = exp[bus]["summaries"]
        compare(f"exp1 bus{bus} requested states", summaries["requested"]["n"],
                recorded["requested_range"]["states_per_system"])
        compare(f"exp1 bus{bus} requested eig_or_lu errors",
                summaries["requested"]["events"]["eig_or_lu"]["count"],
                recorded["requested_range"][f"bus{bus}_eig_or_lu_errors"])
        compare(f"exp1 bus{bus} all states", summaries["all"]["n"], 52)
        for key, value in recorded[f"bus{bus}_event_counts"].items():
            compare(f"exp1 bus{bus} {key}",
                    summaries["all"]["events"][key]["count"], value)


def collect_counts(node, path, out):
    if isinstance(node, dict):
        if set(node) == {"count", "max_abs_delta"}:
            if node["count"]:
                out[path + "/count"] = node["count"]
            return
        for key, value in node.items():
            collect_counts(value, path + "/" + key, out)


def check_exp2(results, summary):
    recomputed = {}
    collect_counts(results["exp2_kuramoto_hessian"]["summaries"], "", recomputed)
    recorded = summary["exp2_kuramoto_hessian_event_counts"]
    for key in sorted(set(recomputed) | set(recorded)):
        compare(f"exp2 {key}", recomputed.get(key), recorded.get(key))


def fraction(group, key):
    return f"{group[key]['pc_over_10pct']}/{group[key]['pc_returned']}"


def check_exp3(results, summary):
    exp = results["exp3_orbital_lapack"]
    recorded = summary["exp3_orbital_lapack_counts"]
    for route, label in (("direct", "direct_relative_direction"),
                         ("subtract", "subtracted_velocities")):
        group = exp["summary2"][route]["random"]
        table = recorded["random_anisotropic_grid"][label]
        compare(f"exp3 {route} cholesky errors", fraction(group, "potrf"),
                table["cholesky_errors"])
        compare(f"exp3 {route} spectral errors", fraction(group, "evd"),
                table["spectral_errors"])
        compare(f"exp3 {route} lu errors", fraction(group, "gesv"),
                table["lu_errors"])
        valid = group["n"] - group["undefined_plane"]
        compare(f"exp3 {route} projected PD disagreements",
                f"{group['disagree']}/{valid}",
                table["projected_pd_disagreements"])
    unique = exp["unique3"]
    rotated = recorded["rotated_anisotropic_covariances"]
    compare("exp3 rotated distinct", unique["n"], rotated["distinct"])
    compare("exp3 rotated lost PD on storage", unique["stored_nonPD"],
            rotated["lost_pd_on_storage"])
    compare("exp3 rotated cholesky rejected", unique["potrf"]["reject"],
            rotated["cholesky_rejected"])
    compare("exp3 rotated eigensolver rejected", unique["evd"]["reject"],
            rotated["eigensolver_rejected"])
    compare("exp3 rotated solver disagreements", unique["disagree"],
            rotated["solver_disagreements"])
    miss_group = exp["summary3"]["3D"]["random"]
    miss = recorded["miss_tests"]
    compare("exp3 miss total", miss_group["n"], miss["total"])
    compare("exp3 miss dgesv negative squared distances",
            miss_group["gesv"]["q_nonpositive"],
            miss["dgesv_negative_squared_distances"])
    compare("exp3 miss solutions", miss_group["gesv"]["q_returned"],
            miss["solutions"])
    main = [row for row in exp["spatial"] if not row["null"] and row["rotation"]]
    compare("exp3 miss negative on exactly PD stored inputs",
            sum(1 for row in main
                if row.get("gesv_q", 1) <= 0 and row["stored"][0] == row["stored"][1] == 0),
            miss["negative_on_exactly_pd_stored_inputs"])
    certs = [cert for cert in exp["certificates"] if not cert["null"]]
    below = sum(1 for cert in certs if Q(cert["radius"]) < Q(cert["min_variance"]))
    compare("exp3 exact assembly radius below minimum variance",
            f"{below}/{len(certs)}",
            recorded["exact_assembly_radius_below_minimum_variance"])
    compare("exp3 projection identity pairs checked",
            exp["repair"]["verified_geometry_pairs"],
            recorded["projection_identity_pairs_checked"])


def main():
    results_path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "RESULTS.json"
    summary_path = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "SUMMARY.json"
    results = json.loads(results_path.read_text())
    summary = json.loads(summary_path.read_text())
    check_exp1(results, summary)
    check_exp2(results, summary)
    check_exp3(results, summary)
    if mismatches:
        print(f"FAIL: {len(mismatches)} of {checked} counts differ from SUMMARY.json")
        for line in mismatches:
            print(" ", line)
        return 1
    print(f"PASS: all {checked} SUMMARY.json counts recomputed from RESULTS.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
