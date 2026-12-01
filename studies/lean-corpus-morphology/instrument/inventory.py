#!/usr/bin/env python3
"""Deterministic unit inventory (rule pinned in PREREGISTRATION.md section 2).
Reads only paths, lakefile presence and import lines -- never theorem bodies.

Usage: inventory.py OUT.json aletheia=PATH cave-expedition=PATH continuum=PATH math0=PATH formal-claims-audit=PATH
"""
import json, os, re, subprocess, sys

REPOS = ["Foundation-0/aletheia", "Foundation-0/cave-expedition", "Foundation-0/continuum",
         "Foundation-0/math0", "Foundation-0/formal-claims-audit"]


def checkout_roots(argv):
    """`name=path` arguments -> {repo label: checkout path}; every repo must be given."""
    given = dict(a.split("=", 1) for a in argv)
    roots = {}
    for repo in REPOS:
        short = repo.split("/")[1]
        if short not in given:
            sys.exit(f"FAIL missing checkout for {short} (pass {short}=PATH)")
        roots[repo] = os.path.abspath(given[short])
    return roots


SOURCES = list(checkout_roots(sys.argv[2:]).items())
LEDGER = {  # ground0 README "five packages"
    "continuum/packages/kahler-schur-ptkrein",
    "continuum/packages/pi-packing-covering-dichotomy",
    "continuum/packages/schur-steklov-galois",
    "math0/packages/strassen-spectrum-dsi",
    "formal-claims-audit/packages/boltzmann-lumpability-metashield",
}
# the last entry is this study's own directory (its exporter imports Lean by design)
EXCLUDE_DIR_PARTS = [("tests",), ("notes", "pinned-sources"), ("lean-corpus-morphology",)]
NON_INIT_IMPORT = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(Mathlib|FormalConjectures|Lean|Std|Batteries|Aesop)\b", re.M)

def excluded(rel_parts):
    for pat in EXCLUDE_DIR_PARTS:
        n = len(pat)
        if any(tuple(rel_parts[i:i+n]) == pat for i in range(len(rel_parts)-n+1)):
            return True
    return False

units, skipped = [], []
for repo, root in SOURCES:
    short = repo.split("/")[1]
    head = subprocess.run(["git", "-C", root, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    lake_roots, lean_files = [], []
    for dp, dn, fn in os.walk(root):
        dn[:] = sorted(d for d in dn if d not in (".git", ".lake"))
        if "lakefile.toml" in fn or "lakefile.lean" in fn:
            lake_roots.append(dp)
        for f in sorted(fn):
            if f.endswith(".lean"):
                lean_files.append(os.path.join(dp, f))
    lake_roots.sort()
    for lr in lake_roots:
        rel = os.path.relpath(lr, root)
        files = [f for f in lean_files if f.startswith(lr + os.sep)]
        lf = os.path.join(lr, "lakefile.toml")
        txt = open(lf).read() if os.path.exists(lf) else open(os.path.join(lr, "lakefile.lean")).read()
        if "require" in txt:
            skipped.append({"repo": repo, "path": rel, "reason": "lakefile has external [[require]] (not pure-Init)", "files": len(files)})
            continue
        if excluded(rel.split(os.sep)):
            skipped.append({"repo": repo, "path": rel, "reason": "excluded directory rule", "files": len(files)}); continue
        uid = f"{short}/{rel}"
        units.append({"id": uid, "repo": repo, "commit": head, "kind": "lake", "path": rel,
                      "set": "D" if uid in LEDGER else "H",
                      "files": [os.path.relpath(f, lr) for f in files]})
    orphans = {}
    for f in lean_files:
        if any(f.startswith(lr + os.sep) for lr in lake_roots):
            continue
        rel = os.path.relpath(f, root)
        d = os.path.dirname(rel)
        if excluded(rel.split(os.sep)):
            skipped.append({"repo": repo, "path": rel, "reason": "excluded directory rule", "files": 1}); continue
        if NON_INIT_IMPORT.search(open(f, encoding="utf-8").read()):
            skipped.append({"repo": repo, "path": rel, "reason": "non-Init import", "files": 1}); continue
        orphans.setdefault(d, []).append(os.path.basename(f))
    for d in sorted(orphans):
        uid = f"{short}/{d}"
        units.append({"id": uid, "repo": repo, "commit": head, "kind": "standalone", "path": d,
                      "set": "D" if uid in LEDGER else "H", "files": sorted(orphans[d])})
units.sort(key=lambda u: u["id"])
json.dump({"units": units, "skipped": skipped}, open(sys.argv[1], "w"), indent=1, sort_keys=True)
print(len(units), "units;", sum(u["set"] == "D" for u in units), "D;", sum(u["set"] == "H" for u in units), "H;",
      sum(len(u["files"]) for u in units), "files;", len(skipped), "skipped entries")
for s in skipped:
    if s["files"] > 1 or "require" in s["reason"]: print("  skipped:", s)
