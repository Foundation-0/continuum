#!/usr/bin/env python3
"""Clean-room build (Gate 1) and kernel export of every unit in units.json.

Each unit is copied into a scratch directory, compiled from scratch with the pinned toolchain,
and exported with KernelDump.lean.  Nothing is written into the source checkouts.

Usage:
  build_and_dump.py WORKDIR aletheia=PATH cave-expedition=PATH continuum=PATH math0=PATH \
      formal-claims-audit=PATH [--jobs N] [--skip-build]
Writes WORKDIR/build_log.json, WORKDIR/dump/<slug>.jsonl and WORKDIR/dump/control_init.jsonl.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLCHAIN = "leanprover/lean4:v4.36.0"
BUILD_TIMEOUT, DUMP_TIMEOUT = 5400, 3600


def slug(uid):
    return hashlib.sha256(uid.encode()).hexdigest()[:12]


def run(cmd, cwd, timeout):
    start = time.time()
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, (p.stdout + p.stderr)[-2000:], round(time.time() - start, 1)
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT", round(time.time() - start, 1)


def build(unit, roots, work):
    src = os.path.join(roots[unit["repo"]], unit["path"])
    dst = os.path.join(work, "build", slug(unit["id"]))
    if os.path.exists(dst):
        shutil.rmtree(dst)
    os.makedirs(dst)
    for f in unit["files"]:
        os.makedirs(os.path.dirname(os.path.join(dst, f)), exist_ok=True)
        shutil.copy2(os.path.join(src, f), os.path.join(dst, f))
    for extra in ("lakefile.toml", "lakefile.lean", "lake-manifest.json"):
        if os.path.exists(os.path.join(src, extra)):
            shutil.copy2(os.path.join(src, extra), os.path.join(dst, extra))
    with open(os.path.join(dst, "lean-toolchain"), "w") as fh:
        fh.write(TOOLCHAIN + "\n")
    rec = {"id": unit["id"], "slug": slug(unit["id"]), "steps": [], "modules": []}
    olean_root = os.path.join(dst, ".lake", "build", "lib", "lean")
    if unit["kind"] == "lake":
        rc, out, secs = run(["lake", "build"], dst, BUILD_TIMEOUT)
        rec["steps"].append({"cmd": "lake build", "rc": rc, "secs": secs, "tail": out if rc else ""})
    os.makedirs(olean_root, exist_ok=True)
    for f in sorted(unit["files"]):  # every source file must end up with an .olean
        olean = os.path.join(olean_root, f[:-5] + ".olean")
        if not os.path.exists(olean):
            os.makedirs(os.path.dirname(olean), exist_ok=True)
            cmd = (["lake", "env"] if unit["kind"] == "lake" else []) + ["lean", "-o", olean, f]
            rc, out, secs = run(cmd, dst, BUILD_TIMEOUT)
            rec["steps"].append({"cmd": " ".join(cmd[:-3] + ["lean", f]), "rc": rc, "secs": secs,
                                 "tail": out if rc else ""})
        if os.path.exists(olean):
            rec["modules"].append(f[:-5].replace(os.sep, "."))
    rec["compiled"] = len(rec["modules"]) == len(unit["files"])
    return rec


def dump(rec, work):
    """Export each module of a compiled unit.  Modules are exported one environment per unit; a
    unit whose files cannot share an environment (duplicate names) is exported file by file."""
    if not rec["compiled"]:
        return rec
    root = os.path.join(work, "build", rec["slug"], ".lake", "build", "lib", "lean")
    out = os.path.join(work, "dump", rec["slug"] + ".jsonl")
    exporter = os.path.join(HERE, "KernelDump.lean")
    rc, tail, secs = run(["lean", "--run", exporter, out, "unit", root] + rec["modules"], work, DUMP_TIMEOUT)
    rec["dump"] = {"rc": rc, "secs": secs, "mode": "joint", "files": [os.path.basename(out)]}
    if rc != 0:
        files = []
        for i, mod in enumerate(rec["modules"]):
            part = os.path.join(work, "dump", f"{rec['slug']}.{i}.jsonl")
            rc_i, tail_i, _ = run(["lean", "--run", exporter, part, "unit", root, mod], work, DUMP_TIMEOUT)
            if rc_i != 0:
                rec["dump"] = {"rc": rc_i, "mode": "failed", "tail": tail_i, "files": []}
                return rec
            files.append(os.path.basename(part))
        if os.path.exists(out):
            os.remove(out)
        rec["dump"] = {"rc": 0, "secs": secs, "mode": "per-module", "files": files, "joint_error": tail[-300:]}
    return rec


def main(argv):
    work = os.path.abspath(argv[0])
    jobs, skip_build, given = 3, False, {}
    it = iter(argv[1:])
    for a in it:
        if a == "--jobs":
            jobs = int(next(it))
        elif a == "--skip-build":
            skip_build = True
        else:
            k, v = a.split("=", 1)
            given[k] = os.path.abspath(v)
    units = json.load(open(os.path.join(HERE, "..", "units.json")))["units"]
    roots = {u["repo"]: given[u["repo"].split("/")[1]] for u in units}
    os.makedirs(os.path.join(work, "dump"), exist_ok=True)
    with open(os.path.join(work, "lean-toolchain"), "w") as fh:  # the exporter runs from WORKDIR
        fh.write(TOOLCHAIN + "\n")
    log_path = os.path.join(work, "build_log.json")
    if skip_build:
        recs = json.load(open(log_path))
    else:
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            recs = list(ex.map(lambda u: build(u, roots, work), units))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        recs = list(ex.map(lambda r: dump(r, work), recs))
    control = os.path.join(work, "dump", "control_init.jsonl")
    rc, tail, secs = run(["lean", "--run", os.path.join(HERE, "KernelDump.lean"), control, "control", "-", "Init"],
                         work, DUMP_TIMEOUT)
    json.dump(recs, open(log_path, "w"), indent=1, sort_keys=True)
    ok = sum(1 for r in recs if r["compiled"] and r.get("dump", {}).get("rc") == 0)
    print(f"compiled {sum(r['compiled'] for r in recs)} of {len(recs)}; exported {ok}; control rc={rc}")
    return 0 if rc == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
