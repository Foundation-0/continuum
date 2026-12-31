"""Runs the verifier in three interpreter modes and records exit status, stderr and the SHA-256 of stdout in R4.json."""
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
V = "verify_third_bounce.py"


def main():
    out = []
    for m in MODES:
        p = subprocess.run(["python3", *m, os.path.join(HERE, V)], capture_output=True, cwd=HERE)
        out.append(dict(command="python3 " + " ".join(m) + " " + V, exit=p.returncode, stderr_bytes=len(p.stderr), stdout_sha256=hashlib.sha256(p.stdout).hexdigest(), lines=p.stdout.count(b"\n")))
        print(out[-1], flush=True)
        if p.returncode:
            sys.stderr.write(p.stdout.decode() + p.stderr.decode())
    same = len({r["stdout_sha256"] for r in out}) == 1
    good = same and all(r["exit"] == 0 and r["stderr_bytes"] == 0 for r in out)
    with open(os.path.join(HERE, V), "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()
    report = dict(runs=out, identical_stdout=same, passed=good, verifier_sha256=digest,
                   stdout=p.stdout.decode().splitlines())
    with open(os.path.join(HERE, "R4.json"), "w") as f:
        json.dump(report, f, indent=1)
    if not good:
        raise SystemExit("R4 FAILED")
    print("R4: 3/3, identical stdout")


if __name__ == "__main__":
    main()
