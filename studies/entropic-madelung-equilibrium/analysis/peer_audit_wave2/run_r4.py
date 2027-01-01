"""Run every script of this directory in three interpreter modes and compare the outputs byte for byte."""
import ast
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = ["sum_rule_wald.py", "steady_flux_ds.py", "dirac_torsion_wallstrom.py", "coarse_graining_multistep.py"]
MODES = [("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error")]
FORBIDDEN = [str(Path.home()), str(HERE), "/home/", "/tmp/", "/Users/"]


def one(job):
    script, mode = job
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env.update(CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
    done = subprocess.run([sys.executable, *mode, script], cwd=HERE, env=env, capture_output=True, timeout=900)
    return done.returncode, done.stdout, done.stderr


def main():
    jobs = [(s, m) for s in SCRIPTS for m in MODES]
    with ThreadPoolExecutor(6) as pool:
        out = dict(zip(jobs, pool.map(one, jobs)))
    receipt, good = {}, True
    (HERE / "receipts").mkdir(exist_ok=True)
    for script in SCRIPTS:
        runs = [out[script, m] for m in MODES]
        source = (HERE / script).read_text()
        asserts = sum(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(source)))
        text = runs[0][1].decode()
        tests = {
            "exit_zero": all(r[0] == 0 for r in runs),
            "stderr_empty": all(not r[2] for r in runs),
            "stdout_identical": len({r[1] for r in runs}) == 1,
            "no_assert_statement": asserts == 0,
            "no_host_path": not any(bad in text or bad in source for bad in FORBIDDEN),
            "no_failed_check": "FAIL" not in text,
        }
        ok = all(tests.values())
        good &= ok
        receipt[script] = {"modes": [" ".join(m) for m in MODES], **tests, "checks": text.strip().splitlines()[-1],
                           "stdout_sha256": hashlib.sha256(runs[0][1]).hexdigest(),
                           "script_sha256": hashlib.sha256(source.encode()).hexdigest()}
        (HERE / "receipts" / (Path(script).stem + ".txt")).write_bytes(runs[0][1])
        print(f"{'PASS' if ok else 'FAIL'}  {script:32s} {sum(r[0] == 0 and not r[2] and r[1] == runs[0][1] for r in runs)}/3 modes  "
              f"{receipt[script]['checks']}  stdout {receipt[script]['stdout_sha256'][:16]}")
        for r in runs:
            if r[2]:
                print("      stderr:", r[2].decode()[-300:].replace(str(HERE), "."))
    clean = not any(HERE.rglob("__pycache__"))
    print(f"{'PASS' if clean else 'FAIL'}  no bytecode written")
    (HERE / "receipts" / "r4.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    return 0 if good and clean else 1


if __name__ == "__main__":
    sys.exit(main())
