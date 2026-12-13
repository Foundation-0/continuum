"""Run from this directory with python3 -I -B check.py (Linux RSS units)."""

import ast
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def emit(executables):
    # Load the four siblings explicitly without adding a directory to sys.path.
    for name in ("quantisation", "engine", "study", "witnesses"):
        spec = importlib.util.spec_from_file_location(name, ROOT / (name + ".py"))
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
    w = sys.modules["witnesses"]

    certificate = dict(trees=w.finite_trees(), separated=w.equilateral(),
                       rounding=w.rounding(), adversaries=w.adversaries(),
                       rigidity=w.rigidity(), restricted=w.restricted_game(),
                       obstruction=w.obstruction(), bank=w.bank(),
                       comparison=sys.modules["study"].study(),
                       engine=sys.modules["engine"].parity(executables))
    print(json.dumps(certificate, sort_keys=True, indent=2, default=str))


def timed(args, *, limit=350, env=None):
    """Report a single subprocess's peak RSS, keeping timing out of the digest."""
    with tempfile.TemporaryFile() as output:
        with subprocess.Popen(args, stdout=output, env=env) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        data = output.read()
    print(f"{' '.join(map(str, args[:3]))}  {usage.ru_maxrss} KiB", file=sys.stderr)
    if proc.returncode:
        sys.stderr.buffer.write(data)
        raise subprocess.CalledProcessError(proc.returncode, args)
    if usage.ru_maxrss >= limit*1024:
        raise SystemExit(f"peak RSS reached the {limit} MiB limit")
    return data


def lean(tmp):
    source = Path("Quantisation.lean").read_text(encoding="utf-8")
    names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
    output = timed(["lean", "-j1", "-DwarningAsError=true", "-o", tmp / "Quantisation.olean", "Quantisation.lean"],
                   limit=250).decode()
    proved = re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.MULTILINE)
    if not names or sorted(names) != sorted(name.split(".")[-1] for name in proved):
        raise SystemExit(f"incomplete axiom audit\n{output}")
    replay = timed(["leanchecker", "--fresh", "Quantisation"],
                   limit=250, env=dict(os.environ, LEAN_PATH=str(tmp)))
    if replay:
        print(replay.decode().strip(), file=sys.stderr)
    print(f"{len(names)} theorems with empty axiom sets", file=sys.stderr)


def run(tmp):
    for path in ROOT.glob("*.py"):
        if any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_bytes()))):
            raise SystemExit(f"optimisation-sensitive check in {path.name}")
    fast, safe = tmp / "fast", tmp / "safe"
    cc = [os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"]
    timed([*cc, "-O3", "verify.c", "-o", fast])
    timed([*cc, "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
           "-fno-omit-frame-pointer", "verify.c", "-o", safe])
    reports = [timed([sys.executable, *flags, "check.py", "--emit", fast, safe])
               for flags in MODES]
    if not reports[0] or len(set(reports)) != 1:
        raise SystemExit("isolated Python modes disagree")
    print("SHA-256", sha256(reports[0]).hexdigest(), file=sys.stderr)
    sys.stdout.buffer.write(reports[0])
    if reports[0] != Path("certificate.json").read_bytes():
        raise SystemExit("computed certificate differs from certificate.json")
    lean(tmp)
    print(timed([fast, "--bench"]).decode().strip(), file=sys.stderr)


if __name__ == "__main__":
    os.chdir(ROOT)
    os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
                      PYTHONDONTWRITEBYTECODE="1")
    if len(sys.argv) == 4 and sys.argv[1] == "--emit":
        emit(sys.argv[2:])
    elif len(sys.argv) == 1:
        with tempfile.TemporaryDirectory() as directory:
            run(Path(directory))
    else:
        raise SystemExit("usage: python3 -I -B check.py")
