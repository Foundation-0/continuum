#!/usr/bin/env bash
set -euo pipefail

export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""
export LC_ALL=C

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

RUN_SCIPY=0
SKIP_SHA=0
for arg in "$@"; do
  case "$arg" in
    --scipy) RUN_SCIPY=1 ;;
    --skip-sha) SKIP_SHA=1 ;;
    *)
      echo "Unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

PY="${PYTHON:-python3}"
SCIPY_PY="${SCIPY_PYTHON:-$PY}"

TMPDIR="$(mktemp -d "${TMPDIR:-/tmp}/w2_check.XXXXXX")"
trap 'rm -rf "$TMPDIR"' EXIT

echo "[1/9] Verifying SHA256SUMS integrity..."
if [[ "$SKIP_SHA" -eq 0 ]]; then
  sha256sum -c SHA256SUMS
else
  echo "  (--skip-sha enabled)"
fi

echo "[2/9] Checking zero symlinks, zero bytecode, zero CRLF, zero bare asserts, and AST/C11 purity..."
"$PY" -I -B - << 'PY'
import ast
import os
import re
import stat
from pathlib import Path

root = Path(".")
py_files = []
for p in sorted(root.rglob("*")):
    if p.is_symlink():
        raise SystemExit(f"Symlink forbidden: {p}")
    if p.name == "__pycache__" or p.suffix in (".pyc", ".pyo"):
        raise SystemExit(f"Bytecode artifact forbidden: {p}")
    st = os.lstat(p)
    if stat.S_ISDIR(st.st_mode):
        continue
    if not stat.S_ISREG(st.st_mode):
        raise SystemExit(f"Non-regular file forbidden: {p}")
    raw = p.read_bytes()
    if b"\r\n" in raw:
        raise SystemExit(f"CRLF line endings forbidden: {p}")
    if p.suffix == ".py":
        py_files.append(p)

# Zero bare asserts across ALL .py files
for p in py_files:
    tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise SystemExit(f"Bare assert forbidden in {p}:{node.lineno}")

# Strict zero-float + stdlib-only AST check on pure-exact Python scripts
exact_py = [
    Path("exact_cliff_guard.py"),
    Path("test_mutations_w2.py"),
]
allowed_exact_imports = {
    "fractions", "hashlib", "json", "math", "pathlib",
    "subprocess", "sys", "tempfile",
}
allowed_math_attrs = {"gcd", "isqrt"}

# Stdlib + optional daytona SDK import check on off-host shard orchestrator
stdlib_cli_py = [Path("deploy/run_offhost_shards.py")]
allowed_cli_imports = allowed_exact_imports | {"argparse", "os", "urllib", "daytona"}

for p in stdlib_cli_py:
    tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in allowed_cli_imports:
                    raise SystemExit(f"Non-allowed import {alias.name} in {p}:{node.lineno}")
        if isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top not in allowed_cli_imports:
                raise SystemExit(f"Non-allowed from-import {node.module} in {p}:{node.lineno}")

for p in exact_py:
    tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise SystemExit(f"Float literal forbidden in {p}:{node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise SystemExit(f"float() call forbidden in {p}:{node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in allowed_exact_imports:
                    raise SystemExit(f"Non-allowed import {alias.name} in {p}:{node.lineno}")
        if isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top not in allowed_exact_imports:
                raise SystemExit(f"Non-allowed from-import {node.module} in {p}:{node.lineno}")
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
            if node.attr not in allowed_math_attrs:
                raise SystemExit(f"Non-integer math.{node.attr} forbidden in {p}:{node.lineno}")

# Static token check on zero-float, zero-heap C11 exact Tier-2 core
def strip_c_comments_and_strings(src):
    out = re.sub(r"/\*.*?\*/", " ", src, flags=re.S)
    out = re.sub(r"//[^\n]*", " ", out)
    out = re.sub(r'"(?:\\.|[^"\\])*"', '""', out)
    return out

forbidden_c = re.compile(r"\b(float|double|malloc|calloc|realloc|free|__int128|__uint128_t)\b|math\.h")
for cp in [Path("exact_tier2_core.h"), Path("exact_tier2_core.c")]:
    cleaned = strip_c_comments_and_strings(cp.read_text(encoding="utf-8"))
    m = forbidden_c.search(cleaned)
    if m:
        raise SystemExit(f"Forbidden token {m.group(0)!r} in zero-float/zero-heap core {cp}")

print(f"STATIC_HYGIENE_OK py_files={len(py_files)} exact_py={len(exact_py)}")
PY

echo "[3/9] Compiling ISO C11 adaptive guard (-O3 and ASan/UBSan)..."
gcc -std=c11 -O3 -pedantic-errors -Wall -Wextra -Werror \
  exact_cliff_guard.c exact_tier2_core.c -lm -o "$TMPDIR/guard_o3"
gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  -pedantic-errors -Wall -Wextra -Werror \
  exact_cliff_guard.c exact_tier2_core.c -lm -o "$TMPDIR/guard_asan"

echo "[4/9] Verifying 5-way byte-identical parity on golden_w2_certificate.txt (168 cases)..."
"$PY" -I -B exact_cliff_guard.py --verify golden_w2_certificate.txt > "$TMPDIR/g_py1.out" 2> "$TMPDIR/g_py1.err"
"$PY" -I -O -B exact_cliff_guard.py --verify golden_w2_certificate.txt > "$TMPDIR/g_py2.out" 2> "$TMPDIR/g_py2.err"
"$PY" -I -B -W error exact_cliff_guard.py --verify golden_w2_certificate.txt > "$TMPDIR/g_py3.out" 2> "$TMPDIR/g_py3.err"
"$TMPDIR/guard_o3" --verify golden_w2_certificate.txt > "$TMPDIR/g_o3.out" 2> "$TMPDIR/g_o3.err"
"$TMPDIR/guard_asan" --verify golden_w2_certificate.txt > "$TMPDIR/g_asan.out" 2> "$TMPDIR/g_asan.err"

for f in g_py1 g_py2 g_py3 g_o3 g_asan; do
  test ! -s "$TMPDIR/${f}.err"
  test -s "$TMPDIR/${f}.out"
done
cmp -s "$TMPDIR/g_py1.out" "$TMPDIR/g_py2.out"
cmp -s "$TMPDIR/g_py1.out" "$TMPDIR/g_py3.out"
cmp -s "$TMPDIR/g_py1.out" "$TMPDIR/g_o3.out"
cmp -s "$TMPDIR/g_py1.out" "$TMPDIR/g_asan.out"
cat "$TMPDIR/g_py1.out"

echo "[5/9] Generating full 10,600-case exact binary64 manifest and verifying 5-way parity..."
"$PY" -I -B exact_cliff_guard.py --generate-full "$TMPDIR/full_10600.txt" > /dev/null
"$PY" -I -B exact_cliff_guard.py --verify "$TMPDIR/full_10600.txt" > "$TMPDIR/f_py1.out" 2> "$TMPDIR/f_py1.err"
"$PY" -I -O -B exact_cliff_guard.py --verify "$TMPDIR/full_10600.txt" > "$TMPDIR/f_py2.out" 2> "$TMPDIR/f_py2.err"
"$PY" -I -B -W error exact_cliff_guard.py --verify "$TMPDIR/full_10600.txt" > "$TMPDIR/f_py3.out" 2> "$TMPDIR/f_py3.err"
"$TMPDIR/guard_o3" --verify "$TMPDIR/full_10600.txt" > "$TMPDIR/f_o3.out" 2> "$TMPDIR/f_o3.err"
"$TMPDIR/guard_asan" --verify "$TMPDIR/full_10600.txt" > "$TMPDIR/f_asan.out" 2> "$TMPDIR/f_asan.err"

for f in f_py1 f_py2 f_py3 f_o3 f_asan; do
  test ! -s "$TMPDIR/${f}.err"
  test -s "$TMPDIR/${f}.out"
done
cmp -s "$TMPDIR/f_py1.out" "$TMPDIR/f_py2.out"
cmp -s "$TMPDIR/f_py1.out" "$TMPDIR/f_py3.out"
cmp -s "$TMPDIR/f_py1.out" "$TMPDIR/f_o3.out"
cmp -s "$TMPDIR/f_py1.out" "$TMPDIR/f_asan.out"
cat "$TMPDIR/f_py1.out"

echo "[6/9] Verifying C11 adaptive guard telemetry (0/10,600 flips, 0/2,000 S4 esc, <5% S5 esc)..."
"$TMPDIR/guard_o3" --guard-report "$TMPDIR/full_10600.txt" > "$TMPDIR/guard_o3.json"
"$TMPDIR/guard_asan" --guard-report "$TMPDIR/full_10600.txt" > "$TMPDIR/guard_asan.json"
cmp -s "$TMPDIR/guard_o3.json" "$TMPDIR/guard_asan.json"
"$PY" -I -B - "$TMPDIR/guard_o3.json" << 'PY'
import json, sys
from pathlib import Path
g = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
if g["total_cases"] != 10600 or g["silent_flips"] != 0:
    raise SystemExit(f"Guard failed soundness: {g}")
for s in ("S4_CTRL_SPD", "S4_CTRL_IND", "S4_DCMAT"):
    if g["suites"][s]["tier2_escalated"] != 0 or g["suites"][s]["silent_flips"] != 0:
        raise SystemExit(f"Guard unnecessary escalation or FP on {s}: {g['suites'][s]}")
if g["suites"]["S5_LATENCY"]["tier2_escalated"] >= 50:
    raise SystemExit(f"S5 escalation >= 5%: {g['suites']['S5_LATENCY']}")
print(f"GUARD_TELEMETRY_OK total={g['total_cases']} silent_flips=0 s4_esc=0 s5_esc={g['suites']['S5_LATENCY']['tier2_escalated']}/1000")
PY

echo "[7/9] Running 36-mutant adversarial mutation-kill suite across 3 Python modes + C11 O3 + ASan/UBSan..."
"$PY" -I -B test_mutations_w2.py "$TMPDIR/guard_o3" "$TMPDIR/guard_asan" > "$TMPDIR/m1.out"
"$PY" -I -O -B test_mutations_w2.py "$TMPDIR/guard_o3" "$TMPDIR/guard_asan" > "$TMPDIR/m2.out"
"$PY" -I -B -W error test_mutations_w2.py "$TMPDIR/guard_o3" "$TMPDIR/guard_asan" > "$TMPDIR/m3.out"
cmp -s "$TMPDIR/m1.out" "$TMPDIR/m2.out"
cmp -s "$TMPDIR/m1.out" "$TMPDIR/m3.out"
cat "$TMPDIR/m1.out"

echo "[8/9] Verifying 16-shard off-host manifest dry run + C11 shard parity..."
"$PY" -I -B deploy/run_offhost_shards.py --dry-run --verify-c11

if [[ "$RUN_SCIPY" -eq 1 ]]; then
  echo "[9/9] Running live NumPy/SciPy differential benchmark (--scipy)..."
  "$SCIPY_PY" -I -B compare_scipy_w2.py "$TMPDIR/live_report.json" 60
  "$PY" -I -B - "$TMPDIR/live_report.json" w2_10600_benchmark_report.json << 'PY'
import json, sys
from pathlib import Path
live = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
ref = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
if not live["all_kill_gates_pass"]:
    raise SystemExit(f"Live SciPy kill gates failed: {live['kill_gates']}")
if live["verification_digest"]["verdict_sha256"] != ref["verification_digest"]["verdict_sha256"]:
    raise SystemExit("Live SciPy verdict_sha256 mismatch vs committed report!")
print("LIVE_SCIPY_BENCHMARK_OK all_kill_gates_pass=true")
PY
else
  echo "[9/9] Skipping live NumPy/SciPy benchmark (pass --scipy to run)."
fi

echo "ALL CHECKS PASSED."
