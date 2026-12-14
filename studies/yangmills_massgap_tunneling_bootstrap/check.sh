#!/usr/bin/env bash
set -euo pipefail

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/ym_massgap_check.XXXXXX")"
trap 'rm -rf "$BUILD_DIR"' EXIT

echo "=== [1/7] Static hygiene and zero-float/zero-assert audit ==="
python3 -I -B - "$STUDY_DIR" <<'PY'
import ast
import os
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
max_bytes = 700 * 1024

for dirpath, dirnames, filenames in os.walk(root):
    dp = Path(dirpath)
    for forbidden in ("__pycache__", ".lake"):
        if forbidden in dirnames:
            raise RuntimeError(f"Forbidden directory present: {dp / forbidden}")
    for fn in filenames:
        p = dp / fn
        if p.is_symlink():
            raise RuntimeError(f"Symlink forbidden: {p}")
        sz = p.stat().st_size
        if sz >= max_bytes:
            raise RuntimeError(f"File exceeds 700 KiB limit ({sz} B): {p}")
        raw = p.read_bytes()
        if b"\r" in raw:
            raise RuntimeError(f"CRLF line ending detected in: {p}")

# Zero bare assert statements across all Python scripts and tests
for py_file in list((root / "python").glob("*.py")) + list((root / "tests").glob("*.py")):
    tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"Bare assert statement forbidden: {py_file}:{node.lineno}")

# Zero float/double/<math.h> tokens in C11 verifier code (comments stripped)
c_src = (root / "c" / "ym_massgap_cert.c").read_text(encoding="utf-8")
c_no_comments = re.sub(r"/\*.*?\*/", " ", c_src, flags=re.S)
c_no_comments = re.sub(r"//[^\n]*", " ", c_no_comments)
bad_c = re.findall(r"\b(?:float|double)\b|math\.h", c_no_comments)
if bad_c:
    raise RuntimeError(f"Floating-point token forbidden in C11 verifier: {bad_c[:5]}")

# Zero float/numpy/scipy/mpmath/decimal in core Python exact verifier
# (exact integer math.gcd / math.isqrt / math.lcm only)
py_ver_src = (root / "python" / "ym_massgap_exact.py").read_text(encoding="utf-8")
py_ver_tree = ast.parse(py_ver_src, filename="ym_massgap_exact.py")
allowed_math_int_ops = {"gcd", "isqrt", "lcm"}
for node in ast.walk(py_ver_tree):
    if isinstance(node, ast.Import):
        for alias in node.names:
            if alias.name in ("numpy", "scipy", "mpmath", "decimal", "cmath"):
                raise RuntimeError(f"Forbidden import in zero-float verifier: {alias.name}")
    elif isinstance(node, ast.ImportFrom):
        if node.module in ("numpy", "scipy", "mpmath", "decimal", "cmath"):
            raise RuntimeError(f"Forbidden import-from in zero-float verifier: {node.module}")
        if node.module == "math":
            for alias in node.names:
                if alias.name not in allowed_math_int_ops:
                    raise RuntimeError(f"Forbidden float math import: math.{alias.name}")
    elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
        if node.attr not in allowed_math_int_ops:
            raise RuntimeError(f"Forbidden float math attribute: math.{node.attr}")
    elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
        raise RuntimeError(f"float() call forbidden in zero-float verifier: line {node.lineno}")

print("Static hygiene PASS (0 symlinks, 0 CRLF, 0 bare asserts, 0 float/double in verifiers).")
PY

echo "=== [2/7] SHA256SUMS integrity check ==="
(cd "$STUDY_DIR" && sha256sum -c SHA256SUMS)

echo "=== [3/7] Compiling standalone C11 verifier (-O2 and ASan+UBSan) ==="
CC="${CC:-cc}"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror \
    "$STUDY_DIR/c/ym_massgap_cert.c" -o "$BUILD_DIR/ym_cert_o2"
"$CC" -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror \
    "$STUDY_DIR/c/ym_massgap_cert.c" -o "$BUILD_DIR/ym_cert_san"

echo "=== [4/7] 5-way byte-for-byte parity (3 Python modes + C11 -O2 + C11 ASan/UBSan) ==="
python3 -I -B "$STUDY_DIR/python/ym_massgap_exact.py" --verify-all "$STUDY_DIR/results" > "$BUILD_DIR/out_py_default.json"
python3 -I -O -B "$STUDY_DIR/python/ym_massgap_exact.py" --verify-all "$STUDY_DIR/results" > "$BUILD_DIR/out_py_opt.json"
python3 -I -B -W error "$STUDY_DIR/python/ym_massgap_exact.py" --verify-all "$STUDY_DIR/results" > "$BUILD_DIR/out_py_werror.json"
"$BUILD_DIR/ym_cert_o2" --verify-all "$STUDY_DIR/results" > "$BUILD_DIR/out_c_o2.json"
"$BUILD_DIR/ym_cert_san" --verify-all "$STUDY_DIR/results" > "$BUILD_DIR/out_c_san.json"

cmp -s "$BUILD_DIR/out_py_default.json" "$BUILD_DIR/out_py_opt.json"
cmp -s "$BUILD_DIR/out_py_default.json" "$BUILD_DIR/out_py_werror.json"
cmp -s "$BUILD_DIR/out_py_default.json" "$BUILD_DIR/out_c_o2.json"
cmp -s "$BUILD_DIR/out_py_default.json" "$BUILD_DIR/out_c_san.json"
echo "5-WAY BYTE-FOR-BYTE PARITY PASS ($(wc -c < "$BUILD_DIR/out_py_default.json") bytes)."

echo "=== [5/7] C11 Graded Diagonal Congruence Bareiss benchmark ==="
"$BUILD_DIR/ym_cert_o2" --bench-graded "$STUDY_DIR/results/wilkinson_tunneling_cliff.json" > "$BUILD_DIR/c_graded.json"
cat "$BUILD_DIR/c_graded.json"
python3 -I -B - "$BUILD_DIR/c_graded.json" <<'PY'
import json
from pathlib import Path
import sys

d = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
n = int(d.get("n_matrices", 0))
pd_ok = int(d.get("pd_verified", 0))
if n < 16 or pd_ok != n:
    raise RuntimeError(f"Graded Bareiss PD mismatch or count < 16: {d}")
bw_str = str(d.get("bit_width_reduction_factor", "0x")).rstrip("x")
sp_str = str(d.get("c11_speedup_factor", "0x")).rstrip("x")
if float(bw_str) < 3.0:
    raise RuntimeError(f"Bit-width reduction below 3x threshold: {d}")
if float(sp_str) < 3.0:
    raise RuntimeError(f"C11 speedup below 3x threshold: {d}")
print("C11 Graded Bareiss benchmark PASS.")
PY

echo "=== [6/7] 22-mutation adversarial suite (3 Python modes + C11) & Wilkinson audit ==="
python3 -I -B "$STUDY_DIR/tests/test_massgap_mutations.py" \
    --results-dir "$STUDY_DIR/results" \
    --py-verifier "$STUDY_DIR/python/ym_massgap_exact.py" \
    --c-bin "$BUILD_DIR/ym_cert_o2" \
    --py-mode default
python3 -I -O -B "$STUDY_DIR/tests/test_massgap_mutations.py" \
    --results-dir "$STUDY_DIR/results" \
    --py-verifier "$STUDY_DIR/python/ym_massgap_exact.py" \
    --py-mode opt
python3 -I -B -W error "$STUDY_DIR/tests/test_massgap_mutations.py" \
    --results-dir "$STUDY_DIR/results" \
    --py-verifier "$STUDY_DIR/python/ym_massgap_exact.py" \
    --py-mode werror

python3 -I -B "$STUDY_DIR/python/wilkinson_tunneling_audit.py" --verify-only --results-dir "$STUDY_DIR/results"
python3 -I -O -B "$STUDY_DIR/python/wilkinson_tunneling_audit.py" --verify-only --results-dir "$STUDY_DIR/results"
python3 -I -B -W error "$STUDY_DIR/python/wilkinson_tunneling_audit.py" --verify-only --results-dir "$STUDY_DIR/results"

echo "=== [7/7] Pure-Init Lean 4.36.0 proof and axiom audit ==="
if [ "${SKIP_LEAN:-0}" = "1" ]; then
    echo "SKIP_LEAN=1 set; skipping Lean build."
elif command -v lake >/dev/null 2>&1 && command -v lean >/dev/null 2>&1; then
    LEAN_TMP="$BUILD_DIR/lean_build"
    cp -r "$STUDY_DIR/lean" "$LEAN_TMP"
    (
        cd "$LEAN_TMP"
        lake build MassGapTunnelingCerts
        lake build VerifyAxioms
        LEANCHECKER_BIN=""
        if command -v leanchecker >/dev/null 2>&1; then
            LEANCHECKER_BIN="$(command -v leanchecker)"
        elif [ -x "${HOME}/.local/bin/leanchecker" ]; then
            LEANCHECKER_BIN="${HOME}/.local/bin/leanchecker"
        fi
        if [ -n "$LEANCHECKER_BIN" ]; then
            LEAN_PATH="$PWD/.lake/build/lib/lean" "$LEANCHECKER_BIN" --fresh MassGapTunnelingCerts
            LEAN_PATH="$PWD/.lake/build/lib/lean" "$LEANCHECKER_BIN" --fresh VerifyAxioms
        else
            echo "Note: leanchecker not found on PATH; skipping external kernel replay."
        fi
        LEAN_PATH="$PWD/.lake/build/lib/lean" lean VerifyAxioms.lean > "$BUILD_DIR/axioms.txt"
    )
    cat "$BUILD_DIR/axioms.txt"
    python3 -I -B - "$STUDY_DIR/lean/MassGapTunnelingCerts.lean" "$BUILD_DIR/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

src = Path(sys.argv[1]).read_text(encoding="utf-8")
src_no_block = re.sub(r"/-.*?-/", " ", src, flags=re.S)
src_no_comments = re.sub(r"--[^\n]*", " ", src_no_block)
for banned in ("sorry", "axiom", "omega", "native_decide", "Mathlib"):
    if re.search(rf"\b{banned}\b", src_no_comments):
        raise RuntimeError(f"Banned token `{banned}` found in Lean source.")

lines = [ln.strip() for ln in Path(sys.argv[2]).read_text(encoding="utf-8").splitlines() if ln.strip()]
if len(lines) < 25:
    raise RuntimeError(f"Expected >= 25 verified theorems in VerifyAxioms output, got {len(lines)}")
for ln in lines:
    ok = (
        ln.endswith("does not depend on any axioms")
        or ln.endswith("depends on axioms: [propext]")
    )
    if not ok:
        raise RuntimeError(f"Unexpected axiom dependency: {ln}")
print(f"Lean 4.36.0 pure-Init audit PASS ({len(lines)} theorems, axioms <= {{propext}}).")
PY
else
    echo "lake/lean not installed in environment; skipping Lean check."
fi

echo "ALL CHECKS PASSED."
