#!/usr/bin/env bash
set -euo pipefail

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[1/5] Compiling zero-float ISO C11 verifier (-O2 and ASan/UBSan)..."
cc -std=c11 -O2 -Wall -Wextra -Werror \
  -o "$TMP_DIR/ym_ortho_cert_o2" \
  "$STUDY_DIR/c/ym_ortho_cert.c"
cc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  -Wall -Wextra -Werror \
  -o "$TMP_DIR/ym_ortho_cert_san" \
  "$STUDY_DIR/c/ym_ortho_cert.c"

echo "[2/5] Running 5-way byte-for-byte parity check (3 Python modes + C11 -O2 + C11 ASan/UBSan)..."
python3 -I -B "$STUDY_DIR/python/run_study.py" --verify-only --results-dir "$STUDY_DIR/results" > "$TMP_DIR/p1.txt"
python3 -I -O -B "$STUDY_DIR/python/run_study.py" --verify-only --results-dir "$STUDY_DIR/results" > "$TMP_DIR/p2.txt"
python3 -I -B -W error "$STUDY_DIR/python/run_study.py" --verify-only --results-dir "$STUDY_DIR/results" > "$TMP_DIR/p3.txt"
"$TMP_DIR/ym_ortho_cert_o2" --verify-all "$STUDY_DIR/results" > "$TMP_DIR/c1.txt"
"$TMP_DIR/ym_ortho_cert_san" --verify-all "$STUDY_DIR/results" > "$TMP_DIR/c2.txt"

test -s "$TMP_DIR/p1.txt"
cmp -s "$TMP_DIR/p1.txt" "$TMP_DIR/p2.txt"
cmp -s "$TMP_DIR/p1.txt" "$TMP_DIR/p3.txt"
cmp -s "$TMP_DIR/p1.txt" "$TMP_DIR/c1.txt"
cmp -s "$TMP_DIR/p1.txt" "$TMP_DIR/c2.txt"
cat "$TMP_DIR/p1.txt"

echo "[3/5] Running 24 strict mutations/checks across 3 isolated Python modes + C11..."
python3 -I -B "$STUDY_DIR/tests/test_ym_ortho_mutations.py" --c-bin "$TMP_DIR/ym_ortho_cert_o2"
python3 -I -O -B "$STUDY_DIR/tests/test_ym_ortho_mutations.py" --c-bin "$TMP_DIR/ym_ortho_cert_o2"
python3 -I -B -W error "$STUDY_DIR/tests/test_ym_ortho_mutations.py" --c-bin "$TMP_DIR/ym_ortho_cert_o2"

echo "[4/5] Verifying SHA256SUMS..."
(cd "$STUDY_DIR" && sha256sum --check --strict SHA256SUMS)

echo "[5/5] Verifying hygiene (file size < 700 KiB, zero CRLF/symlinks/__pycache__/.lake)..."
python3 -I -B - "$STUDY_DIR" << 'PY'
import os
import stat
import sys
from pathlib import Path

root = Path(sys.argv[1])
max_bytes = 700 * 1024
for p in sorted(root.rglob("*")):
    if p.is_symlink():
        raise SystemExit(f"Symlink forbidden: {p}")
    if p.name in ("__pycache__", ".lake") or p.suffix in (".pyc", ".pyo"):
        raise SystemExit(f"Build/bytecode artifact forbidden: {p}")
    st = os.lstat(p)
    if stat.S_ISDIR(st.st_mode):
        continue
    if not stat.S_ISREG(st.st_mode):
        raise SystemExit(f"Non-regular file forbidden: {p}")
    if st.st_size >= max_bytes:
        raise SystemExit(f"File exceeds 700 KiB limit ({st.st_size} B): {p}")
    if b"\r" in p.read_bytes():
        raise SystemExit(f"CRLF detected in {p}")
print("HYGIENE_OK")
PY

echo "ALL CHECKS PASSED."
