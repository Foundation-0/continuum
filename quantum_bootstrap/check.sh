#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_BUILD="${TMPDIR:-/tmp}/qbootstrap_check_$$"
mkdir -p "$TMP_BUILD"
trap 'rm -rf "$TMP_BUILD"' EXIT

echo "=== [1/6] SHA256SUMS integrity check ==="
(cd "$SCRIPT_DIR" && sha256sum -c SHA256SUMS >/dev/null)
echo "SHA256SUMS_OK"

echo "=== [2/6] 3-mode stdlib Python selftest (-I -B, -I -O -B, -I -B -W error) ==="
python3 -I -B "$SCRIPT_DIR/python/qbootstrap_exact.py" --selftest
python3 -I -O -B "$SCRIPT_DIR/python/qbootstrap_exact.py" --selftest
python3 -I -B -W error "$SCRIPT_DIR/python/qbootstrap_exact.py" --selftest

echo "=== [3/6] 3-mode zero-float Python full certificate verification ==="
python3 -I -B "$SCRIPT_DIR/python/run_study.py" --verify-only
python3 -I -O -B "$SCRIPT_DIR/python/run_study.py" --verify-only
python3 -I -B -W error "$SCRIPT_DIR/python/run_study.py" --verify-only

echo "=== [4/6] Build & run ISO C11 zero-float verifier (-O2 and ASan/UBSan, zero -lm) ==="
CC_BIN="${CC:-gcc}"
TMPDIR="$TMP_BUILD" "$CC_BIN" -std=c11 -O2 -Wall -Wextra -Werror \
  "$SCRIPT_DIR/c/qbootstrap_cert.c" -o "$TMP_BUILD/qbootstrap_cert_opt"
TMPDIR="$TMP_BUILD" "$CC_BIN" -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
  "$SCRIPT_DIR/c/qbootstrap_cert.c" -o "$TMP_BUILD/qbootstrap_cert_asan"

"$TMP_BUILD/qbootstrap_cert_opt" --selftest
"$TMP_BUILD/qbootstrap_cert_asan" --selftest
"$TMP_BUILD/qbootstrap_cert_opt" --verify-dir "$SCRIPT_DIR/results"
"$TMP_BUILD/qbootstrap_cert_asan" --verify-dir "$SCRIPT_DIR/results"

echo "=== [5/6] 3-mode 18/18 dual-oracle mutation & hygiene suite ==="
python3 -I -B "$SCRIPT_DIR/tests/test_qbootstrap_mutations.py" --c-bin "$TMP_BUILD/qbootstrap_cert_opt"
python3 -I -O -B "$SCRIPT_DIR/tests/test_qbootstrap_mutations.py" --c-bin "$TMP_BUILD/qbootstrap_cert_opt"
python3 -I -B -W error "$SCRIPT_DIR/tests/test_qbootstrap_mutations.py" --c-bin "$TMP_BUILD/qbootstrap_cert_asan"

echo "=== [6/6] Bytecode & file-size hygiene check (0 __pycache__/.pyc/.lake, all files <800 KB) ==="
if find "$SCRIPT_DIR" \( -name "__pycache__" -o -name "*.pyc" -o -name ".lake" \) | grep -q .; then
  echo "FAIL: bytecode or .lake artifacts detected under $SCRIPT_DIR" >&2
  exit 1
fi
if find "$SCRIPT_DIR" -type f -size +800000c | grep -q .; then
  echo "FAIL: file exceeding 800,000 bytes detected under $SCRIPT_DIR" >&2
  find "$SCRIPT_DIR" -type f -size +800000c -ls >&2
  exit 1
fi
echo "QBOOTSTRAP_CHECK_SH_ALL_PASS=1"
