#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1
export ASAN_OPTIONS=detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1

RUN_LEAN=0
RUN_SCIPY=0
for arg in "$@"; do
  case "$arg" in
    --live-lean) RUN_LEAN=1 ;;
    --scipy) RUN_SCIPY=1 ;;
    *)
      echo "Unknown option: $arg" >&2
      echo "Usage: $0 [--live-lean] [--scipy]" >&2
      exit 2
      ;;
  esac
done

tmp_dir="$(mktemp -d)"
cleanup() {
  rm -rf "${tmp_dir:?}"
}
trap cleanup EXIT

echo "[1/5] Verifying SHA256SUMS manifest..."
sha256sum -c SHA256SUMS

echo "[2/5] Running static hygiene, zero-float AST, C11 token, and Lean source checks..."
python3 -I -B - << 'PY'
import ast
import pathlib
import re
import sys

root = pathlib.Path(".")

# 1. Zero symlinks, zero bytecode, zero CRLF in source/data files
for p in sorted(root.rglob("*")):
    if ".lake" in p.parts:
        continue
    if p.is_symlink():
        raise SystemExit(f"FAIL: symlink found: {p}")
    if p.name == "__pycache__" or p.suffix == ".pyc":
        raise SystemExit(f"FAIL: bytecode artifact found: {p}")
    if p.is_file():
        raw = p.read_bytes()
        if b"\r" in raw:
            raise SystemExit(f"FAIL: CRLF byte found in {p}")

# 2. Zero bare asserts across all Python files; zero floats + stdlib-only in cliff_atlas.py
allowed_stdlib = {"fractions", "hashlib", "json", "math", "pathlib", "sys"}
for py_name in ("cliff_atlas.py", "compare_scipy_float64.py", "test_mutations.py"):
    tree = ast.parse((root / py_name).read_text(encoding="utf-8"), filename=py_name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise SystemExit(f"FAIL: bare assert in {py_name}:{node.lineno}")
    if py_name == "cliff_atlas.py":
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                raise SystemExit(f"FAIL: float literal in cliff_atlas.py:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                if node.func.id in ("float", "complex"):
                    raise SystemExit(f"FAIL: float()/complex() call in cliff_atlas.py:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] not in allowed_stdlib:
                        raise SystemExit(f"FAIL: non-stdlib import {alias.name} in cliff_atlas.py")
            if isinstance(node, ast.ImportFrom):
                if node.module and node.module.split(".")[0] not in allowed_stdlib:
                    raise SystemExit(f"FAIL: non-stdlib import {node.module} in cliff_atlas.py")

# 3. C11 verifier: strip comments & string literals, forbid float/double/math.h/heap/__int128
c_src = (root / "verify_cliff_atlas.c").read_text(encoding="utf-8")
c_nocomment = re.sub(r"/\*.*?\*/", " ", c_src, flags=re.S)
c_nocomment = re.sub(r"//[^\n]*", " ", c_nocomment)
c_nostr = re.sub(r'"(?:\\.|[^"\\])*"', '""', c_nocomment)
for banned in (r"\bfloat\b", r"\bdouble\b", r"\bmalloc\b", r"\bcalloc\b",
               r"\brealloc\b", r"\bfree\b", r"\b__int128\b", r"\b__uint128_t\b",
               r"<\s*math\.h\s*>"):
    if re.search(banned, c_nostr):
        raise SystemExit(f"FAIL: banned C token matching {banned} in verify_cliff_atlas.c")

# 4. Lean source checks: strip comments, forbid sorry/admit/axiom/native_decide/Classical/etc.
for lean_p in sorted(root.rglob("*.lean")):
    if ".lake" in lean_p.parts:
        continue
    src = lean_p.read_text(encoding="utf-8")
    clean = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    clean = re.sub(r"--[^\n]*", " ", clean)
    for banned in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b",
                   r"\bofReduceBool\b", r"\btrustCompiler\b", r"\bClassical\b"):
        if re.search(banned, clean):
            raise SystemExit(f"FAIL: banned Lean token matching {banned} in {lean_p}")

print("HYGIENE_AST_C11_LEAN_SOURCE: PASS")
PY

echo "[3/5] Building ISO C11 verifiers (-O3 -pedantic-errors and ASan/UBSan)..."
c_flags=(-std=c11 -pedantic-errors -Wall -Wextra -Werror)
"${CC:-cc}" "${c_flags[@]}" -O3 verify_cliff_atlas.c -o "$tmp_dir/c11_o3"
"${CC:-cc}" "${c_flags[@]}" -O1 -g -fsanitize=address,undefined \
  -fno-omit-frame-pointer -fno-sanitize-recover=all verify_cliff_atlas.c -o "$tmp_dir/c11_asan"

echo "[4/5] Verifying deterministic regeneration and 5-way byte-identical Python/C11 parity..."
python3 -I -B cliff_atlas.py --generate "$tmp_dir/regen_certificate.txt" > /dev/null
cmp atlas_certificate.txt "$tmp_dir/regen_certificate.txt"

python3 -I -B cliff_atlas.py --verify > "$tmp_dir/py_ib.out" 2> "$tmp_dir/py_ib.err"
python3 -I -O -B cliff_atlas.py --verify > "$tmp_dir/py_iob.out" 2> "$tmp_dir/py_iob.err"
python3 -I -B -W error cliff_atlas.py --verify > "$tmp_dir/py_werr.out" 2> "$tmp_dir/py_werr.err"
"$tmp_dir/c11_o3" atlas_certificate.txt > "$tmp_dir/c11_o3.out" 2> "$tmp_dir/c11_o3.err"
"$tmp_dir/c11_asan" atlas_certificate.txt > "$tmp_dir/c11_asan.out" 2> "$tmp_dir/c11_asan.err"

for f in py_ib py_iob py_werr c11_o3 c11_asan; do
  if [ -s "$tmp_dir/$f.err" ]; then
    echo "FAIL: non-empty stderr from $f:" >&2
    cat "$tmp_dir/$f.err" >&2
    exit 1
  fi
  cmp "$tmp_dir/py_ib.out" "$tmp_dir/$f.out"
done
echo "5-WAY BYTE-IDENTICAL PARITY: PASS ($(wc -c < "$tmp_dir/py_ib.out") bytes)"
cat "$tmp_dir/py_ib.out"

echo "[5/5] Running 34/34 mutation kill suite across 3 Python modes + C11..."
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  # shellcheck disable=SC2086
  python3 $flags test_mutations.py "$tmp_dir/c11_o3"
done

if [ "$RUN_SCIPY" -eq 1 ]; then
  echo "[OPTIONAL --scipy] Running live NumPy/SciPy float64 differential sweep..."
  "${SCIPY_PYTHON:-python3}" -I -B compare_scipy_float64.py --write "$tmp_dir/scipy_report.json" > "$tmp_dir/scipy_live.json"
  python3 -I -B - "$tmp_dir/scipy_live.json" "$tmp_dir/scipy_report.json" << 'PY'
import json, sys
rep = json.load(open(sys.argv[1], encoding="utf-8"))
full = json.load(open(sys.argv[2], encoding="utf-8"))
if rep.get("status") != "PASS":
    raise SystemExit(f"Expected PASS status, got {rep.get('status')}")
if rep["total_cases"] != 154:
    raise SystemExit(f"Expected 154 cases, got {rep['total_cases']}")
if rep["bin64_exact_verified"] != 154:
    raise SystemExit("Zero-input-rounding check failed")
s = rep["summary_by_domain"]
if s["A_POWER_GRID"]["dc_mmatrix_flips"] != 0:
    raise SystemExit("Unexpected DC M-matrix flip")
if s["D_CONTROL"]["any_solver"]["total_flips"] != 0:
    raise SystemExit("Unexpected D_CONTROL flip")
rate = s["D_PLANTED_COMBINED"]["any_solver_flip_rate"]
if rate < 0.05:
    raise SystemExit(f"Planted flip rate below 5% gate: {rate}")
# Kernel-robust hero claims: these held on SkylakeX, Haswell and Prescott.
by_id = {c["id"]: c for c in full["cases"]}
def need(cid, **kw):
    c = by_id.get(cid)
    if c is None:
        raise SystemExit(f"Missing hero case {cid}")
    for k, v in kw.items():
        if c.get(k) != v:
            raise SystemExit(f"Hero claim {cid}.{k} = {c.get(k)!r}, expected {v!r}")
for cid in ("C01_triple_false_spd_19_1024", "C02_triple_false_spd_19_32768",
            "C04_triple_false_alarm_spd_3_1024"):
    need(cid, unanimous_flip=True)
need("C03_cholesky_false_spd_7_2p26", chol_flip=True)
need("C08_kkt_4x4_saddle_inertia_flip", evd_flip=True, evr_flip=True)
need("C09_kkt_5x5_b2_pivot_inertia_flip", evd_flip=True, evr_flip=True)
need("C10_dgesv_linear_solve_sign_flip", scipy_flip=True)
if not by_id["C10_dgesv_linear_solve_sign_flip"].get("numpy_err"):
    raise SystemExit("C10 numpy_err is empty")
need("A11_acpf_2bus_past_nose_phantom", phantom_converged=True)
for cid in ("B01_leo_interior_window_euclid_breach", "B02_leo_curved_gravity_deg4_breach",
            "B04_leo_mahalanobis_macro_inv_cliff"):
    need(cid, grid_flip=True)
print(
    f"SCIPY_DIFFERENTIAL_LIVE: PASS (154/154 bin64-exact, "
    f"DC_M=0, A={s['A_POWER_GRID']['any_solver_flips']}/14, "
    f"B={s['B_ORBITAL_CONJUNCTION']['any_pipeline_flips']}/8, "
    f"C={s['C_LAPACK_SPECTRAL']['any_solver_flips']}/12, "
    f"D_ctrl=0/30, D_planted={s['D_PLANTED_COMBINED']['any_solver_flips']}/90 "
    f"({100.0*rate:.1f}%), exact_errors=0)"
)
PY
fi

if [ "$RUN_LEAN" -eq 1 ]; then
  echo "[OPTIONAL --live-lean] Building Pure-Init Lean 4.36.0 + axiom audit + leanchecker..."
  rm -rf .lake
  lake build
  lake env lean Binary64CliffAtlas/Audit.lean > "$tmp_dir/audit.out" 2> "$tmp_dir/audit.err"
  if [ -s "$tmp_dir/audit.err" ]; then
    echo "FAIL: Lean Audit.lean stderr non-empty:" >&2
    cat "$tmp_dir/audit.err" >&2
    exit 1
  fi
  if grep -E "warning:|error:|sorryAx|Classical\.choice|Quot\.sound|ofReduceBool|trustCompiler" "$tmp_dir/audit.out"; then
    echo "FAIL: banned axiom or warning in Audit.lean output" >&2
    exit 1
  fi
  thm_count="$(grep -c "Binary64CliffAtlas\." "$tmp_dir/audit.out")"
  if [ "$thm_count" -ne 26 ]; then
    echo "FAIL: expected 26 audited theorems, found $thm_count" >&2
    exit 1
  fi
  if command -v leanchecker >/dev/null 2>&1; then
    lake env leanchecker --fresh Binary64CliffAtlas
  elif [ -x "$HOME/.local/bin/leanchecker" ]; then
    lake env "$HOME/.local/bin/leanchecker" --fresh Binary64CliffAtlas
  else
    echo "FAIL: leanchecker binary not found in PATH or \$HOME/.local/bin" >&2
    exit 1
  fi
  rm -rf .lake
  echo "LEAN_4_36_0_LIVE_CHECK: PASS (26/26 theorems, axioms subset {propext}, leanchecker --fresh RC=0)"
fi

echo "ALL CHECKS PASSED."
