#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
verifier=python/verify_caelis_sleep_resolvent.py
source_c=src/caelis_sleep_resolvent_cert.c

echo '[1/5] Source hygiene'
python3 -I -B - <<'PY'
import ast
import os
import re
import stat
from pathlib import Path

home = re.compile(r"/(?:home|Users)/")
credential = re.compile(
    r"-----BEGIN [A-Z ]*PRIVATE KEY-----|(?:gh[pousr]_|github_pat_|sk\x2d)[\w-]{20,}|AKIA[A-Z0-9]{16}"
)
files = list(Path(".").rglob("*"))
workflow = Path("../../.github/workflows/verify-caelis-sleep-resolvent.yml")
if workflow.exists():
    files.append(workflow)
def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    in_line = False
    in_str = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                if depth == 0:
                    out.append(" ")
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
            continue
        if c == "-" and nxt == "-":
            in_line = True
            out.append(" ")
            i += 2
        elif c == "/" and nxt == "-":
            depth += 1
            out.append(" ")
            i += 2
        elif c == '"':
            in_str = True
            out.append(c)
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)

for path in files:
    if path.is_symlink():
        raise ValueError(f"symlink forbidden: {path}")
    if "__pycache__" in path.parts or path.suffix in (".pyc", ".pyo"):
        raise ValueError(f"bytecode artifact forbidden: {path}")
    if ".lake" in path.parts:
        raise ValueError(f"committed .lake build artifact forbidden: {path}")
    st = os.lstat(path)
    if stat.S_ISDIR(st.st_mode):
        continue
    if not stat.S_ISREG(st.st_mode):
        raise ValueError(f"non-regular file forbidden: {path}")
    data = path.read_bytes()
    if b"\r" in data or b"\0" in data:
        raise ValueError(f"non-text or carriage return in {path}")
    text = data.decode("utf-8")
    if any(rx.search(text) for rx in (home, credential)):
        raise ValueError(f"private path or credential in {path}")
    if path.suffix == ".py":
        for node in ast.walk(ast.parse(text)):
            if isinstance(node, ast.Assert) or (
                isinstance(node, ast.Constant)
                and isinstance(node.value, (float, complex))
            ):
                raise ValueError(f"unsafe check or inexact constant in {path} at {node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                raise ValueError(f"inexact constructor {node.func.id}() in {path} at {node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in ("math", "cmath", "numpy", "scipy", "decimal"):
                        raise ValueError(f"inexact math import {alias.name} in {path} at {node.lineno}")
            if isinstance(node, ast.ImportFrom) and node.module:
                if node.module.split(".")[0] in ("math", "cmath", "numpy", "scipy", "decimal"):
                    raise ValueError(f"inexact math import {node.module} in {path} at {node.lineno}")
    if path.suffix == ".c" and re.search(r"\b__int128\b", text):
        raise ValueError(f"non-standard __int128 in {path}")
    if path.suffix == ".lean":
        code = strip_lean_comments(text)
        if re.search(
            r"\b(?:sor" r"ry|admit|axi" r"om|native_" r"decide|unsafe|partial|implemented_by|extern|macro|macro_rules|elab)\b",
            code,
        ):
            raise ValueError(f"unverified declaration in {path}")
PY

compare() {
    cmp -s certificate.json "$1" || { echo "Certificate mismatch in $1" >&2; exit 1; }
}

echo '[2/5] Python exact arithmetic and 88-mutant suite'
python3 -I -B "$verifier" --out "$tmp/base.json"
python3 -I -O -B "$verifier" --out "$tmp/optimized.json"
python3 -I -B -W error "$verifier" --out "$tmp/warnings.json"
for run in base optimized warnings; do compare "$tmp/$run.json"; done
python3 -I -B - <<'PY'
import json
from pathlib import Path
result = json.loads(Path("certificate.json").read_bytes())
if (
    result["all_pass"] is not True
    or result["restored_control_ok"] is not True
    or not (result["mutants_killed"] == result["mutants_total"] == 88)
):
    raise RuntimeError("incomplete certificate")
PY

echo '[3/5] Optimized ISO C11 and kernel rates'
strict=(-std=c11 -Wall -Wextra -Werror -pedantic)
gcc -O3 "${strict[@]}" "$source_c" -o "$tmp/caelis_sleep_resolvent_cert" -lm
"$tmp/caelis_sleep_resolvent_cert" --out "$tmp/c.json"
compare "$tmp/c.json"
"$tmp/caelis_sleep_resolvent_cert" --bench

echo '[4/5] Address and undefined behavior sanitizers'
gcc -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie \
    "${strict[@]}" "$source_c" -o "$tmp/caelis_sleep_resolvent_cert_asan" -lm
"$tmp/caelis_sleep_resolvent_cert_asan" --out "$tmp/sanitized.json"
compare "$tmp/sanitized.json"
"$tmp/caelis_sleep_resolvent_cert_asan" --bench

echo '[5/5] Lean build, environment-wide zero-axiom audit, and fresh kernel replay'
mkdir "$tmp/lean"
cp lean/{lean-toolchain,lakefile.toml,lake-manifest.json,CaelisSleepResolvent.lean,VerifyAxioms.lean} "$tmp/lean/"
cd "$tmp/lean"
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake build
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake env lean VerifyAxioms.lean > "$tmp/dependencies"
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake env lean --stdin > "$tmp/env_audit" <<'LEAN_AUDIT'
import Lean
import CaelisSleepResolvent
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `CaelisSleepResolvent
    | throwError "module CaelisSleepResolvent not loaded"
  let constNames := env.header.moduleData[modIdx.toNat]!.constNames
  let mut allThms := 0
  let mut pubThms : Array String := #[]
  let mut withAx := 0
  let mut explicitPub : Array String := #[]
  for n in constNames do
    if let some (.thmInfo _) := env.find? n then
      allThms := allThms + 1
      let axs ← Lean.collectAxioms n
      if !axs.isEmpty then
        withAx := withAx + 1
        IO.println s!"AXIOM_DEPENDENCY {n} {axs.toList}"
      if !isPrivateName n then
        pubThms := pubThms.push n.toString
        if (← Lean.findDeclarationRanges? n).isSome then
          explicitPub := explicitPub.push n.toString
  if withAx != 0 then
    throwError s!"found {withAx} theorem constants with nonempty axiom dependencies"
  IO.println s!"SUMMARY ALL_THMS={allThms} PUB_THMS={pubThms.size} EXPLICIT_PUB={explicitPub.size} WITH_AX={withAx}"
  for name in explicitPub do
    IO.println s!"EXPLICIT {name}"
  for name in pubThms do
    IO.println s!"PUBLIC {name}"
LEAN_AUDIT
python3 -I -B - "$tmp/dependencies" "$tmp/env_audit" <<'PY'
import re
import sys
from pathlib import Path

def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    in_line = False
    in_str = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                if depth == 0:
                    out.append(" ")
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
            continue
        if c == "-" and nxt == "-":
            in_line = True
            out.append(" ")
            i += 2
        elif c == "/" and nxt == "-":
            depth += 1
            out.append(" ")
            i += 2
        elif c == '"':
            in_str = True
            out.append(c)
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)

EXPECTED_THEOREMS = 234
EXPECTED_PUBLIC_CONSTANTS = 357
EXPECTED_ALL_THEOREMS = 594
source = strip_lean_comments(Path("CaelisSleepResolvent.lean").read_text(encoding="utf-8"))
names = re.findall(
    r"^(?:[ \t]*@\[[^\]]+\][ \t]*\n?)*[ \t]*(?:public[ \t]+)?theorem[ \t]+([A-Za-z0-9_']+)\b",
    source,
    re.M,
)
verify_src = strip_lean_comments(Path("VerifyAxioms.lean").read_text(encoding="utf-8"))
commands = [s.strip() for s in verify_src.splitlines() if s.strip().startswith("#print")]
observed = [s.strip() for s in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines() if s.strip()]
env_lines = [s.strip() for s in Path(sys.argv[2]).read_text(encoding="utf-8").splitlines() if s.strip()]
env_summary = [s for s in env_lines if s.startswith("SUMMARY ")]
env_explicit = [s.split(" ", 1)[1] for s in env_lines if s.startswith("EXPLICIT ")]
env_public = [s.split(" ", 1)[1] for s in env_lines if s.startswith("PUBLIC ")]
if len(env_summary) != 1:
    raise RuntimeError("environment-wide zero-axiom audit missing unique SUMMARY:\n" + "\n".join(env_lines))
m_sum = re.fullmatch(
    r"SUMMARY ALL_THMS=(\d+) PUB_THMS=(\d+) EXPLICIT_PUB=(\d+) WITH_AX=(\d+)",
    env_summary[0],
)
if m_sum is None:
    raise RuntimeError(f"malformed environment audit summary: {env_summary[0]}")
all_thms, pub_thms, explicit_pub, with_ax = (int(g) for g in m_sum.groups())
if with_ax != 0:
    raise RuntimeError("environment-wide zero-axiom audit failed:\n" + "\n".join(env_lines))
if all_thms != EXPECTED_ALL_THEOREMS:
    raise RuntimeError(f"unexpected total theorem constant inventory: got {all_thms}, expected {EXPECTED_ALL_THEOREMS}")
if pub_thms != EXPECTED_PUBLIC_CONSTANTS:
    raise RuntimeError(f"unexpected summary public theorem constant count: got {pub_thms}, expected {EXPECTED_PUBLIC_CONSTANTS}")
if explicit_pub != EXPECTED_THEOREMS:
    raise RuntimeError(f"unexpected summary explicit theorem count: got {explicit_pub}, expected {EXPECTED_THEOREMS}")
expected = ["CaelisSleepResolvent." + name for name in names]
if len(set(names)) != len(names) or len(names) != EXPECTED_THEOREMS:
    raise RuntimeError(f"unexpected source theorem inventory: got {len(names)} (unique {len(set(names))}), expected {EXPECTED_THEOREMS}")
if sorted(env_explicit) != sorted(expected):
    raise RuntimeError(f"Lean elaborated explicit theorem set ({len(env_explicit)}) != source inventory ({len(expected)})")
if len(set(env_public)) != len(env_public) or len(env_public) != EXPECTED_PUBLIC_CONSTANTS:
    raise RuntimeError(f"unexpected elaborated public constant inventory: got {len(env_public)}, expected {EXPECTED_PUBLIC_CONSTANTS}")
if not set(expected).issubset(set(env_public)):
    raise RuntimeError("explicit theorem inventory is not a subset of elaborated public constants")
if sorted(commands) != sorted("#print axioms " + name for name in env_public):
    raise RuntimeError("VerifyAxioms.lean public-constant coverage mismatch")
if sorted(observed) != sorted(f"'{name}' does not depend on any axioms" for name in env_public):
    raise RuntimeError("unexpected dependency report\n" + "\n".join(observed))
print(f"THEOREMS={len(env_explicit)} PUBLIC_CONSTANTS={len(env_public)} ALL_THEOREMS={all_thms} AXIOMS=[] ({env_summary[0]})")
PY
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake env leanchecker --fresh CaelisSleepResolvent
echo 'PASS all five stages'
