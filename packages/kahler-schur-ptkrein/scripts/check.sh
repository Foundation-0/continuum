#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Re-run every machine check of this package. Needs: elan (the toolchain is pinned by
# `lean-toolchain`) and python3. No network access beyond the toolchain download, no Mathlib.
#
#   scripts/check.sh                all checks
#   scripts/check.sh --quick        skip the from-scratch kernel replay
#   LAKE_SERIAL=1 scripts/check.sh  build Lean modules sequentially on memory-constrained hosts
set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/6  lake build (Challenge, Solution, and all KahlerSchurPTKrein modules)"
if [ "${LAKE_SERIAL:-0}" = "1" ]; then
  for mod in \
    KahlerSchurPTKrein.Defs \
    KahlerSchurPTKrein.GaussInt \
    KahlerSchurPTKrein.KahlerSchur \
    KahlerSchurPTKrein.SingularAssociator \
    KahlerSchurPTKrein.CholeskyDD \
    KahlerSchurPTKrein.PTKrein \
    KahlerSchurPTKrein.Bridge \
    KahlerSchurPTKrein \
    Challenge \
    Solution; do
    lake build "$mod"
  done
else
  lake build
fi

step "2/6  source hygiene"
proofs=(Solution.lean KahlerSchurPTKrein.lean KahlerSchurPTKrein/*.lean)
if grep -nE '(^|[^`A-Za-z_.])(sorry|native_decide|implemented_by|extern|ofReduceBool)([^`A-Za-z_]|$)' \
     "${proofs[@]}"; then
  fail "escape hatch found in proof sources"
fi
if grep -nE '^[[:space:]]*(private |protected |public )?(axiom|opaque|unsafe|set_option)[[:space:]]' \
     "${proofs[@]}" Challenge.lean; then
  fail "axiom / opaque / unsafe / set_option declaration found"
fi
if grep -nE '^[[:space:]]*(public[[:space:]]+)?import ' Challenge.lean; then
  fail "Challenge.lean must not import anything (it is the self-contained specification)"
fi
for f in Challenge.lean "${proofs[@]}"; do
  first=$(awk 'BEGIN { c = 0 }
    { if (c == 0 && $0 ~ /^\/-/) c = 1
      if (c == 1) { if ($0 ~ /-\/[[:space:]]*$/) c = 0; next }
      if ($0 ~ /^[[:space:]]*$/ || $0 ~ /^--/) next
      print; exit }' "$f")
  [ "$first" = "module" ] || fail "$f does not begin with the module header"
done
echo "no sorry, native_decide, axiom, opaque, unsafe or set_option in ${#proofs[@]} proof files; every Lean file is a module"

step "3/6  Challenge.lean: review surface, Defs.lean identity, and 28-theorem parity"
lines=$(wc -l < Challenge.lean | tr -d ' ')
bytes=$(wc -c < Challenge.lean | tr -d ' ')
[ "$lines" -le 300 ] || fail "Challenge.lean has $lines lines; review-surface target is <= 300"
[ "$bytes" -le 32768 ] || fail "Challenge.lean has $bytes bytes; review-surface target is <= 32 KiB"
n=$(grep -n '^end KahlerSchurPTKrein$' KahlerSchurPTKrein/Defs.lean | head -1 | cut -d: -f1)
[ -n "$n" ] || fail "cannot locate the end of the definitions in KahlerSchurPTKrein/Defs.lean"
n=$((n - 1))
cmp <(head -n "$n" KahlerSchurPTKrein/Defs.lean) <(head -n "$n" Challenge.lean) \
  || fail "the definition block of Challenge.lean differs from KahlerSchurPTKrein/Defs.lean"
if tail -n +"$((n + 1))" Challenge.lean \
     | grep -nE '^[[:space:]]*(def|abbrev|structure|class|instance|inductive|notation|macro|syntax|attribute)[[:space:]]'; then
  fail "Challenge.lean declares something other than theorems after the shared definitions"
fi
names() { grep -E '^theorem ' "$1" | sed -E 's/^theorem ([A-Za-z0-9_'"'"']+).*/\1/'; }
cfg=$(grep -oE '"KahlerSchurPTKrein\.[A-Za-z0-9_'"'"']+"' comparator.json | tr -d '"' | sed 's/^KahlerSchurPTKrein\.//')
[ "$(names Challenge.lean)" = "$cfg" ] || fail "Challenge.lean theorems and comparator.json theorem_names differ"
[ "$(names Solution.lean)" = "$cfg" ] || fail "Solution.lean theorems and comparator.json theorem_names differ"
[ "$(grep -c ':= by sorry$' Challenge.lean)" = "$(echo "$cfg" | wc -l | tr -d ' ')" ] \
  || fail "every Challenge theorem must end in ':= by sorry'"
meta() { grep -oE "^ *(- )?$1: \"KahlerSchurPTKrein\.[A-Za-z0-9_']+\"" formalization.yaml \
           | sed -E 's/.*KahlerSchurPTKrein\.([^"]+)"/\1/'; }
[ "$(meta declaration)" = "$cfg" ] || fail "formalization.yaml main_results and comparator.json differ"
[ "$(meta lean)" = "$cfg" ] || fail "formalization.yaml alignment.statements and comparator.json differ"
python3 -I -B - << 'PY'
import json, re, sys

cfg = json.load(open("comparator.json", encoding="utf-8"))
expected = [name.split(".", 1)[1] for name in cfg["theorem_names"]]

def extract_sigs(path, end):
    text = open(path, encoding="utf-8").read()
    sigs = {}
    for m in re.finditer(r"(?ms)^theorem\s+([A-Za-z0-9_']+)(.*?)" + end, text):
        sigs[m.group(1)] = re.sub(r"\s+", " ", m.group(2)).strip()
    return sigs

c = extract_sigs("Challenge.lean", r":= by sorry$")
s = extract_sigs("Solution.lean", r":=\s*\n\s+Bridge\.")
if list(c.keys()) != expected or list(s.keys()) != expected:
    print(f"Signature extraction count/order mismatch: expected {len(expected)}, "
          f"Challenge={len(c)}, Solution={len(s)}", file=sys.stderr)
    sys.exit(1)
if c != s:
    for k in expected:
        if c.get(k) != s.get(k):
            print(f"Signature mismatch on {k}:\n  Challenge: {c.get(k)}\n  Solution : {s.get(k)}", file=sys.stderr)
    sys.exit(1)
print(f"Challenge.lean and Solution.lean match on all {len(c)} full theorem signatures")
PY
echo "Challenge.lean: $lines lines, $bytes bytes; $n definition lines identical to Defs.lean; $(echo "$cfg" | wc -l | tr -d ' ') theorems aligned across all 4 files"

step "4/6  kernel statement parity and full local-declaration axiom audit (all 9 modules)"
axiom_out=$(
  {
    echo "import Solution"
    for t in $cfg; do
      echo "#print axioms KahlerSchurPTKrein.$t"
    done
  } | lake env lean --stdin
)
printf '%s\n' "$axiom_out"
python3 -I -B - "$axiom_out" << 'PY'
import json, re, sys

cfg = json.load(open("comparator.json", encoding="utf-8"))
expected_names = cfg["theorem_names"]
permitted = set(cfg["permitted_axioms"])
text = sys.argv[1]

records = []
for line in text.splitlines():
    if line.startswith("'"):
        records.append(line.strip())
    elif records and line.strip():
        records[-1] += " " + line.strip()
    elif line.strip():
        print(f"Unexpected #print axioms output: {line}", file=sys.stderr)
        sys.exit(1)

seen = []
for rec in records:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", rec)
    if m_none:
        seen.append(m_none.group(1))
        continue
    m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", rec)
    if m_some:
        name = m_some.group(1)
        axs = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
        if not axs.issubset(permitted):
            print(f"Disallowed axioms on {name}: {sorted(axs - permitted)}", file=sys.stderr)
            sys.exit(1)
        seen.append(name)
        continue
    print(f"Unparseable axiom record: {rec}", file=sys.stderr)
    sys.exit(1)

if seen != expected_names:
    print(f"Expected {len(expected_names)} axiom audit records matching comparator.json, saw {len(seen)}", file=sys.stderr)
    sys.exit(1)
print(f"Exported theorem axiom audit passed ({len(seen)}/{len(expected_names)} within {sorted(permitted)})")
PY

lake env lean --stdin << 'LEAN'
import Lean
open Lean

def isCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    root == `Init || root == `Std || root == `Lean
  | none => false

partial def reach (env : Environment) (e : Expr) (acc : NameSet) : NameSet := Id.run do
  let mut acc := acc
  for c in e.getUsedConstants do
    if acc.contains c || isCore env c then continue
    acc := acc.insert c
    match env.find? c with
    | some ci =>
      acc := reach env ci.type acc
      match ci with
      | .defnInfo d => acc := reach env d.value acc
      | .inductInfo i =>
        for ctor in i.ctors do
          if let some cc := env.find? ctor then
            acc := reach env cc.type (acc.insert ctor)
      | _ => pure ()
    | none => pure ()
  return acc

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

def mismatch (a b : ConstantInfo) : Option String :=
  if kind a != kind b then some s!"kind ({kind a} vs {kind b})"
  else if a.levelParams != b.levelParams then some "universe parameters"
  else if a.type != b.type then some "type"
  else match a, b with
    | .defnInfo x, .defnInfo y => if x.value != y.value then some "value" else none
    | .inductInfo x, .inductInfo y =>
      if x.ctors != y.ctors || x.numParams != y.numParams || x.numIndices != y.numIndices then
        some "inductive signature"
      else none
    | .axiomInfo _, .axiomInfo _ => some "is an axiom"
    | .opaqueInfo _, .opaqueInfo _ => some "is opaque"
    | _, _ => none

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv f := modify f

def axiomsOf (env : Environment) (n : Name) : List String :=
  ((collectAxioms n : StateM Environment (Array Name)).run' env).toList.map toString
    |>.mergeSort (· < ·)

def allLocalModules : List Name :=
  [`KahlerSchurPTKrein.Defs, `KahlerSchurPTKrein.GaussInt, `KahlerSchurPTKrein.KahlerSchur,
   `KahlerSchurPTKrein.SingularAssociator, `KahlerSchurPTKrein.CholeskyDD,
   `KahlerSchurPTKrein.PTKrein, `KahlerSchurPTKrein.Bridge, `KahlerSchurPTKrein, `Solution]

#eval show IO Unit from do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let permitted ← IO.ofExcept (cfg.getObjValAs? (Array String) "permitted_axioms")
  let chalMod ← IO.ofExcept (cfg.getObjValAs? String "challenge_module")
  let solMod ← IO.ofExcept (cfg.getObjValAs? String "solution_module")
  initSearchPath (← findSysroot)
  let load (mods : Array Name) : IO Environment :=
    importModules (mods.map fun m => { module := m }) {} (trustLevel := 1024)
  let envC ← load #[chalMod.toName]
  let envS ← load #[solMod.toName]
  let envAll ← load #[`KahlerSchurPTKrein, solMod.toName]
  let mut seen : NameSet := {}
  for s in names do
    let n := s.toName
    let (some c, some d) := (envC.find? n, envS.find? n)
      | throw <| IO.userError s!"missing theorem {n} in {chalMod} or {solMod}"
    unless c matches .thmInfo _ && d matches .thmInfo _ do
      throw <| IO.userError s!"{n} is not a theorem in both {chalMod} and {solMod}"
    if c.type != d.type || c.levelParams != d.levelParams then
      throw <| IO.userError s!"elaborated statement mismatch on {n}"
    let depsC := reach envC c.type {}
    let depsS := reach envS d.type {}
    for x in depsC do
      unless depsS.contains x do
        throw <| IO.userError s!"{x} used only in {chalMod} for {n}"
    for x in depsS do
      unless depsC.contains x do
        throw <| IO.userError s!"{x} used only in {solMod} for {n}"
      seen := seen.insert x
      if let (some a, some b) := (envC.find? x, envS.find? x) then
        if let some what := mismatch a b then
          throw <| IO.userError s!"{x}: {what} differs between {chalMod} and {solMod}"
    let solAxs := axiomsOf envS n
    for a in solAxs do
      unless permitted.contains a do
        throw <| IO.userError s!"forbidden axiom {a} on {n} in {solMod}"
    for a in axiomsOf envC n do
      unless a == "sorryAx" || permitted.contains a do
        throw <| IO.userError s!"unexpected axiom {a} on {n} in {chalMod}"
  let mut perMod : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut unionAll : Std.HashSet String := {}
  for (n, _) in envAll.constants.toList do
    let some idx := envAll.getModuleIdxFor? n | continue
    let modName := envAll.header.moduleNames[idx.toNat]!
    unless allLocalModules.contains modName do continue
    total := total + 1
    perMod := perMod.insert modName (perMod.getD modName 0 + 1)
    for a in axiomsOf envAll n do
      unionAll := unionAll.insert a
      unless permitted.contains a do
        throw <| IO.userError s!"forbidden axiom {a} on local declaration {n} ({modName})"
  for m in allLocalModules do
    if perMod.getD m 0 == 0 then
      throw <| IO.userError s!"local module {m} had 0 declarations"
  IO.println s!"Kernel parity passed: {names.size} elaborated statements and {seen.size} local dependencies identical in {chalMod} and {solMod}."
  IO.println s!"Full axiom audit passed: all {total} local declarations across all {allLocalModules.length} modules use axioms within {unionAll.toList.mergeSort (· < ·)} (permitted: {permitted.toList})."
LEAN

if [ "$quick" = 1 ]; then
  step "5/6  kernel replay skipped (--quick)"
else
  step "5/6  independent kernel replay of Solution and all its imports (leanchecker --fresh)"
  lake env leanchecker --fresh Solution
  echo "replayed"
fi

step "6/6  independent exact-arithmetic & mutation verification (python3, 3-mode parity)"
out1=$(PYTHONHASHSEED=0 python3 -I -B verification/verify_kahler_schur_ptkrein.py)
out2=$(PYTHONHASHSEED=0 python3 -I -O -B verification/verify_kahler_schur_ptkrein.py)
out3=$(PYTHONHASHSEED=0 python3 -I -B -W error verification/verify_kahler_schur_ptkrein.py)
[ "$out1" = "$out2" ] || fail "verify_kahler_schur_ptkrein.py: -I -O -B output differed from -I -B"
[ "$out1" = "$out3" ] || fail "verify_kahler_schur_ptkrein.py: -I -B -W error output differed from -I -B"
printf '%s\n' "$out1"

r5_1=$(PYTHONHASHSEED=0 python3 -I -B verification/test_kahler_schur_ptkrein_r5.py)
r5_2=$(PYTHONHASHSEED=0 python3 -I -O -B verification/test_kahler_schur_ptkrein_r5.py)
r5_3=$(PYTHONHASHSEED=0 python3 -I -B -W error verification/test_kahler_schur_ptkrein_r5.py)
[ "$r5_1" = "$r5_2" ] || fail "test_kahler_schur_ptkrein_r5.py: -I -O -B output differed from -I -B"
[ "$r5_1" = "$r5_3" ] || fail "test_kahler_schur_ptkrein_r5.py: -I -B -W error output differed from -I -B"
printf '%s\n' "$r5_1"
echo "3-mode parity passed (-I -B, -I -O -B, -I -B -W error)"

printf '\nAll checks passed.\n'
