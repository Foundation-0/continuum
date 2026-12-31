#!/bin/sh
# Build the library, scan the source, then run three independent stages at once:
#   1. #print axioms on every named theorem;
#   2. replay of this module's own declarations by the kernel;
#   3. export of every declaration the theorems depend on, replayed by the kernel
#      into an empty environment.
#
#   sh check.sh                everything above (about a minute once built)
#   sh check.sh --no-replay    build, scan and axiom audit only
#   sh check.sh --full-replay  as the default, then replay every declaration of every
#                              imported module as well, used or not (several minutes)
#
# Run it on a copy of this directory: the build writes .lake/ next to the sources.
#
# Optional environment:
#   LAKE_PACKAGES   directory holding prebuilt packages (Mathlib v4.36.0 and its deps)
#   LEANCHECKER     replay tool, default "leanchecker" from the toolchain
#   LEANEXPORT      export tool, default "leanexport" from the toolchain
#   SECOND_CHECKER  another checker for the same export format, given a JSON config path
#   AXIOM_LOG       file that receives the per-theorem axiom list
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
M=AvianSyncPureMath
checker="${LEANCHECKER:-leanchecker}"
exporter="${LEANEXPORT:-leanexport}"
mode="${1:-}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [ -n "${LAKE_PACKAGES:-}" ] && [ ! -e .lake/packages ]; then
  mkdir -p .lake && ln -s "$LAKE_PACKAGES" .lake/packages
fi

lake build >"$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
if grep -E "^(warning|error): $M\.lean:[0-9]+" "$work/build.log"; then
  echo "build: source diagnostics found"; exit 1
fi
echo "build: ok, no diagnostics in $M.lean"

if grep -nE '\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|implemented_by|extern|Float)\b' $M.lean; then
  echo "source scan: forbidden keyword"; exit 1
fi
echo "source scan: ok"

sed -n 's/^theorem \([^ :({[]*\).*/\1/p' $M.lean >"$work/names"
dup=$(sort "$work/names" | uniq -d)
[ -z "$dup" ] || { echo "duplicate names: $dup"; exit 1; }
total=$(wc -l <"$work/names")

audit() {
  { echo "import $M"; sed 's/.*/#print axioms AvianSync.&/' "$work/names"; } >"$work/audit.lean"
  lake env lean "$work/audit.lean" >"$work/audit.raw" 2>&1 || { cat "$work/audit.raw"; return 1; }
  # one line per theorem
  awk '/^\x27/{if(l)print l; l=$0; next}{sub(/^ +/," "); l=l $0} END{if(l)print l}' \
    "$work/audit.raw" >"$work/audit.log"
  free=$(grep -c "does not depend on any axioms" "$work/audit.log" || true)
  std=$(grep "depends on axioms: \[" "$work/audit.log" | sed 's/.*\[\(.*\)\].*/\1/' | tr -d ' ' \
    | awk -F, '{ok=1; for(i=1;i<=NF;i++) if($i!="propext"&&$i!="Classical.choice"&&$i!="Quot.sound") ok=0; n+=ok} END{print n+0}')
  [ $((free + std)) -eq "$total" ] || { cat "$work/audit.log"; echo "axiom audit failed"; return 1; }
  echo "axioms: $total named theorems; $free use none, $std use only propext, Classical.choice, Quot.sound"
  [ -z "${AXIOM_LOG:-}" ] || cp "$work/audit.log" "$AXIOM_LOG"
}

module_replay() {
  lake env "$checker" --verbose "$M" || return 1
  echo "module replay: ok"
}

fresh_replay() {
  # shellcheck disable=SC2046
  lake env "$exporter" "$M" -- $(sed 's/^/AvianSync./' "$work/names") >"$work/deps.export" || return 1
  lake env "$checker" --from-export "$work/deps.export" || return 1
  echo "dependency replay into an empty environment: ok"
  [ -n "${SECOND_CHECKER:-}" ] || return 0
  cat >"$work/second.json" <<EOF
{"export_file_path": "$work/deps.export",
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
 "num_threads": $LEAN_NUM_THREADS, "pp_declars": [], "print_success_message": true}
EOF
  "$SECOND_CHECKER" "$work/second.json" >"$work/second.out" || { cat "$work/second.out"; return 1; }
  echo "second checker: $(grep -oE '[0-9]+ declarations with no typechecker errors' "$work/second.out")"
}

if [ "$mode" = "--no-replay" ]; then
  audit
  echo "replay: skipped on request"
  exit 0
fi
audit >"$work/1.out" 2>&1 & p1=$!
module_replay >"$work/2.out" 2>&1 & p2=$!
fresh_replay >"$work/3.out" 2>&1 & p3=$!
bad=0
wait $p1 || bad=1
wait $p2 || bad=1
wait $p3 || bad=1
cat "$work/1.out" "$work/2.out" "$work/3.out"
[ "$bad" -eq 0 ] || { echo "check: FAILED"; exit 1; }
if [ "$mode" = "--full-replay" ]; then
  lake env "$checker" --fresh "$M"
  echo "replay of every imported declaration: ok"
fi
echo "check: ok"
