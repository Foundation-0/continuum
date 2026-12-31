#!/bin/sh
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export LEAN_PATH="$dir"
lean --version
sha256sum PhiKeystone.lean
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' PhiKeystone.lean; then exit 1; fi
echo 'lean -o <temporary>/PhiKeystone.olean PhiKeystone.lean'
lean -o "$dir/PhiKeystone.olean" PhiKeystone.lean > "$dir/log"
cat "$dir/log"
test "$(grep -c '^theorem ' PhiKeystone.lean)" = "$(grep -c "^'PhiKeystone\." "$dir/log")"
if grep -Ev "^'PhiKeystone\.[[:alnum:]_]+' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" "$dir/log"; then exit 1; fi
echo 'lean exit 0'
echo '$HOME/.local/bin/leanchecker --fresh --verbose PhiKeystone'
"$HOME/.local/bin/leanchecker" --fresh --verbose PhiKeystone
echo 'leanchecker exit 0'
