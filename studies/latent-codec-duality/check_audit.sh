#!/usr/bin/env bash
# Run after lake build. Compare the full multiset of declarations and reports.
set -euo pipefail
cd "$(dirname "$0")/lean"
export LC_ALL=C
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
awk '$1 == "theorem" { print "LatentCodecDuality." $2 }' \
  LatentCodecDuality.lean LatentCodecDuality/*.lean | sort > "$work/expected"
test -s "$work/expected"
lake env lean LatentCodecDuality/Audit.lean > "$work/log" || { cat "$work/log"; exit 1; }
sed -n "s/^'\\([^']*\\)' does not depend on any axioms$/\\1/p" "$work/log" | sort > "$work/actual"
diff -u "$work/expected" "$work/actual"
if grep -E 'depends on axioms|warning:|error:' "$work/log"; then exit 1; fi
printf 'theorems=%s nonempty=0\n' "$(wc -l < "$work/actual")"
