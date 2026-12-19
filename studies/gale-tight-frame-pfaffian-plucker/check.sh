#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sha256sum -c SHA256SUMS
script=verify_gale_tight_frame_pfaffian_plucker.py
python3 -I -B "$script" > "$tmp/plain"
python3 -I -O -B "$script" > "$tmp/optimized"
python3 -I -B -W error "$script" > "$tmp/strict"
cmp "$tmp/plain" "$tmp/optimized"
cmp "$tmp/plain" "$tmp/strict"
cmp "$tmp/plain" GALE_TIGHT_FRAME_PFAFFIAN_PLUCKER_CERT.json
echo 'Python parity passed'
{
  echo 'import Exterior'
  sed -n 's/^theorem \([^ ]*\).*/#print axioms Exterior.\1/p' Exterior/*.lean
} > "$tmp/audit"
cmp "$tmp/audit" VerifyAxioms.lean
lake build > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; }
if grep -i 'warning:' "$tmp/build"; then exit 1; fi
lake env lean VerifyAxioms.lean > "$tmp/report"
count=$(grep -c '^#print axioms' VerifyAxioms.lean)
test "$(grep -c 'does not depend on any axioms$' "$tmp/report")" = "$count"
echo "$count declarations passed"
lake env leanchecker --fresh Exterior
