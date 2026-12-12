#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export ASAN_OPTIONS=detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
flags=(-std=c11 -pedantic-errors -Wall -Wextra -Werror)
"${CC:-cc}" "${flags[@]}" -O3 screen.c -o "$out/fast"
"${CC:-cc}" "${flags[@]}" -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
    -fno-sanitize-recover=all -no-pie screen.c -o "$out/sanitized"

for build in fast sanitized; do
    echo "$build"
    "$out/$build" --bench | tee "$out/$build.log"
    awk '{print $1, $2, $5}' "$out/$build.log" > "$out/$build.digest"
done
cmp "$out/fast.digest" "$out/sanitized.digest"
awk -F'boxes/s=' 'NF == 2 && $2+0 > 100000 {n++} END {exit n != 2}' "$out/fast.log"

check_mode() {
    python3 "$@" verify.py --screen "$out/fast" --emit > "$out/result"
    cmp certificates.json "$out/result"
    python3 "$@" verify.py --screen "$out/sanitized"
    python3 "$@" grid_demo.py > "$out/grid"
    echo "PASS python3 $*"
}
check_mode -I -B
check_mode -I -O -B
check_mode -I -B -W error
cat "$out/grid"
