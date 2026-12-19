#!/bin/sh
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1
export LC_ALL=C
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

build() {
    name=$1
    shift
    for program in boxes threshold folds mix; do
        "${CC:-cc}" -std=c11 -pedantic-errors -Wall -Wextra -Werror "$@" \
            "$program.c" -o "$work/$program-$name"
        "$work/$program-$name" > "$work/$program.$name"
        test -s "$work/$program.$name"
    done
}

build fast -O3
export ASAN_OPTIONS=detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1
build san -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
    -fno-omit-frame-pointer -fno-pie -no-pie

for program in boxes threshold folds mix; do
    cmp "$work/$program.fast" "$work/$program.san"
done

for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    for program in boxes threshold folds mix; do
        python3 $flags "$program.py" > "$work/$program.py"
        cmp "$work/$program.fast" "$work/$program.py"
    done
    python3 $flags tests.py "$work/boxes-fast"
    for demo in grids newton; do
        python3 $flags "$demo.py" > "$work/$demo.out"
        if test -e "$work/$demo.first"; then
            cmp "$work/$demo.first" "$work/$demo.out"
        else
            cp "$work/$demo.out" "$work/$demo.first"
        fi
    done
    echo "PASS python3 $flags"
done
python3 -I -B tests.py "$work/boxes-san"
echo 'PASS C11 optimised and ASan/UBSan replay'
"$work/boxes-fast" --bench > "$work/bench"
tail -n 1 "$work/bench" > "$work/summary"
tail -n 1 "$work/boxes.py" > "$work/oracle"
cmp "$work/summary" "$work/oracle"
cat "$work/bench" "$work/threshold.fast"
grep -E '^(upper|lower|near)' "$work/folds.fast"
cat "$work/mix.fast" "$work/grids.out" "$work/newton.out"
