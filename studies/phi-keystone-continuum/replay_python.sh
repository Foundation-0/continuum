#!/bin/sh
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
python3 --version
python3 -I -B verify_phi_keystone.py > "$dir/base"
python3 -I -O -B verify_phi_keystone.py > "$dir/opt"
python3 -I -B -W error verify_phi_keystone.py > "$dir/warn"
python3 -I -O -B -W error verify_phi_keystone.py > "$dir/both"
for name in base opt warn both; do
    cmp receipt.json "$dir/$name"
    printf '%s  %s\n' "$(sha256sum < "$dir/$name" | cut -d' ' -f1)" "$name"
done
python3 -I -B -W error verify_phi_keystone.py --check
cp verify_phi_keystone.py "$dir"
cp receipt.json "$dir"
printf '!' | dd of="$dir/receipt.json" bs=1 count=1 conv=notrunc 2>/dev/null
if python3 -I -O -B -W error "$dir/verify_phi_keystone.py" --check 2>"$dir/bad"; then
    echo 'bad receipt accepted' >&2
    exit 1
fi
grep -qx 'FAIL receipt bytes' "$dir/bad"
echo 'PASS same-size modified receipt rejected'
