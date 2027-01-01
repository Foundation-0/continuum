"""Run the exact replay and its rejection suite under three interpreter profiles."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODES = (('-I', '-B'), ('-I', '-O', '-B'), ('-I', '-B', '-W', 'error'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    verifier, = ROOT.glob('verify_*_exact.py')
    outputs = []
    for mode in MODES:
        proc = subprocess.run([sys.executable, *mode, verifier.name, '--mutations'],
                              cwd=ROOT, capture_output=True, check=False)
        if proc.returncode or proc.stderr:
            sys.stderr.buffer.write(proc.stderr)
            raise SystemExit('verification failed')
        if json.loads(proc.stdout)['status'] != 'pass':
            raise SystemExit('missing success record')
        outputs.append(proc.stdout)
    if len(set(outputs)) != 1:
        raise SystemExit('byte mismatch')
    digest = sha256(outputs[0]).hexdigest()
    receipt = outputs[0] + ('stdout sha256 ' + digest + '\n3/3 identical, empty diagnostics\n').encode()
    dest = ROOT / 'R4.txt'
    if args.check:
        if dest.read_bytes() != receipt:
            raise SystemExit('receipt mismatch')
    else:
        dest.write_bytes(receipt)
    sys.stdout.buffer.write(receipt)


if __name__ == '__main__':
    main()
