"""Rebuild the exact certificates and replay native proofs, including refusals."""
import argparse
import ast
import json
import re
import subprocess
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))  # Sibling sources under python -I.
import krawczyk as kr
import pt
import steklov
from pt import check


def source_checks():
    # A regression tripwire. Arithmetic parity below is checked independently.
    for path in HERE.glob("*.py"):
        tree = ast.parse(path.read_bytes())
        for node in ast.walk(tree):
            check(not isinstance(node, ast.Assert), "bare assertion")
            if path.name == "grid_demo.py":
                continue
            if isinstance(node, ast.Constant):
                check(type(node.value) in (int, bool, str, type(None)), "inexact literal")
            if isinstance(node, ast.Name):
                check(node.id not in ("float", "complex", "grid_demo"), "inexact dependency")
            if isinstance(node, ast.ImportFrom):
                check(node.module != "grid_demo", "grid demo import")
            if isinstance(node, ast.Import):
                check(all(a.name != "grid_demo" for a in node.names), "grid demo import")
    c = (HERE / "screen.c").read_text(encoding="utf-8")
    check(not re.search(r"\b(float|double|_Complex)\b|\d+\.\d+", c), "inexact C type or literal")


def negative_controls():
    for fn, args in (
        (pt.Interval, (1, 0)),
        (pt.Interval, (False, 1)),
        (pt.hermite, ([],)),
        (kr.krawczyk, (kr.EP2, kr.C2, 0)),
        (steklov.rank_psd, ([[0, 1], [1, 0]],)),
        (steklov.rank_psd, ([[1, 1], [0, 1]],)),
        (steklov.schur, (steklov.zeros(7),)),
        (steklov.threshold, (Q(2), Q(2), Q(3, 10))),
    ):
        try:
            fn(*args)
        except ValueError:
            continue
        raise ValueError(f"unexpected acceptance by {fn.__name__}")


def call(binary, *args, refused=False):
    process = subprocess.run([binary, *map(str, args)], capture_output=True, text=True,
                             timeout=10, check=False)
    check(process.returncode == (2 if refused else 0), f"{args} failed {process.stderr}")
    if refused:
        check(not process.stdout, "certificate for malformed input")
    else:
        check(not process.stderr, process.stderr)
    return process.stdout.splitlines()


def replay_pt(binary):
    inputs = [
        ("dimer", 24, 0, 16384, 0, 16384, 5504, 9344, 16),
        ("dimer", 24, 0, 16384, 0, 16384, 11648, 2688, 16),
        ("dimer", 24, 0, 4096, 0, 4096, 5504, 9344, 16),
        ("trimer", 24, 128, 160, 128, 160, 0, 32),
        ("trimer", 24, 0, 128, 0, 128, 0, 128),
        ("trimer", 4, 0, 32, 0, 32, 0, 0),
    ]
    rows = []
    for i, args in enumerate(inputs):
        *leaves, outcome = call(binary, *args)
        signs = []
        for leaf in leaves:
            tag, path, sign, low, mid = leaf.split()
            check(tag == "leaf", "native PT trace")
            signs.append(int(sign))
            rows.append((i, int(path), int(sign), Q(low), Q(mid)))
        check(outcome == f"result {min(signs)}", "native PT reduction")
    check(rows == pt.crosscheck(), "subdivision or minor mismatch")

    # At the gain radius there is a double real root, even with depth left.
    boundary = ("dimer", 24, 16, 16, 0, 0, 0, 0, 16)
    check(call(binary, *boundary)[-1] == "result 0", "double root accepted")
    check(call(binary, "trimer", 10, 0, 1, 0, 1, 0, 0)[-1] == "result 0",
          "tick exhaustion accepted")
    # Controls strictly within the two *coupled* rectangles.
    for args in inputs[:2]:
        x, y, d = args[-3:]
        leaf, result = call(binary, "dimer", 0, x+4, x+8, y+4, y+8, x, y, d)
        check(result == "result -1" and Q(leaf.split()[-1]) == Q(-23, 8388608),
              "coupled witness")


def replay_krawczyk(binary):
    commands = [
        ("ep2", 4, 1, 65), ("ep3", 4, 1, 1, 1),
        ("clocks", 1, 0, 0), ("clocks", 1, 520, 520),
        ("clocks", 1, 430, 586), ("clocks", 1, 586, 430),
        ("ep2", 64, 1, 65), ("ep3", 64, 1, 1, 1), ("scalar", 4, 1),
    ]
    expected = kr.crosscheck()
    # Exercise the signed-domain extremes and both determinant signs.
    for name, system, q, limit in (
        ("ep2", kr.EP2, 64, 128), ("ep3", kr.EP3, 64, 64),
        ("clocks", kr.CLOCK, 8, 768), ("scalar", ({(2,): 1},), 64, 128),
    ):
        for centre in product((-limit, limit), repeat=len(system)):
            commands.append((name, q, *centre))
            expected.append(kr.krawczyk(system, tuple(Q(t, q) for t in centre), Q(1)))
    for command, reference in zip(commands, expected, strict=True):
        line, = call(binary, *command)
        label, ok, norm, *image = line.split()
        check(label == "image" and ok in ("0", "1"), "native Krawczyk trace")
        check((ok == "1", Q(norm), list(map(Q, image))) == reference, f"image {command}")
    for command in (("scalar", 4, 0), ("ep2", 4, 1, 0), ("clocks", 1, 260, 260)):
        check(call(binary, *command) == ["singular"], "missing singular control")


def replay_ring(binary, certificates):
    for case in certificates.values():
        ticks = [210*Q(x) for x in (case["M"], *case["heights"])]
        check(all(x.denominator == 1 for x in ticks), "off-grid ring input")
        line, = call(binary, "ring", *ticks)
        label, floor = line.split()
        check(label == "floor" and Q(floor) == Q(case["floor"]), "Steklov floor")


def native(binary, results):
    replay_pt(binary)
    replay_krawczyk(binary)
    replay_ring(binary, results["steklov"])
    for args in ((), ("ep2", 0, 1, 1), ("ep3", 1, 1, 2),
                 ("ep3", 1, 1, 1, 65), ("clocks", 1, 1, "-769"),
                 ("scalar", "1/2", 1), ("scalar", 1, "9"*80),
                 ("trimer", 25, 0, 1, 0, 1, 0, 1),
                 ("dimer", 1, 1, 0, 0, 1, 1, 1, 1),
                 ("ring", 280, *([315]*6))):
        call(binary, *args, refused=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--screen", type=Path, help="also compare this C executable")
    parser.add_argument("--emit", action="store_true", help="print canonical JSON")
    args = parser.parse_args()
    source_checks()
    negative_controls()
    results = {"pt": pt.run(), "krawczyk": kr.run(), "steklov": steklov.run()}
    if args.screen:
        native(args.screen.resolve(), results)
    data = json.dumps(results, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.emit:
        sys.stdout.write(data)
    else:
        check(data.encode() == (HERE / "certificates.json").read_bytes(), "certificate drift")
        backend = " + C11" if args.screen else ""
        print(f"PASS exact Q{backend}, PT boxes, exceptional points, clocks, Steklov")


if __name__ == "__main__":
    main()
