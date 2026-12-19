"""Boundary and rejection controls, independent of Python optimisation flags."""

import ast
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from subprocess import PIPE, run
import sys


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def arithmetic():
    for path in sorted(Path(".").glob("*.py")):
        demo = path.name in ("grids.py", "newton.py")
        for node in ast.walk(ast.parse(path.read_bytes(), filename=str(path))):
            require(not isinstance(node, ast.Assert), f"removable check in {path}")
            if demo:
                continue
            require(not isinstance(node, ast.Div), f"true division in {path}")
            if isinstance(node, ast.Constant):
                require(type(node.value).__name__ not in ("float", "complex"), f"literal in {path}")
            if isinstance(node, ast.Name):
                require(node.id not in ("float", "complex"), f"conversion in {path}")


def query(executable):
    oracle = run_path("boxes.py")
    domain = oracle["DOMAIN"]
    mid = oracle["around"](domain, 0)

    def call(args, code):
        proc = run([executable, *args], stdout=PIPE, check=False)
        require(proc.returncode == code, f"unexpected status for {args}")
        return proc.stdout

    def ticks(box):
        return [str(v) for interval in box for v in interval]

    for name, peak in zip("AB", oracle["PEAKS"]):
        point = tuple((c, c) for c in peak[:2]) + mid[2:]
        tests = [(domain, "raw", "?"), (domain, "safe", "S"),
                 (mid, "raw", "S"), (point, "raw", "F"),
                 (oracle["around"](point, 1), "raw", "F")]
        for box, step, expected in tests:
            result = oracle["screen"](box, peak, oracle[step.upper()])
            require(result[0] == expected, "control misclassified")
            actual = call([name, step, *ticks(box)], 0)
            require(actual == (" ".join(map(str, result)) + "\n").encode(), "box query")

    values = ["A", "safe", *ticks(domain)]
    for index, bad in ((0, "C"), (1, "typo"), (2, "4097"), (3, "4097"),
                       (4, "-1"), (6, "31"), (7, "64."), (9, ""), (10, "9"*50),
                       (13, "33"), (14, "nan")):
        args = values[:]
        args[index] = bad
        require(not call(args, 2), "malformed input accepted")
    require(not call(values[:-1], 2), "missing upper bound")
    require(not call(["A", "raw", "1", "0", *values[4:]], 2), "reversed interval")


def singularities():
    folds = run_path("folds.py")
    scalar = folds["scalar"]
    require(scalar([0, 0, 1, 0], 0, Q(1, 8)) is None, "singular inclusion")
    require(scalar([-1, 1, 0, 0], 0, 1) is None, "touching image")
    require(folds["count"]([4, -4, 1], 0, 2) == 1, "left piece")
    require(folds["count"]([4, -4, 1], 2, 3) == 0, "duplicate join")
    try:
        folds["augmented"](Q(2), Q(16, 3), Q(1), True)
    except ArithmeticError as exc:
        require(str(exc) == "fold norm", "unexpected refusal")
    else:
        raise ArithmeticError("unstable one-sided curvature accepted")


if __name__ == "__main__":
    arithmetic()
    singularities()
    query(sys.argv[1])
