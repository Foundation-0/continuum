"""Independent checks on the claims drawn from a finite benchmark."""

import ctypes as ct
from math import inf, isqrt, nan
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from analysis_rules import best, classify, compare, frontier, holm


class BudgetTests(unittest.TestCase):
    def test_dominated_points_and_exact_ties(self):
        # At this scale a float conversion loses one unit of distortion.
        base = 2**54
        points = [dict(bits=b, sse=base+s, count=c) for b, s, c in
                  [(30, 1, 2), (10, 4, 0), (11, 5, 1), (30, 1, 0),
                   (20, 2, 1), (25, 2, 0), (35, 0, 2), (20, 3, 0)]]
        expected = [points[i] for i in (1, 4, 3, 6)]
        for candidates in (points, points[::-1]):
            self.assertEqual(frontier(candidates), expected)
            self.assertIsNone(best(candidates, 9))
            for budget, index in ((10, 1), (19, 1), (25, 4), (30, 3), (35, 6)):
                self.assertEqual(best(candidates, budget), points[index])
        self.assertEqual(frontier([]), [])

    def test_fit_by_discrete_search(self):
        # Enumerate the entire coefficient alphabet at each update, independently
        # of C's rounded normal equations. Include exact half-period ties.
        fit = ct.CDLL(str(ROOT / "build/libwave.so")).cw_fit
        fit.argtypes = [ct.c_int]*6 + [ct.POINTER(ct.c_int64), ct.POINTER(ct.c_uint64)]
        matrix = [[17, 64, -3], [-65, 481, 8], [76, 11, -64], [4, -6, 12]]
        flat = sum(matrix, [])
        data = (ct.c_int64 * len(flat))(*flat)
        for rank in (0, 1, 2):
            for b, q in ((1, 1), (2, 2), (3, 2)):
                stats = (ct.c_uint64 * 4)()
                self.assertEqual(fit(4, 3, rank, 5, b, q, data, stats), 0)
                expected = fit_by_search(matrix, rank, 5, b, q)
                self.assertEqual(list(stats), expected, (rank, b, q))


def fit_by_search(matrix, rank, f, b, q):
    step, period = 2**(f-b), 2**(f+q)
    limit = 2**((q+b+1)//2)-1
    alphabet = range(-limit, limit+1)

    def code(x):
        lower = x // period
        return min((lower, lower+1), key=lambda k: (abs(x-k*period), -abs(k)))

    def solve(rows, basis):
        if not any(basis):
            return [0 for _ in rows]

        def loss(k, row):
            return sum((a-step*k*v)**2 for a, v in zip(row, basis)), -abs(k)
        return [min(alphabet, key=lambda k: loss(k, row)) for row in rows]

    plain = 0
    for modular in (False, True):
        residual = working = matrix
        for _ in range(rank):
            target = [[a-period*code(a) if modular else a for a in row] for row in working]
            row = max(target, key=lambda x: max(map(abs, x)))
            peak = max(map(abs, row))
            scale = max(1, min(limit, isqrt(peak//step)))
            v = [min(alphabet, key=lambda k: (abs(k*peak-a*scale), -abs(k)))
                 if peak else 0 for a in row]
            for _ in range(5):
                u = solve(target, v)
                v = solve(zip(*target), u)
            working = [[a-step*i*j for a, j in zip(row, v)]
                       for i, row in zip(u, target)]
            residual = [[a-step*i*j for a, j in zip(row, v)]
                        for i, row in zip(u, residual)]
        values = sum(residual, [])
        if not modular:
            plain = sum(x*x for x in values)
    codes = [code(x) for x in values]
    wrapped = sum((x-period*k)**2 for x, k in zip(values, codes))
    count = sum(k != 0 for k in codes)
    width = 1 + max(map(abs, codes)).bit_length()
    cost = 23 + count*((len(values)-1).bit_length()+width) if count else 0
    return [plain, wrapped, count, cost]


class InferenceTests(unittest.TestCase):
    def test_order_and_equality(self):
        samples = [0] + [-1]*500 + [1]*10 + [0, -1e-14]
        high, low = compare(samples), compare(samples, lower=True)
        self.assertEqual((high["exceed"], low["exceed"]), (12, 502))
        self.assertEqual((high["p"], low["p"]), (13/513, 503/513))
        self.assertEqual(high["z"], -low["z"])
        for bad in ([1]*512, [nan]+[0]*512, [0]*512+[inf]):
            with self.assertRaises(ValueError):
                compare(bad)

    def test_resolution_and_constant_nulls(self):
        tests = [compare([4]+[-1, 1]*256) for _ in range(8)]
        tests.append(compare([4]+[0]*512))
        holm(tests)
        for item in tests:
            self.assertEqual(item["p"], 1/513)
            self.assertEqual(item["holm"], 9/513)
        self.assertEqual([item["verdict"] for item in tests], ["WIN"]*8 + ["NULL"])
        self.assertIsNone(tests[-1]["z"])

    def test_holm_monotonicity_and_boundaries(self):
        tests = [dict(p=p, z=z) for p, z in
                 [(.01, 5), (.001, 2), (.004, 1.99), (.9, 8), (.8, 9), (.002, 2)]]
        holm(tests)
        self.assertEqual([item["holm"] for item in tests],
                         [.03, .006, .016, 1, 1, .01])
        self.assertEqual([item["verdict"] for item in tests],
                         ["NULL", "WIN", "NULL", "NULL", "NULL", "WIN"])
        tied = [{"p": .01, "z": 8}, {"p": .0101, "z": 8}]
        holm(tied)
        self.assertEqual([item["holm"] for item in tied], [.02, .02])
        self.assertEqual([item["verdict"] for item in tied], ["NULL", "NULL"])

    def test_obstructions_override_significance(self):
        rows = []
        for i in range(3):
            tests = {name: dict(p=.002, z=5) for name in
                     ("wrap", "anisotropy", "HC", "quadratic", "spectral")}
            fixed = {"beats_uniform": i != 0, "beats_plain_budget": i != 1}
            markov = {key: {condition: {name: {"gain": .01}} for condition in
                            ("clean", "spiked")} for key, name in
                      (("p1", "HC"), ("p2", "quadratic"))}
            rows.append({"tests": tests, "codec": {"fixed": fixed}, "markov": markov,
                         "geometry": {"prewhitened": i == 1}})
        rows[0]["markov"]["p1"]["clean"]["HC"]["gain"] = 0
        rows[2]["markov"]["p2"]["spiked"]["quadratic"]["gain"] = -.01
        rows[2]["tests"]["spectral"]["p"] = .5
        self.assertEqual(classify(rows), {"wrap": 1, "anisotropy": 2, "HC": 2,
                                          "quadratic": 2, "spectral": 2})
        for i, name in [(0, "wrap"), (1, "wrap"), (1, "anisotropy"),
                        (0, "HC"), (2, "quadratic")]:
            self.assertEqual(rows[i]["tests"][name]["verdict"], "OBSTRUCTION")
            self.assertEqual(rows[i]["tests"][name]["holm"], .006)
        self.assertEqual(rows[2]["tests"]["spectral"]["verdict"], "NULL")


if __name__ == "__main__":
    unittest.main()
