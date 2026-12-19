"""Replay small real summaries and audit the recorded full-cloud decisions."""

from copy import deepcopy
import ctypes as ct
import json
import math
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from analysis_rules import best, classify, frontier

SHAPES = {"D1": [512, 16], "D2": [2421, 14], "D3": [384, 16],
          "D4a": [384, 32], "D4b": [90, 6], "D5": [500, 16],
          "D5b": [793, 16], "D6": [331, 16], "D7": [60, 10]}
D, I = ct.c_double, ct.c_int64


class FixtureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = ct.CDLL(str(ROOT / "build/libwave.so"))
        cls.report = json.loads((ROOT / "fixtures/results.json").read_text(encoding="utf8"))
        cls.sections = json.loads((ROOT / "fixtures/sections.json").read_text(encoding="utf8"))
        cls.rows = {r["id"]: r for r in cls.report["rows"]}

    def test_sources(self):
        self.assertEqual(len(self.report["rows"]), len(SHAPES))
        self.assertEqual(self.rows.keys(), SHAPES.keys())
        self.assertEqual(self.sections.keys(), SHAPES.keys())
        self.assertTrue(0 < self.report["peak_kb"] < 1048576)
        for key, row in self.rows.items():
            meta = row["metadata"]
            self.assertEqual(meta["shape"], SHAPES[key])
            self.assertTrue(meta["source"] and meta["axis"])
            self.assertRegex(meta["sha256"], r"^[0-9a-f]{64}$")
            self.assertEqual("ablation" in meta, key == "D1")
            self.assertTrue(0 < row["peak_kb"] <= self.report["peak_kb"])
        self.assertGreater(self.rows["D3"]["metadata"]["lexical"]["trigrams"], 0)
        losses = self.rows["D4a"]["metadata"]["relative_q4_weight_mse"]
        self.assertEqual([len(layer) for layer in losses], [7]*30)
        self.assertTrue(all(v >= 0 for layer in losses for v in layer))
        self.assertEqual(sum(self.rows["D5"]["metadata"]["motifs"].values()), 500)
        for part in self.rows["D6"]["metadata"]["shuffle_matrices"].values():
            self.assertEqual(part["words"]-part["rank_mod_127"], part["hoffman"])

    def test_feedback(self):
        meta = self.rows["D1"]["metadata"]
        self.assertEqual((meta["body_pairs"], meta["annotations"], meta["nt_records"]),
                         (25568639, 211577, 1835518))
        g = meta["ablation"]
        self.assertEqual(g["nodes"], 1024)
        self.assertEqual(g["positive"]+g["negative"]+g["unknown"], g["nodes"])
        full, cut, dag = (g[k] for k in ("full_recurrent", "no_feedback", "feedforward_dag"))
        self.assertEqual(g["reachable_edges"]-cut["edges"], g["backward_edges"])
        self.assertEqual(cut["edges"]-dag["edges"], g["lateral_edges"])
        self.assertEqual(g["backward_fraction_reachable"], g["backward_edges"]/g["reachable_edges"])
        self.assertGreater(full["J_loop"], 0)
        self.assertEqual((dag["cyclic_nodes"], dag["J_loop"]), (0, 0))
        for arm in (full, cut, dag):
            self.assertEqual(arm["reachable_nodes"], full["reachable_nodes"])
            self.assertEqual(arm["reachable_descending"], full["reachable_descending"])
            self.assertLess(arm["stationarity_l1_step"], 1e-13)
            self.assertTrue(math.isfinite(arm["chiral_skewness"]))

    def test_section_replay(self):
        for key, fixture in self.sections.items():
            with self.subTest(stream=key):
                self.assertEqual([len(x) for x in fixture["sections"]], [4]*12)
                values = [x/256 for row in fixture["sections"] for x in row]
                x, s, w = (D*48)(*values), (D*16)(), (D*16)()
                e, info = (D*5)(), (D*4)()
                self.assertEqual(self.lib.cw_caelis(ct.c_size_t(12), 4, x, D(1e-8), D(.5),
                                                    s, e, info), 0)
                self.assertAlmostEqual(info[0], fixture["pr"], delta=1e-12)
                self.assertLess(info[1], 1e-11)
                self.assertEqual(self.lib.cw_z10(4, s, D(.001), w), 0)
                for i in range(4):
                    for j in range(4):
                        value = sum(w[4*i+a]*(s[4*a+b]+.001*(a == b))*w[4*b+j]
                                    for a in range(4) for b in range(4))
                        self.assertAlmostEqual(value, i == j, delta=1e-11)
                codes = (I*48)(*(round(4*max(-4, min(4, a))) for a in values))
                gram, coeff = (I*16)(), (I*4)()
                self.assertEqual(self.lib.wave_spectrum(codes, 12, 4, 3, gram, coeff, info), 0)
                self.assertEqual(list(coeff), fixture["coeff"])
                draws = self.report["draws"]
                nulls = (D*(4*(draws+1)))()
                seed = ct.c_uint64(self.rows[key]["nulls"]["seed"])
                self.assertEqual(self.lib.cw_nulls(12, 4, x, draws, seed, nulls), 0)
                self.assertAlmostEqual(nulls[0], 1-fixture["pr"], delta=1e-12)
                self.assertAlmostEqual(nulls[1], info[3], delta=1e-12)
                self.assertLess(max(nulls[3::4]), 1e-11)

    def test_geometry_and_markov(self):
        t = self.report["t"]
        for key, row in self.rows.items():
            n, d = SHAPES[key]
            g, c = row["geometry"], row["CAT"]
            e = g["e"]
            self.assertEqual(len(e), d+1)
            self.assertEqual(e[0], 1)
            self.assertAlmostEqual(g["PR_d"], e[1]**2/(d*(e[1]**2-2*e[2])), delta=1e-11)
            self.assertLessEqual(g["z10_error"], 1e-12)
            self.assertLess(g["thomson_error"], 1e-11)
            self.assertAlmostEqual(c["gain"]-c["loss"], c["volume_change"], delta=1e-10)
            if c["volume_change"]:
                self.assertAlmostEqual(c["cancellation"]*abs(c["volume_change"]),
                                       c["gain"]+c["loss"], delta=1e-10)
            self.assertGreaterEqual(c["distance"]+1e-10, c["gain"]+c["loss"])
            self.assertLess(max(c["midpoint_drift"], c["tail_error"]), 1e-10)
            self.assertGreaterEqual(min(c["inflation"], c["excess"]), -1e-10)
            m = row["markov"]
            self.assertEqual(m["rows"], min(n, 512))
            self.assertTrue(0 < m["spikes"] < m["rows"]*d)
            self.assertLessEqual(m["p2"]["geometric_over_cesaro"], 2+1e-12)
            if key == "D4a":
                self.assertLessEqual(m["p2"]["complex_full"]["cotype"], 52)
            for k, bound in [(1, 3024), (2, 32)]:
                result = m[f"p{k}"]
                self.assertEqual(result["p"], k/(t+k))
                self.assertTrue(0 <= result["full_cotype"] <= bound)
                for arm in ("clean", "spiked"):
                    scores = result[arm]
                    for name in ("HC", "quadratic", "linear", "euclidean"):
                        score = scores[name]
                        self.assertGreaterEqual(score["cotype"], 0)
                        self.assertAlmostEqual(score["gain"],
                                               1-score["error"]/scores["linear"]["error"])

    def test_certified_margins(self):
        for key, row in self.rows.items():
            spectrum = row["spectrum"]
            for field in (("coeff", "phase_coeff") if key == "D5" else ("coeff",)):
                coeff = spectrum[field]
                moments = [v//(4-i) for i, v in enumerate(coeff)]
                self.assertEqual([v*(4-i) for i, v in enumerate(moments)], coeff)

                def positive(shift):
                    gram = (I*16)(*(moments[abs(i-j)]-shift*(i == j)
                                    for i in range(4) for j in range(4)))
                    return self.lib.wave_ldl(gram, 4)

                self.assertEqual(positive(0), 1)
                key = "phase_lower" if field == "phase_coeff" else "lower"
                shift = round(spectrum[key]*moments[0])
                self.assertEqual(positive(shift), 1)
                self.assertEqual(positive(shift+1), 0)
                self.assertEqual(spectrum[key], shift/moments[0])
                if field == "phase_coeff":
                    continue
                self.assertTrue(0 <= spectrum["lower"] <= spectrum["minimum_grid"]+1e-12)
                self.assertLessEqual(spectrum["minimum_grid"], spectrum["maximum_grid"])
                self.assertAlmostEqual(spectrum["coherence"],
                                       sum((a/coeff[0])**2 for a in coeff[1:]))

    def test_payload_accounting(self):
        for key, row in self.rows.items():
            codec = row["codec"]
            n, d = codec["rows"], SHAPES[key][1]
            plain, adaptive = codec["plain"], codec["adaptive"]
            self.assertEqual(frontier(plain), plain)
            self.assertEqual(frontier(plain+adaptive), adaptive)
            self.assertEqual(plain[0]["sse"], codec["energy"])
            self.assertLessEqual(codec["wrap_admissions"], codec["wrap_candidates"])
            fixed = codec["fixed"]
            for p in plain+adaptive+[fixed]:
                bits = 32+(n+d)*p["r"]*(1+(p["q"]+p["b"]+1)//2)
                if p["count"]:
                    width, remainder = divmod(p["bits"]-bits-23, p["count"])
                    self.assertEqual(remainder, 0)
                    self.assertGreaterEqual(width, (n*d-1).bit_length()+2)
                    if p is not fixed:
                        self.assertLess(p["sse"], best(plain, p["bits"])["sse"])
                else:
                    self.assertEqual(p["bits"], bits)
            self.assertEqual((fixed["r"], fixed["b"], fixed["q"]), (2, 3, 2))
            self.assertEqual(fixed["overhead"], fixed["bits"]-32-8*(n+d))
            original = best(plain, fixed["bits"])
            self.assertEqual(fixed["plain_budget_mse"], original["sse"]/codec["energy"])
            self.assertEqual(fixed["beats_plain_budget"], fixed["sse"] < original["sse"])
            self.assertEqual(fixed["mse"], fixed["sse"]/codec["energy"])
            for key1, key2 in (("uniform_budget", "uniform"), ("svd_budget", "svd32")):
                choices = [[32, 1.0]] + [a for a in codec[key2] if a[0] <= fixed["bits"]]
                self.assertEqual(fixed[key1], min(choices, key=lambda a: a[1]))
            self.assertEqual(fixed["beats_uniform"], fixed["mse"] < fixed["uniform_budget"][1])
            optimum = best(adaptive, fixed["bits"])
            self.assertEqual(codec["adaptive_at_fixed_budget"],
                             {**optimum, "mse": optimum["sse"]/codec["energy"]})
            self.assertLessEqual(optimum["sse"], min(fixed["sse"], original["sse"]))
            self.assertEqual(len(codec["svd32"]), d)
            self.assertEqual([p[0] for p in codec["uniform"]], [32+k*n*d for k in range(1, 11)])
            if key in ("D2", "D4b"):
                self.assertEqual(row["tests"]["wrap"]["verdict"], "OBSTRUCTION")

    def test_null_accounting(self):
        draws = self.report["draws"]
        self.assertGreaterEqual(draws, 512)
        rows = deepcopy(self.report["rows"])
        self.assertEqual(classify(rows), self.report["wins"])
        self.assertEqual(rows, self.report["rows"])
        for row in rows:
            self.assertLess(row["nulls"]["haar_drift"], 1e-11)
            tests = row["tests"]
            for name, ref in [("CAT", row["CAT"]["distance"]),
                              ("spectrum", row["spectrum"]["coherence"]),
                              ("wrap", row["codec"]["fixed"]["mse"]),
                              ("anisotropy", 1-row["geometry"]["PR_d"])]:
                self.assertAlmostEqual(tests[name]["value"], ref, delta=1e-9)
            self.assertAlmostEqual(tests["paired"]["value"],
                                   tests["HC"]["value"]-tests["quadratic"]["value"])
            for name, item in tests.items():
                self.assertTrue(0 <= item["exceed"] <= draws)
                self.assertEqual(item["p"], (1+item["exceed"])/(1+draws))
                self.assertTrue(item["p"] <= item["holm"] <= 1)
                if item["sd"] > 1e-14:
                    sign = -1 if name in ("HC", "quadratic", "wrap") else 1
                    self.assertAlmostEqual(item["z"], sign*(item["value"]-item["mean"])/item["sd"])
                else:
                    self.assertIsNone(item["z"])


if __name__ == "__main__":
    unittest.main()
