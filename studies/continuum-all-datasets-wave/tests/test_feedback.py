"""Regression checks for lateral edges, loop currents and sign attribution."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from feedback import ablate


class FeedbackTests(unittest.TestCase):
    def test_lateral_cycle(self):
        # Nodes 1 and 2 share BFS depth. Node 4 is unreachable.
        weights = {(0, 1): 4, (0, 2): 1, (1, 2): 3, (2, 1): 1,
                   (2, 3): 2, (3, 0): 1, (4, 3): 2}
        result = ablate(weights, [1, -1, 1, 1, 1], [0], [3, 4])
        self.assertEqual(result["backward_edges"], 1)
        self.assertEqual(result["lateral_edges"], 2)
        self.assertGreater(result["full_recurrent"]["J_loop"], 0)
        self.assertEqual(result["no_feedback"]["cyclic_nodes"], 2)
        self.assertEqual(result["feedforward_dag"]["J_loop"], 0)
        for arm in ("full_recurrent", "no_feedback", "feedforward_dag"):
            self.assertEqual(result[arm]["reachable_descending"], 1)
            self.assertLess(result[arm]["stationarity_l1_step"], 1e-13)

    def test_source_polarity(self):
        weights = {(0, 1): 1, (1, 2): 1, (2, 0): 1}
        plus, minus, unknown = (ablate(weights, [s] * 3, [0], [2])["full_recurrent"]
                                for s in (1, -1, 0))
        self.assertAlmostEqual(plus["J_loop"], 0.85)
        self.assertAlmostEqual(minus["chiral_skewness"], -plus["chiral_skewness"])
        self.assertEqual(unknown["edges"], 0)
        self.assertIsNone(unknown["chiral_skewness"])


if __name__ == "__main__":
    unittest.main()
