"""Check the text interface without loading a numerical package."""

import json
import math
from pathlib import Path
import subprocess
import unittest


def run(data):
    binary = Path(__file__).resolve().parents[1] / "build" / "wave"
    return subprocess.run([binary], text=True, input=data, capture_output=True, timeout=5)


class CliTests(unittest.TestCase):
    def test_orthogonal(self):
        result = run("4 2\n1 1\n1 -1\n-1 1\n-1 -1\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["prewhitened"])
        self.assertAlmostEqual(output["pr_d"], 1)
        self.assertAlmostEqual(output["volumes"][1], 0.25)
        self.assertAlmostEqual(output["z10"][0], 1/math.sqrt(.501))

    def test_invalid(self):
        for data in ("", "1 65", "0 1", "2.2 1 1 2", "1 2 1", "1 1 nan", "1 1 1e900"):
            result = run(data)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(result.stdout)


if __name__ == "__main__":
    unittest.main()
