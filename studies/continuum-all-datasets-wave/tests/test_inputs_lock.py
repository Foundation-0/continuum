"""The input lock matches the measured run and blocks missing, unpinned or changed inputs."""

import contextlib
import copy
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from inputs_lock import (LockError, SCHEMA, check, load_lock, record, require_inputs,
                         tree_digest, verify_stream)

STREAMS = ("D1", "D2", "D3", "D4a", "D4b", "D5", "D5b", "D6", "D7")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def quiet():
    return contextlib.redirect_stderr(io.StringIO())


class RecordedLockTests(unittest.TestCase):
    """The committed lock agrees with every hash the measured run recorded."""

    @classmethod
    def setUpClass(cls):
        cls.lock = load_lock()
        report = json.loads((ROOT / "fixtures/results.json").read_text(encoding="utf-8"))
        cls.meta = {row["id"]: row["metadata"] for row in report["rows"]}
        cls.pins = {entry["id"]: entry["sha256"] for entry in cls.lock["inputs"]}

    def test_every_stream_has_inputs_and_table_pins(self):
        self.assertEqual(tuple(self.lock["streams"]), STREAMS)
        covered = {s for entry in self.lock["inputs"] for s in entry["streams"]}
        self.assertEqual(covered, set(STREAMS))

    def test_table_pins_equal_recorded_metadata(self):
        for name, expected in self.lock["streams"].items():
            self.assertEqual(expected["sha256"], self.meta[name]["sha256"])
            self.assertEqual(expected["shape"], self.meta[name]["shape"])
            for key in ("passages_sha256", "tokens_sha256", "weights_sha256"):
                self.assertEqual(expected.get(key), self.meta[name].get(key))
            # Passing the recorded metadata itself must succeed.
            verify_stream(self.lock, name, self.meta[name])

    def test_input_pins_equal_recorded_source_hashes(self):
        m = self.meta
        pairs = [
            ("wave9/eumemic_gaia_dr4_readiness", m["D2"]["source_sha256"]),
            ("bayt/arabic-lexicon-certificate", m["D3"]["lexical"]["panel_sha256"]),
            ("smollm2-135m/model.safetensors", m["D4a"]["weights_sha256"]),
            ("rope-dpcm/smollm-diagnostics", m["D4b"]["source_sha256"]),
            ("siliquant/smollm2-135m-weights-report", m["D4b"]["weights_report_sha256"]),
            ("verge/lattices.py", m["D5"]["source_sha256"]["lattices.py"]),
            ("verge/symbol.py", m["D5"]["source_sha256"]["symbol.py"]),
            ("incentre-lattices/path", m["D5b"]["source_sha256"]),
            ("math0/mzv", m["D6"]["mzv_sha256"]),
            ("hist0ria/jing-fang-table", m["D7"]["source_sha256"]),
        ]
        for key, recorded in pairs:
            self.assertEqual(self.pins[key], recorded, key)

    def test_pins_are_hex_digests_or_null(self):
        for entry in self.lock["inputs"]:
            value = entry["sha256"]
            if value is not None:
                self.assertEqual(len(value), 64, entry["id"])
                int(value, 16)
            self.assertTrue(entry["origin"], entry["id"])
            self.assertIn(entry["access"], ("public", "restricted"))


class CheckerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        base = Path(self.tmp.name)
        self.data, self.model = base / "data", base / "model"
        (self.data / "texts/01_a").mkdir(parents=True)
        self.model.mkdir()
        (self.data / "a.bin").write_bytes(b"alpha")
        (self.data / "b.bin").write_bytes(b"beta")
        (self.data / "texts/01_a/x.jsonl").write_bytes(b'{"t":1}\n')
        (self.data / "texts/01_a/notes.txt").write_bytes(b"ignored by the glob")
        (self.model / "w.bin").write_bytes(b"weights")
        self.lock = {"schema": SCHEMA, "streams": {"S": {"sha256": "00", "shape": [1, 1]}},
                     "inputs": [
                         self.entry("a", "data", "a.bin", sha(b"alpha")),
                         self.entry("b", "data", "b.bin", None),
                         self.entry("t", "data", "texts", None, kind="tree", glob="0*/**/*.jsonl"),
                         self.entry("w", "model", "w.bin", sha(b"weights")),
                     ]}
        self.path = base / "lock.json"
        self.path.write_text(json.dumps(self.lock), encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    @staticmethod
    def entry(id_, base, path, digest, kind="file", glob=None):
        e = {"id": id_, "streams": ["S"], "base": base, "kind": kind, "path": path,
             "sha256": digest, "access": "public", "origin": "test"}
        if glob:
            e["glob"] = glob
        return e

    def statuses(self, lock, model=True):
        return {e["id"]: s for e, s, _ in check(lock, self.data, self.model if model else None)}

    def test_statuses(self):
        self.assertEqual(self.statuses(self.lock),
                         {"a": "OK", "b": "UNPINNED", "t": "UNPINNED", "w": "OK"})
        self.assertEqual(self.statuses(self.lock, model=False)["w"], "MISSING")
        (self.data / "a.bin").write_bytes(b"alpha!")
        self.assertEqual(self.statuses(self.lock)["a"], "MISMATCH")
        (self.data / "a.bin").unlink()
        self.assertEqual(self.statuses(self.lock)["a"], "MISSING")

    def test_unpinned_inputs_block_the_replay(self):
        with quiet(), self.assertRaises(LockError):
            require_inputs(self.data, self.model, self.lock)

    def test_record_fills_only_null_pins_then_replay_passes(self):
        self.assertEqual(record(self.path, self.data, self.model), 2)
        lock = load_lock(self.path)
        pins = {e["id"]: e["sha256"] for e in lock["inputs"]}
        self.assertEqual(pins["a"], sha(b"alpha"))
        self.assertEqual(pins["b"], sha(b"beta"))
        self.assertEqual(pins["t"], tree_digest(self.data / "texts", "0*/**/*.jsonl"))
        require_inputs(self.data, self.model, lock)
        self.assertEqual(record(self.path, self.data, self.model), 0)

    def test_record_refuses_when_a_pinned_input_differs(self):
        before = self.path.read_text(encoding="utf-8")
        (self.data / "a.bin").write_bytes(b"other")
        with quiet(), self.assertRaises(LockError):
            record(self.path, self.data, self.model)
        self.assertEqual(self.path.read_text(encoding="utf-8"), before)

    def test_tree_digest_tracks_content_names_and_new_files(self):
        folder = self.data / "texts"
        first = tree_digest(folder, "0*/**/*.jsonl")
        (folder / "01_a/notes.txt").write_bytes(b"changed but outside the glob")
        self.assertEqual(tree_digest(folder, "0*/**/*.jsonl"), first)
        (folder / "01_a/x.jsonl").write_bytes(b'{"t":2}\n')
        second = tree_digest(folder, "0*/**/*.jsonl")
        self.assertNotEqual(second, first)
        (folder / "02_b").mkdir()
        (folder / "02_b/y.jsonl").write_bytes(b"")
        self.assertNotEqual(tree_digest(folder, "0*/**/*.jsonl"), second)

    def test_verify_stream(self):
        verify_stream(self.lock, "S", {"sha256": "00", "shape": [1, 1], "extra": 1})
        for meta in ({"sha256": "01", "shape": [1, 1]}, {"sha256": "00", "shape": [2, 1]}):
            with self.assertRaises(LockError):
                verify_stream(self.lock, "S", meta)
        with self.assertRaises(LockError):
            verify_stream(self.lock, "T", {})

    def test_paths_must_stay_inside_their_base(self):
        for bad in ("/etc/passwd", "../a.bin"):
            lock = copy.deepcopy(self.lock)
            lock["inputs"][0]["path"] = bad
            self.path.write_text(json.dumps(lock), encoding="utf-8")
            with self.assertRaises(LockError):
                load_lock(self.path)


if __name__ == "__main__":
    unittest.main()
