"""Check local replay inputs against inputs.lock.json before anything reads them.

Standard library only. Paths in the lock are relative to the data root
(CONTINUUM_DATA_ROOT or --root) or to the model directory
(CONTINUUM_MODEL_DIR or --model-dir). Restricted data never enters Git; only
its relative path and SHA-256 do.

    python3 -I -B scripts/inputs_lock.py --root DATA --model-dir MODEL
    python3 -I -B scripts/inputs_lock.py --root DATA --model-dir MODEL --record

The first form exits 1 unless every input is present and matches its pin.
--record fills pins that are still null from the local files and never
changes an existing pin. It refuses to write while any pinned input is
missing or differs, so a wrong data root cannot be recorded.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

LOCK = Path(__file__).resolve().parents[1] / "inputs.lock.json"
SCHEMA = "continuum-all-datasets-wave/inputs-lock/v1"
CHUNK = 1 << 20


class LockError(Exception):
    """An input or extracted table does not match inputs.lock.json."""


def load_lock(path=LOCK):
    lock = json.loads(Path(path).read_text(encoding="utf-8"))
    if lock.get("schema") != SCHEMA:
        raise LockError(f"unsupported lock schema {lock.get('schema')!r}")
    ids = [entry["id"] for entry in lock["inputs"]]
    if len(ids) != len(set(ids)):
        raise LockError("duplicate input id in lock")
    for entry in lock["inputs"]:
        if entry["base"] not in ("data", "model") or entry["kind"] not in ("file", "tree"):
            raise LockError(f"{entry['id']}: unknown base or kind")
        if Path(entry["path"]).is_absolute() or ".." in Path(entry["path"]).parts:
            raise LockError(f"{entry['id']}: path must be relative and inside its base")
    return lock


def file_digest(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            digest.update(block)
    return digest.hexdigest()


def tree_digest(folder, pattern):
    """SHA-256 over sorted 'relative path NUL file SHA-256 LF' lines of matching files."""
    lines = sorted(f"{path.relative_to(folder).as_posix()}\0{file_digest(path)}\n"
                   for path in folder.glob(pattern) if path.is_file())
    if not lines:
        raise FileNotFoundError(f"no files match {pattern}")
    return hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()


def measure(entry, bases):
    """Return (status, observed digest or None). Status is OK, MISSING, UNPINNED or MISMATCH."""
    base = bases.get(entry["base"])
    if base is None:
        return "MISSING", None
    path = Path(base) / entry["path"]
    try:
        if entry["kind"] == "tree":
            if not path.is_dir():
                return "MISSING", None
            observed = tree_digest(path, entry["glob"])
        else:
            # Hugging Face snapshots are symlinks into the blob store: follow them.
            if not path.is_file():
                return "MISSING", None
            observed = file_digest(path)
    except (FileNotFoundError, PermissionError):
        return "MISSING", None
    if entry["sha256"] is None:
        return "UNPINNED", observed
    return ("OK" if observed == entry["sha256"] else "MISMATCH"), observed


def check(lock, data_root, model_dir):
    bases = {"data": data_root, "model": model_dir}
    return [(entry, *measure(entry, bases)) for entry in lock["inputs"]]


def report(results, stream=sys.stderr):
    for entry, status, observed in results:
        if status != "OK":
            where = "CONTINUUM_MODEL_DIR" if entry["base"] == "model" else "data root"
            detail = {"MISSING": f"not found under {where}",
                      "UNPINNED": "no pinned sha256 yet; a maintainer must record it",
                      "MISMATCH": f"expected {entry['sha256']}, found {observed}"}[status]
            print(f"{status:8} {entry['id']} ({'/'.join(entry['streams'])}): "
                  f"{entry['path']}: {detail}", file=stream)
            if status in ("MISSING", "MISMATCH"):
                print(f"         source: {entry['origin']}", file=stream)


def require_inputs(data_root, model_dir, lock=None):
    """Raise LockError unless every input in the lock is present and pinned and matches."""
    lock = lock or load_lock()
    results = check(lock, data_root, model_dir)
    bad = [r for r in results if r[1] != "OK"]
    if bad:
        report(results)
        raise LockError(f"{len(bad)} of {len(results)} replay inputs are missing, unpinned "
                        "or differ from inputs.lock.json; full replay unavailable")
    return lock


def verify_stream(lock, name, meta):
    """Raise LockError if an extracted stream differs from the measured run."""
    expected = lock["streams"].get(name)
    if expected is None:
        raise LockError(f"{name}: not in inputs.lock.json")
    for key, value in expected.items():
        if meta.get(key) != value:
            raise LockError(f"{name}: {key} is {meta.get(key)!r}, inputs.lock.json expects {value!r}")


def record(path, data_root, model_dir):
    lock = load_lock(path)
    results = check(lock, data_root, model_dir)
    blocking = [r for r in results if r[1] in ("MISSING", "MISMATCH")]
    if blocking:
        report(results)
        raise LockError("refusing to record while pinned inputs are missing or differ")
    filled = 0
    for entry, status, observed in results:
        if status == "UNPINNED":
            entry["sha256"] = observed
            filled += 1
    Path(path).write_text(json.dumps(lock, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return filled


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=os.environ.get("CONTINUUM_DATA_ROOT"))
    parser.add_argument("--model-dir", type=Path, default=os.environ.get("CONTINUUM_MODEL_DIR"))
    parser.add_argument("--lock", type=Path, default=LOCK)
    parser.add_argument("--record", action="store_true",
                        help="fill null pins from local files; never overwrite a pin")
    args = parser.parse_args(argv)
    if not args.root:
        parser.error("supply --root or CONTINUUM_DATA_ROOT")
    try:
        if args.record:
            filled = record(args.lock, args.root, args.model_dir)
            print(f"recorded {filled} new pins in {args.lock.name}")
        else:
            lock = require_inputs(args.root, args.model_dir, load_lock(args.lock))
            print(f"all {len(lock['inputs'])} replay inputs match {args.lock.name}")
    except LockError as error:
        print(f"FAIL {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
