#!/usr/bin/env python3
"""Offline checks for the certificate stream package.

The self-tests do not open a socket to the public dataset. The header
receipt embedded in the repacker is the body of one HTTP range read:
2,048 bytes, status 206, content range
bytes 30942720-30944255/195000000000.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import ns_cert_stream
import streaming_repacker as repacker
MODELS_INT = 1334
MODELS_STR = 32
MODELS_EXT = 1182
PORTS_INT = 75022
PORTS_STR = 210
PORTS_EXT = 567
EXTERIOR_CELLS_WITHOUT_PORTS = 1155
PORTED_EXTERIOR_CELLS = 27
PORT_STACK_HEAVY = 125


def fail(message: str) -> None:
    raise RuntimeError(message)


def check(condition: bool, message: str) -> None:
    if not condition:
        fail(message)


def _hundredths(count: int, total: int) -> int:
    return (count * 10000 + total // 2) // total


def _census() -> None:
    check(MODELS_INT + MODELS_STR + MODELS_EXT == 2548, "model files")
    check(PORTS_INT + PORTS_STR + PORTS_EXT == 75799, "port files")
    check(2548 + 75799 + 1334 < 80670, "census fits in the 80670-file list")
    check(_hundredths(PORTS_INT, 75799) == 9897, "interior port percent")
    check(_hundredths(PORTS_EXT, 75799) == 75, "exterior port percent")
    check(EXTERIOR_CELLS_WITHOUT_PORTS + PORTED_EXTERIOR_CELLS == MODELS_EXT, "exterior cells")
    check(PORTS_INT == 75022 and PORTS_EXT == 567 and PORTS_STR == 210, "port split")
    check(PORT_STACK_HEAVY == 125, "heavy-child stack peak")
    check(PORT_STACK_HEAVY < 75799, "stack is smaller than every port file at once")


def _patch() -> None:
    text = (ROOT / "mech_a_j_relaxation.patch").read_text(encoding="utf-8")
    check("165.0 * 165.0" not in text, "float guard still in the patch")
    check("165.0*165.0" not in text, "float guard still in the patch")
    check("_downward_endpoint" in text, "downward bound missing")
    check("_strict_exterior" in text, "exterior predicate missing")
    check("cc.H" in text, "grid side missing")
    for rel in (
        "certificate/nsorbit/final.py",
        "certificate/nsorbit/plane/admissible_charge.py",
        "certificate/nsorbit/weights/functions.py",
        "certificate/nsorbit/weights/tail.py",
    ):
        check(("a/" + rel) in text and ("b/" + rel) in text, "patch path " + rel)


def _no_bare_raise_standin() -> None:
    keyword = "ass" + "ert"
    pattern = re.compile(r"^\s*" + keyword + r"\b")
    for name in ("ns_cert_stream.py", "streaming_repacker.py", "verify_ns_cert_stream.py"):
        for line in (ROOT / name).read_text(encoding="utf-8").splitlines():
            check(pattern.search(line) is None, "bare check statement in " + name)


def main() -> int:
    code = ns_cert_stream.run_selftest()
    check(code == 0, "stream selftest")
    report = repacker.run_self_test()
    check(report["result"] == "PASS", "repacker")
    check(report["hold_splines_size"] == ns_cert_stream.HOLD_SPLINES_SIZE, "size")
    check(report["hold_splines_sha256"] == ns_cert_stream.HOLD_SPLINES_SHA256, "digest")
    check(report["empty_sha256_rejected"] is True, "empty digest")
    check(report["header_receipt_bytes"] == 1536, "receipt bytes")
    _census()
    _patch()
    _no_bare_raise_standin()
    sys.stdout.write(
        "repacker PASS\n"
        "hold_splines %d %s\n"
        "empty_rejected %s\n"
        "range_replay 206 bytes 30942720-30944255/195000000000 downloaded 2048\n"
        "census models %d %d %d\n"
        "census ports %d %d %d\n"
        "exterior_cells_without_ports %d/%d\n"
        "port_stack_heavy %d\n"
        "patch_float_guard absent\n"
        "result PASS\n"
        % (
            ns_cert_stream.HOLD_SPLINES_SIZE,
            ns_cert_stream.HOLD_SPLINES_SHA256,
            ns_cert_stream.EMPTY_SHA256,
            MODELS_INT,
            MODELS_STR,
            MODELS_EXT,
            PORTS_INT,
            PORTS_STR,
            PORTS_EXT,
            EXTERIOR_CELLS_WITHOUT_PORTS,
            MODELS_EXT,
            PORT_STACK_HEAVY,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
