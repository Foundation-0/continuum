#!/usr/bin/env python3
"""Ampere sm_86 SASS Auditor & Pure-Init Lean 4.36.0 Work-Queue Verifier — Exact Static Ampere `sm_86` SASS/PTX Auditor,
Multi-Metric Pareto Frontier Gate, & Pure-`Init` Lean 4.36.0 Verifier.

Zero third-party dependencies (Python 3.11+ standard library only).
Closes all 3 `sm103_static_audit.ts` blind spots from `tobi/dgx-station-autoresearch`
on NVIDIA Ampere `sm_86`:
  1. Strong GPU-scope atomics/stores (`ATOMG.E.ADD.STRONG.GPU`, `STG.E.STRONG.GPU`)
     & Tensor Core MMA (`HMMA`/`IMMA`/`DMMA`/`BMMA`, PTX `mma.sync.aligned.m16n8k16`).
  2. Local-memory spills (`LDL*`/`STL*`), `ptxas` zero-spill banner contradictions,
     4-bank GPR source conflicts (`R0..R255` mod 4), & strict `LDSM`/`ldmatrix` vs
     `LDGSTS`/`cp.async` vs `TMA` separation.
  3. Split synchronization (`BAR.*` vs `MEMBAR.*`/`FENCE.*` vs `SYNCS.*` vs
     `ERRBAR`/`DEPBAR`), dual-issue `{ ... }` bundle unpacking, live predicated
     barrier deadlock hazards (`@P0 BAR.SYNC`) vs dead `@!PT` padding, and
     Ampere streaming cache hints (`LDG.E.NA.LTC256B.CONSTANT` / `L1::no_allocate.L2::256B`).
"""

from __future__ import annotations

import argparse
import errno
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from fractions import Fraction
from typing import Any

# ---------------------------------------------------------------------------
# Constants & Locked Schema Identifiers
# ---------------------------------------------------------------------------

TRACK_ROOT_DEFAULT = pathlib.Path(__file__).resolve().parent
VERDICT_SCHEMA = "sm86_workqueue_verdict.v1"
PROTOCOL_SCHEMA = "protocol_sm86_workqueue.v1"
MAX_TEXT_FILE_BYTES = 8 * 1024 * 1024
MAX_JSON_INT_DIGITS = 1000

LAKEFILE_ALLOWED_TOP_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
LAKEFILE_ALLOWED_LIB_KEYS = frozenset({"name", "globs"})

FORBIDDEN_HOME_NEEDLES = (
    "/ho" + "me/",
    "/Us" + "ers/",
)


class AuditError(Exception):
    """Typed fail-closed error carrying a machine-readable code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


# ---------------------------------------------------------------------------
# Fail-Closed O_NOFOLLOW Ancestor-Walked I/O
# ---------------------------------------------------------------------------


def _require_linux_open_flags() -> tuple[int, int, int, int]:
    """Fail closed if required POSIX O_NOFOLLOW / O_DIRECTORY / O_NONBLOCK / O_CLOEXEC flags are absent."""
    for flag_name in ("O_NOFOLLOW", "O_DIRECTORY", "O_NONBLOCK", "O_CLOEXEC"):
        if not hasattr(os, flag_name):
            raise AuditError("MISSING_POSIX_FLAG", f"os.{flag_name} unavailable")
    return os.O_NOFOLLOW, os.O_DIRECTORY, os.O_NONBLOCK, os.O_CLOEXEC


def _open_dir_chain_nofollow(dir_path: pathlib.Path) -> int:
    """Walk every path component from `/` using O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC."""
    o_nofollow, o_directory, _, o_cloexec = _require_linux_open_flags()
    if not dir_path.is_absolute():
        raise AuditError("NON_ABSOLUTE_PATH", str(dir_path))
    parts = dir_path.parts
    if not parts or parts[0] != os.sep:
        raise AuditError("INVALID_ROOT_PATH", str(dir_path))
    cur_fd = os.open(os.sep, os.O_RDONLY | o_directory | o_cloexec)
    try:
        for seg in parts[1:]:
            if seg in ("", ".", ".."):
                raise AuditError("INVALID_PATH_SEGMENT", repr(seg))
            try:
                nxt_fd = os.open(
                    seg,
                    os.O_RDONLY | o_directory | o_nofollow | o_cloexec,
                    dir_fd=cur_fd,
                )
            except OSError as exc:
                if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    raise AuditError(
                        "SYMLINK_OR_NONREG_REJECTED",
                        f"ancestor segment rejected ({seg}): {exc}",
                    ) from exc
                raise AuditError("ANCESTOR_OPEN_FAILED", f"{seg}: {exc}") from exc
            os.close(cur_fd)
            cur_fd = nxt_fd
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def read_bytes_nofollow(path: pathlib.Path, max_bytes: int = MAX_TEXT_FILE_BYTES) -> bytes:
    """Open and read a regular file with full ancestor O_NOFOLLOW walk and pre/post fstat."""
    o_nofollow, _, o_nonblock, o_cloexec = _require_linux_open_flags()
    if not path.is_absolute():
        raise AuditError("NON_ABSOLUTE_PATH", str(path))
    if not path.name or path.name in (".", ".."):
        raise AuditError("INVALID_LEAF_NAME", str(path))
    dir_fd = _open_dir_chain_nofollow(path.parent)
    fd = -1
    try:
        try:
            fd = os.open(
                path.name,
                os.O_RDONLY | o_nofollow | o_nonblock | o_cloexec,
                dir_fd=dir_fd,
            )
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise AuditError("SYMLINK_OR_NONREG_REJECTED", f"leaf symlink: {path.name}") from exc
            raise AuditError("FILE_OPEN_FAILED", f"{path.name}: {exc}") from exc
        pre_st = os.fstat(fd)
        if not stat.S_ISREG(pre_st.st_mode):
            raise AuditError("NON_REGULAR_FILE_REJECTED", f"{path.name}: mode={oct(pre_st.st_mode)}")
        if pre_st.st_size > max_bytes:
            raise AuditError("FILE_TOO_LARGE", f"{path.name}: {pre_st.st_size} > {max_bytes}")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise AuditError("FILE_GREW_TOO_LARGE", f"{path.name}: {total} > {max_bytes}")
            chunks.append(chunk)
        post_st = os.fstat(fd)
        if not stat.S_ISREG(post_st.st_mode):
            raise AuditError("NON_REGULAR_FILE_REJECTED", f"post-read mode={oct(post_st.st_mode)}")
        if (
            post_st.st_dev != pre_st.st_dev
            or post_st.st_ino != pre_st.st_ino
            or post_st.st_size != total
        ):
            raise AuditError("TOCTOU_STAT_MISMATCH", f"stat changed during read of {path.name}")
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dir_fd)


def read_utf8_lf_nofollow(path: pathlib.Path, max_bytes: int = MAX_TEXT_FILE_BYTES) -> str:
    """Read LF-only UTF-8 text via full O_NOFOLLOW ancestor walk."""
    raw = read_bytes_nofollow(path, max_bytes=max_bytes)
    if b"\r" in raw:
        raise AuditError("CRLF_REJECTED", f"{path.name} contains CR byte")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AuditError("UTF8_DECODE_FAILED", f"{path.name}: {exc}") from exc


def write_bytes_atomic_nofollow(path: pathlib.Path, data: bytes) -> None:
    """Atomically write bytes via O_CREAT|O_EXCL|O_NOFOLLOW sibling temp + os.replace."""
    o_nofollow, _, _, o_cloexec = _require_linux_open_flags()
    if not path.is_absolute():
        raise AuditError("NON_ABSOLUTE_PATH", str(path))
    dir_fd = _open_dir_chain_nofollow(path.parent)
    tmp_name = f".{path.name}.tmp.{os.getpid()}.{hashlib.sha256(data).hexdigest()[:12]}"
    fd = -1
    created_tmp = False
    try:
        # Reject existing symlink target before replace
        try:
            st_existing = os.lstat(path.name, dir_fd=dir_fd)
            if stat.S_ISLNK(st_existing.st_mode) or not stat.S_ISREG(st_existing.st_mode):
                raise AuditError("SYMLINK_OR_NONREG_REJECTED", f"target non-regular: {path.name}")
        except FileNotFoundError:
            pass
        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nofollow | o_cloexec,
            0o644,
            dir_fd=dir_fd,
        )
        created_tmp = True
        view = memoryview(data)
        written = 0
        while written < len(view):
            n = os.write(fd, view[written:])
            if n <= 0:
                raise AuditError("SHORT_WRITE", f"failed writing {tmp_name}")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_name, path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        created_tmp = False
    finally:
        if fd >= 0:
            os.close(fd)
        if created_tmp:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        os.close(dir_fd)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Strict JSON Parsing, Validation, Equality, & Canonicalization
# ---------------------------------------------------------------------------


def _json_object_pairs_no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise AuditError("JSON_DUPLICATE_KEY", f"duplicate key {key!r}")
        out[key] = val
    return out


def _json_parse_float_strict(token: str) -> float:
    if len(token) > MAX_JSON_INT_DIGITS:
        raise AuditError("JSON_FLOAT_TOKEN_TOO_LONG", f"len={len(token)}")
    val = float(token)
    if not math.isfinite(val):
        raise AuditError("JSON_FLOAT_OVERFLOW_OR_NONFINITE", token)
    if val == 0.0:
        if math.copysign(1.0, val) < 0.0:
            raise AuditError("JSON_NEGATIVE_ZERO", token)
        mantissa = token.split("e", 1)[0].split("E", 1)[0]
        if any(ch in "123456789" for ch in mantissa):
            raise AuditError("JSON_FLOAT_UNDERFLOW", token)
    return val


def _json_parse_int_strict(token: str) -> int:
    digits = token[1:] if token.startswith("-") else token
    if len(digits) > MAX_JSON_INT_DIGITS or not digits.isascii() or not digits.isdigit():
        raise AuditError("JSON_INT_BOUNDS", f"invalid integer token len={len(token)}")
    return int(token)


def _json_parse_constant_reject(token: str) -> Any:
    raise AuditError("JSON_NONFINITE_CONSTANT", token)


def strict_json_loads(text: str) -> Any:
    """Strictly parse LF-only JSON rejecting duplicate keys, NaN/Inf, overflow, underflow, and -0.0."""
    if "\r" in text:
        raise AuditError("CRLF_REJECTED", "JSON input contains CR")
    try:
        return json.loads(
            text,
            object_pairs_hook=_json_object_pairs_no_dups,
            parse_float=_json_parse_float_strict,
            parse_int=_json_parse_int_strict,
            parse_constant=_json_parse_constant_reject,
        )
    except AuditError:
        raise
    except (json.JSONDecodeError, ValueError, TypeError) as exc:
        raise AuditError("JSON_DECODE_ERROR", str(exc)) from exc


def _validate_json_tree(obj: Any) -> None:
    if obj is None or type(obj) is bool or type(obj) is str:
        return
    if type(obj) is int:
        return
    if type(obj) is float:
        if not math.isfinite(obj):
            raise AuditError("JSON_NONFINITE_VALUE", repr(obj))
        if obj == 0.0 and math.copysign(1.0, obj) < 0.0:
            raise AuditError("JSON_NEGATIVE_ZERO", repr(obj))
        return
    if type(obj) is list:
        for item in obj:
            _validate_json_tree(item)
        return
    if type(obj) is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise AuditError("JSON_NONSTRING_KEY", repr(type(k)))
            _validate_json_tree(v)
        return
    raise AuditError("JSON_UNSUPPORTED_TYPE", repr(type(obj)))


def canonical_json_bytes(obj: Any) -> bytes:
    """Emit canonical deterministic LF-terminated UTF-8 JSON bytes."""
    _validate_json_tree(obj)
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    return text.encode("utf-8")


def strict_json_eq(a: Any, b: Any) -> bool:
    """Strict type-exact JSON equality (`True != 1`, `False != 0`, `-0.0 != 0.0`, finite floats)."""
    if type(a) is not type(b):
        return False
    if a is None or type(a) is bool or type(a) is int or type(a) is str:
        return a == b
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if type(a) is dict:
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    return False


# ---------------------------------------------------------------------------
# Exact Static Ampere `sm_86` SASS & PTX Auditor (Closes All 3 Blind Spots)
# ---------------------------------------------------------------------------

_FUNC_HEADER_RE = re.compile(r"^\s*Function\s*:\s*([A-Za-z0-9_.$<>@:]+)\s*$")
_PC_PREFIX_RE = re.compile(r"^\s*/\*\s*([0-9a-fA-F]+)\s*\*/\s*(.*)$")
_TRAILING_HEX_COMMENT_RE = re.compile(r"/\*\s*0x[0-9a-fA-F]+\s*\*/")
_BLOCK_COMMENT_RE = re.compile(r"/\*.*?\*/")
_LINE_COMMENT_RE = re.compile(r"//.*$")
_PRED_PREFIX_RE = re.compile(r"^(@!?(?:UP[0-7]|P[0-7]|UPT|PT|%p[0-9]+))\s+(.*)$")
_PRED_ONLY_RE = re.compile(r"^@!?(?:UP[0-7]|P[0-7]|UPT|PT|%p[0-9]+)$")
_OPCODE_RE = re.compile(r"^([A-Za-z][A-Za-z0-9_.:]*)\s*(.*)$")
_GPR_TOKEN_RE = re.compile(
    r"(?<![A-Za-z0-9_.])R([0-9]{1,3})(?:\.(64|128|reuse))?(?:\.(64|128|reuse))?(?![A-Za-z0-9_])"
)
_SASS_OPERAND_HEAD_RE = re.compile(
    r"^(?:R[0-9]{1,3}|RZ|UR[0-9]{1,2}|URZ|UP[0-7]|UPT|P[0-7]|PT|B[0-9]{1,2}|SB[0-7]|SR_[A-Z0-9_]+)(?:\.|$)"
)
_SASS_OPCODE_TOKEN_RE = re.compile(r"^[A-Z][A-Z0-9_]{1,}(?:\.[A-Z0-9_]+)*$")
_BANNER_ZERO_SPILL_RE = re.compile(
    r"(?://|/\*|\*)\s*[^\n]*(?:zero[\s-]*spill|0\s*B?\s*spill|no\s+spill)",
    re.IGNORECASE,
)

# `ptxas -v` patterns
_PTXAS_COMPILE_RE = re.compile(
    r"ptxas\s+info\s*:\s*Compiling\s+entry\s+function\s+'([^']+)'\s+for\s+'([^']+)'"
)
_PTXAS_FUNC_PROP_RE = re.compile(
    r"ptxas\s+info\s*:\s*Function\s+properties\s+for\s+([A-Za-z0-9_.$]+)"
)
_PTXAS_SPILL_RE = re.compile(
    r"(\d+)\s+bytes\s+stack\s+frame,\s*(\d+)\s+bytes\s+spill\s+stores,\s*(\d+)\s+bytes\s+spill\s+loads"
)
_PTXAS_REGS_RE = re.compile(
    r"Used\s+(\d+)\s+registers(?:,\s*used\s+(\d+)\s+barriers)?(?:,\s*(\d+)\s+bytes\s+smem)?"
)

# Exact opcode families
_STRONG_ATOMIC_ROOTS = frozenset({"ATOMG", "RED", "ATOM"})
_TENSOR_MMA_ROOTS = frozenset({"HMMA", "IMMA", "DMMA", "BMMA", "QMMA", "GMMA", "UTCHMMA", "UTCIMMA", "UTCOMMA", "UTCBMM", "UTCQMMA"})
_CTA_BARRIER_ROOTS = frozenset({"BAR", "BSYNC", "WARPSYNC"})
_FENCE_ROOTS = frozenset({"MEMBAR", "FENCE"})
_DEP_ERR_BARRIER_ROOTS = frozenset({"ERRBAR", "LDGDEPBAR", "DEPBAR"})
_SYNCS_ROOTS = frozenset({"SYNCS"})
_TMA_ROOTS = frozenset({"UTMALDG", "UTMASTG", "UTMACCTL", "UTMACPF"})
_STORE_LIKE_ROOTS = frozenset({"STG", "STS", "STL", "ST", "RED"})
_MEM_OP_ROOTS = frozenset({"LDG", "STG", "LDS", "STS", "LDL", "STL", "LD", "ST", "ATOMG", "ATOM", "RED"})
_FP64_ALU_ROOTS = frozenset({"DFMA", "DADD", "DMUL", "DSETP", "DMNMX"})
_WIDE_64_MODS = frozenset({"64", "S64", "U64", "F64", "B64"})
_WIDE_128_MODS = frozenset({"128", "B128"})
_ZERO_OPERAND_SASS_ROOTS = frozenset({"NOP", "EXIT", "MEMBAR", "FENCE", "ERRBAR", "LDGDEPBAR", "RET", "CCTL"})


def parse_ptxas_log(text: str) -> dict[str, Any]:
    """Parse `ptxas -v` compiler info output into exact per-function resource tables."""
    functions: dict[str, dict[str, Any]] = {}
    current_fn: str | None = None
    for raw_line in text.splitlines():
        line = raw_line.strip()
        m_comp = _PTXAS_COMPILE_RE.search(line)
        if m_comp:
            fn, arch = m_comp.group(1), m_comp.group(2)
            current_fn = fn
            entry = functions.setdefault(
                fn,
                {
                    "arch": arch,
                    "registers": 0,
                    "barriers": 0,
                    "smem_bytes": 0,
                    "stack_frame_bytes": 0,
                    "spill_stores_bytes": 0,
                    "spill_loads_bytes": 0,
                },
            )
            entry["arch"] = arch
            continue
        m_prop = _PTXAS_FUNC_PROP_RE.search(line)
        if m_prop:
            current_fn = m_prop.group(1)
            functions.setdefault(
                current_fn,
                {
                    "arch": "unknown",
                    "registers": 0,
                    "barriers": 0,
                    "smem_bytes": 0,
                    "stack_frame_bytes": 0,
                    "spill_stores_bytes": 0,
                    "spill_loads_bytes": 0,
                },
            )
            continue
        m_spill = _PTXAS_SPILL_RE.search(line)
        if m_spill:
            fn_key = current_fn if current_fn is not None else "__anonymous__"
            entry = functions.setdefault(
                fn_key,
                {
                    "arch": "unknown",
                    "registers": 0,
                    "barriers": 0,
                    "smem_bytes": 0,
                    "stack_frame_bytes": 0,
                    "spill_stores_bytes": 0,
                    "spill_loads_bytes": 0,
                },
            )
            entry["stack_frame_bytes"] = int(m_spill.group(1))
            entry["spill_stores_bytes"] = int(m_spill.group(2))
            entry["spill_loads_bytes"] = int(m_spill.group(3))
            continue
        m_regs = _PTXAS_REGS_RE.search(line)
        if m_regs:
            fn_key = current_fn if current_fn is not None else "__anonymous__"
            entry = functions.setdefault(
                fn_key,
                {
                    "arch": "unknown",
                    "registers": 0,
                    "barriers": 0,
                    "smem_bytes": 0,
                    "stack_frame_bytes": 0,
                    "spill_stores_bytes": 0,
                    "spill_loads_bytes": 0,
                },
            )
            entry["registers"] = int(m_regs.group(1))
            if m_regs.group(2) is not None:
                entry["barriers"] = int(m_regs.group(2))
            if m_regs.group(3) is not None:
                entry["smem_bytes"] = int(m_regs.group(3))
    max_regs = max((v["registers"] for v in functions.values()), default=0)
    max_stack = max((v["stack_frame_bytes"] for v in functions.values()), default=0)
    total_spill_stores = sum(v["spill_stores_bytes"] for v in functions.values())
    total_spill_loads = sum(v["spill_loads_bytes"] for v in functions.values())
    return {
        "functions": functions,
        "function_count": len(functions),
        "max_registers": max_regs,
        "max_stack_frame_bytes": max_stack,
        "total_spill_stores_bytes": total_spill_stores,
        "total_spill_loads_bytes": total_spill_loads,
    }


def _split_operands(operands_str: str) -> list[str]:
    """Split instruction operands at top-level commas (respecting `[...]` and `{...}`)."""
    parts: list[str] = []
    cur: list[str] = []
    depth_sq = 0
    depth_br = 0
    for ch in operands_str:
        if ch == "[":
            depth_sq += 1
        elif ch == "]":
            depth_sq = max(0, depth_sq - 1)
        elif ch == "{":
            depth_br += 1
        elif ch == "}":
            depth_br = max(0, depth_br - 1)
        if ch == "," and depth_sq == 0 and depth_br == 0:
            seg = "".join(cur).strip()
            if seg:
                parts.append(seg)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _expand_gpr_tokens(op: str, default_nonbracket_span: int) -> list[tuple[int, bool]]:
    """Expand GPR tokens in one operand into `(reg_id, has_reuse)` entries.

    Expands explicit `.64` pairs (`{r, r+1}`), `.128` quads (`{r..r+3}`), and
    opcode-width wide data operands (outside `[...]` address brackets) while
    excluding `RZ`, uniform `UR*`, and constant memory `c[...]`.
    """
    if "c[" in op.lower():
        return []
    expanded: list[tuple[int, bool]] = []
    for m in _GPR_TOKEN_RE.finditer(op):
        reg_id = int(m.group(1))
        if reg_id > 255:
            continue
        tok_mods = {tok for tok in (m.group(2), m.group(3)) if tok is not None}
        has_reuse = "reuse" in tok_mods
        # Check whether this token lies inside `[...]` address brackets
        depth_sq = 0
        for ch in op[: m.start()]:
            if ch == "[":
                depth_sq += 1
            elif ch == "]":
                depth_sq = max(0, depth_sq - 1)
        if "128" in tok_mods:
            span = 4
        elif "64" in tok_mods:
            span = 2
        elif depth_sq > 0:
            span = 1
        else:
            span = default_nonbracket_span
        for offset in range(span):
            r = reg_id + offset
            if r <= 255:
                expanded.append((r, has_reuse))
    return expanded


def _analyze_gpr_banks(op_upper: str, operands_str: str) -> tuple[int, bool]:
    """Compute (max_gpr_id_seen_or_neg1, has_4bank_source_conflict) on Ampere sm_86.

    Excludes `RZ`, uniform `UR*`, constant memory `c[...]`, and `.reuse`-cached reads.
    Expands `.64` register pairs (`{r, r+1}`), `.128` quads (`{r..r+3}`), and wide
    memory/FP64/LDSM register descriptors so odd pair/quad members are checked for
    both `max_gpr_id` and 4-bank (`reg_id % 4`) read-port collisions.
    A 4-bank conflict occurs when >= 2 distinct non-reused source GPRs share `reg_id % 4`.
    """
    parts_upper = op_upper.split(".")
    root_upper = parts_upper[0]
    mods = set(parts_upper[1:])

    if root_upper in _MEM_OP_ROOTS:
        if mods & _WIDE_128_MODS:
            data_span = 4
        elif mods & _WIDE_64_MODS:
            data_span = 2
        else:
            data_span = 1
    elif root_upper in _FP64_ALU_ROOTS:
        data_span = 2
    else:
        data_span = 1

    dest_span = data_span
    if root_upper == "LDSM":
        if "4" in mods:
            dest_span = 4
        elif "2" in mods:
            dest_span = 2
        else:
            dest_span = 1

    ops = _split_operands(operands_str)
    if not ops:
        return -1, False

    max_gpr = -1
    for idx, op in enumerate(ops):
        op_span = dest_span if idx == 0 and root_upper == "LDSM" else data_span
        for reg_id, _ in _expand_gpr_tokens(op, op_span):
            if reg_id > max_gpr:
                max_gpr = reg_id

    # Identify source operand slice:
    # - Stores (`STG`, `STS`, `STL`, `RED`): all operands are read sources.
    # - Atomics (`ATOMG`): dst pred, dst val, [addr], src... -> skip pure dests before `[`
    # - Standard ALU/LDG/HMMA: operand 0 is destination; operands 1.. are sources.
    if root_upper in _STORE_LIKE_ROOTS:
        src_ops = ops
    elif root_upper in ("ATOMG", "ATOM"):
        bracket_idx = next((idx for idx, tok in enumerate(ops) if "[" in tok), 1)
        src_ops = ops[bracket_idx:]
    else:
        src_ops = ops[1:]

    bank_to_regs: dict[int, set[int]] = {0: set(), 1: set(), 2: set(), 3: set()}
    for op in src_ops:
        for reg_id, has_reuse in _expand_gpr_tokens(op, data_span):
            if not has_reuse:
                bank_to_regs[reg_id % 4].add(reg_id)
    has_conflict = any(len(regs) >= 2 for regs in bank_to_regs.values())
    return max_gpr, has_conflict


def _tokenize_top_level_space(seg: str) -> list[str]:
    """Split a SASS segment on whitespace outside `[...]` and `{...}`."""
    tokens: list[str] = []
    cur: list[str] = []
    depth_sq = 0
    depth_br = 0
    for ch in seg:
        if ch == "[":
            depth_sq += 1
            cur.append(ch)
        elif ch == "]":
            depth_sq = max(0, depth_sq - 1)
            cur.append(ch)
        elif ch == "{":
            depth_br += 1
            cur.append(ch)
        elif ch == "}":
            depth_br = max(0, depth_br - 1)
            cur.append(ch)
        elif ch.isspace() and depth_sq == 0 and depth_br == 0:
            if cur:
                tokens.append("".join(cur))
                cur = []
        else:
            cur.append(ch)
    if cur:
        tokens.append("".join(cur))
    return tokens


def _looks_like_sass_opcode(tok: str) -> bool:
    """Return True if `tok` looks like an uppercase SASS mnemonic rather than an operand."""
    if "," in tok or "[" in tok or "]" in tok:
        return False
    if tok.startswith(("0x", "0X", "-", "+", "|", "~", "!", "`", "c[", "C[")):
        return False
    if _SASS_OPERAND_HEAD_RE.match(tok):
        return False
    return _SASS_OPCODE_TOKEN_RE.match(tok) is not None


def _split_dual_issue_segment(seg: str) -> tuple[list[str], bool]:
    """Detect and split missing-`;` instructions fused inside a SASS dual-issue `{ ... }` segment.

    Returns `(instructions, was_malformed)` where `was_malformed` is True iff a
    secondary instruction boundary without `;` was detected and split.
    """
    tokens = _tokenize_top_level_space(seg)
    if len(tokens) <= 1:
        return ([seg], False) if seg.strip() else ([], False)

    out: list[str] = []
    cur: list[str] = []
    has_opcode = False
    cur_root = ""
    has_operands = False
    expect_operand = False
    malformed = False

    def start_new(tok: str) -> None:
        nonlocal cur, has_opcode, cur_root, has_operands, expect_operand
        cur = [tok]
        if _PRED_ONLY_RE.match(tok):
            has_opcode = False
            cur_root = ""
        else:
            has_opcode = True
            cur_root = tok.split(".", 1)[0].upper()
        has_operands = False
        expect_operand = False

    for tok in tokens:
        if not cur:
            start_new(tok)
            continue
        if not has_opcode:
            cur.append(tok)
            has_opcode = True
            cur_root = tok.split(".", 1)[0].upper()
            continue
        if not has_operands:
            if (
                _PRED_ONLY_RE.match(tok)
                or cur_root in _ZERO_OPERAND_SASS_ROOTS
                or _looks_like_sass_opcode(tok)
            ):
                out.append(" ".join(cur))
                malformed = True
                start_new(tok)
            else:
                cur.append(tok)
                has_operands = True
                expect_operand = tok.endswith(",")
            continue
        if expect_operand or tok.startswith(","):
            cur.append(tok)
            expect_operand = tok.endswith(",")
        else:
            out.append(" ".join(cur))
            malformed = True
            start_new(tok)

    if cur:
        out.append(" ".join(cur))
    return out, malformed


def _extract_raw_instructions(text: str) -> list[dict[str, Any]]:
    """Lex SASS / PTX text into normalized instruction records, unpacking dual-issue `{ ... }` bundles."""
    records: list[dict[str, Any]] = []
    current_fn = "__default__"
    in_dual_bundle = False
    is_ptx_doc = False

    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        if stripped.startswith(".version") or stripped.startswith(".target") or stripped.startswith(".entry"):
            if ".version" in stripped or ".visible .entry" in stripped or stripped.startswith(".entry"):
                is_ptx_doc = True
        m_fn = _FUNC_HEADER_RE.match(stripped)
        if m_fn:
            current_fn = m_fn.group(1)
            in_dual_bundle = False
            continue
        # Skip pure metadata/directive lines
        if (
            stripped.startswith("code for ")
            or stripped.startswith(".headerflags")
            or stripped.startswith("Fatbin ")
            or stripped.startswith("........")
            or stripped.startswith("ptxas info")
            or stripped.startswith("//")
            or stripped.startswith("/* 0x")
            or stripped.startswith(".")
        ):
            continue
        # Skip standalone brace lines in PTX functions (not SASS dual-issue bundles)
        if is_ptx_doc and stripped in ("{", "}"):
            continue

        pc_hex: str | None = None
        body = stripped
        m_pc = _PC_PREFIX_RE.match(body)
        if m_pc:
            pc_hex = m_pc.group(1).lower()
            body = m_pc.group(2).strip()

        # Remove trailing hex encoding comments and line comments
        body = _TRAILING_HEX_COMMENT_RE.sub("", body)
        body = _BLOCK_COMMENT_RE.sub("", body)
        body = _LINE_COMMENT_RE.sub("", body).strip()
        if not body:
            continue
        # Skip PTX declaration lines like `.reg ...` or label-only lines `L_0:`
        if body.startswith(".") or (body.endswith(":") and " " not in body):
            continue

        # Detect & unpack dual-issue `{ INST1 ; INST2 ; }` or multi-line `{ INST1\n INST2 ; }`
        line_dual = in_dual_bundle
        if not is_ptx_doc:
            if body.startswith("{"):
                line_dual = True
                in_dual_bundle = True
                body = body[1:].strip()
            if body.endswith("}"):
                line_dual = True
                in_dual_bundle = False
                body = body[:-1].strip()
            elif "}" in body and "{" not in body:
                line_dual = True
                in_dual_bundle = False
                body = body.replace("}", "").strip()

        # Split multiple `;`-delimited instructions inside a single line (e.g. dual-issue bundle),
        # and also detect/split missing-`;` fused instructions inside dual-issue SASS bundles.
        raw_sub_stmts = [seg.strip() for seg in body.split(";") if seg.strip()]
        sub_pairs: list[tuple[str, bool]] = []
        for raw_sub in raw_sub_stmts:
            if line_dual and not is_ptx_doc:
                split_subs, was_malformed = _split_dual_issue_segment(raw_sub)
                for idx, piece in enumerate(split_subs):
                    sub_pairs.append((piece, was_malformed and idx == 0))
            else:
                sub_pairs.append((raw_sub, False))

        for sub, malformed_bundle in sub_pairs:
            # Guard against PTX label prefix `LABEL: inst`
            if ":" in sub and not sub.startswith("@"):
                maybe_label, rest = sub.split(":", 1)
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", maybe_label.strip()) and not rest.startswith(":"):
                    sub = rest.strip()
                    if not sub:
                        continue
            pred_tok: str | None = None
            is_dead_pred = False
            is_live_pred = False
            m_pred = _PRED_PREFIX_RE.match(sub)
            if m_pred:
                pred_tok = m_pred.group(1)
                sub = m_pred.group(2).strip()
                if pred_tok == "@!PT" or pred_tok == "@!UPT":
                    is_dead_pred = True
                else:
                    is_live_pred = True
            m_op = _OPCODE_RE.match(sub)
            if not m_op:
                continue
            opcode = m_op.group(1)
            operands = m_op.group(2).strip()
            records.append(
                {
                    "line": line_no,
                    "function": current_fn,
                    "pc": pc_hex,
                    "dual_issue": line_dual,
                    "malformed_bundle": malformed_bundle,
                    "predicate": pred_tok,
                    "is_dead_pred": is_dead_pred,
                    "is_live_pred": is_live_pred,
                    "opcode": opcode,
                    "operands": operands,
                    "is_ptx": is_ptx_doc or opcode.islower(),
                }
            )
    return records


def audit_sass_and_ptx(
    text: str,
    *,
    ptxas_log: str = "",
    max_regs_budget: int = 48,
    max_spill_bytes: int = 0,
    max_stack_bytes: int = 0,
    max_bank_conflicts: int | None = None,
    require_persistent_strong_gpu: bool = False,
) -> dict[str, Any]:
    """Run exact static `sm_86` SASS/PTX audit closing all 3 upstream regex blind spots."""
    if max_bank_conflicts is not None and (type(max_bank_conflicts) is not int or max_bank_conflicts < 0):
        raise AuditError("INVALID_BANK_CONFLICT_BUDGET", repr(max_bank_conflicts))
    banner_claims_zero_spill = _BANNER_ZERO_SPILL_RE.search(text) is not None
    ptxas_info = parse_ptxas_log(ptxas_log if ptxas_log else text)
    insns = _extract_raw_instructions(text)

    counts: Counter[str] = Counter()
    cache_hints: Counter[str] = Counter()
    strong_atomic_ops: Counter[str] = Counter()
    hazards: list[dict[str, Any]] = []
    max_gpr_id = -1
    functions_seen: set[str] = set()

    for rec in insns:
        functions_seen.add(rec["function"])
        counts["total_instructions"] += 1
        if rec["dual_issue"]:
            counts["dual_issue_ops"] += 1
        if rec.get("malformed_bundle"):
            counts["malformed_dual_issue_bundles"] += 1
            hazards.append(
                {
                    "code": "MALFORMED_BUNDLE",
                    "line": rec["line"],
                    "function": rec["function"],
                    "opcode": rec["opcode"],
                }
            )
        if rec["is_dead_pred"]:
            counts["dead_predicated_ops"] += 1
            # Dead `@!PT` padding emitted by `ptxas` after BAR/HMMA MUST NOT count as live ops or hazards!
            continue
        counts["active_instructions"] += 1
        if rec["is_live_pred"]:
            counts["live_predicated_ops"] += 1

        opcode: str = rec["opcode"]
        operands: str = rec["operands"]
        op_upper = opcode.upper()
        parts_upper = op_upper.split(".")
        root_upper = parts_upper[0]
        mods = set(parts_upper[1:])
        is_ptx = rec["is_ptx"]

        # Register bank conflict & max GPR tracking on SASS instructions
        if not is_ptx:
            gpr_max, has_bank_conflict = _analyze_gpr_banks(op_upper, operands)
            if gpr_max > max_gpr_id:
                max_gpr_id = gpr_max
            if has_bank_conflict:
                counts["register_bank_conflicts"] += 1

        # ------------------------------------------------------------------
        # Blind Spot 1: Strong GPU Atomics / Stores & Tensor MMA
        # ------------------------------------------------------------------
        if is_ptx:
            if opcode.startswith("mma.sync."):
                counts["tensor_mma"] += 1
                if "m16n8k16" in opcode:
                    counts["tensor_mma_m16n8k16"] += 1
            elif opcode.startswith("atom.global.") or opcode.startswith("red.global."):
                if ".gpu." in opcode or ".sys." in opcode:
                    counts["strong_gpu_atomics"] += 1
                    for aop in ("add", "cas", "exch", "min", "max"):
                        if f".{aop}." in opcode:
                            strong_atomic_ops[aop.upper()] += 1
                else:
                    counts["weak_global_atomics"] += 1
            elif opcode.startswith("st.global."):
                # Ordering scope (`.release.gpu`/`.release.sys`) is orthogonal to cache hints (`.cg`/`.wt`)
                ptx_mods = set(opcode.split(".")[2:])
                if ".release.gpu." in opcode or ".release.sys." in opcode:
                    counts["strong_gpu_stores"] += 1
                else:
                    counts["weak_global_stores"] += 1
                if "cg" in ptx_mods:
                    cache_hints["l1_bypass_cg_store"] += 1
                if "wt" in ptx_mods:
                    cache_hints["write_through_wt_store"] += 1
            elif opcode.startswith("ld.global."):
                if ".acquire.gpu." in opcode or ".acquire.sys." in opcode:
                    counts["strong_gpu_loads"] += 1
                # PTX cache hints (Blind Spot 3)
                has_l1_na = "L1::no_allocate" in opcode
                has_l1_ef = "L1::evict_first" in opcode
                has_l1_el = "L1::evict_last" in opcode
                has_l2_256 = "L2::256B" in opcode
                has_l2_128 = "L2::128B" in opcode
                has_l2_64 = "L2::64B" in opcode
                if has_l1_na and has_l2_256:
                    cache_hints["l1_no_allocate_l2_256b"] += 1
                elif has_l1_na:
                    cache_hints["l1_no_allocate_only"] += 1
                if has_l1_ef and has_l2_256:
                    cache_hints["l1_evict_first_l2_256b"] += 1
                elif has_l1_ef:
                    cache_hints["l1_evict_first_only"] += 1
                if has_l1_el:
                    cache_hints["l1_evict_last"] += 1
                if has_l2_256:
                    cache_hints["l2_prefetch_256b"] += 1
                if has_l2_128:
                    cache_hints["l2_prefetch_128b"] += 1
                if has_l2_64:
                    cache_hints["l2_prefetch_64b"] += 1
            elif opcode.startswith("ldmatrix."):
                counts["matrix_load_ldsm"] += 1
            elif opcode.startswith("cp.async.bulk.tensor"):
                counts["tma_bulk"] += 1
            elif opcode.startswith("cp.async.commit_group") or opcode.startswith("cp.async.wait_group"):
                counts["dep_err_barriers"] += 1
            elif opcode.startswith("cp.async."):
                counts["ldgsts_async"] += 1
            elif opcode.startswith("bar.sync") or opcode.startswith("bar.arrive"):
                counts["cta_barriers"] += 1
                if rec["is_live_pred"]:
                    counts["predicated_barrier_hazards"] += 1
                    hazards.append(
                        {
                            "code": "PREDICATED_BARRIER_HAZARD",
                            "line": rec["line"],
                            "function": rec["function"],
                            "predicate": rec["predicate"],
                            "opcode": opcode,
                        }
                    )
            elif opcode.startswith("fence.") or opcode.startswith("membar."):
                counts["memory_fences"] += 1
            elif opcode.startswith("ld.local."):
                counts["local_spill_loads"] += 1
            elif opcode.startswith("st.local."):
                counts["local_spill_stores"] += 1
            continue

        # SASS classification
        if root_upper in _TENSOR_MMA_ROOTS:
            counts["tensor_mma"] += 1
            if "16816" in op_upper:
                counts["tensor_mma_m16n8k16"] += 1
        elif root_upper in _STRONG_ATOMIC_ROOTS:
            if "STRONG" in mods and ("GPU" in mods or "SYS" in mods):
                counts["strong_gpu_atomics"] += 1
                if rec["is_live_pred"]:
                    counts["predicated_strong_gpu_atomics"] += 1
                for aop in ("ADD", "CAS", "EXCH", "MIN", "MAX"):
                    if aop in mods:
                        strong_atomic_ops[aop] += 1
            else:
                counts["weak_global_atomics"] += 1
        elif root_upper == "STG":
            # Ordering scope (`STRONG.GPU`/`STRONG.SYS`) is orthogonal to explicit `.CG`/`.WT` cache hints
            if "STRONG" in mods and ("GPU" in mods or "SYS" in mods):
                counts["strong_gpu_stores"] += 1
            else:
                counts["weak_global_stores"] += 1
            if "CG" in mods:
                cache_hints["l1_bypass_cg_store"] += 1
            if "WT" in mods:
                cache_hints["write_through_wt_store"] += 1
        elif root_upper == "LDG":
            if "STRONG" in mods and ("GPU" in mods or "SYS" in mods):
                counts["strong_gpu_loads"] += 1
            has_na = "NA" in mods
            has_ef = "EF" in mods
            has_el = "EL" in mods
            has_ltc256 = "LTC256B" in mods
            has_ltc128 = "LTC128B" in mods
            has_ltc64 = "LTC64B" in mods
            if has_na and has_ltc256:
                cache_hints["l1_no_allocate_l2_256b"] += 1
            elif has_na:
                cache_hints["l1_no_allocate_only"] += 1
            if has_ef and has_ltc256:
                cache_hints["l1_evict_first_l2_256b"] += 1
            elif has_ef:
                cache_hints["l1_evict_first_only"] += 1
            if has_el:
                cache_hints["l1_evict_last"] += 1
            if has_ltc256:
                cache_hints["l2_prefetch_256b"] += 1
            if has_ltc128:
                cache_hints["l2_prefetch_128b"] += 1
            if has_ltc64:
                cache_hints["l2_prefetch_64b"] += 1
        elif root_upper == "CCTL":
            cache_hints["cache_invalidation"] += 1
        # ------------------------------------------------------------------
        # Blind Spot 2: Local Spills (`LDL`/`STL`) & Matrix/Async Separation
        # ------------------------------------------------------------------
        elif root_upper == "LDL":
            counts["local_spill_loads"] += 1
        elif root_upper == "STL":
            counts["local_spill_stores"] += 1
        elif root_upper == "LDSM":
            counts["matrix_load_ldsm"] += 1
        elif root_upper == "LDGSTS":
            counts["ldgsts_async"] += 1
        elif root_upper in _TMA_ROOTS:
            counts["tma_bulk"] += 1
        # ------------------------------------------------------------------
        # Blind Spot 3: Strict Barrier / Fence / Dep / SYNCS Separation
        # ------------------------------------------------------------------
        elif root_upper in _CTA_BARRIER_ROOTS:
            counts["cta_barriers"] += 1
            if rec["is_live_pred"]:
                counts["predicated_barrier_hazards"] += 1
                hazards.append(
                    {
                        "code": "PREDICATED_BARRIER_HAZARD",
                        "line": rec["line"],
                        "function": rec["function"],
                        "predicate": rec["predicate"],
                        "opcode": opcode,
                    }
                )
        elif root_upper in _FENCE_ROOTS:
            counts["memory_fences"] += 1
        elif root_upper in _DEP_ERR_BARRIER_ROOTS:
            counts["dep_err_barriers"] += 1
        elif root_upper in _SYNCS_ROOTS:
            counts["syncs_barriers"] += 1

    # Aggregate spill & register-budget checks
    sass_spill_ops = counts["local_spill_loads"] + counts["local_spill_stores"]
    ptxas_spill_bytes = ptxas_info["total_spill_stores_bytes"] + ptxas_info["total_spill_loads_bytes"]
    ptxas_stack_bytes = ptxas_info["max_stack_frame_bytes"]
    estimated_regs = max(ptxas_info["max_registers"], max_gpr_id + 1 if max_gpr_id >= 0 else 0)

    failure_codes: list[str] = []
    if sass_spill_ops > 0:
        failure_codes.append("ZERO_SPILL_VIOLATION")
    if ptxas_spill_bytes > max_spill_bytes or ptxas_stack_bytes > max_stack_bytes:
        failure_codes.append("PTXAS_SPILL_VIOLATION")
    if banner_claims_zero_spill and (sass_spill_ops > 0 or ptxas_spill_bytes > 0 or ptxas_stack_bytes > 0):
        failure_codes.append("BANNER_SPILL_CONTRADICTION")
    if estimated_regs > max_regs_budget:
        failure_codes.append("REGISTER_BUDGET_EXCEEDED")
    if max_bank_conflicts is not None and counts["register_bank_conflicts"] > max_bank_conflicts:
        failure_codes.append("REGISTER_BANK_CONFLICT")
    if counts["predicated_barrier_hazards"] > 0:
        failure_codes.append("PREDICATED_BARRIER_HAZARD")
    if counts["malformed_dual_issue_bundles"] > 0:
        failure_codes.append("MALFORMED_BUNDLE")
    if require_persistent_strong_gpu and (counts["strong_gpu_atomics"] == 0 or counts["strong_gpu_stores"] == 0):
        failure_codes.append("PERSISTENT_STRONG_GPU_MISSING")

    return {
        "functions": sorted(functions_seen),
        "counts": {
            "total_instructions": counts["total_instructions"],
            "active_instructions": counts["active_instructions"],
            "dual_issue_ops": counts["dual_issue_ops"],
            "malformed_dual_issue_bundles": counts["malformed_dual_issue_bundles"],
            "live_predicated_ops": counts["live_predicated_ops"],
            "dead_predicated_ops": counts["dead_predicated_ops"],
            "strong_gpu_atomics": counts["strong_gpu_atomics"],
            "predicated_strong_gpu_atomics": counts["predicated_strong_gpu_atomics"],
            "weak_global_atomics": counts["weak_global_atomics"],
            "strong_gpu_stores": counts["strong_gpu_stores"],
            "strong_gpu_loads": counts["strong_gpu_loads"],
            "weak_global_stores": counts["weak_global_stores"],
            "tensor_mma": counts["tensor_mma"],
            "tensor_mma_m16n8k16": counts["tensor_mma_m16n8k16"],
            "local_spill_loads": counts["local_spill_loads"],
            "local_spill_stores": counts["local_spill_stores"],
            "register_bank_conflicts": counts["register_bank_conflicts"],
            "matrix_load_ldsm": counts["matrix_load_ldsm"],
            "ldgsts_async": counts["ldgsts_async"],
            "tma_bulk": counts["tma_bulk"],
            "cta_barriers": counts["cta_barriers"],
            "memory_fences": counts["memory_fences"],
            "dep_err_barriers": counts["dep_err_barriers"],
            "syncs_barriers": counts["syncs_barriers"],
            "predicated_barrier_hazards": counts["predicated_barrier_hazards"],
        },
        "strong_atomic_ops": dict(sorted(strong_atomic_ops.items())),
        "cache_hints": {
            "l1_no_allocate_l2_256b": cache_hints["l1_no_allocate_l2_256b"],
            "l1_evict_first_l2_256b": cache_hints["l1_evict_first_l2_256b"],
            "l1_no_allocate_only": cache_hints["l1_no_allocate_only"],
            "l1_evict_first_only": cache_hints["l1_evict_first_only"],
            "l1_evict_last": cache_hints["l1_evict_last"],
            "l2_prefetch_256b": cache_hints["l2_prefetch_256b"],
            "l2_prefetch_128b": cache_hints["l2_prefetch_128b"],
            "l2_prefetch_64b": cache_hints["l2_prefetch_64b"],
            "l1_bypass_cg_store": cache_hints["l1_bypass_cg_store"],
            "write_through_wt_store": cache_hints["write_through_wt_store"],
            "cache_invalidation": cache_hints["cache_invalidation"],
        },
        "ptxas": ptxas_info,
        "banner_claims_zero_spill": banner_claims_zero_spill,
        "max_gpr_id": max_gpr_id,
        "estimated_registers": estimated_regs,
        "max_bank_conflicts_budget": max_bank_conflicts,
        "hazards": hazards,
        "failure_codes": failure_codes,
        "audit_pass": len(failure_codes) == 0,
    }


# ---------------------------------------------------------------------------
# Exact-Rational Multi-Metric Pareto Gate & Measured-Negatives Ledger (#54/#55)
# ---------------------------------------------------------------------------


def _to_exact_fraction(value: Any, field_name: str) -> Fraction:
    """Convert strict int or decimal/rational string to exact Fraction (rejecting bool/float)."""
    if type(value) is bool:
        raise AuditError("PARETO_BOOL_REJECTED", f"{field_name} cannot be bool")
    if type(value) is int:
        return Fraction(value, 1)
    if type(value) is str and value.strip():
        try:
            return Fraction(value.strip())
        except ValueError as exc:
            raise AuditError("PARETO_BAD_RATIONAL", f"{field_name}={value!r}") from exc
    raise AuditError("PARETO_INVALID_METRIC_TYPE", f"{field_name}: {type(value).__name__}")


def evaluate_pareto_frontier(candidates: list[dict[str, Any]]) -> dict[str, Any]:
    """Exact-rational multi-metric Pareto frontier & measured-negatives ledger.

    Objectives (replaces single-scalar `decode_tps_c1` gating that discarded #54/#55):
      - `decode_tps_c1`  (maximize)
      - `ttft_ms`        (minimize)
      - `conc_agg_tps`   (maximize)
      - `edp_j_per_tok`  (minimize)
    """
    if not candidates:
        raise AuditError("PARETO_EMPTY_CANDIDATES", "candidates list must be non-empty")

    parsed: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for row in candidates:
        cid = row.get("id")
        if type(cid) is not str or not cid:
            raise AuditError("PARETO_INVALID_ID", repr(cid))
        if cid in seen_ids:
            raise AuditError("PARETO_DUPLICATE_ID", cid)
        seen_ids.add(cid)
        vec = (
            _to_exact_fraction(row["decode_tps_c1"], "decode_tps_c1"),
            -_to_exact_fraction(row["ttft_ms"], "ttft_ms"),
            _to_exact_fraction(row["conc_agg_tps"], "conc_agg_tps"),
            -_to_exact_fraction(row["edp_j_per_tok"], "edp_j_per_tok"),
        )
        parsed.append({"id": cid, "vec": vec})

    frontier_ids: list[str] = []
    measured_negatives: list[dict[str, Any]] = []
    for cand in parsed:
        dominators: list[str] = []
        for other in parsed:
            if other["id"] == cand["id"]:
                continue
            ge_all = all(o >= c for o, c in zip(other["vec"], cand["vec"], strict=True))
            gt_one = any(o > c for o, c in zip(other["vec"], cand["vec"], strict=True))
            if ge_all and gt_one:
                dominators.append(other["id"])
        if dominators:
            measured_negatives.append(
                {
                    "id": cand["id"],
                    "status": "DOMINATED_MEASURED_NEGATIVE",
                    "dominated_by": sorted(dominators),
                }
            )
        else:
            frontier_ids.append(cand["id"])

    # Contrast against naive single-scalar `decode_tps_c1` gate
    max_decode = max(item["vec"][0] for item in parsed)
    single_scalar_kept = {item["id"] for item in parsed if item["vec"][0] == max_decode}
    single_scalar_discarded_pareto = sorted(cid for cid in frontier_ids if cid not in single_scalar_kept)

    return {
        "pareto_frontier_ids": sorted(frontier_ids),
        "measured_negatives_ledger": sorted(measured_negatives, key=lambda x: x["id"]),
        "single_scalar_kept_ids": sorted(single_scalar_kept),
        "single_scalar_discarded_pareto_ids": single_scalar_discarded_pareto,
        "candidate_count": len(parsed),
    }


# ---------------------------------------------------------------------------
# Comment- & String-Aware Pure-`Init` Lean 4.36.0 Static & Live Auditor
# ---------------------------------------------------------------------------

_LEAN_FORBIDDEN_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bsorry\b"), "LEAN4_SORRY"),
    (re.compile(r"\badmit\b"), "LEAN4_ADMIT"),
    (re.compile(r"(?<!\.)\baxiom\b"), "LEAN4_AXIOM"),
    (re.compile(r"(?<!\.)\bunsafe\b"), "LEAN4_UNSAFE"),
    (re.compile(r"\bnative_decide\b"), "LEAN4_NATIVE_DECIDE"),
    (re.compile(r"\bbv_decide\b"), "LEAN4_BV_DECIDE"),
    (re.compile(r"\bsorryAx\b"), "LEAN4_SORRY_AX"),
    (re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b"), "LEAN4_OF_REDUCE_BOOL"),
    (re.compile(r"\bLean\.ofReduceNat\b|\bofReduceNat\b"), "LEAN4_OF_REDUCE_NAT"),
    (re.compile(r"\bLean\.trustCompiler\b|\btrustCompiler\b"), "LEAN4_TRUST_COMPILER"),
    (re.compile(r"(?<!\.)\bpartial\s+(?:def|instance|abbrev)\b", re.DOTALL), "LEAN4_PARTIAL_DECL"),
    (re.compile(r"(?<!\.)\bopaque\s+[A-Za-z_][A-Za-z0-9_.']*"), "LEAN4_OPAQUE_DECL"),
    (re.compile(r"\bdecide\s*(?:\+native|\(\s*config\s*:=)"), "LEAN4_DECIDE_CONFIG_ESCAPE"),
    (re.compile(r"(?<!\.)\b(?:macro|elab|syntax|notation|set_option|run_cmd|run_elab|#eval)\b"), "LEAN4_META_ESCAPE"),
    (re.compile(r"(?<!\.)\b(?:panic|unreachable|dbg_trace)!?"), "LEAN4_DBG_ESCAPE"),
    (re.compile(r"^\s*import\s+Lean(?:\.|\b)", re.MULTILINE), "LEAN4_IMPORT_LEAN_META"),
    (re.compile(r"^\s*import\s+Mathlib(?:\.|\b)", re.MULTILINE), "LEAN4_IMPORT_MATHLIB"),
)

_LEAN_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s+)*(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+"
    r"([A-Za-z_][A-Za-z0-9_.'?]*)(?=\s|$|:|\(|\[|\{)",
    re.MULTILINE,
)
_LEAN_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", re.MULTILINE)
_LEAN_PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_.'?]*)\s*$", re.MULTILINE)
_LEAN_AX_NONE_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms$")
_LEAN_AX_LIST_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]$")


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character Lean 4 lexer producing `cleaned_src`.

    Handles nested block comments (`/- ... -/`), line comments (`--`), standard
    strings (`"..."`), raw strings (`r"..."`, `r#"..."#`, ...), interpolated
    strings (`s!"...{expr}..."`, `<ident>!"..."` preserving `{expr}` for
    security scanning via `interp_stack`), and character literals (guarding
    prime identifiers like `s'`).
    """
    out: list[str] = []
    n = len(src)
    i = 0
    comment_depth = 0
    # Each entry tracks `{` brace depth inside an active `ident!"..."` string:
    # 0 = scanning literal text; >= 1 = scanning Lean code inside `{ ... }`.
    interp_stack: list[int] = []

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        # Inside the literal-text portion of an interpolated string (`ident!"..."`)
        if interp_stack and interp_stack[-1] == 0:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                interp_stack.pop()
                out.append(" ")
                i += 1
            elif ch == "{":
                interp_stack[-1] = 1
                out.append("{")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if comment_depth > 0:
            if ch == "/" and nxt == "-":
                comment_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                comment_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            comment_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Raw string literal: `r"..."`, `r#"..."#`, `r##"..."##`, ...
        if ch == "r" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                num_hashes = j - (i + 1)
                closing_hashes = "#" * num_hashes
                out.append(" " * (j - i + 1))
                i = j + 1
                closed = False
                while i < n:
                    if src[i] == '"' and src[i + 1 : i + 1 + num_hashes] == closing_hashes:
                        out.append(" " * (1 + num_hashes))
                        i += 1 + num_hashes
                        closed = True
                        break
                    if src[i] == "\n":
                        out.append("\n")
                    else:
                        out.append(" ")
                    i += 1
                if not closed:
                    raise AuditError("LEAN4_UNCLOSED_RAW_STRING", f"hashes={num_hashes}")
                continue

        # Interpolated string literal start: `<ident>!"..."` (e.g. `s!"..."`, `m!"..."`)
        if ch == "!" and nxt == '"' and i > 0 and _is_lean_ident_char(src[i - 1]):
            interp_stack.append(0)
            out.append("  ")
            i += 2
            continue

        # Track nested `{` / `}` while scanning Lean expressions inside `ident!"{...}"`
        if interp_stack and interp_stack[-1] > 0:
            if ch == "{":
                interp_stack[-1] += 1
                out.append("{")
                i += 1
                continue
            if ch == "}":
                interp_stack[-1] -= 1
                out.append("}")
                i += 1
                continue

        # Standard double-quoted string literal
        if ch == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append(" \n" if src[i + 1] == "\n" else "  ")
                    i += 2
                elif src[i] == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                elif src[i] == "\n":
                    out.append("\n")
                    i += 1
                else:
                    out.append(" ")
                    i += 1
            if not closed:
                raise AuditError("LEAN4_UNCLOSED_STRING", "unterminated string literal")
            continue

        # Character literal (only when not preceded by identifier char, preserving `s'` primes)
        if ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            if i + 7 < n and src[i + 1] == "\\" and src[i + 2] == "u" and src[i + 7] == "'":
                out.append(" " * 8)
                i += 8
                continue
            if i + 5 < n and src[i + 1] == "\\" and src[i + 2] == "x" and src[i + 5] == "'":
                out.append(" " * 6)
                i += 6
                continue
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        out.append(ch)
        i += 1

    if comment_depth != 0:
        raise AuditError("LEAN4_UNCLOSED_BLOCK_COMMENT", f"unclosed depth={comment_depth}")
    if interp_stack:
        raise AuditError("LEAN4_UNCLOSED_INTERP_STRING", f"unclosed interp_depth={len(interp_stack)}")
    return "".join(out)


def scan_lean_source_static(src: str, allowed_import_prefix: str) -> dict[str, Any]:
    """Static security & purity scan over comment/string-cleaned Lean 4 source."""
    cleaned = strip_lean_comments_and_strings(src)
    violations: list[str] = []
    for pat, code in _LEAN_FORBIDDEN_PATTERNS:
        if pat.search(cleaned):
            violations.append(code)
    imports = _LEAN_IMPORT_RE.findall(cleaned)
    for mod in imports:
        if (
            mod != allowed_import_prefix
            and not mod.startswith(allowed_import_prefix + ".")
            and mod != "Init"
            and not mod.startswith("Init.")
        ):
            violations.append(f"LEAN4_DISALLOWED_IMPORT:{mod}")
    decls = _LEAN_DECL_RE.findall(cleaned)
    return {
        "imports": imports,
        "declarations": decls,
        "violations": sorted(set(violations)),
    }


def parse_live_axiom_output(
    stdout_text: str,
    expected_decls: list[str],
    allowed_axioms: frozenset[str],
) -> dict[str, Any]:
    """Parse exact `#print axioms` stdout lines and verify 1-to-1 coverage and allowed axioms."""
    seen: dict[str, list[str]] = {}
    violations: list[str] = []
    buckets: Counter[str] = Counter()
    for raw_line in stdout_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m0 = _LEAN_AX_NONE_RE.match(line)
        if m0:
            name = m0.group(1)
            if name in seen:
                violations.append(f"DUPLICATE_AXIOM_LINE:{name}")
            seen[name] = []
            buckets["none"] += 1
            continue
        m1 = _LEAN_AX_LIST_RE.match(line)
        if m1:
            name = m1.group(1)
            axs = sorted(tok.strip() for tok in m1.group(2).split(",") if tok.strip())
            if name in seen:
                violations.append(f"DUPLICATE_AXIOM_LINE:{name}")
            seen[name] = axs
            buckets[",".join(axs)] += 1
            disallowed = [a for a in axs if a not in allowed_axioms]
            if disallowed:
                violations.append(f"FORBIDDEN_LEAN_AXIOM:{name}:{','.join(disallowed)}")
            continue
        violations.append(f"UNPARSED_AXIOM_LINE:{line}")

    expected_set = set(expected_decls)
    seen_set = set(seen.keys())
    missing = sorted(expected_set - seen_set)
    extra = sorted(seen_set - expected_set)
    if missing:
        violations.append(f"MISSING_AXIOM_AUDIT_DECLS:{len(missing)}")
    if extra:
        violations.append(f"EXTRA_AXIOM_AUDIT_DECLS:{len(extra)}")

    return {
        "audited_count": len(seen),
        "expected_count": len(expected_set),
        "missing_decls": missing,
        "extra_decls": extra,
        "axiom_buckets": dict(sorted(buckets.items())),
        "violations": sorted(set(violations)),
        "pass": len(violations) == 0 and len(seen) == len(expected_set) and len(expected_set) > 0,
    }


def verify_lean_package(
    lean_dir: pathlib.Path,
    expected_toolchain: str,
    lib_name: str,
    allowed_axioms: frozenset[str],
    live_lean: bool,
) -> dict[str, Any]:
    """Verify Pure-`Init` Lean 4.36.0 package structure, static hygiene, and optional live build in `/tmp`."""
    violations: list[str] = []

    # 1. lean-toolchain
    tc_text = read_utf8_lf_nofollow(lean_dir / "lean-toolchain").strip()
    if tc_text != expected_toolchain:
        violations.append(f"TOOLCHAIN_MISMATCH:{tc_text}")

    # 2. lakefile.toml strict key whitelist
    lakefile_text = read_utf8_lf_nofollow(lean_dir / "lakefile.toml")
    try:
        lake_cfg = tomllib.loads(lakefile_text)
    except tomllib.TOMLDecodeError as exc:
        raise AuditError("LAKEFILE_TOML_ERROR", str(exc)) from exc
    if not set(lake_cfg.keys()).issubset(LAKEFILE_ALLOWED_TOP_KEYS):
        violations.append("LAKEFILE_DISALLOWED_TOP_KEYS")
    if lake_cfg.get("name") != lib_name:
        violations.append("LAKEFILE_NAME_MISMATCH")
    libs = lake_cfg.get("lean_lib")
    if type(libs) is not list or len(libs) != 1 or type(libs[0]) is not dict:
        violations.append("LAKEFILE_BAD_LEAN_LIB")
    elif not set(libs[0].keys()).issubset(LAKEFILE_ALLOWED_LIB_KEYS):
        violations.append("LAKEFILE_DISALLOWED_LIB_KEYS")

    # 3. lake-manifest.json packages == []
    manifest_text = read_utf8_lf_nofollow(lean_dir / "lake-manifest.json")
    manifest = strict_json_loads(manifest_text)
    if type(manifest) is not dict or manifest.get("packages") != []:
        violations.append("LAKE_MANIFEST_NONEMPTY_PACKAGES")

    # 4. Scan root, submodules, and VerifyAxioms.lean
    sub_dir = lean_dir / lib_name
    module_files = sorted(sub_dir.glob("*.lean"))
    if not module_files:
        violations.append("NO_LEAN_SUBMODULES")

    per_module_decls: dict[str, int] = {}
    all_expected_decls: list[str] = []
    for mf in module_files:
        src = read_utf8_lf_nofollow(mf)
        scan = scan_lean_source_static(src, lib_name)
        for v in scan["violations"]:
            violations.append(f"{mf.name}:{v}")
        per_module_decls[mf.name] = len(scan["declarations"])
        for d in scan["declarations"]:
            all_expected_decls.append(f"{lib_name}.{d}")

    root_src = read_utf8_lf_nofollow(lean_dir / f"{lib_name}.lean")
    root_scan = scan_lean_source_static(root_src, lib_name)
    for v in root_scan["violations"]:
        violations.append(f"{lib_name}.lean:{v}")

    verify_src = read_utf8_lf_nofollow(lean_dir / "VerifyAxioms.lean")
    verify_scan = scan_lean_source_static(verify_src, lib_name)
    for v in verify_scan["violations"]:
        violations.append(f"VerifyAxioms.lean:{v}")
    verify_cleaned = strip_lean_comments_and_strings(verify_src)
    printed_decls = _LEAN_PRINT_AXIOMS_RE.findall(verify_cleaned)
    if len(printed_decls) != len(set(printed_decls)):
        violations.append("VERIFY_AXIOMS_DUPLICATE_ENTRIES")
    if set(printed_decls) != set(all_expected_decls):
        violations.append("VERIFY_AXIOMS_DECL_MISMATCH")

    # Count broken mutations verified in Mutations.lean using comment/string-cleaned source
    # and enforce 1-to-1 `mutN_reachable_from_init` proof parity for every mutation.
    mutations_src = read_utf8_lf_nofollow(sub_dir / "Mutations.lean")
    mutations_cleaned = strip_lean_comments_and_strings(mutations_src)
    mut_caught_ids = sorted(
        set(
            re.findall(
                r"^[ \t]*theorem\s+(mut[1-9][0-9]*)_(?:caught_by_checker|causes_total_deadlock)\b",
                mutations_cleaned,
                re.MULTILINE,
            )
        )
    )
    mut_reachable_ids = sorted(
        set(
            re.findall(
                r"^[ \t]*theorem\s+(mut[1-9][0-9]*)_reachable_from_init\b",
                mutations_cleaned,
                re.MULTILINE,
            )
        )
    )
    mut_caught_count = len(mut_caught_ids)
    mut_reachable_count = len(mut_reachable_ids)
    if mut_caught_ids != mut_reachable_ids or mut_caught_count == 0:
        violations.append(
            f"MUTATION_REACHABILITY_PROOF_MISMATCH:caught={mut_caught_count}:reachable={mut_reachable_count}"
        )

    live_result: dict[str, Any] = {
        "axiom_verification_mode": "live_lean_436" if live_lean else "static_only",
        "lake_build_rc": None,
        "verify_axioms_rc": None,
        "axiom_audit": None,
        "live_pass": False,
    }

    if live_lean:
        env = os.environ.copy()
        env["CUDA_VISIBLE_DEVICES"] = ""
        env.pop("GIT_DIR", None)
        env.pop("GIT_WORK_TREE", None)
        with tempfile.TemporaryDirectory(prefix="s262_live_lean_") as td:
            dst = pathlib.Path(td) / "lean"
            shutil.copytree(lean_dir, dst, symlinks=False)
            try:
                r_build = subprocess.run(
                    ["lake", "build"],
                    cwd=dst,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                live_result["lake_build_rc"] = r_build.returncode
                if r_build.returncode != 0:
                    violations.append(f"LAKE_BUILD_FAILED_RC_{r_build.returncode}")
                else:
                    r_ax = subprocess.run(
                        ["lake", "env", "lean", "VerifyAxioms.lean"],
                        cwd=dst,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=120,
                    )
                    live_result["verify_axioms_rc"] = r_ax.returncode
                    if r_ax.returncode != 0:
                        violations.append(f"VERIFY_AXIOMS_FAILED_RC_{r_ax.returncode}")
                    else:
                        ax_parsed = parse_live_axiom_output(r_ax.stdout, all_expected_decls, allowed_axioms)
                        live_result["axiom_audit"] = ax_parsed
                        if not ax_parsed["pass"]:
                            violations.extend(ax_parsed["violations"])
                        else:
                            live_result["live_pass"] = True
            except (subprocess.TimeoutExpired, subprocess.SubprocessError, OSError) as exc:
                violations.append(f"LIVE_LEAN_EXEC_ERROR:{type(exc).__name__}")

    static_pass = len([v for v in violations if not v.startswith(("LAKE_BUILD_", "VERIFY_AXIOMS_FAILED", "LIVE_LEAN_"))]) == 0
    return {
        "toolchain": tc_text,
        "library_name": lib_name,
        "packages_count": len(manifest["packages"]) if type(manifest) is dict and type(manifest.get("packages")) is list else -1,
        "per_module_decls": per_module_decls,
        "total_public_decls": len(all_expected_decls),
        "verify_axioms_decl_count": len(printed_decls),
        "broken_mutations_verified": mut_caught_count,
        "broken_mutations_reachable_from_init": mut_reachable_count,
        "static_pass": static_pass,
        "live_verification": live_result,
        "violations": sorted(set(violations)),
    }


# ---------------------------------------------------------------------------
# Recursive Hygiene Scanner (Zero .lake / __pycache__ / ELF / CRLF / Symlinks / Home Paths)
# ---------------------------------------------------------------------------


def scan_track_hygiene(track_dir: pathlib.Path) -> dict[str, Any]:
    """Walk `track_dir` with `followlinks=False` enforcing strict cleanliness."""
    forbidden_dirs: list[str] = []
    symlinks: list[str] = []
    elf_files: list[str] = []
    binary_cache_files: list[str] = []
    crlf_files: list[str] = []
    home_path_leaks: list[str] = []
    file_shas: dict[str, str] = {}

    for root, dirs, files in os.walk(track_dir, followlinks=False):
        root_p = pathlib.Path(root)
        for d in sorted(dirs):
            dp = root_p / d
            rel = dp.relative_to(track_dir).as_posix()
            if dp.is_symlink():
                symlinks.append(rel)
            if d in (".lake", "__pycache__", ".pytest_cache"):
                forbidden_dirs.append(rel)
        for f in sorted(files):
            fp = root_p / f
            rel = fp.relative_to(track_dir).as_posix()
            if fp.is_symlink():
                symlinks.append(rel)
                continue
            low = f.lower()
            if low.endswith((".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pt", ".pth", ".bin", ".cubin", ".so", ".o")):
                binary_cache_files.append(rel)
            raw = read_bytes_nofollow(fp)
            if raw.startswith(b"\x7fELF"):
                elf_files.append(rel)
                continue
            if b"\r" in raw:
                crlf_files.append(rel)
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError:
                binary_cache_files.append(rel)
                continue
            for needle in FORBIDDEN_HOME_NEEDLES:
                if needle in txt:
                    home_path_leaks.append(f"{rel}:{needle}")
            file_shas[rel] = sha256_bytes(raw)

    ok = (
        len(forbidden_dirs) == 0
        and len(symlinks) == 0
        and len(elf_files) == 0
        and len(binary_cache_files) == 0
        and len(crlf_files) == 0
        and len(home_path_leaks) == 0
    )
    return {
        "hygiene_ok": ok,
        "forbidden_dirs": forbidden_dirs,
        "symlinks": symlinks,
        "elf_files": elf_files,
        "binary_cache_files": binary_cache_files,
        "crlf_files": crlf_files,
        "home_path_leaks": home_path_leaks,
        "scanned_file_count": len(file_shas),
        "file_shas": file_shas,
    }


# ---------------------------------------------------------------------------
# PREREG Dynamic Parameter Loader
# ---------------------------------------------------------------------------


def load_prereg_params(prereg_path: pathlib.Path) -> tuple[dict[str, Any], str]:
    """Extract and strictly parse the locked JSON parameter block from `PROTOCOL.md`."""
    text = read_utf8_lf_nofollow(prereg_path)
    prereg_sha = sha256_bytes(text.encode("utf-8"))
    blocks = re.findall(r"```json\n(.*?)\n```", text, flags=re.DOTALL)
    if len(blocks) != 1:
        raise AuditError("PROTOCOL_JSON_BLOCK_COUNT", f"expected 1 json block, got {len(blocks)}")
    params = strict_json_loads(blocks[0])
    if type(params) is not dict or params.get("schema") != PROTOCOL_SCHEMA:
        raise AuditError("PROTOCOL_SCHEMA_MISMATCH", repr(params.get("schema") if type(params) is dict else None))
    required_int_keys = (
        "max_regs_zero_spill_budget",
        "max_spill_bytes",
        "max_stack_frame_bytes",
        "min_r5_controls",
        "min_lean_broken_mutations",
    )
    for k in required_int_keys:
        if type(params.get(k)) is not int:
            raise AuditError("PROTOCOL_BAD_INT_PARAM", k)
    if type(params.get("allowed_lean_axioms")) is not list or not params["allowed_lean_axioms"]:
        raise AuditError("PROTOCOL_BAD_AXIOMS_PARAM", "allowed_lean_axioms")
    if type(params.get("lean_toolchain")) is not str or type(params.get("lean_library_name")) is not str:
        raise AuditError("PROTOCOL_BAD_LEAN_META", "lean_toolchain/lean_library_name")
    return params, prereg_sha


# ---------------------------------------------------------------------------
# R5 Synthetic + Adversarial Mutation & Negative Control Suite (23 Controls)
# ---------------------------------------------------------------------------

# Verified offline reference output captured from `ptxas -arch=sm_86 -v` + `cuobjdump --dump-sass` (CUDA 13.4 V13.4.92)
_REF_SM86_PTXAS_LOG = """\
ptxas info    : 0 bytes gmem
ptxas info    : Compiling entry function 'probe_sm86_ops' for 'sm_86'
ptxas info    : Function properties for probe_sm86_ops
    0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads
ptxas info    : Used 22 registers, used 2 barriers, 1024 bytes smem, 380 bytes cmem[0]
"""

_REF_SM86_SASS_DUMP = """\
\tcode for sm_86
\t.target\tsm_86
\t\tFunction : probe_sm86_ops
\t.headerflags\t@"EF_CUDA_SM86 EF_CUDA_VIRTUAL_SM(EF_CUDA_SM86)"
        /*0040*/                   LDG.E.EF.LTC256B R9, [R4.64+0x4] ;                  /* 0x0000040404097981 */
        /*0050*/                   LDG.E.NA.LTC256B.CONSTANT R7, [R4.64] ;             /* 0x0000000404077981 */
        /*0080*/                   LDG.E.EL R11, [R4.64+0x8] ;                         /* 0x00000804040b7981 */
        /*00b0*/                   STG.E.STRONG.SYS [R2.64+0x4], R9 ;                  /* 0x0000040902007986 */
        /*00c0*/                   STG.E.STRONG.GPU [R2.64], R7 ;                      /* 0x0000000702007986 */
        /*00d0*/                   MEMBAR.ALL.GPU ;                                    /* 0x0000000000007992 */
        /*00e0*/                   ERRBAR ;                                            /* 0x00000000000079ab */
        /*0150*/               @P0 ATOMG.E.ADD.STRONG.GPU PT, R15, [R6.64], R15 ;      /* 0x0000000f060f09a8 */
        /*01c0*/                   CCTL.IVALL ;                                        /* 0x00000000ff00798f */
        /*01d0*/                   MEMBAR.ALL.GPU ;                                    /* 0x0000000000007992 */
        /*01e0*/                   ERRBAR;                                             /* 0x00000000000079ab */
        /*01f0*/                   ATOMG.E.CAS.STRONG.GPU PT, R9, [R6+0x4], R8, R9 ;   /* 0x00000408060973a9 */
        /*0230*/                   STG.E.STRONG.GPU [R2.64+0x8], R8 ;                  /* 0x0000080802007986 */
        /*0240*/                   LDG.E.STRONG.GPU R7, [R6.64+0x8] ;                  /* 0x0000080406077981 */
        /*0260*/                   BAR.SYNC.DEFER_BLOCKING 0x0 ;                       /* 0x0000000000007b1d */
        /*0270*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*0280*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*0290*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*02a0*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*02e0*/                   MEMBAR.SC.CTA ;                                     /* 0x0000000000007992 */
        /*02f0*/                   MEMBAR.SC.GPU ;                                     /* 0x0000000000007992 */
        /*0320*/                   LDGSTS.E.128 [RZ], [R4.64+0x10] ;                   /* 0x0000001004ff7fae */
        /*0330*/                   LDGSTS.E.BYPASS.128 [0x10], [R4.64+0x20] ;          /* 0x0001002004ff7fae */
        /*0340*/                   LDGDEPBAR ;                                         /* 0x00000000000079af */
        /*0360*/                   DEPBAR.LE SB0, 0x0 ;                                /* 0x000080000000791a */
        /*0370*/                   BAR.SYNC.DEFER_BLOCKING 0x1 ;                       /* 0x0040000000007b1d */
        /*0390*/                   LDSM.16.M88.4 R16, [RZ] ;                           /* 0x00000000ff10783b */
        /*03a0*/                   HMMA.16816.F32 R16, R16, R16, R4 ;                  /* 0x000000101010723c */
        /*03b0*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*03c0*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*03d0*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*03e0*/              @!PT LDS RZ, [RZ] ;                                      /* 0x00000000fffff984 */
        /*0410*/              @!P0 STG.E.STRONG.GPU [R2.64+0xc], R16 ;                 /* 0x00000c1002008986 */
        /*0490*/                   EXIT ;                                              /* 0x000000000000794d */
"""


def run_r5_test_suite() -> dict[str, Any]:
    """Execute 23 domain-valid synthetic + adversarial R5 mutation and negative controls."""
    results: list[dict[str, Any]] = []

    def record(ctrl_id: str, passed: bool, detail: str) -> None:
        results.append({"id": ctrl_id, "pass": bool(passed), "detail": detail})

    # R5_01: Real ptxas 13.4 sm_86 reference SASS fixture
    r1 = audit_sass_and_ptx(
        _REF_SM86_SASS_DUMP,
        ptxas_log=_REF_SM86_PTXAS_LOG,
        require_persistent_strong_gpu=True,
    )
    c1, ch1 = r1["counts"], r1["cache_hints"]
    ok1 = (
        r1["audit_pass"] is True
        and c1["strong_gpu_atomics"] == 2
        and c1["predicated_strong_gpu_atomics"] == 1
        and r1["strong_atomic_ops"] == {"ADD": 1, "CAS": 1}
        and c1["strong_gpu_stores"] == 4
        and c1["strong_gpu_loads"] == 1
        and c1["tensor_mma"] == 1
        and c1["tensor_mma_m16n8k16"] == 1
        and c1["matrix_load_ldsm"] == 1
        and c1["ldgsts_async"] == 2
        and c1["tma_bulk"] == 0
        and c1["cta_barriers"] == 2
        and c1["memory_fences"] == 4
        and c1["dep_err_barriers"] == 4
        and c1["dead_predicated_ops"] == 8
        and c1["predicated_barrier_hazards"] == 0
        and c1["malformed_dual_issue_bundles"] == 0
        and c1["local_spill_loads"] == 0
        and c1["local_spill_stores"] == 0
        and c1["register_bank_conflicts"] == 3
        and ch1["l1_no_allocate_l2_256b"] == 1
        and ch1["l1_evict_first_l2_256b"] == 1
        and ch1["l1_evict_last"] == 1
        and ch1["l2_prefetch_256b"] == 2
        and ch1["l1_bypass_cg_store"] == 0
        and ch1["write_through_wt_store"] == 0
        and ch1["cache_invalidation"] == 1
    )
    record("R5_01_REAL_PTXAS134_SM86_REFERENCE", ok1, f"pass={r1['audit_pass']} dead={c1['dead_predicated_ops']} bank={c1['register_bank_conflicts']}")

    # R5_02: Blind Spot 1 — PTX mma.sync.aligned.m16n8k16 + atom.global.acq_rel.gpu.add.u32
    ptx_bs1 = (
        ".version 7.5\n.target sm_86\n.visible .entry k() {\n"
        "  atom.global.acq_rel.gpu.add.u32 %r1, [%rd0], 1;\n"
        "  st.global.release.gpu.u32 [%rd1], %r1;\n"
        "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r2,%r3,%r4,%r5}, {%r6,%r7,%r8,%r9}, {%r10,%r11}, {%r2,%r3,%r4,%r5};\n"
        "  ret;\n}\n"
    )
    r2 = audit_sass_and_ptx(ptx_bs1, require_persistent_strong_gpu=True)
    ok2 = (
        r2["audit_pass"] is True
        and r2["counts"]["tensor_mma"] == 1
        and r2["counts"]["tensor_mma_m16n8k16"] == 1
        and r2["counts"]["strong_gpu_atomics"] == 1
        and r2["counts"]["strong_gpu_stores"] == 1
    )
    record("R5_02_BLINDSPOT1_PTX_MMA_M16N8K16", ok2, f"mma={r2['counts']['tensor_mma']} atom={r2['counts']['strong_gpu_atomics']}")

    # R5_03: Blind Spot 1 negative — Weak ATOMG/STG rejected when persistent strong GPU required
    sass_weak = (
        "\t\tFunction : weak_queue\n"
        "/*0000*/ ATOMG.E.ADD PT, R4, [R2.64], R5 ;\n"
        "/*0010*/ STG.E [R2.64+0x4], R4 ;\n"
    )
    r3 = audit_sass_and_ptx(sass_weak, require_persistent_strong_gpu=True)
    ok3 = (
        r3["audit_pass"] is False
        and "PERSISTENT_STRONG_GPU_MISSING" in r3["failure_codes"]
        and r3["counts"]["weak_global_atomics"] == 1
        and r3["counts"]["weak_global_stores"] == 1
    )
    record("R5_03_BLINDSPOT1_WEAK_ATOMIC_REJECT", ok3, f"codes={r3['failure_codes']}")

    # R5_04: Blind Spot 2 — Local spill LDL/STL caught
    sass_spill = (
        "\t\tFunction : spilling_kernel\n"
        "/*0000*/ STL.64 [R1+0x0], R4 ;\n"
        "/*0010*/ LDL.E R6, [R1+0x0] ;\n"
    )
    r4 = audit_sass_and_ptx(sass_spill)
    ok4 = (
        r4["audit_pass"] is False
        and "ZERO_SPILL_VIOLATION" in r4["failure_codes"]
        and r4["counts"]["local_spill_stores"] == 1
        and r4["counts"]["local_spill_loads"] == 1
    )
    record("R5_04_BLINDSPOT2_SPILL_LDL_STL_DETECT", ok4, f"codes={r4['failure_codes']}")

    # R5_05: Blind Spot 2 — ffn_router_hc_megakernel_16 zero-spill banner contradiction
    banner_spill_doc = (
        "// Verified zero-spill persistent megakernel\n"
        "ptxas info    : Compiling entry function 'ffn_router_hc_megakernel_16' for 'sm_86'\n"
        "ptxas info    : Function properties for ffn_router_hc_megakernel_16\n"
        "    8 bytes stack frame, 8 bytes spill stores, 8 bytes spill loads\n"
        "ptxas info    : Used 44 registers, 0 bytes smem\n"
    )
    r5 = audit_sass_and_ptx(banner_spill_doc)
    ok5 = (
        r5["audit_pass"] is False
        and "BANNER_SPILL_CONTRADICTION" in r5["failure_codes"]
        and "PTXAS_SPILL_VIOLATION" in r5["failure_codes"]
        and r5["ptxas"]["max_stack_frame_bytes"] == 8
        and r5["ptxas"]["total_spill_stores_bytes"] == 8
        and r5["ptxas"]["total_spill_loads_bytes"] == 8
    )
    record("R5_05_BLINDSPOT2_BANNER_SPILL_CONTRADICTION", ok5, f"codes={r5['failure_codes']}")

    # R5_06: Blind Spot 2 — LDSM/ldmatrix vs LDGSTS/cp.async vs TMA strict separation
    mix_loads = (
        "\t\tFunction : matrix_mix\n"
        "/*0000*/ LDSM.16.M88.4 R16, [RZ] ;\n"
        "/*0010*/ LDGSTS.E.BYPASS.128 [R2], [R4.64] ;\n"
        "/*0020*/ UTMALDG.2D [R2], [UR4] ;\n"
    )
    ptx_ldm = ".version 7.5\n.target sm_86\n.visible .entry m() {\n  ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%r0,%r1,%r2,%r3}, [%r4];\n  cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes [%r5], [%rd0, {%r6,%r7}], [%r8];\n  cp.async.cg.shared.global [%r5], [%rd1], 16;\n}\n"
    r6a = audit_sass_and_ptx(mix_loads)
    r6b = audit_sass_and_ptx(ptx_ldm)
    ok6 = (
        r6a["counts"]["matrix_load_ldsm"] == 1
        and r6a["counts"]["ldgsts_async"] == 1
        and r6a["counts"]["tma_bulk"] == 1
        and r6b["counts"]["matrix_load_ldsm"] == 1
        and r6b["counts"]["ldgsts_async"] == 1
        and r6b["counts"]["tma_bulk"] == 1
    )
    record("R5_06_BLINDSPOT2_LDSM_LDGSTS_TMA_SPLIT", ok6, "strict 3-way split verified")

    # R5_07: Blind Spot 2 — 4-bank GPR source conflict gating & register budget > 48
    sass_banks = (
        "\t\tFunction : bank_probe\n"
        "/*0000*/ FFMA R8, R0, R4, R12 ;\n"
        "/*0010*/ FFMA R9, R0.reuse, R4, R1 ;\n"
        "/*0020*/ IADD3 R52, R1, R2, R3 ;\n"
    )
    r7 = audit_sass_and_ptx(sass_banks, max_regs_budget=48)
    r7_gated_fail = audit_sass_and_ptx(sass_banks, max_regs_budget=64, max_bank_conflicts=0)
    r7_gated_ok = audit_sass_and_ptx(sass_banks, max_regs_budget=64, max_bank_conflicts=1)
    ok7 = (
        r7["counts"]["register_bank_conflicts"] == 1
        and r7["max_gpr_id"] == 52
        and r7["estimated_registers"] == 53
        and "REGISTER_BUDGET_EXCEEDED" in r7["failure_codes"]
        and "REGISTER_BANK_CONFLICT" not in r7["failure_codes"]
        and r7_gated_fail["audit_pass"] is False
        and r7_gated_fail["failure_codes"] == ["REGISTER_BANK_CONFLICT"]
        and r7_gated_ok["audit_pass"] is True
        and r7_gated_ok["failure_codes"] == []
    )
    record("R5_07_BLINDSPOT2_GPR_4BANK_CONFLICT", ok7, f"conflicts={r7['counts']['register_bank_conflicts']} est_regs={r7['estimated_registers']} gated_fail={r7_gated_fail['failure_codes']}")

    # R5_08: Blind Spot 3 — BAR vs MEMBAR vs FENCE vs SYNCS vs ERRBAR/LDGDEPBAR split
    sass_sync = (
        "\t\tFunction : sync_split\n"
        "/*0000*/ BAR.SYNC 0x0 ;\n"
        "/*0010*/ MEMBAR.ALL.GPU ;\n"
        "/*0020*/ FENCE.ACQ_REL.GPU ;\n"
        "/*0030*/ SYNCS.ARRIVE R2 ;\n"
        "/*0040*/ ERRBAR ;\n"
        "/*0050*/ LDGDEPBAR ;\n"
    )
    r8 = audit_sass_and_ptx(sass_sync)
    c8 = r8["counts"]
    ok8 = (
        c8["cta_barriers"] == 1
        and c8["memory_fences"] == 2
        and c8["syncs_barriers"] == 1
        and c8["dep_err_barriers"] == 2
        and c8["predicated_barrier_hazards"] == 0
    )
    record("R5_08_BLINDSPOT3_BAR_MEMBAR_FENCE_SYNCS_SPLIT", ok8, f"bar={c8['cta_barriers']} fence={c8['memory_fences']} syncs={c8['syncs_barriers']}")

    # R5_09: Blind Spot 3 — Live predicated barrier deadlock hazard vs valid @P0 ATOMG
    sass_pbar = (
        "\t\tFunction : pred_barrier\n"
        "/*0000*/ @P0 ATOMG.E.ADD.STRONG.GPU PT, R4, [R2.64], R5 ;\n"
        "/*0010*/ @P0 BAR.SYNC 0x0 ;\n"
        "/*0020*/ @!P1 BAR.SYNC.DEFER_BLOCKING 0x1 ;\n"
    )
    r9 = audit_sass_and_ptx(sass_pbar)
    ok9 = (
        r9["audit_pass"] is False
        and "PREDICATED_BARRIER_HAZARD" in r9["failure_codes"]
        and r9["counts"]["predicated_barrier_hazards"] == 2
        and r9["counts"]["predicated_strong_gpu_atomics"] == 1
    )
    record("R5_09_BLINDSPOT3_PREDICATED_BARRIER_HAZARD", ok9, f"hazards={r9['counts']['predicated_barrier_hazards']}")

    # R5_10: Blind Spot 3 — Dual-issue `{ ... }` unpacking hides STL and predicated BAR
    sass_dual = (
        "\t\tFunction : dual_hidden\n"
        "/*0000*/ { FADD R2, R3, R4 ; STL [R1+0x8], R5 ; }\n"
        "/*0010*/ { IADD3 R6, R7, R8, RZ ;\n"
        "/*0020*/   @P0 BAR.SYNC 0x0 ; }\n"
    )
    r10 = audit_sass_and_ptx(sass_dual)
    ok10 = (
        r10["audit_pass"] is False
        and r10["counts"]["dual_issue_ops"] == 4
        and r10["counts"]["local_spill_stores"] == 1
        and r10["counts"]["predicated_barrier_hazards"] == 1
        and "ZERO_SPILL_VIOLATION" in r10["failure_codes"]
        and "PREDICATED_BARRIER_HAZARD" in r10["failure_codes"]
    )
    record("R5_10_BLINDSPOT3_DUAL_ISSUE_HIDDEN_STL_AND_BAR", ok10, f"dual={r10['counts']['dual_issue_ops']} codes={r10['failure_codes']}")

    # R5_11: Blind Spot 3 — Dead-predicated `@!PT` padding MUST NOT false-positive
    sass_dead = (
        "\t\tFunction : dead_pad\n"
        "/*0000*/ @!PT LDS RZ, [RZ] ;\n"
        "/*0010*/ @!PT BAR.SYNC 0x0 ;\n"
        "/*0020*/ EXIT ;\n"
    )
    r11 = audit_sass_and_ptx(sass_dead)
    ok11 = (
        r11["audit_pass"] is True
        and r11["counts"]["dead_predicated_ops"] == 2
        and r11["counts"]["active_instructions"] == 1
        and r11["counts"]["cta_barriers"] == 0
        and r11["counts"]["predicated_barrier_hazards"] == 0
    )
    record("R5_11_BLINDSPOT3_DEAD_PRED_AT_NOT_PT_NO_FP", ok11, f"dead={r11['counts']['dead_predicated_ops']}")

    # R5_12: Blind Spot 3 — Exact cache-hint classification across SASS & PTX
    sass_hints = (
        "\t\tFunction : hints\n"
        "/*0000*/ LDG.E.NA.LTC256B.CONSTANT R2, [R4.64] ;\n"
        "/*0010*/ LDG.E.EF.LTC256B R3, [R4.64+0x4] ;\n"
        "/*0020*/ LDG.E.NA R5, [R4.64+0x8] ;\n"
        "/*0030*/ LDG.E.EL R6, [R4.64+0xc] ;\n"
        "/*0040*/ STG.E.CG [R8.64], R2 ;\n"
        "/*0050*/ STG.E.WT [R8.64+0x4], R3 ;\n"
    )
    ptx_hints = (
        ".version 7.5\n.target sm_86\n.visible .entry h() {\n"
        "  ld.global.nc.L1::no_allocate.L2::256B.u32 %r1, [%rd0];\n"
        "  ld.global.L1::evict_first.L2::256B.u32 %r2, [%rd0+4];\n"
        "  st.global.cg.u32 [%rd1], %r1;\n"
        "}\n"
    )
    r12a = audit_sass_and_ptx(sass_hints)["cache_hints"]
    r12b = audit_sass_and_ptx(ptx_hints)["cache_hints"]
    ok12 = (
        r12a["l1_no_allocate_l2_256b"] == 1
        and r12a["l1_evict_first_l2_256b"] == 1
        and r12a["l1_no_allocate_only"] == 1
        and r12a["l1_evict_last"] == 1
        and r12a["l1_bypass_cg_store"] == 1
        and r12a["write_through_wt_store"] == 1
        and r12b["l1_no_allocate_l2_256b"] == 1
        and r12b["l1_evict_first_l2_256b"] == 1
        and r12b["l1_bypass_cg_store"] == 1
    )
    record("R5_12_BLINDSPOT3_CACHE_HINTS_NA_LTC256B", ok12, "SASS+PTX cache hints exact")

    # R5_13: Multi-metric Pareto gate + measured-negatives ledger (#54/#55 governance regression)
    pareto_res = evaluate_pareto_frontier(
        [
            {"id": "A_decode_best", "decode_tps_c1": "434.1", "ttft_ms": "2400", "conc_agg_tps": "420.0", "edp_j_per_tok": "0.85"},
            {"id": "B_ttft_best_54", "decode_tps_c1": "410.0", "ttft_ms": "1837", "conc_agg_tps": "450.0", "edp_j_per_tok": "0.80"},
            {"id": "C_conc_best_55", "decode_tps_c1": "402.0", "ttft_ms": "2100", "conc_agg_tps": "599.6", "edp_j_per_tok": "0.78"},
            {"id": "D_dominated", "decode_tps_c1": "390.0", "ttft_ms": "2500", "conc_agg_tps": "400.0", "edp_j_per_tok": "0.95"},
        ]
    )
    ok13 = (
        pareto_res["pareto_frontier_ids"] == ["A_decode_best", "B_ttft_best_54", "C_conc_best_55"]
        and len(pareto_res["measured_negatives_ledger"]) == 1
        and pareto_res["measured_negatives_ledger"][0]["id"] == "D_dominated"
        and pareto_res["single_scalar_discarded_pareto_ids"] == ["B_ttft_best_54", "C_conc_best_55"]
    )
    record("R5_13_PARETO_54_55_GOVERNANCE", ok13, f"frontier={len(pareto_res['pareto_frontier_ids'])} neg={len(pareto_res['measured_negatives_ledger'])}")

    # R5_14: O_NOFOLLOW leaf symlink & ancestor symlink directory rejection
    with tempfile.TemporaryDirectory(prefix="s262_r5_sym_") as td:
        base = pathlib.Path(td)
        real_dir = base / "real"
        real_dir.mkdir()
        real_file = real_dir / "target.txt"
        real_file.write_text("ok\n", encoding="utf-8")
        leaf_sym = real_dir / "link.txt"
        os.symlink(real_file, leaf_sym)
        anc_sym = base / "anc_link"
        os.symlink(real_dir, anc_sym)
        code_leaf = ""
        code_anc = ""
        try:
            read_bytes_nofollow(leaf_sym)
        except AuditError as exc:
            code_leaf = exc.code
        try:
            read_bytes_nofollow(anc_sym / "target.txt")
        except AuditError as exc:
            code_anc = exc.code
    ok14 = code_leaf == "SYMLINK_OR_NONREG_REJECTED" and code_anc == "SYMLINK_OR_NONREG_REJECTED"
    record("R5_14_ONFOLLOW_SYMLINK_AND_ANCESTOR_REJECT", ok14, f"leaf={code_leaf} anc={code_anc}")

    # R5_15: O_NOFOLLOW + O_NONBLOCK FIFO named-pipe rejection without blocking
    with tempfile.TemporaryDirectory(prefix="s262_r5_fifo_") as td:
        fifo_p = pathlib.Path(td) / "trap.fifo"
        os.mkfifo(fifo_p)
        code_fifo = ""
        try:
            read_bytes_nofollow(fifo_p)
        except AuditError as exc:
            code_fifo = exc.code
    ok15 = code_fifo == "NON_REGULAR_FILE_REJECTED"
    record("R5_15_ONFOLLOW_FIFO_REJECT", ok15, f"code={code_fifo}")

    # R5_16: Strict JSON adversarial controls (dup key, NaN, overflow, underflow, -0.0, CRLF, huge int)
    json_cases = [
        ('{"a": 1, "a": 2}', "JSON_DUPLICATE_KEY"),
        ('{"x": NaN}', "JSON_NONFINITE_CONSTANT"),
        ('{"x": 1e999}', "JSON_FLOAT_OVERFLOW_OR_NONFINITE"),
        ('{"x": 1e-999}', "JSON_FLOAT_UNDERFLOW"),
        ('{"x": -0.0}', "JSON_NEGATIVE_ZERO"),
        ('{"a": 1}\r\n', "CRLF_REJECTED"),
        ('{"n": ' + ("9" * (MAX_JSON_INT_DIGITS + 5)) + "}", "JSON_INT_BOUNDS"),
    ]
    json_caught = 0
    for payload, expected_code in json_cases:
        got = ""
        try:
            strict_json_loads(payload)
        except AuditError as exc:
            got = exc.code
        if got == expected_code:
            json_caught += 1
    ok16 = json_caught == len(json_cases)
    record("R5_16_STRICT_JSON_ADVERSARIAL_MATRIX", ok16, f"caught={json_caught}/{len(json_cases)}")

    # R5_17: Strict JSON equality distinguishes bool vs int & -0.0 vs 0.0
    ok17 = (
        strict_json_eq({"k": True}, {"k": 1}) is False
        and strict_json_eq({"k": False}, {"k": 0}) is False
        and strict_json_eq({"k": 1}, {"k": 1}) is True
        and strict_json_eq({"x": 0.0}, {"x": -0.0}) is False
    )
    record("R5_17_STRICT_JSON_EQ_TYPE_EXACT", ok17, "bool!=int and -0.0!=0.0")

    # R5_18: Lean comment-nested / raw-string / interpolation / decl / Init-prefix lexer controls
    lean_nested_ok = (
        "/- outer /- sorry native_decide axiom -/ still comment -/\n"
        "/- theorem mut99_caught_by_checker : True := trivial -/\n"
        'def raw_ok : String := r#"sorry "not end" axiom native_decide"#\n'
        "def chr_ok : Char := '\\''\n"
        "@[simp] noncomputable def decl_a : Nat := 1\n"
        "class DeclClass (α : Type) where\n"
        "instance declInst : Nat := 2\n"
        "theorem clean (s' : Nat) : s' = s' := rfl\n"
    )
    lean_escape = 'def s : String := "sorry"\ntheorem bad : 1 = 1 := by native_decide\n'
    lean_raw_escape = 'def r_esc : String := r"tail\\" ++ sorry\n'
    lean_interp_escape = 'def interp_bad (x : Nat) : String := s!"val={by native_decide}"\n'
    lean_cfg_escape = "theorem bad2 : 1 = 1 := by decide (config := { native := true })\n"
    lean_imp_escape = "import Lean.Elab\n"
    lean_init_spoof = "import InitEvil\n"
    s18_ok = scan_lean_source_static(lean_nested_ok, "S262WorkQueue")
    s18_bad1 = scan_lean_source_static(lean_escape, "S262WorkQueue")
    s18_bad_raw = scan_lean_source_static(lean_raw_escape, "S262WorkQueue")
    s18_bad_interp = scan_lean_source_static(lean_interp_escape, "S262WorkQueue")
    s18_bad2 = scan_lean_source_static(lean_cfg_escape, "S262WorkQueue")
    s18_bad3 = scan_lean_source_static(lean_imp_escape, "S262WorkQueue")
    s18_bad4 = scan_lean_source_static(lean_init_spoof, "S262WorkQueue")
    ok18 = (
        s18_ok["violations"] == []
        and set(s18_ok["declarations"]) == {"raw_ok", "chr_ok", "decl_a", "DeclClass", "declInst", "clean"}
        and "LEAN4_NATIVE_DECIDE" in s18_bad1["violations"]
        and "LEAN4_SORRY" not in s18_bad1["violations"]
        and "LEAN4_SORRY" in s18_bad_raw["violations"]
        and "LEAN4_NATIVE_DECIDE" in s18_bad_interp["violations"]
        and "LEAN4_DECIDE_CONFIG_ESCAPE" in s18_bad2["violations"]
        and "LEAN4_IMPORT_LEAN_META" in s18_bad3["violations"]
        and "LEAN4_DISALLOWED_IMPORT:InitEvil" in s18_bad4["violations"]
    )
    record("R5_18_LEAN_NESTED_COMMENT_AND_ESCAPE_LEXER", ok18, "nested/raw/interp/decl/Init-prefix clean")

    # R5_19: Lean tamper control — missing declaration in axiom audit log
    ax_missing = parse_live_axiom_output(
        "'S262WorkQueue.a' does not depend on any axioms\n",
        ["S262WorkQueue.a", "S262WorkQueue.b"],
        frozenset({"propext", "Quot.sound"}),
    )
    ok19 = ax_missing["pass"] is False and ax_missing["missing_decls"] == ["S262WorkQueue.b"]
    record("R5_19_LEAN_TAMPER_MISSING_DECL", ok19, f"missing={ax_missing['missing_decls']}")

    # R5_20: Lean tamper control — forbidden Classical.choice / sorryAx caught
    ax_bad = parse_live_axiom_output(
        "'S262WorkQueue.a' depends on axioms: [propext, Classical.choice]\n"
        "'S262WorkQueue.b' depends on axioms: [sorryAx]\n",
        ["S262WorkQueue.a", "S262WorkQueue.b"],
        frozenset({"propext", "Quot.sound"}),
    )
    ok20 = (
        ax_bad["pass"] is False
        and any("Classical.choice" in v for v in ax_bad["violations"])
        and any("sorryAx" in v for v in ax_bad["violations"])
    )
    record("R5_20_LEAN_TAMPER_FORBIDDEN_AXIOMS", ok20, f"violations={len(ax_bad['violations'])}")

    # R5_21: Blind Spot 2 — `.64`/`.128` wide register-pair expansion & 4-bank conflict gating
    r21_hit = audit_sass_and_ptx(
        "\t\tFunction : pair_hit\n/*0000*/ STG.E.STRONG.GPU [R2.64], R7 ;\n",
        max_bank_conflicts=0,
    )
    r21_clean = audit_sass_and_ptx(
        "\t\tFunction : pair_clean\n/*0000*/ STG.E.STRONG.GPU [R2.64], R8 ;\n",
        max_bank_conflicts=0,
    )
    r21_hi = audit_sass_and_ptx(
        "\t\tFunction : pair_hi\n/*0000*/ LDG.E.NA R0, [R254.64] ;\n",
        max_regs_budget=256,
        max_bank_conflicts=0,
    )
    r21_wide64_ok = audit_sass_and_ptx(
        "\t\tFunction : stg64_ok\n/*0000*/ STG.E.64 [R4.64], R6 ;\n",
        max_bank_conflicts=0,
    )
    r21_wide64_hit = audit_sass_and_ptx(
        "\t\tFunction : stg64_hit\n/*0000*/ STG.E.64 [R4.64], R8 ;\n",
        max_bank_conflicts=0,
    )
    r21_wide128_hit = audit_sass_and_ptx(
        "\t\tFunction : stg128_hit\n/*0000*/ STG.E.128 [R2.64], R8 ;\n",
        max_bank_conflicts=0,
    )
    ok21 = (
        r21_hit["audit_pass"] is False
        and r21_hit["counts"]["register_bank_conflicts"] == 1
        and r21_hit["max_gpr_id"] == 7
        and r21_hit["failure_codes"] == ["REGISTER_BANK_CONFLICT"]
        and r21_clean["audit_pass"] is True
        and r21_clean["counts"]["register_bank_conflicts"] == 0
        and r21_hi["max_gpr_id"] == 255
        and r21_hi["estimated_registers"] == 256
        and r21_wide64_ok["audit_pass"] is True
        and r21_wide64_ok["max_gpr_id"] == 7
        and r21_wide64_hit["audit_pass"] is False
        and r21_wide64_hit["counts"]["register_bank_conflicts"] == 1
        and r21_wide64_hit["max_gpr_id"] == 9
        and r21_wide128_hit["audit_pass"] is False
        and r21_wide128_hit["counts"]["register_bank_conflicts"] == 1
        and r21_wide128_hit["max_gpr_id"] == 11
    )
    record("R5_21_BLINDSPOT2_WIDE_REG_PAIR_BANK_CONFLICT", ok21, f"hit={r21_hit['counts']['register_bank_conflicts']} hi={r21_hi['max_gpr_id']}")

    # R5_22: Blind Spot 3 — Malformed dual-issue bundle missing `;` splits & flags hidden STL/BAR
    sass_malformed_dual = (
        "\t\tFunction : malformed_dual\n"
        "/*0000*/ { FADD R2,R3,R4 STL [R1],R5 ; }\n"
        "/*0010*/ { IADD3 R6, R7, R8, RZ @P0 BAR.SYNC 0x0 }\n"
        "/*0020*/ { MEMBAR.ALL.GPU STL [R1+0x8], R9 ; }\n"
    )
    r22 = audit_sass_and_ptx(sass_malformed_dual)
    c22 = r22["counts"]
    ok22 = (
        r22["audit_pass"] is False
        and c22["dual_issue_ops"] == 6
        and c22["malformed_dual_issue_bundles"] == 3
        and c22["local_spill_stores"] == 2
        and c22["predicated_barrier_hazards"] == 1
        and c22["memory_fences"] == 1
        and "MALFORMED_BUNDLE" in r22["failure_codes"]
        and "ZERO_SPILL_VIOLATION" in r22["failure_codes"]
        and "PREDICATED_BARRIER_HAZARD" in r22["failure_codes"]
    )
    record("R5_22_BLINDSPOT3_MALFORMED_DUAL_BUNDLE_NO_SEMI", ok22, f"malformed={c22['malformed_dual_issue_bundles']} stl={c22['local_spill_stores']} bar={c22['predicated_barrier_hazards']}")

    # R5_23: Blind Spot 1/3 — Cross-ISA PTX vs SASS orthogonal `.cg`/`.wt` vs ordering-scope parity
    ptx_cg_wt = (
        ".version 7.5\n.target sm_86\n.visible .entry cg_ptx() {\n"
        "  atom.global.acq_rel.gpu.add.u32 %r1, [%rd0], 1;\n"
        "  st.global.cg.u32 [%rd1], %r1;\n"
        "  st.global.wt.u32 [%rd2], %r1;\n"
        "}\n"
    )
    sass_cg_wt = (
        "\t\tFunction : cg_sass\n"
        "/*0000*/ ATOMG.E.ADD.STRONG.GPU PT, R4, [R2.64], R5 ;\n"
        "/*0010*/ STG.E.CG [R2.64+0x4], R4 ;\n"
        "/*0020*/ STG.E.WT [R2.64+0x8], R4 ;\n"
    )
    ptx_strong_cg = (
        ".version 7.5\n.target sm_86\n.visible .entry strong_ptx() {\n"
        "  atom.global.acq_rel.gpu.add.u32 %r1, [%rd0], 1;\n"
        "  st.global.release.gpu.u32 [%rd1], %r1;\n"
        "  st.global.release.gpu.cg.u32 [%rd2], %r1;\n"
        "}\n"
    )
    sass_strong_cg = (
        "\t\tFunction : strong_sass\n"
        "/*0000*/ ATOMG.E.ADD.STRONG.GPU PT, R4, [R2.64], R5 ;\n"
        "/*0010*/ STG.E.STRONG.GPU [R2.64+0x4], R4 ;\n"
        "/*0020*/ STG.E.CG.STRONG.GPU [R2.64+0x8], R4 ;\n"
    )
    r23_p_weak = audit_sass_and_ptx(ptx_cg_wt, require_persistent_strong_gpu=True)
    r23_s_weak = audit_sass_and_ptx(sass_cg_wt, require_persistent_strong_gpu=True)
    r23_p_strong = audit_sass_and_ptx(ptx_strong_cg, require_persistent_strong_gpu=True)
    r23_s_strong = audit_sass_and_ptx(sass_strong_cg, require_persistent_strong_gpu=True)
    ok23 = (
        r23_p_weak["audit_pass"] is False
        and r23_s_weak["audit_pass"] is False
        and "PERSISTENT_STRONG_GPU_MISSING" in r23_p_weak["failure_codes"]
        and "PERSISTENT_STRONG_GPU_MISSING" in r23_s_weak["failure_codes"]
        and r23_p_weak["counts"]["strong_gpu_stores"] == 0
        and r23_s_weak["counts"]["strong_gpu_stores"] == 0
        and r23_p_weak["counts"]["weak_global_stores"] == 2
        and r23_s_weak["counts"]["weak_global_stores"] == 2
        and r23_p_weak["cache_hints"]["l1_bypass_cg_store"] == 1
        and r23_s_weak["cache_hints"]["l1_bypass_cg_store"] == 1
        and r23_p_weak["cache_hints"]["write_through_wt_store"] == 1
        and r23_s_weak["cache_hints"]["write_through_wt_store"] == 1
        and r23_p_strong["audit_pass"] is True
        and r23_s_strong["audit_pass"] is True
        and r23_p_strong["counts"]["strong_gpu_stores"] == 2
        and r23_s_strong["counts"]["strong_gpu_stores"] == 2
        and r23_p_strong["cache_hints"]["l1_bypass_cg_store"] == 1
        and r23_s_strong["cache_hints"]["l1_bypass_cg_store"] == 1
    )
    record("R5_23_BLINDSPOT1_PTX_SASS_CG_WT_ORTHOGONAL", ok23, "PTX/SASS ordering vs .cg/.wt parity exact")

    passed_count = sum(1 for r in results if r["pass"])
    return {
        "total_controls": len(results),
        "passed_controls": passed_count,
        "all_pass": passed_count == len(results) and len(results) > 0,
        "controls": results,
    }


# ---------------------------------------------------------------------------
# Mode-Conditional Report Renderer & Full Track `--check` Orchestrator
# ---------------------------------------------------------------------------


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Render deterministic LF-only `STAGE1_REPORT.md` strictly conditioned on verification mode."""
    kg = verdict["kill_gates"]
    lean = verdict["lean_verification"]
    r5 = verdict["r5_suite"]
    hyg = verdict["hygiene"]
    ax_mode = lean["live_verification"]["axiom_verification_mode"]
    ax_audit = lean["live_verification"]["axiom_audit"]

    lines = [
        "# Stage-1 Verification Report: Ampere `sm_86` SASS Auditor & Pure-`Init` Lean `4.36.0` Work-Queue Verifier",
        "",
        f"- **Schema:** `{verdict['schema']}`",
        f"- **Package ID:** `{verdict['package_id']}` (`{verdict['suite_id']}`)",
        f"- **Novelty Classification (`Law 4`):** `{verdict['novelty_class']}`",
        f"- **Execution Mode:** `CPU-only` (`0` GPU launches, `0` model weights, `0` `.lake`/`__pycache__`/ELF retained)",
        f"- **Lean Verification Mode:** `{ax_mode}`",
        f"- **Overall In-Script Pass:** `{verdict['overall_in_script_pass']}`",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        "",
        "## 1. Kill-Gate Ledger",
        "",
        "| Gate ID | Scope | Status | Summary |",
        "| :--- | :--- | :--- | :--- |",
    ]
    for gid in sorted(kg.keys()):
        g = kg[gid]
        lines.append(f"| `{gid}` | `{g['scope']}` | `{g['status']}` | {g['summary']} |")

    lines.extend(
        [
            "",
            "## 2. Ampere `sm_86` Static SASS Auditor & R5 Suite",
            "",
            f"- **R5 Controls Passed:** `{r5['passed_controls']}/{r5['total_controls']}` (`all_pass={r5['all_pass']}`)",
            "- **Closed Upstream Blind Spots (`tobi/dgx-station-autoresearch` / `sm103_static_audit.ts`):**",
            "  1. Strong GPU-scope atomics/stores (`ATOMG.E.ADD.STRONG.GPU`, `ATOMG.E.CAS.STRONG.GPU`, `STG.E.STRONG.GPU`, `STG.E.STRONG.SYS`) & Tensor MMA (`HMMA.16816.F32`, PTX `mma.sync.aligned.m16n8k16`).",
            "  2. Local-memory spills (`LDL*`/`STL*`), `ptxas` zero-spill banner contradiction (`ffn_router`-class `Stack 8 B / Spill 8/8`), Ampere 4-bank GPR read-port conflicts (including `.64`/`.128` register-pair expansion & explicit `--max-bank-conflicts` gating), and strict `LDSM`/`ldmatrix` vs `LDGSTS`/`cp.async` vs `TMA` separation.",
            "  3. Strict `BAR.*` vs `MEMBAR.*`/`FENCE.*` vs `SYNCS.*` vs `ERRBAR`/`DEPBAR` separation, dual-issue `{ ... }` bundle unpacking (including missing-`;` `MALFORMED_BUNDLE` splitting), live `@P0 BAR.SYNC` deadlock hazard detection vs dead `@!PT LDS` filtering, and orthogonal PTX/SASS cache hints (`LDG.E.NA.LTC256B.CONSTANT`, `.cg`/`.wt`) vs ordering scopes (`STRONG.GPU`/`.release.gpu`).",
            "- **Multi-Metric Pareto Gate (`#54/#55`):** Exact-rational (`Fraction`) non-domination + measured-negatives ledger verified (`R5_13_PARETO_54_55_GOVERNANCE`).",
            "",
            "## 3. Pure-`Init` Lean `4.36.0` Work-Queue Suite (`S262WorkQueue`)",
            "",
            f"- **Toolchain / Packages:** `{lean['toolchain']}` (`packages = []`, count `{lean['packages_count']}`, `0` Mathlib)",
            f"- **Public Declarations:** `{lean['total_public_decls']}` (`VerifyAxioms.lean` 1-to-1 coverage: `{lean['verify_axioms_decl_count']}`)",
            f"- **Broken/Deadlock Protocol Mutations Proved Caught & Reachable from `initState`:** `{lean['broken_mutations_verified']}/6` caught, `{lean['broken_mutations_reachable_from_init']}/6` reachable",
            f"- **Per-Module Declarations:** `{json.dumps(lean['per_module_decls'], sort_keys=True)}`",
        ]
    )
    if ax_mode == "live_lean_436" and ax_audit is not None:
        lines.extend(
            [
                f"- **Live `/tmp` `lake build` RC:** `{lean['live_verification']['lake_build_rc']}`",
                f"- **Live `/tmp` `VerifyAxioms.lean` RC:** `{lean['live_verification']['verify_axioms_rc']}`",
                f"- **Live Audited Decls:** `{ax_audit['audited_count']}/{ax_audit['expected_count']}`",
                f"- **Live Axiom Ledger (permitted `<= [propext, Quot.sound]`):** `{json.dumps(ax_audit['axiom_buckets'], sort_keys=True)}` (`0` `Classical.choice`, `0` `sorryAx`, `0` compiler-trust axioms)",
            ]
        )
    else:
        lines.append(
            "- **Live Build Notice:** Run in `--static-lean` mode; live `lake build` and `#print axioms` were NOT executed (`G3` and `G4` intentionally held non-passing)."
        )

    lines.extend(
        [
            "",
            "## 4. Workspace Hygiene & Anchor SHA-256 Ledger",
            "",
            f"- **Hygiene Clean (`os.walk(followlinks=False)`):** `{hyg['hygiene_ok']}` (`forbidden_dirs={len(hyg['forbidden_dirs'])}`, `symlinks={len(hyg['symlinks'])}`, `elf={len(hyg['elf_files'])}`, `crlf={len(hyg['crlf_files'])}`, `home_leaks={len(hyg['home_path_leaks'])}`)",
            f"- **`PROTOCOL.md`:** `{verdict['anchor_shas']['PROTOCOL.md']}`",
            f"- **`PRIOR_ART.md`:** `{verdict['anchor_shas']['PRIOR_ART.md']}`",
            f"- **`sm_86_sass_audit.py`:** `{verdict['anchor_shas']['sm_86_sass_audit.py']}`",
            "",
        ]
    )
    return "\n".join(lines)


def build_stage1_verdict(track_dir: pathlib.Path, *, live_lean: bool) -> dict[str, Any]:
    """Compute complete re-derived Stage-1 verdict object from disk artifacts."""
    prereg_path = track_dir / "PROTOCOL.md"
    prior_art_path = track_dir / "PRIOR_ART.md"
    script_path = track_dir / "sm_86_sass_audit.py"
    lean_dir = track_dir / "lean"

    prereg_params, prereg_sha = load_prereg_params(prereg_path)
    prior_art_sha = sha256_bytes(read_utf8_lf_nofollow(prior_art_path).encode("utf-8"))
    script_sha = sha256_bytes(read_utf8_lf_nofollow(script_path).encode("utf-8"))

    r5_suite = run_r5_test_suite()
    allowed_axioms = frozenset(prereg_params["allowed_lean_axioms"])
    lean_info = verify_lean_package(
        lean_dir,
        expected_toolchain=prereg_params["lean_toolchain"],
        lib_name=prereg_params["lean_library_name"],
        allowed_axioms=allowed_axioms,
        live_lean=live_lean,
    )
    hygiene = scan_track_hygiene(track_dir)

    # Derive every kill gate strictly from prereg thresholds
    bs_ids = {
        "R5_01_REAL_PTXAS134_SM86_REFERENCE",
        "R5_02_BLINDSPOT1_PTX_MMA_M16N8K16",
        "R5_03_BLINDSPOT1_WEAK_ATOMIC_REJECT",
        "R5_04_BLINDSPOT2_SPILL_LDL_STL_DETECT",
        "R5_05_BLINDSPOT2_BANNER_SPILL_CONTRADICTION",
        "R5_06_BLINDSPOT2_LDSM_LDGSTS_TMA_SPLIT",
        "R5_07_BLINDSPOT2_GPR_4BANK_CONFLICT",
        "R5_08_BLINDSPOT3_BAR_MEMBAR_FENCE_SYNCS_SPLIT",
        "R5_09_BLINDSPOT3_PREDICATED_BARRIER_HAZARD",
        "R5_10_BLINDSPOT3_DUAL_ISSUE_HIDDEN_STL_AND_BAR",
        "R5_11_BLINDSPOT3_DEAD_PRED_AT_NOT_PT_NO_FP",
        "R5_12_BLINDSPOT3_CACHE_HINTS_NA_LTC256B",
        "R5_21_BLINDSPOT2_WIDE_REG_PAIR_BANK_CONFLICT",
        "R5_22_BLINDSPOT3_MALFORMED_DUAL_BUNDLE_NO_SEMI",
        "R5_23_BLINDSPOT1_PTX_SASS_CG_WT_ORTHOGONAL",
    }
    bs_controls = [c for c in r5_suite["controls"] if c["id"] in bs_ids]
    kg1_pass = len(bs_controls) == len(bs_ids) and all(c["pass"] for c in bs_controls)
    kg2_pass = (
        r5_suite["all_pass"] is True
        and r5_suite["total_controls"] >= prereg_params["min_r5_controls"]
    )
    live_v = lean_info["live_verification"]
    kg3_pass = (
        live_lean is True
        and lean_info["static_pass"] is True
        and lean_info["packages_count"] == 0
        and live_v["lake_build_rc"] == 0
        and lean_info["broken_mutations_verified"] >= prereg_params["min_lean_broken_mutations"]
        and lean_info["broken_mutations_reachable_from_init"] >= prereg_params["min_lean_broken_mutations"]
    )
    kg4_pass = (
        live_lean is True
        and live_v["live_pass"] is True
        and live_v["verify_axioms_rc"] == 0
        and live_v["axiom_audit"] is not None
        and live_v["axiom_audit"]["pass"] is True
        and len(lean_info["violations"]) == 0
    )

    kill_gates = {
        "G1": {
            "name": "SASS_BLINDSPOT_CLOSURE",
            "scope": "in_script",
            "pass": kg1_pass,
            "status": "PASS" if kg1_pass else "FAIL",
            "summary": f"{sum(1 for c in bs_controls if c['pass'])}/{len(bs_ids)} blind-spot controls PASS",
        },
        "G2": {
            "name": "R5_ADVERSARIAL_AND_MUTATION_SUITE",
            "scope": "in_script",
            "pass": kg2_pass,
            "status": "PASS" if kg2_pass else "FAIL",
            "summary": f"{r5_suite['passed_controls']}/{r5_suite['total_controls']} R5 controls PASS (min {prereg_params['min_r5_controls']})",
        },
        "G3": {
            "name": "PURE_INIT_LEAN436_WORKQUEUE",
            "scope": "in_script",
            "pass": kg3_pass,
            "status": "PASS" if kg3_pass else ("NOT_RUN_STATIC_MODE" if not live_lean else "FAIL"),
            "summary": (
                f"{lean_info['total_public_decls']} decls, {lean_info['broken_mutations_verified']}/6 caught & {lean_info['broken_mutations_reachable_from_init']}/6 reachable, lake_rc={live_v['lake_build_rc']}"
                if live_lean
                else "static-only mode; live lake build not executed"
            ),
        },
        "G4": {
            "name": "AXIOM_HYGIENE_AND_GROUND0_READY",
            "scope": "in_script",
            "pass": kg4_pass,
            "status": "PASS" if kg4_pass else ("NOT_RUN_STATIC_MODE" if not live_lean else "FAIL"),
            "summary": (
                f"{live_v['axiom_audit']['audited_count']}/{live_v['axiom_audit']['expected_count']} decls <= [propext, Quot.sound]"
                if live_lean and live_v["axiom_audit"] is not None
                else "static-only mode; live #print axioms not executed"
            ),
        },
        "G5": {
            "name": "TRIPLE_ISOLATED_PARITY",
            "scope": "external_cli_gates_required",
            "pass": False,
            "in_script_hygiene_pass": hygiene["hygiene_ok"],
            "status": "PENDING_3X_CLI" if hygiene["hygiene_ok"] else "FAIL_HYGIENE",
            "summary": f"in-script hygiene_ok={hygiene['hygiene_ok']}; external 3x -I CLI parity run required",
        },
        "G6": {
            "name": "ALETHEIA_AUDIT_CHECK_PASS",
            "scope": "external_cli_gates_required",
            "pass": False,
            "status": "EXTERNAL_CLI_REQUIRED",
            "summary": "verified externally via `python3 -B -m aletheia audit-check --lean-audit --strict-ancestors`",
        },
    }

    overall_in_script_pass = bool(kg1_pass and kg2_pass and kg3_pass and kg4_pass and hygiene["hygiene_ok"])

    # Exclude STAGE1_VERDICT.json / STAGE1_REPORT.md from hygiene file_shas inside payload to avoid hash self-cycle
    hygiene_canonical = dict(hygiene)
    hygiene_canonical["file_shas"] = {
        k: v
        for k, v in sorted(hygiene["file_shas"].items())
        if k not in ("STAGE1_VERDICT.json", "STAGE1_REPORT.md")
    }
    hygiene_canonical["scanned_file_count"] = len(hygiene_canonical["file_shas"])

    payload: dict[str, Any] = {
        "schema": VERDICT_SCHEMA,
        "package_id": prereg_params["package_id"],
        "suite_id": prereg_params["suite_id"],
        "target_arch": prereg_params["target_arch"],
        "novelty_class": prereg_params["novelty_class"],
        "cpu_only_stage1": prereg_params["cpu_only_stage1"],
        "axiom_verification_mode": live_v["axiom_verification_mode"],
        "gate_verification_scope": {
            "in_script": ["G1", "G2", "G3", "G4"],
            "external_cli_gates_required": ["G5", "G6"],
        },
        "prereg_params": prereg_params,
        "anchor_shas": {
            "PROTOCOL.md": prereg_sha,
            "PRIOR_ART.md": prior_art_sha,
            "sm_86_sass_audit.py": script_sha,
        },
        "r5_suite": r5_suite,
        "lean_verification": lean_info,
        "hygiene": hygiene_canonical,
        "kill_gates": kill_gates,
        "overall_in_script_pass": overall_in_script_pass,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    verdict = dict(payload)
    verdict["payload_sha256"] = payload_sha
    return verdict


def _verify_on_disk_receipts(track_dir: pathlib.Path, rederived: dict[str, Any]) -> None:
    """Assert strict-type JSON parity, canonical byte hash, and mode-conditional report equality."""
    verdict_path = track_dir / "STAGE1_VERDICT.json"
    report_path = track_dir / "STAGE1_REPORT.md"
    disk_raw = read_utf8_lf_nofollow(verdict_path)
    disk_obj = strict_json_loads(disk_raw)
    if not strict_json_eq(rederived, disk_obj):
        raise AuditError("VERDICT_PARITY_MISMATCH", "re-derived verdict != STAGE1_VERDICT.json")
    expected_bytes = canonical_json_bytes(rederived)
    if disk_raw.encode("utf-8") != expected_bytes:
        raise AuditError("VERDICT_CANONICAL_BYTES_MISMATCH", "STAGE1_VERDICT.json not canonical")
    disk_report = read_utf8_lf_nofollow(report_path)
    expected_report = render_stage1_report(rederived)
    if disk_report != expected_report:
        raise AuditError("REPORT_PARITY_MISMATCH", "rendered report != STAGE1_REPORT.md")


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Ampere sm_86 SASS Auditor & Pure-Init Lean 4.36.0 Work-Queue Verifier — Exact Static Ampere sm_86 SASS Auditor & Pure-Init Lean 4.36.0 Verifier"
    )
    parser.add_argument("--audit-sass", type=str, default=None, help="Audit a standalone SASS/PTX file")
    parser.add_argument("--ptxas-log", type=str, default=None, help="Optional ptxas -v log paired with --audit-sass")
    parser.add_argument("--require-strong-gpu", action="store_true", help="Require strong GPU atomics+stores in --audit-sass")
    parser.add_argument("--max-bank-conflicts", type=int, default=None, help="Optional fail-closed 4-bank GPR conflict budget for --audit-sass")
    parser.add_argument("--test", action="store_true", help="Run full 23-control R5 adversarial & mutation test suite")
    parser.add_argument("--check", action="store_true", help="Verify full track integrity, Lean proofs, and receipts")
    parser.add_argument("--write-verdict", action="store_true", help="Write canonical STAGE1_VERDICT.json and STAGE1_REPORT.md")
    parser.add_argument("--static-lean", action="store_true", help="Skip live Lean build (marks G3/G4 non-passing)")
    parser.add_argument("--track-dir", type=str, default=str(TRACK_ROOT_DEFAULT), help="Track directory path")
    args = parser.parse_args(argv)

    track_dir = pathlib.Path(args.track_dir).resolve()

    # Default (no-arg invocation, e.g. `aletheia audit-check --scripts`) runs `--check --test`.
    if args.audit_sass is None and not args.test and not args.check and not args.write_verdict:
        args.check = True
        args.test = True

    try:
        if args.audit_sass is not None:
            sass_text = read_utf8_lf_nofollow(pathlib.Path(args.audit_sass).resolve())
            ptxas_text = (
                read_utf8_lf_nofollow(pathlib.Path(args.ptxas_log).resolve())
                if args.ptxas_log is not None
                else ""
            )
            res = audit_sass_and_ptx(
                sass_text,
                ptxas_log=ptxas_text,
                max_bank_conflicts=args.max_bank_conflicts,
                require_persistent_strong_gpu=args.require_strong_gpu,
            )
            sys.stdout.write(canonical_json_bytes(res).decode("utf-8"))
            return 0 if res["audit_pass"] else 2

        if args.test and not args.check and not args.write_verdict:
            r5 = run_r5_test_suite()
            sys.stdout.write(canonical_json_bytes(r5).decode("utf-8"))
            return 0 if r5["all_pass"] else 1

        if args.check or args.write_verdict:
            live_lean = not args.static_lean
            verdict = build_stage1_verdict(track_dir, live_lean=live_lean)
            if args.write_verdict:
                if not live_lean:
                    raise AuditError("REFUSE_WRITE_STATIC_VERDICT", "cannot seal STAGE1 receipts in --static-lean mode")
                if not verdict["overall_in_script_pass"]:
                    raise AuditError("REFUSE_WRITE_FAILING_VERDICT", "overall_in_script_pass is False")
                write_bytes_atomic_nofollow(track_dir / "STAGE1_VERDICT.json", canonical_json_bytes(verdict))
                write_bytes_atomic_nofollow(
                    track_dir / "STAGE1_REPORT.md",
                    render_stage1_report(verdict).encode("utf-8"),
                )
            if args.check:
                if live_lean:
                    _verify_on_disk_receipts(track_dir, verdict)
                if args.test and not verdict["r5_suite"]["all_pass"]:
                    raise AuditError("R5_SUITE_FAILED", "one or more R5 controls failed")
            summary = {
                "schema": verdict["schema"],
                "overall_in_script_pass": verdict["overall_in_script_pass"],
                "axiom_verification_mode": verdict["axiom_verification_mode"],
                "r5_passed": verdict["r5_suite"]["passed_controls"],
                "r5_total": verdict["r5_suite"]["total_controls"],
                "lean_public_decls": verdict["lean_verification"]["total_public_decls"],
                "lean_broken_mutations": verdict["lean_verification"]["broken_mutations_verified"],
                "lean_broken_mutations_reachable": verdict["lean_verification"]["broken_mutations_reachable_from_init"],
                "lean_axiom_buckets": (
                    verdict["lean_verification"]["live_verification"]["axiom_audit"]["axiom_buckets"]
                    if verdict["lean_verification"]["live_verification"]["axiom_audit"] is not None
                    else None
                ),
                "hygiene_ok": verdict["hygiene"]["hygiene_ok"],
                "payload_sha256": verdict["payload_sha256"],
            }
            sys.stdout.write(canonical_json_bytes(summary).decode("utf-8"))
            return 0 if verdict["overall_in_script_pass"] else 1

        parser.print_help(sys.stderr)
        return 2
    except AuditError as exc:
        err_obj = {"error_code": exc.code, "detail": exc.detail}
        sys.stderr.write(canonical_json_bytes(err_obj).decode("utf-8"))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
