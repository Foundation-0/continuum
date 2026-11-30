#!/usr/bin/env python3
"""Pure-Z/Q exact-arithmetic verifier for studies/schur-hagedorn-cutoff-counterterm.

Strictly CPU-only, pure Python standard library, zero floats, zero math.*,
zero ast.Div, zero ast.Pow, zero bare asserts, zero AnnAssign/NamedExpr,
and hardened O_NOFOLLOW + fstat strict JSON I/O.

Epistemic scope: every mathematical result checked here is VERIFIED (exact Z/Q
arithmetic) over explicit integers and fractions.Fraction values. This module
does not execute Lean proof checking or external empirical benchmarks.
"""
from __future__ import annotations

import ast
import errno
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys


STUDY_DIR = Path(__file__).resolve().parent
SCHEMA_VERSION = "continuum.schur-hagedorn-cutoff-counterterm.v1"
DEFAULT_CERT_PATH = STUDY_DIR.joinpath("schur_hagedorn_certificate.json")
DEFAULT_REPORT_PATH = STUDY_DIR.joinpath("REPORT.md")
DEFAULT_README_PATH = STUDY_DIR.joinpath("README.md")

MAX_FILE_BYTES = 2 * 1024 * 1024
MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 1024
READ_CHUNK_BYTES = 65536
HEX_LOWER = frozenset("0123456789abcdef")

ALLOWED_SCOPE_TAGS = frozenset({"truncated_basis_symmetry_defect_abstract_analogy"})
FORBIDDEN_SCOPE_TAGS = frozenset({
    "al_farisi_rainbow_4_3_isomorphic_to_coulomb",
    "virasoro_strip_direct_transfer_d8",
    "thermal_hawking_page_truss_transfer",
})

BANNED_PYTHON_MODULES = frozenset({
    "math",
    "cmath",
    "decimal",
    "random",
    "numpy",
    "scipy",
    "torch",
    "sympy",
    "pandas",
    "jax",
    "ctypes",
    "pickle",
    "marshal",
    "statistics",
    "operator",
    "importlib",
    "builtins",
    "types",
    "inspect",
})

BANNED_PYTHON_CALL_NAMES = frozenset({
    "float",
    "round",
    "complex",
    "pow",
    "divmod",
    "__import__",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "eval",
    "exec",
    "compile",
    "breakpoint",
})

BANNED_PYTHON_REFLECTION_NAMES = frozenset({
    "__builtins__",
    "__globals__",
    "__loader__",
    "__spec__",
    "__code__",
    "__closure__",
    "__subclasses__",
    "__class__",
    "__base__",
    "__bases__",
    "__mro__",
    "__dict__",
    "__getattribute__",
    "__reduce__",
    "__new__",
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__pow__",
    "__float__",
})

NON_EXACT_FRACTION_STR_RE = re.compile(r"(?:[.eE]|inf|nan)", re.IGNORECASE)
FORBIDDEN_ARTIFACT_EXTS = (".pyc", ".pyo", ".npy", ".npz", ".pkl")
SLASH_CHAR = chr(47)


def _personal_path_regexes():
    unix_home = SLASH_CHAR + "ho" + "me" + SLASH_CHAR + r"[A-Za-z0-9._-]+"
    mac_users = SLASH_CHAR + "Us" + "ers" + SLASH_CHAR + r"[A-Za-z0-9._-]+"
    return (
        ("unix_home_path", re.compile(unix_home)),
        ("macos_users_path", re.compile(mac_users)),
    )


def _internal_id_regex():
    parts = (
        "Tra" + r"ck\s+S\d+",
        r"\bS" + r"2\d{2}\b",
        r"\bEX" + r"P-Q\d+\w*",
        r"\bK" + r"G-[1-4]\b",
        r"\bSO" + r"P-\d+\b",
        r"\bC" + r"S-\d+\b",
        r"\bAUD" + r"IT-[A-Z0-9-]+",
        "#" + r"[45]\d{3}\b",
        "PRE" + "REGISTRATION",
        "STA" + r"GE1_(?:VERDICT|REPORT)",
        r"\bcoun" + "cil-",
        r"\bpro" + "be-",
        r"\bLa" + r"w-?5\b",
        r"\bopt" + r"ifab\b",
    )
    return re.compile("|".join(parts))


class SchurHagedornError(ValueError):
    """Fail-closed typed error carrying an explicit machine-readable code."""


def _make_error(code, message):
    err = SchurHagedornError(f"{code}: {message}")
    err.code = code
    err.message = message
    return err


def require_ok(cond, code, message):
    """Runtime invariant check preserved under python3 -O."""
    if not cond:
        raise _make_error(code, message)


def is_strict_int(val):
    """Return True iff val is an exact int and not a bool."""
    return type(val) is int


def strict_eq(a, b):
    """Structural equality requiring exact runtime type parity (no bool/int conflation)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_eq(a[k], b[k]) for k in a)
    if isinstance(a, (list, tuple)):
        if len(a) != len(b):
            return False
        return all(strict_eq(xa, xb) for xa, xb in zip(a, b))
    return a == b


def q_new(num, den=1):
    """Construct exact reduced Fraction from strict integers."""
    require_ok(is_strict_int(num) and is_strict_int(den) and den != 0, "Q_NEW_INVALID", "expected nonzero integer denominator")
    return Fraction(num, den)


def ipow(base, exp):
    """Exact integer non-negative power without ast.Pow."""
    require_ok(is_strict_int(base) and is_strict_int(exp) and exp >= 0, "IPOW_INVALID", "exponent must be non-negative int")
    out = 1
    b = base
    e = exp
    while e > 0:
        if (e & 1) == 1:
            out = out * b
        b = b * b
        e = e >> 1
    return out


def isqrt_exact(n):
    """Exact integer floor sqrt without math.isqrt or ast.Div."""
    require_ok(is_strict_int(n) and n >= 0, "ISQRT_INVALID", "radicand must be non-negative int")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + (n // x)) >> 1
        if y >= x:
            break
        x = y
    require_ok(x * x <= n and n < (x + 1) * (x + 1), "ISQRT_POSTCOND", "integer sqrt postcondition violated")
    return x


def q_div(a, b):
    """Exact rational division without ast.Div."""
    require_ok(isinstance(a, Fraction) or is_strict_int(a), "Q_DIV_LEFT_INVALID", "left operand must be int or Fraction")
    require_ok(isinstance(b, Fraction) or is_strict_int(b), "Q_DIV_RIGHT_INVALID", "right operand must be int or Fraction")
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    require_ok(fb.numerator != 0, "Q_DIV_ZERO", "divisor must be nonzero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def q_str(q):
    """Canonical string serialization of reduced Fraction."""
    require_ok(isinstance(q, Fraction), "Q_STR_INVALID", "expected Fraction")
    if q.denominator == 1:
        return str(q.numerator)
    return str(q.numerator) + SLASH_CHAR + str(q.denominator)


def q_ipow(q, exp):
    """Exact rational non-negative power without ast.Pow."""
    require_ok(isinstance(q, Fraction) and is_strict_int(exp) and exp >= 0, "Q_IPOW_INVALID", "invalid rational power inputs")
    return Fraction(ipow(q.numerator, exp), ipow(q.denominator, exp))


def is_hex64(val):
    """Return True iff val is a 64-character lowercase hex digest."""
    return isinstance(val, str) and len(val) == 64 and set(val) <= HEX_LOWER


def canonical_json_bytes(obj):
    """Deterministic UTF-8 canonical JSON byte representation."""
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")


def sha256_bytes(data):
    """Lowercase SHA-256 hex digest."""
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Hardened File & Strict JSON I/O (O_NOFOLLOW | O_NONBLOCK + os.fstat)
# ---------------------------------------------------------------------------


def read_regular_bytes_capped(path, max_bytes=MAX_FILE_BYTES):
    """Read a regular non-symlink file safely with bounded size and FIFO protection."""
    require_ok(isinstance(path, Path), "PATH_TYPE", "path must be pathlib.Path")
    path_str = os.fspath(path)
    try:
        path_str.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise _make_error("INVALID_PATH_UTF8", f"path contains invalid UTF-8: {exc}") from None

    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        fd = os.open(path_str, flags)
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.ENXIO):
            raise _make_error("UNSAFE_FILE", f"refusing symlink or special device: {path.name}") from None
        raise _make_error("FILE_OPEN_ERROR", f"cannot open {path.name}: {exc}") from None

    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{path.name} is not a regular file")
        require_ok(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name} exceeds {max_bytes} bytes")
        chunks = []
        total = 0
        while True:
            buf = os.read(fd, READ_CHUNK_BYTES)
            if not buf:
                break
            total = total + len(buf)
            require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"{path.name} streamed past {max_bytes} bytes")
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def read_strict_utf8_text(path, max_bytes=MAX_FILE_BYTES):
    """Read UTF-8 text strictly, rejecting BOM, CRLF, and invalid encodings."""
    raw = read_regular_bytes_capped(path, max_bytes=max_bytes)
    require_ok(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"UTF-8 BOM forbidden in {path.name}")
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CRLF line endings forbidden in {path.name}")
    try:
        return raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise _make_error("INVALID_UTF8", f"invalid UTF-8 in {path.name}: {exc}") from None


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        require_ok(k not in out, "JSON_DUP_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_float(tok):
    raise _make_error("JSON_FLOAT_FORBIDDEN", f"float literal forbidden in pure-Z/Q JSON: {tok}")


def _reject_nonfinite(tok):
    raise _make_error("JSON_NONFINITE", f"non-finite JSON constant forbidden: {tok}")


def validate_strict_json_tree(obj, path="$", depth=0):
    """Validate strict float-free JSON tree with explicit depth and digit limits."""
    require_ok(depth <= MAX_JSON_DEPTH, "JSON_DEPTH", f"JSON nesting exceeds {MAX_JSON_DEPTH} at {path}")
    if obj is None or isinstance(obj, (bool, str)):
        return
    if is_strict_int(obj):
        require_ok(len(str(abs(obj))) <= MAX_INT_DIGITS, "JSON_INT_DIGITS", f"integer exceeds digit limit at {path}")
        return
    if isinstance(obj, float):
        raise _make_error("JSON_FLOAT_OBJECT", f"float object forbidden at {path}")
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            validate_strict_json_tree(item, f"{path}[{idx}]", depth + 1)
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(isinstance(k, str), "JSON_NON_STR_KEY", f"non-string key at {path}")
            validate_strict_json_tree(v, f"{path}.{k}", depth + 1)
        return
    raise _make_error("JSON_UNSUPPORTED_TYPE", f"unsupported type at {path}")


def strict_json_loads(raw_text):
    """Parse JSON strictly, rejecting floats, duplicate keys, NaN/Inf, deep nesting, and huge ints."""
    require_ok(isinstance(raw_text, str) and len(raw_text.strip()) > 0, "JSON_TYPE", "JSON payload must be non-empty str")
    prev_limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(MAX_INT_DIGITS)
    try:
        parsed = json.loads(
            raw_text,
            parse_float=_reject_float,
            parse_constant=_reject_nonfinite,
            object_pairs_hook=_reject_dup_keys,
        )
    except SchurHagedornError:
        raise
    except (json.JSONDecodeError, ValueError) as exc:
        raise _make_error("JSON_INVALID", f"invalid JSON: {exc}") from None
    finally:
        sys.set_int_max_str_digits(prev_limit)
    validate_strict_json_tree(parsed, "$", 0)
    return parsed


# ---------------------------------------------------------------------------
# Pure-Q Python AST & Directory Hygiene Scanners
# ---------------------------------------------------------------------------


def _is_isinstance_type_arg(node, parent, grandparent):
    if isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name) and parent.func.id == "isinstance":
        if len(parent.args) >= 2 and parent.args[1] is node:
            return True
    if isinstance(parent, ast.Tuple) and isinstance(grandparent, ast.Call) and isinstance(grandparent.func, ast.Name) and grandparent.func.id == "isinstance":
        if len(grandparent.args) >= 2 and grandparent.args[1] is parent:
            return True
    return False


def _is_allowed_fraction_name_use(node, parent, grandparent):
    if isinstance(parent, ast.Call) and parent.func is node:
        return True
    if isinstance(parent, ast.Assign) and parent.value is node:
        return True
    return _is_isinstance_type_arg(node, parent, grandparent)


def _check_block_dup_defs(stmts):
    seen = set()
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(st.name not in seen, "AST_DUP_DEF", f"duplicate definition in block: {st.name}")
            seen.add(st.name)
            _check_block_dup_defs(st.body)
        elif isinstance(st, ast.If):
            _check_block_dup_defs(st.body)
            _check_block_dup_defs(st.orelse)
        elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
            _check_block_dup_defs(st.body)
            _check_block_dup_defs(st.orelse)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            _check_block_dup_defs(st.body)
        elif isinstance(st, (ast.Try, ast.TryStar)):
            _check_block_dup_defs(st.body)
            for h in st.handlers:
                _check_block_dup_defs(h.body)
            _check_block_dup_defs(st.orelse)
            _check_block_dup_defs(st.finalbody)
        elif isinstance(st, ast.Match):
            for case in st.cases:
                _check_block_dup_defs(case.body)


def scan_python_ast_hygiene(py_path):
    """Verify zero floats, zero ast.Div, zero ast.Pow, zero bare asserts, and zero banned calls/imports."""
    text = read_strict_utf8_text(Path(py_path))
    tree = ast.parse(text, filename=os.fspath(py_path))
    _check_block_dup_defs(tree.body)
    counts = {
        "float_consts": 0,
        "complex_consts": 0,
        "divs": 0,
        "pows": 0,
        "asserts": 0,
        "ann_assigns": 0,
        "named_exprs": 0,
    }
    banned_imports = []
    banned_calls = []

    parent_map = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parent_map[id(child)] = parent

    fraction_aliases = {"Fraction"}
    fractions_mod_aliases = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod_top = alias.name.split(".")[0]
                if mod_top in BANNED_PYTHON_MODULES:
                    banned_imports.append(alias.name)
                elif alias.name == "fractions":
                    fractions_mod_aliases.add(alias.asname or alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                mod_top = node.module.split(".")[0]
                if mod_top in BANNED_PYTHON_MODULES:
                    banned_imports.append(node.module)
                elif node.module == "fractions" and node.level > 0:
                    banned_imports.append(f".{node.module}")
            for alias in node.names:
                if alias.name == "*":
                    banned_imports.append(f"{node.module or '.'}.*")
                elif node.module is None:
                    alias_top = alias.name.split(".")[0]
                    if alias_top in BANNED_PYTHON_MODULES:
                        banned_imports.append(alias.name)
                elif node.module == "fractions" and alias.name == "Fraction":
                    fraction_aliases.add(alias.asname or alias.name)

    changed = True
    while changed:
        changed = False
        for node in ast.walk(tree):
            if not isinstance(node, ast.Assign):
                continue
            rhs = node.value
            is_frac_rhs = (
                (isinstance(rhs, ast.Name) and rhs.id in fraction_aliases)
                or (
                    isinstance(rhs, ast.Attribute)
                    and rhs.attr == "Fraction"
                    and isinstance(rhs.value, ast.Name)
                    and rhs.value.id in fractions_mod_aliases
                )
            )
            is_mod_rhs = isinstance(rhs, ast.Name) and rhs.id in fractions_mod_aliases
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    if is_frac_rhs and tgt.id not in fraction_aliases:
                        fraction_aliases.add(tgt.id)
                        changed = True
                    if is_mod_rhs and tgt.id not in fractions_mod_aliases:
                        fractions_mod_aliases.add(tgt.id)
                        changed = True

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                counts["float_consts"] = counts["float_consts"] + 1
            elif isinstance(node.value, complex):
                counts["complex_consts"] = counts["complex_consts"] + 1
        elif isinstance(node, ast.Div):
            counts["divs"] = counts["divs"] + 1
        elif isinstance(node, ast.Pow):
            counts["pows"] = counts["pows"] + 1
        elif isinstance(node, ast.Assert):
            counts["asserts"] = counts["asserts"] + 1
        elif isinstance(node, ast.AnnAssign):
            counts["ann_assigns"] = counts["ann_assigns"] + 1
        elif isinstance(node, ast.NamedExpr):
            counts["named_exprs"] = counts["named_exprs"] + 1
        elif isinstance(node, ast.Name):
            parent = parent_map.get(id(node))
            grandparent = parent_map.get(id(parent)) if parent is not None else None
            if node.id in BANNED_PYTHON_CALL_NAMES or node.id in BANNED_PYTHON_REFLECTION_NAMES:
                if not (node.id in ("float", "complex") and _is_isinstance_type_arg(node, parent, grandparent)):
                    banned_calls.append(node.id)
            elif node.id in fraction_aliases and isinstance(node.ctx, ast.Load):
                if not _is_allowed_fraction_name_use(node, parent, grandparent):
                    banned_calls.append("Fraction_indirect")
        elif isinstance(node, ast.Attribute):
            is_re_compile = (
                node.attr == "compile"
                and isinstance(node.value, ast.Name)
                and node.value.id == "re"
            )
            if (
                (node.attr in BANNED_PYTHON_CALL_NAMES and not is_re_compile)
                or node.attr in ("from_float", "from_decimal")
                or (node.attr.startswith("__") and node.attr.endswith("__"))
            ):
                banned_calls.append(node.attr)
        elif isinstance(node, ast.Call):
            if not isinstance(node.func, (ast.Name, ast.Attribute)):
                banned_calls.append("non_direct_call")
            else:
                is_frac_call = (
                    (isinstance(node.func, ast.Name) and node.func.id in fraction_aliases)
                    or (
                        isinstance(node.func, ast.Attribute)
                        and node.func.attr == "Fraction"
                        and isinstance(node.func.value, ast.Name)
                        and node.func.value.id in fractions_mod_aliases
                    )
                )
                if is_frac_call:
                    for arg in list(node.args) + [kw.value for kw in node.keywords]:
                        if isinstance(arg, ast.Constant) and (
                            isinstance(arg.value, (float, complex))
                            or (isinstance(arg.value, str) and NON_EXACT_FRACTION_STR_RE.search(arg.value) is not None)
                        ):
                            banned_calls.append("Fraction_non_exact")
                elif isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction":
                    banned_calls.append("Fraction_attr_call")

    require_ok(counts["float_consts"] == 0, "AST_FLOAT_FOUND", "float literal forbidden")
    require_ok(counts["complex_consts"] == 0, "AST_COMPLEX_FOUND", "complex literal forbidden")
    require_ok(counts["divs"] == 0, "AST_DIV_FOUND", "ast.Div forbidden")
    require_ok(counts["pows"] == 0, "AST_POW_FOUND", "ast.Pow forbidden")
    require_ok(counts["asserts"] == 0, "AST_ASSERT_FOUND", "bare assert forbidden")
    require_ok(counts["ann_assigns"] == 0, "AST_ANNASSIGN_FOUND", "ast.AnnAssign forbidden")
    require_ok(counts["named_exprs"] == 0, "AST_NAMEDEXPR_FOUND", "ast.NamedExpr forbidden")
    require_ok(len(banned_imports) == 0, "AST_BANNED_IMPORT", f"banned imports: {banned_imports}")
    require_ok(len(banned_calls) == 0, "AST_BANNED_CALL", f"banned calls: {banned_calls}")
    return {**counts, "banned_imports": banned_imports, "banned_calls": banned_calls}


def scan_text_for_leaks(text, label):
    """Fail closed if personal home-path strings or internal tracking IDs appear in text."""
    for rule_name, pat in _personal_path_regexes():
        require_ok(pat.search(text) is None, "HOME_LEAK", f"{rule_name} leak in {label}")
    id_pat = _internal_id_regex()
    m = id_pat.search(text)
    require_ok(m is None, "INTERNAL_ID_LEAK", f"internal ID token in {label}")


def scan_study_hygiene(root=STUDY_DIR):
    """Check directory tree for zero CRLF, symlinks, bytecode, non-regular files, and leaks."""
    root_path = Path(root)
    symlink_hits = []
    pycache_hits = []
    bad_ext_hits = []
    elf_hits = []
    non_regular_hits = []
    scanned_files = []
    id_pat = _internal_id_regex()
    leak_count = 0
    internal_id_count = 0

    for dirpath, dirnames, filenames in os.walk(root_path, followlinks=False):
        for d in sorted(dirnames):
            full_d = Path(dirpath).joinpath(d)
            if full_d.is_symlink():
                symlink_hits.append(d)
            if d == "__pycache__":
                pycache_hits.append(d)
        for fn in sorted(filenames):
            full_f = Path(dirpath).joinpath(fn)
            st = os.lstat(full_f)
            if stat.S_ISLNK(st.st_mode):
                symlink_hits.append(fn)
                continue
            if not stat.S_ISREG(st.st_mode):
                non_regular_hits.append(fn)
                continue
            if fn.lower().endswith(FORBIDDEN_ARTIFACT_EXTS):
                bad_ext_hits.append(fn)
                continue
            raw = read_regular_bytes_capped(full_f)
            if raw[:4] == b"\x7fELF":
                elf_hits.append(fn)
                continue
            require_ok(b"\r" not in raw, "INPUT_CRLF", f"CRLF detected in {fn}")
            text = raw.decode("utf-8", errors="strict")
            for _, pat in _personal_path_regexes():
                if pat.search(text) is not None:
                    leak_count = leak_count + 1
            if id_pat.search(text) is not None:
                internal_id_count = internal_id_count + 1
            scan_text_for_leaks(text, fn)
            rel_name = str(full_f.relative_to(root_path))
            if rel_name != DEFAULT_CERT_PATH.name:
                scanned_files.append(rel_name)

    require_ok(len(symlink_hits) == 0, "FORBIDDEN_SYMLINK", f"symlinks forbidden: {symlink_hits}")
    require_ok(len(pycache_hits) == 0, "FORBIDDEN_PYCACHE", f"__pycache__ forbidden: {pycache_hits}")
    require_ok(len(non_regular_hits) == 0, "NON_REGULAR_FILE", f"non-regular files: {non_regular_hits}")
    require_ok(len(bad_ext_hits) == 0, "FORBIDDEN_ARTIFACT_EXT", f"forbidden artifacts: {bad_ext_hits}")
    require_ok(len(elf_hits) == 0, "FORBIDDEN_ELF_BINARY", f"ELF binary forbidden: {elf_hits}")
    return {
        "scanned_files": sorted(scanned_files),
        "crlf_count": 0,
        "pycache_count": 0,
        "symlink_count": 0,
        "non_regular_count": 0,
        "bad_ext_count": 0,
        "elf_count": 0,
        "leak_count": leak_count,
        "internal_id_count": internal_id_count,
    }


# ---------------------------------------------------------------------------
# Pure-Z/Q Exact Linear Algebra & Quadratic-Ring Primitives
# ---------------------------------------------------------------------------


def _assert_checks(section_name, checks):
    failed = [k for k, ok in sorted(checks.items()) if not ok]
    require_ok(len(failed) == 0, "WITNESS_CHECK_FAILED", f"{section_name} failed checks: {failed}")


def mat_mul_int(a, b):
    require_ok(len(a) > 0 and len(b) > 0 and len(a[0]) > 0 and len(b[0]) > 0, "MAT_EMPTY", "empty matrix")
    rows_a = len(a)
    cols_a = len(a[0])
    cols_b = len(b[0])
    require_ok(len(b) == cols_a, "MAT_MUL_DIM", "matrix dimension mismatch")
    out = []
    for i in range(rows_a):
        require_ok(len(a[i]) == cols_a, "MAT_RAGGED", "ragged left matrix")
        row = []
        for j in range(cols_b):
            acc = 0
            for k in range(cols_a):
                require_ok(len(b[k]) == cols_b, "MAT_RAGGED", "ragged right matrix")
                acc = acc + a[i][k] * b[k][j]
            row.append(acc)
        out.append(row)
    return out


def mat_transpose(a):
    require_ok(len(a) > 0 and len(a[0]) > 0, "MAT_EMPTY", "empty matrix")
    rows = len(a)
    cols = len(a[0])
    return [[a[i][j] for i in range(rows)] for j in range(cols)]


def mat_vec_int(a, v):
    require_ok(len(a) > 0 and len(a[0]) == len(v), "MAT_VEC_DIM", "matrix-vector dimension mismatch")
    return [sum(row[j] * v[j] for j in range(len(v))) for row in a]


def vec_dot_int(u, v):
    require_ok(len(u) == len(v), "VEC_DOT_DIM", "vector length mismatch")
    return sum(u[i] * v[i] for i in range(len(u)))


def mat_pow_int(a, k):
    require_ok(is_strict_int(k) and k >= 0, "MAT_POW_EXP", "matrix exponent must be non-negative int")
    n = len(a)
    require_ok(n > 0 and all(len(row) == n for row in a), "MAT_POW_SQUARE", "matrix must be square")
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = mat_mul_int(a, res)
    return res


def zsqrt_mul(u, v, d):
    return (u[0] * v[0] + d * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def zsqrt_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def zsqrt_sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def zsqrt_scale(c, u):
    return (c * u[0], c * u[1])


def zsqrt_norm(u, d):
    return u[0] * u[0] - d * u[1] * u[1]


# ---------------------------------------------------------------------------
# Exact Z/Q Witnesses
# ---------------------------------------------------------------------------


def verify_eighth_turn(r8_mat=None, r4_expected_sign=-1, check_vectors=None):
    """Certify exact Z^{4x4} eighth-turn R_8^4 = -I_4, R_8^8 = I_4, orthogonality, and Z[sqrt(2)] 2D scaling."""
    mat = (
        [
            [0, 0, 0, -1],
            [1, 0, 0, 0],
            [0, 1, 0, 0],
            [0, 0, 1, 0],
        ]
        if r8_mat is None
        else r8_mat
    )
    require_ok(
        isinstance(mat, list)
        and len(mat) == 4
        and all(isinstance(row, list) and len(row) == 4 and all(is_strict_int(x) for x in row) for row in mat),
        "EIGHTH_TURN_SHAPE",
        "r8_mat must be 4x4 integer matrix",
    )
    require_ok(is_strict_int(r4_expected_sign), "EIGHTH_TURN_SIGN_TYPE", "r4_expected_sign must be int")
    id4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    exp_r4 = [[r4_expected_sign if i == j else 0 for j in range(4)] for i in range(4)]

    powers = [id4]
    for _ in range(1, 9):
        powers.append(mat_mul_int(mat, powers[-1]))
    r4 = powers[4]
    r8 = powers[8]
    minimal_order_8 = strict_eq(r8, id4) and all(not strict_eq(powers[k], id4) for k in range(1, 8))
    gram = mat_mul_int(mat_transpose(mat), mat)

    vecs = (
        [
            [1, 0, 0, 0],
            [0, 1, 0, 0],
            [0, 0, 1, 0],
            [0, 0, 0, 1],
            [1, -2, 3, -4],
            [5, 0, -1, 2],
            [-3, 7, 2, -6],
            [4, 4, -5, 1],
        ]
        if check_vectors is None
        else check_vectors
    )
    dots_ok = len(vecs) >= 4 and all(
        vec_dot_int(mat_vec_int(mat, u), mat_vec_int(mat, v)) == vec_dot_int(u, v)
        for u in vecs
        for v in vecs
    )

    s0 = (0, 1)
    sm = (0, -1)
    r2_mat = [[s0, sm], [s0, s0]]

    def _m2_mul(x, y):
        return [
            [
                zsqrt_add(zsqrt_mul(x[0][0], y[0][0], 2), zsqrt_mul(x[0][1], y[1][0], 2)),
                zsqrt_add(zsqrt_mul(x[0][0], y[0][1], 2), zsqrt_mul(x[0][1], y[1][1], 2)),
            ],
            [
                zsqrt_add(zsqrt_mul(x[1][0], y[0][0], 2), zsqrt_mul(x[1][1], y[1][0], 2)),
                zsqrt_add(zsqrt_mul(x[1][0], y[0][1], 2), zsqrt_mul(x[1][1], y[1][1], 2)),
            ],
        ]

    m2 = _m2_mul(r2_mat, r2_mat)
    m4 = _m2_mul(m2, m2)
    m8 = _m2_mul(m4, m4)

    z2_samples = [(1, 0), (0, 1), (2, -1), (-3, 5)]
    z2_norm_grid_ok = True
    for wx in z2_samples:
        for wy in z2_samples:
            rx = zsqrt_add(zsqrt_mul(s0, wx, 2), zsqrt_mul(sm, wy, 2))
            ry = zsqrt_add(zsqrt_mul(s0, wx, 2), zsqrt_mul(s0, wy, 2))
            lhs_n = zsqrt_add(zsqrt_mul(rx, rx, 2), zsqrt_mul(ry, ry, 2))
            rhs_n = zsqrt_scale(4, zsqrt_add(zsqrt_mul(wx, wx, 2), zsqrt_mul(wy, wy, 2)))
            z2_norm_grid_ok = z2_norm_grid_ok and strict_eq(lhs_n, rhs_n)

    checks = {
        "r4_neg_id": strict_eq(r4, exp_r4) and r4_expected_sign == -1,
        "r8_id": strict_eq(r8, id4),
        "minimal_order_8": minimal_order_8,
        "gram_orthogonal": strict_eq(gram, id4),
        "inner_products_preserved": dots_ok,
        "zsqrt2_r4_neg16": strict_eq(m4, [[(-16, 0), (0, 0)], [(0, 0), (-16, 0)]]),
        "zsqrt2_r8_256": strict_eq(m8, [[(256, 0), (0, 0)], [(0, 0), (256, 0)]]),
        "zsqrt2_norm_scaling_grid": z2_norm_grid_ok,
    }
    _assert_checks("eighth_turn", checks)
    return {
        "epistemic_label": "VERIFIED (exact Z/Q arithmetic)",
        "checks": checks,
        "r4_neg_id": True,
        "r8_id": True,
        "minimal_order": 8,
        "z2_r4_scale": -16,
        "z2_r8_scale": 256,
    }


def verify_zsqrt3_hawking_page(y_h=(2, -1), expected_x_h=(7, -4)):
    """Certify exact Z[sqrt(3)] Hawking-Page Hagedorn witness y_H = 2 - sqrt(3), x_H = y_H^2 = 7 - 4*sqrt(3), z(x_H) = 1."""
    require_ok(
        isinstance(y_h, tuple) and len(y_h) == 2 and is_strict_int(y_h[0]) and is_strict_int(y_h[1]),
        "ZSQRT3_YH_INVALID",
        "y_h must be pair of ints",
    )
    require_ok(
        isinstance(expected_x_h, tuple) and len(expected_x_h) == 2 and is_strict_int(expected_x_h[0]) and is_strict_int(expected_x_h[1]),
        "ZSQRT3_XH_INVALID",
        "expected_x_h must be pair of ints",
    )
    x_h = zsqrt_mul(y_h, y_h, 3)
    norm_y = zsqrt_norm(y_h, 3)
    norm_x = zsqrt_norm(x_h, 3)
    y_conj = (y_h[0], -y_h[1])
    x_conj = (x_h[0], -x_h[1])
    one = (1, 0)
    three = (3, 0)

    samples = [y_h, x_h, (1, 1), (-3, 2), (5, -2)]
    mult_ok = all(
        zsqrt_norm(zsqrt_mul(u, v, 3), 3) == zsqrt_norm(u, 3) * zsqrt_norm(v, 3)
        for u in samples
        for v in samples
    )

    lhs1 = zsqrt_mul(zsqrt_scale(2, x_h), zsqrt_sub(three, y_h), 3)
    om_y = zsqrt_sub(one, y_h)
    rhs1 = zsqrt_mul(om_y, zsqrt_mul(om_y, om_y, 3), 3)

    x2 = zsqrt_mul(x_h, x_h, 3)
    x3 = zsqrt_mul(x_h, x2, 3)
    zb_num = zsqrt_sub(zsqrt_add(zsqrt_scale(6, x_h), zsqrt_scale(12, x2)), zsqrt_scale(2, x3))
    zf_num = zsqrt_scale(16, zsqrt_mul(x_h, y_h, 3))
    om_x = zsqrt_sub(one, x_h)
    rhs2 = zsqrt_mul(om_x, zsqrt_mul(om_x, om_x, 3), 3)

    denom_nonzero = zsqrt_norm(rhs1, 3) != 0 and zsqrt_norm(rhs2, 3) != 0

    s3_lo = isqrt_exact(3 * ipow(10, 12))
    scale = ipow(10, 6)
    s3_bracket_ok = s3_lo * s3_lo <= 3 * ipow(10, 12) and 3 * ipow(10, 12) < (s3_lo + 1) * (s3_lo + 1)
    ya, yb = y_h
    if yb >= 0:
        y_lo = q_new(ya * scale + yb * s3_lo, scale)
        y_hi = q_new(ya * scale + yb * (s3_lo + 1), scale)
    else:
        y_lo = q_new(ya * scale + yb * (s3_lo + 1), scale)
        y_hi = q_new(ya * scale + yb * s3_lo, scale)

    a_terms = (
        (6, q_new(-450)),
        (7, q_new(-2184)),
        (8, q_new(-6246)),
        (9, q_new(-13632)),
        (10, q_new(-231931, 9)),
        (11, q_new(-132776, 3)),
        (12, q_new(-5104045, 72)),
    )
    qa_lo = sum(c * q_ipow(y_hi, k) for k, c in a_terms)
    qa_hi = sum(c * q_ipow(y_lo, k) for k, c in a_terms)

    checks = {
        "x_h_match": strict_eq(list(x_h), list(expected_x_h)),
        "norm_y_unit": norm_y == 1,
        "norm_x_unit": norm_x == 1,
        "conjugate_inverses_exact": strict_eq(zsqrt_mul(y_h, y_conj, 3), one) and strict_eq(zsqrt_mul(x_h, x_conj, 3), one),
        "norm_multiplicative_grid": mult_ok,
        "single_letter_y_cubic_exact": strict_eq(lhs1, rhs1),
        "zb_plus_zf_equals_denom": strict_eq(zsqrt_add(zb_num, zf_num), rhs2),
        "denom_nonzero_in_qsqrt3": denom_nonzero,
        "sqrt3_bracket_valid": s3_bracket_ok and s3_lo == 1732050,
        "physical_root_in_unit_interval": q_new(0) < y_lo and y_lo < y_hi and y_hi < q_new(1),
        "q4a_bracket_enclosed": q_new(-74, 100) < qa_lo and qa_lo < qa_hi and qa_hi < q_new(-72, 100),
    }
    _assert_checks("zsqrt3_hawking_page", checks)
    return {
        "epistemic_label": "VERIFIED (exact Z/Q arithmetic)",
        "checks": checks,
        "y_h": list(y_h),
        "x_h": list(x_h),
        "norm_y": norm_y,
        "norm_x": norm_x,
        "z_single_letter_exact": True,
        "sqrt3_scaled_1e6": s3_lo,
        "y_lo_q": q_str(y_lo),
        "y_hi_q": q_str(y_hi),
        "q4a_lo_q": q_str(qa_lo),
        "q4a_hi_q": q_str(qa_hi),
    }


def verify_pt13_schur(m2sq=5, kappa=3, b_tilde=-7, u1=2, u2=-1, a2=11, q4=23, c3=4, delta_c3=-5, q4_shift_num=None):
    """Certify PT-13 Schur-complement quadratic completion and scheme invariance A_2*Q_4 + 4*c_3^2 = 317."""
    for v in (m2sq, kappa, b_tilde, u1, u2, a2, q4, c3, delta_c3):
        require_ok(is_strict_int(v), "PT13_INT_REQUIRED", "all parameters must be strict ints")
    require_ok(a2 != 0, "PT13_A2_ZERO", "a2 must be nonzero for unscaled rational invariant")

    def _schur_lhs_rhs(pm, pk, pb, pu1, pu2):
        pu1_2 = pu1 * pu1
        pu1_4 = pu1_2 * pu1_2
        lhs_v = pm * (pm * pu2 * pu2 + 2 * pk * pu1_2 * pu2 + pb * pu1_4)
        rhs_v = (pm * pu2 + pk * pu1_2) * (pm * pu2 + pk * pu1_2) + (pm * pb - pk * pk) * pu1_4
        return lhs_v, rhs_v

    lhs, rhs = _schur_lhs_rhs(m2sq, kappa, b_tilde, u1, u2)
    grid_schur_ok = all(
        _schur_lhs_rhs(*tup)[0] == _schur_lhs_rhs(*tup)[1]
        for tup in (
            (5, 3, -7, 2, -1),
            (5, 3, 2, 2, -1),
            (1, 0, 1, 3, 4),
            (7, -4, 3, -2, 5),
            (-3, 2, -1, 1, -3),
        )
    )

    shift_val = (4 * delta_c3 * (2 * c3 + delta_c3)) if q4_shift_num is None else q4_shift_num
    require_ok(is_strict_int(shift_val), "PT13_SHIFT_INT", "q4_shift_num must be int")
    inv_before = a2 * q4 + 4 * c3 * c3
    inv_after = (a2 * q4 - shift_val) + 4 * (c3 + delta_c3) * (c3 + delta_c3)

    grid_scheme_ok = True
    for sa2, sq4, sc3, sdc3 in ((11, 23, 4, -5), (11, 23, 4, 7), (3, -8, 0, 9), (17, 5, -6, 6)):
        b_v = sa2 * sq4 + 4 * sc3 * sc3
        a_v = (sa2 * sq4 - 4 * sdc3 * (2 * sc3 + sdc3)) + 4 * (sc3 + sdc3) * (sc3 + sdc3)
        grid_scheme_ok = grid_scheme_ok and (b_v == a_v)

    disc_witness = m2sq * b_tilde - kappa * kappa
    pos_disc = 5 * 2 - 3 * 3
    inv_rational = q_new(inv_before, 2 * a2)

    checks = {
        "schur_identity_witness": lhs == rhs,
        "schur_identity_grid": grid_schur_ok,
        "scheme_invariance": inv_before == inv_after,
        "scheme_invariance_grid": grid_scheme_ok,
        "discriminant_sign_separation": disc_witness < 0 and pos_disc > 0,
    }
    _assert_checks("pt13_schur", checks)
    return {
        "epistemic_label": "VERIFIED (exact Z/Q arithmetic)",
        "checks": checks,
        "schur_lhs": lhs,
        "schur_discriminant_witness": disc_witness,
        "scheme_invariant_scaled": inv_before,
        "scheme_invariant_q": q_str(inv_rational),
    }


def verify_app_g_row8(target_num=3476, target_den=1000, l2_terms=4, u3_terms=6):
    """Certify pure-Q enclosure I(0) = 4 - 3*ln(3) + 4*ln(2) >= 19484529637/5604318720 > 3476/1000."""
    for v in (target_num, target_den, l2_terms, u3_terms):
        require_ok(is_strict_int(v), "APP_G_INT_REQUIRED", "expected strict ints")
    require_ok(target_den > 0 and l2_terms >= 1 and u3_terms >= 1, "APP_G_DOMAIN", "positive denominator and term counts required")

    l2 = q_new(0)
    for k in range(l2_terms):
        l2 = l2 + q_new(2, (2 * k + 1) * ipow(3, 2 * k + 1))

    u3_prefix = q_new(0)
    for k in range(u3_terms):
        u3_prefix = u3_prefix + q_new(2, (2 * k + 1) * ipow(2, 2 * k + 1))
    u3_tail = q_new(2, (2 * u3_terms + 1) * ipow(2, 2 * u3_terms + 1)) * q_new(4, 3)
    u3 = u3_prefix + u3_tail

    i0_lb = q_new(4) + 4 * l2 - 3 * u3
    target = q_new(target_num, target_den)
    require_ok(i0_lb > target, "APP_G_ROW8_BOUND_FAIL", "certified lower bound does not exceed target")

    checks = {
        "l2_positive_and_lt_1": q_new(0) < l2 and l2 < q_new(1),
        "u3_gt_1_and_lt_2": q_new(1) < u3 and u3 < q_new(2),
        "i0_lb_exceeds_target": i0_lb > target,
    }
    _assert_checks("app_g_row8", checks)
    return {
        "epistemic_label": "VERIFIED (exact Z/Q arithmetic)",
        "checks": checks,
        "l2_terms": l2_terms,
        "u3_terms": u3_terms,
        "l2_q": q_str(l2),
        "u3_q": q_str(u3),
        "i0_lb_q": q_str(i0_lb),
        "target_q": q_str(target),
    }


def verify_hex_lattice(sign_mn=1, scan_bound=5):
    """Certify hexagonal A_2 Eisenstein lattice norm 4(m^2+mn+n^2) = (2m+n)^2 + 3n^2 >= 0 and exhaustive shells."""
    require_ok(is_strict_int(sign_mn) and is_strict_int(scan_bound), "HEX_INT_REQUIRED", "expected strict ints")
    require_ok(scan_bound >= 4, "HEX_SCAN_BOUND_TOO_SMALL", "scan_bound >= 4 required to enclose all r^2 <= 7 vectors")

    def _hnorm(m, n):
        return m * m + sign_mn * m * n + n * n

    id_ok = all(
        4 * _hnorm(m, n) == (2 * m + n) * (2 * m + n) + 3 * n * n and _hnorm(m, n) >= 0
        for m in range(-scan_bound, scan_bound + 1)
        for n in range(-scan_bound, scan_bound + 1)
    )
    pts = [(1, 0), (1, 1), (2, -1), (-2, 3), (3, 1)]
    mult_ok = all(
        _hnorm(u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])
        == _hnorm(u[0], u[1]) * _hnorm(v[0], v[1])
        for u in pts
        for v in pts
    )

    shells = {"1": 0, "3": 0, "4": 0, "7": 0}
    perimeter_exceeds_7 = True
    for m in range(-scan_bound, scan_bound + 1):
        for n in range(-scan_bound, scan_bound + 1):
            norm_v = _hnorm(m, n)
            if abs(m) == scan_bound or abs(n) == scan_bound:
                perimeter_exceeds_7 = perimeter_exceeds_7 and (norm_v > 7)
            r2_key = str(norm_v)
            if r2_key in shells:
                shells[r2_key] = shells[r2_key] + 1

    bbox_sound = 3 * 4 * 4 > 28 and perimeter_exceeds_7
    checks = {
        "norm_identity": id_ok,
        "eisenstein_mult": mult_ok,
        "bounding_box_complete": bbox_sound,
        "shell_counts": strict_eq(shells, {"1": 6, "3": 6, "4": 6, "7": 12}),
    }
    _assert_checks("hex_lattice", checks)
    return {
        "epistemic_label": "VERIFIED (exact Z/Q arithmetic)",
        "checks": checks,
        "scan_bound": scan_bound,
        "shells": shells,
    }


def verify_cutoff_counterterm(counterterm_q=None, max_j=16):
    """Certify exact -4/3 mode-cutoff counterterm cancellation, telescoping O(1/J) decay, and >= 2/3 omission bias."""
    ct = q_new(-4, 3) if counterterm_q is None else counterterm_q
    require_ok(isinstance(ct, Fraction), "CUTOFF_CT_TYPE", "counterterm_q must be Fraction")
    require_ok(is_strict_int(max_j) and max_j >= 1, "CUTOFF_MAXJ_INVALID", "max_j must be positive int")

    h2 = q_new(30)
    h4 = q_new(-107, 10)
    g2 = q_new(1, 5)
    bare_o4 = h4 + q_new(4, 3) * h2
    renorm_o4 = bare_o4 + ct * h2

    mult_grid_ok = True
    for g2_test in (g2, q_new(1, 3), q_new(2, 7), q_new(-1, 4)):
        kern_prod = (q_new(1) + q_new(4, 3) * g2_test) * (q_new(1) + ct * g2_test)
        mult_grid_ok = mult_grid_ok and (kern_prod == q_new(1) - q_new(16, 9) * g2_test * g2_test)

    s = q_new(0)
    partial_frac_ok = True
    tele_ok = True
    res_ok = True
    omit_floor_ok = True
    for j in range(1, max_j + 1):
        step_term = q_new(4, 3 * j * (j + 1))
        partial_frac = q_new(4, 3) * (q_new(1, j) - q_new(1, j + 1))
        partial_frac_ok = partial_frac_ok and (step_term == partial_frac)
        s = s + step_term
        tele_ok = tele_ok and (s == q_new(4 * j, 3 * (j + 1)))
        res_ok = res_ok and ((s + ct) == q_new(-4, 3 * (j + 1)))
        omit_floor_ok = omit_floor_ok and (s >= q_new(2, 3))

    checks = {
        "additive_cancel": renorm_o4 == h4,
        "mult_kernel_cancel": mult_grid_ok,
        "partial_fraction_step": partial_frac_ok,
        "telescoping": tele_ok,
        "uv_residual_o1j": res_ok,
        "omission_floor": omit_floor_ok,
    }
    _assert_checks("cutoff_counterterm", checks)
    return {
        "epistemic_label": "VERIFIED (exact Z/Q arithmetic)",
        "checks": checks,
        "max_j": max_j,
        "h2_q": q_str(h2),
        "h4_q": q_str(h4),
        "bare_o4_q": q_str(bare_o4),
        "renorm_o4_q": q_str(renorm_o4),
        "g2_q": q_str(g2),
        "counterterm_q": q_str(ct),
        "final_sum_q": q_str(s),
        "final_residual_q": q_str(s + ct),
        "omission_floor_q": "2/3",
    }


def verify_scope_guard(claim_tag):
    """Reject conflated cross-domain transfers and enforce strict allowlist boundaries."""
    require_ok(isinstance(claim_tag, str) and len(claim_tag.strip()) > 0, "SCOPE_TAG_EMPTY", "claim_tag must be non-empty str")
    require_ok(claim_tag not in FORBIDDEN_SCOPE_TAGS, "SCOPE_FORBIDDEN_TRANSFER", f"forbidden cross-domain transfer: {claim_tag}")
    require_ok(claim_tag in ALLOWED_SCOPE_TAGS, "SCOPE_UNRECOGNIZED_TAG", f"unrecognized scope tag: {claim_tag}")
    return {
        "epistemic_label": "VERIFIED (exact policy predicate)",
        "claim_tag": claim_tag,
        "scope_clean": True,
        "rejected_transfers": sorted(FORBIDDEN_SCOPE_TAGS),
    }


# ---------------------------------------------------------------------------
# R5 Adversarial Negative Controls (Every control calls real witness logic)
# ---------------------------------------------------------------------------


def _must_fail(name, fn):
    try:
        fn()
    except SchurHagedornError as exc:
        return {"killed": True, "code": exc.code, "reason": str(exc)}
    raise _make_error("R5_SURVIVED", f"negative control survived: {name}")


def run_r5_negative_controls():
    """Run adversarial negative controls against real verification functions."""
    controls = {}

    controls["r5_eighth_turn_wrong_r4_sign"] = _must_fail(
        "r5_eighth_turn_wrong_r4_sign",
        lambda: verify_eighth_turn(r4_expected_sign=1),
    )

    diag_refl = [[-1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    controls["r5_eighth_turn_diag_reflection_fails_r4"] = _must_fail(
        "r5_eighth_turn_diag_reflection_fails_r4",
        lambda: verify_eighth_turn(r8_mat=diag_refl),
    )

    # P * R8 * P^-1 with P = [[1,1,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]:
    # satisfies M^4 = -I and M^8 = I, but breaks orthogonality and dot products.
    shear_conj_r8 = [
        [1, 0, 0, -1],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
    ]
    controls["r5_eighth_turn_non_orthogonal_shear_conjugate"] = _must_fail(
        "r5_eighth_turn_non_orthogonal_shear_conjugate",
        lambda: verify_eighth_turn(r8_mat=shear_conj_r8),
    )

    controls["r5_zsqrt3_inverse_root_y_2_plus_sqrt3"] = _must_fail(
        "r5_zsqrt3_inverse_root_y_2_plus_sqrt3",
        lambda: verify_zsqrt3_hawking_page(y_h=(2, 1)),
    )

    controls["r5_zsqrt3_non_unit_element"] = _must_fail(
        "r5_zsqrt3_non_unit_element",
        lambda: verify_zsqrt3_hawking_page(y_h=(3, -1), expected_x_h=(12, -6)),
    )

    controls["r5_pt13_uncompensated_scheme_shift"] = _must_fail(
        "r5_pt13_uncompensated_scheme_shift",
        lambda: verify_pt13_schur(q4_shift_num=0),
    )

    controls["r5_app_g_row8_overclaimed_bound"] = _must_fail(
        "r5_app_g_row8_overclaimed_bound",
        lambda: verify_app_g_row8(target_num=3500, target_den=1000),
    )

    controls["r5_hex_lattice_wrong_norm_sign"] = _must_fail(
        "r5_hex_lattice_wrong_norm_sign",
        lambda: verify_hex_lattice(sign_mn=-1),
    )

    controls["r5_cutoff_omit_four_thirds_counterterm"] = _must_fail(
        "r5_cutoff_omit_four_thirds_counterterm",
        lambda: verify_cutoff_counterterm(counterterm_q=q_new(0)),
    )

    controls["r5_cutoff_wrong_counterterm_coeff"] = _must_fail(
        "r5_cutoff_wrong_counterterm_coeff",
        lambda: verify_cutoff_counterterm(counterterm_q=q_new(-1, 3)),
    )

    controls["r5_scope_guard_al_farisi_smuggle"] = _must_fail(
        "r5_scope_guard_al_farisi_smuggle",
        lambda: verify_scope_guard("al_farisi_rainbow_4_3_isomorphic_to_coulomb"),
    )

    controls["r5_scope_guard_virasoro_transfer"] = _must_fail(
        "r5_scope_guard_virasoro_transfer",
        lambda: verify_scope_guard("virasoro_strip_direct_transfer_d8"),
    )

    controls["r5_scope_guard_unknown_tag"] = _must_fail(
        "r5_scope_guard_unknown_tag",
        lambda: verify_scope_guard("unverified_cross_domain_claim"),
    )

    killed = sum(1 for item in controls.values() if item["killed"])
    total = len(controls)
    survived = total - killed
    require_ok(killed == total and survived == 0, "R5_INCOMPLETE_KILLS", f"expected all {total} killed, got {killed}")
    return {
        "epistemic_label": "VERIFIED (exact Z/Q tamper-refusal controls)",
        "total": total,
        "killed": killed,
        "survived": survived,
        "controls": controls,
    }


# ---------------------------------------------------------------------------
# Certificate Assembly, Validation, Docs Parity & CLI
# ---------------------------------------------------------------------------


def evaluate_checks(witnesses, r5, ast_hygiene, repo_hygiene):
    """Derive all top-level checks from freshly computed results; overall_passed is all(checks)."""
    v_ast = ast_hygiene["verifier_py"]
    t_ast = ast_hygiene["test_py"]
    ast_v_ok = (
        v_ast["float_consts"] == 0
        and v_ast["complex_consts"] == 0
        and v_ast["divs"] == 0
        and v_ast["pows"] == 0
        and v_ast["asserts"] == 0
        and v_ast["ann_assigns"] == 0
        and v_ast["named_exprs"] == 0
        and len(v_ast["banned_imports"]) == 0
        and len(v_ast["banned_calls"]) == 0
    )
    ast_t_ok = (
        t_ast["float_consts"] == 0
        and t_ast["complex_consts"] == 0
        and t_ast["divs"] == 0
        and t_ast["pows"] == 0
        and t_ast["asserts"] == 0
        and t_ast["ann_assigns"] == 0
        and t_ast["named_exprs"] == 0
        and len(t_ast["banned_imports"]) == 0
        and len(t_ast["banned_calls"]) == 0
    )
    repo_ok = (
        repo_hygiene["crlf_count"] == 0
        and repo_hygiene["pycache_count"] == 0
        and repo_hygiene["symlink_count"] == 0
        and repo_hygiene["non_regular_count"] == 0
        and repo_hygiene["bad_ext_count"] == 0
        and repo_hygiene["elf_count"] == 0
        and repo_hygiene["leak_count"] == 0
        and repo_hygiene["internal_id_count"] == 0
    )

    r8 = witnesses["eighth_turn"]
    hp = witnesses["hawking_page_zsqrt3"]
    pt13 = witnesses["pt13_schur"]
    ag = witnesses["app_g_row8"]
    hx = witnesses["hex_a2_lattice"]
    ct = witnesses["cutoff_counterterm"]
    sg = witnesses["scope_guard"]

    return {
        "ast_verifier_pure_zq_clean": ast_v_ok,
        "ast_test_suite_pure_zq_clean": ast_t_ok,
        "repo_hygiene_zero_findings": repo_ok,
        "eighth_turn_r4_neg_id_and_r8_id": all(r8["checks"].values()) and r8["minimal_order"] == 8,
        "zsqrt3_hagedorn_z_eq_1_and_q4a": all(hp["checks"].values()) and strict_eq(hp["x_h"], [7, -4]),
        "pt13_schur_scheme_invariance_317": all(pt13["checks"].values()) and pt13["scheme_invariant_scaled"] == 317,
        "app_g_row8_lower_bound_enclosed": all(ag["checks"].values()) and ag["i0_lb_q"] == "19484529637/5604318720",
        "hex_a2_lattice_shells_complete": all(hx["checks"].values()) and strict_eq(hx["shells"], {"1": 6, "3": 6, "4": 6, "7": 12}),
        "cutoff_counterterm_minus_4_3_and_res_minus_4_51": all(ct["checks"].values()) and ct["final_residual_q"] == "-4/51",
        "scope_guard_clean": sg["scope_clean"] is True,
        "r5_all_negative_controls_killed": r5["killed"] == r5["total"] and r5["survived"] == 0 and r5["killed"] == 13,
    }


def assemble_certificate(witnesses, r5, ast_hygiene, repo_hygiene):
    """Seal computed results with derived checks and SHA-256 chain. overall_passed is derived."""
    checks = evaluate_checks(witnesses, r5, ast_hygiene, repo_hygiene)
    core = {
        "schema_version": SCHEMA_VERSION,
        "study_slug": "schur-hagedorn-cutoff-counterterm",
        "execution_profile": "cpu_only_pure_z_q_stdlib",
        "arithmetic_scope_note": (
            "All mathematical witnesses, checks, and tamper-refusal controls use pure int "
            "and fractions.Fraction arithmetic only (0 floats, 0 ast.Div, 0 ast.Pow, "
            "0 bare asserts). Epistemic scope: VERIFIED (exact Z/Q arithmetic) for all "
            "witnesses; no Lean kernel execution or empirical dataset claim is bundled here."
        ),
        "epistemic_labels": {
            "eighth_turn": "VERIFIED (exact Z/Q arithmetic)",
            "hawking_page_zsqrt3": "VERIFIED (exact Z/Q arithmetic)",
            "pt13_schur": "VERIFIED (exact Z/Q arithmetic)",
            "app_g_row8": "VERIFIED (exact Z/Q arithmetic)",
            "hex_a2_lattice": "VERIFIED (exact Z/Q arithmetic)",
            "cutoff_counterterm": "VERIFIED (exact Z/Q arithmetic)",
            "scope_guard": "VERIFIED (exact policy predicate)",
            "r5_negative_controls": "VERIFIED (exact Z/Q tamper-refusal controls)",
        },
        "witnesses": witnesses,
        "r5_negative_controls": r5,
        "ast_hygiene": ast_hygiene,
        "repo_hygiene": repo_hygiene,
        "checks": checks,
        "overall_passed": all(checks.values()),
    }
    validate_strict_json_tree(core, "certificate_core", 0)
    payload_sha = sha256_bytes(canonical_json_bytes(core))
    sealed = dict(core)
    sealed["payload_sha256"] = payload_sha
    sealed["certificate_sha256"] = sha256_bytes(canonical_json_bytes(sealed))
    return sealed


def build_certificate(root=STUDY_DIR):
    """Compute all exact witnesses, AST/hygiene scans, and R5 controls; refuse on any failure."""
    root_path = Path(root)
    verifier_ast = scan_python_ast_hygiene(root_path.joinpath("verify_schur_hagedorn.py"))
    test_ast = scan_python_ast_hygiene(root_path.joinpath("test_schur_hagedorn.py"))
    ast_hygiene = {"verifier_py": verifier_ast, "test_py": test_ast}
    repo_hygiene = scan_study_hygiene(root_path)

    witnesses = {
        "eighth_turn": verify_eighth_turn(),
        "hawking_page_zsqrt3": verify_zsqrt3_hawking_page(),
        "pt13_schur": verify_pt13_schur(),
        "app_g_row8": verify_app_g_row8(),
        "hex_a2_lattice": verify_hex_lattice(),
        "cutoff_counterterm": verify_cutoff_counterterm(),
        "scope_guard": verify_scope_guard("truncated_basis_symmetry_defect_abstract_analogy"),
    }
    r5 = run_r5_negative_controls()
    sealed = assemble_certificate(witnesses, r5, ast_hygiene, repo_hygiene)
    failed = sorted(k for k, ok in sealed["checks"].items() if not ok)
    require_ok(not failed, "CHECKS_FAILED", "failed checks: " + ", ".join(failed))
    return sealed


def validate_certificate(cert, root=STUDY_DIR):
    """Validate certificate schema, SHA-256 chain, derived overall_passed, and fresh recomputation parity."""
    require_ok(isinstance(cert, dict), "CERT_TYPE", "certificate must be a JSON object")
    validate_strict_json_tree(cert, "certificate", 0)
    require_ok(cert.get("schema_version") == SCHEMA_VERSION, "CERT_SCHEMA", "schema_version mismatch")

    checks = cert.get("checks")
    require_ok(
        isinstance(checks, dict) and bool(checks) and all(isinstance(v, bool) for v in checks.values()),
        "CERT_CHECKS",
        "checks must be a non-empty object of booleans",
    )
    require_ok(
        cert.get("overall_passed") is all(checks.values()),
        "CERT_OVERALL_DERIVE",
        "overall_passed does not equal all(checks)",
    )
    require_ok(cert.get("overall_passed") is True, "CERT_OVERALL", "overall_passed must be True")

    payload_sha = cert.get("payload_sha256")
    cert_sha = cert.get("certificate_sha256")
    require_ok(is_hex64(payload_sha), "CERT_PAYLOAD_HEX", "payload_sha256 must be 64-hex")
    require_ok(is_hex64(cert_sha), "CERT_CERT_HEX", "certificate_sha256 must be 64-hex")

    unsigned = {k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")}
    require_ok(
        payload_sha == sha256_bytes(canonical_json_bytes(unsigned)),
        "CERT_PAYLOAD_SHA",
        "payload_sha256 mismatch",
    )
    with_payload = dict(unsigned)
    with_payload["payload_sha256"] = payload_sha
    require_ok(
        cert_sha == sha256_bytes(canonical_json_bytes(with_payload)),
        "CERT_CERT_SHA",
        "certificate_sha256 mismatch",
    )

    recomputed = build_certificate(root=root)
    require_ok(
        canonical_json_bytes(cert) == canonical_json_bytes(recomputed),
        "CERT_DRIFT",
        "on-disk certificate diverges from fresh deterministic recomputation",
    )


def format_canonical_certificate_json(cert):
    """Canonical pretty-printed LF JSON representation."""
    return json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"


def verify_docs_parity(cert, report_text, readme_text):
    """Verify REPORT.md and README.md accurately match computed certificate values and VERIFIED labels."""
    w = cert["witnesses"]
    r8 = w["eighth_turn"]
    hp = w["hawking_page_zsqrt3"]
    pt13 = w["pt13_schur"]
    ag = w["app_g_row8"]
    hx = w["hex_a2_lattice"]
    ct = w["cutoff_counterterm"]
    r5 = cert["r5_negative_controls"]

    required_tokens = (
        "VERIFIED (exact Z/Q arithmetic)",
        cert["certificate_sha256"],
        cert["payload_sha256"],
        str(r8["z2_r4_scale"]),
        str(r8["z2_r8_scale"]),
        str(hp["sqrt3_scaled_1e6"]),
        hp["y_lo_q"],
        hp["y_hi_q"],
        hp["q4a_lo_q"],
        hp["q4a_hi_q"],
        str(pt13["scheme_invariant_scaled"]),
        pt13["scheme_invariant_q"],
        str(pt13["schur_lhs"]),
        str(pt13["schur_discriminant_witness"]),
        ag["l2_q"],
        ag["u3_q"],
        ag["i0_lb_q"],
        ag["target_q"],
        ct["counterterm_q"],
        ct["final_sum_q"],
        ct["final_residual_q"],
        ct["omission_floor_q"],
        ct["bare_o4_q"],
        ct["renorm_o4_q"],
        f"{r5['killed']}/{r5['total']}",
    )
    for tok in required_tokens:
        require_ok(tok in report_text, "REPORT_NUMBER_MISMATCH", f"REPORT.md missing computed token: {tok}")

    readme_required = (
        "VERIFIED (exact Z/Q arithmetic)",
        cert["certificate_sha256"],
        str(pt13["scheme_invariant_scaled"]),
        ag["i0_lb_q"],
        ct["counterterm_q"],
        ct["final_residual_q"],
        ct["omission_floor_q"],
        f"{r5['killed']}/{r5['total']}",
    )
    for tok in readme_required:
        require_ok(tok in readme_text, "README_NUMBER_MISMATCH", f"README.md missing computed token: {tok}")

    for shell_k, shell_cnt in hx["shells"].items():
        shell_phrase = f"`{shell_k}`: `{shell_cnt}`"
        require_ok(shell_phrase in report_text, "REPORT_SHELL_MISMATCH", f"REPORT.md missing A_2 shell {shell_phrase}")
    return True


def check_certificate_file(cert_path, root=STUDY_DIR, check_docs=False):
    """Read strict JSON certificate, validate schema/hashes/recomputation, and optionally verify docs parity."""
    raw_text = read_strict_utf8_text(Path(cert_path))
    loaded = strict_json_loads(raw_text)
    validate_certificate(loaded, root=root)
    require_ok(raw_text == format_canonical_certificate_json(loaded), "CERT_FORMAT", "certificate JSON formatting is not canonical")
    if check_docs:
        report_text = read_strict_utf8_text(Path(root).joinpath("REPORT.md"))
        readme_text = read_strict_utf8_text(Path(root).joinpath("README.md"))
        verify_docs_parity(loaded, report_text, readme_text)
    return loaded


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    known_flags = {"--check", "--write", "--json", "--no-docs-check"}
    cert_path = DEFAULT_CERT_PATH
    i = 0
    write_mode = False
    check_mode = False
    json_mode = False
    check_docs = True
    try:
        while i < len(args):
            arg = args[i]
            if arg == "--write":
                write_mode = True
            elif arg == "--check":
                check_mode = True
            elif arg == "--json":
                json_mode = True
            elif arg == "--no-docs-check":
                check_docs = False
            elif arg == "--cert-path":
                require_ok(i + 1 < len(args), "CLI_ARG_MISSING", "--cert-path requires a value")
                cert_path = Path(args[i + 1])
                check_docs = False
                i = i + 1
            elif arg in known_flags:
                pass
            else:
                sys.stderr.write(f"FAIL CLI_UNKNOWN_ARG: unknown argument {arg}\n")
                return 2
            i = i + 1

        if sum((1 if write_mode else 0, 1 if check_mode else 0, 1 if json_mode else 0)) > 1:
            sys.stderr.write("FAIL CLI_CONFLICTING_MODES: choose at most one of --check, --write, --json\n")
            return 2

        if write_mode:
            require_ok(not os.path.islink(cert_path), "UNSAFE_FILE", f"refusing symlink target: {cert_path.name}")
            cert = build_certificate(root=STUDY_DIR)
            formatted = format_canonical_certificate_json(cert)
            validate_certificate(strict_json_loads(formatted), root=STUDY_DIR)
            with open(cert_path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(formatted)
            print(f"WROTE {cert_path.name} certificate_sha256={cert['certificate_sha256']}")
            return 0
        if json_mode:
            cert = build_certificate(root=STUDY_DIR)
            sys.stdout.write(format_canonical_certificate_json(cert))
            return 0
        cert = check_certificate_file(cert_path, root=STUDY_DIR, check_docs=check_docs)
        print(f"PASS {cert_path.name} certificate_sha256={cert['certificate_sha256']}")
        return 0
    except SchurHagedornError as exc:
        sys.stderr.write(f"FAIL {exc.code}: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
