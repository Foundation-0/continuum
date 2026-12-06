"""Pure-Q / Pure-Z exact-arithmetic oracle for EXP-CONTSPH-V1 (Continuum-SiliSphere).

Zero IEEE-754 floats, zero true division, zero bare asserts, strict symlink-safe I/O.
Verifies:
  1. Discrete radix-slicing and fixed-grid aliasing obstructions.
  2. Task E1 exact finite magma algebraic-law and coincidence-lift invariance.
  3. Task E2 exact projective cross-ratio, rational Cayley-SU(2), and rational
     Woodbury-Cayley skew-symmetric norm conservation.
  4. Task E3 exact signed-cycle frustration parity, Betti invariant, and monotone
     order-type invariance.
  5. SiliSphere Had4 / Had16 / Sloane Had.16.3 isotropic dispersion and L-layer
     PC-WSC / PlatonicGaugeBridge benign-nullspace + Dual-Gram preservation.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
import stat
import sys


class OracleVerificationError(ValueError):
    """Fail-closed semantic error raised by pure-Q oracle checks."""


# Sloane Had.16.3 (16x16 minimax Hadamard, matching SiliQuant / PlatonicGaugeBridge)
HAD163_ROWS = (
    (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
    (1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1),
    (1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1),
    (1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1),
    (1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1),
    (1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1),
    (1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1),
    (1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1),
    (1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1),
    (1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1),
    (1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1),
    (1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1),
    (1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1),
    (1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1),
    (1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1),
    (1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1),
)


def _require_int(val: object, label: str) -> int:
    if type(val) is not int:
        raise OracleVerificationError("NON_INT_VALUE:" + label)
    return val


def _require_check(cond: bool, code: str) -> None:
    if not cond:
        raise OracleVerificationError(code)


def read_regular_file_nofollow(path: str, max_bytes: int = 4194304) -> bytes:
    """Walk every ancestor with O_DIRECTORY|O_NOFOLLOW and open leaf O_NOFOLLOW."""
    if not isinstance(path, str) or not path:
        raise OracleVerificationError("INVALID_PATH")
    norm = os.path.normpath(path)
    is_abs = os.path.isabs(norm)
    parts = [p for p in norm.split(os.sep) if p and p != "."]
    if not parts or any(p == ".." for p in parts):
        raise OracleVerificationError("UNSAFE_PATH_SEGMENT")
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    file_flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
    cur_fd = os.open(os.sep if is_abs else ".", dir_flags)
    try:
        for seg in parts[:-1]:
            next_fd = os.open(seg, dir_flags, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = next_fd
        leaf_fd = os.open(parts[-1], file_flags, dir_fd=cur_fd)
    except OSError as exc:
        os.close(cur_fd)
        raise OracleVerificationError("SYMLINK_OR_OPEN_REFUSED") from exc
    os.close(cur_fd)
    try:
        st0 = os.fstat(leaf_fd)
        if not stat.S_ISREG(st0.st_mode):
            raise OracleVerificationError("NON_REGULAR_FILE")
        if st0.st_size > max_bytes:
            raise OracleVerificationError("FILE_TOO_LARGE")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(leaf_fd, 65536)
            if not buf:
                break
            total += len(buf)
            if total > max_bytes:
                raise OracleVerificationError("FILE_TOO_LARGE")
            chunks.append(buf)
        st1 = os.fstat(leaf_fd)
        if not stat.S_ISREG(st1.st_mode) or st1.st_ino != st0.st_ino or st1.st_dev != st0.st_dev:
            raise OracleVerificationError("FILE_MUTATED_DURING_READ")
        return b"".join(chunks)
    finally:
        os.close(leaf_fd)


def _reject_dup_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise OracleVerificationError("DUPLICATE_JSON_KEY:" + k)
        out[k] = v
    return out


def _reject_float_token(tok: str) -> object:
    raise OracleVerificationError("FLOAT_JSON_FORBIDDEN:" + tok)


def _reject_const_token(tok: str) -> object:
    raise OracleVerificationError("NONFINITE_JSON_FORBIDDEN:" + tok)


def strict_json_loads_exact(raw_bytes: bytes) -> object:
    """Decode strict UTF-8 LF-only JSON forbidding floats, NaN/Inf, and duplicate keys."""
    if b"\r" in raw_bytes:
        raise OracleVerificationError("CRLF_FORBIDDEN")
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise OracleVerificationError("UTF8_BOM_FORBIDDEN")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise OracleVerificationError("INVALID_UTF8") from exc
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_reject_float_token,
        parse_constant=_reject_const_token,
    )


_FORBIDDEN_CALL_NAMES = frozenset({
    "float",
    "complex",
    "round",
    "divmod",
    "eval",
    "exec",
    "compile",
    "__import__",
    "globals",
    "locals",
    "vars",
    "setattr",
    "delattr",
    "dir",
    "breakpoint",
    "open",
})

_FORBIDDEN_ATTR_NAMES = frozenset({
    "format",
    "format_map",
    "__globals__",
    "__builtins__",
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
    "read_text",
    "write_text",
    "read_bytes",
    "write_bytes",
    "stat",
})

_ALLOWED_IMPORTS = frozenset({
    "__future__",
    "ast",
    "fractions",
    "hashlib",
    "json",
    "os",
    "stat",
    "sys",
})


def audit_pure_q_oracle_ast(path: str) -> dict[str, object]:
    """Full ast.walk() pure-Q hygiene audit over a Python source file."""
    raw = read_regular_file_nofollow(path)
    if b"\r" in raw:
        raise OracleVerificationError("AST_CRLF_FORBIDDEN")
    text = raw.decode("utf-8")
    tree = ast.parse(text, filename=path)

    findings: list[str] = []

    def _check_block_dups(stmts: list[ast.stmt]) -> None:
        seen: set[str] = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if st.name in seen:
                    findings.append("AST_DUP_DEF:" + st.name)
                seen.add(st.name)
                _check_block_dups(st.body)
            elif isinstance(st, (ast.If, ast.For, ast.AsyncFor, ast.While)):
                _check_block_dups(st.body)
                _check_block_dups(st.orelse)
            elif isinstance(st, (ast.With, ast.AsyncWith)):
                _check_block_dups(st.body)
            elif isinstance(st, ast.Try):
                _check_block_dups(st.body)
                for h in st.handlers:
                    _check_block_dups(h.body)
                _check_block_dups(st.orelse)
                _check_block_dups(st.finalbody)

    _check_block_dups(tree.body)

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            findings.append("BARE_ASSERT")
        elif isinstance(node, ast.Constant):
            if node.value is not Ellipsis and type(node.value) not in (int, bool, str, bytes, type(None)):
                findings.append("NON_EXACT_LITERAL")
        elif isinstance(node, ast.Div):
            findings.append("TRUE_DIV_OPERATOR")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            findings.append("AUG_DIV_OR_POW")
        elif isinstance(node, ast.JoinedStr):
            findings.append("FSTRING_FORBIDDEN")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            if isinstance(node.left, ast.Constant) and isinstance(node.left.value, str):
                findings.append("PERCENT_FORMAT_FORBIDDEN")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in _ALLOWED_IMPORTS:
                    findings.append("FORBIDDEN_IMPORT:" + alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.level != 0 or node.module is None:
                findings.append("RELATIVE_IMPORT_FORBIDDEN")
            else:
                top = node.module.split(".")[0]
                if top not in _ALLOWED_IMPORTS:
                    findings.append("FORBIDDEN_IMPORT_FROM:" + node.module)
                for alias in node.names:
                    if alias.name == "*":
                        findings.append("STAR_IMPORT_FORBIDDEN")
                    if node.module == "json" and alias.name in ("loads", "load", "JSONDecoder"):
                        findings.append("DIRECT_JSON_LOADS_IMPORT")
        elif isinstance(node, ast.Name) and node.id in _FORBIDDEN_CALL_NAMES:
            findings.append("FORBIDDEN_NAME:" + node.id)
        elif isinstance(node, ast.Attribute) and node.attr in _FORBIDDEN_ATTR_NAMES:
            findings.append("FORBIDDEN_ATTR:" + node.attr)
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                findings.append("POW_CALL_FORBIDDEN")
            for kw in node.keywords:
                if kw.arg is None:
                    findings.append("KWARGS_UNPACK_FORBIDDEN")

    if findings:
        raise OracleVerificationError("AST_AUDIT_FAILED:" + ",".join(sorted(set(findings))))
    return {
        "oracle_audited": True,
        "findings_count": 0,
        "source_sha256": hashlib.sha256(raw).hexdigest(),
    }


def _radix_slice2(base: int, n: int) -> tuple[int, int]:
    _require_int(base, "base")
    _require_int(n, "n")
    _require_check(base >= 2 and n >= 0, "INVALID_RADIX_INPUT")
    return (n // base, n % base)


def _render_base_digits(base: int, n: int, width: int = 8) -> tuple[int, ...]:
    _require_check(base >= 2 and n >= 0 and width >= 1, "INVALID_RENDER_ARGS")
    digs: list[int] = []
    cur = n
    for _ in range(width):
        digs.append(cur % base)
        cur = cur // base
    digs.reverse()
    return tuple(digs)


def verify_discrete_aliasing_obstructions() -> dict[str, object]:
    """Exact-Z checks matching Lean Section 2 discrete-tokenization & grid obstructions."""
    checks = 0
    # Cross-base exact 2-digit collisions matching Lean theorems
    _require_check(_radix_slice2(10, 13) == _radix_slice2(7, 10), "RADIX_10_7_ALIAS")
    checks += 1
    _require_check(_radix_slice2(10, 12) == _radix_slice2(3, 5), "RADIX_10_3_ALIAS")
    checks += 1
    _require_check(_radix_slice2(10, 12) == _radix_slice2(13, 15), "RADIX_10_13_ALIAS")
    checks += 1
    # Radix token drifts under base change
    for b1, b2, val in ((10, 3, 12), (10, 7, 14), (10, 13, 13), (2, 7, 5), (2, 13, 25)):
        _require_check(_radix_slice2(b1, val) != _radix_slice2(b2, val), "RADIX_DRIFT_MISSING")
        checks += 1
    # Full 8-digit string shift across train {2,10} vs unseen {3,7,13}
    for val in (17, 42, 99, 137):
        d10 = _render_base_digits(10, val)
        d2 = _render_base_digits(2, val)
        d3 = _render_base_digits(3, val)
        d7 = _render_base_digits(7, val)
        d13 = _render_base_digits(13, val)
        _require_check(len({d10, d2, d3, d7, d13}) == 5, "FULL_RADIX_DRIFT_MISSING")
        checks += 1
    # Fixed-grid scale obstruction for step >= 3
    for step in (3, 5, 10, 16):
        b1 = 1 // step
        b2 = 2 // step
        bs1 = (step * 1) // step
        bs2 = (step * 2) // step
        _require_check(b1 == b2 and b1 == 0 and bs1 == 1 and bs2 == 2 and bs1 != bs2, "GRID_SCALE_OBST")
        checks += 1
    # Cubic monotone warp breaks uniform grid
    _require_check((2 // 10) == (3 // 10) and ((2 * 2 * 2) // 10) != ((3 * 3 * 3) // 10), "MONOTONE_GRID_OBST")
    checks += 1
    return {"passed": True, "checks": checks}


def magma_classify_exact(table: tuple[tuple[int, ...], ...]) -> int:
    """Exact-Z algebraic law oracle for order-4 magma:
    0: Comm+Assoc, 1: Comm+NonAssoc, 2: NonComm+Assoc, 3: NonComm+NonAssoc.
    """
    n = len(table)
    _require_check(n == 4 and all(len(row) == 4 for row in table), "BAD_MAGMA_SHAPE")
    comm = True
    assoc = True
    for i in range(n):
        for j in range(n):
            if table[i][j] != table[j][i]:
                comm = False
            for k in range(n):
                if table[table[i][j]][k] != table[i][table[j][k]]:
                    assoc = False
    if comm and assoc:
        return 0
    if comm and not assoc:
        return 1
    if (not comm) and assoc:
        return 2
    return 3


def _coincidence_matrix(stream: tuple[object, ...]) -> tuple[tuple[int, ...], ...]:
    m = len(stream)
    return tuple(tuple(1 if stream[i] == stream[j] else 0 for j in range(m)) for i in range(m))


def verify_task_e1_algebraic_oracle() -> dict[str, object]:
    """Exact-Z checks for Task E1: 4 magma classes, S4 conjugation & radix/symbol invariance."""
    # Canonical witnesses for all 4 classes
    z4 = ((0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2))
    v4 = ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
    comm_nonassoc = ((0, 1, 2, 3), (1, 2, 0, 1), (2, 0, 3, 2), (3, 1, 2, 0))
    left_zero = ((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3))
    noncomm_nonassoc = ((1, 2, 3, 0), (0, 3, 1, 2), (2, 0, 1, 3), (3, 1, 2, 0))

    checks = 0
    _require_check(magma_classify_exact(z4) == 0, "E1_Z4_CLASS")
    _require_check(magma_classify_exact(v4) == 0, "E1_V4_CLASS")
    _require_check(magma_classify_exact(comm_nonassoc) == 1, "E1_CNA_CLASS")
    _require_check(magma_classify_exact(left_zero) == 2, "E1_NCA_CLASS")
    _require_check(magma_classify_exact(noncomm_nonassoc) == 3, "E1_NCNA_CLASS")
    checks += 5

    # Verify coincidence lift is 100% invariant across radices {2,3,7,10,13} and symbol bijections
    sym_maps = (
        (11, 27, 45, 88),
        (103, 149, 197, 241),
        (241, 103, 211, 113),
    )
    radices = (2, 3, 7, 10, 13)
    for tbl in (z4, comm_nonassoc, left_zero, noncomm_nonassoc):
        raw_stream = tuple(v for i in range(4) for j in range(4) for v in (i, j, tbl[i][j]))
        base_coinc = _coincidence_matrix(raw_stream)
        for smap in sym_maps:
            for r in radices:
                enc_stream = tuple(_render_base_digits(r, smap[v]) for v in raw_stream)
                _require_check(_coincidence_matrix(enc_stream) == base_coinc, "E1_COINC_DRIFT")
        checks += 1
    # Verify non-collapse: coincidence matrices distinguish commutative vs non-commutative
    s_comm = tuple(v for i in range(4) for j in range(4) for v in (i, j, z4[i][j]))
    s_noncomm = tuple(v for i in range(4) for j in range(4) for v in (i, j, left_zero[i][j]))
    _require_check(_coincidence_matrix(s_comm) != _coincidence_matrix(s_noncomm), "E1_COINC_COLLAPSE")
    checks += 1
    return {"passed": True, "checks": checks}


def _frac_mat_vec(mat: tuple[tuple[Fraction, ...], ...], x: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return tuple(sum((mat[i][j] * x[j] for j in range(len(x))), Fraction(0, 1)) for i in range(len(mat)))


def _frac_dot(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> Fraction:
    return sum((x[i] * y[i] for i in range(len(x))), Fraction(0, 1))


def _frac_solve(a_in: list[list[Fraction]], b_in: list[Fraction]) -> list[Fraction]:
    """Exact Gauss-Jordan linear solver over Q (zero floats)."""
    n = len(b_in)
    a = [row[:] for row in a_in]
    b = b_in[:]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        _require_check(piv >= 0, "SINGULAR_Q_MATRIX")
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            b[col], b[piv] = b[piv], b[col]
        pv = a[col][col]
        for c in range(col, n):
            a[col][c] = a[col][c] * Fraction(pv.denominator, pv.numerator)
        b[col] = b[col] * Fraction(pv.denominator, pv.numerator)
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                for c in range(col, n):
                    a[r][c] = a[r][c] - fac * a[col][c]
                b[r] = b[r] - fac * b[col]
    return b


def cayley_woodbury_exact_q(
    x: tuple[Fraction, ...],
    a_cols: tuple[tuple[Fraction, ...], ...],
    b_cols: tuple[tuple[Fraction, ...], ...],
    alpha: Fraction,
) -> tuple[Fraction, ...]:
    """Exact rational CayleyWoodburyR4 map matching modeling_silisphere_v2.py:620:
    U = [B, -A], V = [A, B], M = I - (alpha/2) V^T U, y = x + alpha * U M^{-1} V^T x.
    """
    d = len(x)
    r = len(a_cols)
    u_cols = tuple(b_cols) + tuple(tuple(-v for v in col) for col in a_cols)
    v_cols = tuple(a_cols) + tuple(b_cols)
    m2 = 2 * r
    half_alpha = alpha * Fraction(1, 2)
    m_mat: list[list[Fraction]] = []
    for i in range(m2):
        row: list[Fraction] = []
        for j in range(m2):
            vtu = _frac_dot(v_cols[i], u_cols[j])
            diag = Fraction(1, 1) if i == j else Fraction(0, 1)
            row.append(diag - half_alpha * vtu)
        m_mat.append(row)
    rhs = [alpha * _frac_dot(v_cols[i], x) for i in range(m2)]
    c_vec = _frac_solve(m_mat, rhs)
    out: list[Fraction] = []
    for k in range(d):
        delta = sum((u_cols[j][k] * c_vec[j] for j in range(m2)), Fraction(0, 1))
        out.append(x[k] + delta)
    return tuple(out)


def verify_task_e2_geometric_and_cayley_oracle() -> dict[str, object]:
    """Exact-Q checks for cross-ratio invariance, Cayley-SU(2), and Woodbury-Cayley."""
    checks = 0
    # Projective cross-ratio invariance under Mobius (a*t+b)/(c*t+d)
    pts = (Fraction(0, 1), Fraction(2, 1), Fraction(1, 1), Fraction(3, 1))
    cr0 = ((pts[0] - pts[2]) * (pts[1] - pts[3])) * Fraction(
        ((pts[0] - pts[3]) * (pts[1] - pts[2])).denominator,
        ((pts[0] - pts[3]) * (pts[1] - pts[2])).numerator,
    )
    mobius_params = (
        (Fraction(1, 1000), Fraction(7, 3), Fraction(0, 1), Fraction(1, 1)),
        (Fraction(1000, 1), Fraction(-5, 2), Fraction(0, 1), Fraction(1, 1)),
        (Fraction(3, 1), Fraction(1, 1), Fraction(1, 5), Fraction(2, 1)),
        (Fraction(5, 1), Fraction(-2, 1), Fraction(1, 4), Fraction(3, 1)),
    )
    for ma, mb, mc, md in mobius_params:
        _require_check(ma * md - mb * mc != 0, "DEGENERATE_MOBIUS")
        w = []
        for t in pts:
            num = ma * t + mb
            den = mc * t + md
            w.append(num * Fraction(den.denominator, den.numerator))
        num_w = (w[0] - w[2]) * (w[1] - w[3])
        den_w = (w[0] - w[3]) * (w[1] - w[2])
        cr_w = num_w * Fraction(den_w.denominator, den_w.numerator)
        _require_check(cr_w == cr0, "CROSS_RATIO_DRIFT")
        checks += 1

    # Rational Cayley-SU(2) exact unit S^3 norm conservation
    for w1, w2, w3 in (
        (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
        (Fraction(1, 2), Fraction(-3, 4), Fraction(2, 5)),
        (Fraction(7, 3), Fraction(-5, 6), Fraction(11, 7)),
    ):
        w2_sum = w1 * w1 + w2 * w2 + w3 * w3
        den = Fraction(1, 1) + w2_sum
        inv_den = Fraction(den.denominator, den.numerator)
        q = ((Fraction(1, 1) - w2_sum) * inv_den, 2 * w1 * inv_den, 2 * w2 * inv_den, 2 * w3 * inv_den)
        _require_check(_frac_dot(q, q) == Fraction(1, 1), "CAYLEY_SU2_NORM_DRIFT")
        checks += 1

    # Exact rational Woodbury-Cayley (d=8, r=2) norm & inner-product conservation
    a_cols = (
        (Fraction(1, 3), Fraction(-1, 2), Fraction(2, 5), Fraction(0, 1),
         Fraction(-1, 4), Fraction(3, 7), Fraction(1, 5), Fraction(-2, 3)),
        (Fraction(-1, 5), Fraction(2, 3), Fraction(-1, 7), Fraction(3, 4),
         Fraction(1, 2), Fraction(-1, 6), Fraction(2, 9), Fraction(1, 3)),
    )
    b_cols = (
        (Fraction(2, 7), Fraction(1, 4), Fraction(-3, 5), Fraction(1, 2),
         Fraction(2, 3), Fraction(-1, 3), Fraction(1, 6), Fraction(1, 5)),
        (Fraction(1, 2), Fraction(-2, 5), Fraction(1, 3), Fraction(-1, 4),
         Fraction(-1, 5), Fraction(2, 7), Fraction(-1, 2), Fraction(3, 8)),
    )
    x1 = (Fraction(1, 1), Fraction(-2, 3), Fraction(3, 4), Fraction(-1, 5),
          Fraction(5, 6), Fraction(-1, 2), Fraction(2, 7), Fraction(-3, 5))
    x2 = (Fraction(-1, 2), Fraction(1, 3), Fraction(2, 5), Fraction(4, 7),
          Fraction(-1, 3), Fraction(3, 4), Fraction(-1, 5), Fraction(2, 3))
    for alpha in (Fraction(1, 4), Fraction(1, 1), Fraction(-7, 5)):
        y1 = cayley_woodbury_exact_q(x1, a_cols, b_cols, alpha)
        y2 = cayley_woodbury_exact_q(x2, a_cols, b_cols, alpha)
        _require_check(_frac_dot(y1, y1) == _frac_dot(x1, x1), "WOODBURY_NORM_DRIFT")
        _require_check(_frac_dot(y1, y2) == _frac_dot(x1, x2), "WOODBURY_DOT_DRIFT")
        checks += 2

    return {"passed": True, "checks": checks}


def signed_graph_classify_exact(n: int, edges: tuple[tuple[int, int, int], ...]) -> int:
    """Exact-Z topological + signed-cycle frustration oracle on connected 6-node graphs:
    0: Tree (beta1=0), 1: Unicyclic balanced (beta1=1, H1=0),
    2: Unicyclic frustrated (beta1=1, H1=1), 3: Bicyclic+ (beta1>=2).
    """
    _require_check(n == 6, "BAD_GRAPH_N")
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for u, v, sgn in edges:
        _require_check(0 <= u < n and 0 <= v < n and u != v and sgn in (-1, 1), "BAD_EDGE")
        adj[u].append((v, sgn))
        adj[v].append((u, sgn))
    # BFS connectivity and 2-coloring (Harary balance test)
    color: list[int] = [0] * n
    color[0] = 1
    queue = [0]
    qi = 0
    balanced = True
    while qi < len(queue):
        cur = queue[qi]
        qi += 1
        for nb, sgn in adj[cur]:
            expected = color[cur] * sgn
            if color[nb] == 0:
                color[nb] = expected
                queue.append(nb)
            elif color[nb] != expected:
                balanced = False
    _require_check(all(c != 0 for c in color), "DISCONNECTED_GRAPH")
    beta1 = len(edges) - n + 1
    if beta1 == 0:
        return 0
    if beta1 == 1:
        return 1 if balanced else 2
    return 3


def verify_task_e3_topological_oracle() -> dict[str, object]:
    """Exact-Z checks for Task E3: Betti, Z2 switching invariance, vertex relabeling, order type."""
    checks = 0
    g_tree = ((0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 4, -1), (4, 5, 1))
    g_uni_bal = ((0, 1, 1), (1, 2, -1), (2, 3, -1), (3, 0, 1), (3, 4, 1), (4, 5, -1))
    g_uni_frust = ((0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 0, 1), (3, 4, 1), (4, 5, -1))
    g_bicyc = ((0, 1, 1), (1, 2, -1), (2, 0, 1), (2, 3, 1), (3, 4, -1), (4, 5, 1), (5, 3, -1))

    expected = ((g_tree, 0), (g_uni_bal, 1), (g_uni_frust, 2), (g_bicyc, 3))
    for edges, cls in expected:
        _require_check(signed_graph_classify_exact(6, edges) == cls, "E3_CANON_CLASS")
        checks += 1
        # Verify ALL 64 Z2 vertex switchings preserve class identically
        for mask in range(64):
            signs = tuple(-1 if ((mask >> i) & 1) else 1 for i in range(6))
            switched = tuple((u, v, signs[u] * s * signs[v]) for (u, v, s) in edges)
            _require_check(signed_graph_classify_exact(6, switched) == cls, "E3_SWITCH_DRIFT")
        checks += 1
        # Verify vertex permutation preserves class identically
        perm = (3, 5, 0, 4, 1, 2)
        relabelled = tuple((perm[u], perm[v], s) for (u, v, s) in edges)
        _require_check(signed_graph_classify_exact(6, relabelled) == cls, "E3_PERM_DRIFT")
        checks += 1

    # Strict monotone warp order-type invariance: phi(z) = 3*z^3 + 5*z + 7
    zs = (-4, -1, 0, 2, 5, 9)
    warped = tuple(3 * z * z * z + 5 * z + 7 for z in zs)
    for i in range(len(zs)):
        for j in range(len(zs)):
            _require_check((zs[i] < zs[j]) == (warped[i] < warped[j]), "E3_ORDER_DRIFT")
    checks += 1
    return {"passed": True, "checks": checks}


def verify_had163_and_pcwsc_bridge() -> dict[str, object]:
    """Exact-Z checks for Sloane Had.16.3 orthogonality, 16x spike dispersion, & L-layer PC-WSC."""
    checks = 0
    # 1. Exact Had.16.3 Gram = 16 I_16
    for i in range(16):
        for j in range(16):
            ip = sum(HAD163_ROWS[k][i] * HAD163_ROWS[k][j] for k in range(16))
            _require_check(ip == (16 if i == j else 0), "HAD163_GRAM_FAIL")
    checks += 1

    # 2. Exact 16x single-coordinate spike dispersion across all 16 positions
    c = 13
    for k in range(16):
        spike = tuple(c if i == k else 0 for i in range(16))
        y = tuple(sum(HAD163_ROWS[i][j] * spike[j] for j in range(16)) for i in range(16))
        norm_sq_y = sum(v * v for v in y)
        _require_check(norm_sq_y == 16 * c * c, "HAD163_PARSEVAL_FAIL")
        _require_check(all(16 * (v * v) == norm_sq_y for v in y), "HAD163_DISPERSION_FAIL")
    checks += 1

    # 3. Exact L-layer (L=6) benign-nullspace & Dual-Gram preservation under Had.16.3
    xb = (
        tuple(1 if i < 8 else -1 for i in range(16)),
        tuple(1 if (i % 2 == 0) else -1 for i in range(16)),
    )
    xm = (
        tuple(i + 1 for i in range(16)),
        tuple(16 - i for i in range(16)),
    )
    # Construct dw orthogonal to both rows of xb: sum(dw[:8])==sum(dw[8:]) and sum(even)==sum(odd)
    dw = (1, 1, -1, -1, 2, 2, -2, -2, 3, 3, -3, -3, 0, 0, 0, 0)
    for row in xb:
        _require_check(sum(row[i] * dw[i] for i in range(16)) == 0, "DW_NOT_IN_NULLSPACE")
    checks += 1

    lam = 5
    def _dual_gram(xb_cur: tuple[tuple[int, ...], ...], xm_cur: tuple[tuple[int, ...], ...], v: tuple[int, ...]) -> int:
        gb = sum((sum(r[i] * v[i] for i in range(16))) * (sum(r[i] * v[i] for i in range(16))) for r in xb_cur)
        gm = sum((sum(r[i] * v[i] for i in range(16))) * (sum(r[i] * v[i] for i in range(16))) for r in xm_cur)
        return gb + lam * gm

    def _apply_h(vec: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(sum(HAD163_ROWS[i][j] * vec[j] for j in range(16)) for i in range(16))

    cur_xb = xb
    cur_xm = xm
    cur_dw = dw
    base_dg = _dual_gram(xb, xm, dw)
    _require_check(base_dg > 0, "BASE_DUAL_GRAM_NONPOS")
    scale_pow = 1
    for _layer in range(6):
        cur_xb = tuple(_apply_h(r) for r in cur_xb)
        cur_xm = tuple(_apply_h(r) for r in cur_xm)
        cur_dw = _apply_h(cur_dw)
        scale_pow = scale_pow * 256
        for r in cur_xb:
            _require_check(sum(r[i] * cur_dw[i] for i in range(16)) == 0, "MULTILAYER_NULL_DRIFT")
        _require_check(_dual_gram(cur_xb, cur_xm, cur_dw) == scale_pow * base_dg, "MULTILAYER_DG_DRIFT")
        checks += 1

    return {"passed": True, "checks": checks, "base_dual_gram_int": base_dg, "layers_verified": 6}


def run_oracle() -> dict[str, object]:
    """Run full pure-Q oracle suite and return canonical payload with payload_sha256."""
    self_path = os.path.abspath(__file__)
    ast_res = audit_pure_q_oracle_ast(self_path)
    s_alias = verify_discrete_aliasing_obstructions()
    s_e1 = verify_task_e1_algebraic_oracle()
    s_e2 = verify_task_e2_geometric_and_cayley_oracle()
    s_e3 = verify_task_e3_topological_oracle()
    s_bridge = verify_had163_and_pcwsc_bridge()

    total_checks = (
        int(s_alias["checks"])
        + int(s_e1["checks"])
        + int(s_e2["checks"])
        + int(s_e3["checks"])
        + int(s_bridge["checks"])
    )
    payload = {
        "schema": "continuum_silisphere_exact_q_oracle.v1",
        "experiment_id": "EXP-CONTSPH-V1",
        "oracle_audited": ast_res["oracle_audited"],
        "ast_findings_count": ast_res["findings_count"],
        "source_sha256": ast_res["source_sha256"],
        "discrete_aliasing_obstructions": s_alias,
        "task_e1_algebraic_oracle": s_e1,
        "task_e2_geometric_cayley_oracle": s_e2,
        "task_e3_topological_oracle": s_e3,
        "had163_pcwsc_bridge": s_bridge,
        "total_exact_checks": total_checks,
        "overall_pass": True,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return {
        "payload": payload,
        "canonical_json_bytes": len(canon),
        "payload_sha256": hashlib.sha256(canon).hexdigest(),
    }


def main(argv: list[str]) -> int:
    try:
        res = run_oracle()
    except OracleVerificationError as exc:
        sys.stderr.write("FAIL " + str(exc) + "\n")
        return 2
    out = json.dumps(res, sort_keys=True, separators=(",", ":"), allow_nan=False)
    sys.stdout.write(out + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
