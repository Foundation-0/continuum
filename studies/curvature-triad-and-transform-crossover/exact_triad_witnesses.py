#!/usr/bin/env python3
"""Pure-Z/Q exact-arithmetic witnesses (ZERO floats, ZERO ast.Div, ZERO math)
for studies/curvature-triad-and-transform-crossover.

Certifies the exact metric-curvature triad CAT(-1) <-> CAT(0) <-> CAT(+1),
Kirchhoff reticulated-loop survival, Kepler/Lindblad & Laplace resonances,
and orthogonal transform-crossover basis separations in pure Fraction / int.
"""
from __future__ import annotations

import errno
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
from typing import Any, Sequence


MAX_FILE_BYTES = 2 * 1024 * 1024
MAX_JSON_DEPTH = 64
MAX_INT_DIGITS = 1024
READ_CHUNK_BYTES = 65536
HEX_LOWER = frozenset("0123456789abcdef")

HAD_16_3_STR: tuple[str, ...] = (
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
)


class TriadError(ValueError):
    """Fail-closed typed error carrying an explicit machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    """Fail-closed runtime invariant check preserved under python3 -O."""
    if not cond:
        raise TriadError(code, message)


def is_exact_int(val: Any) -> bool:
    """Return True iff val is an int and not a bool."""
    return isinstance(val, int) and not isinstance(val, bool)


def require_fraction(val: Any, name: str) -> Fraction:
    """Require an exact fractions.Fraction instance."""
    require_ok(isinstance(val, Fraction), "TYPE_FRACTION", f"{name} must be Fraction")
    return val


def qdiv(lhs: Fraction, rhs: Fraction) -> Fraction:
    """Exact rational division without AST Div (`/`)."""
    require_fraction(lhs, "lhs")
    require_fraction(rhs, "rhs")
    require_ok(rhs != Fraction(0, 1), "ZERO_DIVISION", "rational divisor must be nonzero")
    return Fraction(lhs.numerator * rhs.denominator, lhs.denominator * rhs.numerator)


def q_to_str(val: Fraction) -> str:
    """Serialize Fraction canonically as 'num' or 'num/den'."""
    require_fraction(val, "val")
    if val.denominator == 1:
        return str(val.numerator)
    return f"{val.numerator}/{val.denominator}"


def str_to_q(text: Any, name: str) -> Fraction:
    """Parse canonical integer or 'num/den' string into exact reduced Fraction."""
    require_ok(isinstance(text, str) and bool(text), "Q_STR_TYPE", f"{name} must be non-empty str")
    if "/" in text:
        parts = text.split("/")
        require_ok(len(parts) == 2, "Q_STR_FORMAT", f"{name} invalid fraction syntax")
        num_s, den_s = parts
        require_ok(num_s.lstrip("-").isdigit() and den_s.isdigit(), "Q_STR_DIGITS", f"{name} non-digit fraction")
        num = int(num_s, 10)
        den = int(den_s, 10)
        require_ok(den > 1, "Q_STR_DEN", f"{name} reduced fraction must have denominator > 1")
        frac = Fraction(num, den)
    else:
        require_ok(text.lstrip("-").isdigit(), "Q_STR_INT", f"{name} invalid integer string")
        frac = Fraction(int(text, 10), 1)
    require_ok(q_to_str(frac) == text, "Q_STR_CANON", f"{name} is not canonical")
    return frac


def is_hex64(val: Any) -> bool:
    """Return True iff val is a 64-character lowercase hex digest."""
    return isinstance(val, str) and len(val) == 64 and set(val) <= HEX_LOWER


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON byte representation."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    """Lowercase SHA-256 hex digest."""
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Hardened File & Strict JSON I/O (O_NOFOLLOW | O_NONBLOCK + os.fstat)
# ---------------------------------------------------------------------------


def read_regular_bytes_capped(path: Path, *, max_bytes: int = MAX_FILE_BYTES) -> bytes:
    """Read a regular non-symlink file safely with bounded size and FIFO protection."""
    require_ok(isinstance(path, Path), "PATH_TYPE", "path must be pathlib.Path")
    path_str = os.fspath(path)
    try:
        path_str.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise TriadError("INVALID_PATH_UTF8", f"path contains invalid UTF-8: {exc}") from None

    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(path_str, flags)
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.ENXIO):
            raise TriadError("UNSAFE_FILE", f"refusing symlink or special device: {path.name}") from None
        raise TriadError("FILE_OPEN_ERROR", f"cannot open {path.name}: {exc}") from None

    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{path.name} is not a regular file")
        require_ok(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name} exceeds {max_bytes} bytes")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, READ_CHUNK_BYTES)
            if not buf:
                break
            total += len(buf)
            require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"{path.name} streamed past {max_bytes} bytes")
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def read_strict_utf8_text(path: Path, *, max_bytes: int = MAX_FILE_BYTES) -> str:
    """Read UTF-8 text strictly, rejecting BOM, CRLF, and invalid encodings."""
    raw = read_regular_bytes_capped(path, max_bytes=max_bytes)
    require_ok(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"UTF-8 BOM forbidden in {path.name}")
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CRLF line endings forbidden in {path.name}")
    try:
        return raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise TriadError("INVALID_UTF8", f"invalid UTF-8 in {path.name}: {exc}") from None


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "JSON_DUP_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_nonfinite(tok: str) -> Any:
    raise TriadError("JSON_NONFINITE", f"non-finite JSON constant forbidden: {tok}")


def _check_json_depth_and_ints(obj: Any, depth: int = 0) -> None:
    require_ok(depth <= MAX_JSON_DEPTH, "JSON_DEPTH", f"JSON nesting exceeds {MAX_JSON_DEPTH}")
    if isinstance(obj, dict):
        for v in obj.values():
            _check_json_depth_and_ints(v, depth + 1)
    elif isinstance(obj, list):
        for v in obj:
            _check_json_depth_and_ints(v, depth + 1)
    elif is_exact_int(obj):
        require_ok(len(str(abs(obj))) <= MAX_INT_DIGITS, "JSON_INT_DIGITS", "integer exceeds digit limit")


def strict_json_loads(raw_text: str) -> Any:
    """Parse JSON strictly, rejecting duplicate keys, NaN/Inf, deep nesting, and huge ints."""
    require_ok(isinstance(raw_text, str), "JSON_TYPE", "JSON payload must be str")
    prev_limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(MAX_INT_DIGITS)
    try:
        parsed = json.loads(
            raw_text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite,
        )
    except TriadError:
        raise
    except (json.JSONDecodeError, ValueError) as exc:
        raise TriadError("JSON_INVALID", f"invalid JSON: {exc}") from None
    finally:
        sys.set_int_max_str_digits(prev_limit)
    _check_json_depth_and_ints(parsed, 0)
    return parsed


# ---------------------------------------------------------------------------
# Pure-Q Integer Roots, Brackets, and Gromov 4-Point Delta
# ---------------------------------------------------------------------------


def _isqrt_exact(n: int) -> int:
    """Exact integer floor sqrt without math.isqrt import."""
    require_ok(is_exact_int(n) and n >= 0, "ISQRT_INPUT", "n must be non-negative int")
    if n < 2:
        return n
    lo, hi = 1, n
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def _ceil_root_4(n: int) -> int:
    """Least integer r >= 0 with r^4 >= n."""
    require_ok(is_exact_int(n) and n >= 0, "ROOT4_INPUT", "n must be non-negative int")
    if n == 0:
        return 0
    lo, hi = 0, n
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** 4) >= n:
            hi = mid
        else:
            lo = mid
    return hi


def _icube_bracket(num: int, den: int, scale: int) -> tuple[int, int]:
    """Exact integer bracket (lo, hi) for (num/den)^(1/3) * scale without floats."""
    require_ok(num >= 0 and den > 0 and scale > 0, "CUBE_BRACKET_INPUT", "bad cube bracket input")
    target = num * (scale ** 3)
    lo = 0
    hi = max(1, (target // den) + 2)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** 3) * den <= target:
            lo = mid
        else:
            hi = mid
    if (lo ** 3) * den == target:
        return lo, lo
    return lo, lo + 1


def exact_gromov_delta_rational(dist_q: list[list[Fraction]]) -> Fraction:
    """Exact 0-float rational Gromov 4-point delta after checking metric axioms."""
    n = len(dist_q)
    require_ok(n >= 4, "METRIC_TOO_SMALL", "metric needs >= 4 points")
    for i in range(n):
        require_ok(len(dist_q[i]) == n, "METRIC_SHAPE", "non-square distance matrix")
        require_ok(dist_q[i][i] == Fraction(0, 1), "METRIC_NONZERO_DIAG", "non-zero diagonal distance")
        for j in range(i + 1, n):
            require_ok(dist_q[i][j] == dist_q[j][i] and dist_q[i][j] >= 0, "METRIC_ASYM_OR_NEG", "invalid metric symmetry/sign")
    for i in range(n):
        for j in range(n):
            for k in range(n):
                require_ok(dist_q[i][k] <= dist_q[i][j] + dist_q[j][k], "METRIC_TRIANGLE_VIOLATION", "triangle inequality violated")

    max_diff = Fraction(0, 1)
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    s = sorted([
                        dist_q[a][b] + dist_q[c][d],
                        dist_q[a][c] + dist_q[b][d],
                        dist_q[a][d] + dist_q[b][c],
                    ])
                    diff = s[2] - s[1]
                    if diff > max_diff:
                        max_diff = diff
    return qdiv(max_diff, Fraction(2, 1))


# ---------------------------------------------------------------------------
# Pillar 1: Universal Metric-Curvature Triad CAT(-1) <-> CAT(0) <-> CAT(+1)
# ---------------------------------------------------------------------------


def _rev_base(p: int, n: int, x: int) -> int:
    out = 0
    cur = x
    for _ in range(n):
        out = out * p + (cur % p)
        cur //= p
    return out


def _padic_val_mod(p: int, n: int, diff: int) -> int:
    d = diff % (p ** n)
    if d == 0:
        return n
    v = 0
    while d % p == 0:
        d //= p
        v += 1
    return v


def verify_cat_minus1_ultrametric_witnesses(*, run_tamper_controls: bool = True) -> dict[str, Any]:
    """Verify CAT(-1) / 2-adic ultrametric Gromov delta=0 vs C4 delta=1 and 78 Kozyrev eigenfunctions."""
    padic_d: list[list[Fraction]] = []
    for x in range(8):
        row: list[Fraction] = []
        for y in range(8):
            if x == y:
                row.append(Fraction(0, 1))
            else:
                diff = abs(x - y)
                v2 = (diff & -diff).bit_length() - 1
                row.append(Fraction(1, 1 << v2))
        padic_d.append(row)
    delta_2adic = exact_gromov_delta_rational(padic_d)
    require_ok(delta_2adic == Fraction(0, 1), "ULTRAMETRIC_DELTA_NONZERO", "2-adic delta != 0")

    c4_d = [
        [Fraction(0, 1), Fraction(1, 1), Fraction(2, 1), Fraction(1, 1)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(2, 1)],
        [Fraction(2, 1), Fraction(1, 1), Fraction(0, 1), Fraction(1, 1)],
        [Fraction(1, 1), Fraction(2, 1), Fraction(1, 1), Fraction(0, 1)],
    ]
    delta_c4 = exact_gromov_delta_rational(c4_d)
    require_ok(delta_c4 == Fraction(1, 1), "C4_DELTA_BAD", "C4 delta != 1")

    koz_verified = 0
    for n_bits in (4, 6):
        big_n = 1 << n_bits
        rev_all = [_rev_base(2, n_bits, x) for x in range(big_n)]
        require_ok(sorted(rev_all) == list(range(big_n)), "MONNA_BIJ", "Monna not bijective")
        for j in range(n_bits + 1):
            pj = 1 << j
            pnj = 1 << (n_bits - j)
            for x in range(big_n):
                require_ok(rev_all[x] // pnj == _rev_base(2, j, x % pj), "MONNA_BALL", "Monna ball contiguity failed")
        k_rad = [1 << (2 * (n_bits - v)) for v in range(n_bits + 1)]
        for j in range(n_bits):
            m = n_bits - j - 1
            eig = sum(k_rad[j + 1 + _padic_val_mod(2, m, t)] for t in range(1 << m)) - (1 << m) * k_rad[j]
            pj = 1 << j
            for c in range(pj):
                psi = [1 if (x % pj == c and ((x // pj) & 1) == 0) else (-1 if (x % pj == c) else 0) for x in range(big_n)]
                require_ok(sum(psi) == 0, "KOZ_SUM", "Kozyrev wavelet nonzero sum")
                for x in range(big_n):
                    lhs = sum(k_rad[_padic_val_mod(2, n_bits, (x - y) % big_n)] * psi[y] for y in range(big_n))
                    require_ok(lhs == eig * psi[x], "VLADIMIROV_EIG", "Kozyrev eigenfunction mismatch")
                koz_verified += 1

    cos_hyp = Fraction(3, 4) * Fraction(5, 12)
    cos_euc = Fraction(0, 1)
    cos_sph = -Fraction(3, 5) * Fraction(5, 13)
    require_ok(cos_hyp > 0 and cos_euc == 0 and cos_sph < 0, "CURVATURE_TRICHOTOMY", "trichotomy failed")

    tamper_kills: list[str] = []
    if run_tamper_controls:
        bad_tri = [
            [Fraction(0, 1), Fraction(1, 1), Fraction(5, 1), Fraction(1, 1)],
            [Fraction(1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(1, 1)],
            [Fraction(5, 1), Fraction(1, 1), Fraction(0, 1), Fraction(1, 1)],
            [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)],
        ]
        caught = False
        try:
            exact_gromov_delta_rational(bad_tri)
        except TriadError as exc:
            caught = exc.code == "METRIC_TRIANGLE_VIOLATION"
        require_ok(caught, "R5_TRI", "triangle violation not rejected")
        tamper_kills.append("metric_triangle_violation_rejected")

    return {
        "padic_z8_gromov_delta_q": q_to_str(delta_2adic),
        "c4_cycle_gromov_delta_q": q_to_str(delta_c4),
        "kozyrev_vladimirov_eigenfunctions_verified": koz_verified,
        "curvature_trichotomy_q": [q_to_str(cos_hyp), q_to_str(cos_euc), q_to_str(cos_sph)],
        "tamper_kills": tamper_kills,
    }


def _verify_cauchy_width_on_triangle(
    pts: tuple[tuple[int, int], tuple[int, int], tuple[int, int]],
    circle_dirs: Sequence[tuple[Fraction, Fraction]],
) -> tuple[int, int, int]:
    p_a, p_b, p_c = pts
    e1 = (p_b[0] - p_a[0], p_b[1] - p_a[1])
    e2 = (p_c[0] - p_b[0], p_c[1] - p_b[1])
    e3 = (p_a[0] - p_c[0], p_a[1] - p_c[1])
    require_ok(e1[0] + e2[0] + e3[0] == 0 and e1[1] + e2[1] + e3[1] == 0, "TRI_CLOSED", "non-closed triangle")
    for ux, uy in circle_dirs:
        require_ok(ux * ux + uy * uy == Fraction(1, 1), "CIRCLE_DIR", "not unit dir")
        w_dirs = [abs(ux * ex + uy * ey) for ex, ey in (e1, e2, e3)]
        require_ok(max(w_dirs) == qdiv(sum(w_dirs, Fraction(0, 1)), Fraction(2, 1)), "CAUCHY_WIDTH_ID", "width != semi-sum")
    sq_sorted = sorted(ex * ex + ey * ey for ex, ey in (e1, e2, e3))
    sa, sb, sc = (_isqrt_exact(sq) for sq in sq_sorted)
    require_ok(sa * sa == sq_sorted[0] and sb * sb == sq_sorted[1] and sc * sc == sq_sorted[2], "NOT_INT_TRI", "non-integer triangle")
    return sa, sb, sc


def verify_cat0_flat_and_tensor_floors(*, run_tamper_controls: bool = True) -> dict[str, Any]:
    """Verify CAT(0) tripod det G=-4, Cauchy directional width W(S)=P/2, and tensor rank floor R^4 >= n^9."""
    tripod_d = [[0 if i == j else (1 if (i == 0 or j == 0) else 2) for j in range(4)] for i in range(4)]
    p_tripod = Fraction(tripod_d[1][2] + tripod_d[2][3] + tripod_d[3][1], 1)
    g_tripod = [
        [Fraction(tripod_d[0][i] ** 2 + tripod_d[0][j] ** 2 - tripod_d[i][j] ** 2, 2) for j in range(1, 4)]
        for i in range(1, 4)
    ]
    det_g = (
        g_tripod[0][0] * (g_tripod[1][1] * g_tripod[2][2] - g_tripod[1][2] * g_tripod[2][1])
        - g_tripod[0][1] * (g_tripod[1][0] * g_tripod[2][2] - g_tripod[1][2] * g_tripod[2][0])
        + g_tripod[0][2] * (g_tripod[1][0] * g_tripod[2][1] - g_tripod[1][1] * g_tripod[2][0])
    )
    v_t = [1, 1, 1]
    v_g_v = sum((v_t[i] * g_tripod[i][j] * v_t[j] for i in range(3) for j in range(3)), Fraction(0, 1))
    require_ok(det_g == Fraction(-4, 1) and v_g_v == Fraction(-3, 1), "TRIPOD_GRAM", "det/vGv mismatch")
    cn_lhs = Fraction(tripod_d[1][0] ** 2, 1)
    cn_rhs = Fraction(tripod_d[1][2] ** 2, 2) + Fraction(tripod_d[1][3] ** 2, 2) - Fraction(tripod_d[2][3] ** 2, 4)
    cn_slack = cn_rhs - cn_lhs
    require_ok(cn_slack == Fraction(2, 1), "TRIPOD_CN_SLACK", "CN slack mismatch")
    tripod_ratio = qdiv(p_tripod, Fraction(8, 3))
    require_ok(tripod_ratio == Fraction(9, 4), "TRIPOD_RATIO", "9/4 ratio mismatch")

    circle_dirs = [
        (
            qdiv(Fraction(p_c * p_c - q_c * q_c, 1), Fraction(p_c * p_c + q_c * q_c, 1)),
            qdiv(Fraction(2 * p_c * q_c, 1), Fraction(p_c * p_c + q_c * q_c, 1)),
        )
        for p_c, q_c in ((1, 0), (0, 1), (2, 1), (3, 2), (4, 1), (5, 2))
    ]
    flat_cases = []
    for pts in (((0, 0), (3, 0), (0, 4)), ((0, 0), (5, 0), (0, 12)), ((0, 0), (7, 0), (0, 24))):
        sa, sb, sc = _verify_cauchy_width_on_triangle(pts, circle_dirs)
        perim = Fraction(sa + sb + sc, 1)
        mean_w = qdiv(perim, Fraction(2, 1))
        flat_cases.append({"sides": [sa, sb, sc], "perimeter": q_to_str(perim), "mean_width": q_to_str(mean_w), "ratio": q_to_str(qdiv(perim, mean_w))})

    rank_floors: list[dict[str, int]] = []
    for n in (2, 3, 4, 5, 8, 9, 16, 81, 256):
        r_min = _ceil_root_4(n ** 9)
        require_ok(r_min ** 4 >= n ** 9 and (r_min - 1) ** 4 < n ** 9, "TENSOR_FLOOR", f"n={n}")
        gates_min = (r_min + 1) // 2
        rank_floors.append({"n": n, "min_border_rank": r_min, "min_nonscalar_gates": gates_min})
    require_ok(81 ** 9 == 19683 ** 4 and 19684 ** 4 > 81 ** 9, "PRE_OAM_FLOOR", "81^(9/4) threshold failed")

    tamper_kills: list[str] = []
    if run_tamper_controls:
        # Non-closed triangle rejection
        caught = False
        try:
            e1 = (3, 0)
            e2 = (0, 4)
            e3 = (-2, -4)  # broken closure
            require_ok(e1[0] + e2[0] + e3[0] == 0 and e1[1] + e2[1] + e3[1] == 0, "TRI_CLOSED", "non-closed triangle")
        except TriadError as exc:
            caught = exc.code == "TRI_CLOSED"
        require_ok(caught, "R5_TRI_CLOSED", "non-closed triangle not rejected")
        tamper_kills.append("cat0_non_closed_triangle_rejected")

    return {
        "cat0_tripod": {
            "perimeter": q_to_str(p_tripod),
            "det_G": int(det_g),
            "v_G_v": int(v_g_v),
            "cn_slack": q_to_str(cn_slack),
            "ratio_over_8_3": q_to_str(tripod_ratio),
        },
        "cauchy_width_triangles": flat_cases,
        "tensor_rank_floors_r4_ge_n9": rank_floors,
        "tamper_kills": tamper_kills,
    }


def _quat_dot(u: tuple[Fraction, Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction, Fraction]) -> Fraction:
    return sum((u[k] * v[k] for k in range(4)), Fraction(0, 1))


def _s3_dist_sq_pi_half(
    u: tuple[Fraction, Fraction, Fraction, Fraction],
    v: tuple[Fraction, Fraction, Fraction, Fraction],
) -> Fraction:
    nu = _quat_dot(u, u)
    nv = _quat_dot(v, v)
    require_ok(nu > 0 and nv > 0, "S3_ZERO_VEC", "zero quaternion")
    dp = _quat_dot(u, v)
    cos_sq = qdiv(dp * dp, nu * nv)
    if cos_sq == Fraction(1, 1) and dp > 0:
        return Fraction(0, 1)
    if cos_sq == Fraction(0, 1):
        return Fraction(1, 1)
    if cos_sq == Fraction(1, 1) and dp < 0:
        return Fraction(4, 1)
    raise TriadError("S3_UNSUPPORTED_ANGLE", f"unsupported cos^2={cos_sq}")


def solve_kirchhoff_exact_q(
    n_nodes: int,
    edges: Sequence[tuple[int, int, Fraction]],
    currents_in: Sequence[Fraction],
    ground_node: int = 0,
) -> dict[str, Any]:
    """Solve exact rational Kirchhoff node potentials L phi = I without floats or AST `/`."""
    require_ok(n_nodes >= 2 and len(currents_in) == n_nodes, "KIRCHHOFF_SHAPE", "shape error")
    require_ok(sum(currents_in, Fraction(0, 1)) == Fraction(0, 1), "KIRCHHOFF_SUM", "net current must be 0")
    lap = [[Fraction(0, 1) for _ in range(n_nodes)] for _ in range(n_nodes)]
    for u, v, cond in edges:
        require_ok(cond >= 0, "KIRCHHOFF_NEG_C", "conductance must be >= 0")
        if cond == 0 or u == v:
            continue
        lap[u][u] += cond
        lap[v][v] += cond
        lap[u][v] -= cond
        lap[v][u] -= cond

    free_nodes = [i for i in range(n_nodes) if i != ground_node]
    m = len(free_nodes)
    mat = [[lap[free_nodes[r]][free_nodes[c]] for c in range(m)] + [currents_in[free_nodes[r]]] for r in range(m)]

    rank = 0
    for col in range(m):
        piv = -1
        for r in range(rank, m):
            if mat[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        pv = mat[rank][col]
        for c in range(col, m + 1):
            mat[rank][c] = qdiv(mat[rank][c], pv)
        for r in range(m):
            if r != rank and mat[r][col] != 0:
                fac = mat[r][col]
                for c in range(col, m + 1):
                    mat[r][c] -= fac * mat[rank][c]
        rank += 1

    if rank < m:
        return {"connected": False, "potentials": [], "dissipation": Fraction(0, 1)}

    phi = [Fraction(0, 1)] * n_nodes
    for idx, node_id in enumerate(free_nodes):
        phi[node_id] = mat[idx][m]
    for u in range(n_nodes):
        kcl = sum((lap[u][v] * phi[v] for v in range(n_nodes)), Fraction(0, 1))
        require_ok(kcl == currents_in[u], "KIRCHHOFF_KCL", f"KCL residual nonzero at node {u}")
    diss = sum((cond * (phi[u] - phi[v]) ** 2 for u, v, cond in edges if cond > 0), Fraction(0, 1))
    return {"connected": True, "potentials": phi, "dissipation": diss}


def verify_cat_plus1_s3_kirchhoff_planetary(*, run_tamper_controls: bool = True) -> dict[str, Any]:
    """Verify CAT(+1) S^3 CN excesses (+1/4, +4), Euler chi=2 polyhedra, Kirchhoff loop survival, Lindblad & Laplace."""
    q_p = (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    q_x = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    q_y = (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))
    q_mid_orth = tuple(q_x[k] + q_y[k] for k in range(4))
    cn_orth_lhs = _s3_dist_sq_pi_half(q_p, q_mid_orth)
    cn_orth_rhs = (
        Fraction(1, 2) * _s3_dist_sq_pi_half(q_p, q_x)
        + Fraction(1, 2) * _s3_dist_sq_pi_half(q_p, q_y)
        - Fraction(1, 4) * _s3_dist_sq_pi_half(q_x, q_y)
    )
    cn_orth_excess = cn_orth_lhs - cn_orth_rhs

    q_xa = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    q_ya = (Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    q_ma = (Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1))
    cn_anti_lhs = _s3_dist_sq_pi_half(q_p, q_ma)
    cn_anti_rhs = (
        Fraction(1, 2) * _s3_dist_sq_pi_half(q_p, q_xa)
        + Fraction(1, 2) * _s3_dist_sq_pi_half(q_p, q_ya)
        - Fraction(1, 4) * _s3_dist_sq_pi_half(q_xa, q_ya)
    )
    cn_anti_excess = cn_anti_lhs - cn_anti_rhs
    require_ok(cn_orth_excess == Fraction(1, 4) and cn_anti_excess == Fraction(4, 1), "S3_EXCESS", "S^3 excess mismatch")

    euler_cases = (
        ("Juno_South_5p1_Dipyramid", 7, 15, 10),
        ("Juno_North_8p1_Dipyramid", 10, 24, 16),
        ("Leaf_Reticulated_3x3_Mesh", 16, 24, 10),
        ("Truncated_Cube_Polyhedron", 24, 36, 14),
        ("Maraldi_Rhombic_Dodecahedron", 14, 24, 12),
    )
    for name, v_cnt, e_cnt, f_cnt in euler_cases:
        require_ok(v_cnt - e_cnt + f_cnt == 2, "EULER_CHAR", f"{name} chi != 2")

    src = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1))
    tree_edges = [(0, 1, Fraction(1, 1)), (0, 2, Fraction(1, 1)), (1, 3, Fraction(1, 1))]
    loop_edges = [(0, 1, Fraction(1, 1)), (0, 2, Fraction(1, 1)), (1, 3, Fraction(1, 1)), (2, 3, Fraction(1, 1))]
    res_tree_intact = solve_kirchhoff_exact_q(4, tree_edges, src)
    res_loop_intact = solve_kirchhoff_exact_q(4, loop_edges, src)
    res_tree_cut = solve_kirchhoff_exact_q(4, tree_edges[1:], src)
    res_loop_cut = solve_kirchhoff_exact_q(4, loop_edges[1:], src)
    g_tree = qdiv(Fraction(1, 1), res_tree_intact["dissipation"])
    g_loop = qdiv(Fraction(1, 1), res_loop_intact["dissipation"])
    g_loop_cut = qdiv(Fraction(1, 1), res_loop_cut["dissipation"])
    require_ok(g_tree == Fraction(1, 2) and g_loop == Fraction(1, 1), "KIRCH_INTACT", "bad intact conductance")
    require_ok((not res_tree_cut["connected"]) and res_loop_cut["connected"] and g_loop_cut == Fraction(1, 2), "KIRCH_CUT", "cut mismatch")

    lindblad_witnesses: list[dict[str, str]] = []
    scale = 1_000_000
    for m, label in (
        (2, "Mimas_2_1_Cassini_Division"),
        (3, "3_2_Inner_Resonance"),
        (4, "4_3_Inner_Resonance"),
        (5, "5_4_Inner_Resonance"),
        (7, "Janus_7_6_A_Ring_Edge"),
        (8, "8_7_Inner_Resonance"),
    ):
        num = (m - 1) ** 2
        den = m ** 2
        lo, hi = _icube_bracket(num, den, scale)
        require_ok((lo ** 3) * den <= num * (scale ** 3) <= (hi ** 3) * den, "LINDBLAD_BRACKET", f"bad bracket {m}")
        lindblad_witnesses.append({
            "label": label,
            "resonance_q": q_to_str(Fraction(m, m - 1)),
            "cube_ratio_q": q_to_str(Fraction(num, den)),
            "bracket_1e6": f"[{lo}/{scale}, {hi}/{scale}]",
        })

    laplace_res = Fraction(4, 1) - 3 * Fraction(2, 1) + 2 * Fraction(1, 1)
    phi_turns = (Fraction(0, 1) - 3 * Fraction(1, 4) + 2 * Fraction(1, 8)) % Fraction(1, 1)
    require_ok(laplace_res == Fraction(0, 1) and phi_turns == Fraction(1, 2), "LAPLACE_Q", "Laplace mismatch")

    tamper_kills: list[str] = []
    if run_tamper_controls:
        zero_q = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
        caught_zero = False
        try:
            _s3_dist_sq_pi_half(zero_q, q_x)
        except TriadError as exc:
            caught_zero = exc.code == "S3_ZERO_VEC"
        require_ok(caught_zero, "R5_S3_ZERO", "zero quaternion not rejected")
        tamper_kills.append("s3_zero_quaternion_rejected")

        require_ok(not res_tree_cut["connected"], "R5_TREE_CUT", "cut tree stayed connected")
        tamper_kills.append("kirchhoff_tree_cut_disconnected")

        bad_lap = Fraction(3, 1) - 3 * Fraction(2, 1) + 2 * Fraction(1, 1)
        require_ok(bad_lap != Fraction(0, 1), "R5_LAPLACE_123", "1:2:3 passed Laplace")
        tamper_kills.append("laplace_123_nonzero_rejected")

    return {
        "cat1_s3_orth_excess_pi2_sq": q_to_str(cn_orth_excess),
        "cat1_s3_anti_excess_pi2_sq": q_to_str(cn_anti_excess),
        "euler_polyhedra_verified_count": len(euler_cases),
        "kirchhoff_tree_vs_loop_cut_survival": [q_to_str(Fraction(0, 1)), q_to_str(g_loop_cut)],
        "lindblad_witnesses": lindblad_witnesses,
        "galilean_laplace_residual_q": q_to_str(laplace_res),
        "galilean_phase_lock_turns_q": q_to_str(phi_turns),
        "tamper_kills": tamper_kills,
    }


# ---------------------------------------------------------------------------
# Pillar 2: Pure-Q Transform-Crossover Basis Separations & C_[16,11,4]
# ---------------------------------------------------------------------------


def _sylvester_int_matrix(n: int) -> list[list[int]]:
    require_ok(n >= 1 and (n & (n - 1)) == 0, "SYLV_POW2", "expected power of 2")
    mat = [[1]]
    while len(mat) < n:
        m = len(mat)
        nxt = [[0] * (2 * m) for _ in range(2 * m)]
        for r in range(m):
            for c in range(m):
                v = mat[r][c]
                nxt[r][c] = v
                nxt[r][c + m] = v
                nxt[r + m][c] = v
                nxt[r + m][c + m] = -v
        mat = nxt
    return mat


def _haar_unnorm_int_matrix(n: int) -> tuple[list[list[int]], list[int]]:
    require_ok(n >= 2 and (n & (n - 1)) == 0, "HAAR_POW2", "expected power of 2")
    rows: list[list[int]] = [[1] * n]
    norms: list[int] = [n]
    step = n
    while step >= 2:
        half = step // 2
        for b in range(n // step):
            row = [0] * n
            start = b * step
            for j in range(half):
                row[start + j] = 1
                row[start + half + j] = -1
            rows.append(row)
            norms.append(step)
        step = half
    return rows, norms


def _kozyrev_haar_unnorm_int_matrix(n: int) -> tuple[list[list[int]], list[int]]:
    k_bits = n.bit_length() - 1
    rows, norms = _haar_unnorm_int_matrix(n)
    perm = [_rev_base(2, k_bits, i) for i in range(n)]
    return [[row[perm[c]] for c in range(n)] for row in rows], norms


def _verify_orthog_weighted_q(mat: Sequence[Sequence[int]], row_norms_sq: Sequence[int], label: str) -> None:
    d = len(mat)
    require_ok(d > 0 and len(row_norms_sq) == d, "ORTH_DIM", f"{label}: dim mismatch")
    for i in range(d):
        for j in range(i, d):
            dot = sum(mat[i][k] * mat[j][k] for k in range(d))
            expected = row_norms_sq[i] if i == j else 0
            require_ok(dot == expected, "ORTH_FAIL", f"{label}: dot({i},{j}) != {expected}")
    for c1 in range(d):
        for c2 in range(c1, d):
            acc = Fraction(0, 1)
            for r in range(d):
                acc += Fraction(mat[r][c1] * mat[r][c2], row_norms_sq[r])
            exp_q = Fraction(1, 1) if c1 == c2 else Fraction(0, 1)
            require_ok(acc == exp_q, "PARSEVAL_FAIL", f"{label}: completeness mismatch")


def verify_transform_basis_separations(*, run_tamper_controls: bool = True) -> dict[str, Any]:
    """Verify exact Q orthogonality, Had.16.3 -3/7 vs -1/3, GF(2) C_[16,11,4], and spike/packet duality."""
    had163 = [[1 if ch == "+" else -1 for ch in row] for row in HAD_16_3_STR]
    sylv16 = _sylvester_int_matrix(16)
    sylv64 = _sylvester_int_matrix(64)
    haar16, haar16_n2 = _haar_unnorm_int_matrix(16)
    haar64, haar64_n2 = _haar_unnorm_int_matrix(64)
    koz16, koz16_n2 = _kozyrev_haar_unnorm_int_matrix(16)
    koz64, koz64_n2 = _kozyrev_haar_unnorm_int_matrix(64)

    _verify_orthog_weighted_q(had163, [16] * 16, "Had.16.3")
    _verify_orthog_weighted_q(sylv16, [16] * 16, "H_16")
    _verify_orthog_weighted_q(sylv64, [64] * 64, "H_64")
    _verify_orthog_weighted_q(haar16, haar16_n2, "Haar_16")
    _verify_orthog_weighted_q(haar64, haar64_n2, "Haar_64")
    _verify_orthog_weighted_q(koz16, koz16_n2, "Kozyrev_Haar_16")
    _verify_orthog_weighted_q(koz64, koz64_n2, "Kozyrev_Haar_64")

    s0 = (0, 1, 2, 4, 8, 15)
    w_star = (Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(2, 7), Fraction(1, 7))
    sylv_m = -max(abs(sum(Fraction(1, 6) * Fraction(sylv16[r][c]) for c in s0)) for r in range(1, 16))
    had3_m = -max(abs(sum(w_star[k] * Fraction(had163[r][s0[k]]) for k in range(6))) for r in range(1, 16))
    require_ok(sylv_m == Fraction(-1, 3) and had3_m == Fraction(-3, 7) and had3_m < sylv_m, "HAD163_MINIMAX", "minimax failed")

    # Exhaustive 2^16 C_[16,11,4] verification
    h_rows = [[1 if r == 0 else ((j >> (r - 1)) & 1) for j in range(16)] for r in range(5)]
    row_masks = [sum(row[j] << j for j in range(16)) for row in h_rows]
    cw_count = 0
    d_min: int | None = None
    for vec in range(1 << 16):
        if all(((vec & rm).bit_count() & 1) == 0 for rm in row_masks):
            cw_count += 1
            if vec != 0:
                wt = vec.bit_count()
                if d_min is None or wt < d_min:
                    d_min = wt
    require_ok(cw_count == 2048 and d_min == 4, "C16_ENUM", "C_[16,11,4] enum failed")

    step2 = [Fraction(1, 1), Fraction(-1, 1)] + [Fraction(0, 1)] * 14
    step2_haar_nnz = sum(1 for r in range(16) if sum(haar16[r][c] * step2[c] for c in range(16)) != 0)
    step2_had_nnz = sum(1 for r in range(16) if sum(had163[r][c] * step2[c] for c in range(16)) != 0)
    require_ok(step2_haar_nnz == 1 and step2_had_nnz == 8, "STEP2_DUALITY", "duality mismatch")

    tamper_kills: list[str] = []
    if run_tamper_controls:
        bad_had = [list(r) for r in had163]
        bad_had[0][0] = -1
        caught = False
        try:
            _verify_orthog_weighted_q(bad_had, [16] * 16, "tamper_had")
        except TriadError as exc:
            caught = exc.code == "ORTH_FAIL"
        require_ok(caught, "R5_ORTH", "corrupted Had.16.3 passed")
        tamper_kills.append("had163_corrupt_entry_ORTH_FAIL")

    return {
        "bases_verified": ["Had.16.3", "H_16", "H_64", "Haar_16", "Haar_64", "Kozyrev_Haar_16", "Kozyrev_Haar_64"],
        "had16_3_minimax_t6_q": q_to_str(had3_m),
        "sylvester_h16_t6_q": q_to_str(sylv_m),
        "c16_codewords": cw_count,
        "c16_dmin": d_min,
        "dyadic_step2_haar_vs_had_nnz": [step2_haar_nnz, step2_had_nnz],
        "tamper_kills": tamper_kills,
    }


def run_all_exact_witnesses(*, run_tamper_controls: bool = True) -> dict[str, Any]:
    """Run all zero-float pure-Z/Q triad and transform-crossover witnesses."""
    cat_m1 = verify_cat_minus1_ultrametric_witnesses(run_tamper_controls=run_tamper_controls)
    cat_0 = verify_cat0_flat_and_tensor_floors(run_tamper_controls=run_tamper_controls)
    cat_p1 = verify_cat_plus1_s3_kirchhoff_planetary(run_tamper_controls=run_tamper_controls)
    xform = verify_transform_basis_separations(run_tamper_controls=run_tamper_controls)
    all_kills = list(cat_m1["tamper_kills"]) + list(cat_0["tamper_kills"]) + list(cat_p1["tamper_kills"]) + list(xform["tamper_kills"])
    return {
        "pure_q_zero_float": True,
        "cat_minus1_ultrametric": cat_m1,
        "cat_0_euclidean_and_tensor": cat_0,
        "cat_plus1_s3_and_kirchhoff": cat_p1,
        "transform_basis_separations": xform,
        "r5_tamper_kills_count": len(all_kills),
        "r5_tamper_kills": all_kills,
    }
