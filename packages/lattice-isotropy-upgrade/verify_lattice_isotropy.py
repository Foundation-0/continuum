#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 LatticeIsotropy Formalization Authors
"""Deterministic exact-arithmetic verifier for LatticeIsotropy + SchurLatticeUpgrade.

Pure standard-library Python. All arithmetic is exact (`int`, `fractions.Fraction`,
and the exact field classes `QPhi` = Q(phi) and `QPhiS2` = Q(phi, sqrt(2)) defined below);
the script contains zero floating-point values, zero true-division operators (`/`), and
zero bare `assert` statements.

Usage:
  python3 -I -B verify_lattice_isotropy.py --check                # full exact + live isolated Lean audit
  python3 -I -B verify_lattice_isotropy.py --test                 # run pytest-compatible boundary/R5 test suite
  python3 -I -B verify_lattice_isotropy.py --check --test         # run both full check and test suite
  python3 -I -B verify_lattice_isotropy.py --check --static-lean  # static Lean audit (explicitly skips live axioms)
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from fractions import Fraction
from operator import mul
from pathlib import Path


class VerificationError(RuntimeError):
    """Raised whenever an exact invariant fails; `code` is a stable machine-readable tag."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"[{code}] {detail}" if detail else f"[{code}]")
        self.code = code
        self.detail = detail


def require(condition: object, code: str, detail: str = "") -> None:
    """Refuse (raise `VerificationError(code)`) unless `condition` is truthy."""
    if not condition:
        raise VerificationError(code, detail)


def expect_rejection(thunk, code: str) -> str:
    """Verify `thunk()` raises `VerificationError` carrying exactly `code`; return `code`."""
    try:
        thunk()
    except VerificationError as exc:
        require(exc.code == code, "CONTROL_WRONG_CODE", f"expected {code}, got {exc.code}")
        return exc.code
    raise VerificationError("CONTROL_NOT_REJECTED", f"expected {code}, call succeeded")


# ---------------------------------------------------------------------------
# Fail-closed filesystem, symlink-safe I/O, and strict JSON parsing
# ---------------------------------------------------------------------------

def _is_regular_no_symlink(path: Path, boundary: Path) -> None:
    """Walk every path segment inside `boundary` using O_DIRECTORY | O_NOFOLLOW."""
    root = boundary.resolve()
    rel = path.resolve().relative_to(root)
    cur = root
    flags_dir = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    # Verify boundary itself is a real directory, not a symlink.
    st_root = os.lstat(boundary)
    require(stat.S_ISDIR(st_root.st_mode) and not stat.S_ISLNK(st_root.st_mode),
            "FS_BOUNDARY_INVALID", str(boundary))
    parts = rel.parts
    for seg in parts[:-1]:
        nxt = cur.joinpath(seg)
        fd = os.open(str(nxt), flags_dir)
        try:
            st = os.fstat(fd)
            require(stat.S_ISDIR(st.st_mode), "FS_NOT_DIR", str(nxt))
        finally:
            os.close(fd)
        cur = nxt


def safe_read_bytes(path: Path, boundary: Path) -> bytes:
    """Read a regular file inside `boundary` without following symlinks or blocking on FIFOs."""
    _is_regular_no_symlink(path, boundary)
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise VerificationError("FS_OPEN_ERROR", f"{path.name}: {exc}") from exc
    try:
        st_before = os.fstat(fd)
        require(stat.S_ISREG(st_before.st_mode), "FS_NOT_REGULAR", path.name)
        chunks = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        st_after = os.fstat(fd)
        require(stat.S_ISREG(st_after.st_mode) and st_after.st_size == st_before.st_size,
                "FS_CONCURRENT_CHANGE", path.name)
    finally:
        os.close(fd)
    return b"".join(chunks)


def safe_read_text(path: Path, boundary: Path) -> str:
    """Read LF-only UTF-8 text safely inside `boundary`."""
    raw = safe_read_bytes(path, boundary)
    require(b"\r" not in raw, "FS_CRLF_FOUND", path.name)
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError("FS_UTF8_ERROR", f"{path.name}: {exc}") from exc


def _reject_dup_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        require(k not in out, "JSON_DUP_KEY", k)
        out[k] = v
    return out


def _reject_json_float(token: str) -> object:
    raise VerificationError("JSON_FLOAT_DISALLOWED", token)


def _reject_json_const(token: str) -> object:
    raise VerificationError("JSON_NONFINITE_CONST", token)


def parse_json_strict(text: str) -> object:
    """Strict JSON parser rejecting duplicate keys, floats, and NaN/Infinity constants."""
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_float=_reject_json_float,
            parse_constant=_reject_json_const,
        )
    except VerificationError:
        raise
    except (ValueError, TypeError) as exc:
        raise VerificationError("JSON_PARSE_ERROR", str(exc)) from exc


# ---------------------------------------------------------------------------
# Exact arithmetic: int, Fraction, Q(phi), Q(phi, sqrt(2))
# ---------------------------------------------------------------------------

def frac_inv(x: Fraction | int) -> Fraction:
    """Exact reciprocal without the `/` operator."""
    require(type(x) is int or isinstance(x, Fraction), "FRAC_INV_TYPE", str(type(x)))
    fx = Fraction(x)
    require(fx != 0, "FRAC_INV_ZERO")
    return Fraction(fx.denominator, fx.numerator)


def int_gcd(x: int, y: int) -> int:
    require(type(x) is int and type(y) is int, "GCD_TYPE")
    x, y = abs(x), abs(y)
    while y:
        x, y = y, x % y
    return x


def isqrt_exact(n: int) -> int:
    """Integer square root floor(sqrt(n)) for n >= 0 by Newton iteration (exact integers only)."""
    require(type(n) is int and n >= 0, "ISQRT_NEGATIVE", f"n={n}")
    x = n
    y = (x + 1) >> 1
    while y < x:
        x = y
        y = (x + (n // x)) >> 1
    return x


def sign_nonneg_p_q5(p: Fraction | int, q: Fraction | int) -> bool:
    """Exact test p + q*sqrt(5) >= 0."""
    return (p >= 0 and q >= 0) or (p >= 0 and q < 0 and p * p >= 5 * q * q) or (
        p < 0 and q >= 0 and 5 * q * q >= p * p)


class QPhi:
    """Exact element a + b*phi of Q(phi), phi^2 = phi + 1 (coefficients int or Fraction)."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        require((type(a) is int or isinstance(a, Fraction)) and (type(b) is int or isinstance(b, Fraction)),
                "QPHI_COEFF_TYPE")
        self.a = a
        self.b = b

    def __repr__(self) -> str:
        return f"QPhi({self.a}, {self.b})"

    def __eq__(self, other: object) -> bool:
        o = as_qphi(other)
        return self.a == o.a and self.b == o.b

    def __hash__(self) -> int:
        return hash((Fraction(self.a), Fraction(self.b)))

    def __neg__(self) -> QPhi:
        return QPhi(-self.a, -self.b)

    def __add__(self, other: object) -> QPhi:
        o = as_qphi(other)
        return QPhi(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, other: object) -> QPhi:
        o = as_qphi(other)
        return QPhi(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: object) -> QPhi:
        return as_qphi(other) - self

    def __mul__(self, other: object) -> QPhi:
        o = as_qphi(other)
        return QPhi(self.a * o.a + self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)

    __rmul__ = __mul__

    def conj(self) -> QPhi:
        return QPhi(self.a + self.b, -self.b)

    def norm(self) -> Fraction | int:
        return self.a * self.a + self.a * self.b - self.b * self.b

    def inv(self) -> QPhi:
        require(not self.is_zero(), "QPHI_INV_ZERO")
        n_inv = frac_inv(self.norm())
        c = self.conj()
        return QPhi(c.a * n_inv, c.b * n_inv)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def nonneg(self) -> bool:
        return sign_nonneg_p_q5(2 * self.a + self.b, self.b)

    def pos(self) -> bool:
        return self.nonneg() and not self.is_zero()

    def denominators(self) -> tuple[int, int]:
        return (Fraction(self.a).denominator, Fraction(self.b).denominator)


def as_qphi(x: object) -> QPhi:
    return x if isinstance(x, QPhi) else QPhi(x, 0)


PHI = QPhi(0, 1)
PHI_INV = QPhi(-1, 1)
PHI_SQ = QPhi(1, 1)
PHI_INV_SQ = QPhi(2, -1)
SQRT5 = QPhi(-1, 2)


class QPhiS2:
    """Exact element u + v*sqrt(2) of Q(phi, sqrt(2)) with u, v in Q(phi)."""

    __slots__ = ("u", "v")

    def __init__(self, u: object, v: object = 0) -> None:
        self.u = as_qphi(u)
        self.v = as_qphi(v)

    def __repr__(self) -> str:
        return f"QPhiS2({self.u}, {self.v})"

    def __eq__(self, other: object) -> bool:
        o = as_qphis2(other)
        return self.u == o.u and self.v == o.v

    def __hash__(self) -> int:
        return hash((self.u, self.v))

    def __neg__(self) -> QPhiS2:
        return QPhiS2(-self.u, -self.v)

    def __add__(self, other: object) -> QPhiS2:
        o = as_qphis2(other)
        return QPhiS2(self.u + o.u, self.v + o.v)

    __radd__ = __add__

    def __sub__(self, other: object) -> QPhiS2:
        o = as_qphis2(other)
        return QPhiS2(self.u - o.u, self.v - o.v)

    def __rsub__(self, other: object) -> QPhiS2:
        return as_qphis2(other) - self

    def __mul__(self, other: object) -> QPhiS2:
        o = as_qphis2(other)
        return QPhiS2(self.u * o.u + 2 * (self.v * o.v), self.u * o.v + self.v * o.u)

    __rmul__ = __mul__

    def conj(self) -> QPhiS2:
        return QPhiS2(self.u, -self.v)

    def norm(self) -> QPhi:
        return self.u * self.u - 2 * (self.v * self.v)

    def inv(self) -> QPhiS2:
        require(not self.is_zero(), "QPHIS2_INV_ZERO")
        n_inv = self.norm().inv()
        return QPhiS2(self.u * n_inv, -(self.v * n_inv))

    def is_zero(self) -> bool:
        return self.u.is_zero() and self.v.is_zero()

    def nonneg(self) -> bool:
        un, vn = self.u.nonneg(), self.v.nonneg()
        return (un and vn) or (un and not vn and (self.u * self.u - 2 * (self.v * self.v)).nonneg()) or (
            vn and not un and (2 * (self.v * self.v) - self.u * self.u).nonneg())

    def pos(self) -> bool:
        return self.nonneg() and not self.is_zero()

    def coefficients(self) -> tuple:
        return (self.u.a, self.u.b, self.v.a, self.v.b)


def as_qphis2(x: object) -> QPhiS2:
    return x if isinstance(x, QPhiS2) else QPhiS2(x, 0)


SQRT2 = QPhiS2(0, 1)


def dot_vec(u: tuple, v: tuple):
    require(len(u) == len(v) and len(u) > 0, "VEC_LEN_MISMATCH", f"{len(u)} vs {len(v)}")
    acc = u[0] * v[0]
    for a, b in zip(u[1:], v[1:]):
        acc = acc + a * b
    return acc


def scale_vec(c, u: tuple) -> tuple:
    require(len(u) > 0, "VEC_EMPTY")
    return tuple(c * x for x in u)


def add_vec(u: tuple, v: tuple) -> tuple:
    require(len(u) == len(v) and len(u) > 0, "VEC_LEN_MISMATCH", f"{len(u)} vs {len(v)}")
    return tuple(a + b for a, b in zip(u, v))


def sub_vec(u: tuple, v: tuple) -> tuple:
    require(len(u) == len(v) and len(u) > 0, "VEC_LEN_MISMATCH", f"{len(u)} vs {len(v)}")
    return tuple(a - b for a, b in zip(u, v))


# Fast Z[phi]^4 vectors: flat 8-tuples (a0, b0, a1, b1, a2, b2, a3, b3) of ints.

def zdot(u: tuple, v: tuple) -> tuple[int, int]:
    require(len(u) == 8 and len(v) == 8, "ZVEC_LEN", f"{len(u)} vs {len(v)}")
    a0, b0, a1, b1, a2, b2, a3, b3 = u
    c0, d0, c1, d1, c2, d2, c3, d3 = v
    bd = b0 * d0 + b1 * d1 + b2 * d2 + b3 * d3
    return (a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + bd,
            a0 * d0 + a1 * d1 + a2 * d2 + a3 * d3 + b0 * c0 + b1 * c1 + b2 * c2 + b3 * c3 + bd)


def zmul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def zle(x: tuple[int, int], y: tuple[int, int]) -> bool:
    """Exact x <= y in Z[phi]."""
    da, db = y[0] - x[0], y[1] - x[1]
    return sign_nonneg_p_q5(2 * da + db, db)


def zvec(q: tuple) -> tuple:
    """QPhi 4-vector (strictly integral coefficients) -> flat int 8-tuple."""
    require(len(q) == 4, "ZVEC_LEN", f"len={len(q)}")
    out = []
    for x in q:
        qx = as_qphi(x)
        fa, fb = Fraction(qx.a), Fraction(qx.b)
        require(fa.denominator == 1 and fb.denominator == 1, "Z_NOT_INTEGRAL", f"{qx}")
        out.append(int(fa.numerator))
        out.append(int(fb.numerator))
    return tuple(out)


def zvec_to_qphi(z: tuple) -> tuple:
    require(len(z) == 8, "ZVEC_LEN", f"len={len(z)}")
    return tuple(QPhi(z[2 * k], z[2 * k + 1]) for k in range(4))


def zscale(c: tuple[int, int], z: tuple) -> tuple:
    require(len(z) == 8, "ZVEC_LEN", f"len={len(z)}")
    return tuple(t for k in range(4) for t in zmul(c, (z[2 * k], z[2 * k + 1])))


def zadd(u: tuple, v: tuple) -> tuple:
    require(len(u) == 8 and len(v) == 8, "ZVEC_LEN", f"{len(u)} vs {len(v)}")
    return tuple(a + b for a, b in zip(u, v))


def even_permutations(seq: tuple) -> list[tuple]:
    out = []
    for perm in itertools.permutations(range(len(seq))):
        inversions = sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm)) if perm[i] > perm[j])
        out.extend([tuple(seq[k] for k in perm)] * (1 - inversions % 2))
    return out


def cheb_c_poly(n: int) -> list[int]:
    """Monic Chebyshev polynomial C_n(x) = 2*T_n(x/2) as coefficient list [c_0, ..., c_n]."""
    require(type(n) is int and n >= 0, "CHEB_DEG_INVALID", f"n={n}")
    prev2, prev1 = [2], [0, 1]
    for _ in range(n - 1):
        curr = [0] + prev1
        for i, c in enumerate(prev2):
            curr[i] -= c
        prev2, prev1 = prev1, curr
    return [prev2, prev1][min(n, 1)]


def eval_poly(coeffs: list[int], x):
    acc = x * 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_mod_monic(p: list[int], mod_poly: list[int]) -> list[int]:
    """Exact remainder of p modulo a monic integer polynomial."""
    require(len(mod_poly) >= 1 and mod_poly[-1] == 1, "POLY_MOD_NOT_MONIC", f"{mod_poly}")
    res = list(p)
    deg_m = len(mod_poly) - 1
    while len(res) > deg_m:
        lead = res[-1]
        shift = len(res) - 1 - deg_m
        for i in range(deg_m + 1):
            res[shift + i] -= lead * mod_poly[i]
        res.pop()
    while res and res[-1] == 0:
        res.pop()
    return res


# ---------------------------------------------------------------------------
# Algebraic obstruction validators
# ---------------------------------------------------------------------------

def verify_non_monic_quad_obstruction(a: int, b: int, c: int) -> int:
    """a*y^2 + b*y + c (a > 0, primitive, irreducible over Q, a != 1) has no algebraic-integer root."""
    require(type(a) is int and type(b) is int and type(c) is int, "QUAD_NOT_INT")
    require(a > 0, "QUAD_LEADING_NOT_POSITIVE", f"a={a}")
    require(int_gcd(int_gcd(a, b), c) == 1, "QUAD_NOT_PRIMITIVE", f"({a},{b},{c})")
    disc = b * b - 4 * a * c
    root = isqrt_exact(abs(disc))
    require(disc < 0 or root * root != disc, "QUAD_REDUCIBLE", f"disc={disc}")
    require(a != 1, "QUAD_MONIC_NO_OBSTRUCTION", f"({a},{b},{c})")
    return disc


def verify_cheb_nonintegral_qphi(y: QPhi, q_max: int, base: int) -> None:
    """Finite spot-check (q = 1..q_max) accompanying the all-q Lean proof:
    C_q(y) has maximal coefficient denominator exactly base^q (not in Z[phi])."""
    require(type(q_max) is int and q_max >= 1, "Q_MAX_INVALID", f"q_max={q_max}")
    require(type(base) is int and base >= 2, "BASE_INVALID", f"base={base}")
    for q in range(1, q_max + 1):
        dens = eval_poly(cheb_c_poly(q), y).denominators()
        require(all(base ** q % d == 0 for d in dens) and max(dens) == base ** q,
                "CHEB_DENOMINATOR", f"q={q} dens={dens}")


# ---------------------------------------------------------------------------
# Part A: V120 geometry, tetrahedral cells, dual V600, dodecahedral cells, pi/6 duality
# ---------------------------------------------------------------------------

Z_ZERO = (0, 0)
Z_PHI = (0, 1)
Z_PHI_INV = (-1, 1)
Z_PHI_SQ = (1, 1)
Z_PHI_INV_SQ = (2, -1)
Z_SQRT5 = (-1, 2)


def zv(*coords: tuple[int, int]) -> tuple:
    require(len(coords) == 4, "ZVEC_LEN", f"len={len(coords)}")
    return tuple(c for p in coords for c in p)


def zneg(x: tuple[int, int]) -> tuple[int, int]:
    return (-x[0], -x[1])


def build_v120() -> list[tuple]:
    """2*V120 (norm^2 = 4) in Z[phi]^4: 8 axis + 16 half + 96 golden vertices."""
    verts = []
    for pos in range(4):
        for s in (2, -2):
            coords = [Z_ZERO] * 4
            coords[pos] = (s, 0)
            verts.append(zv(*coords))
    for signs in itertools.product((1, -1), repeat=4):
        verts.append(zv(*[(s, 0) for s in signs]))
    for s0, s1, s2 in itertools.product((1, -1), repeat=3):
        base = (zmul((s0, 0), Z_PHI), (s1, 0), zmul((s2, 0), Z_PHI_INV), Z_ZERO)
        verts.extend(zv(*p) for p in even_permutations(base))
    return verts


def build_v600_orbits() -> list[list[tuple]]:
    """Explicit 8-orbit construction of sqrt(8)*V600 (norm^2 = 8): 24+64+64+64+96+96+96+96 = 600."""
    def signed13(x: tuple[int, int], y: tuple[int, int]) -> list[tuple]:
        out = []
        for s in itertools.product((1, -1), repeat=4):
            for pos in range(4):
                coords = [zmul((s[k], 0), x if k == pos else y) for k in range(4)]
                out.append(zv(*coords))
        return out

    o1 = []
    for i, j in itertools.combinations(range(4), 2):
        for a, b in itertools.product((2, -2), repeat=2):
            coords = [Z_ZERO] * 4
            coords[i], coords[j] = (a, 0), (b, 0)
            o1.append(zv(*coords))

    def even_signed(vals: tuple, fixed_first: int | None) -> list[tuple]:
        out = []
        free = [k for k in range(4) if vals[k] != Z_ZERO and k != fixed_first]
        for s in itertools.product((1, -1), repeat=len(free)):
            coords = list(vals)
            for k, sk in zip(free, s):
                coords[k] = zmul((sk, 0), vals[k])
            out.extend(zv(*p) for p in even_permutations(tuple(coords)))
        return out

    o5 = even_signed((Z_PHI_SQ, Z_PHI_INV_SQ, (1, 0), Z_ZERO), None)
    o6 = even_signed((Z_SQRT5, Z_PHI_INV, Z_PHI, Z_ZERO), None)
    o7a = even_signed(((2, 0), (1, 0), Z_PHI, Z_PHI_INV), 0)
    o7b = even_signed(((-2, 0), (1, 0), Z_PHI, Z_PHI_INV), 0)
    return [o1, signed13(Z_SQRT5, (1, 0)), signed13(Z_PHI_INV_SQ, Z_PHI), signed13(Z_PHI_SQ, Z_PHI_INV),
            o5, o6, o7a, o7b]


def verify_v120_shell(v120: list[tuple], nn: tuple[int, int] = (0, 2)) -> list[list[int]]:
    """Cardinality 120, distinctness, norm 4, nearest-neighbour bound <= 2*phi, kissing degree 12."""
    require(len(v120) == 120, "V120_CARD", f"got {len(v120)}")
    require(len(set(v120)) == 120, "V120_DUPLICATE")
    require({zdot(v, v) for v in v120} == {(4, 0)}, "V120_NORM")
    adj: list[list[int]] = []
    for i, u in enumerate(v120):
        dots = [zdot(u, w) for w in v120]
        require(all(zle(d, nn) for k, d in enumerate(dots) if k != i), "V120_NN_BOUND", f"vertex {i}")
        adj.append([k for k, d in enumerate(dots) if d == nn])
        require(len(adj[i]) == 12, "V120_KISSING", f"deg({i})={len(adj[i])}")
    return adj


def enumerate_tetrahedra(adj: list[list[int]]) -> list[tuple[int, int, int, int]]:
    adj_sets = [set(n) for n in adj]
    tets = []
    for a in range(len(adj)):
        for b in adj[a]:
            common = sorted(c for c in adj_sets[a] & adj_sets[b] if c > b) if b > a else []
            tets.extend((a, b, c, d) for c in common for d in common if d > c and d in adj_sets[c])
    return tets


def verify_v120_cells(v120: list[tuple], tets: list[tuple], expected_cells: int = 600) -> list[tuple]:
    """All 600 tetrahedral cells: exact covering cosine (2+3*phi)/8 and Voronoi optimality (4 ties)."""
    require(len(tets) == expected_cells, "V120_CELL_COUNT", f"got {len(tets)}")
    dual = []
    for cell in tets:
        s = zadd(zadd(v120[cell[0]], v120[cell[1]]), zadd(v120[cell[2]], v120[cell[3]]))
        d0 = zdot(s, v120[cell[0]])
        require(all(zdot(s, v120[k]) == d0 for k in cell), "V120_CELL_EQUIDISTANT", f"cell {cell}")
        lhs = zmul((8, 0), zmul(d0, d0))
        rhs = zmul((8, 12), zdot(s, s))
        w = zscale(Z_PHI_INV_SQ, s)
        require(lhs == rhs and zdot(w, w) == (8, 0), "V120_CELL_COS_SQ", f"cell {cell}")
        dots = [zdot(s, v) for v in v120]
        require(all(zle(d, d0) for d in dots), "V120_CELL_VORONOI", f"cell {cell}")
        require(dots.count(d0) == 4, "V120_CELL_TIES", f"cell {cell}")
        dual.append(w)
    require(len(set(dual)) == expected_cells, "V600_DUAL_CARD", f"got {len(set(dual))}")
    return dual


def verify_v600_orbit_construction(dual: list[tuple], orbits: list[list[tuple]]) -> list[tuple]:
    """Exact set equality between the 600 dual circumcenters and the explicit 8-orbit construction."""
    sizes = [len(o) for o in orbits]
    require(sizes == [24, 64, 64, 64, 96, 96, 96, 96], "V600_ORBIT_SIZES", f"{sizes}")
    flat = [w for o in orbits for w in o]
    require(len(set(flat)) == 600, "V600_ORBIT_DUPLICATE")
    require(set(flat) == set(dual), "V600_ORBIT_MISMATCH")
    return sorted(flat)


def count_directed_5_cycles(nodes: list[int], nbrs: dict[int, set[int]]) -> int:
    count = 0
    for a in nodes:
        for b in nbrs[a]:
            for c in nbrs[b] - {a}:
                for d in nbrs[c] - {a, b}:
                    count += sum(1 for e in nbrs[d] - {a, b, c} if a in nbrs[e])
    return count


def verify_v600_edge_graph(v600: list[tuple], edge_dot: tuple[int, int] = (-2, 6)) -> tuple[int, int]:
    """Global V600 edge graph: every vertex has exactly 4 nearest neighbours at `edge_dot`."""
    deg_set = set()
    for k, w in enumerate(v600):
        dots = [zdot(w, x) for m, x in enumerate(v600) if m != k]
        require(all(zle(d, edge_dot) for d in dots), "V600_NN_BOUND", f"vertex {k}")
        deg_set.add(dots.count(edge_dot))
    require(deg_set == {4}, "V600_EDGE_DEGREE", f"{deg_set}")
    return edge_dot


def verify_v600_cells(v120: list[tuple], tets: list[tuple], dual: list[tuple], v600: list[tuple],
                      edge_dot: tuple[int, int] = (-2, 6)) -> tuple[int, int]:
    """All 120 dodecahedral cells of V600 (20 vertices, cubic, 12 pentagons, membership 4) + edge graph."""
    index = {w: k for k, w in enumerate(v600)}
    membership = [0] * len(v600)
    for a, v in enumerate(v120):
        cell = sorted(index[dual[t]] for t, tet in enumerate(tets) if a in tet)
        require(len(cell) == 20, "V600_CELL_SIZE", f"vertex {a}")
        dots = [zdot(v, w) for w in v600]
        top = dots[cell[0]]
        require(all(zle(d, top) for d in dots), "V600_CELL_VORONOI", f"vertex {a}")
        require(sorted(k for k, d in enumerate(dots) if d == top) == cell, "V600_CELL_ARGMAX", f"vertex {a}")
        nbrs = {k: {m for m in cell if m != k and zdot(v600[k], v600[m]) == edge_dot} for k in cell}
        require(all(len(n) == 3 for n in nbrs.values()), "V600_CELL_CUBIC", f"vertex {a}")
        require(count_directed_5_cycles(cell, nbrs) == 120, "V600_CELL_PENTAGONS", f"vertex {a}")
        for k in cell:
            membership[k] += 1
    require(set(membership) == {4}, "V600_CELL_MEMBERSHIP")
    return verify_v600_edge_graph(v600, edge_dot)


def verify_pi_over_6_duality(cos_a: QPhi, cos_b: QPhi) -> None:
    """Exact algebraic cosine identities for A + B = pi/3 (half-angle sum pi/6)."""
    require(cos_a.pos() and (1 - cos_a).pos(), "DUALITY_COS_A_RANGE", f"{cos_a}")
    require(cos_b.pos() and (1 - cos_b).pos(), "DUALITY_COS_B_RANGE", f"{cos_b}")
    require((cos_a * cos_b - Fraction(1, 2)).pos(), "DUALITY_SINE_PRODUCT_SIGN")
    require(cos_a * cos_a + cos_b * cos_b - cos_a * cos_b == Fraction(3, 4), "DUALITY_PI_OVER_3")


def verify_part_a_identities(edge_dot: tuple[int, int], phi: QPhi = PHI,
                             annihilator_pi10: list[int] | None = None,
                             cov_cos_sq: QPhi | None = None) -> tuple[QPhi, QPhi]:
    annihilator_pi10 = [5, 0, -5, 0, 1] if annihilator_pi10 is None else annihilator_pi10
    cov_cos_sq = QPhi(Fraction(2, 8), Fraction(3, 8)) if cov_cos_sq is None else cov_cos_sq
    require(eval_poly(cheb_c_poly(5), phi) == -2 and eval_poly(cheb_c_poly(10), phi) == 2, "A_CHEB5_PHI")
    c10_plus_2 = cheb_c_poly(10)
    c10_plus_2[0] += 2
    require(poly_mod_monic(cheb_c_poly(5), annihilator_pi10) == []
            and poly_mod_monic(c10_plus_2, annihilator_pi10) == [], "A_CHEB5_PI10")
    y_cov = 4 * cov_cos_sq - 2
    y_pack600 = 2 * QPhi(Fraction(edge_dot[0], 8), Fraction(edge_dot[1], 8))
    gap = QPhi(Fraction(2, 4), Fraction(1, 4)) - cov_cos_sq
    require(y_cov == QPhi(-1, Fraction(3, 2))
            and 4 * y_cov * y_cov + 2 * y_cov - 11 == 0
            and gap == QPhi(Fraction(1, 4), Fraction(-1, 8)) and gap.pos(), "A_Y_COV")
    require(4 * y_pack600 * y_pack600 - 2 * y_pack600 - 11 == 0, "A_Y_PACK600_QUAD")
    require(phi * phi - phi - 1 == 0, "A_Y_PACK120_QUAD")
    verify_non_monic_quad_obstruction(4, 2, -11)
    verify_non_monic_quad_obstruction(4, -2, -11)
    verify_cheb_nonintegral_qphi(y_cov, 30, 2)
    verify_pi_over_6_duality(y_cov * Fraction(1, 2), y_pack600 * Fraction(1, 2))
    return y_cov, y_pack600


def verify_part_a() -> dict:
    v120 = build_v120()
    adj = verify_v120_shell(v120)
    tets = enumerate_tetrahedra(adj)
    dual = verify_v120_cells(v120, tets)
    v600 = verify_v600_orbit_construction(dual, build_v600_orbits())
    edge_dot = verify_v600_cells(v120, tets, dual, v600)
    y_cov, y_pack600 = verify_part_a_identities(edge_dot)
    return {"v120": v120, "v600": v600, "tets": tets, "y_cov": y_cov, "y_pack600": y_pack600}


# ---------------------------------------------------------------------------
# Part B: fourth-moment (Zener) isotropy
# ---------------------------------------------------------------------------

def odd_multiplicity(idx: tuple) -> bool:
    return any(idx.count(k) % 2 == 1 for k in set(idx))


def _is_pos_val(val) -> bool:
    if isinstance(val, QPhi):
        return val.pos()
    if isinstance(val, QPhiS2):
        return val.pos()
    return val > 0


def four_design_moments(shell: list[tuple], dim: int, zero) -> tuple:
    """Full symmetric fourth-moment tensor over sorted index tuples; requires non-degenerate beta > 0."""
    require(len(shell) > 0 and all(len(v) == dim for v in shell), "MOMENT_SHAPE", f"dim={dim}")
    alphas, betas = set(), set()
    for idx in itertools.combinations_with_replacement(range(dim), 4):
        m = zero
        for v in shell:
            m = m + v[idx[0]] * v[idx[1]] * v[idx[2]] * v[idx[3]]
        require(m == zero or not odd_multiplicity(idx), "MOMENT_ODD_NONZERO", f"{idx}")
        if len(set(idx)) == 1:
            alphas.add(m)
        if idx[0] == idx[1] != idx[2] == idx[3]:
            betas.add(m)
    require(len(alphas) == 1, "MOMENT_ALPHA_NONUNIFORM", f"{alphas}")
    require(len(betas) == 1, "MOMENT_BETA_NONUNIFORM", f"{betas}")
    alpha, beta = alphas.pop(), betas.pop()
    require(_is_pos_val(alpha) and _is_pos_val(beta), "MOMENT_DEGENERATE_ZERO", f"{alpha} {beta}")
    return (alpha, beta)


def verify_four_design_zener(shell: list[tuple], dim: int, zero=0) -> tuple:
    """Non-degenerate moments (beta > 0) plus Zener isotropy A = 2*beta/(alpha - beta) = 1 (alpha = 3*beta)."""
    alpha, beta = four_design_moments(shell, dim, zero)
    require(alpha == 3 * beta, "ZENER_ANISOTROPIC", f"alpha={alpha} beta={beta}")
    return (alpha, beta)


def build_dn_shell(n: int) -> list[tuple]:
    require(type(n) is int and n >= 2, "DN_DIM_INVALID", f"n={n}")
    vecs = []
    for i, j in itertools.combinations(range(n), 2):
        for si, sj in itertools.product((1, -1), repeat=2):
            v = [0] * n
            v[i], v[j] = si, sj
            vecs.append(tuple(v))
    return vecs


def verify_dn_family(n: int, shell: list[tuple] | None = None) -> tuple[int, int]:
    """D_n: alpha = 4(n-1), beta = 4, cleared Zener (n-2)*2*beta = 2*(alpha-beta), isotropic iff n = 4,
    plus exact directional quartic sum check."""
    require(type(n) is int and n >= 3, "DN_DIM_INVALID", f"n={n}")
    if shell is None:
        shell = build_dn_shell(n)
    require(len(shell) == 2 * n * (n - 1) and len(set(shell)) == len(shell), "DN_CARD", f"n={n}")
    alpha, beta = four_design_moments(shell, n, 0)
    require(alpha == 4 * (n - 1) and beta == 4, "DN_MOMENTS", f"n={n} alpha={alpha} beta={beta}")
    require((n - 2) * 2 * beta == 2 * (alpha - beta), "DN_ZENER_RATIO", f"n={n}")
    require((alpha == 3 * beta) == (n == 4), "DN_ISOTROPY_IFF_4", f"n={n}")
    for u in (tuple(range(1, n + 1)), tuple((-1) ** k * (k * k + 1) for k in range(n))):
        direct = sum(dot_vec(v, u) ** 4 for v in shell)
        s2 = sum(x * x for x in u)
        formula = 3 * beta * s2 * s2 + (alpha - 3 * beta) * sum(x ** 4 for x in u)
        require(direct == formula, "DN_QUARTIC_IDENTITY", f"n={n} u={u}")
    return (alpha, beta)


def build_two_e8_shell() -> list[tuple]:
    vecs = []
    for i, j in itertools.combinations(range(8), 2):
        for si, sj in itertools.product((2, -2), repeat=2):
            v = [0] * 8
            v[i], v[j] = si, sj
            vecs.append(tuple(v))
    for signs in itertools.product((1, -1), repeat=7):
        prod = 1
        for s in signs:
            prod *= s
        vecs.append(signs + (prod,))
    return vecs


def build_golay_rows() -> list[int]:
    """Generator [I_12 | B] of the extended binary Golay code from quadratic residues mod 11."""
    zero_or_qr = {0} | {(x * x) % 11 for x in range(1, 11)}
    rows = [1 | sum(1 << (13 + j) for j in range(11))]
    for i in range(1, 12):
        rows.append((1 << i) | (1 << 12) | sum(1 << (13 + j) for j in range(11) if (j - (i - 1)) % 11 in zero_or_qr))
    return rows


def verify_golay_g24(rows: list[int]) -> tuple[list[int], list[int]]:
    """[24,12,8] Golay code: 12 rows of 24 bits, self-orthogonal, rank 12, weight enumerator
    (1, 759, 2576, 759, 1), and octad 1-/2-design parameters lambda_1 = 253, lambda_2 = 77."""
    require(len(rows) == 12 and all(type(r) is int and 0 <= r < (1 << 24) for r in rows), "GOLAY_ROW_SHAPE")
    require(all((a & b).bit_count() % 2 == 0 for a in rows for b in rows), "GOLAY_NOT_SELF_ORTHOGONAL")
    codewords = [0]
    for r in rows:
        codewords.extend([c ^ r for c in codewords])
    require(len(set(codewords)) == 4096, "GOLAY_RANK")
    spectrum: dict[int, int] = {}
    for c in codewords:
        spectrum[c.bit_count()] = spectrum.get(c.bit_count(), 0) + 1
    octads = [c for c in codewords if c.bit_count() == 8]
    pair_counts = {sum(1 for o in octads if o >> i & 1 and o >> j & 1) for i, j in itertools.combinations(range(24), 2)}
    require(spectrum == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
            and {sum(1 for o in octads if o >> i & 1) for i in range(24)} == {253}
            and pair_counts == {77}, "GOLAY_SPECTRUM", f"{spectrum}")
    return codewords, octads


_RES4 = {x: x & 3 for x in range(-8, 9)}
_ABS = {x: abs(x) for x in range(-8, 9)}
_NEG = {x: 49 if x < 0 else 48 for x in range(-8, 9)}
_PARITY = bytes.maketrans(bytes([0, 1, 2, 3]), bytes([0, 1, 0, 1]))
_RES_IS_1 = bytes.maketrans(bytes([0, 1, 2, 3]), b"0100")
_RES_IS_2 = bytes.maketrans(bytes([0, 1, 2, 3]), b"0010")


def build_leech_min_vectors(codewords: list[int], octads: list[int]) -> list[tuple]:
    """Three Conway-Sloane shapes of minimal vectors of sqrt(8)*Lambda_24 (SPLAG Ch. 4 Sec. 11)."""
    vecs = []
    for i, j in itertools.combinations(range(24), 2):
        for si, sj in itertools.product((4, -4), repeat=2):
            v = [0] * 24
            v[i], v[j] = si, sj
            vecs.append(tuple(v))
    even8 = [s for s in itertools.product((2, -2), repeat=8) if s.count(-2) % 2 == 0]
    for o in octads:
        supp = [k for k in range(24) if o >> k & 1]
        for s in even8:
            v = [0] * 24
            for k, x in zip(supp, s):
                v[k] = x
            vecs.append(tuple(v))
    for c in codewords:
        signs = [1 - 2 * (c >> j & 1) for j in range(24)]
        for i in range(24):
            v = list(signs)
            v[i] = -3 * signs[i]
            vecs.append(tuple(v))
    return vecs


def leech_shape_counts(code_weights: dict[int, int]) -> dict[str, int]:
    """Shape count derivation under Conway-Sloane's G_24 residue characterization of sqrt(8)*Lambda_24.
    Explicitly requires zero weight-4 codewords (so the n4=1, n2=4 even shape is empty)."""
    require(code_weights.get(4, 0) == 0, "LEECH_WEIGHT4_PRESENT", f"w4={code_weights.get(4, 0)}")
    counts = {
        "even_2x4_0x2": 4 * 276,
        "even_1x4_4x2": 0,
        "even_0x4_8x2": code_weights.get(8, 0) * 128,
    }
    odd = [(n3, n5) for n3 in range(25) for n5 in range(25 - n3) if 8 * n3 + 24 * n5 == 8]
    require(odd == [(1, 0)], "LEECH_ODD_SHAPES", f"{odd}")
    counts["odd_1x3_23x1"] = 24 * sum(code_weights.values())
    return counts


def verify_leech_196560(codewords: list[int], octads: list[int], rows: list[int],
                        vecs_override: list[tuple] | None = None) -> dict:
    """Explicit enumeration + per-vector checks of all 196,560 constructed Conway-Sloane minimal
    vectors of sqrt(8)*Lambda_24, exact alpha/beta from the enumerated vectors, sign-flip
    invariance proof across all 1,059 unsigned classes and 17,250 odd monomials, plus direct
    summation on 3 representative odd monomials."""
    code_set = set(codewords)
    weights: dict[int, int] = {}
    for c in codewords:
        weights[c.bit_count()] = weights.get(c.bit_count(), 0) + 1
    predicted = leech_shape_counts(weights)
    require(sum(predicted.values()) == 196560, "LEECH_PREDICTED_TOTAL", f"{predicted}")
    vecs = build_leech_min_vectors(codewords, octads) if vecs_override is None else vecs_override
    require(len(vecs) == 196560, "LEECH_COUNT", f"got {len(vecs)}")
    classes: dict[bytes, set[int]] = {}
    norms, parity_ok, sum_ok, golay_ok = set(), set(), set(), set()
    for v in vecs:
        require(len(v) == 24 and all(type(x) is int and -8 <= x <= 8 for x in v), "LEECH_VEC_ENTRY")
        res = bytes(map(_RES4.__getitem__, v))
        m = res[0] & 1
        norms.add(sum(map(mul, v, v)))
        parity_ok.add(res.translate(_PARITY) == bytes([m]) * 24)
        sum_ok.add(sum(v) % 8 == 4 * m)
        golay_ok.add(int(res.translate(_RES_IS_1 if m else _RES_IS_2)[::-1], 2) in code_set)
        classes.setdefault(bytes(map(_ABS.__getitem__, v)), set()).add(int(bytes(map(_NEG.__getitem__, v))[::-1], 2))
    require(norms == {32}, "LEECH_NORM", f"{norms}")
    require(parity_ok == {True}, "LEECH_PARITY_CLASS")
    require(sum_ok == {True}, "LEECH_SUM_MOD8")
    require(golay_ok == {True}, "LEECH_GOLAY_RESIDUES")
    require(sum(len(s) for s in classes.values()) == 196560, "LEECH_DUPLICATE")
    by_shape = {"even_2x4_0x2": 0, "even_1x4_4x2": 0, "even_0x4_8x2": 0, "odd_1x3_23x1": 0}
    for a, signs in classes.items():
        key = "odd_1x3_23x1" if a.count(1) == 23 else f"even_{a.count(4)}x4_{a.count(2)}x2"
        by_shape[key] = by_shape.get(key, 0) + len(signs)
    require(by_shape == predicted, "LEECH_SHAPE_COUNTS", f"{by_shape} vs {predicted}")
    alpha, beta = [0] * 24, {}
    for a, signs in classes.items():
        q = [x * x for x in a]
        for i in range(24):
            alpha[i] += len(signs) * q[i] * q[i]
        for i, j in itertools.combinations([k for k in range(24) if q[k]], 2):
            beta[(i, j)] = beta.get((i, j), 0) + len(signs) * q[i] * q[j]
    require(len(set(alpha)) == 1, "LEECH_ALPHA_NONUNIFORM")
    require(len(beta) == 276 and len(set(beta.values())) == 1, "LEECH_BETA_NONUNIFORM")
    alpha0, beta0 = alpha[0], beta[(0, 1)]
    require(alpha0 > 0 and beta0 > 0 and 24 * alpha0 + 24 * 23 * beta0 == 196560 * 32 * 32 and alpha0 == 3 * beta0,
            "LEECH_ZENER", f"alpha={alpha0} beta={beta0}")
    for a, signs in classes.items():
        supp = int(bytes(48 + (x != 0) for x in a)[::-1], 2)
        require(all({s ^ (r & supp) for s in signs} == signs for r in rows), "LEECH_SIGN_INVARIANCE")
    odd_sets = [sum(1 << k for k in t) for size in (2, 4) for t in itertools.combinations(range(24), size)]
    require(all(any((t & r).bit_count() % 2 for r in rows) for t in odd_sets), "LEECH_ODD_SET_UNCOVERED")
    direct = [sum(v[0] * v[0] * v[0] * v[1] for v in vecs),
              sum(v[0] * v[0] * v[1] * v[2] for v in vecs),
              sum(v[0] * v[1] * v[2] * v[3] for v in vecs)]
    require(direct == [0, 0, 0], "LEECH_DIRECT_ODD_MOMENT", f"{direct}")
    odd_monomial_count = sum(1 for t in itertools.combinations_with_replacement(range(24), 4) if odd_multiplicity(t))
    return {"count": len(vecs), "alpha": alpha0, "beta": beta0, "classes": len(classes),
            "odd_monomials": odd_monomial_count, "direct_odd_spot_checks": len(direct)}


def verify_part_b_shells(v120: list[tuple], e8: list[tuple]) -> tuple:
    v120_q = [zvec_to_qphi(v) for v in v120]
    a120, b120 = verify_four_design_zener(v120_q, 4, QPhi(0))
    require((a120, b120) == (240, 80), "B_V120_MOMENTS", f"{a120} {b120}")
    require(len(e8) == 240 and len(set(e8)) == 240 and {dot_vec(v, v) for v in e8} == {8}, "B_E8_SHELL")
    a8, b8 = verify_four_design_zener(e8, 8, 0)
    require((a8, b8) == (576, 192), "B_E8_MOMENTS", f"{a8} {b8}")
    return (a120, b120), (a8, b8)


def verify_part_b(v120: list[tuple]) -> dict:
    dn = {n: verify_dn_family(n) for n in range(3, 11)}
    v120_m, e8_m = verify_part_b_shells(v120, build_two_e8_shell())
    rows = build_golay_rows()
    codewords, octads = verify_golay_g24(rows)
    leech = verify_leech_196560(codewords, octads, rows)
    return {"dn": dn, "v120": v120_m, "e8": e8_m, "leech": leech, "rows": rows,
            "codewords": codewords, "octads": octads}


# ---------------------------------------------------------------------------
# Part C: V720 covering bound on the H_4 chamber
# ---------------------------------------------------------------------------

V720_COS_SQ_NUM = QPhiS2(QPhi(96, 121), QPhi(57, 86))


def reflect_zphi(n: tuple, v: tuple) -> tuple:
    """s_n(v) = v - (2<v,n>/<n,n>) n for |n|^2 = 4*phi^-2: coefficient <v,n>*phi^2/2, required integral."""
    t = zmul(zdot(v, n), Z_PHI_SQ)
    require(t[0] % 2 == 0 and t[1] % 2 == 0, "H4_REFLECT_NOT_INTEGRAL", f"{t}")
    return zadd(v, zscale((-(t[0] >> 1), -(t[1] >> 1)), n))


def h4_simple_roots() -> list[tuple]:
    t1, t2 = zv((2, 0), Z_ZERO, Z_ZERO, Z_ZERO), zv(Z_PHI, (1, 0), Z_PHI_INV, Z_ZERO)
    t3, t4 = zv(Z_PHI, Z_ZERO, (1, 0), Z_PHI_INV), zv(Z_PHI, Z_PHI_INV, Z_ZERO, (1, 0))
    neg = zscale((-1, 0), t2)
    return [zadd(t1, neg), zadd(t2, zscale((-1, 0), t3)), zadd(t3, zscale((-1, 0), t4)),
            zv(Z_ZERO, Z_PHI_INV_SQ, zneg(Z_PHI_INV), (1, 0))]


def h4_chamber_rays() -> list[tuple]:
    t1, t2, t3 = (zv((2, 0), Z_ZERO, Z_ZERO, Z_ZERO),
                  zv(Z_PHI, (1, 0), Z_PHI_INV, Z_ZERO),
                  zv(Z_PHI, Z_ZERO, (1, 0), Z_PHI_INV))
    r1 = zadd(t1, t2)
    return [t1, r1, zadd(r1, t3), zv(Z_PHI_SQ, Z_PHI_INV, Z_PHI_INV, Z_PHI_INV)]


def verify_h4_system(roots: list[tuple], rays: list[tuple], v120: list[tuple], v600: list[tuple]) -> None:
    """Coxeter-Cartan Gram matrix of H_4, reflection closure of V120 and V600, ray duality."""
    norm = (8, -4)
    require([zdot(r, r) for r in roots] == [norm] * 4, "H4_ROOT_NORM")
    gram = {(i, j): zdot(roots[i], roots[j]) for i, j in itertools.combinations(range(4), 2)}
    expected = {(0, 1): (-4, 2), (0, 2): Z_ZERO, (0, 3): Z_ZERO, (1, 2): (-4, 2), (1, 3): Z_ZERO, (2, 3): (2, -2)}
    require(gram == expected, "H4_CARTAN", f"{gram}")
    sets = (set(v120), set(v600))
    for r in roots:
        require(all((s := reflect_zphi(r, v)) in sets[0] and reflect_zphi(r, s) == v for v in v120), "H4_REFLECT_V120")
        require(all((s := reflect_zphi(r, w)) in sets[1] and reflect_zphi(r, s) == w for w in v600), "H4_REFLECT_V600")
    for i, ray in enumerate(rays):
        dots = [zdot(ray, r) for r in roots]
        require(all(d == Z_ZERO for j, d in enumerate(dots) if j != i), "H4_RAY_ORTHOGONAL", f"ray {i}")
        require(zle(Z_ZERO, dots[i]) and dots[i] != Z_ZERO, "H4_RAY_POSITIVE", f"ray {i}")
    require(rays[0] in sets[0] and rays[3] in sets[1], "H4_CENTERS_MEMBERSHIP")


def verify_chamber_voronoi(rays: list[tuple], v120: list[tuple], v600: list[tuple]) -> None:
    """Voronoi optimality of r0 in V120 and r3 in V600 at all 4 chamber rays, with exact tie counts."""
    ties = []
    for ray in rays:
        for verts, center in ((v120, rays[0]), (v600, rays[3])):
            top = zdot(ray, center)
            dots = [zdot(ray, w) for w in verts]
            require(all(zle(d, top) for d in dots), "C_VORONOI", f"ray {ray}")
            ties.append(dots.count(top))
    require(ties == [1, 20, 2, 5, 3, 2, 4, 1], "C_VORONOI_TIES", f"{ties}")


def lift_rays(rays: list[tuple]) -> list[tuple]:
    scal = [QPhiS2(2), QPhiS2(1), QPhiS2(1), SQRT2]
    return [tuple(c * QPhiS2(x) for x in zvec_to_qphi(r)) for c, r in zip(scal, rays)]


def eval_cert_entry(u: tuple, r: tuple, s: tuple, cos_sq_num: QPhiS2) -> QPhiS2:
    return 151 * (dot_vec(r, u) * dot_vec(s, u)) - 4 * cos_sq_num * dot_vec(r, s)


def bisector_rays(rays_s2: list[tuple]) -> tuple:
    ray0, ray1, ray2, ray3 = rays_s2
    d = [dot_vec(ray0, sub_vec(ray0, ray3))] + [dot_vec(rk, sub_vec(ray3, ray0)) for rk in (ray1, ray2, ray3)]
    w = [add_vec(scale_vec(d[k], ray0), scale_vec(d[0], rk)) for k, rk in ((1, ray1), (2, ray2), (3, ray3))]
    return d, w


def verify_v720_certificates(rays_s2: list[tuple], cos_sq_num: QPhiS2) -> None:
    """Entrywise nonnegative certificates M^(0) (4x4 on Delta_0) and M^(3) (6x6 on Delta_3), tight at W1."""
    ray0, ray1, ray2, ray3 = rays_s2
    require(dot_vec(ray0, ray0) == 16 and dot_vec(ray3, ray3) == 16, "C_EQUAL_NORM_16")
    d, w = bisector_rays(rays_s2)
    require(all(dk.pos() for dk in d), "C_BISECTOR_OFFSETS")
    m0 = [ray0] + w
    m3 = [ray1, ray2, ray3] + w
    for tag, center, basis in (("M0", ray0, m0), ("M3", ray3, m3)):
        require(all(eval_cert_entry(center, r, s, cos_sq_num).nonneg() for r in basis for s in basis),
                f"CERT_{tag}_NEGATIVE")
    require(eval_cert_entry(ray0, w[0], w[0], cos_sq_num).is_zero()
            and eval_cert_entry(ray3, w[0], w[0], cos_sq_num).is_zero(), "CERT_NOT_TIGHT")


def verify_v720_cone_bound(x: tuple, roots_s2: list[tuple], rays_s2: list[tuple], cos_sq_num: QPhiS2) -> int:
    """Point x in chamber (<x, n_k> >= 0) satisfies <x, ray_k> >= 0 and covering bound for k in {0, 3}."""
    require(all(dot_vec(x, n).nonneg() for n in roots_s2), "CONE_POINT_OUTSIDE_CHAMBER")
    ok = [dot_vec(x, rays_s2[k]).nonneg() and eval_cert_entry(rays_s2[k], x, x, cos_sq_num).nonneg()
          for k in (0, 3)]
    require(any(ok), "CONE_BOUND_VIOLATED")
    return [0, 3][ok.index(True)]


def psi151(z: QPhiS2) -> int:
    """Ring homomorphism Z[phi, sqrt2] -> F_151 with phi -> 28, sqrt2 -> 105."""
    coeffs = z.coefficients()
    require(all(Fraction(c).denominator == 1 for c in coeffs), "MOD151_NOT_INTEGRAL", f"{coeffs}")
    ua, ub, va, vb = (int(Fraction(c).numerator) for c in coeffs)
    return (ua + ub * 28 + (va + vb * 28) * 105) % 151


def verify_v720_mod151(y_num: QPhiS2, q_max: int) -> list[int]:
    """Finite spot-check (q = 1..q_max) accompanying the all-q Lean mod-151 proof:
    checks phi_img=28, sqrt2_img=105 relations, unit invertibility, and C_q residues."""
    require(type(q_max) is int and q_max >= 1, "Q_MAX_INVALID", f"q_max={q_max}")
    phi_img, sqrt2_img = 28, 105
    require((phi_img * phi_img - phi_img - 1) % 151 == 0, "MOD151_PHI_RELATION")
    require((sqrt2_img * sqrt2_img - 2) % 151 == 0, "MOD151_SQRT2_RELATION")
    unit = psi151(y_num)
    require(unit != 0 and unit * pow(unit, 149, 151) % 151 == 1, "MOD151_NOT_UNIT", f"psi={unit}")
    y = y_num * QPhiS2(Fraction(1, 151))
    residues = []
    for q in range(1, q_max + 1):
        val = (151 ** q) * eval_poly(cheb_c_poly(q), y)
        residues.append(psi151(val))
        require(residues[-1] == pow(unit, q, 151), "MOD151_CHEB_RESIDUE", f"q={q}")
    return residues


def arctan_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Alternating Taylor series (0 < x < 1): verifies strictly decreasing alternating terms in-code."""
    require(isinstance(x, Fraction) and 0 < x < 1, "ARCTAN_DOMAIN", f"x={x}")
    require(type(terms) is int and terms >= 2, "SERIES_TERMS_INVALID", f"terms={terms}")
    s, partial = Fraction(0), []
    prev_term: Fraction | None = None
    for k in range(terms):
        term = Fraction((-1) ** k) * (x ** (2 * k + 1)) * frac_inv(2 * k + 1)
        require(term != 0, "SERIES_TERM_ZERO", f"k={k}")
        if prev_term is not None:
            require(prev_term * term < 0 and abs(term) < abs(prev_term),
                    "SERIES_NOT_ALTERNATING_DECREASING", f"k={k}")
        prev_term = term
        s += term
        partial.append(s)
    return (min(partial[-2:]), max(partial[-2:]))


def cos_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Alternating Taylor series of cos (0 < x <= 1): verifies strictly decreasing alternating terms."""
    require(isinstance(x, Fraction) and 0 < x <= 1, "COS_DOMAIN", f"x={x}")
    require(type(terms) is int and terms >= 2, "SERIES_TERMS_INVALID", f"terms={terms}")
    s, term, partial = Fraction(0), Fraction(1), []
    prev_term: Fraction | None = None
    for k in range(terms):
        require(term != 0, "SERIES_TERM_ZERO", f"k={k}")
        if prev_term is not None:
            require(prev_term * term < 0 and abs(term) < abs(prev_term),
                    "SERIES_NOT_ALTERNATING_DECREASING", f"k={k}")
        prev_term = term
        s += term
        partial.append(s)
        term = -term * x * x * frac_inv((2 * k + 1) * (2 * k + 2))
    return (min(partial[-2:]), max(partial[-2:]))


def machin_pi_bounds() -> tuple[Fraction, Fraction]:
    """Exact rational enclosure of pi via Machin's identity pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5, a239 = arctan_bounds(Fraction(1, 5), 30), arctan_bounds(Fraction(1, 239), 10)
    return (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])


def verify_angle_enclosure(cos_sq: QPhiS2, deg_lo: Fraction, deg_hi: Fraction,
                           pi_bounds: tuple[Fraction, Fraction] | None = None) -> None:
    """Rigorous enclosure deg_lo < theta < deg_hi (degrees) for theta in (0, 45) with cos^2(theta) = cos_sq.
    Always validates pi_bounds against Machin's enclosure and verifies cos > 0 before squaring."""
    require(isinstance(deg_lo, Fraction) and isinstance(deg_hi, Fraction)
            and 0 < deg_lo < deg_hi < 45, "ANGLE_RANGE", f"{deg_lo} {deg_hi}")
    m_lo, m_hi = machin_pi_bounds()
    require(Fraction(314159, 100000) < m_lo < m_hi < Fraction(314160, 100000), "ANGLE_PI_BOUNDS")
    if pi_bounds is None:
        pi_lo, pi_hi = m_lo, m_hi
    else:
        pi_lo, pi_hi = pi_bounds
        require(isinstance(pi_lo, Fraction) and isinstance(pi_hi, Fraction)
                and Fraction(314159, 100000) < pi_lo <= m_lo and m_hi <= pi_hi < Fraction(314160, 100000),
                "ANGLE_PI_BOUNDS", f"caller {pi_bounds} fails Machin containment")
    cos_hi_upper = cos_bounds(deg_hi * pi_lo * Fraction(1, 180), 30)[1]
    cos_lo_lower = cos_bounds(deg_lo * pi_hi * Fraction(1, 180), 30)[0]
    require(cos_hi_upper > 0 and cos_lo_lower > 0, "ANGLE_COS_NONPOSITIVE",
            "cos enclosure endpoint non-positive before squaring")
    require((cos_sq - cos_hi_upper * cos_hi_upper).pos(), "ANGLE_ENCLOSURE_UPPER", f"deg_hi={deg_hi}")
    require((cos_lo_lower * cos_lo_lower - cos_sq).pos(), "ANGLE_ENCLOSURE_LOWER", f"deg_lo={deg_lo}")


def verify_v720_witness_and_cone(roots_s2: list[tuple], rays_s2: list[tuple], w1: tuple,
                                 lifted120: list[tuple], lifted600: list[tuple],
                                 cos_sq_num: QPhiS2) -> tuple[QPhiS2, list[int], int]:
    require(eval_cert_entry(rays_s2[0], w1, w1, cos_sq_num).is_zero(), "C_W1_TIGHT")
    lifted720 = lifted120 + lifted600
    require(len(lifted720) == 720 and len(set(lifted720)) == 720, "C_V720_CARD_NODUP")
    top = dot_vec(w1, rays_s2[0])
    require(all((top - dot_vec(w1, p)).nonneg() for p in lifted720), "C_W1_NEAREST")
    centers = set()
    sample_count = 0
    for coeffs in itertools.product((0, 1, PHI, 2), repeat=4):
        if not any(not as_qphi(c).is_zero() for c in coeffs):
            continue
        x = tuple(QPhiS2(coeffs[0]) * c for c in rays_s2[0])
        for k in range(1, 4):
            x = add_vec(x, tuple(QPhiS2(coeffs[k]) * c for c in rays_s2[k]))
        centers.add(verify_v720_cone_bound(x, roots_s2, rays_s2, cos_sq_num))
        sample_count += 1
    require(centers == {0, 3} and sample_count == 255, "C_CONE_SAMPLE_CENTERS", f"{centers} n={sample_count}")
    y720_num = cos_sq_num - QPhiS2(302)
    y720 = y720_num * QPhiS2(Fraction(1, 151))
    require(eval_poly([-1759, -1822, 89, 582, 151], y720).is_zero(), "C_Y720_QUARTIC")
    residues = verify_v720_mod151(y720_num, 24)
    return y720_num, residues, sample_count


def verify_part_c(v120: list[tuple], v600: list[tuple]) -> dict:
    roots = h4_simple_roots()
    rays = h4_chamber_rays()
    verify_h4_system(roots, rays, v120, v600)
    verify_chamber_voronoi(rays, v120, v600)
    rays_s2 = lift_rays(rays)
    roots_s2 = [tuple(QPhiS2(x) for x in zvec_to_qphi(r)) for r in roots]
    verify_v720_certificates(rays_s2, V720_COS_SQ_NUM)
    _, w = bisector_rays(rays_s2)
    lifted120 = [tuple(2 * QPhiS2(x) for x in zvec_to_qphi(v)) for v in v120]
    lifted600 = [tuple(SQRT2 * QPhiS2(x) for x in zvec_to_qphi(v)) for v in v600]
    y720_num, residues, sample_count = verify_v720_witness_and_cone(
        roots_s2, rays_s2, w[0], lifted120, lifted600, V720_COS_SQ_NUM)
    verify_angle_enclosure(V720_COS_SQ_NUM * QPhiS2(Fraction(1, 604)),
                           Fraction(138922784356, 10 ** 10),
                           Fraction(138922784357, 10 ** 10))
    return {"roots_s2": roots_s2, "rays_s2": rays_s2, "w1": w[0],
            "y720_num": y720_num, "residues": residues, "sample_count": sample_count}


# ---------------------------------------------------------------------------
# Audits: exact-Q AST self-audit, workspace hygiene, and unified Lean audit
# ---------------------------------------------------------------------------

_FORBIDDEN_IMPORTS = frozenset({"math", "cmath", "decimal", "numpy", "random", "statistics",
                                "ctypes", "socket", "urllib", "http", "webbrowser", "pty"})
_FORBIDDEN_NAMES = frozenset({
    "fl" + "oat", "to_fl" + "oat", "ac" + "os", "as" + "in", "at" + "an",
    "sq" + "rt", "deg" + "rees", "rad" + "ians", "iscl" + "ose",
    "com" + "plex", "ro" + "und", "div" + "mod", "ev" + "al", "ex" + "ec",
    "com" + "pile", "__imp" + "ort__", "get" + "attr", "set" + "attr", "del" + "attr",
    "glo" + "bals", "loc" + "als", "built" + "ins", "va" + "rs",
})
_SCRATCH_MARK = "Wa" + "it:"
_HOME_LEAK_NEEDLE = "/ho" + "me/"
_USERS_LEAK_NEEDLE = "/Us" + "ers/"


def _check_dup_defs(stmts: list[ast.stmt]) -> None:
    seen: set[str] = set()
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require(st.name not in seen, "SELF_DUP_DEF", st.name)
            seen.add(st.name)
        for child_body_name in ("body", "orelse", "finalbody"):
            sub = st.__dict__.get(child_body_name)
            if isinstance(sub, list):
                _check_dup_defs(sub)
        if isinstance(st, ast.Try):
            for h in st.handlers:
                _check_dup_defs(h.body)


def audit_self_exact_q(script_path: Path, boundary: Path | None = None) -> int:
    """Full AST audit: no float/complex literals, no `/`, no bare `assert`, no forbidden imports/names,
    no duplicate defs, no scratch markers or host-home path leaks."""
    b = script_path.parent if boundary is None else boundary
    source = safe_read_text(script_path, b)
    tree = ast.parse(source)
    _check_dup_defs(tree.body)
    nodes = list(ast.walk(tree))
    for node in nodes:
        if isinstance(node, ast.Import):
            mods = [a.name.split(".")[0] for a in node.names]
            require(not (set(mods) & _FORBIDDEN_IMPORTS), "SELF_FORBIDDEN_IMPORT", f"{mods}")
        elif isinstance(node, ast.ImportFrom):
            require(node.level == 0, "SELF_RELATIVE_IMPORT")
            mod = str(node.module or "").split(".")[0]
            require(mod not in _FORBIDDEN_IMPORTS, "SELF_FORBIDDEN_IMPORT", mod)
            require(all(a.name != "*" for a in node.names), "SELF_STAR_IMPORT")
        elif isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            require(tname not in ("fl" + "oat", "com" + "plex"), "SELF_FLOAT_LITERAL", tname)
        elif isinstance(node, ast.Div):
            raise VerificationError("SELF_TRUE_DIVISION")
        elif isinstance(node, ast.Assert):
            raise VerificationError("SELF_BARE_ASSERT")
        elif isinstance(node, ast.Name):
            require(node.id not in _FORBIDDEN_NAMES, "SELF_FLOAT_NAME", node.id)
        elif isinstance(node, ast.Attribute):
            if not (node.attr == ("com" + "pile") and isinstance(node.value, ast.Name) and node.value.id == "re"):
                require(node.attr not in _FORBIDDEN_NAMES, "SELF_FLOAT_NAME", node.attr)
    require(_SCRATCH_MARK not in source, "SELF_SCRATCH_MARKER")
    require(_HOME_LEAK_NEEDLE not in source and _USERS_LEAK_NEEDLE not in source, "SELF_HOST_PATH_LEAK")
    return len(nodes)


def audit_source_text(text: str) -> int:
    """Run `audit_self_exact_q` on in-memory source text via an isolated temporary directory."""
    with tempfile.TemporaryDirectory(prefix="li_ast_") as tmp:
        root = Path(tmp)
        path = root.joinpath("candidate.py")
        path.write_text(text, encoding="utf-8")
        return audit_self_exact_q(path, root)


LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
LATTICE_MODULES = ("ZPhi", "ChebyshevObstruction", "V120Geometry", "FourDesignIsotropy", "V720Covering")
UPGRADE_MODULES = ("CRealComplexCore", "SchurUpgrade", "LatticeUpgrade")
ALLOWED_LAKE_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
ALLOWED_IMPORT_ROOTS = frozenset({"LatticeIsotropy", "SchurLatticeUpgrade", "TrigCReal", "SchurSteklov"})
LEAN_PERMITTED_AXIOM_SETS = (
    frozenset(),
    frozenset({"propext"}),
    frozenset({"Quot.sound"}),
    frozenset({"propext", "Quot.sound"}),
)
LEAN_FORBIDDEN_TOKENS = (
    "sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "opaque",
    "partial", "set_option", "ofReduceBool", "ofReduceNat", "trustCompiler",
    "Classical", "noncomputable", "skipKernelTC", "run_cmd", "run_elab", "run_tac",
    "elab", "macro", "syntax", "declare_syntax_cat", "addDecl", "notation",
    "infix", "infixl", "infixr", "prefix", "postfix", "grind", "BVDecide",
)
# Pinned SHA-256 digests of pristine read-only published Pure-Init upstream mirrors in deps/
EXPECTED_DEPS_SHAS: dict[str, str] = {
    "deps/schur-steklov-galois/SchurSteklov.lean":
        "54539d3c3e79032c54538dc45cd448b58f5fe448da7b825413450c560ce7bc6b",
    "deps/schur-steklov-galois/SchurSteklov/AquariusA2.lean":
        "e593662db8f8ccb988558c90c99aa499e85c1bf596cff9ac8ec2c24c97afa259",
    "deps/schur-steklov-galois/SchurSteklov/ConcreteRings.lean":
        "42535cd1567e0d3b412e6ff89a783e81f8a041d5feabf2844d07f7268a0b4e03",
    "deps/schur-steklov-galois/SchurSteklov/GaloisDescent.lean":
        "24d4d08fa4b55eb23053ebf9f81c45d97ad60248c52f38003723fa22f5315368",
    "deps/schur-steklov-galois/SchurSteklov/PolyIdentity.lean":
        "efc15d20f11e3bf4582b705514e2c5964253bd59adb40f11c3207f8675182d0c",
    "deps/schur-steklov-galois/SchurSteklov/SteklovEnvelope.lean":
        "de191123f4dc86e7de6a429a03e3ed69b44776057de4ca43865303b940aea4f7",
    "deps/schur-steklov-galois/SchurSteklov/TaylorJet7A12.lean":
        "8e77d4ebb804f0dec3f74a8b55e4e009b4b6f0482d4c40e85e45fe9ff52334c7",
    "deps/trig-creal/TrigCReal.lean":
        "55fcf3d58945df4c1ab0a81813083ffa61b86a6e7eef4bf507e5ee6d51a55e19",
    "deps/trig-creal/TrigCReal/AlgebraicBridge.lean":
        "631988520da761b15fd407181f394dd44545c37cff64ed0e78cd7763d79c5bf2",
    "deps/trig-creal/TrigCReal/ChebyshevNiven.lean":
        "e0ec1131aa64949166734e1ba558f9d037479c7420f72dae39c0e5039b6efc9e",
    "deps/trig-creal/TrigCReal/ConstructiveReal.lean":
        "a84cbd6cbcde6bfc936b2b72ce5c851629e5c307e7ff631a3652759486fd7824",
    "deps/trig-creal/TrigCReal/RatQ.lean":
        "837fcc99cb7a2012507dd07aeb8fb23f971efe122cd6ca4de23ed46813e9d51c",
    "deps/trig-creal/TrigCReal/RationalControls.lean":
        "44905345e70b71859a30e8916a4c50a5ec165ba2fbbbaca71323f37b5ffa230c",
    "deps/trig-creal/TrigCReal/SqrtCReal.lean":
        "76d409a88950c33dc4187642e181af124a9e05c538a25b61b95e67dbefc85037",
    "deps/trig-creal/TrigCReal/TrigSeries.lean":
        "b3e88281ab2e22e32c899634b2ae1a20773e391d1dea586f3815c5fd3b8182c4",
    "deps/trig-creal/TrigCReal/UniversalArccos.lean":
        "fd76abc7aed9da2171cd4380044d17e2f8490624f75456e6b28f19a4efea899f",
}


def strip_lean_comments(text: str) -> str:
    """Character-by-character Lean 4 lexer: strips `--` line comments, nested `/- ... -/` block
    comments, standard/raw strings (`r"..."`, `r#"..."#`), char literals (including `'\''`), and
    lexes `ident!"{...}"` interpolation bodies as code so forbidden tokens cannot hide in `{...}`."""
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    interp_stack: list[int] = []  # brace depths inside interpolated strings
    while i < n:
        ch = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if two == "/-":
            depth = 1
            i += 2
            continue
        if two == "--":
            end = text.find("\n", i)
            i = n if end < 0 else end
            continue
        # Raw strings r"..." or r#"..."#
        if ch == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + 1)
                closer = '"' + ("#" * hashes)
                end = text.find(closer, j + 1)
                require(end != -1, "LEAN_UNTERMINATED_STRING", f"raw offset {i}")
                out.append(" " + ("\n" * text[i:end + len(closer)].count("\n")))
                i = end + len(closer)
                continue
        # Interpolated string prefix `ident!"...`
        if ch == "!" and i + 1 < n and text[i + 1] == '"' and i > 0 and (text[i - 1].isalnum() or text[i - 1] == "_"):
            # Consume interpolated string body, pushing into code mode on unescaped `{`
            out.append(" ")
            i += 2
            closed = False
            while i < n:
                c2 = text[i]
                if c2 == "\\":
                    require(i + 1 < n, "LEAN_UNTERMINATED_STRING", f"interp escape {i}")
                    i += 2
                elif c2 == "{":
                    interp_stack.append(0)
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                elif c2 == '"':
                    i += 1
                    closed = True
                    break
                else:
                    if c2 == "\n":
                        out.append("\n")
                    i += 1
            require(closed, "LEAN_UNTERMINATED_STRING", f"interp offset {i}")
            continue
        # Closing brace returning to interpolated string
        if interp_stack:
            if ch == "{":
                interp_stack[-1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                if interp_stack[-1] > 0:
                    interp_stack[-1] -= 1
                    out.append(ch)
                    i += 1
                    continue
                interp_stack.pop()
                out.append(" ")
                i += 1
                closed = False
                while i < n:
                    c2 = text[i]
                    if c2 == "\\":
                        require(i + 1 < n, "LEAN_UNTERMINATED_STRING", f"interp escape {i}")
                        i += 2
                    elif c2 == "{":
                        interp_stack.append(0)
                        out.append(" ")
                        i += 1
                        closed = True
                        break
                    elif c2 == '"':
                        i += 1
                        closed = True
                        break
                    else:
                        if c2 == "\n":
                            out.append("\n")
                        i += 1
                require(closed, "LEAN_UNTERMINATED_STRING", f"interp resume {i}")
                continue
        # Standard string literal
        if ch == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                elif text[j] == '"':
                    break
                else:
                    j += 1
            require(j < n and text[j] == '"', "LEAN_UNTERMINATED_STRING", f"offset {i}")
            out.append('""' + ("\n" * text[i:j + 1].count("\n")))
            i = j + 1
            continue
        # Char literal (distinguish from identifier prime like x')
        if ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'»")):
            if i + 2 < n and text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("''")
                i += 4
                continue
            if i + 2 < n and text[i + 1] != "\n" and text[i + 1] != "'" and text[i + 2] == "'":
                out.append("''")
                i += 3
                continue
        out.append(ch)
        i += 1
    require(depth == 0, "LEAN_UNTERMINATED_COMMENT")
    require(not interp_stack, "LEAN_UNTERMINATED_STRING", "unclosed interpolation")
    return "".join(out)


_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+)?(?:protected\s+)?"
    r"(theorem|lemma|def|abbrev|structure|inductive)\s+(«[^»]+»|[\w.'!?]+)"
)


def lean_exported_decls(code: str, root: str, include_defs: bool = True) -> list[tuple[str, str]]:
    """Return `(kind, full_name)` for every non-private declaration in comment-free Lean code.
    Rejects guillemet identifiers, same-line `; decl`, and unbalanced `namespace`/`section`/`end`."""
    stack: list[tuple[str, list[str]]] = []
    out: list[tuple[str, str]] = []
    allowed_kinds = ("theorem", "lemma", "def", "abbrev", "structure", "inductive") if include_defs else (
        "theorem", "lemma")
    for line in code.splitlines():
        require(re.search(r";\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|axiom)\b",
                          line) is None, "LEAN_SEMICOLON_DECL", line.strip())
        m_ns = re.match(r"^\s*namespace\s+([\w.']+)", line)
        m_sec = re.match(r"^\s*section\b", line)
        m_end = re.match(r"^\s*end\b(?:\s+([\w.']+))?", line)
        if m_ns:
            stack.append(("ns", m_ns.group(1).split(".")))
        elif m_sec:
            stack.append(("sec", []))
        elif m_end:
            require(bool(stack), "LEAN_UNBALANCED_END", line.strip())
            stack.pop()
        m = _DECL_RE.match(line)
        if m and not m.group(1):
            kind, raw_name = m.group(2), m.group(3)
            require(not raw_name.startswith("«"), "LEAN_GUILLEMET_IDENT", raw_name)
            if kind in allowed_kinds:
                ns_parts = [seg for tag, segs in stack if tag == "ns" for seg in segs]
                full = ".".join(ns_parts + [raw_name])
                require(full.startswith(root + "."), "LEAN_DECL_OUTSIDE_ROOT", full)
                out.append((kind, full))
    return out


def default_run_cmd(cmd: list[str], cwd: Path) -> tuple[int, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    try:
        proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, timeout=1800, check=False)
    except (subprocess.SubprocessError, OSError) as exc:
        raise VerificationError("CMD_EXEC_ERROR", f"{cmd[0]}: {exc}") from exc
    return proc.returncode, proc.stdout + proc.stderr


def parse_axiom_output(output: str, allowed_roots: tuple[str, ...]) -> dict[str, frozenset]:
    """Parse Lean `#print axioms` lines (including wrapped lines); reject diagnostics/duplicates."""
    merged: list[str] = []
    for raw in output.splitlines():
        if not raw.strip():
            continue
        if raw[0].isspace() and merged:
            merged[-1] = merged[-1] + " " + raw.strip()
        else:
            merged.append(raw.strip())
    found: dict[str, frozenset] = {}
    for ln in merged:
        m1 = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", ln)
        m2 = re.fullmatch(r"'([^']+)' does not depend on any axioms", ln)
        require(m1 is not None or m2 is not None, "LEAN_AXIOM_UNEXPECTED_LINE", ln[:120])
        if m1 is not None:
            name = m1.group(1)
            ax = frozenset(a.strip() for a in m1.group(2).split(",") if a.strip())
        else:
            name = m2.group(1)
            ax = frozenset()
        require(name not in found, "LEAN_AXIOM_DUPLICATE_LINE", name)
        require(any(name.startswith(r + ".") for r in allowed_roots), "LEAN_AXIOM_OUTPUT_ROOT", name)
        found[name] = ax
    return found


def audit_workspace_hygiene(pkg_dir: Path) -> int:
    """Walk `pkg_dir` without following symlinks: forbid .lake, __pycache__, .pyc, ELF, CRLF,
    symlinks, and host-home path leaks."""
    scanned = 0
    for dirpath, dirnames, filenames in os.walk(str(pkg_dir), followlinks=False):
        for d in dirnames:
            p = Path(dirpath).joinpath(d)
            require(not p.is_symlink(), "HYGIENE_SYMLINK", str(p.relative_to(pkg_dir)))
            require(d not in (".lake", "__pycache__"), "HYGIENE_FORBIDDEN_DIR", str(p.relative_to(pkg_dir)))
        for fn in filenames:
            p = Path(dirpath).joinpath(fn)
            rel = str(p.relative_to(pkg_dir))
            require(not p.is_symlink(), "HYGIENE_SYMLINK", rel)
            low = fn.lower()
            require(not low.endswith((".pyc", ".pyo", ".olean", ".ilean", ".so", ".o", ".npy", ".npz", ".pkl")),
                    "HYGIENE_FORBIDDEN_EXT", rel)
            raw = safe_read_bytes(p, pkg_dir)
            require(not raw.startswith(b"\x7fELF"), "HYGIENE_ELF_BINARY", rel)
            require(b"\r" not in raw, "HYGIENE_CRLF", rel)
            text = raw.decode("utf-8")
            require(_HOME_LEAK_NEEDLE not in text and _USERS_LEAK_NEEDLE not in text, "HYGIENE_HOST_PATH", rel)
            scanned += 1
    require(scanned > 0, "HYGIENE_EMPTY_DIR")
    return scanned


def _check_lean_file_clean(path: Path, pkg_dir: Path, check_imports: bool = True, require_spdx: bool = True) -> str:
    text = safe_read_text(path, pkg_dir)
    if require_spdx:
        require(any("SPDX-License-Identifier: MIT" in ln for ln in text.splitlines()[:3]),
                "LEAN_SPDX_MISSING", path.name)
    cleaned = strip_lean_comments(text)
    for tok in LEAN_FORBIDDEN_TOKENS:
        if re.search(rf"(?<!\w){re.escape(tok)}(?![\w])", cleaned):
            raise VerificationError("LEAN_FORBIDDEN_TOKEN", f"{path.name}: {tok}")
    if check_imports:
        for ln in cleaned.splitlines():
            m_imp = re.match(r"^\s*import\s+([\w.]+)", ln)
            if m_imp:
                top = m_imp.group(1).split(".")[0]
                require(top in ALLOWED_IMPORT_ROOTS, "LEAN_DISALLOWED_IMPORT", f"{path.name}: {m_imp.group(1)}")
    return cleaned


def audit_lean_project(pkg_dir: Path, live_lean: bool = True, run_cmd=None) -> dict:
    """Audit the unified pure-Init Lean 4.36.0 package (`LatticeIsotropy` + `SchurLatticeUpgrade`):
    toolchain, lake-manifest packages=[], lakefile key whitelist, pristine deps/ SHAs, comment-aware
    forbidden-token scan, exact 1-to-1 decl bijection with `VerifyAxioms.lean`, and (in live mode)
    isolated `/tmp` `lake build` + `lake env lean VerifyAxioms.lean` leaving 0 `.lake/` behind."""
    pkg = Path(pkg_dir)
    hygiene_files = audit_workspace_hygiene(pkg)
    require(safe_read_text(pkg.joinpath("lean-toolchain"), pkg).strip() == LEAN_TOOLCHAIN, "LEAN_TOOLCHAIN")
    manifest = parse_json_strict(safe_read_text(pkg.joinpath("lake-manifest.json"), pkg))
    require(isinstance(manifest, dict) and manifest.get("packages") == [], "LEAN_MANIFEST_PACKAGES")
    lake_text = safe_read_text(pkg.joinpath("lakefile.toml"), pkg)
    lake_toml = tomllib.loads(lake_text)
    require(set(lake_toml.keys()) <= ALLOWED_LAKE_KEYS, "LEAN_LAKEFILE_KEYS", f"{sorted(lake_toml.keys())}")
    require("require" not in lake_toml, "LEAN_LAKEFILE_REQUIRE")
    require(lake_toml.get("defaultTargets") == ["LatticeIsotropy", "SchurLatticeUpgrade"], "LEAN_LAKEFILE_TARGETS")

    # Verify pristine upstream Pure-Init mirrors in deps/
    deps_seen: dict[str, str] = {}
    deps_root = pkg.joinpath("deps")
    for p in sorted(deps_root.rglob("*.lean")):
        rel = p.relative_to(pkg).as_posix()
        raw = safe_read_bytes(p, pkg)
        deps_seen[rel] = hashlib.sha256(raw).hexdigest()
        _check_lean_file_clean(p, pkg, check_imports=True, require_spdx=False)
    require(deps_seen == EXPECTED_DEPS_SHAS, "LEAN_DEPS_SHA_MISMATCH",
            f"diff={sorted(set(deps_seen) ^ set(EXPECTED_DEPS_SHAS))}")

    # Verify LatticeIsotropy + SchurLatticeUpgrade module sets
    li_files = sorted(pkg.joinpath("LatticeIsotropy").glob("*.lean"))
    up_files = sorted(pkg.joinpath("SchurLatticeUpgrade").glob("*.lean"))
    require(sorted(p.stem for p in li_files) == sorted(LATTICE_MODULES), "LEAN_MODULE_SET",
            f"LI={[p.stem for p in li_files]}")
    require(sorted(p.stem for p in up_files) == sorted(UPGRADE_MODULES), "LEAN_MODULE_SET",
            f"UP={[p.stem for p in up_files]}")

    _check_lean_file_clean(pkg.joinpath("LatticeIsotropy.lean"), pkg)
    _check_lean_file_clean(pkg.joinpath("SchurLatticeUpgrade.lean"), pkg)
    verify_code = _check_lean_file_clean(pkg.joinpath("VerifyAxioms.lean"), pkg)

    li_decls: list[tuple[str, str]] = []
    for p in li_files:
        li_decls.extend(lean_exported_decls(_check_lean_file_clean(p, pkg), "LatticeIsotropy", include_defs=True))
    up_decls: list[tuple[str, str]] = []
    for p in up_files:
        up_decls.extend(lean_exported_decls(_check_lean_file_clean(p, pkg), "SchurLatticeUpgrade", include_defs=True))

    exported = [name for _, name in li_decls] + [name for _, name in up_decls]
    li_theorems = sum(1 for k, _ in li_decls if k in ("theorem", "lemma"))
    up_theorems = sum(1 for k, _ in up_decls if k in ("theorem", "lemma"))
    printed = re.findall(r"#print\s+axioms\s+([\w.'!?]+)", verify_code)
    require(len(set(exported)) == len(exported), "LEAN_DUPLICATE_DECL")
    require(len(set(printed)) == len(printed), "AXIOMS_DUPLICATE_PRINT")
    missing = sorted(set(exported) - set(printed))
    extra = sorted(set(printed) - set(exported))
    require(not missing and not extra, "AXIOMS_SET_MISMATCH", f"missing={missing[:5]} extra={extra[:5]}")

    summary: dict[str, object] = {
        "hygiene_files": hygiene_files,
        "deps_files_verified": len(deps_seen),
        "lattice_isotropy_decls": len(li_decls),
        "lattice_isotropy_theorems": li_theorems,
        "upgrade_decls": len(up_decls),
        "upgrade_theorems": up_theorems,
        "total_decls": len(exported),
        "live": bool(live_lean),
        "axiom_verification_mode": "LIVE_ISOLATED_LEAN_4_36_0" if live_lean else "STATIC_SKIPPED_AXIOM_EXECUTION",
        "breakdown_lattice": {},
        "breakdown_upgrade": {},
    }
    if not live_lean:
        return summary

    runner = run_cmd or default_run_cmd
    with tempfile.TemporaryDirectory(prefix="li_iso_build_", dir="/tmp") as tmp:
        stage = Path(tmp)
        for rel_name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                         "LatticeIsotropy.lean", "SchurLatticeUpgrade.lean", "VerifyAxioms.lean"):
            stage.joinpath(rel_name).write_bytes(safe_read_bytes(pkg.joinpath(rel_name), pkg))
        for sub in ("LatticeIsotropy", "SchurLatticeUpgrade", "deps"):
            shutil.copytree(pkg.joinpath(sub), stage.joinpath(sub), symlinks=False)
        rc_b, out_b = runner(["lake", "build"], stage)
        require(rc_b == 0, "LEAN_BUILD_RC", f"rc={rc_b} tail={out_b[-400:]}")
        bad_b = [ln for ln in out_b.splitlines() if re.search(r"\b(error|warning):", ln, re.I)]
        require(not bad_b, "LEAN_BUILD_DIAGNOSTIC", str(bad_b[:5]))
        rc_a, out_a = runner(["lake", "env", "lean", "VerifyAxioms.lean"], stage)
        require(rc_a == 0, "LEAN_VERIFY_RC", f"rc={rc_a} tail={out_a[-400:]}")
        require(not re.search(r"\b(error|warning|sorry)\b", out_a, re.I), "LEAN_VERIFY_DIAGNOSTIC")
        axioms = parse_axiom_output(out_a, ("LatticeIsotropy", "SchurLatticeUpgrade"))
        require(set(axioms) == set(printed), "LEAN_AXIOM_OUTPUT_MISMATCH",
                f"diff={sorted(set(printed) ^ set(axioms))[:5]}")
        require(all(v in LEAN_PERMITTED_AXIOM_SETS for v in axioms.values()), "LEAN_AXIOM_FORBIDDEN",
                f"{sorted({a for v in axioms.values() for a in v})}")
        b_li: dict[str, int] = {}
        b_up: dict[str, int] = {}
        order = ["propext", "Quot.sound"]
        for name, v in axioms.items():
            key = "[" + ", ".join(sorted(v, key=order.index)) + "]"
            if name.startswith("LatticeIsotropy."):
                b_li[key] = b_li.get(key, 0) + 1
            else:
                b_up[key] = b_up.get(key, 0) + 1
        summary["breakdown_lattice"] = dict(sorted(b_li.items()))
        summary["breakdown_upgrade"] = dict(sorted(b_up.items()))
    # Confirm package directory remained completely free of .lake
    require(not pkg.joinpath(".lake").exists(), "HYGIENE_LAKE_CREATED")
    return summary


# ---------------------------------------------------------------------------
# Top-level negative controls: domain-valid mutations the validators MUST reject
# ---------------------------------------------------------------------------

EXPECTED_NEGATIVE_CONTROLS = 14


def run_negative_controls(ctx: dict) -> list[str]:
    rays_s2, roots_s2 = ctx["rays_s2"], ctx["roots_s2"]
    rows, v120 = ctx["rows"], ctx["v120"]
    script = ctx["script"]
    # 1. D_8 root shell: alpha = 28, beta = 4, Zener A = 1/3 != 1.
    expect_rejection(lambda: verify_four_design_zener(build_dn_shell(8), 8), "ZENER_ANISOTROPIC")
    # 2. D_3 (FCC) root shell: alpha = 8, beta = 4, Zener A = 2 != 1.
    expect_rejection(lambda: verify_four_design_zener(build_dn_shell(3), 3), "ZENER_ANISOTROPIC")
    # 3. V120 packing polynomial y^2 - y - 1 is monic: no non-integrality obstruction.
    expect_rejection(lambda: verify_non_monic_quad_obstruction(1, -1, -1), "QUAD_MONIC_NO_OBSTRUCTION")
    # 4. Exterior point: reflection of ray3 across simple root n3 leaves the chamber.
    n3, r3 = roots_s2[3], rays_s2[3]
    x_ext = sub_vec(r3, scale_vec(2 * dot_vec(n3, r3) * dot_vec(n3, n3).inv(), n3))
    expect_rejection(lambda: verify_v720_cone_bound(x_ext, roots_s2, rays_s2, V720_COS_SQ_NUM),
                     "CONE_POINT_OUTSIDE_CHAMBER")
    # 5. Over-tight threshold cos^2 + 1/604 fails certificate M^(0) at W1.
    expect_rejection(lambda: verify_v720_certificates(rays_s2, V720_COS_SQ_NUM + 1), "CERT_M0_NEGATIVE")
    # 6. Single-bit corruption of a Golay generator row.
    bad_rows = list(rows)
    bad_rows[1] ^= 1 << 15
    expect_rejection(lambda: verify_golay_g24(bad_rows), "GOLAY_NOT_SELF_ORTHOGONAL")
    # 7. Non-Golay all-zero word set fails Leech predicted shape total.
    expect_rejection(lambda: verify_leech_196560([0] * 4096, [], rows), "LEECH_PREDICTED_TOTAL")
    # 8. Non-unit image mod 151 (151*y = 151) fails unit invertibility.
    expect_rejection(lambda: verify_v720_mod151(QPhiS2(151), 3), "MOD151_NOT_UNIT")
    # 9. Shifted angle enclosure (by 1e-10 degrees) is rejected.
    expect_rejection(lambda: verify_angle_enclosure(V720_COS_SQ_NUM * QPhiS2(Fraction(1, 604)),
                                                    Fraction(138922784357, 10 ** 10),
                                                    Fraction(138922784358, 10 ** 10)),
                     "ANGLE_ENCLOSURE_LOWER")
    # 10. Non-integral QPhi vector passed to zvec is rejected (no silent truncation).
    expect_rejection(lambda: zvec((QPhi(Fraction(1, 2), 0), QPhi(0), QPhi(0), QPhi(0))), "Z_NOT_INTEGRAL")
    # 11. V120 over-count (121 vertices) is rejected.
    expect_rejection(lambda: verify_v120_shell(v120 + [zv((0, 0), (0, 0), (0, 0), (0, 0))]), "V120_CARD")
    # 12. Zero inversion in Q(phi) fails closed.
    expect_rejection(lambda: QPhi(0, 0).inv(), "QPHI_INV_ZERO")
    # 13. Float literal injected into verifier source fails exact-Q AST audit.
    expect_rejection(lambda: audit_source_text(safe_read_text(Path(script), Path(script).parent) + "\nX = 0." + "5\n"),
                     "SELF_FLOAT_LITERAL")
    # 14. Forbidden Classical.choice axiom line fails live axiom output parser.
    expect_rejection(
        lambda: require(
            all(v in LEAN_PERMITTED_AXIOM_SETS
                for v in parse_axiom_output("'LatticeIsotropy.t' depends on axioms: [Classical.choice]",
                                            ("LatticeIsotropy",)).values()),
            "LEAN_AXIOM_FORBIDDEN",
        ),
        "LEAN_AXIOM_FORBIDDEN",
    )
    labels = [
        "D8 anisotropic", "D3 anisotropic", "monic packing polynomial", "exterior chamber point",
        "over-tight V720 threshold", "corrupted Golay row", "non-Golay Leech shell", "non-unit mod 151",
        "shifted angle enclosure", "non-integral zvec", "V120 over-count 121", "QPhi zero inverse",
        "float literal in verifier", "Classical.choice axiom line",
    ]
    require(len(labels) == EXPECTED_NEGATIVE_CONTROLS, "CONTROL_COUNT_MISMATCH")
    return labels


def run_test_suite(pkg_dir: Path) -> int:
    """Invoke the companion pytest-compatible test_lattice_isotropy.py suite in-process."""
    import importlib.util
    tpath = pkg_dir.joinpath("test_lattice_isotropy.py")
    _is_regular_no_symlink(tpath, pkg_dir)
    spec = importlib.util.spec_from_file_location("test_lattice_isotropy", str(tpath))
    require(spec is not None and spec.loader is not None, "TEST_LOAD_FAILED")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["test_lattice_isotropy"] = mod
    spec.loader.exec_module(mod)
    return int(mod.main())


def main(argv: list[str]) -> int:
    allowed_flags = {"--check", "--test", "--static-lean"}
    unknown = [a for a in argv if a not in allowed_flags]
    require(not unknown, "CLI_UNKNOWN_ARG", f"{unknown}")
    do_test = "--test" in argv
    do_check = ("--check" in argv) or (not do_test)
    live = "--static-lean" not in argv

    script = Path(__file__).resolve()
    pkg_dir = script.parent

    if do_check:
        n_nodes = audit_self_exact_q(script, pkg_dir)
        lean = audit_lean_project(pkg_dir, live_lean=live)
        a = verify_part_a()
        b = verify_part_b(a["v120"])
        c = verify_part_c(a["v120"], a["v600"])
        controls = run_negative_controls({**c, "rows": b["rows"], "v120": a["v120"], "script": script})
        leech = b["leech"]
        print("LatticeIsotropy + SchurLatticeUpgrade exact verifier: ALL CHECKS PASSED")
        print(f"  Self-audit: {n_nodes} AST nodes; 0 floats, 0 `/`, 0 bare asserts, 0 host-path leaks")
        print(f"  Lean audit ({lean['axiom_verification_mode']}): "
              f"LatticeIsotropy={lean['lattice_isotropy_decls']} decls "
              f"({lean['lattice_isotropy_theorems']} theorems), "
              f"SchurLatticeUpgrade={lean['upgrade_decls']} decls "
              f"({lean['upgrade_theorems']} theorems), "
              f"total={lean['total_decls']} matched 1-to-1 with VerifyAxioms.lean; "
              f"upstream deps={lean['deps_files_verified']}/16 SHA-pinned; "
              f"hygiene_files={lean['hygiene_files']}")
        if live:
            print(f"  Live axioms LatticeIsotropy: {lean['breakdown_lattice']}")
            print(f"  Live axioms SchurLatticeUpgrade: {lean['breakdown_upgrade']}")
        else:
            print("  Live axioms: STATIC_SKIPPED_AXIOM_EXECUTION (run without --static-lean for live kernel axioms)")
        print("  Part A: V120 (120, kissing 12), 600 tetrahedral cells, 600 dual vertices = 8-orbit V600,")
        print("          120 dodecahedral cells, cos^2 = (2+3phi)/8, algebraic pi/6 duality,")
        print("          4y^2+2y-11 obstruction (finite spot-check q=1..30; all-q proved in Lean)")
        print(f"  Part B: D_n n=3..10, 2*V120 {b['v120']}, 2*E_8 {b['e8']}, Golay G24, Leech {leech['count']} vectors,")
        print(f"          alpha={leech['alpha']} beta={leech['beta']} ({leech['classes']} abs classes; "
              f"sign-flip invariance across all {leech['odd_monomials']} odd monomials + "
              f"{leech['direct_odd_spot_checks']} direct odd sums)")
        print(f"  Part C: H_4 system, V120/V600 reflection closure, entrywise-nonnegative M0/M3 tight at W1,")
        print(f"          {c['sample_count']} finite chamber samples (all-chamber Z[phi,sqrt2]>=0 proved in Lean),")
        print(f"          annihilating quartic 151t^4+582t^3+89t^2-1822t-1759, mod-151 spot-check "
              f"q=1..{len(c['residues'])} (all-q proved in Lean),")
        print("          theta_cov(V720) in (13.8922784356, 13.8922784357) degrees")
        print(f"  Negative controls: {len(controls)}/{EXPECTED_NEGATIVE_CONTROLS} rejected: {', '.join(controls)}")

    if do_test:
        rc = run_test_suite(pkg_dir)
        require(rc == 0, "TEST_SUITE_FAILED", f"rc={rc}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
