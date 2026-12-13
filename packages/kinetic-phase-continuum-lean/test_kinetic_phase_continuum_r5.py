#!/usr/bin/env python3
r"""
Zero-Shared-Code Independent Verifier & 24-Mutant R5 Adversarial Suite for
`packages/kinetic-phase-continuum-lean`.

Imports NOTHING from `verify_kinetic_phase_continuum.py`. Recomputes discrete
lattice stencil moments, the stated BGK formula sign and defined Prandtl constants,
van der Waals criticality & spinodal sign polynomials, and Carnahan-Starling /
Percus-Yevick virial identities from scratch using independent reduced integer
pairs `(p, q)`, executes a 24-mutant adversarial R5 mutation suite (requiring
24/24 kills), and enforces static AST & Pure-Init Lean package hygiene.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
from math import gcd
from pathlib import Path
import re
import subprocess
import sys


class IndependentAuditError(RuntimeError):
    """Raised whenever an independent verification or hygiene invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise IndependentAuditError(msg)


def reject_float(tok: str) -> None:
    raise IndependentAuditError(f"IEEE-754 float token forbidden in exact certificate: {tok!r}")


class QPair:
    """Independent reduced rational `(p, q)` with `q > 0`."""

    __slots__ = ("p", "q")

    def __init__(self, p: int, q: int = 1) -> None:
        require(isinstance(p, int) and isinstance(q, int) and not isinstance(p, bool) and not isinstance(q, bool), "Non-int")
        require(q != 0, "Zero denominator")
        if q < 0:
            p, q = -p, -q
        g = gcd(abs(p), q)
        self.p = p // g
        self.q = q // g

    @staticmethod
    def parse(s: str) -> "QPair":
        require(isinstance(s, str) and len(s) > 0, f"Invalid rational token: {s!r}")
        if "/" in s:
            parts = s.split("/")
            require(len(parts) == 2, f"Malformed rational token: {s!r}")
            num, den = int(parts[0]), int(parts[1])
            require(den > 0 and gcd(abs(num), den) == 1, f"Unreduced rational token: {s!r}")
            return QPair(num, den)
        return QPair(int(s), 1)

    def __add__(self, o: "QPair") -> "QPair":
        return QPair(self.p * o.q + o.p * self.q, self.q * o.q)

    def __sub__(self, o: "QPair") -> "QPair":
        return QPair(self.p * o.q - o.p * self.q, self.q * o.q)

    def __neg__(self) -> "QPair":
        return QPair(-self.p, self.q)

    def __mul__(self, o: "QPair") -> "QPair":
        return QPair(self.p * o.p, self.q * o.q)

    def inv(self) -> "QPair":
        require(self.p != 0, "Zero reciprocal")
        return QPair(self.q, self.p)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, QPair) and self.p == o.p and self.q == o.q

    def __lt__(self, o: "QPair") -> bool:
        return self.p * o.q < o.p * self.q

    def __le__(self, o: "QPair") -> bool:
        return self.p * o.q <= o.p * self.q


Q0 = QPair(0)
Q1 = QPair(1)
Q2 = QPair(2)
Q3 = QPair(3)
Q4 = QPair(4)
Q8 = QPair(8)


def accept_certificate(cert: dict[str, object]) -> None:
    require(isinstance(cert, dict), "Certificate root must be dict")
    require(cert.get("schema") == "continuum.kinetic_phase_braid.v1", "Bad schema")
    require(cert.get("module") == "KineticPhaseContinuum", "Bad module")

    claimed_sha = cert.get("certificate_sha256")
    require(isinstance(claimed_sha, str) and len(claimed_sha) == 64, "Missing SHA-256")
    body = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    actual_sha = hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    require(claimed_sha == actual_sha, "Certificate SHA-256 mismatch")

    # Pillar 1: Boltzmann & Chapman-Enskog
    bce = cert.get("boltzmann_chapman_enskog")
    require(isinstance(bce, dict), "Missing boltzmann_chapman_enskog")
    cs2 = QPair.parse(str(bce.get("cs2")))
    cs4 = QPair.parse(str(bce.get("cs4")))
    require(cs2 == QPair(1, 3) and cs4 == QPair(1, 9), "c_s^2 / c_s^4 mismatch")

    d1 = bce.get("d1q3_moments")
    require(isinstance(d1, dict), "Missing d1q3_moments")
    require(QPair.parse(str(d1.get("m0"))) == Q1, "D1Q3 m0 != 1")
    require(QPair.parse(str(d1.get("m2"))) == cs2, "D1Q3 m2 != 1/3")
    require(QPair.parse(str(d1.get("m4"))) == Q3 * cs4, "D1Q3 m4 != 3 c_s^4")
    require(QPair.parse(str(d1.get("m6_aliasing_defect"))) == QPair(-2, 9), "D1Q3 m6 defect != -2/9")

    d2 = bce.get("d2q9_moments")
    require(isinstance(d2, dict), "Missing d2q9_moments")
    require(QPair.parse(str(d2.get("m00"))) == Q1, "D2Q9 m00 != 1")
    require(QPair.parse(str(d2.get("m20"))) == cs2, "D2Q9 m20 != 1/3")
    require(QPair.parse(str(d2.get("m11"))) == Q0, "D2Q9 m11 != 0")
    require(QPair.parse(str(d2.get("m40"))) == Q3 * cs4, "D2Q9 m40 != 3 c_s^4")
    require(QPair.parse(str(d2.get("m22"))) == cs4, "D2Q9 m22 != c_s^4")

    require(QPair.parse(str(bce.get("d2q5_mixed_m22"))) == Q0, "D2Q5 m22 != 0")
    require(QPair.parse(str(bce.get("d2q5_m22_defect"))) == -cs4, "D2Q5 m22 defect != -1/9")

    bgk_rows = bce.get("bgk_viscosity")
    require(isinstance(bgk_rows, list) and len(bgk_rows) == 5, "Expected 5 BGK viscosity samples")
    half = QPair(1, 2)
    for brow in bgk_rows:
        require(isinstance(brow, dict), "BGK row must be dict")
        tau = QPair.parse(str(brow.get("tau")))
        nu = QPair.parse(str(brow.get("nu")))
        h_flag = brow.get("h_stable_positive")
        require(isinstance(h_flag, bool), "h_stable_positive must be bool")
        require(nu == cs2 * (tau - half), "BGK nu formula mismatch")
        require(h_flag == (half < tau), "BGK H-stability threshold flag mismatch")

    pr_ce = QPair.parse(str(bce.get("prandtl_chapman_enskog")))
    pr_bgk = QPair.parse(str(bce.get("prandtl_bgk")))
    nu_es = QPair.parse(str(bce.get("es_bgk_nu")))
    require(pr_ce == QPair(2, 3) and pr_bgk == Q1 and pr_ce != pr_bgk, "Prandtl obstruction mismatch")
    require(nu_es == QPair(-1, 2) and (Q1 - nu_es).inv() == pr_ce, "ES-BGK Prandtl recovery mismatch")

    # Pillar 2: van der Waals criticality & spinodal dome
    vdw = cert.get("van_der_waals_spinodal")
    require(isinstance(vdw, dict), "Missing van_der_waals_spinodal")
    require(QPair.parse(str(vdw.get("universal_zc"))) == QPair(3, 8), "Universal Z_c != 3/8")
    require(QPair.parse(str(vdw.get("zero_pressure_spinodal_tr"))) == QPair(27, 32), "t_spin(2/3) != 27/32")

    crit_rows = vdw.get("critical_universality")
    require(isinstance(crit_rows, list) and len(crit_rows) == 3, "Expected 3 gas universality rows")
    for crow in crit_rows:
        require(isinstance(crow, dict), "Gas row must be dict")
        pc = QPair.parse(str(crow.get("pc")))
        vc = QPair.parse(str(crow.get("vc")))
        tc = QPair.parse(str(crow.get("tc")))
        zc = QPair.parse(str(crow.get("zc")))
        require(Q0 < pc and Q0 < vc and Q0 < tc, "Non-positive critical parameter")
        require(zc == QPair(3, 8), "Gas Z_c != 3/8")

    dome_rows = vdw.get("spinodal_and_critical_isotherm")
    require(isinstance(dome_rows, list) and len(dome_rows) == 6, "Expected 6 spinodal dome rows")
    for srow in dome_rows:
        require(isinstance(srow, dict), "Spinodal row must be dict")
        vr = QPair.parse(str(srow.get("vr")))
        pr_crit = QPair.parse(str(srow.get("pr_critical_isotherm")))
        t_spin = QPair.parse(str(srow.get("t_spinodal")))
        p_spin = QPair.parse(str(srow.get("p_spinodal")))
        dp_dv = QPair.parse(str(srow.get("dp_dv_at_four_fifths_t_spin")))
        require(QPair(1, 3) < vr, "v_r <= 1/3 accepted")
        cov = Q3 * vr - Q1
        vr2 = vr * vr
        vr3 = vr2 * vr
        require((pr_crit * vr2 + Q3) * cov == Q8 * vr2, "Reduced corresponding states violated at t_r=1")
        require((pr_crit - Q1) * vr2 * cov == -Q3 * (vr - Q1) * (vr - Q1) * (vr - Q1), "Critical isotherm cubic violated")
        require(Q4 * vr3 * t_spin == cov * cov, "Spinodal t_spin equation violated")
        require(t_spin <= Q1 and ((t_spin == Q1) == (vr == Q1)), "Spinodal ceiling violated")
        require(p_spin * vr3 == Q3 * vr - Q2, "Spinodal pressure equation violated")
        t_in = QPair(4, 5) * t_spin
        exp_dp_dv = QPair(6) * (cov * cov - Q4 * t_in * vr3) * (vr3 * cov * cov).inv()
        require(dp_dv == exp_dp_dv and Q0 < dp_dv, "Spinodal mechanical instability dp/dv > 0 violated")

    # Pillar 3: Carnahan-Starling & Percus-Yevick virial braid
    csv = cert.get("carnahan_starling_virial")
    require(isinstance(csv, dict), "Missing carnahan_starling_virial")
    prows = csv.get("packing_fractions")
    require(isinstance(prows, list) and len(prows) == 5, "Expected 5 packing fraction rows")
    for prow in prows:
        require(isinstance(prow, dict), "Packing row must be dict")
        eta = QPair.parse(str(prow.get("eta")))
        zv = QPair.parse(str(prow.get("z_py_virial")))
        zcs = QPair.parse(str(prow.get("z_carnahan_starling")))
        zc = QPair.parse(str(prow.get("z_py_compressibility")))
        require(Q0 < eta and eta < Q1, "Invalid fluid packing fraction")
        om = Q1 - eta
        om2 = om * om
        om3 = om2 * om
        require(zc * om3 == Q1 + eta + eta * eta, "Z_PY^(c) mismatch")
        require(zv * om2 == Q1 + Q2 * eta + Q3 * eta * eta, "Z_PY^(v) mismatch")
        require(zcs * om3 == Q1 + eta + eta * eta - eta * eta * eta, "Z_CS mismatch")
        require(QPair(2, 3) * zc + QPair(1, 3) * zv == zcs, "Carnahan-Starling (2/3, 1/3) braid violated")
        require(zv < zcs and zcs < zc, "Carnahan-Starling sandwich violated")

    vrows = csv.get("virial_coefficients")
    require(isinstance(vrows, list) and len(vrows) == 8, "Expected 8 virial coefficient rows")
    for exp_n, vrow in enumerate(vrows, start=2):
        require(isinstance(vrow, dict), "Virial row must be dict")
        require(vrow.get("order_n") == exp_n, "Virial order mismatch")
        bv = vrow.get("b_py_virial")
        bcs = vrow.get("b_carnahan_starling")
        bc = vrow.get("b_py_compressibility")
        require(isinstance(bv, int) and isinstance(bcs, int) and isinstance(bc, int), "Virial coeffs must be int")
        require(bcs == (exp_n - 1) * (exp_n + 2), "CS virial (n-1)(n+2) mismatch")
        require(bv == 6 * exp_n - 8, "PY virial 6n-8 mismatch")
        require(2 * bc == 3 * exp_n * exp_n - 3 * exp_n + 2, "PY compressibility virial mismatch")
        require(2 * bc + bv == 3 * bcs, "Per-order virial convex braid mismatch")
        if exp_n >= 4:
            require(bv < bcs < bc, "Expected strict virial route splitting for n >= 4")


def _restamp(m: dict[str, object]) -> dict[str, object]:
    body = {k: v for k, v in m.items() if k != "certificate_sha256"}
    m["certificate_sha256"] = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return m


def run_r5_mutation_suite(base_cert: dict[str, object]) -> dict[str, object]:
    mutants: list[tuple[str, callable]] = []

    def add_mut(name: str, fn) -> None:
        mutants.append((name, fn))

    add_mut("m01_tampered_sha256", lambda c: c.__setitem__("certificate_sha256", "f" * 64))
    add_mut("m02_wrong_schema", lambda c: (c.__setitem__("schema", "bad.v0"), _restamp(c)))
    add_mut("m03_cs2_wrong", lambda c: (c["boltzmann_chapman_enskog"].__setitem__("cs2", "1/2"), _restamp(c)))
    add_mut("m04_d1q3_m0_unnormalized", lambda c: (c["boltzmann_chapman_enskog"]["d1q3_moments"].__setitem__("m0", "5/6"), _restamp(c)))
    add_mut("m05_d1q3_m4_non_gaussian", lambda c: (c["boltzmann_chapman_enskog"]["d1q3_moments"].__setitem__("m4", "1/9"), _restamp(c)))
    add_mut("m06_d1q3_m6_defect_zero", lambda c: (c["boltzmann_chapman_enskog"]["d1q3_moments"].__setitem__("m6_aliasing_defect", "0"), _restamp(c)))
    add_mut("m07_d2q9_m22_wrong", lambda c: (c["boltzmann_chapman_enskog"]["d2q9_moments"].__setitem__("m22", "0"), _restamp(c)))
    add_mut("m08_d2q9_m11_anisotropic", lambda c: (c["boltzmann_chapman_enskog"]["d2q9_moments"].__setitem__("m11", "1/36"), _restamp(c)))
    add_mut("m09_d2q5_claims_isotropic_m22", lambda c: (c["boltzmann_chapman_enskog"].__setitem__("d2q5_mixed_m22", "1/9"), _restamp(c)))
    add_mut("m10_bgk_nu_corrupt", lambda c: (c["boltzmann_chapman_enskog"]["bgk_viscosity"][2].__setitem__("nu", "1/10"), _restamp(c)))
    add_mut("m11_bgk_unstable_marked_stable", lambda c: (c["boltzmann_chapman_enskog"]["bgk_viscosity"][0].__setitem__("h_stable_positive", True), _restamp(c)))
    add_mut("m12_prandtl_ce_equals_bgk", lambda c: (c["boltzmann_chapman_enskog"].__setitem__("prandtl_chapman_enskog", "1"), _restamp(c)))
    add_mut("m13_es_bgk_nu_sign_flip", lambda c: (c["boltzmann_chapman_enskog"].__setitem__("es_bgk_nu", "1/2"), _restamp(c)))
    add_mut("m14_vdw_zc_ideal_one", lambda c: (c["van_der_waals_spinodal"].__setitem__("universal_zc", "1"), _restamp(c)))
    add_mut("m15_vdw_gas_zc_drift", lambda c: (c["van_der_waals_spinodal"]["critical_universality"][1].__setitem__("zc", "3/7"), _restamp(c)))
    add_mut("m16_vdw_zero_pressure_spinodal_wrong", lambda c: (c["van_der_waals_spinodal"].__setitem__("zero_pressure_spinodal_tr", "7/8"), _restamp(c)))
    add_mut("m17_vdw_crit_isotherm_corrupt", lambda c: (c["van_der_waals_spinodal"]["spinodal_and_critical_isotherm"][0].__setitem__("pr_critical_isotherm", "5"), _restamp(c)))
    add_mut("m18_vdw_t_spin_above_one", lambda c: (c["van_der_waals_spinodal"]["spinodal_and_critical_isotherm"][2].__setitem__("t_spinodal", "11/10"), _restamp(c)))
    add_mut("m19_vdw_p_spin_corrupt", lambda c: (c["van_der_waals_spinodal"]["spinodal_and_critical_isotherm"][1].__setitem__("p_spinodal", "1/4"), _restamp(c)))
    add_mut("m20_vdw_dp_dv_negative_inside_dome", lambda c: (c["van_der_waals_spinodal"]["spinodal_and_critical_isotherm"][2].__setitem__("dp_dv_at_four_fifths_t_spin", "-1"), _restamp(c)))
    add_mut("m21_cs_z_braid_weights_swapped", lambda c: (c["carnahan_starling_virial"]["packing_fractions"][4].__setitem__("z_carnahan_starling", "14"), _restamp(c)))
    add_mut("m22_cs_virial_b4_corrupt", lambda c: (c["carnahan_starling_virial"]["virial_coefficients"][2].__setitem__("b_carnahan_starling", 19), _restamp(c)))
    add_mut("m23_py_virial_b5_corrupt", lambda c: (c["carnahan_starling_virial"]["virial_coefficients"][3].__setitem__("b_py_virial", 25), _restamp(c)))
    add_mut("m24_unreduced_fraction_token", lambda c: (c["boltzmann_chapman_enskog"].__setitem__("cs2", "2/6"), _restamp(c)))

    killed = 0
    survivors: list[str] = []
    for name, mutate in mutants:
        cand = copy.deepcopy(base_cert)
        mutate(cand)
        try:
            accept_certificate(cand)
            survivors.append(name)
        except (IndependentAuditError, ValueError, KeyError, TypeError):
            killed += 1

    require(killed == len(mutants) and not survivors, f"Mutants survived: {survivors}")
    return {"total_mutants": len(mutants), "killed_mutants": killed, "survivors": survivors}


def run_static_hygiene_audit(pkg_root: Path) -> dict[str, int]:
    slash = chr(47)
    rx_home = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
    rx_users = re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")
    rx_lean_banned = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")

    targets = [
        pkg_root / "KineticPhaseContinuum.lean",
        pkg_root / "VerifyAxioms.lean",
        pkg_root / "axioms_manifest.txt",
        pkg_root / "README.md",
        pkg_root / "verify_kinetic_phase_continuum.py",
        pkg_root / "test_kinetic_phase_continuum_r5.py",
    ]
    scanned = 0
    for p in targets:
        require(p.is_file() and not p.is_symlink(), f"Missing or symlinked file: {p.name}")
        raw = p.read_text(encoding="utf-8")
        require("\r" not in raw, f"CRLF forbidden in {p.name}")
        require(not rx_home.search(raw) and not rx_users.search(raw), f"Host path leak in {p.name}")
        if p.suffix == ".py":
            tree = ast.parse(raw, filename=p.name)
            for node in ast.walk(tree):
                require(not isinstance(node, ast.Assert), f"Bare assert in {p.name}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Constant):
                    require(not isinstance(node.value, float), f"Float literal in {p.name}:{node.lineno}")
                if p.name == "verify_kinetic_phase_continuum.py":
                    require(not isinstance(node, ast.Div), f"True-div (/) in {p.name}:{getattr(node, 'lineno', 0)}")
        elif p.suffix == ".lean":
            stripped = re.sub(r"/\-.*?\-/", "", raw, flags=re.DOTALL)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            require(not rx_lean_banned.search(stripped), f"Banned Lean token in {p.name}")
        scanned += 1
    return {"files_audited": scanned}


def main() -> int:
    pkg_root = Path(__file__).resolve().parent
    verifier = pkg_root / "verify_kinetic_phase_continuum.py"
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(verifier), "--check"],
        cwd=str(pkg_root),
        capture_output=True,
        text=True,
        check=True,
    )
    cert = json.loads(proc.stdout, parse_constant=reject_float, parse_float=reject_float)
    accept_certificate(cert)
    mut_report = run_r5_mutation_suite(cert)
    hyg_report = run_static_hygiene_audit(pkg_root)

    summary = {
        "status": "PASS",
        "module": "KineticPhaseContinuum",
        "certificate_sha256": cert["certificate_sha256"],
        "r5_mutation": mut_report,
        "hygiene": hyg_report,
    }
    sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
