#!/usr/bin/env python3
r"""
Exact Rational & Integer Certificate Verifier for `KineticPhaseContinuum`.

Verifies across exact `int` and `fractions.Fraction` arithmetic (zero floats,
zero bare asserts, zero true-division operators):
  1. Lattice stencil moment identities and stated BGK / Prandtl constants:
     D1Q3 and D2Q9 weight normalization, 2nd and 4th isotropic moment identities
     with `c_s^2 = 1/3`, quadratic-equilibrium mass/momentum/flux moment identities,
     sign of the stated BGK formula `nu = (1/3)(tau - 1/2) > 0 <-> tau > 1/2`, D2Q5
     fourth-order mixed-moment isotropy failure (`0 != 1/9 = c_s^4`), and the
     defined constants `Pr_CE := 2/3 != 1 =: Pr_BGK`.
     These are finite moment sums and algebra on stated formulas; no Chapman-Enskog /
     Navier-Stokes limit, H-theorem or transport-coefficient derivation is checked.
  2. van der Waals Universal Criticality & Spinodal Dome Algebra:
     parameter-free critical compressibility `Z_c = P_c V_c / (R T_c) = 3/8`
     independent of `(a, b, R)`, reduced Law of Corresponding States
     `(p_r v_r^2 + 3)(3 v_r - 1) = 8 t_r v_r^2`, critical-isotherm cubic sign
     factorization `p_r(v_r, 1) - 1 = -3(v_r - 1)^3 / (v_r^2 (3 v_r - 1))`,
     spinodal curve `t_spin(v_r) = (3 v_r - 1)^2 / (4 v_r^3)` with ceiling
     `4 v_r^3 - (3 v_r - 1)^2 = (v_r - 1)^2 (4 v_r - 1)` and zero-pressure limit
     `t_spin(2/3) = 27/32`, plus the sign `(dp_r / dv_r)_{t_r} > 0` inside the dome.
  3. Carnahan-Starling & Percus-Yevick Virial Convex Braiding:
     `(2/3) Z_PY^(c) + (1/3) Z_PY^(v) = Z_CS`, strict fluid route sandwich
     `Z_PY^(v) < Z_CS < Z_PY^(c)`, virial sequence `c_n = n^2 + n - 2 = (n - 1)(n + 2)`,
     and per-order virial convex braiding `2 c_n^(c) + c_n^(v) = 3 c_n^CS`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import sys


class VerificationError(RuntimeError):
    """Raised whenever a continuum kinetic-phase certificate check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def inv_q(q: Fraction) -> Fraction:
    require(q != 0, "Zero reciprocal")
    return Fraction(q.denominator, q.numerator)


def build_boltzmann_certificate() -> dict[str, object]:
    cs2 = Fraction(1, 3)
    cs4 = cs2 * cs2

    # D1Q3 moments
    d1q3 = [
        (Fraction(1, 6), -1),
        (Fraction(2, 3), 0),
        (Fraction(1, 6), 1),
    ]
    m0_1d = sum((w for w, _ in d1q3), Fraction(0))
    m1_1d = sum((w * c for w, c in d1q3), Fraction(0))
    m2_1d = sum((w * c * c for w, c in d1q3), Fraction(0))
    m3_1d = sum((w * c * c * c for w, c in d1q3), Fraction(0))
    m4_1d = sum((w * (c ** 4) for w, c in d1q3), Fraction(0))
    m6_1d = sum((w * (c ** 6) for w, c in d1q3), Fraction(0))
    require(m0_1d == 1 and m1_1d == 0 and m2_1d == cs2 and m3_1d == 0, "D1Q3 low moments failed")
    require(m4_1d == 3 * cs4, "D1Q3 4th Gaussian moment failed")
    gauss6 = 15 * cs2 * cs4
    require(m6_1d - gauss6 == Fraction(-2, 9), "D1Q3 6th aliasing defect mismatch")

    # D1Q3 quadratic equilibrium conservation across sample rational (rho, u)
    for rho, u in ((Fraction(3, 2), Fraction(1, 5)), (Fraction(7, 4), Fraction(-2, 7))):
        feq = [
            w * rho * (1 + c * u * inv_q(cs2) + Fraction(1, 2) * u * u * inv_q(cs4) * (c * c - cs2))
            for w, c in d1q3
        ]
        require(sum(feq, Fraction(0)) == rho, "D1Q3 feq mass conservation failed")
        require(sum((c * f for (_, c), f in zip(d1q3, feq)), Fraction(0)) == rho * u, "D1Q3 feq momentum failed")
        require(
            sum((c * c * f for (_, c), f in zip(d1q3, feq)), Fraction(0)) == cs2 * rho + rho * u * u,
            "D1Q3 feq inviscid Euler flux failed",
        )

    # D2Q9 moments
    d2q9 = [
        (Fraction(4, 9), 0, 0),
        (Fraction(1, 9), 1, 0),
        (Fraction(1, 9), -1, 0),
        (Fraction(1, 9), 0, 1),
        (Fraction(1, 9), 0, -1),
        (Fraction(1, 36), 1, 1),
        (Fraction(1, 36), -1, 1),
        (Fraction(1, 36), 1, -1),
        (Fraction(1, 36), -1, -1),
    ]

    def mom2d(stenc, px: int, py: int) -> Fraction:
        return sum((w * (cx ** px) * (cy ** py) for w, cx, cy in stenc), Fraction(0))

    require(mom2d(d2q9, 0, 0) == 1, "D2Q9 weight normalization failed")
    require(mom2d(d2q9, 1, 0) == 0 and mom2d(d2q9, 0, 1) == 0, "D2Q9 1st moments nonzero")
    require(
        mom2d(d2q9, 2, 0) == cs2 and mom2d(d2q9, 0, 2) == cs2 and mom2d(d2q9, 1, 1) == 0,
        "D2Q9 2nd isotropy failed",
    )
    require(
        mom2d(d2q9, 4, 0) == 3 * cs4
        and mom2d(d2q9, 0, 4) == 3 * cs4
        and mom2d(d2q9, 2, 2) == cs4
        and mom2d(d2q9, 3, 1) == 0
        and mom2d(d2q9, 1, 3) == 0,
        "D2Q9 4th isotropy failed",
    )

    # D2Q5 4th-order mixed-moment obstruction
    d2q5 = [
        (Fraction(1, 3), 0, 0),
        (Fraction(1, 6), 1, 0),
        (Fraction(1, 6), -1, 0),
        (Fraction(1, 6), 0, 1),
        (Fraction(1, 6), 0, -1),
    ]
    require(mom2d(d2q5, 0, 0) == 1 and mom2d(d2q5, 2, 0) == cs2 and mom2d(d2q5, 0, 2) == cs2, "D2Q5 2nd moments failed")
    d2q5_m22 = mom2d(d2q5, 2, 2)
    require(d2q5_m22 == 0 and d2q5_m22 != cs4, "D2Q5 4th mixed-moment obstruction failed")

    # BGK viscosity & Chapman-Enskog Prandtl
    tau_samples = [Fraction(2, 5), Fraction(1, 2), Fraction(3, 5), Fraction(1), Fraction(7, 4)]
    bgk_rows: list[dict[str, object]] = []
    for tau in tau_samples:
        nu = cs2 * (tau - Fraction(1, 2))
        require((nu > 0) == (tau > Fraction(1, 2)), f"BGK threshold violated at tau={tau}")
        bgk_rows.append({"tau": frac_str(tau), "nu": frac_str(nu), "h_stable_positive": bool(nu > 0)})

    pr_ce = Fraction(2, 3)
    pr_bgk = Fraction(1)
    nu_es = Fraction(-1, 2)
    require(pr_ce != pr_bgk and pr_bgk - pr_ce == Fraction(1, 3), "Chapman-Enskog Prandtl defect mismatch")
    require(inv_q(1 - nu_es) == pr_ce, "ES-BGK Prandtl recovery mismatch")

    return {
        "cs2": frac_str(cs2),
        "cs4": frac_str(cs4),
        "d1q3_moments": {
            "m0": frac_str(m0_1d),
            "m2": frac_str(m2_1d),
            "m4": frac_str(m4_1d),
            "m6_aliasing_defect": frac_str(m6_1d - gauss6),
        },
        "d2q9_moments": {
            "m00": frac_str(mom2d(d2q9, 0, 0)),
            "m20": frac_str(mom2d(d2q9, 2, 0)),
            "m11": frac_str(mom2d(d2q9, 1, 1)),
            "m40": frac_str(mom2d(d2q9, 4, 0)),
            "m22": frac_str(mom2d(d2q9, 2, 2)),
        },
        "d2q5_mixed_m22": frac_str(d2q5_m22),
        "d2q5_m22_defect": frac_str(d2q5_m22 - cs4),
        "bgk_viscosity": bgk_rows,
        "prandtl_chapman_enskog": frac_str(pr_ce),
        "prandtl_bgk": frac_str(pr_bgk),
        "es_bgk_nu": frac_str(nu_es),
    }


def build_vdw_certificate() -> dict[str, object]:
    gas_triples = [
        ("argon_scaled", Fraction(135, 100), Fraction(32, 1000), Fraction(8314, 1000)),
        ("co2_scaled", Fraction(364, 100), Fraction(427, 10000), Fraction(1)),
        ("water_scaled", Fraction(5536, 1000), Fraction(3049, 100000), Fraction(4157, 500)),
    ]
    crit_rows: list[dict[str, str]] = []
    for label, a_param, b_param, r_gas in gas_triples:
        vc = 3 * b_param
        pc = a_param * inv_q(27 * b_param * b_param)
        tc = 8 * a_param * inv_q(27 * r_gas * b_param)
        zc = pc * vc * inv_q(r_gas * tc)
        require(zc == Fraction(3, 8), f"Universal Z_c = 3/8 violated on {label}")
        crit_rows.append({"label": label, "pc": frac_str(pc), "vc": frac_str(vc), "tc": frac_str(tc), "zc": frac_str(zc)})

    volume_samples = [
        Fraction(1, 2),
        Fraction(2, 3),
        Fraction(4, 5),
        Fraction(1),
        Fraction(3, 2),
        Fraction(2),
    ]
    dome_rows: list[dict[str, object]] = []
    for vr in volume_samples:
        require(vr > Fraction(1, 3), "Volume must exceed covolume 1/3")
        denom_cov = 3 * vr - 1
        inv_vr = inv_q(vr)
        inv_vr2 = inv_vr * inv_vr
        inv_vr3 = inv_vr2 * inv_vr
        inv_cov = inv_q(denom_cov)

        # Critical isotherm t_r = 1
        pr_crit = 8 * inv_cov - 3 * inv_vr2
        require((pr_crit * vr * vr + 3) * denom_cov == 8 * vr * vr, "Corresponding states failed at t_r=1")
        cubic_rhs = -3 * ((vr - 1) ** 3) * inv_vr2 * inv_cov
        require(pr_crit - 1 == cubic_rhs, f"Critical isotherm cubic factorization failed at vr={vr}")

        # Spinodal curve t_spin(v_r) = (3 v_r - 1)^2 / (4 v_r^3)
        t_spin = denom_cov * denom_cov * Fraction(1, 4) * inv_vr3
        ceiling_gap = 4 * (vr ** 3) - denom_cov * denom_cov
        require(ceiling_gap == ((vr - 1) ** 2) * (4 * vr - 1), "Spinodal ceiling factorization failed")
        require(t_spin <= 1 and ((t_spin == 1) == (vr == 1)), "Spinodal ceiling <= 1 violated")
        p_spin = 8 * t_spin * inv_cov - 3 * inv_vr2
        require(p_spin == (3 * vr - 2) * inv_vr3, "Spinodal pressure formula mismatch")

        # Sub-spinodal instability probe at t_probe = (4/5) t_spin < t_spin
        t_inside = Fraction(4, 5) * t_spin
        dp_dv_inside = -24 * t_inside * inv_cov * inv_cov + 6 * inv_vr3
        require(dp_dv_inside > 0, "Sub-spinodal mechanical instability (dp_r/dv_r > 0) failed")

        dome_rows.append(
            {
                "vr": frac_str(vr),
                "pr_critical_isotherm": frac_str(pr_crit),
                "t_spinodal": frac_str(t_spin),
                "p_spinodal": frac_str(p_spin),
                "dp_dv_at_four_fifths_t_spin": frac_str(dp_dv_inside),
            }
        )

    t_spin_two_thirds = Fraction(1, 1) * Fraction(1, 4) * inv_q(Fraction(8, 27))
    require(t_spin_two_thirds == Fraction(27, 32), "Zero-pressure spinodal limit 27/32 failed")

    return {
        "universal_zc": "3/8",
        "zero_pressure_spinodal_tr": frac_str(t_spin_two_thirds),
        "critical_universality": crit_rows,
        "spinodal_and_critical_isotherm": dome_rows,
    }


def build_carnahan_starling_certificate() -> dict[str, object]:
    eta_samples = [Fraction(1, 10), Fraction(1, 5), Fraction(1, 4), Fraction(1, 3), Fraction(1, 2)]
    packing_rows: list[dict[str, str]] = []
    for eta in eta_samples:
        require(Fraction(0) < eta < Fraction(1), "Invalid packing fraction")
        one_minus = 1 - eta
        inv_om2 = inv_q(one_minus * one_minus)
        inv_om3 = inv_om2 * inv_q(one_minus)
        z_py_c = (1 + eta + eta * eta) * inv_om3
        z_py_v = (1 + 2 * eta + 3 * eta * eta) * inv_om2
        z_cs = (1 + eta + eta * eta - eta * eta * eta) * inv_om3
        require(Fraction(2, 3) * z_py_c + Fraction(1, 3) * z_py_v == z_cs, "Carnahan-Starling (2/3, 1/3) braid failed")
        require(z_py_v < z_cs < z_py_c, "Carnahan-Starling route sandwich failed")
        packing_rows.append(
            {
                "eta": frac_str(eta),
                "z_py_virial": frac_str(z_py_v),
                "z_carnahan_starling": frac_str(z_cs),
                "z_py_compressibility": frac_str(z_py_c),
            }
        )

    virial_rows: list[dict[str, int]] = []
    for n in range(2, 10):
        c_cs = n * n + n - 2
        require(c_cs == (n - 1) * (n + 2), f"Virial factorization failed at n={n}")
        c_py_c = 1 + (3 * n * (n - 1)) // 2
        c_py_v = 6 * n - 8
        require(2 * c_py_c + c_py_v == 3 * c_cs, f"Per-order virial convex braid failed at n={n}")
        require(c_cs - c_py_v == (n - 2) * (n - 3), f"Virial divergence factorization failed at n={n}")
        if n in (2, 3):
            require(c_py_v == c_cs == c_py_c, f"Expected exact B_{n} agreement")
        else:
            require(c_py_v < c_cs < c_py_c, f"Expected strict virial splitting at n={n}")
        virial_rows.append({"order_n": n, "b_py_virial": c_py_v, "b_carnahan_starling": c_cs, "b_py_compressibility": c_py_c})

    return {"packing_fractions": packing_rows, "virial_coefficients": virial_rows}


def generate_certificate() -> dict[str, object]:
    payload: dict[str, object] = {
        "schema": "continuum.kinetic_phase_braid.v1",
        "module": "KineticPhaseContinuum",
        "boltzmann_chapman_enskog": build_boltzmann_certificate(),
        "van_der_waals_spinodal": build_vdw_certificate(),
        "carnahan_starling_virial": build_carnahan_starling_certificate(),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["certificate_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify KineticPhaseContinuum exact certificates.")
    parser.add_argument("--check", action="store_true", help="Emit deterministic verified JSON certificate.")
    _ = parser.parse_args(argv)
    cert = generate_certificate()
    sys.stdout.write(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
