#!/usr/bin/env python3
"""Adversarial mutation test suite for the 2D Yang-Mills mass gap and 1D instanton
tunneling exact rational verifiers (pure-stdlib Python and standalone C11).

Runs 22 semantic mutations covering every certificate pillar:
  - Weyl-algebra dual residual identity, commutators, parity annihilators,
    facial-reduction Q, Yt positive definiteness & symmetry, D4 swap symmetry,
    canonical Hamiltonian pinning;
  - Boxed Bazley-Fox Machin pi bracket, Gershgorin upper enclosure, G_up PD,
    Newton-Schulz inverse lower bound, Weyl deflation positivity & rank guards,
    strip confinement ordering;
  - 2D Hermite-Galerkin 2x2 Courant-Fischer upper bound & D4 parity pinning;
  - 1D double-well barrier pinning & exact even/odd parity guards up to a = 3.

Zero bare `assert` statements (all failures raise explicit `RuntimeError` so
behavior is identical under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`).
"""

from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Callable


def _add_frac(s: str, delta: Fraction) -> str:
    val = Fraction(s) + delta
    return f"{val.numerator}/{val.denominator}"


def _neg_frac(s: str) -> str:
    val = -Fraction(s)
    return f"{val.numerator}/{val.denominator}"


def build_mutations() -> list[tuple[str, Callable[[dict[str, Any], dict[str, Any]], None]]]:
    muts: list[tuple[str, Callable[[dict[str, Any], dict[str, Any]], None]]] = []

    # 1. Weyl E_lb nudged upward by +1/100000 (breaks dual residual identity)
    def m01(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["weyl_sectors"][0]["E_lb"] = _add_frac(ym["weyl_sectors"][0]["E_lb"], Fraction(1, 100000))
    muts.append(("mut_01_weyl_E_lb_inflated", m01))

    # 2. Weyl commutator S[0] perturbed
    def m02(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["weyl_sectors"][0]["S"][0][2] = _add_frac(ym["weyl_sectors"][0]["S"][0][2], Fraction(1, 1000))
    muts.append(("mut_02_weyl_S_perturbed", m02))

    # 3. Weyl x-parity annihilator Ax[0] perturbed
    def m03(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["weyl_sectors"][0]["Ax"][0][2] = _add_frac(ym["weyl_sectors"][0]["Ax"][0][2], Fraction(1, 1000))
    muts.append(("mut_03_weyl_Ax_perturbed", m03))

    # 4. Weyl y-parity annihilator Ay[0] perturbed
    def m04(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["weyl_sectors"][0]["Ay"][0][2] = _add_frac(ym["weyl_sectors"][0]["Ay"][0][2], Fraction(1, 1000))
    muts.append(("mut_04_weyl_Ay_perturbed", m04))

    # 5. Weyl PSD witness Yt[0][0] negated (breaks Bareiss PD check)
    def m05(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        blk = ym["weyl_sectors"][0]["blocks"][0]
        blk["Yt"][0][0] = _neg_frac(blk["Yt"][0][0])
    muts.append(("mut_05_weyl_Yt_not_pd", m05))

    # 6. Weyl PSD witness Yt made asymmetric (breaks exact symmetry check)
    def m06(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        blk = ym["weyl_sectors"][0]["blocks"][0]
        blk["Yt"][0][1] = _add_frac(blk["Yt"][0][1], Fraction(1, 10000))
    muts.append(("mut_06_weyl_Yt_asymmetric", m06))

    # 7. Weyl facial-reduction matrix Q perturbed on E sector
    def m07(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        blk = ym["weyl_sectors"][1]["blocks"][0]
        blk["Q"][0][0] = _add_frac(blk["Q"][0][0], Fraction(1, 1000))
    muts.append(("mut_07_weyl_Q_perturbed", m07))

    # 8. Weyl D4 swap symmetry flag flipped on A1 sector
    def m08(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["weyl_sectors"][0]["sym_xy"] = not bool(ym["weyl_sectors"][0]["sym_xy"])
    muts.append(("mut_08_weyl_sym_xy_flipped", m08))

    # 9. Weyl canonical Hamiltonian H_terms altered
    def m09(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["weyl_sectors"][0]["H_terms"][0][2] = _add_frac(ym["weyl_sectors"][0]["H_terms"][0][2], Fraction(1, 100))
    muts.append(("mut_09_weyl_H_terms_altered", m09))

    # 10. Boxed Bazley-Fox pi_lo raised above pi (breaks Machin bracket)
    def m10(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["box_bf"]["A1_E1"]["pi_lo"] = "4/1"
    muts.append(("mut_10_bf_pi_lo_above_pi", m10))

    # 11. Boxed Bazley-Fox G_up diagonal lowered (breaks Gershgorin enclosure)
    def m11(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        g = ym["box_bf"]["A1_E1"]["G_up"]
        g[0][0] = _add_frac(g[0][0], Fraction(-1, 10))
    muts.append(("mut_11_bf_G_up_gershgorin_violated", m11))

    # 12. Boxed Bazley-Fox strip G_up diagonal negated (breaks PD check)
    def m12(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        g = ym["box_bf"]["strip"]["G_up"]
        g[0][0] = _neg_frac(g[0][0])
    muts.append(("mut_12_bf_strip_G_up_not_pd", m12))

    # 13. Boxed Bazley-Fox Newton-Schulz K_q corrupted (breaks inverse LB PD)
    def m13(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["box_bf"]["A1_E1"]["K_q"][0][0] = "-10/1"
    muts.append(("mut_13_bf_K_q_corrupted", m13))

    # 14. Boxed Bazley-Fox deflator weight c made non-positive
    def m14(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["box_bf"]["A1_E1"]["deflators"][0]["c"] = "-1/1"
    muts.append(("mut_14_bf_deflator_c_nonpos", m14))

    # 15. Boxed Bazley-Fox extra deflator exceeding r_deflate
    def m15(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        defs = ym["box_bf"]["A1_E1"]["deflators"]
        defs.append(copy.deepcopy(defs[0]))
    muts.append(("mut_15_bf_deflator_exceeds_rank", m15))

    # 16. Boxed Bazley-Fox strip mu lowered below A1_E1 mu (breaks confinement)
    def m16(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["box_bf"]["strip"]["mu"] = "2/1"
    muts.append(("mut_16_bf_strip_mu_below_A1_E1", m16))

    # 17. 2D Hermite A1_E1 Courant-Fischer upper bound lowered to invalid value
    def m17(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["herm_2d"]["A1_E1_rr_ub"] = "2/1"
    muts.append(("mut_17_herm_2d_A1_E1_ub_invalid", m17))

    # 18. 2D Hermite A1_E0 trial vector violates even-even D4 symmetry
    def m18(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["herm_2d"]["A1_E0"][0][0] = 1
    muts.append(("mut_18_herm_2d_A1_E0_bad_parity", m18))

    # 19. 2D Hermite E_E0 trial vector violates odd-even parity
    def m19(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        ym["herm_2d"]["E_E0"][0][0] = 0
    muts.append(("mut_19_herm_2d_E_E0_bad_parity", m19))

    # 20. 1D double-well barrier parameter a mismatched from canonical set
    def m20(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        dw["barriers"][0]["a"] = "7/4"
    muts.append(("mut_20_dw_barrier_mismatched", m20))

    # 21. 1D double-well even trial vector violates even Hermite parity
    def m21(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        dw["barriers"][0]["even_vec"][0][0] = 1
    muts.append(("mut_21_dw_even_vec_bad_parity", m21))

    # 22. 1D double-well odd trial vector violates odd Hermite parity at a = 3
    def m22(ym: dict[str, Any], dw: dict[str, Any]) -> None:
        dw["barriers"][4]["odd_vec"][0][0] = 0
    muts.append(("mut_22_dw_odd_vec_bad_parity_a3", m22))

    return muts


def _run_verifier(cmd: list[str], cert_dir: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd + ["--verify-all", str(cert_dir)],
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Strict adversarial mutation suite.")
    parser.add_argument("--results-dir", type=Path, required=True, help="Path to results/ directory")
    parser.add_argument("--py-verifier", type=Path, required=True, help="Path to ym_massgap_exact.py")
    parser.add_argument("--c-bin", type=Path, default=None, help="Optional compiled C11 verifier binary")
    parser.add_argument(
        "--py-mode",
        choices=("default", "opt", "werror"),
        default="default",
        help="Isolated Python execution mode",
    )
    args = parser.parse_args()

    mode_flags = {
        "default": ["-I", "-B"],
        "opt": ["-I", "-O", "-B"],
        "werror": ["-I", "-B", "-W", "error"],
    }[args.py_mode]

    ym_orig = json.loads((args.results_dir / "ym_massgap_certs.json").read_text(encoding="utf-8"))
    dw_orig = json.loads((args.results_dir / "dw_tunneling_certs.json").read_text(encoding="utf-8"))

    py_cmd = [sys.executable] + mode_flags + [str(args.py_verifier)]
    c_cmd = [str(args.c_bin)] if args.c_bin is not None else None

    # Baseline sanity: unmodified certificates must pass cleanly.
    r_base_py = _run_verifier(py_cmd, args.results_dir)
    if r_base_py.returncode != 0:
        raise RuntimeError(
            f"Baseline Python verifier failed (rc={r_base_py.returncode}): {r_base_py.stderr[:300]}"
        )
    if c_cmd is not None:
        r_base_c = _run_verifier(c_cmd, args.results_dir)
        if r_base_c.returncode != 0:
            raise RuntimeError(
                f"Baseline C11 verifier failed (rc={r_base_c.returncode}): {r_base_c.stderr[:300]}"
            )

    mutations = build_mutations()
    killed_py = 0
    killed_c = 0
    survivors: list[str] = []

    with tempfile.TemporaryDirectory(prefix="ym_mut_") as td:
        tdir = Path(td)
        ym_path = tdir / "ym_massgap_certs.json"
        dw_path = tdir / "dw_tunneling_certs.json"

        for name, mutator in mutations:
            ym_mut = copy.deepcopy(ym_orig)
            dw_mut = copy.deepcopy(dw_orig)
            mutator(ym_mut, dw_mut)
            ym_path.write_text(json.dumps(ym_mut), encoding="utf-8")
            dw_path.write_text(json.dumps(dw_mut), encoding="utf-8")

            rp = _run_verifier(py_cmd, tdir)
            if rp.returncode == 0:
                survivors.append(f"PYTHON survived {name}")
            else:
                killed_py += 1

            if c_cmd is not None:
                rc = _run_verifier(c_cmd, tdir)
                if rc.returncode == 0:
                    survivors.append(f"C11 survived {name}")
                else:
                    killed_c += 1

    total = len(mutations)
    summary: dict[str, Any] = {
        "total_mutations": total,
        "python_flags": mode_flags,
        "python_killed": killed_py,
        "c11_tested": c_cmd is not None,
        "c11_killed": killed_c if c_cmd is not None else None,
        "survivors": survivors,
    }
    print(json.dumps(summary, indent=2))
    if survivors or killed_py != total or (c_cmd is not None and killed_c != total):
        raise RuntimeError(f"Mutation suite failed: {survivors}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
