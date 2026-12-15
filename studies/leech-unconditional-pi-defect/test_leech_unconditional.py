#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Non-tautological mutation & parity test suite for verify_leech_unconditional.py.

Zero bare assert statements, zero floating-point arithmetic, zero stdout/stderr on pass.
Verifies exact baseline digest plus 27 independent mathematical mutations (100% killed).
"""

from __future__ import annotations

import os
import sys
from typing import Any

# Ensure sibling module import works under `python3 -I -B`.
_STUDY_DIR = os.path.dirname(os.path.abspath(__file__))
if _STUDY_DIR not in sys.path:
    sys.path.insert(0, _STUDY_DIR)

import verify_leech_unconditional as vlu  # noqa: E402

EXPECTED_PAYLOAD_SHA256 = (
    "43f0760a8d2420df6566bfc299679408bacce55088b73d8a01123d9d4029c26b"
)


class TestFailure(RuntimeError):
    """Raised when baseline verification or any mutation kill test fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise TestFailure(msg)


def build_mutations() -> list[tuple[str, dict[str, Any]]]:
    base_parity = list(vlu.PARITY_ROWS)
    base_perm = list(vlu.PERM_INV_TABLE)
    base_tetrads = [list(t) for t in vlu.SEXTET_TETRADS]

    m_parity_bit = list(base_parity)
    m_parity_bit[0] ^= 1

    m_parity_zero = list(base_parity)
    m_parity_zero[11] = 0

    m_parity_dup = list(base_parity)
    m_parity_dup[1] = m_parity_dup[0]

    m_perm_swap = list(base_perm)
    m_perm_swap[0], m_perm_swap[1] = m_perm_swap[1], m_perm_swap[0]

    m_tetrad_swap = [list(t) for t in base_tetrads]
    m_tetrad_swap[0][3], m_tetrad_swap[1][0] = m_tetrad_swap[1][0], m_tetrad_swap[0][3]

    # Non-Golay 8-subset {0..7}: all even, sum=16 (0 mod 8), norm^2=32, fails Golay check only.
    bad_golay_octad_vec = (2, 2, 2, 2, 2, 2, 2, 2) + (0,) * 16
    # Even, norm^2=32, sum=12 (4 mod 8), fails mod-8 sum check.
    bad_mod8_vec = (4, 2, 2, 2, 2) + (0,) * 19
    # Wrong norm^2 = 48.
    bad_norm_vec = (4, 4, 4) + (0,) * 21

    # Distinct valid shell vectors that break the 24x24 Cramer identities.
    alt_a_deep_row0 = (4, 0, 4) + (0,) * 21
    alt_a_type3_row1 = (4, -4) + (0,) * 22

    # Note: check_full_shell_co0=False is used ONLY on mutations targeting stages 1-6
    # other than full-shell Co_0; baseline full verification runs with check_full_shell_co0=True.
    return [
        ("M01_golay_parity_bit_flip", {"parity_rows": tuple(m_parity_bit), "check_full_shell_co0": False}),
        ("M02_golay_parity_zero_row", {"parity_rows": tuple(m_parity_zero), "check_full_shell_co0": False}),
        ("M03_golay_parity_dup_row", {"parity_rows": tuple(m_parity_dup), "check_full_shell_co0": False}),
        ("M04_golay_parity_short_len", {"parity_rows": tuple(base_parity[:11]), "check_full_shell_co0": False}),
        ("M05_shell_duplicate_vec", {"mutate_shell_vec": (1, (4, 4) + (0,) * 22), "check_full_shell_co0": False}),
        ("M06_shell_wrong_norm_sq", {"mutate_shell_vec": (0, bad_norm_vec), "check_full_shell_co0": False}),
        ("M07_shell_bad_mod8_sum", {"mutate_shell_vec": (0, bad_mod8_vec), "check_full_shell_co0": False}),
        ("M08_shell_non_golay_octad", {"mutate_shell_vec": (0, bad_golay_octad_vec), "check_full_shell_co0": False}),
        ("M09_sidelnikov_k6_false_match", {"expect_k6_match": True, "check_full_shell_co0": False}),
        ("M10_perm_inv_swap_breaks_involution", {"perm_inv_table": tuple(m_perm_swap), "check_full_shell_co0": False}),
        ("M11_perm_inv_identity_collapses_m24", {"perm_inv_table": tuple(range(24)), "check_full_shell_co0": False}),
        ("M12_sextet_swap_breaks_zeta", {"sextet_tetrads": tuple(tuple(t) for t in m_tetrad_swap), "check_full_shell_co0": False}),
        ("M13_zeta_block0_sign_flip", {"zeta_block0_sign": 1, "check_full_shell_co0": False}),
        ("M14_cert_even_g_coeff0_perturb", {"cert_even_g_coeffs": (561, -232, 27, -1), "check_full_shell_co0": False}),
        ("M15_cert_even_g_coeff3_perturb", {"cert_even_g_coeffs": (560, -232, 27, -2), "check_full_shell_co0": False}),
        ("M16_cert_even_g_num_perturb", {"cert_even_g_num": 601, "check_full_shell_co0": False}),
        ("M17_cert_even_g_denom_perturb", {"cert_even_g_denom": 524161, "check_full_shell_co0": False}),
        ("M18_cert_poly_moment_l_perturb", {"moment_l": 1118207, "check_full_shell_co0": False}),
        ("M19_cert_poly_exp_scaled_perturb", {"cert_poly_expectation_scaled": 1281, "check_full_shell_co0": False}),
        ("M20_w_deep_perturb", {"w_deep": (4, 1) + (0,) * 22, "check_full_shell_co0": False}),
        ("M21_deep_max_dot_perturb", {"deep_max_dot_expected": 15, "check_full_shell_co0": False}),
        ("M22_w_type3_perturb", {"w_type3": (5, 2) + (1,) * 22, "check_full_shell_co0": False}),
        ("M23_type3_max_dot_perturb", {"type3_max_dot_expected": 25, "check_full_shell_co0": False}),
        ("M24_cramer_b_deep_entry_perturb", {"mutate_b_deep": (0, 0, 2), "check_full_shell_co0": False}),
        ("M25_cramer_a_deep_row_swap", {"mutate_a_deep": (0, alt_a_deep_row0), "check_full_shell_co0": False}),
        ("M26_cramer_b_type3_entry_perturb", {"mutate_b_type3": (1, 1, 7), "check_full_shell_co0": False}),
        ("M27_cramer_a_type3_row_swap", {"mutate_a_type3": (1, alt_a_type3_row1), "check_full_shell_co0": False}),
    ]


def main() -> int:
    # 1. Full baseline check (including full 196,560-vector Co_0 shell preservation).
    _, digest, _ = vlu.build_report({"check_full_shell_co0": True})
    require(
        digest == EXPECTED_PAYLOAD_SHA256,
        f"Baseline digest mismatch: {digest} != {EXPECTED_PAYLOAD_SHA256}",
    )

    # 2. All 27 non-tautological mutations must raise VerificationError (100% killed).
    mutations = build_mutations()
    require(len(mutations) == 27, f"Expected 27 mutations, found {len(mutations)}")
    for name, overrides in mutations:
        killed = False
        try:
            vlu.verify_all(overrides)
        except vlu.VerificationError:
            killed = True
        require(killed, f"SURVIVING MUTANT: {name}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
