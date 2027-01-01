# Wilkinson tubes and stability sign errors in binary64

The universal linear sign-flip-width law is falsified where it was tested hardest. Neither the IEEE 14-bus nor the 30-bus AC power-flow benchmark lost the critical sign at a known state in the prescribed load range (0/22 per system), so a universal two-sided law for the sign-flip width in the original physical coordinates is untenable. AC power flow does lose the sign at gaps of 10^-28 or smaller, at the quadratic fold scale. Signed Kuramoto swing-equation Hessians did lose it, even against the exact matrix of stored binary64 numbers, and orbital conjunction ellipsoids showed the same silent false-positive-definite cliffs through LAPACK `dsyevd`, `dpotrf` and `dgesv`. A verified sign test can abstain and escalate; adding a shift cannot recover an original sign or a lost direction.

## Scope

- **Falsified:** the universal linear sign-flip-width law on IEEE 14/30-bus AC voltage-collapse power flow (152-digit oracle, bordered eigenpair refinement). AC cliffs exist at gaps of 10^-28 or smaller; the width is not linear in unit roundoff times condition number.
- **Related:** #61 (Binary64 Cliff Atlas) covers the same domains, including AC past-nose Newton acceptance (A11). Its AC grouping and the falsification here agree once the falsified claim is stated as the linear-width law; see FINDINGS.md.
- **Positive:** silent false-PD cliffs on Kuramoto swing-equation Hessians and on orbital conjunction ellipsoids, with rotation and the method of forming the relative velocity changing the outcome at the same condition number.
- **Boundary:** shift-versus-verification — a shift cannot substitute for a verified sign test.

## Contents

- `FINDINGS.md` — full write-up with the first-order scales and the fold analysis.
- `run_all.py`, `common.py`, `ieee_data.py`, `exp1_ieee_powerflow.py`, `exp2_kuramoto_hessian.py`, `exp3_orbital_lapack.py` — exact experiment scripts.
- `verification.log` — 12 replica hashes from three runs (`-I`, `-I -O`, `-I -W error`) per experiment, byte-identical per experiment in the environment that recorded them. The experiment hashes are not portable: binary64 LAPACK and ufunc results can differ in the last ulp on other hardware. CI gates on the three-mode equality check and the `test` replica hash. The counts are not portable either: two CI runs of the same code disagreed on 266 of 462 count comparisons.
- `check_counts.py` — recomputes every count in `SUMMARY.json` from a `RESULTS.json` run and reports any difference. CI runs it without gating on the result and uploads `RESULTS.json` as an artifact.
- `SUMMARY.json` — compact headline metrics extracted from the full results (the raw multi-megabyte payload is deliberately not committed).
