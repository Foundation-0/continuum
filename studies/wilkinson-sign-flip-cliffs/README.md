# Wilkinson tubes and stability sign errors in binary64

The universal cliff hypothesis failed where it was tested hardest and held where the structure was adversarial. Neither the IEEE 14-bus nor the 30-bus AC power-flow benchmark lost the critical sign at a known state in the prescribed load range, so a universal two-sided law for the sign-flip width in the original physical coordinates is untenable. Signed Kuramoto swing-equation Hessians did lose it, even against the exact matrix of stored binary64 numbers, and orbital conjunction ellipsoids showed the same silent false-positive-definite cliffs through LAPACK `dsyevd`, `dpotrf` and `dgesv`. A verified sign test can abstain and escalate; adding a shift cannot recover an original sign or a lost direction.

## Scope

- **Falsified:** the universal cliff claim on IEEE 14/30-bus AC voltage-collapse power flow (152-digit oracle, bordered eigenpair refinement).
- **Positive:** silent false-PD cliffs on Kuramoto swing-equation Hessians and on orbital conjunction ellipsoids, with rotation and the method of forming the relative velocity changing the outcome at the same condition number.
- **Boundary:** shift-versus-verification — a shift cannot substitute for a verified sign test.

## Contents

- `FINDINGS.md` — full write-up with the first-order scales and the fold analysis.
- `run_all.py`, `common.py`, `ieee_data.py`, `exp1_ieee_powerflow.py`, `exp2_kuramoto_hessian.py`, `exp3_orbital_lapack.py` — exact experiment scripts.
- `verification.log` — three replica runs (`-I`, `-I -O`, `-I -W error`) byte-identical per experiment.
- `SUMMARY.json` — compact headline metrics extracted from the full results (the raw multi-megabyte payload is deliberately not committed).
