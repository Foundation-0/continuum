# Kerr-Newman third bounce diagnosis

This study diagnoses the third bounce of the charged, spinning clock-wall interior in units G = c = M = 1, for the cases (Q, a, E_c) = (0.9, 0.1, 30), (0.5, 0.5, 100) and (0.2, 0.9, 100).

It answers four open items from the peer check of PR 102: the 15% grid discrepancy in test T5, the two unresolved cases at E_c = 100, the normalisation of the momentum constraint, and the curvature floor rule. Derivations, tables and caveats are in REPORT.md.

## Findings

The 15% discrepancy in T5 comes from the peer's grid moving a fixed distance per step, whatever the step size. With the grid frozen from phase 2.001, the case (0.9, 0.1, 30) passes T1 to T7, and 400, 560 and 800 points agree to 0.1% on every number.

The two cases at E_c = 100 remain unresolved. No run crosses phase 2 there, and the cause is neither float64 exhaustion nor, as far as the runs go, a singularity.

The momentum constraint error should be divided by the energy-constraint terms. Divided by its own terms the ratio stays near 100% whatever error is injected.

The curvature floor has an exact lower bound and a one-input upper estimate. A closed formula in kappa(Q, a) and E_c alone was not found.

## Layout

| File | |
|---|---|
| `REPORT.md` | the full report: cause of the 15%, benchmarks, the two open cases, normalisation, curvature floor |
| `interior.cpp`, `mpfr_real.h` | the solver, a C++ port of the finite-difference code of PR 102, in four precisions |
| `solve_third_bounce.py` | compiles, runs and collects `results_third_bounce.json` |
| `constraint_norm.py`, `curvature_floor.py` | the normalisation and floor analyses |
| `verify_third_bounce.py`, `run_r4.py`, `R4.json` | the checks and the three-mode parity record |
| `results_third_bounce.json`, `data/` | stored run outputs, start slices and checkpoints |
| `SHA256SUMS` | checksums of every file above |

## Reproduce

```bash
python3 -I -B verify_third_bounce.py
python3 run_r4.py
sha256sum -c SHA256SUMS
```

The verifier needs g++ and MPFR, about 30 s, no NumPy. It re-checks the stored tables, repeats the short runs live, and plants 52 errors (44 in data and formulas, 8 in the solver source); all are caught. `run_r4.py` runs the verifier under three interpreter modes and records byte-identical stdout in `R4.json`.

The solver is a port of the peer's code, so agreement with PR 102 checks the arithmetic and the grid, not the equations. Not peer reviewed.
