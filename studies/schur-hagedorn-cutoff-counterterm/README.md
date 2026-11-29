# Schur Scheme Invariance, $\mathbb{Q}(\sqrt{3})$ Hagedorn Witness, & $-\frac{4}{3}$ Cutoff Counterterm

Self-contained, CPU-only, pure Python standard-library study and offline verifier (`studies/schur-hagedorn-cutoff-counterterm/`) covering exact $\mathbb{Z}/\mathbb{Q}$ and quadratic-ring witnesses drawn from modular bootstrap (`hexagonmath.org/2611.00174v1`), weak-coupling Hawking–Page analysis (`hexagonmath.org/2611.00175v1`), and `PT-13` Schur-complement block elimination ([`periodic-table-invariants/`](../../periodic-table-invariants/README.md)).

## Epistemic & Arithmetic Scope (`VERIFIED (exact Z/Q arithmetic)`)

- **Arithmetic discipline:** [`verify_schur_hagedorn.py`](verify_schur_hagedorn.py) and [`test_schur_hagedorn.py`](test_schur_hagedorn.py) execute strictly in exact `int` and `fractions.Fraction` arithmetic (`0` floats, `0` `math.*`, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s), enforced by AST inspection and recorded inside [`schur_hagedorn_certificate.json`](schur_hagedorn_certificate.json).
- **Epistemic label:** All mathematical results in this study carry the status **`VERIFIED (exact Z/Q arithmetic)`** — meaning every listed algebraic witness, finite exhaustive shell enumeration, rational series bracket, and `13/13` adversarial tamper-refusal control is deterministically recomputed in pure $\mathbb{Z}/\mathbb{Q}$ on every `--check`. Parametric polynomial identities are verified over explicit finite grids here; no Lean proof execution or external empirical dataset run is bundled in this directory.
- **Receipt integrity:** `overall_passed` is derived dynamically as `all(checks.values())`, sealed with `payload_sha256` and `certificate_sha256`, and verified under `O_NOFOLLOW | O_NONBLOCK` + `os.fstat` strict JSON loading (`--check` also enforces parity with [`REPORT.md`](REPORT.md) and [`README.md`](README.md)).

## Verified Summary

| Witness | Epistemic Status | Key Computed Figures |
|---|---|---|
| Cyclotomic Eighth-Turn $R_8$ | `VERIFIED (exact Z/Q arithmetic)` | $R_8^4 = -I_4$, $R_8^8 = I_4$, minimal order `8`, $R_8^\top R_8 = I_4$; $\mathbb{Z}[\sqrt{2}]$ scale `-16` (`4th`) and `256` (`8th`) |
| $\mathbb{Q}(\sqrt{3})$ Hagedorn Transition | `VERIFIED (exact Z/Q arithmetic)` | $y_H = 2 - \sqrt{3}$, $x_H = y_H^2 = 7 - 4\sqrt{3}$, $N(y_H) = 1$, $z(x_H) = 1$; $\lfloor\sqrt{3}\cdot 10^6\rfloor = 1732050$, $q_{4a}(y_H) \in (-74/100, -72/100)$ |
| `PT-13` Schur & Scheme Invariance | `VERIFIED (exact Z/Q arithmetic)` | Exact completion `-655`, discriminant separation (`-44 < 0` vs `1 > 0`), invariant $A_2 Q_4 + 4 c_3^2 = 317$ (`317/22`) |
| Appendix G Row 8 & $A_2$ Lattice | `VERIFIED (exact Z/Q arithmetic)` | $I(0) \ge 19484529637/5604318720 > 869/250$; exhaustive $A_2$ shells `1:6, 3:6, 4:6, 7:12` |
| $-\frac{4}{3}$ Cutoff Counterterm | `VERIFIED (exact Z/Q arithmetic)` | Counterterm `-4/3` cancels UV bias (`res = -4/51` at `J=16`) vs omission floor `>= 2/3` |
| Scope-Boundary & R5 Controls | `VERIFIED (exact Z/Q arithmetic)` | `13/13` adversarial R5 controls killed + in-process & source-level logic-mutation tamper refusal |

## Contents & Reproduction

| File | Role |
|---|---|
| [`verify_schur_hagedorn.py`](verify_schur_hagedorn.py) | Pure-$\mathbb{Z}/\mathbb{Q}$ witness verifier, AST/hygiene scanner, `13/13` R5 controls, strict JSON certificate & docs-parity checker |
| [`test_schur_hagedorn.py`](test_schur_hagedorn.py) | Assertion-free R5, `O_NOFOLLOW`/JSON, sub-check coverage, source logic-mutation, and 3-mode `-I` suite (`0` stdout bytes on pass) |
| [`schur_hagedorn_certificate.json`](schur_hagedorn_certificate.json) | Canonical sealed certificate (`certificate_sha256: df3b1962f72fae426f865946987017d739ed500fef2a3c7302f10576e2f045aa`) |
| [`REPORT.md`](REPORT.md) | Full technical specification, exact rational values, scope boundaries, and SHA-256 verification summary |

```bash
cd studies/schur-hagedorn-cutoff-counterterm
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} verify_schur_hagedorn.py --check
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} test_schur_hagedorn.py
done
```
