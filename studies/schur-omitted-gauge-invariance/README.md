# Two-Loop Omitted-Variable Schur-Complement Defect & Orthogonal Gauge Invariance

Self-contained, CPU-only study (`studies/schur-omitted-gauge-invariance/`) combining constructive Lean `4.36.0` pure-`Init` proofs (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) with exact pure-$\mathbb{Q}$ (`fractions.Fraction`) and cleared-denominator integer oracle verification.

## Epistemic & Arithmetic Scope (`VERIFIED (exact Z/Q + Lean 4.36.0 pure-Init)`)

- **Lean 4.36.0 constructive proofs (`40` theorems):**
  - [`SchurOmitted.lean`](SchurOmitted.lean) (`16` theorems): exact two-loop omitted-variable regression bias $a(\hat{\beta} - \beta) = \gamma b$, cleared excess numerator $a\,\mathrm{Var}(\beta X + \gamma Z) - \mathrm{Cov}(Y,X)^2 = \gamma^2(ac - b^2)$, strict attenuation when $\gamma \neq 0$ and $ac - b^2 > 0$, exact equality iff $\gamma = 0$, $3\times 3$ Schur extension $\det(A)\,\mathrm{excess} = \gamma^2 \det(\Sigma_3)$, and constructive non-vacuity witnesses.
  - [`GaugeShadow.lean`](GaugeShadow.lean) (`24` theorems): exact orthogonal Pythagorean gauge rotation invariance over $\mathbb{Z}$ for rank-2 spike shadows $M = \lambda(uu^\top + vv^\top) + \sigma^2 I$, projector trace, Frobenius norm, captured subspace energy, bulk orthogonal energy, Schur complement, and non-identifiability of individual spike axes across infinite Pythagorean gauge families.
- **Exact pure-$\mathbb{Q}$ & cleared-denominator integer parity:**
  - [`schur_omitted_gauge_verifier.py`](schur_omitted_gauge_verifier.py) executes zero-float exact rational arithmetic alongside an independent cleared-denominator integer oracle across two orthonormal spike frames and four Pythagorean gauge triples (`(3,4,5)`, `(5,12,13)`, `(8,15,17)`, `(20,21,29)`) plus `2x2` and `3x3` Schur blocks.
  - [`test_schur_omitted_gauge.py`](test_schur_omitted_gauge.py) verifies invariants, cross-oracle parity, refusal controls (`NON_ORTHOGONAL_GAUGE`, `NOT_ORTHONORMAL_SPIKE`, `NOT_POSITIVE_DEFINITE`), and strict AST/CRLF/hygiene checks with zero stdout bytes on pass.

## Reproduction

```bash
cd studies/schur-omitted-gauge-invariance
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} schur_omitted_gauge_verifier.py --check
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} test_schur_omitted_gauge.py
done
# With Lean 4.36.0 (`lean` and `lake` on PATH):
PYTHONDONTWRITEBYTECODE=1 python3 -I -B schur_omitted_gauge_verifier.py --check --live-lean
```
