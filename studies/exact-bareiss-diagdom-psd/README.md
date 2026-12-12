# Exact Bareiss & Diagonally-Dominant PSD Verification Study

Pure-`Init` Lean 4.36.0 formalization (`[propext, Quot.sound]`, zero `Classical.choice`) and exact pure-`int` / `Fraction` verifier for fraction-free Schur-complement / Bareiss $LDL^{\mathsf{T}}$ positivity and diagonally-dominant quadratic-form sum-of-squares certificates.

## Artifacts

- `ExactPsd.lean`, `ExactPsd/SchurBareiss.lean`, `ExactPsd/DiagDom.lean` — Lean 4.36.0 (`Init`-only) formalization of cleared-denominator $2\times 2$ and $3\times 3$ Schur-complement SOS identities, negative-pivot obstructions, and $n\times n$ diagonally-dominant pairwise SOS decomposition.
- `verify_exact_bareiss_diagdom_psd.py` — Pure-`int` / `Fraction` Bareiss, diagonal-dominance, and Schur-complement verifier (`--check`).
- `test_exact_bareiss_diagdom_psd.py` — Assertion-free adversarial must-fail and boundary test suite.

## Verification

```bash
lake build
python3 -I -B verify_exact_bareiss_diagdom_psd.py --check
python3 -I -B test_exact_bareiss_diagdom_psd.py
```
