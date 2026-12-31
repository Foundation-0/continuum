# Trace-one Gram moment envelope (`trace-one-gram-moment-envelope`)

For a three-dimensional equilibrium problem with unit directions `u_i` and weights `mu_i`, the second-moment operator `S = sum_i mu_i u_i u_i^T` is a positive semidefinite 3x3 matrix with trace one. Its first two nontrivial elementary symmetric functions `(E, F) = (e_2(S), e_3(S))` give a two-dimensional "moment diagram". This study records the exact shape of that diagram and what it says about the Hessian of the Coulomb potential.

## Results

| Statement | Exact form |
| :--- | :--- |
| Hessian determinant | `det(3S - I) = 27F - 9E + 2` |
| Characteristic polynomial | `det(lambda I - K) = lambda^3 + (9E - 3) lambda - D`, `K = 3S - I`, `D = det K` |
| Sharp envelope, `r = sqrt(1 - 3E)`, `0 <= E <= 1/3` | `max(0, 1 - 3r^2 - 2r^3) <= 27F <= 1 - 3r^2 + 2r^3` |
| Singular segment | `F = (9E - 2)/27`, `2/9 <= E <= 1/3` |
| Regular tetrahedron, one variable strength | one coincident threshold at `q = 1`; equilibrium counts `5 / 1 / 3` for `q < 1`, `q = 1`, `q > 1` |
| Five charges (three unit, two of strength `q`) | reported counts `24 / 24 / 18` for the three cases (atlas not shipped, completeness unverified), each above `(5-1)^2 = 16` |

The envelope boundaries are the double-eigenvalue spectra, and `1 - 3r^2 -+ 2r^3` factor as `(1 +- 2r)(1 -+ r)^2`, so the lower curve meets `F = 0` at `E = 1/4`.

## Four-variable product margin

[`Tusi4DSimplex.lean`](lean/TraceOneGram/Tusi4DSimplex.lean) expresses `S^4 - 256abcd` as a weighted sum of three squares, where `S = a+b+c+d`. For nonnegative integers the margin is nonnegative and vanishes exactly when all four entries coincide, including at zero trace.

Centering each entry as `x = 4a - S` gives invariants `(Q2, D3, H4) = (-e2(x), e3(x), e4(x))`. The module proves the elementary translation formulas and identifies the quartic discriminant with the squared Vandermonde. As a cubic in `H4`, that discriminant has discriminant `65536 D3^2 (8 Q2^3 - 27 D3^2)^3`.

| Entries | Product margin relative to `m^4` | `(Q2, D3, H4)` |
| :--- | :--- | :--- |
| Two each of `m+t` and `m-t` | `t^2 (2m^2 - t^2)` | `(32t^2, 0, 256t^4)` |
| Three `m-t` and one `m+3t` | `t^2 (6m^2 - 8mt + 3t^2)` | `(96t^2, 512t^3, -768t^4)` |

The proofs cover both triple-root orientations. The quartic discriminant vanishes on both strata. Their centered invariants coincide only when both parameters vanish.

## Contents

| File | Role |
| :--- | :--- |
| `REPORT.md` | Statements, proofs in outline, tables, and an explicit list of what is and is not verified |
| `verify_trace_one_gram_envelope.py` | Exact-rational verifier (standard library only, no floats, no bare `assert`) |
| `lean/` | Pure-`Init` Lean 4.36.0 proofs of the squared envelope bound, conditional unsquared form and the four-variable product bound |

## Reproducing locally

```bash
python3 -I -B verify_trace_one_gram_envelope.py
python3 -I -O -B verify_trace_one_gram_envelope.py
python3 -I -B -W error verify_trace_one_gram_envelope.py
cd lean && lake build && lake env lean VerifyAxioms.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
leanchecker --fresh TraceOneGram
leanchecker --fresh TraceOneGram.Tusi4DSimplex
```

The three Python invocations print byte-identical output ending in `all 52 checks passed`. The Lean audit reports no axiom dependencies for any theorem, including the integer arithmetic and polynomial checker lemmas.

## Scope

The Lean package proves polynomial identities and the squared discriminant bound for all integer eigenvalue triples. Clearing denominators extends that polynomial inequality to rational spectra. The separate unsquared envelope requires a nonnegative integer `r` satisfying `r*r = q`; this applies only when `q = s^2 - 3E` is a perfect square at the integer scale, not to every rational spectrum. It does not formalise the real spectral theorem for symmetric matrices, the Coulomb geometry, or the five-charge equilibrium enumeration. The five-charge counts come from an interval-arithmetic atlas that is not re-run here; the verifier checks only the internal consistency of the published table.

## License

Apache-2.0.
