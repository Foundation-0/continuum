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
| Five charges (three unit, two of strength `q`) | exact counts `24 / 24 / 18` for the three tested cases, each above `(5-1)^2 = 16` |

The envelope boundaries are the double-eigenvalue spectra, and `1 - 3r^2 -+ 2r^3` factor as `(1 +- 2r)(1 -+ r)^2`, so the lower curve meets `F = 0` at `E = 1/4`.

## Contents

| File | Role |
| :--- | :--- |
| `REPORT.md` | Statements, proofs in outline, tables, and an explicit list of what is and is not verified |
| `verify_trace_one_gram_envelope.py` | Exact-rational verifier (standard library only, no floats, no bare `assert`) |
| `lean/` | Pure-`Init` Lean 4.36.0 package `TraceOneGram`: integer identities behind the envelope |

## Reproducing locally

```bash
python3 -I -B verify_trace_one_gram_envelope.py
python3 -I -O -B verify_trace_one_gram_envelope.py
python3 -I -B -W error verify_trace_one_gram_envelope.py
cd lean && lake build && lake env lean VerifyAxioms.lean
```

The three Python invocations print byte-identical output ending in `all 52 checks passed`.

## Scope

The Lean package proves the polynomial identities and the sharp envelope for integer eigenvalue triples (homogeneous in the trace, with `r` supplied as a hypothesis `r*r = q`). It does not formalise the real spectral theorem for symmetric matrices, the Coulomb geometry, or the five-charge equilibrium enumeration. The five-charge counts come from an interval-arithmetic atlas that is not re-run here; the verifier checks only the internal consistency of the published table.

## License

Apache-2.0.
