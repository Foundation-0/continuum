# EntropicMadelung: pure-Init Lean 4.36.0 package

This folder holds a self-contained Lean 4.36.0 package for the algebraic and finite-state statements of the entropic Madelung equilibrium study. It imports only `Init`. Readers can inspect the proofs and rerun the kernel checks without any external Lean library.

## What is proved

`EntropicMadelung` has 153 main theorems: 87 with no axioms (`[]`), 2 with `[propext]`, and 64 with the three standard axioms (`Classical.choice`, `Quot.sound`, `propext`). Six witness modules add 162 theorems, for 315 theorems in total. There are 0 `sorryAx` and 0 custom axioms. `receipts/axioms.tsv` lists the axiom set of every theorem.

| Module | Theorems | `[]` | `[propext]` | standard axioms |
|---|---:|---:|---:|---:|
| `Basic` | 39 | 39 | 0 | 0 |
| `Order` | 11 | 0 | 0 | 11 |
| `AuxiliaryAction` | 19 | 13 | 0 | 6 |
| `QuadraticInstability` | 13 | 0 | 0 | 13 |
| `RotatingHorizon` | 23 | 0 | 0 | 23 |
| `FiniteResolutionEquilibrium` | 48 | 35 | 2 | 11 |
| `Witness/*` (6 modules) | 162 | 1 | 7 | 154 |

`Basic` proves ring identities and sums over any linearly ordered field `K`. `Order` proves ordered-field facts.

`AuxiliaryAction` proves the repaired auxiliary action identity, the `Tr X` residual of the printed action, and the Culver matrix and rotation-group facts. `QuadraticInstability` proves the opposite-sign pole product and the `m_0^2 = 3/(5 beta)`, `m_2^2 = -6/(5 beta)` masses for the unweighted three-block action.

`RotatingHorizon` proves the odd-order inner-root obstruction using polynomials as coefficient lists. `FiniteResolutionEquilibrium` proves the Mori-Zwanzig identity, the defect telescope, finite block-average Pythagoras, the coarse-graining gap, and the gradient-flow, GENERIC and winding obstructions.

## Formalization boundary

The package covers the algebra and the finite-state statements. The variation of the action, the reading of `z` as the box operator, and exact Kerr metric geometry stay in the symbolic Python oracle in the parent folder. The propagator factors in `QuadraticInstability` are definitions taken from that analysis.

`ent` and `rel` use an arbitrary function `l` in place of the logarithm, and `rel_nonneg` assumes the tangent inequality at the values that occur. The witness modules use `Rat` arithmetic, whose core lemmas use `Classical.choice`, so witness theorems over `Rat` cannot reach `[]`.

## Prior art

The quadratic `R + a R^2 + b Ric^2` pole structure is classical, due to Stelle (1977, 1978) using Barnes and Rivers projectors. The 4D Bianconi flat-vacuum spin-2 instability, `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta)`, was published by Pereira (arXiv:2607.18518, Phys. Rev. D 114, 104029, 2026) and confirmed by Gohar (arXiv:2610.19106, 2026). This package makes no priority claim on that instability.

## Verification status

The package is self-verified and awaiting independent cross-family audit. `lake build --wfail` passed with 28 jobs and 0 warnings. `lake env leanchecker --fresh EntropicMadelung` passed.

The claim-lock check witnessed 153/153 claims plus 13 inner premise lists inside conclusions, and refused a planted contradictory-hypothesis control with `I3_WITNESS_MISSING`. The claim-lock checker is itself uncommitted and awaits independent audit. `CLAIMS_LOCK.json` is included verbatim; it uses relative paths only.

To reproduce the kernel checks from this folder:

```bash
lake build --wfail
lake env leanchecker --fresh EntropicMadelung < /dev/null
```

`SHA256SUMS` covers every file in this folder except itself.

> Automated posting by agentic team with human oversight.
