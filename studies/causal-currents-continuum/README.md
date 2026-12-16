# Causal currents on a pulsed continuum

Three calculations distinguish a vanishing commutator, a sustained current and
a loss of information. They concern different maps. A nonzero commutator alone
does not imply a Markov circulation or a failure of injectivity.

## 1. Diagonal pulses

The covariance pulse is `W_a(S) = S (S + a I)⁻¹`. On a positive diagonal
coordinate it acts by `T_a(x) = x/(x+a)`. For `0 < a < 1` the unique positive
fixed coordinate is `1-a`. Every matrix commutes with the corresponding
scalar covariance.

For distinct positive coordinates the exact gap ratio is

```
|T_a(u) - T_a(v)| / |u-v| = a / ((u+a)(v+a)).
```

Strict contraction holds exactly when `(u+a)(v+a) > a`. In particular it
holds when both coordinates are at least `1-a`. At `a=1/2`, coordinates
`1/10` and `1/5` give a counterexample to unconditional contraction. Their
gap grows from `1/10` to `5/42`. The squared commutator grows as well for
any matrix that mixes the axes, since it equals `(Q₁₂²+Q₂₁²)(u-v)²`.
For all positive inputs the reciprocal gap contracts by exactly `a`,
as follows from `1/T_a(x) = 1 + a/x`. Iterating this affine recurrence
gives convergence to the positive fixed point.

With `Q = [[3,-4],[4,3]]/5`, `a=3/20` and initial diagonal `(100,1)`,
five pulses reduce the squared Frobenius norm of the commutator from
`313632/25` to `7585651084492800000000/2008394004806202552975962273881`.
The floor of the ratio is `3321516486847`. At `(17/20)I` the norm is zero.

## 2. Driven steady states and conservation

Write `a,b,c` for clockwise rates and `d,e,f` for reverse rates on the
same edges. The directed tree weights are `bc+de+dc`, `ca+ef+ea` and
`ab+fd+fb`. Divide by their sum Z to obtain the stationary distribution.
Every oriented edge has current `(abc-def)/Z`. Equal currents give zero
divergence at each node. For positive rates the current vanishes exactly
when the cycle ratio `Γ = abc/def` is one.

| Clockwise | Reverse | Γ | Stationary distribution | Current |
| --- | --- | --- | --- | --- |
| 3, 2, 2 | 1, 1, 1 | 12 | 7/26, 5/13, 9/26 | 11/26 |
| 2, 3, 1 | 3, 1, 2 | 1 | 3/11, 2/11, 6/11 | 0 |

Lean proves the sign and zero set of the squared flux difference. For both
rings Python also verifies `(Σ J²/Aᵢ)(Σ Aᵢ) ≥ 9 J²` with edge activity
`Aᵢ = Fᵢ+Bᵢ`. This is the quadratic, log-free calculation. It establishes
no logarithmic entropy or diffusivity theorem.

A three-node conductance Laplacian has terminal link g and interior links
x and y, all nonnegative. With positive pivot `x+y`, eliminating the
interior gives `Λ = (g + xy/(x+y)) [[1,-1],[-1,1]]`. This is the Schur
complement `L_BB - L_BI L_II⁻¹ L_IB`. It is symmetric with zero row and
column sums. For every terminal voltage pair the currents sum to zero and
the energy is `Λ₁₁(V₁-V₂)² ≥ 0`. The separate four-node example uses
interior block `[[5,-2],[-2,6]]` and gives conductance `41/26`.

**Drive order.** For linear products, `QD ≠ DQ` whenever Q mixes axes and
D is diagonal with unequal entries. Scalar D gives zero discrepancy.
The nonlinear experiment uses `C_B(S) = B S Bᵀ` and compares
`C_Q ∘ W_a ∘ C_D` with `C_D ∘ W_a ∘ C_Q`. For `D = diag(2,1/2)` the
squared distance between the two positive definite fixed points is
`8158424049/1790982400`. Python solves the affine systems in inverse
covariance coordinates using `W_a(S)⁻¹ = I + a S⁻¹`. Both implementations
substitute the solutions into the nonlinear maps. The control `D=I`
has a common fixed point. General scalar rescaling need not commute with
the nonlinear pulse. No global convergence claim for the driven maps is needed.

The rejection example uses a unit harmonic oscillator with initial position
and momentum one and leapfrog step `1/2`. Restoring position while keeping
proposal momentum `13/32` changes energy by `-855/2048`. Reversing the
initial momentum instead gives zero change.

## 3. Loss of injectivity

For any additive map with a nonzero kernel vector v, every pair x and x+v
collides, precluding a left inverse. This covers idempotent projections.
A separate proof derives non-injectivity directly from a zero determinant.

* Projection perpendicular to `(3/5,4/5)` maps both `(1,0)` and
  `(16/25,-12/25)` to the latter.
* On the nonpositive cone the centered barrier maps each coordinate to
  `min(0,rᵢ-mean(r))`. Translating all four inputs down preserves the
  output. The vectors `(0,0,-1/2,-1/2)` and `(-1/4,-1/4,-3/4,-3/4)`
  both give `(0,0,-1/4,-1/4)`.
* A zero multiplier sends every proposal to the zero vector.

These are mathematical statements about pulses, Markov chains, networks
and maps. They make no empirical claims about biological connectomes.

## Theorem index and conventions

All declarations live in the `Currents` namespace. The full theorem list
is in [VerifyAxioms.lean](CausalCurrents/VerifyAxioms.lean).

| Module | Main results |
| --- | --- |
| [Arithmetic](CausalCurrents/Arithmetic.lean) | `square_lt`, `sub_zero_eq`, `cancel_int`, `right_diag`, `left_diag` |
| [Regime1CommutingAttractor](CausalCurrents/Regime1CommutingAttractor.lean) | `scalar_null`, `fixed_iff`, `pulse_positive`, `reciprocal_step`, `reciprocal_contracts`, `contraction_iff`, `above_fixed`, `comm_formula`, `ordered_contracts`, `current_expands`, `trace_decreases`, `five_pulses` |
| [Regime2DrivenNess](CausalCurrents/Regime2DrivenNess.lean) | `ring_conservation`, `detailed_balance`, `production_positive`, `production_zero`, `schur_law`, `charge`, `work_dot`, `dirichlet`, `driven_order`, `driven_steady`, `identity_steady`, `ring_examples`, `four_node`, `rejection_example` |
| [Regime3CausalHorizon](CausalCurrents/Regime3CausalHorizon.lean) | `projection_horizon`, `singular`, `negative_fiber`, `barrier_fiber`, `gate_horizon`, `projection_example`, `barrier_example`, `gate_example` |

Lean clears denominators. `Frac` uses natural numerator and denominator,
`Flux` stores a signed difference over a common denominator, and `RatMat`
stores an integer matrix and its divisor. Rational interpretations use
positive denominators. For the pulse take the larger coordinate first,
write the inputs as `u/s,v/s` and the parameter as `a/s`. For rational
rates and conductances choose one common unit. The stationary probabilities
are unchanged and currents and conductances are in that unit. Potentials
`p-n,q-m` become `p+m,q+n` by a common shift. The barrier uses input
magnitudes in quarters and output magnitudes in sixteenths.

## Reproduction

Use Lean 4.36.0 with Init only and Python 3.10 or newer with the standard
library. Run from this directory with `leanchecker` on the executable path.

```sh
flock /tmp/lean_build.lock lake build
flock /tmp/lean_build.lock lake env leanchecker --fresh CausalCurrents
flock /tmp/lean_build.lock lake env leanchecker --fresh CausalCurrents.VerifyAxioms
python3 -I -B verify_causal_currents.py | cmp - CAUSAL_CURRENTS_CERT.json
python3 -I -O -B verify_causal_currents.py | cmp - CAUSAL_CURRENTS_CERT.json
python3 -I -B -W error verify_causal_currents.py | cmp - CAUSAL_CURRENTS_CERT.json
sha256sum -c SHA256SUMS
```

The build prints the axiom dependencies of all 84 theorems. Each list is
empty. The verifier performs 79 checks including ten perturbations and
writes sorted JSON to standard output. All three runs must match the
checked-in certificate byte for byte.
