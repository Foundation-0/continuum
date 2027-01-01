# Preregistration: the quantum energy in the bouncing interior

- **Registered:** 2026-12-29T12:29Z, before any computer check. **Not blind** for parts A to C and the first half of D: the predictions come from a hand sketch made just before. **Blind** for the second half of D.
- **Who:** the session working on PR #102.

Results go into `QUANTUM_ENERGY.md` and `verify_quantum_energy.py`. This file will not be edited after registration, except for dated entries under "Changes".

## Question

A steady stream of negative energy destroys the charged clock-wall interior ([CLOCK_WALL.md](CLOCK_WALL.md) sections 4 and 8), and quantum theory gives such a stream at the inner horizon of an ordinary charged black hole. Does it also do so in the bouncing interior, where there is no inner horizon? And what does the quantum energy do to the white hole of [MATTER_CLOCK.md](MATTER_CLOCK.md), Theorem 4?

## Model

The two-dimensional (Polyakov) estimate for N massless fields that depend on t and z only, divided by the area of the sphere. On ds² = −dt² + a²dz² + r²dΩ² the sketch gives, with q = Nħ/12π, one extra term in the constraint of CLOCK_WALL.md section 3:

    2(μ − q ȧ²)/(a²r²)     in place of     2μ/(a²r²).

The part μ is the steady stream, fixed by the quantum state. The part −qȧ² is fixed by the geometry. The state of thermal balance with the outer horizon (Hartle–Hawking) has μ = qκ², with κ the surface gravity of that horizon.

## Parts

| Part | Claim to test | Prediction | Pass | Fail |
|---|---|---|---|---|
| **A. Sign of the steady part** | μ ≥ 0 in every state that is the same along an infinite z axis | true, so the dangerous case μ < 0 does not occur in this model | a proof, using known quantum inequalities | a state with μ < 0 |
| **B. Back-reaction** | With the quantum term in the equations, and the charge large enough compared with q, the interior still exists forever with a smallest radius and bounded curvature on the slices | true | a proof with an explicit condition on Q, E_c and q | a solution that breaks down although the charge is large, or no usable condition |
| **C. Completeness** | In thermal balance the endless interior is complete, so the black hole's own quantum radiation does the job that Theorem 9 of CLOCK_WALL.md gave to radiation sent in by hand | true. In the state with μ = 0 it stays incomplete | a proof, or numerical growth of the affine length without a limit if no proof is found (then "partial") | the affine length converges |
| **D. White hole** | The quantum energy stays finite at the outer horizon of the white hole that follows if the clock stops | false in general: it diverges like (κ² − κ_n²)/a², where κ_n is the surface gravity of the new horizon in the same units | finite for an open range of parameters | divergence for all but special parameters |
| **D, second half** | There are special parameters with κ_n = κ | **no prediction** | a sign change of κ_n − κ, located numerically | none in the range Q/M from 0.1 to 0.99, E_cM² from 10 to 10⁴, one and two turns |

If D comes out as predicted, Theorem 4 of MATTER_CLOCK.md stays true as a statement about the classical equations, but the white hole is not a safe ending once quantum energy is counted. That would be the headline of part D.

## Rules

- Every identity is machine-checked, and the script is tested with planted errors.
- The equations with back-reaction are derived from an action and checked against the conservation law, not only against the sketch.
- Numerical statements are repeated with a smaller step.
- Results that are already known are labelled so.
- **Not covered, and to be said next to every result:** waves with angular dependence, which carry most of the quantum energy in four dimensions; the coupling of the fields to the changing size of the sphere; one-sided streams, as from a black hole that evaporates; a z axis that closes on itself, where a negative Casimir energy is possible.

## Who does what

| Task | Who | Status |
|---|---|---|
| Quantum energy in the bouncing interior, parts A to D | this session (#102) | **claimed here** |
| What selects the continuation, for example an expanding universe | open | free. I would take it after this one |
| Joint coarse-graining of matter and geometry | Ahrazzle (#103) | theirs |
| Classification of which quantities can be bounded | suggested to #104 | theirs |
| Fading radiation in Theorem 9 of CLOCK_WALL.md | open | free |

## Changes

**2026-12-29T12:38Z, with the results.** The question, model, parts and rules are unchanged.

- **Part D, second half (blind):** passed. The existence of the special parameters is proved, not only located numerically. The proof (mirror symmetry, Theorem 3 of QUANTUM_ENERGY.md) was found after seeing in the first table that κ_n = κ goes with M_n = M.
- **Range:** for two turns, seven of the 24 grid points in Q and E_c could not be resolved, because the sphere grows beyond about 5·10⁸ M and the constraint is lost in rounding. The special charges were also computed for three turns and for E_cM² = 1, outside the registered range.
- Part B: the condition is r_min² ≥ 8q, with r_min² = (√(1+2E_cQ²) − 1)/E_c.
