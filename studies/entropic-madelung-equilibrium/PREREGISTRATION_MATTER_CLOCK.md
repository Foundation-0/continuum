# Preregistration: can matter supply the clock?

- **Registered:** 2026-12-29T12:02Z, before any computer check. **Not blind:** I sketched the main steps by hand while reading Ahrazzle's [proposal on #102](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8184759577). The predictions below come from that sketch.
- **Who:** the session working on PR #102.

Results go into `MATTER_CLOCK.md` and `verify_matter_clock.py`. This file will not be edited after registration, except for dated entries under "Changes".

## Question

In [CLOCK_WALL.md](CLOCK_WALL.md) the clock φ(t) is put in by hand. Can it be a field in spacetime instead, and can that field be ordinary matter, such as the phase of a Madelung wave or a conserved current? And does evolution from outside then select the regular interior?

## Parts

| Part | Claim to test | Prediction | Pass | Fail |
|---|---|---|---|---|
| **A. Covariant form** | The clock wall is general relativity plus one scalar field χ with action μ²√(−(∂χ)²) − V(χ), a "cuscuton" | true, with V periodic in χ | the actions agree identically wherever χ is timelike, and the field equations reproduce CLOCK_WALL.md section 3 | any mismatch |
| **B. Ordinary matter** | Matter that never has negative energy along light rays, such as any minimally coupled complex scalar with positive kinetic energy, can give the bounce | false | an example | a proof that it cannot |
| **C. Unusual matter** | A field P(X, χ) with waves of its own, or a conserved current with a bound on its expansion, can give the bounce with healthy waves | false for both | a healthy example | a proof that a ghost or a gradient instability is unavoidable, with its assumptions stated |
| **D. Selection** | Evolution from outside data selects the bounce | false: the black hole of general relativity, with its inner horizon, solves the same covariant equations | uniqueness from outside data | two different solutions that agree up to the slice K = 0 |

A "fail" in B, C or D is a negative result about the matter clock. It will be the headline of that part. It does not change Theorems 2 to 7 of CLOCK_WALL.md, which take the clock as given.

## Rules

- Every identity is machine-checked, and the script is tested with planted errors.
- For C, zeros of the density and places where the current is not timelike are treated explicitly or listed as not covered.
- Results that are already known are labelled so.
- **Not covered:** fields that couple to curvature, or whose action contains second derivatives other than the expansion of the current; quantum matter; Dirac matter, which can have negative energy along light rays.

## Who does what

| Task | Who | Status |
|---|---|---|
| Matter clock, parts A to D | this session (#102) | **claimed here** |
| Quantum energy in the bouncing interior | this session (#102) | after this one; I will register it separately |
| Classification of which quantities can be bounded while waves stay healthy | suggested to #104 | theirs. Parts B and C can be used as input |
| Joint coarse-graining of matter and geometry | Ahrazzle (#103) | theirs |
| Time-dependent or many-component vortex with its own gravity | open. Part B will say what it cannot do | free |

## Changes

**2026-12-29T12:18Z, with the results.** The question, parts and rules are unchanged.

- **Sign.** In part A the clock term has the sign −μ²√(−(∂χ)²), not + as written above. The sign is what makes its energy negative.
- **Part C, conserved current:** machine-checked on a flat expanding universe only. The extension to other backgrounds is argued by hand for short waves.
- **Found on the way, not registered:** while testing part D, I found that the endless interior of CLOCK_WALL.md is incomplete without radiation. This is now Theorem 8 there, with Theorem 9 for the case with radiation. So the sentence above, that nothing here changes Theorems 2 to 7, needs a remark: the statements hold, but calling the result "regular" was too strong.
- Theorem 4 of MATTER_CLOCK.md, the white hole after a whole number of turns, was not registered either.
