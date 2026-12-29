# Preregistration: the quiet stretch after the second bounce

**Registered:** 2026-12-29T15:50Z, before any code for this question was written. Results go to `DEFORMED_CHARGE.md` and to a new script, whatever they are. After this commit only dated entries under "Changes" are added.

## Why

The largest linear growth of a twist in the charged interior, 2.4·10⁵ for (0.9, 30), comes between phases 1.9 and 2. The runs in `DEFORMED_CHARGE.md` do not resolve this stretch in eight of nine cases, because the waves become too sharp for coordinates that follow slices of constant K.

## Question

Does the curvature stay bounded up to phase 2, where K = 0 and the volume is largest?

## Method

The wall is E = E_c sin²(wφ) and K = −sin(2wφ)/(2w), so exactly

    E = ⅔K² + E²/E_c.

Without the last term the equations are those of general relativity in slices of constant K. That term is a share sin²(wφ) of E: 10% at phase 1.9, 0.1% at 1.99 and 10⁻⁵ at 1.999. So the plan has three steps.

1. Follow the full equations with `verify_deformed_charge.py` up to a handover phase p.
2. From there solve general relativity with light in conformal coordinates (T, y), in which light moves at speed one. There W = α√η obeys the flat wave equation, and the other fields obey wave equations on a known background.
3. In the resulting spacetime find the slices of constant K, including K = 0, and measure the same quantities on them.

The later the handover, the smaller the error. This is an approximation of the theory with a controlled error, not an exact solution of it.

## Parts and predictions

The nine cases of `PREREGISTRATION_DEFORMED_CHARGE.md`. "Curvature" means the largest over θ of σ², |Ric₃|, the energy of light and the magnetic part of the Weyl curvature on the slices.

| Part | Statement | Pass | My prediction |
|---|---|---|---|
| **A** | The method reproduces the full equations where both work | agreement to 5% at the phases listed as reached in section 4 of `DEFORMED_CHARGE.md`, with a handover well before them | true |
| **B** | The curvature stays bounded up to phase 2 | none of the four quantities exceeds, between phases 1.9 and 2, its largest value between phases 1 and 1.9 of the same run | true for all nine |
| **C** | The twist takes over again | its share of σ² + 2(E² + B²) exceeds ½ somewhere between phases 1.9 and 2 | true for all (0.9, 30) and (0.5, 100), false for some (0.2, 300) |
| **D** | The interior stays tame for its size | at phase 2 the largest \|Ric₃\| × (smallest cross-section)/4π is below 100. It is about 1 without a twist | false in some case with (0.9, 30) |

What I have already seen: single runs of the full equations up to the phases in that section 4, and to phase 2 for (0.2, 300) with ε = 10⁻⁴.

## Rules

- At least two handover phases and three grids per case. A value counts only if the two latest handovers and the two finest grids agree to 5%.
- The constraints are not used to correct the evolution. Their error is reported.
- A case where this is not reached is reported as unresolved.
- Errors are planted in the script one at a time, and it must catch them.

## Not covered

The third bounce. The contraction after phase 2 starts from a much larger interior, up to r ≈ 5·10⁴ for (0.9, 30), so the wall may then act on much finer structure. That needs its own test.

## Changes

None yet.
