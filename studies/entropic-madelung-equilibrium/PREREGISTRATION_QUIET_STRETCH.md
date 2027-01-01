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

### 2026-12-29T21:32Z: a different method, before the counting runs

**What changed.** The full equations can be followed much further than I expected, so the approximation is not needed. The registered handover to general relativity, the conformal coordinates and the search for slices are dropped.

- The full equations are solved on the same slices as in `verify_deformed_charge.py`, up to phase 2, with the wall in place.
- Time is counted from phase 2, so that phases like 2 − 10⁻¹⁰ are exact in the computer.
- The solver is new: 8th-order differences on equally spaced points, which the shift carries to where they are needed. Nothing is interpolated.
- The shortest waves on the grid are filtered at every step.
- **Smoothness at the poles is imposed** at every step in the first few points: no cone, and equal shear in all directions across the axis. This is not a correction by the constraints, but it is a correction, so I declare it.

**Rules that replace the two handover phases.**

- Each case is run on 400, 560 and 800 points, plus one run on 560 points with smaller time steps and a different rule for moving the points.
- σ², |Ric₃|, the energy of light, the magnetic part and the twist share are compared slice by slice at phases 2 − 10⁻ᵏ and at the end. A phase counts as reached if, there and at all earlier phases of the list, the runs on 560 and 800 points agree to 5%, and so do the two runs on 560 points.
- A case that does not reach phase 2 counts for parts B and C only up to the phase it reached, and not at all for part D.
- For part A the comparison is with `verify_deformed_charge.py`, slice by slice at the phases listed in section 4 of `DEFORMED_CHARGE.md`.
- An independent check: once the wall is negligible, W = α√η obeys the flat wave equation. This makes the largest value of W and its partner a constant, which no equation of the solver knows about. Its drift is reported.

**What I have already seen.** Many trial runs of all nine cases while building the solver, so the counting runs confirm rather than test. In the trial runs:

- five cases reached phase 2: the three with ε = 10⁻⁴, and (0.5, 100) and (0.2, 300) with ε = 10⁻². The case (0.9, 30) with ε = 10⁻² came to 2 − 10⁻¹⁸, and the three cases with ε = 0.1 stopped between 2 − 10⁻¹¹ and 2 − 10⁻¹⁶;
- part B held wherever the runs could be trusted;
- **part C held in all nine cases, so my prediction "false for some (0.2, 300)" looks wrong;**
- part D was false in most cases that reached phase 2.

The questions, limits and predictions above stay as registered.

### 2026-12-29T23:05Z: after the counting runs

Results: [QUIET_STRETCH.md](QUIET_STRETCH.md). Three things differ from what is written above.

- **A step limit.** Runs also stop after 108·(points)/(Courant number) steps. I did not declare this before the runs. It can only make a case count for less.
- **A correction.** The entry above says that part B held wherever the trial runs could be trusted. That was wrong: I had compared values on single slices, not the largest values in between. In (0.5, 100) with ε = 10⁻² the trial runs already went above the earlier maximum.
- **Sampling.** The largest values between phases 1 and 1.9 are now taken at every third step instead of every tenth, because the coarser grids missed a sharp peak by 2.4%. This changes no verdict.
