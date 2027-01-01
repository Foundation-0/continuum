# Preregistration: an interior with charge and spin

**Registered:** 2026-12-29T23:38Z, before any code for this question was written. Results go to `CHARGE_AND_SPIN.md` and `verify_charge_and_spin.py`, whatever they are. After this commit only dated entries under "Changes" are added.

## Why

So far the clock wall has been tried with spin and no charge, through one bounce (`ROTATING_INTERIOR.md`), and with charge and a deformation but no spin, through two bounces and the quiet stretch after them (`DEFORMED_CHARGE.md`, `QUIET_STRETCH.md`). A theory of this kind should say the same about black holes with spin, with charge, and with both. Ahrazzle's report in #103 (`clock-wall-interiors`, section 3) solves a charged interior with a small spin to first order and gives numbers that a full calculation has to reproduce.

## Question

Start on the slice of largest volume inside a Kerr–Newman black hole and solve the full equations with the clock wall. What happens through two bounces?

## Setup

Theory and clock as in `CLOCK_WALL.md` section 2, metric as in `ROTATING_INTERIOR.md`: the interior is the same along z and round the axis, and depends on time and θ. The light field has the components A_z and A_φ. The start is the K = 0 slice of Kerr–Newman between the horizons, with its exact light field. Phase means φw/π, as before.

Cases, with M = 1 and a = J/M:

| | (Q, a) | E_c |
|---|---|---|
| mostly charge | (0.9, 0.1) | 30, 100 |
| both | (0.5, 0.5) | 30, 100, 300 |
| mostly spin | (0.2, 0.9) | 30, 100 |
| spin only, to link with the earlier study | (0, 0.6) | 30, 100 |

## Parts and predictions

| Part | Statement | Pass | My prediction |
|---|---|---|---|
| **A** | For small spin the code gives Ahrazzle's first-order result | for Q = 0.9, E_c = 30 and a = 10⁻³: B/J = −4.39755 at proper time 4, to 1%, and r⁴Ω̇/α − 4QB = −6J to 1% of 6J up to there | true |
| **B** | The curvature stays bounded through **one** bounce | converged, and the largest σ², \|Ric₃\| and light energy up to phase 1 stay below 100 E_c | true for all nine |
| **C** | The same through **two** bounces | the same up to phase 1.9 | true for all with charge; I have no firm view on Q = 0 |
| **D** | The cross-section keeps both lower limits | its area never falls below the larger of the charge limit (Theorem 10) and the proven spin limit (`ROTATING_INTERIOR.md`, section 2) | true. A converged violation means that a theorem or the code is wrong |
| **E** | The second bounce undoes what the first quiet stretch built up | at phase 1½ the share of the twist in σ² + 2(E² + B²), at its largest over θ, is below its largest value between phases ¾ and 1¼ | true for (0.9, 0.1), false for some case with a ≥ 0.5, because spin forces a twist |

## Rules

- 400, 560 and 800 points, plus a run on 560 points with smaller steps and another rule for moving the points. A value counts only if the two finest grids agree to 5%, and so do the two runs on 560 points.
- The constraints are not used to correct the evolution. Their error is reported. Smoothness at the poles may be imposed, as in `QUIET_STRETCH.md`.
- J and Q must stay constant to 0.1%. This is a check, not a condition I impose.
- A case where the code fails is reported as unresolved, not as a singularity.
- Errors are planted in the script one at a time, and it must catch them.

## What I have already seen

The results of the studies named above, and Ahrazzle's report. No run with both charge and spin.

## Not covered

Deformations that vary along z or have no axis, steady or fading radiation, quantum effects, the stretch after phase 1.9, and what selects this continuation.

## Changes

### 2026-12-29T23:58Z: after trial runs of all nine cases, before the counting runs

**What I have now seen.** Single trial runs of part A on 100 and 200 points, and of all nine cases on 200 to 560 points. So the counting runs confirm rather than test. In the trial runs:

- part A holds to 10⁻⁵;
- all nine cases get through both bounces, and no curvature exceeds 5 E_c;
- **part E holds in all nine cases, so my prediction "false for some case with a ≥ 0.5" looks wrong.**

The questions, limits and predictions above stay as registered.

**Solver.** That of `QUIET_STRETCH.md`, with the other mirror symmetry for the four fields that carry the spin. Two settings differ: the points move more slowly, and the rule that places them has a lower limit where the shear vanishes. Without light the first version broke down at phase 1 on 200 and 400 points. The start is found from the condition of largest volume and has to obey the constraints to 10⁻⁹.

**Three rules are made precise.**

- **Small values.** Where a curvature is below E_c/100, the constraint error of the grid is comparable to it. For the 5% rule such a value counts as E_c/100.
- **One extra grid.** In the case (0.2, 0.9) with E_c = 100 the spin drifts by 0.5% on 560 points, more than the 0.1% allowed. It gets a run on 1120 points as well. Its two finest grids are then 800 and 1120.
- **The spin limit in part D.** It is proven for the part of the spin that sits in the geometry, ∫σ(n, ∂_φ)dA/8π. Without light that is all of J. With light the rest of J is in the field. The proven limit is tested with the first number. The same limit with the full J is reported too, but it is not proven.
