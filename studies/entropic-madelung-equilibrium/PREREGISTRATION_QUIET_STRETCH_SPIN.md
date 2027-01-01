# Preregistration: the quiet stretch after the second bounce, with charge and spin

**Registered:** 2026-12-30T01:24Z, before any run past phase 1.9 with total spin. Results go to `QUIET_STRETCH_SPIN.md` and `verify_quiet_stretch_spin.py`, whatever they are. After this commit only dated entries under "Changes" are added.

## Why

`CHARGE_AND_SPIN.md` stops at phase 1.9. The charged interiors with a deformation showed that much happens after that (`QUIET_STRETCH.md`): the twist takes over and the slices become long, thin spindles, while the curvature stays bounded as far as they could be followed. Does the same hold when the hole has a total spin? The slices at phase 2 are also the start of the third bounce.

## Question

What do the nine interiors of `CHARGE_AND_SPIN.md` do between phases 1.9 and 2, where the wall is almost off?

## Parts and predictions

"The four curvatures" are the largest over θ of σ², |Ric₃|, the energy of light and the magnetic part of the Weyl curvature.

| Part | Statement | Pass | My prediction |
|---|---|---|---|
| **A** | The curvature stays bounded | between phases 1.9 and 2 none of the four exceeds E_c | true for all nine |
| **B** | It does not even come back to earlier values | none of the four exceeds its largest value in the same run since the start | true for all nine |
| **C** | The twist takes over again | its share of σ² + 2(E² + B²) exceeds ½ somewhere between phases 1.9 and 2 | false for the two cases (0.9, 0.1), true for the other seven |
| **D** | The end can be reached | phase 2 counts as reached for at least three of the nine cases | true |
| **E** | The interior stays tame for its size | where phase 2 is reached, the largest \|Ric₃\| × (smallest cross-section)/4π is below 100 there | true for (0.9, 0.1), false for some other case |

Part B is not the test used in `QUIET_STRETCH.md`, which compared with the values since phase 1. I know already that |Ric₃| is still rising at phase 1.9 in several of these cases, so that test would fail at once. Its result is reported as well.

## Rules

As in `QUIET_STRETCH.md` and `CHARGE_AND_SPIN.md`, with these points fixed now:

- 400, 560 and 800 points, plus a run on 560 points with smaller steps and another rule for the points. For (0.2, 0.9) with E_c = 100 also 1120 points, which are then its finest grid.
- The runs are compared at phases 2 − 10⁻ᵏ and at the end. A phase counts as reached if, there and at all earlier phases of the list, the two finest grids agree to 5%, and so do the two runs on 560 points. A curvature below E_c/10⁶ counts as E_c/10⁶.
- J and Q stay constant to 0.1% as far as a case counts. This is a check, not a condition I impose. So is the constraint, whose error is reported.
- A run stops after 108·(points)/(Courant number) steps.
- A case that does not reach phase 2 counts for A, B and C only up to where it got, and not for E.
- A case where the code fails is reported as unresolved, not as a singularity.
- Errors are planted in the script one at a time, and it must catch them.

## What I have already seen

The results of the two studies named above, up to phase 1.9 with total spin and up to phase 2 without.

## Not covered

The third bounce. Whoever takes it registers it separately. Also open: deformations that vary along z or have no axis, radiation, and quantum effects.

## Changes

### 2026-12-30T02:10Z: another variable for the twist, before the counting runs

**Why.** In the first trial runs J drifted far beyond the 0.1% allowed. It is what remains of large contributions that cancel, because the slices get very large and very uneven.

**What changes.**

- **The twist is carried by the potential of the spin density.** Its equation is a total derivative that vanishes at both ends, so J is a constant of the solver. The check "J constant to 0.1%" therefore says nothing any more.
- **In its place each case gets one more run in the old variables**, on 560 points, where J is free to drift. I report how far the two agree. This run does not decide which phases count.
- In trial runs of two cases on 200 points up to 2 − 10⁻⁵, the largest curvatures agree to about 2%, although J drifts by a factor of up to 10⁴ in the old variables. So the drift hardly shows in the curvature there.
- All other settings are those of `CHARGE_AND_SPIN.md`. I tried seven others in two hard cases, judged by the constraint error, and none removes the problem below.

**What I have now seen.** Trial runs of all nine cases on 200 and 400 points, and of two on 800. So the counting runs confirm rather than test.

- Parts A and B held in all nine cases, as far as each run went.
- **Part C held for both (0.9, 0.1) cases, so my prediction "false" looks wrong there.** For (0, 0.6) with E_c = 100 the share was still below ½ where the run on 400 points ended.
- **Part D looks doubtful:** on 400 points only (0.9, 0.1) with E_c = 30 reached phase 2.
- **Part E looks false for that case**, against my prediction: the size there is about 3·10¹³.
- The cases with much spin and little or no charge end early. A thin layer near the pole gets too few points after the second bounce, and the constraint error exceeds 10%. I expect them to be unresolved.

The questions, limits and predictions above stay as registered.
