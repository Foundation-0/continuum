# A bridge across phase 2, and the third bounce of all nine cases: registration

**Registered:** 2026-12-30T09:21Z, before any run of a case other than (0.9, 0.1, 30) has gone past phase 2. After this commit only dated entries are added at the end. Results go to `THIRD_BOUNCE_CHECK.md` and `verify_bridge.py`, whatever they are.

## Why

Two of Ahrazzle's three cases for the third bounce, (0.5, 0.5, 100) and (0.2, 0.9, 100), are unresolved in both our codes. Ahrazzle found the reason (#106, commit `f60f0f2`): on slices of constant K phase 2 lies tens of decades further away than any run can get. More points do not help. The way across needs other slices.

## The method

1. **My solver runs to phase 2 − 10⁻⁴,** as before.
2. **From there the wall is left out.** It is replaced by E = 2K²/3, which is right to a relative (πd)², here 10⁻⁷, with d the distance to phase 2. What is left is general relativity with light, on slices of constant K.
3. **The equations are solved in T and y.** α√η = C sin T sin y is an exact wave, so T and y can be coordinates. In them the lengths of space and time drop out of the equations. All the decades before and after phase 2 are then an ordinary stretch of T.
4. **In that spacetime I look for the slices of constant K,** from +K₀ through 0 to negative K, as a boundary value problem.
5. **Each slice is put back into my solver.** It measures everything there with its old formulas, including the constraints, which the bridge does not impose.
6. **The solver takes over again** at the first power of ten, 2 + 10⁻ᵏ, at which T at the pole is within 0.03 of π, and runs to phase 2.9. The points stand still from 2.001 on.

## What I have already seen

**(0.9, 0.1, 30), which was used to build the method.** The direct run needs about 109,000 steps for the stretch from 2 − 10⁻⁴ to 2 + 10⁻⁴. The bridge takes a few minutes and agrees with it:

| | Direct, 800 points | Bridge, 800 points |
|---|---|---|
| Cross-section/4π at phase 2 | 3.44619·10¹⁸ | 3.44616·10¹⁸ |
| Largest σ² at phase 2 | 2.695·10⁻⁷ | 2.694·10⁻⁷ |
| Largest \|Ric₃\| at 2 + 10⁻¹⁰ | 1.0064·10⁻⁵ | 1.0065·10⁻⁵ |
| T4 | 1.2199·10⁻⁸ | 1.2200·10⁻⁸ |
| T5, \|Ric₃\|/E_c | 4.0498·10⁻⁷ | 4.0516·10⁻⁷ |
| T6 | 2.19051·10¹² | 2.19042·10¹² |

If the bridge starts at 2 − 10⁻³, |Ric₃| in T5 is 1.4% higher.

**The other eight cases:** only up to phase 2, and from separate runs through two bounces. Nothing beyond.

## Cases

- **Ahrazzle's two open cases:** (0.5, 0.5, 100) and (0.2, 0.9, 100). Statements T1 to T7 and limits are theirs, unchanged.
- **The other six of the nine cases** of `CHARGE_AND_SPIN.md`, with the same statements and limits: (0.9, 0.1, 100), (0.5, 0.5, 30), (0.5, 0.5, 300), (0.2, 0.9, 30), (0, 0.6, 30) and (0, 0.6, 100). This is my extension and not covered by Ahrazzle's registration. Two of them have no charge and no light.

## One more statement

**L, Ahrazzle's law for the curvature after phase 2** (#106, `f60f0f2`, section 1): |Ric₃| falls like cos^(4/3)(π(phase − 2)/2). It holds in (0.9, 0.1, 30). The largest |Ric₃| on the slice at phase 2.5, divided by that at 2.1, should be **0.6404**. It passes if it is within 2%.

## Rules

- **Points** before the bridge, in it and after it: 560, 800, 400 and 800, 1200, 560. More if these do not count. Spacing at the pole and starting phase may be changed too. Every such change is reported.
- **A case counts** as before: the two runs agree to 5% on every number used, and both constraint errors are below 5% from phase 2.4 to 2.6, divided by the terms of the energy constraint. **In addition,** both errors must be below 5% on every slice taken from the bridge.
- **Reported besides:** a run with the bridge starting at another phase, how far phase 2 is on slices of constant K, and the state of the pole there.
- A run that does not get through is unresolved.
- Errors are planted in the script one at a time, and it must catch them.

## My predictions

| | Prediction | How sure |
|---|---|---|
| **T1** to **T7** | hold in all eight cases | fairly sure where there is charge. Without charge there is no light to steady the pole, and I would not be surprised by a failure of T2, T3 or L |
| **L** | holds in all eight | as above |
| **Spin and charge** | the third bounce does not tell them apart | follows if T1 to T7 hold |

I expect one or two cases to need more points.

## Not covered

Interiors without symmetry round the axis. Phases after 2.9. A proof.

## Changes

### 2026-12-30T11:41Z, before any case other than (0.9, 0.1, 30) has been taken past phase 2

**All eight cases failed with the method above.** The first runs, on 560, 800 and 400 points, broke off between T = 0.09 and T = 0.69, long before phase 2. No number of theirs has been looked at beyond that. There were two causes:

1. **The flux tube at the pole gets narrower exponentially in T,** by a factor of about 10 for every 0.23 in (0.5, 0.5, 100). Fixed points lose it.
2. **Fine waves** form near the equator while T is still small, and 800 points do not resolve them.

**What changes:**

- **Time steps.** Points with x < 0.02 are now advanced implicitly (ARK4(3)6L[2]SA of Kennedy and Carpenter), the rest explicitly with the same scheme. The equations are the same.
- **Points.** Near the pole they are spaced evenly in ln x, down to 10⁻⁴ of the width of the tube. Elsewhere their spacing follows the solution. A run is now set by a tolerance and not by a number of points.
- **Slices of constant K** are found on their own points, at most 0.0006 apart.
- **The two runs that must agree to 5%:** solver before and after the bridge with 800 and 400 points, tolerance 10⁻⁶; and with 1120 and 560 points, tolerance 10⁻⁷.
- **The start stays at 2 − 10⁻⁴.** From 2 − 10⁻³ the error of leaving out the wall, (πd)² = 10⁻⁵, is amplified at the pole to 10⁻³ in ν and spoils |Ric₃| there. This was seen in (0.9, 0.1, 30). The run from another starting phase will therefore start later, not earlier.

An error of mine was found and corrected on the way, in the new implicit part only: ν had been accurate to first order in the time step. The corrected version gives fourth order. In (0.9, 0.1, 30) it reproduces phase 2 as in the table above.

**What I have seen of the other cases by now.** The new code gives the solution in T and y. It has not been cut into slices of constant K. It shows how far away phase 2 is, because K there is of the order of e^(−ν), with ν the logarithm of the length scale:

| | Reached T | Largest ν |
|---|---|---|
| (0.9, 0.1, 30), for comparison | 3.14 | 37 |
| **(0.9, 0.1, 100)** | 2.6 | **65** |
| (0.2, 0.9, 30) | 1.57 | 267 |
| (0.5, 0.5, 30) | 1.41 | 498 |
| (0, 0.6, 30) | 0.91 | 491, still growing |
| (0.5, 0.5, 100) | 1.16 | about 620, still growing |
| (0.2, 0.9, 100), (0.5, 0.5, 300), (0, 0.6, 100) | below 0.02 | not known yet |

So in Ahrazzle's case (0.5, 0.5, 100) phase 2 is not 10⁻³⁰ away but closer to 10⁻²⁷⁰.

**What I now expect:**

- **(0.9, 0.1, 100)** gets through, and T1 to T7 and L hold.
- **The others** probably stay unresolved. After phase 2 the interior has to shrink again by the same hundreds of powers of e before phase 2.5, while spikes get ever narrower. If so, I report how far phase 2 is and stop there.

### 2026-12-30T13:46Z, before T1 to T7 or L have been seen in (0.9, 0.1, 100)

The runs above did not count: my solver could not take over the slices, and its constraint error at the pole was of order 1. **While finding out why, I looked at slices of (0.9, 0.1, 100) up to phase 2 + 10⁻⁸.** I have seen where phase 2 is (T = 2.015 at the pole, 2.002 at the equator) and the values there. I have not seen anything after the solver takes over.

Causes, and what changes:

- **A cone at the pole.** ν at the pole must follow from the condition that the pole is smooth. It was off by 10⁻³, and that spoils the curvature of a thin tube. Two sources:
  - *The starting slice* obeys the constraints only to about 10⁻⁵, and the tube amplifies this. **ν is now computed from the constraints on the starting slice.** This is possible only if one condition holds at T = y. I meet it with one factor on dλ/dt, which is 1 − 5·10⁻⁷ here. ν changes by 9·10⁻⁶. After the start the constraints are not imposed.
  - *Time steps and points* were too coarse. The points near the pole now follow the solution, too, and the steps are shorter. The cone is now below 10⁻⁶.
- **Tolerances** of the two runs: 10⁻⁷ and 10⁻⁸ instead of 10⁻⁶ and 10⁻⁷.
- **Points of my solver.** Lengths on the slice at phase 2 differ by e⁴⁸ between pole and equator. The smoothing width of its points is therefore smaller (0.014 on slices in the bridge, 0.02 after it, instead of 0.035), and slices in the bridge get 800 and 1120 points. After it there are 400 and 560, as registered.
- **The limits do not change.**

### 2026-12-30T14:35Z, after the first two complete runs of (0.9, 0.1, 100)

**Both runs get through phase 2 and reach phase 2.9, but the case does not count.** The largest |Ric₃| differs between them by 28%; the limit is 5%.

| (0.9, 0.1, 100) | 800 and 400 points | 1120 and 560 points |
|---|---|---|
| T1 to T7 | all inside the limits | all inside the limits |
| Largest \|Ric₃\|/E_c, part of T5 | 1.27·10⁻⁸ | 1.77·10⁻⁸ |
| **L** (0.6404) | **1.03, fails** | **0.89, fails** |
| Largest constraint error in the bridge; from 2.4 to 2.6 | 2%; 6·10⁻⁶ | 1%; 4·10⁻⁶ |

**The cause was found in the known case.** With 400 points after the hand-over, |Ric₃| at phase 2.1 is 1.28·10⁻⁵ in (0.9, 0.1, 30). With 800 points it is 1.20·10⁻⁵, the value of the direct run. Smaller time steps make it worse, so the error comes from each move of the points. It is about 7·10⁻⁷, as large as |Ric₃| itself in (0.9, 0.1, 100).

**What changes:** the solver gets **1120 and 1600 points after the hand-over** instead of 400 and 560, in both cases. Everything else and all limits stay. This choice was made knowing that L failed.

### 2026-12-30T17:45Z, after the second pair of runs: my explanation above was wrong

**More points did not help.** With 1120 and 1600 points after the hand-over:

| | (0.9, 0.1, 30) | (0.9, 0.1, 100) |
|---|---|---|
| T1 to T7 | all inside the limits, in both runs | all inside the limits, in both runs |
| Largest \|Ric₃\|/E_c, part of T5 | 4.06·10⁻⁷ and 4.16·10⁻⁷ | 2.51·10⁻⁸ and 2.02·10⁻⁸ (20% apart) |
| **L** (0.6404, limit 2%) | 0.642 and **0.622, fails in the finer run** | **0.818 and 0.785, fails** |

So (0.9, 0.1, 100) still does not count, and "the error comes from each move of the points" does not explain it.

**What I have found since, in trial runs:**

1. **An error in the bridge, mine.** To keep Newton's method away from round-off, I held each slice flat for x < 10⁻⁶ (t = constant there). At a smooth pole the rates along the slice and round the axis fulfil sₙ + 2s_φ = 0. With the flat piece they miss this by up to 0.3% in (0.9, 0.1, 30), and by **up to 80% in (0.9, 0.1, 100)**. My solver then repairs the pole at its innermost points and leaves a bump in the rates there. The slices are now stored as their value at the pole plus the rest, which keeps the digits, and the flat piece is gone. The miss is below 2·10⁻⁶ up to phase 2 + 10⁻¹⁰.
2. **The solver took over too early, with too fine a spacing.** The smoothing width of 0.02 that I had chosen makes the points follow noise at the pole. With the solver's own default (0.035) and a hand-over at phase 2 + 10⁻⁸, thirteen variants of (0.9, 0.1, 30) with 400 to 1120 points give L between 0.636 and 0.642. The bridge now counts T from π in its last part, because π − T gets as small as 10⁻⁹ there.
3. **In (0.9, 0.1, 100) this is not enough yet.** Up to phase 2.01 all variants agree on |Ric₃| to 0.2%. After that, gradients of λ, of the twist and of the magnetic potential *along* the slice grow. They ought to be almost zero by then. What grows is therefore the error of the slice at the hand-over, and it is still too large by about a factor of 10. L comes out anywhere between 0.67 and 25.

**The numbers of the earlier bridge runs in this file were computed with the error in point 1.** Phase 2 itself and T1 to T7 barely change. |Ric₃| and L after the hand-over do.

**Next:** trial runs of (0.9, 0.1, 100) with a more accurate wave map (tolerances 10⁻⁸ and 10⁻⁹, or closer points). Before any run that is meant to count, its settings are entered here. The limits do not change. If the slices cannot be made accurate enough, (0.9, 0.1, 100) stays in the table as "gets across, T1 to T7 inside the limits, |Ric₃| and L not resolved".

### 2026-12-30T18:23Z, settings of the counting runs, and a blind test first

**Correction to the entry above:** the miss of the pole condition is below 2·10⁻⁶ up to phase 2 + 10⁻¹¹, not 10⁻¹⁰. At 10⁻¹⁰ it is 4·10⁻⁶, at 10⁻⁹ 10⁻⁵. Of the thirteen variants of (0.9, 0.1, 30), ten take over at 10⁻⁸ and three at 10⁻¹⁰.

**What I have seen in trial runs of (0.9, 0.1, 100).** The solver now takes over with its **points at rest** and **without its correction at the pole**. Both put short waves into the innermost points. L (expected 0.6404) for 400 to 1120 points after the hand-over:

| Slices | hand-over at 2 + 10⁻¹⁰ | at 2 + 10⁻⁹ | at 2 + 10⁻⁸ |
|---|---|---|---|
| tolerance 10⁻⁷, 800 points | 7.11 | **0.6409 to 0.6411** | 1.6 to 12 |
| tolerance 10⁻⁸, 1120 points | 1.073 to 1.076 | **0.6405** | 1.4 to 3.7 |

- At 10⁻⁹ the largest |Ric₃| at phase 2.5 is 3.083 to 3.087·10⁻⁷ in all seven variants.
- An earlier hand-over leaves too much to my solver. In a later one the slices themselves lose digits, because π − T gets too small. Both errors shrink by factors of about 3 to 8 when the tolerance goes down by 10.
- **I chose 10⁻⁹ after seeing this table.** So these runs do not count.

**Blind test.** Two more sets of slices exist that I have not evaluated: tolerance 10⁻⁹ with 800 points, and tolerance 10⁻⁷ with points closer by a factor of 1.6. If the explanation is right, then, with 800 points after the hand-over:

- **B1.** From 2 + 10⁻⁹ both sets give |Ric₃| = 3.085·10⁻⁷ within 1% at phase 2.5, and L = 0.6404 within 1%.
- **B2.** From 2 + 10⁻¹⁰ the set with tolerance 10⁻⁹ is closer to these values than both rows of the table.
- **B3.** From 2 + 10⁻⁸ I expect no improvement from the tolerance, because round-off limits it. L then fails.

**Counting runs,** started only after this entry is public, both cases:

| | run 1 | run 2 |
|---|---|---|
| Points before the bridge, and for slices in it | 800 | 1120 |
| Tolerance of the wave map | 10⁻⁸ | 10⁻⁹ |
| Points after the hand-over, at rest | 800 | 1120 |

- **Hand-over at phase 2 + 10⁻⁹** in both cases, smoothing width 0.035, no correction at the pole after it.
- **Limits unchanged:** the two runs agree to 5%, constraint errors below 5%, T1 to T7 as registered, L within 2% of 0.6404.
- **If they disagree or L fails,** the case does not count, and I do not change the settings again. It is then reported as unresolved.

### 2026-12-30T19:39Z, outcome of the blind test and of the counting runs

**Blind test: all three predictions hold.** 800 points after the hand-over:

| Slices | from 2 + 10⁻⁹: \|Ric₃\| at 2.5, L | from 2 + 10⁻¹⁰: L | from 2 + 10⁻⁸: L |
|---|---|---|---|
| predicted | 3.085·10⁻⁷ and 0.6404, each within 1% (B1) | with tolerance 10⁻⁹ closer than 7.1 and 1.07 (B2) | fails (B3) |
| tolerance 10⁻⁹, 800 points | 3.084·10⁻⁷, 0.6405 | **0.6413** | 3.0 |
| tolerance 10⁻⁷, points closer by 1.6 | 3.093·10⁻⁷, 0.6424 | 2.1 | 11.4 |

**Counting runs, with exactly the settings above:**

| | (0.9, 0.1, 30) | (0.9, 0.1, 100) |
|---|---|---|
| T1 to T7, both runs | all pass | all pass |
| L, both runs (0.6404) | 0.6411 and 0.6406, pass | 0.6405 and 0.6405, pass |
| Largest \|Ric₃\|/E_c, part of T5 | 4.064·10⁻⁷ and 4.051·10⁻⁷ | 4.8938·10⁻⁹ and 4.8944·10⁻⁹ |
| Largest light/E_c, part of T5 | 1.4677·10⁻⁷ and 1.4678·10⁻⁷ | **3.0·10⁻⁹ and 6.6·10⁻¹⁰** |
| All other numbers agree to | 0.07% | 0.004% |
| Largest constraint error in the bridge; from 2.4 to 2.6 | 0.1%; 4·10⁻⁶ | 1%; 4·10⁻⁶ |
| **Counts** | **yes** | **no** |

**(0.9, 0.1, 100) does not count.** The two runs must agree to 5% on every number used, and the largest light differs by a factor of 4.6. Both values are nine powers of ten below the limit of T5. In the coarser run the light rises after phase 2.2, while in the finer one it falls by a factor of 0.41 from 2.1 to 2.5, just as in (0.9, 0.1, 30). So I take the coarser run to be wrong there. That is an explanation, not a pass: I had written that I would not change the settings again, and I do not.
