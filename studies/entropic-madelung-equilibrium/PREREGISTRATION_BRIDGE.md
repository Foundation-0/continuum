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
