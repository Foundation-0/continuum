# The quiet stretch with charge and spin (working draft)

**Status:** work in progress, 2026-12-30. Not peer reviewed. No novelty is claimed. Registered beforehand in [PREREGISTRATION_QUIET_STRETCH_SPIN.md](PREREGISTRATION_QUIET_STRETCH_SPIN.md). Trial runs of all nine cases came before the counting runs, which therefore confirm rather than test. Labels as in [CLOCK_WALL.md](CLOCK_WALL.md); COMPUTED means [`verify_quiet_stretch_spin.py`](verify_quiet_stretch_spin.py). Units G = c = 1 and black-hole mass M = 1.

## Result

**With charge and spin the curvature stays low between phases 1.9 and 2, as far as the runs count.** None of the four measures of curvature exceeds 9.1% of E_c there. This is the same picture as without total spin ([QUIET_STRETCH.md](QUIET_STRETCH.md)): the interior becomes huge, almost flat and very uneven, and in the cases followed far enough the twist takes over.

**The evidence is thinner than I had hoped.** Only one of the nine cases reaches phase 2, and two do not count at all.

| Registered part | My prediction | Outcome |
|---|---|---|
| **A.** No curvature exceeds E_c | true for all nine | **True** for the seven cases that count, each as far as it counts. **Undecided** for (0.9, 0.1, 100) and (0.5, 0.5, 300) (COMPUTED) |
| **B.** None exceeds its earlier maximum in the same run | true for all nine | **True** and **undecided** for the same cases (COMPUTED) |
| **C.** The twist's share exceeds ½ | false for (0.9, 0.1), true for the other seven | **True** for (0.9, 0.1, 30), (0.5, 0.5, 30), (0.5, 0.5, 100) and (0, 0.6, 30). **My prediction was wrong for the first.** For (0.2, 0.9, 30), (0.2, 0.9, 100) and (0, 0.6, 100) it has not happened where they stop counting (COMPUTED) |
| **D.** At least three cases reach phase 2 | true | **False.** Only (0.9, 0.1, 30) does (COMPUTED). **My prediction was wrong** |
| **E.** The interior stays tame for its size | true for (0.9, 0.1), false for some other case | **False** for (0.9, 0.1, 30), where the number is 3.6·10¹³ instead of below 100 (COMPUTED). **My prediction was wrong** |

Cases are written (Q, a, E_c). The table keeps the outcome by the rule I registered.

**Added later on 2026-12-30: an independent solver by Ahrazzle settles most of what was open here** ([#106](https://github.com/Foundation-0/continuum/pull/106), `kerr_newman_phase2_polar`, commit `184ea79`). It follows all nine cases to 2 − 10⁻⁴ or further, and where both codes work they agree (section 4). Up to 2 − 10⁻⁴ no case is undecided any more: A and B hold in all nine. By the end of their runs the twist has exceeded ½ in all nine as well, so my prediction for part C was wrong for both (0.9, 0.1) cases and right for the other seven.

**What this does not show.**

- For (0, 0.6, 100) the parts A and B say nothing new, because its runs already differ at phase 1.99.
- With much spin and little or no charge the very end of the stretch stays open. My code loses accuracy there (section 5), and Ahrazzle's runs stop at 2 − 10⁻⁴ to 2 − 10⁻⁵·⁵. That is a limit of the code. It is no sign of a singularity, and no proof against one.
- It is a calculation for nine cases, not a proof. The third bounce is checked for one of them in [THIRD_BOUNCE_CHECK.md](THIRD_BOUNCE_CHECK.md).

## 1. Method

Equations, slices and start are those of [CHARGE_AND_SPIN.md](CHARGE_AND_SPIN.md). One thing is new and was declared before the counting runs.

**The twist is carried by a potential.** The total spin J is what remains of large contributions that cancel, and in the old variables it drifted by factors of more than 10⁵. With A = A_φ/sin²θ, momentum density μ, twisting shear S and electric momentum P_z, let

d/dc [ −J(3c − c³) + q²Z ] = q (μS + 2P_z A), c = cosθ, q = sin²θ.

Then Z obeys an equation whose right-hand side is regular, and J is a constant of the code instead of a result. At phase 0.3 both forms give the same rates to 10⁻⁶ (COMPUTED).

**Runs.** 400, 560 and 800 points, 560 points with smaller steps and another rule for the points, and 560 points in the old variables. (0.2, 0.9, 100) also has 1120 points.

**The registered rule.** The runs are compared at phases 2 − 10⁻ᵏ and at the end. A phase counts if there and at all earlier ones the two finest grids agree to 5%, and so do the two runs on 560 points. A curvature below E_c/10⁶ counts as E_c/10⁶.

## 2. What the registered rule gives

Values on the slice at the last phase that counts, finest grid (COMPUTED). "Largest" is the largest of the four curvatures since phase 1.9, always σ² just after it.

| Q | a | E_c | Counts until | σ² | \|Ric₃\| | Light | Magnetic | Largest / E_c | Largest twist share |
|---|---|---|---|---|---|---|---|---|---|
| 0.9 | 0.1 | 30 | **2** | 2.7·10⁻⁷ | 1.0·10⁻⁵ | 4.4·10⁻⁶ | 3.7·10⁻⁶ | 0.088 | 0.78 |
| 0.9 | 0.1 | 100 | does not count | | | | | | |
| 0.5 | 0.5 | 30 | 2 − 10⁻¹³ | 0.0081 | 0.016 | 0.0019 | 0.024 | 0.089 | 0.94 |
| 0.5 | 0.5 | 100 | 2 − 10⁻¹² | 7.0·10⁻⁵ | 1.2·10⁻⁴ | 2.4·10⁻⁶ | 1.7·10⁻⁴ | 0.085 | 0.98 |
| 0.5 | 0.5 | 300 | does not count | | | | | | |
| 0.2 | 0.9 | 30 | 2 − 10⁻² | 0.030 | 0.029 | 0.0082 | 0.024 | 0.087 | 0.003 |
| 0.2 | 0.9 | 100 | 2 − 10⁻⁴ | 9.9·10⁻⁶ | 9.9·10⁻⁶ | 1.7·10⁻⁶ | 8.4·10⁻⁶ | 0.078 | 0.35 |
| 0 | 0.6 | 30 | 2 − 10⁻³ | 3.7·10⁻⁴ | 8.2·10⁻⁴ | 0 | 7.0·10⁻⁴ | 0.091 | 0.65 |
| 0 | 0.6 | 100 | 1.9 only | 9.6 | 5.4 | 0 | 4.7 | – | – |

**The two cases that do not count** fail at phase 1.9 already. |Ric₃| is tiny there, about 4·10⁻⁵ E_c, and the runs on 560 points get it wrong.

**Compared with the values since phase 1** only, as in QUIET_STRETCH.md, |Ric₃| goes above its earlier maximum in three of the seven cases that count: by 3% for (0.5, 0.5, 30), 47% for (0.5, 0.5, 100) and 6% for (0.2, 0.9, 100). It stays below 3% of E_c there.

**A weakness of the rule.** It treats all curvatures below E_c/10⁶ as equal. Without that clause only one entry changes: (0.2, 0.9, 100) would stop at 2 − 10⁻³. In (0.9, 0.1, 30) the runs agree to 0.02% all the way, small values included.

## 3. What the runs show beyond the rule

This section was not registered. I looked at it after seeing the results.

**In three cases a single small value stops the count, and the runs agree again later.** Most likely such a disagreement is a local error on that slice, because the later evolution would inherit a real one.

| Case | Value that differs | Agreement again, small values included, at | Values there: \|Ric₃\| | Twist share |
|---|---|---|---|---|
| (0.9, 0.1, 100) | \|Ric₃\| at 1.9 | 2 − 10⁻¹⁵ | 1.8·10⁻⁶ | 0.94 |
| (0.5, 0.5, 300) | \|Ric₃\| at 1.9, light at 2 − 10⁻⁵ | 2 − 10⁻¹³ | 4.2·10⁻⁶ | 0.99 |
| (0.2, 0.9, 30) | light at 2 − 10⁻³ and 2 − 10⁻⁴ | 2 − 10⁻¹⁵ | 5.7·10⁻⁶ | 0.996 |

- For the first two I ran 1120 points up to phase 1.95. At phase 1.9 |Ric₃| agrees with the run on 800 points to four digits: 0.003474 and 0.01199.
- Up to the phases in this table A and B hold in these three cases as well, and the twist takes over (COMPUTED). The constraint error by then is 5%, 20% and 6%.

**The end is slow.** From one power of ten to the next |Ric₃| changes by 1 to 7% at the last phases of the cases with (0.9, 0.1) and (0.5, 0.5). In (0.2, 0.9, 30) it still grows by 28% per power of ten at 2 − 10⁻¹⁵, 5·10⁶ times below E_c. In (0.9, 0.1, 30), the only run with a complete end, it settles.

**That interior gets very old and very large.** At phase 2, 4·10¹⁵ units of proper time have passed at the equator and 4·10⁵ at the poles. The cross-section is 4π · 3·10¹⁸.

**For the user's test** (spin and charge should tell the same story): in this stretch they do, as far as the runs go. The shear decays, a twist wave takes over, and what differs is how strong it is. In my runs this rests on weak evidence for the cases dominated by spin. Ahrazzle's solver supports it there up to 2 − 10⁻⁴.

## 4. An independent solver

Ahrazzle's code works with waves instead of differences, a different set of fields, other points and other time steps. It shares nothing with mine. I compared its stored results with my finest runs at every phase that both have, 2 − 10⁻ᵏ with k = 1 to 7 (COMPUTED, not part of the script).

| Quantity | Agreement |
|---|---|
| Cross-section | 10⁻⁵ or better in five cases, 1% or better in all |
| σ², \|Ric₃\|, light, twist share | 0.7% or better, with the exceptions below and where the twist share is under 10⁻⁵ (1.4%) |
| \|Ric₃\| at phase 1.9 in the two cases that do not count | 0.003474 and 0.01198, as on my 800 and 1120 points |

**Two places where my numbers are wrong.**

- **(0, 0.6, 100) at 2 − 10⁻³:** my |Ric₃| and twist share are 38% too low. My constraint error is 20% there and theirs 10⁻⁵. The registered rule had already excluded this phase.
- **(0.2, 0.9, 100) at 2 − 10⁻⁴:** the largest light energy is 1.87·10⁻⁶, not 1.70·10⁻⁶. It sits in a spike too thin for my grids. **All my grids agreed with each other and missed it**, so agreement between grids was no proof here. The value is 1.6·10⁵ times below the earlier maximum, so A and B are not affected.

**How the twist takes over.** Ahrazzle finds that its share grows like d^(−10/3) after the second bounce, with d = 2 − phase, because the pole settles to the exponents (2/3, 2/3, −1/3). I get the same power by hand, and my runs show it: between d = 0.05 and 0.01 the slope is 3.35 for (0.9, 0.1, 30).

**How the size grows.** Ahrazzle explains the large number in part E: the middle of the slice is stretched in one direction like 1/d while its curvature stays tiny. This growth does end. In (0.9, 0.1, 30), which my code follows to phase 2, the cross-section levels off at d ≈ 10⁻¹⁷.

## 5. Checks

- **An outside check.** Once the wall is off, the largest value C of a certain wave in α√η must not change. The code does not use this. On the finest grid C stays the same to 2·10⁻⁴ in every case, as far as it counts.
- **The old variables**, where J is free to drift, agree with the new ones to 5% until 2 − 10⁻⁸ or later in eight cases, and until 2 − 10⁻¹¹ or later in six of them. For (0, 0.6, 100) they agree only until 1.99.
- **Constraints** are not used to correct the evolution. Up to the phases that count their error is at most 2% on the finest grid, except 8% for (0, 0.6, 30). **Further on it reaches 40%** in the worst case. The thin layer next to the pole gets too few points after the second bounce. I tried seven other settings before the counting runs, and none removed it.
- **Charge** stays constant to 0.02% as far as the cases count. Later it drifts, in (0.2, 0.9, 100) by more than its own size.
- **Planted errors.** 32 errors were planted in the script one at a time: in the new variable, the start, the registered rule, the checks and the shared solver. 31 were caught at first. A shift of the phase by 0.1% got through. The script now also checks σ² = E at phase 1.9 where light and space curvature are tiny, and catches that error too.

## 6. Not covered

The third bounce, deformations that vary along z or have no axis, radiation and quantum effects.

**What would refute it:** an independent calculation in which one of the four curvatures exceeds E_c between phases 1.9 and 2 in one of these cases.

## Reproduction

```bash
python3 -I -B -W error verify_quiet_stretch_spin.py         # nine cases on 320 and 400 points, as far as these are good; 2 minutes on 4 cores
python3 -I -B -W error verify_quiet_stretch_spin.py full    # the registered runs, about 2 hours on 4 cores
```

Needs NumPy and SymPy.
