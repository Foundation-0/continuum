# The third bounce: an independent check (working draft)

**Status:** work in progress, 2026-12-30. Not peer reviewed. No novelty is claimed. The seven statements T1 to T7, their limits and the three cases are Ahrazzle's ([`THIRD_BOUNCE_PREREGISTRATION.md`](https://github.com/Foundation-0/continuum/blob/4fd5a2e3/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/THIRD_BOUNCE_PREREGISTRATION.md) in #106). My check was registered in [PREREGISTRATION_THIRD_BOUNCE_CHECK.md](PREREGISTRATION_THIRD_BOUNCE_CHECK.md). COMPUTED means [`verify_third_bounce.py`](verify_third_bounce.py). Units G = c = 1 and black-hole mass M = 1. Cases are written (Q, a, E_c).

## Result

**(0.9, 0.1, 30) goes through a third bounce, and all seven predictions hold.** This is the second attempt. In the first, all seven numbers were inside the limits too, but the case did not count (section 2).

| | Prediction | Passes if | My value (COMPUTED) |
|---|---|---|---|
| **T1** | Largest σ²/E_c from phase 2.4 to 2.6 is 1 | 0.99 to 1.01 | 1.00000 |
| **T2** | Rates at the pole at 2.5, over √E_c: 0.40825, 0.40825, −0.81650 | each within 0.01 | 0.40825, 0.40825, −0.81650 |
| **T3** | Lengths at the pole grow from 2.4 to 2.6 by 1.23735, 1.23735, 0.65315 | each within 1% | 1.23735, 1.23734, 0.65315 |
| **T4** | Largest twist share at 2.5 is small | below 0.01 | 1.2·10⁻⁸ |
| **T5** | σ², \|Ric₃\| and light stay below E_c from 2 to 2.9 | below 1.01 E_c | 1.0000, 4.0·10⁻⁷, 1.5·10⁻⁷ (in E_c) |
| **T6** | Smallest cross-section from 2 to 2.9 exceeds the one at 1.9 | larger | 2.2·10¹² against 4.5·10⁴ |
| **T7** | The closed solution holds away from the pole | within 0.02 on 95% of the cross-section | on 100%, largest difference 8·10⁻⁶ |

**The other two cases are unresolved.** (0.5, 0.5, 100) stops shortly before phase 2 on 800 and 1120 points. (0.2, 0.9, 100) stops at 2 − 10⁻¹¹ at best. [Ahrazzle found out why](https://github.com/Foundation-0/continuum/pull/106): on these slices phase 2 is tens of decades further away than any run can get. A way across is registered in [PREREGISTRATION_BRIDGE.md](PREREGISTRATION_BRIDGE.md).

**What this does not show.** It is one case, with much charge and little spin. It says nothing yet about whether spin and charge behave alike at the third bounce.

## 1. The three bounces compared

Case (0.9, 0.1, 30). Largest values within 0.1 of each bounce, divided by E_c, and the cross-section at the bounce divided by 4π. The first two come from separate runs on 400 and 560 points and are not part of the script.

| Bounce | Phase | σ² | \|Ric₃\| | Light | Cross-section |
|---|---|---|---|---|---|
| 1 | 0.5 | 0.94 | 0.11 | 0.13 | 0.55 |
| 2 | 1.5 | 1.0003 | below 6·10⁻⁴ | 1.1·10⁻³ | 480 |
| 3 | 2.5 | 1.0000 | 3.7·10⁻⁷ | 1.2·10⁻⁷ | 2.8·10¹¹ |

**Each bounce finds the interior larger and emptier.** Space curvature and light matter at the first bounce. At the third only the shear and the wall are left, and that is why the closed solution fits so well there. T1 to T4 and T7 test exactly this.

**On the way there** the cross-section shrinks from 4.3·10¹⁹ at phase 2 to 2.2·10¹² at 2 + 10⁻⁵ and then hardly changes until 2.1 (COMPUTED).

## 2. Two attempts

**A case counts** if the two finest grids agree to 5% on every number used and both constraint errors stay below 5% from phase 2.4 to 2.6.

| | First attempt | Second attempt |
|---|---|---|
| Grid points of the code from phase 2.001 on | keep moving | stand still |
| T1 to T7 | all inside the limits | all inside the limits |
| The two finest grids differ by | **15%**, in \|Ric₃\| | 0.04% |
| Largest constraint error, 2.4 to 2.6 | 2·10⁻⁶ | 4·10⁻⁶ |
| Counts | **no** | yes |

- **What went wrong:** my code moves its points at every step, and each move adds a small error. After phase 2.1 it is larger than |Ric₃| itself. The cause was found on 400 points, and the change was announced before the second attempt. **Ahrazzle traced it to one line:** the points move by a fixed amount per step, whatever the size of the step, so smaller steps made it worse. With the points held still they get the same T1 to T7, from a port of my code in higher precision ([#106](https://github.com/Foundation-0/continuum/pull/106), commit `f60f0f2`). That confirms the arithmetic and the grid, not the equations.
- **A reading of the rule matters.** Both constraint errors are divided by the terms of the energy constraint, as in Ahrazzle's code. All terms of the momentum constraint are close to zero near the third bounce. **Divided by its own terms, the momentum error is near 100%, and the case would not count.** I noticed this after the first run on 400 points and wrote it down before the runs that count. Ahrazzle has since confirmed this reading.

## 3. Checks

- **Growth of lengths** is added up along the normals of the slices. At the pole and at the equator it agrees with the metric itself to 10⁻¹⁰.
- **What the normals carry** was tested in the first contraction, where the slice is uneven. Two rules for moving the points give the same values to 4·10⁻⁴.
- **An outside check.** The largest value C of a certain wave in α√η must not change while the wall is off. The code does not use this. It stays the same to 10⁻⁴ through phase 2.
- **Without arguments** the script runs 240 and 280 points in about six minutes. All numbers of T1 to T7 agree there with the finest run to 1% or better.
- **Planted errors.** 38 errors were planted in the script one at a time. Five got through at first: the slice is so even at the third bounce that T7 hardly depends on what the normals carry. Two checks were added, and all 38 are caught now.

## 4. Not covered

- Cases other than these three, and anything after phase 2.9.
- Slices without symmetry round the axis.
- A proof. This is a calculation for one case.
