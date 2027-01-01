# The third and fourth bounce: an independent check (working draft)

**Status:** work in progress, 2026-12-30. Not peer reviewed. No novelty is claimed. The seven statements T1 to T7, their limits and the three cases are Ahrazzle's ([`THIRD_BOUNCE_PREREGISTRATION.md`](https://github.com/Foundation-0/continuum/blob/4fd5a2e3/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/THIRD_BOUNCE_PREREGISTRATION.md) in #106). My checks were registered in [PREREGISTRATION_THIRD_BOUNCE_CHECK.md](PREREGISTRATION_THIRD_BOUNCE_CHECK.md) and [PREREGISTRATION_BRIDGE.md](PREREGISTRATION_BRIDGE.md). COMPUTED means [`verify_third_bounce.py`](verify_third_bounce.py) for sections 1, 2 and 5, [`verify_bridge.py`](verify_bridge.py) for section 3 and [`verify_fourth_bounce.py`](verify_fourth_bounce.py) for section 4. Units G = c = 1 and black-hole mass M = 1. Cases are written (Q, a, E_c).

## Result

**(0.9, 0.1, 30) goes through a third bounce, and all seven predictions hold.** Two ways through phase 2 give this: directly, and over a bridge that uses other coordinates (section 3).

**(0.9, 0.1, 100) gets through as well, with all seven inside the limits in both runs. By the registered rule it still does not count.** The two runs differ in one number, the largest light. It is of order 10⁻⁹ in units of E_c, where the limit is 1. The coarser run probably has it wrong: it also loses 20% of the charge at that point (section 3).

**The fourth bounce of three milder cases agrees with Ahrazzle's numbers** to 0.2% or better (section 4).

Case (0.9, 0.1, 30), direct way:

| | Prediction | Passes if | My value (COMPUTED) |
|---|---|---|---|
| **T1** | Largest σ²/E_c from phase 2.4 to 2.6 is 1 | 0.99 to 1.01 | 1.00000 |
| **T2** | Rates at the pole at 2.5, over √E_c: 0.40825, 0.40825, −0.81650 | each within 0.01 | 0.40825, 0.40825, −0.81650 |
| **T3** | Lengths at the pole grow from 2.4 to 2.6 by 1.23735, 1.23735, 0.65315 | each within 1% | 1.23735, 1.23734, 0.65315 |
| **T4** | Largest twist share at 2.5 is small | below 0.01 | 1.2·10⁻⁸ |
| **T5** | σ², \|Ric₃\| and light stay below E_c from 2 to 2.9 | below 1.01 E_c | 1.0000, 4.0·10⁻⁷, 1.5·10⁻⁷ (in E_c) |
| **T6** | Smallest cross-section from 2 to 2.9 exceeds the one at 1.9 | larger | 2.2·10¹² against 4.5·10⁴ |
| **T7** | The closed solution holds away from the pole | within 0.02 on 95% of the cross-section | on 100%, largest difference 8·10⁻⁶ |

**Ahrazzle's other two cases are unresolved.** (0.5, 0.5, 100) stops shortly before phase 2 on 800 and 1120 points. (0.2, 0.9, 100) stops at 2 − 10⁻¹¹ at best. [Ahrazzle found out why](https://github.com/Foundation-0/continuum/pull/106): on these slices phase 2 is tens of decades further away than any run can get. Section 3 puts numbers on that.

**What this does not show.** Both cases that get through have much charge and little spin. This says nothing yet about whether spin and charge behave alike at the third bounce. With a weak wall and high spin the statements T4 and T7 fail (section 4).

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

## 3. A bridge across phase 2

**The problem.** On slices of constant K phase 2 lies many decades away, and each decade costs as much as the last.

**The way across** (`verify_bridge.py`). Close to phase 2 the wall is off, up to a relative (πd)² at distance d. What is left is general relativity with light. There α√η = C sin T sin y is an exact wave, so T and y can serve as coordinates. The lengths of space and time drop out of the equations, and all the decades become an ordinary stretch of T from 0 to π. The slices of constant K are cut out afterwards and put back into the solver. It measures them with its old formulas, including both constraints, which the bridge does not impose.

**Result (COMPUTED),** two runs each. T1 to T4, T6 and T7 are as in the table at the top, except T4 and T6 for E_c = 100: 4.7·10⁻¹⁰, and 2.4·10¹⁶ against 4.4·10⁵.

| | (0.9, 0.1, 30) | (0.9, 0.1, 100) |
|---|---|---|
| T1 to T7, both runs | pass | pass |
| **L**, both runs (0.6404, limit 2%) | 0.6411 and 0.6406 | 0.6405 and 0.6405 |
| Largest \|Ric₃\|/E_c | 4.06·10⁻⁷ and 4.05·10⁻⁷ | 4.894·10⁻⁹ in both |
| Largest light/E_c | 1.468·10⁻⁷ in both | **3.0·10⁻⁹ and 6.6·10⁻¹⁰** |
| All other numbers agree to | 0.07% | 0.004% |
| Largest constraint error in the bridge | 0.1% | 1% |
| Largest error of the total charge before the hand-over | 10⁻⁵ and 6·10⁻⁷ | 6% and 0.4% |
| The same from the hand-over on | 10⁻⁵ and 9·10⁻⁷ | **20%** and 0.1% |
| **Counts** (the runs agree to 5%, errors below 5%) | **yes** | **no, because of the light** |

**The charge shows where the light goes wrong.** Nothing in the bridge imposes the charge. I looked at it only after the runs. In the coarser run of (0.9, 0.1, 100) it is off by 20% once the solver takes over, in the finer one by 0.1%. So 6.6·10⁻¹⁰ is probably the right value for the light. That would need another run to confirm.

**The spin cannot be checked this way.** Near phase 2 the twist at different places adds up to millions of times J (E_c = 30), or hundreds of millions (E_c = 100), and almost cancels. In trial runs the total then misses J by about 3 J (E_c = 30) or 10⁴ to 8·10⁴ J (E_c = 100). Relative to the parts that is 10⁻⁶ and 10⁻⁴. The solver has J built in after the hand-over.

L is Ahrazzle's law for the curvature after phase 2: |Ric₃| falls like cos^(4/3)(π(phase − 2)/2). The table's number is its ratio between phase 2.5 and 2.1.

**At phase 2 itself,** finer run:

| | (0.9, 0.1, 30) | (0.9, 0.1, 100) |
|---|---|---|
| T at the pole and at the equator | 2.1563, 2.1438 | 2.0142, 2.0009 |
| Cross-section/4π | 3.446·10¹⁸ | 1.64·10³¹ |
| Largest σ² | 2.695·10⁻⁷ | 1.32·10⁻⁷ |
| Largest \|Ric₃\| | 1.03·10⁻⁵ | 3.1·10⁻⁷ |
| Largest light | 4.40·10⁻⁶ | 6.6·10⁻⁸ |
| Largest twist share | 0.661 | 0.887 |

**How far away phase 2 is.** K near phase 2 is of the order e^(−ν), with ν the logarithm of the length scale. So the largest ν tells the distance on slices of constant K. These are one run each and estimates of the order only. The rows marked * are not part of the script.

| Case | Largest ν | Phase 2 is about this far |
|---|---|---|
| (0.9, 0.1, 30) | 37 | 10⁻¹⁶ |
| (0.9, 0.1, 100) | 66 | 10⁻²⁹ |
| (0.5, 0.5, 30) | 502 | 10⁻²¹⁸ |
| (0.5, 0.5, 100) | 621 | 10⁻²⁷⁰ |
| (0.2, 0.9, 30)* | at least 269 | 10⁻¹¹⁷ |
| (0, 0.6, 30)* | at least 509 | 10⁻²²¹ |
| (0.5, 0.5, 300)* | at least 863 | 10⁻³⁷⁵ |

**Four attempts were needed.** All of them are in [PREREGISTRATION_BRIDGE.md](PREREGISTRATION_BRIDGE.md):

1. The first runs of eight cases broke off long before phase 2.
2. (0.9, 0.1, 100) then reached 2.9, but L failed (1.03 and 0.89) and |Ric₃| differed by 28% between the runs.
3. With more points after the bridge L failed again (0.82 and 0.79). My explanation had been wrong. The cause was **an error of mine in the bridge**: slices were held flat close to the pole, and the solver then had to repair the pole. Besides, the solver took over too early, and moving points and its correction at the pole added noise.
4. With this changed, I chose the hand-over at 2 + 10⁻⁹ after seeing trial runs. So I tested the explanation on slices that had not been evaluated yet, with predictions entered beforehand. **All three held.** The runs in the table above followed.

## 4. Ahrazzle's milder cases: third and fourth bounce

With a weaker wall phase 2 and phase 3 are close enough for the direct way. Ahrazzle ran such cases as controls and gave the numbers of the fourth bounce as targets to be hit to 1%. F1 is the largest σ²/E_c at phase 3.5. F2 are the rates at the pole over √E_c. F3 is the cross-section at 3.5 over that at 2.5. F4 is the largest twist share. F5 and F6 are the largest |Ric₃| and light over E_c.

| | A1: (0.9, 0.1, 1) | C03: (0.2, 0.9, 0.3) | D03: (0, 0.9, 0.3) |
|---|---|---|---|
| F1 | 1.00003 (1.00003) | 1.00183 (1.00183) | 1.00239 (1.00239) |
| F2 | 0.40826, 0.40826, −0.81651 (the same) | 0.40846, 0.40846, −0.81692 (the same) | 0.40844, 0.40844, −0.81688 (the same) |
| F3 | 131976 (131978) | 2408.01 (2408.01) | 1258.68 (1258.68) |
| F4 | 1.7394·10⁻⁷ (1.7393·10⁻⁷) | 0.032857 (0.032858) | 0.028123 (0.028129) |
| F5 | 3.270·10⁻⁵ (3.275·10⁻⁵) | 0.21477 (0.21477) | 0.17728 (0.17728) |
| F6 | 1.6299·10⁻⁴ (1.6299·10⁻⁴) | 0.06366 (0.06372) | 0 (0) |

My values (COMPUTED, 400 points), Ahrazzle's in brackets.

**The third bounce of five controls also agrees.** On 400 points all numbers are within 1% of Ahrazzle's. T4 in D1 is the furthest off, by 0.8%, and by 0.1% on 800 points. The share of the cross-section in T7 differs by up to 0.004. The same statements pass and fail in both codes:

| Case | Passes | Fails |
|---|---|---|
| A1 | all | – |
| C1 (0.2, 0.9, 1), D1 (0, 0.9, 1) | T1, T2, T3, T5, T6 | T4, T7 |
| C03, D03 | T6 | T1 to T5, T7 |

**So weak walls with high spin break the predictions at the third bounce, but at the fourth the pole follows the closed solution again.** Its twist share is still 3% there.

**Ahrazzle's five prediction rows** ([replication package in #106](https://github.com/Foundation-0/continuum/tree/9a87dc4/studies/equilibrium-resolution-obstructions/kerr_newman_fourth_bounce_replication)). Four pass here too, one stays open. I knew Ahrazzle's values when I ran them.

| Row | Case | Number | Band | My two runs | Ahrazzle's | Verdict |
|---|---|---|---|---|---|---|
| 1 | (0.2, 0.9, 0.31) | F4 | 0.015 to 0.060 | 0.03970, 0.03970 | 0.03971, 0.03971 | **pass** |
| 2 | (0, 0.9, 0.31) | F5 | 0.080 to 0.400 | 0.19366, 0.19368 | 0.19367, 0.19367 | **pass** |
| 3 | (0.9, 0.1, 100) | L | 0.6276 to 0.6532 | 0.6405, 0.6405 | – | **unresolved:** one run has the charge wrong (section 3) |
| 4 | (0.2, 0.9, 0.31) | T7, share | 0.08 to 0.50 | 0.1755, 0.1769 | 0.1769, 0.1765 | **pass** |
| 5 | (0.9, 0.1, 30) | \|Ric₃\| at 2.6 over 2.4 | 0.630 to 0.678 | 0.6531, 0.6534 | 0.6532, 0.6532 | **pass** |

Rows 1, 2 and 4 come from `verify_fourth_bounce.py rows` (448 and 608 points), row 5 from the direct runs on 560 and 800 points. Ahrazzle also asks for a spin error below 0.005. My solver has the spin built in, so I cannot measure that error independently.

## 5. Checks

- **Growth of lengths** is added up along the normals of the slices. At the pole and at the equator it agrees with the metric itself to 10⁻¹⁰.
- **What the normals carry** was tested in the first contraction, where the slice is uneven. Two rules for moving the points give the same values to 4·10⁻⁴.
- **An outside check.** The largest value C of a certain wave in α√η must not change while the wall is off. The code does not use this. It stays the same to 10⁻⁴ through phase 2.
- **Without arguments** the script runs 240 and 280 points in about six minutes. All numbers of T1 to T7 agree there with the finest run to 1% or better.
- **Planted errors.** 38 errors were planted in the script one at a time. Five got through at first: the slice is so even at the third bounce that T7 hardly depends on what the normals carry. Two checks were added, and all 38 are caught now.

**The bridge:**

- **Against the direct run:** the script compares three slices, T1 to T7 and L with it, on few points (about ten minutes). The slices agree to 0.7%, |Ric₃| to 1% and L to 0.6%.
- **The equations:** the implicit part is tested against differences of the equations themselves, the coefficients of the time stepping against their order conditions, and the rule for counting on invented runs.
- **The total charge** must stay the same, which nothing imposes. The script asks for 0.1%.
- **Planted errors:** 63 errors were planted one at a time, and 60 were caught. The other three make no difference: a spin wrong by 3% at the hand-over (J is far below the parts that add up to it, see section 3), slices 1% closer to phase 2, and twice the correction for equal shear at the pole, which itself is at most 10⁻⁵. In `verify_fourth_bounce.py` all eleven planted errors were caught.

## 6. Not covered

- Other cases with a strong wall, and anything after phase 2.9 there. The fourth bounce is covered only for three weak walls. For (0.9, 0.1, 30) the same bridge does not get across phase 3. [CASCADE.md](CASCADE.md) shows why.
- Slices without symmetry round the axis.
- A proof. These are calculations for single cases.
