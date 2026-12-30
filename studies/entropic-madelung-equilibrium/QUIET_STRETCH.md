# The quiet stretch after the second bounce (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. No novelty is claimed. Registered beforehand in [PREREGISTRATION_QUIET_STRETCH.md](PREREGISTRATION_QUIET_STRETCH.md); the method was replaced before the counting runs, after many trial runs of all nine cases. Labels as in [CLOCK_WALL.md](CLOCK_WALL.md); COMPUTED means [`verify_quiet_stretch.py`](verify_quiet_stretch.py). Units G = c = 1 and black-hole mass M = 1.

## Result

**The curvature does not run away in the stretch where the linear growth is largest, as far as the nine cases can be followed.** That stretch is from phase 1.9 to 2, where the wall is almost off. At the last phase that counts, the largest |Ric₃| is 16 to 3500 times smaller than its earlier maximum. In most cases it falls first and then rises again slowly. Wherever a run gets to the end, this rise levels off.

**The interior does not stay tame, though.** The twist takes over completely, and the slices turn into extremely long, thin spindles.

| Registered part | My prediction | Outcome |
|---|---|---|
| **A.** The method reproduces the older script | true | **True** in all nine cases, to 0.4% or better (COMPUTED) |
| **B.** Nothing exceeds its earlier maximum | true for all nine | **False for one case**: for (0.5, 100) with ε = 10⁻², \|Ric₃\| goes 2.0% above it. True for the other eight, as far as they were followed (COMPUTED). **My prediction was wrong** |
| **C.** The twist's share exceeds ½ | false for some (0.2, 300) | **True** for all nine; it reaches at least 0.92 (COMPUTED). **My prediction was wrong** |
| **D.** The interior stays tame for its size | false in some case with (0.9, 30) | **False**, but shown for (0.2, 300) with ε = 10⁻². No (0.9, 30) case counts for this part, because none reaches phase 2 by the registered rule (COMPUTED) |

The exception in B is small. |Ric₃| was still rising when the comparison ended at phase 1.9. It peaks before phase 1.95. At phase 1.999 it is 140 times lower.

**What this does not show.**

- Only two of the nine cases reach phase 2 by the registered rule. In two more, time has practically stopped before the rule cuts them off (section 2). In the other five the curvature was still rising slowly at the last phase that counts, far below its earlier maximum.
- It is a calculation for one family of deformations, not a proof.
- Here the total spin is zero. For charge and spin together see [QUIET_STRETCH_SPIN.md](QUIET_STRETCH_SPIN.md).
- The third bounce is open. It starts from a much larger and more uneven interior than the second.

## 1. Method

The equations, the slices and the start are those of [DEFORMED_CHARGE.md](DEFORMED_CHARGE.md), with the wall in place throughout. What is new is how they are solved.

- **Clock.** Time is counted from phase 2, so phases like 2 − 10⁻¹⁶ are exact in the computer.
- **Points.** 8th-order differences on 400, 560 and 800 points between the equator and one pole. The shift carries the points to where they are needed, and nothing is interpolated.
- **Filter.** The shortest waves on the grid are removed at every step.
- **Poles.** Smoothness is imposed on the first few points: no cone, and equal shear in all directions across the axis. This is a correction of the evolution, though not one by the constraints.

"Reached" means that, there and at all earlier phases compared, the runs on 560 and 800 points agree to 5%, and so do two runs on 560 points with different steps and different rules for the points.

## 2. Numbers

Values on the slice at the last phase that counts, on 800 points (COMPUTED). "Size" is the largest |Ric₃| times the cross-section at fixed z, divided by 4π. It is about 1 without a twist.

| Q | E_c | ε | Reached | σ² | \|Ric₃\| | Light | Magnetic | Largest \|Ric₃\| after 1.9 / before | Largest twist share | Size |
|---|---|---|---|---|---|---|---|---|---|---|
| 0.9 | 30 | 10⁻⁴ | 2 − 10⁻¹⁶ | 3.7·10⁻⁶ | 6.2·10⁻⁶ | 1.3·10⁻⁸ | 8.8·10⁻⁶ | 0.094 | 0.996 | 9·10¹² |
| 0.9 | 30 | 10⁻² | 2 − 10⁻¹⁶ | 2.0·10⁻⁵ | 2.6·10⁻⁴ | 1.1·10⁻⁴ | 1.6·10⁻⁴ | 0.34 | 0.970 | 1·10¹⁴ |
| 0.9 | 30 | 0.1 | 2 − 10⁻¹² | 0.0066 | 0.012 | 0.0010 | 0.018 | 0.16 | 0.972 | 9·10¹¹ |
| 0.5 | 100 | 10⁻⁴ | 2 − 10⁻¹⁴ | 8.0·10⁻⁴ | 0.0013 | 4.7·10⁻⁸ | 0.0019 | 0.10 | 0.999 | 1·10⁴ |
| 0.5 | 100 | 10⁻² | 2 − 10⁻¹⁴ | 0.11 | 0.18 | 0.0018 | 0.26 | **1.02** | 0.989 | 1·10¹³ |
| 0.5 | 100 | 0.1 | 2 − 10⁻¹³ | 0.91 | 1.7 | 0.12 | 2.5 | 0.11 | 0.981 | 1·10¹³ |
| 0.2 | 300 | 10⁻⁴ | **2** | 0.086 | 0.14 | 3.6·10⁻⁴ | 0.20 | 0.070 | 0.964 | 64 |
| 0.2 | 300 | 10⁻² | **2** | 5.3 | 11 | 1.4 | 16 | 0.16 | 0.926 | 1·10⁸ |
| 0.2 | 300 | 0.1 | 2 − 10⁻¹¹ | 5.3 | 21 | 8.0 | 25 | 0.22 | 0.975 | 3·10¹¹ |

σ² stays below 0.20, the light energy below 0.58 and the magnetic part below 0.59 of their earlier maxima.

**Two more cases are complete in practice.**

- (0.5, 100) with ε = 10⁻⁴: no value above has changed by more than 0.1% since phase 2 − 10⁻¹¹. Two of its four runs go all the way to phase 2 with the same values.
- (0.9, 30) with ε = 10⁻⁴: the runs on 400, 560 and 800 points reach phase 2 and agree, with |Ric₃| = 7.61·10⁻⁶. The run with the other rule for the points breaks off at 2 − 10⁻¹⁶, so the registered rule stops there.

**The other five.** The runs end at different phases on different grids, so the breaks come from the numerics. Between the last two powers of ten that count, |Ric₃| still rises by a factor of 1.04 to 1.15 per power of ten. In (0.5, 100) with ε = 10⁻² a run on 400 points gets to phase 2; there the rise has stopped at |Ric₃| = 0.198. I expect the same in the others but have not shown it.

## 3. What happens

**Time slows down.** With the wall off, K falls to zero in proportion to the phase left, and the slices settle on a limiting one with K = 0. Phase is a poor measure of time here (COMPUTED on 400 points, not part of the script):

| Case | Proper time at phase 1.9: equator, pole | at phase 2: equator, pole | the same without a twist | Equator to pole along the slice at phase 2 | Widest circle / 2π |
|---|---|---|---|---|---|
| (0.2, 300), ε = 10⁻⁴ | 2.06, 2.05 | 209, 23 | 17 | 317 | 3.5 |
| (0.2, 300), ε = 10⁻² | 3.1, 2.1 | 1.6·10⁷, 45 | 17 | 2.0·10⁷ | 0.69 |
| (0.9, 30), ε = 10⁻⁴ | 36, 27 | 2.3·10¹⁷, 2.6·10⁵ | 1.9·10⁵ | 2.5·10¹⁷ | 710 |

So at the poles a small twist of ε = 10⁻⁴ makes this stretch only about a third longer. At the equator it makes it 12 times longer for (0.2, 300) and 10¹² times for (0.9, 30). The slice becomes a long thin spindle, almost flat near the equator. What curvature there is sits near the poles.

**Why no blow-up is plausible (HAND).** Near phase 2 the equations are those of general relativity with light, up to a share sin²(phase·π) of E. In that theory W = α√η obeys the flat wave equation in coordinates (T, y) in which light moves at speed one, so W = C sin T sin y with a constant C, and a singularity is expected only at T = 0 or π. For the same symmetry without light, on the 3-sphere, smooth evolution for all 0 < T < π is a known theorem of Chruściel (as reported in [arXiv:1510.01755](https://arxiv.org/abs/1510.01755)). In the three cases of the table the slice at phase 2 lies well inside that interval, between T = 1.96 and 2.42 (COMPUTED on 400 points, not part of the script). I found no statement of the theorem for our cross-section S² × S¹ with light, and the wall is not exactly zero before phase 2. So this is a reason to expect the result, not a proof.

## 4. Checks

- **An outside check.** The constant C is not used by the solver. On 800 points it stays the same to about 10⁻⁴ from phase 1.998 to the end, in all nine cases.
- **The older script** uses a different grid, different differences and different time steps. The two agree to 0.4% on all five quantities at the last phases it reaches.
- **Constraints.** They are not used to correct the evolution. On 800 points their error stays below 0.6% in eight cases. **In (0.5, 100) with ε = 10⁻⁴ it reaches 14%** (40% on 560 points). It sits in the first ten or so cells at the pole, which are far smaller than anything they have to resolve. A relative ripple of about 10⁻⁵ in one field is enough to cause it. It is fed by the moving points: in a test with fixed points it was 0.0015% at phase 2 − 10⁻⁴, instead of 1%. I tried several remedies and none removed it. The largest values in the table agree to 0.3% between the runs that are compared, regardless.
- **Planted errors.** 30 errors were planted in the script one at a time, in the evolution, the start, the numerics, the measurements and the comparison. It caught 29. The one that got through was a 5% error in the constraint check itself; after I tightened a limit it is caught, too. The test used three of the nine cases on the coarse grids.

## 5. Not covered

The third bounce, deformations that vary along z or have no axis, a different profile in θ, other matter, and quantum effects.

## Reproduction

```bash
python3 -I -B -W error verify_quiet_stretch.py         # nine cases on 320 and 400 points, seven of them not to the end; 3 to 4 minutes on 4 cores
python3 -I -B -W error verify_quiet_stretch.py full    # the registered runs, about an hour on 4 cores
```

Needs NumPy and SymPy.
