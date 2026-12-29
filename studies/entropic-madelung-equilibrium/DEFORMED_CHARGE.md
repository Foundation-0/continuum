# Does the charged interior survive a deformation? (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. No novelty is claimed. Registered beforehand in [PREREGISTRATION_DEFORMED_CHARGE.md](PREREGISTRATION_DEFORMED_CHARGE.md), with its settings fixed after exploratory runs. Labels as in [CLOCK_WALL.md](CLOCK_WALL.md); COMPUTED means [`verify_deformed_charge.py`](verify_deformed_charge.py). Units G = c = 1 and black-hole mass M = 1.

## Result

**Yes, through two bounces, in all nine cases tried.** The linear equations gave cause for doubt: the longest twist waves in the charged interior keep growing (CLOCK_WALL.md, section 5). Here the full equations are solved with a twist that starts at up to a tenth of the shear. The twist does grow large, and it does deform the interior strongly. But the curvature stays at the scale the wall sets, and the next bounce undoes most of the deformation.

| Registered part | My prediction | Outcome |
|---|---|---|
| **A.** The smallest cross-section obeys Theorem 10 | true | **True** in all nine cases (COMPUTED) |
| **B.** The curvature stays bounded through one bounce | true for all nine | **True** for all nine (COMPUTED). It stays below 7 times that of the undisturbed interior; the registered limit was 100 |
| **C.** The same through two bounces | false for some case with ε = 0.1 | **True** for all nine (COMPUTED). **My prediction was wrong** |
| **D.** The twist levels off below half of the shear energy | false | **False**, as predicted. By phase 1.9 it has reached 0.70, 0.81 and 0.86 in three cases (COMPUTED) |

**What this does not show.** The very large linear growth, 2.4·10⁵ for (0.9, 30), comes later than these runs end (section 4). It is a calculation for one family of deformations, not a proof. After the second bounce the waves become too sharp for these grids in eight of the nine cases. A better method follows them much further: [QUIET_STRETCH.md](QUIET_STRETCH.md). And a bounded curvature on each slice does not remove the limits already known for this interior: without radiation it is still incomplete in the sense of Theorem 8.

## 1. Setup

The interior is the same along z and round the axis. On each slice

    h = α²dz² + η(dφ + ω dz)² + g dX²,

and α, η, ω, g depend on the clock and on the polar angle. The light field has the components A_z and A_φ. The clock φ is used as time; phase means φw/π. The volume is smallest at phases ½ and 1½. At phases 1 and 2 it is largest and the wall is off (E = 0).

The start is the exact charged interior at phase 0 plus the twist μσ^z_φ ∝ sin²θ cosθ, with μ the volume per unit of cosθ. The size of the twist is proportional to √(ε/(1−ε)). ε is its largest share of the shear before the constraint is solved again.

## 2. Numbers

Largest values over all angles (COMPUTED): first up to phase 1, then ("later") between phases 1 and 1.9. ε = 0 is the undisturbed interior. "Area" is the smallest cross-section divided by the floor of Theorem 10. "Light" is its energy E² + B². "Magnetic" is the size of the magnetic part of the Weyl curvature. That part was not registered; I added it because the registered three do not cover it. "Twist" is the largest share of the twist in σ² + 2(E² + B²).

| Q | E_c | ε | Area | σ² | \|Ric₃\| | Light | Magnetic | σ² later | \|Ric₃\| later | Light later | Magnetic later | Twist |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.9 | 30 | 0 | 1.8938 | 27.9 | 3.71 | 5.57 | 0 | 30 | 0.01 | <0.01 | 0 | 0 |
| 0.9 | 30 | 10⁻⁴ | 1.8938 | 27.9 | 3.71 | 5.57 | 0.289 | 30 | 0.0222 | <0.01 | 0.0432 | 0.41 |
| 0.9 | 30 | 10⁻² | 1.8957 | 28 | 3.85 | 5.65 | 2.82 | 30.2 | 0.211 | 0.0237 | 0.503 | 0.86 |
| 0.9 | 30 | 0.1 | 1.9133 | 28.3 | 5.64 | 6.63 | 7.2 | 30.6 | 0.797 | 0.222 | 0.96 | 0.81 |
| 0.5 | 100 | 0 | 1.0002 | 23.9 | 23 | 66.2 | 0 | 100 | 0.657 | 0.054 | 0 | 0 |
| 0.5 | 100 | 10⁻⁴ | 1.0004 | 24 | 23.1 | 66.2 | 1.32 | 100 | 0.731 | 0.0603 | 0.692 | 0.042 |
| 0.5 | 100 | 10⁻² | 1.0129 | 24.5 | 25.6 | 65.7 | 12.9 | 102 | 3.74 | 0.762 | 9.93 | 0.45 |
| 0.5 | 100 | 0.1 | 1.1326 | 30.4 | 37.6 | 60.2 | 34.4 | 118 | 27.5 | 10.7 | 11.4 | 0.13 |
| 0.2 | 300 | 0 | 1.5507 | 267 | 68.4 | 93.6 | 0 | 310 | 22.5 | 10.1 | 0 | 0 |
| 0.2 | 300 | 10⁻⁴ | 1.5545 | 267 | 70.5 | 93.6 | 34.3 | 312 | 24.6 | 11.2 | 12.7 | 0.025 |
| 0.2 | 300 | 10⁻² | 1.8477 | 266 | 183 | 99.2 | 227 | 392 | 175 | 82.7 | 140 | 0.34 |
| 0.2 | 300 | 0.1 | 3.1211 | 263 | 467 | 120 | 325 | 580 | 456 | 165 | 68.1 | 0.70 |

After phase 1, |Ric₃|, the light energy and the magnetic part stay below their first peaks, with one exception: the light energy in the last row. σ² comes back at each bounce, as it does without a twist. All of it stays at the scale set by E_c.

The largest |Ric₃| for (0.9, 30) with ε = 0.1 is quoted from 112 to 160 points. The two finer grids give 5.70 and 5.83, because rounding on the first slice grows with the number of points.

**Agreement.** The two finest grids agree to 2.3% for that value and to 0.5% or better for all others. The two step sizes agree to 0.1%. The registered limit was 5%.

## 3. What happens

**Between the bounces the twist takes over.** The wall is off there, so ordinary gravity acts. For (Q, E_c) = (0.9, 30):

| ε | Proper time at phase 1: equator | pole | Uneven length at phase 1 | at phase 1½ | Twist at phase 1 | at phase 1½ |
|---|---|---|---|---|---|---|
| 0 | 11.3 | 11.3 | 1 | 1 | 0 | 0 |
| 10⁻⁴ | 14.6 | 12.4 | 1.26 | 1.00 | 0.39 | 0.00007 |
| 10⁻² | 81.6 | 15.0 | 10.4 | 1.00 | 0.83 | 0.0008 |
| 0.1 | 360 | 16.2 | 43.9 | 1.30 | 0.67 | 0.0018 |

"Uneven length" is the largest α divided by the smallest: how much more the tube is stretched along z at the equator than at the poles. The slice turns into a long spindle. In three cases looked at, half of the twist sits in the last 2 to 3% of the way from the equator to the pole, wrapped round a tube of electric and magnetic field along z.

**The next bounce irons this out.** At its middle the uneven length is at most 2.2 and the twist at most 0.03 in all nine cases, whatever happened before (COMPUTED). The constraint suggests why (HAND). In the middle of a bounce K = 0 and E = E_c, so at every point

    σ² + 2(E² + B²) = E_c + R₃.

E_c is the same everywhere. Unless the slice itself is sharply curved, the shear must reach about E_c at every angle at once. This also says when the argument fails: if R₃ became much larger than E_c somewhere. The largest case of this kind is (0.2, 300) with ε = 0.1. There σ² reaches 1.9 E_c at the poles, inside such a tube.

So the growth found in the linear equations is real, but it builds up in the quiet stretches, and the second bounce undoes most of what the first stretch built up. I have no proof that this must be so.

## 4. How far each case can be followed

The linear growth of the longest twist wave for (0.9, 30) shows where the full runs matter (COMPUTED, not part of the script; counted as in CLOCK_WALL.md, section 5):

| Phase | 1 | 1.1 | 1.5 | 1.9 | 1.99 | 1.999 | 1.9995 | 1.99995 |
|---|---|---|---|---|---|---|---|---|
| Linear growth | 175 | 4.9 | 18 | 120 | 1.2·10³ | 1.2·10⁴ | 2.4·10⁴ | 2.3·10⁵ |

The registered runs stop at phase 1.9. They cover the first peak and its undoing, but not the second and much larger rise. Further runs show how far each case can be followed:

A phase counts as reached if two runs with different grids agree to 5% and their constraint error is below 2%. These runs used one step size and are not part of the script.

| (Q, E_c) | ε = 10⁻⁴ | ε = 10⁻² | ε = 0.1 |
|---|---|---|---|
| (0.9, 30) | 1.9995 | 1.998 | 1.995 |
| (0.5, 100) | 1.9999 | 1.999 | 1.997 |
| (0.2, 300) | **2** (the end) | 1.9985 | 1.98 |

This is closer to the end in phase than in time. In the one complete case, the last 0.0005 of phase takes 181 of the 209 units of proper time at the equator. The curvature is small there: |Ric₃| ≤ 0.15 since phase 1.999. In the case (0.2, 300) with ε = 10⁻², σ² near the poles was rising again, from 0.24 to 0.80, when resolution was lost. **A better method now covers this stretch: [QUIET_STRETCH.md](QUIET_STRETCH.md).** The curvature does not run away there, as far as each case can be followed. The third bounce is open.

## 5. Checks

- **Linear growth.** With ε = 10⁻⁹ the code follows a separate solution of the linear equations through both bounces to 10⁻⁵. The registered limit was 2%. For (0.9, 30) the growth is 175.137 at phase 1 and −119.93 at phase 1.9. Ahrazzle found 175.137 and −119.931 with older code from this folder.
- **Constraints.** They are not used to correct the evolution. In the registered runs their error stays below 0.3% for eight cases. For (0.9, 30) with ε = 0.1 it reaches 6% on the finest grid. That comes from rounding on the first slices, where points lie very close together. On the coarsest of the three grids it is below 1%, with the same results.
- **False alarms.** On coarse grids the strongest cases seemed to collapse at the poles near phase 1. With more points there this is gone. Whenever a run lost resolution, both the curvature and the constraint errors shot up. I never saw a smooth wrong answer.
- **Magnetic part.** The formula was checked against the general curl with Christoffel symbols.
- **Planted errors.** 22 errors were planted in the script one at a time, in the evolution, the starting slice, the checks and the comparison. It caught all of them.

## 6. Not covered

Deformations that vary along z or have no axis, a different profile in θ, more than two bounces, other matter, and quantum effects.

## Prior work

From searches on 2026-12-29, read through summaries only. I found no simulation of this kind for a theory with limited curvature, but the search was short.

- Garfinkle, [gr-qc/9906019](https://arxiv.org/abs/gr-qc/9906019): the same symmetry (Gowdy spacetimes on S²×S¹) in ordinary gravity, solved numerically towards the singularity. The poles are named as the main difficulty there too.
- Andréasson, Rendall and Weaver, [gr-qc/0211063](https://arxiv.org/abs/gr-qc/0211063): with two such symmetries and matter made of collisionless particles, slices of constant K cover the whole spacetime. A result of this type for the clock wall would show that the evolution never breaks down, which is the open question of section 4.
- Quintin and Yoshida, [1911.06040](https://arxiv.org/abs/1911.06040), and [2503.01992](https://arxiv.org/abs/2503.01992): small disturbances through a bounce in the same type of theory, for universes.

## Reproduction

```bash
python3 -I -B -W error verify_deformed_charge.py         # one grid per case, about half a minute
python3 -I -B -W error verify_deformed_charge.py full    # the registered grids and steps, about ten minutes on 4 cores
```

Needs NumPy and SymPy.
