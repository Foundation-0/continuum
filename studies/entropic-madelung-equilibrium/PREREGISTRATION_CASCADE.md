# Registration: how the interior leaves the quiet stretch

**Registered 2026-12-30T20:28Z,** before any velocity was looked at in the test cases. Working draft, not peer reviewed. The reflection rules are known from the study of singularities (Belinski, Khalatnikov and Lifshitz; "Gowdy" models). No novelty is claimed for them.

## What I have already seen

I wanted to carry (Q, a, E_c) = (0.9, 0.1, 30) over phase 3 with the same bridge as over phase 2. **It does not work, and the reason is interesting.** This part is exploratory.

Coordinates as in `verify_bridge.py`: the wave time T is almost 0 after a bounce and grows. λ is the logarithm of the length of a circle round the axis. The **velocity** is v = T ∂λ/∂T. As long as T is much smaller than the distance x to the pole, each place develops on its own, and v stays constant until a "wall" reverses it.

Velocities one after the other, from the slice at 3 − 10⁻³ on, with the T at that place:

| x | v at T | v at T | v at T | v at T | v at T | v at T |
|---|---|---|---|---|---|---|
| π/2 | −1.150 at 4·10⁻¹² | 3.150 at 10⁻⁹ | −2.150 at 10⁻⁸ | 4.150 at 3·10⁻⁷ | −3.148 at 10⁻⁶ | 5.112 at 6·10⁻⁶ |
| 0.3 | −1.011 at 10⁻¹⁰ | 3.011 at 10⁻⁸ | −2.011 at 2·10⁻⁷ | 4.011 at 3·10⁻⁶ | −3.009 at 10⁻⁵ | |
| 0.03 | −1.000 at 2·10⁻⁸ | 3.000 at 4·10⁻⁷ | −1.999 at 4·10⁻⁶ | 3.994 at 10⁻⁵ | | |

A start at 3 − 10⁻⁴ and grids three times coarser give the same values to 0.02. Later than about T = 2·10⁻⁵ the runs differ away from the pole.

**The rule behind it:**

- v < ½ goes to 2 − v. This is a curvature wall.
- v > ½ goes to 1 − v. This only swaps two axes.

With u = (|2v − 1| − 1)/2 this means: **u grows by 1 at each curvature wall.** It is the known rule u → u − 1 for the way into a singularity, read backwards. The pole starts at v = −1, so u = 1.

**What it does to the bridge:** the velocities keep growing, neighbouring places get out of step, and ever shorter waves appear. No grid of mine can follow that until T is of order 1.

## Prediction

The rule does not contain charge, spin or the strength of the wall. So it should hold wherever T starts small enough, before phase 2 as well as before phase 3, and without charge, too.

**Test cases:** (0.2, 0.9, 1) and (0, 0.9, 1) from 3 − 10⁻³ on; (0.5, 0.5, 30), (0.2, 0.9, 30) and (0, 0.6, 30) from 2 − 10⁻³ on. (0, …) has no charge.

**Places:** x = 0.03, 0.1, 0.3, 1 and π/2. **A value counts** if |dv/d ln T| < 0.15 there and T < 0.01 x. Each stretch of such values gives one number, the one where v changes most slowly. Spacing 2·10⁻⁴, 16 points per factor e at the pole, starting slice from 400 points.

- **G1.** In each pair of numbers in a row at one place, the second is 2 − v if the first is below ½ and 1 − v if it is above, within 0.05. It holds if at least 90% of all pairs obey it.
- **G2.** No pair follows v → −v instead (an electric wall or a twist wall), within 0.05.
- **G3.** In the cases without charge the share of pairs that obey the rule is as large as in those with charge, within 10 percentage points.

**A case with fewer than three pairs says nothing** and is reported as such. If fewer than two cases have three pairs, the test is undecided.
