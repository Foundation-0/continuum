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

## 2026-12-30T21:45Z: the first test is undecided, and a second one

**Outcome of the first test: undecided.** No test case gave a single pair.

- **The three cases before phase 2** start with T of about 0.2 near the pole. Only single values counted there: 3.009 and 4.042 with charge, 4.241 and −0.598 without.
- **The two cases before phase 3** start in the middle of the reversals. In (0.2, 0.9, 1) T already runs from 0.03 at the pole to 10⁻⁵, with velocities up to 17. My code got stuck on that slice and on the one of (0, 0.9, 1).

I had chosen the cases badly. **For the second test I looked at T on nine other starting slices, and at nothing about velocities.** T at x = 0.03 and at the equator, 3 − 10⁻³, 400 points:

| Case | T at x = 0.03 | T at the equator | Used |
|---|---|---|---|
| (0.9, 0.1, 10) | 2·10⁻⁴ | 7·10⁻⁸ | yes |
| (0.9, 0.05, 30) | 10⁻⁷ | 8·10⁻¹¹ | yes |
| (0.8, 0.1, 30) | 2·10⁻⁶ | 7·10⁻¹¹ | yes |
| (0.95, 0.1, 30) | 7·10⁻¹⁰ | 6·10⁻¹³ | yes |
| (0.9, 0.1, 3) | 0.03 | 0.009 | no, T too large |
| (0, 0.3, 3), (0, 0.1, 10), (0, 0.5, 1) | 0.5 to 1 | 0.6 to 1.2 | no, T too large |
| (0, 0.3, 10) | 0.03 | 10⁻³ | no, constraint error 100% |

**So G3 cannot be tested here:** none of my cases without charge starts with a tiny T. That is a difference between charge and spin in itself, and it was not predicted.

**Second test:** the four cases marked "yes". Places as before. New: **a value counts only if a second run with twice the spacing gives it, too, to 0.02.** This separates the rule from the limits of my grids. A run ends after 40 minutes at the latest.

- **G1** and **G2** as before, 90% and 0.05.
- **G4.** The first value v₀ fixes the whole chain at that place: v₀, 2 − v₀, v₀ − 1, 3 − v₀, v₀ − 2, 4 − v₀ and so on. It holds if at least 90% of all values lie within 0.05 of it.
- **The test is undecided** if fewer than three cases have three pairs.

## 2026-12-30T22:03Z: outcome of the second test

- **G1 holds.** All 67 pairs in the four cases obey the rule.
- **G2 holds.** No pair goes from v to −v.
- **G4 holds.** 86 of 87 values lie on the chain that the first value fixes.
- **G3 stays untested.**
- 14 of 101 values did not count, because the grid with twice the spacing does not give them. Some of these break the rule.

Details are in [CASCADE.md](CASCADE.md).

**Correction of wording:** λ is the logarithm of the length along z, not "of a circle round the axis" as I wrote above. The numbers and the predictions are not affected. With the right meaning the pole's v = −1 gives the exponents −⅓, ⅔, ⅔, as it should.
