# After a bounce: the velocities reverse and grow (working draft)

**Status:** work in progress, 2026-12-30. Not peer reviewed. The rules below are known from the study of singularities (Belinski, Khalatnikov and Lifshitz, and the "Gowdy" models). No novelty is claimed for them. I have not compared this with the literature in detail. The test was registered first in [PREREGISTRATION_CASCADE.md](PREREGISTRATION_CASCADE.md).

## Result

**1. With much charge, the quiet stretch before phase 3 does not last until phase 3.** The interior begins to change in steps before that. Each step follows a simple rule.

**2. In four cases chosen beforehand the rule holds without exception (COMPUTED):** 67 of 67 pairs of values obey it.

**3. So my bridge does not cross phase 3 of (0.9, 0.1, 30), and Ahrazzle's predictions F1 to F6 for that case stay untested.** The steps come at different times at neighbouring places, and shorter and shorter waves appear. My grids lose them long before phase 3.

**4. The charge prepares the chain but does not drive it.** Without charge T is not tiny enough at the start for a chain in any case I tried. But if I remove the light from a charged starting slice, the chain appears all the same and obeys the same rule (section 4).

## 1. What is measured

The slices are α²dz² + η(dφ + ω dz)² + …, so α is the length along z and √η the length round the axis. In the wave time T of `verify_bridge.py` their product is W = C sin T sin y. T is almost 0 after a bounce and then grows.

**The velocity** at a place is v = T ∂(ln α)/∂T. While T is much smaller than the distance x to the pole, neighbouring places do not feel each other. If v stays constant, then α ~ T^v and √η ~ T^(1−v). That is a "Kasner" solution, an empty space that stretches along some directions and shrinks along others.

Its three exponents in proper time are v, 1 − v and v² − v, each divided by 1 − v + v². Right after a bounce the pole has v = −1, so the exponents are −⅓, ⅔, ⅔. These are the ones Ahrazzle found there.

## 2. The rule

Two terms in the equations grow with T and end such a stretch. I write τ = ln T.

- **Curvature wall.** It acts like a potential ~ e^(4(τ − ln α)). It reverses the velocity 1 − v of τ − ln α, so **v → 2 − v**. It grows for v < 1.
- **Swap of axes.** It acts like a potential ~ e^(2(2 ln α − τ)). It reverses the velocity 2v − 1, so **v → 1 − v**. It grows for v > ½. The space stays the same, only the two axes change places.

So v < ½ goes to 2 − v, and v > ½ to 1 − v. *This is a sketch, not a proof:*

- Between ½ and 1 both terms grow, and which one comes first depends on their sizes.
- A third term, ~ α⁴, grows for v > 0 and would send v to −v. Compared with the swap it is smaller by a factor of order T², so it comes too late while T is tiny.
- Light acts like walls, too, with the same reversals v → 2 − v and v → −v. It is not needed here (section 4).

**In terms of u:** put v = −u if v is negative, and v = 1 + u if v is above 1. Then the chain is −u, 1 + (u + 1), −(u + 1), 1 + (u + 2) and so on. **At each curvature wall u grows by 1.** On the way into a singularity it falls by 1 each time. Here the rule runs backwards, because this space expands away from T = 0.

## 3. The test

Start at phase 3 − 10⁻³. A value counts if v changes by less than 0.15 per unit of ln T, if T < 0.01 x, and if a second grid with twice the spacing gives it, too, to 0.02. Example (0.8, 0.1, 30), finer grid, with T in brackets:

| x | | | | | |
|---|---|---|---|---|---|
| 0.03 | −0.992 (2·10⁻⁶) | 2.999 (2·10⁻⁵) | −1.994 (8·10⁻⁵) | 3.998 (3·10⁻⁴) | |
| 0.1 | −0.992 (2·10⁻⁷) | 3.002 (2·10⁻⁶) | −2.002 (2·10⁻⁵) | 4.002 (10⁻⁴) | −2.996 (4·10⁻⁴) |
| 0.3 | −1.015 (2·10⁻⁸) | 3.023 (4·10⁻⁷) | −2.023 (4·10⁻⁶) | 4.023 (4·10⁻⁵) | |
| 1 | −1.244 (3·10⁻¹⁰) | 3.244 (3·10⁻⁸) | −2.244 (3·10⁻⁷) | 4.242 (5·10⁻⁶) | −3.215 (10⁻⁵) |
| π/2 | −1.398 (7·10⁻¹¹) | 3.398 (10⁻⁸) | −2.398 (8·10⁻⁸) | 4.396 (10⁻⁶) | −3.392 (4·10⁻⁶) |

| Case | Pairs | Obey the rule (within 0.05) | v → −v | Values | On the chain fixed by the first value |
|---|---|---|---|---|---|
| (0.9, 0.1, 10) | 12 | 12 | 0 | 16 | 16 |
| (0.9, 0.05, 30) | 17 | 17 | 0 | 22 | 22 |
| (0.8, 0.1, 30) | 18 | 18 | 0 | 23 | 23 |
| (0.95, 0.1, 30) | 20 | 20 | 0 | 26 | 25 |
| **All** | **67** | **67** | **0** | **87** | **86** |

| Prediction | Holds if | Outcome |
|---|---|---|
| **G1** The rule | 90% of all pairs | **holds**, 100% |
| **G2** No v → −v | none | **holds** |
| **G3** The same without charge | shares within 10 points | **not tested** |
| **G4** The first value fixes the chain | 90% of all values | **holds**, 99% |

**What does not count:** 14 of the 101 values on the finer grids are missing on the coarser ones, nearly all of them late ones. Some of them break the rule. There my grids, not the rule, are the limit. So the rule is confirmed only for the first few steps, at most five at one place.

**A first test was undecided.** I had picked five cases in which T is too large at the start or in which the chain is already far along. The second test used other cases, chosen by T alone.

## 4. Charge and spin differ here

T at the equator at phase 3 − 10⁻³ (COMPUTED, 400 points, one run each):

| With much charge | T | Without charge | T |
|---|---|---|---|
| (0.9, 0.1, 10) | 7·10⁻⁸ | (0, 0.1, 10) | 0.6 |
| (0.9, 0.05, 30) | 8·10⁻¹¹ | (0, 0.3, 3) | 0.7 |
| (0.8, 0.1, 30) | 7·10⁻¹¹ | (0, 0.5, 1) | 1.2 |
| (0.95, 0.1, 30) | 6·10⁻¹³ | | |

**With charge the interior has a long quiet stretch, without it the twist is large there already** (its share is at most 2·10⁻⁷, against 0.96 or more). The strengths of the wall are not matched, so this is an observation, not a test. It was not predicted.

**Without light the rule is the same (exploratory, not registered).** I removed all light from two of the starting slices, solved the constraints again and repeated the runs:

| Starting slice | Pairs | Obey the rule | v → −v |
|---|---|---|---|
| (0.9, 0.1, 10) without light | 9 | 9 | 0 |
| (0.8, 0.1, 30) without light | 17 | 17 | 0 |

At x = 0.03 and 0.1 the first four values and their times are the same as with light, to 0.002 in v. At the equator the later steps come at other times. **So the steps come from curvature and twist alone.** In this sense charge and spin do not differ: the charge only decides how tiny T is when the chain starts. These slices are made by hand and do not come from a black hole without charge.

## 5. What follows for the fourth bounce

- **Phase 3 lies behind the chain.** There the slice has K = 0, so its volume stops changing for a moment. In a Kasner stretch the volume always changes in the same direction. The direct run shows the first reversal at the equator, too, from about 3 − 10⁻⁶ on, but with errors of 20% and more.
- **Curvature is still small when the chain begins.** Between 3 − 10⁻³ and 3 − 10⁻⁴ of (0.9, 0.1, 30) the largest |Ric₃| stays below 10⁻⁷ E_c, on 400 and 800 points. Closer to phase 3 the errors of the direct run grow beyond 2%, so I cannot say more.
- **The quiet picture should not be carried over phase 3 in these cases.** Ahrazzle's F-predictions for strong walls assume that the interior is even emptier at the fourth bounce. If the chain goes on, the slices carry many short waves by then. Whether they matter at the bounce is open.
- **With weak walls the fourth bounce can be computed directly** ([THIRD_BOUNCE_CHECK.md](THIRD_BOUNCE_CHECK.md) section 4). It is quiet only in A1, the case with much charge. In C03 and D03, with much spin, the pole follows the closed solution, but |Ric₃| is still about 0.2 E_c and the twist share about 3%. (An earlier version called all three "quiet or nearly so". That was too strong.)
- **The chain is finite.** T starts above 0 and grows, and the steps end at the latest when T is no longer small compared with x. How many there are, and whether a finer or adaptive grid could follow them, is open.

## 6. Checks and limits

- `verify_cascade.py` repeats (0.9, 0.1, 10) in a few minutes, and all four cases with `full` in about 25 minutes on four cores. With another numpy version the pairs are the same, but one late value in (0.95, 0.1, 30) no longer counts, the one off the chain.
- **The starting slice is tested independently.** The length scale ν computed from two constraints agrees with the one from the old solver, to 10⁻³ in (0.9, 0.1, 10).
- **Two starts** for (0.9, 0.1, 30), at 3 − 10⁻³ and 3 − 10⁻⁴, give the same first values to 0.02 (exploratory).
- **Planted errors:** 15 errors were planted in the script one at a time. Three got through at first because checks were missing, and were caught once those were added. Four make no difference: two that change the light by 10%, and two that change the starting slice by about 10⁻⁵.
- Not covered: black holes without charge, what happens once T is no longer tiny, and phase 3 itself.
