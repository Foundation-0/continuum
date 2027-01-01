# An interior with charge and spin (working draft)

**Status:** work in progress, 2026-12-30. Not peer reviewed. No novelty is claimed. Registered beforehand in [PREREGISTRATION_CHARGE_AND_SPIN.md](PREREGISTRATION_CHARGE_AND_SPIN.md). Trial runs of all nine cases came before the counting runs, so those confirm what I had already seen. Labels as in [CLOCK_WALL.md](CLOCK_WALL.md); COMPUTED means [`verify_charge_and_spin.py`](verify_charge_and_spin.py). Units G = c = 1 and black-hole mass M = 1.

## Result

**Black holes with charge, with spin and with both behave alike inside the clock wall: all nine cases pass through two bounces with bounded curvature.** The start is the slice of largest volume inside a Kerr–Newman black hole, with its exact light field, and the full equations are solved from there. The second bounce is almost the same everywhere. Its largest σ² is E_c to within 1%, and everything else is small.

| Registered part | My prediction | Outcome |
|---|---|---|
| **A.** For small spin the code gives Ahrazzle's first-order result | true | **True** on all four grids: B/J to 2·10⁻⁵ and the constant −6J to 1.3·10⁻⁴ for a = 10⁻³. Extrapolated to zero spin, B/J at the equator agrees to 10⁻⁸ (COMPUTED) |
| **B.** Bounded curvature through one bounce | true for all nine | **True** for all nine. The largest value is 3.0 E_c; the limit was 100 E_c (COMPUTED) |
| **C.** The same through two bounces | true with charge, no view without | **True** for all nine (COMPUTED) |
| **D.** The cross-section keeps the charge limit and the spin limit | true | **True** for all nine (COMPUTED) |
| **E.** The second bounce undoes the twist | false for some case with a ≥ 0.5 | **True** for all nine. **My prediction was wrong** (COMPUTED) |

Two results were not registered:

- **The size of the bounce follows from the black hole** (section 3). For large E_c the smallest cross-section is that of the old inner horizon plus a correction of order 1/√E_c, with a coefficient I derive. No number is fitted. In the nine cases it is right to 3.2% or better.
- **One limit covers charge and spin together** (section 4). Ahrazzle proved it in [#106](https://github.com/Foundation-0/continuum/pull/106). It settles the sharper spin limit that I had left open.

**What this does not show.**

- It is a calculation for nine cases, not a proof.
- The interior is the same along z and round the axis. Without that symmetry the spin can leak away, and this has not been tested.
- These runs end at phase 1.9. The stretch from there to phase 2 is in [QUIET_STRETCH_SPIN.md](QUIET_STRETCH_SPIN.md), and the third bounce of one case in [THIRD_BOUNCE_CHECK.md](THIRD_BOUNCE_CHECK.md).
- The clock wall is an assumption. That it treats charge and spin alike is a test it could have failed, not evidence that nature does this.

## 1. Method

Equations and solver are those of [QUIET_STRETCH.md](QUIET_STRETCH.md). Four fields change their mirror symmetry when the hole has a total spin: the change of dragging and of A_φ with θ, the twisting shear and one electric component.

- **Start.** The slice of largest volume is found numerically. It obeys the constraints to 10⁻⁹ and has the right J and Q to 10⁻⁹.
- **Checks along the way.** J, Q and the constraint are not imposed.
- **Grids.** 400, 560 and 800 points from the equator to a pole, and a second run on 560 points with smaller steps and another rule for the points. For (0.2, 0.9) with E_c = 100 there is a run on 1120 points as well, because J drifted by 0.13% on 800.

| Error in the counting runs | Largest | Limit |
|---|---|---|
| Finest two grids, and the two runs on 560 points | 0.25% | 5% |
| Drift of J on the finest grid | 0.05% | 0.1% |
| Drift of Q on the finest grid | 3·10⁻⁸ | 0.1% |
| Constraint R₃ + E = σ² + 2(E² + B²), finest grid | 1.5% | reported only |

The 1.5% is for (0, 0.6) with E_c = 30, for a moment near phase 1. In the other eight cases it is below 0.5%. Curvatures below E_c/100 count as E_c/100 in the 5% rule. This matters only for |Ric₃| after phase 1 in two cases, (0.9, 0.1) with E_c = 100 and (0.5, 0.5) with E_c = 300. Those two values are upper estimates.

**A check by other means.** The two cases without charge were computed before with a different code ([ROTATING_INTERIOR.md](ROTATING_INTERIOR.md)), up to phase 1. Largest shear, smallest area and area at phase 1 agree to the digits given there.

## 2. Numbers

Finest grid (COMPUTED). "Up to 1" is the first bounce, "after 1" runs to phase 1.9. The twist share is the part of the twist in σ² + 2(E² + B²), at its largest over θ.

| Q | a | E_c | σ²/E_c up to 1 | \|Ric₃\| up to 1 | Light up to 1 | σ²/E_c after 1 | \|Ric₃\| after 1 | Light after 1 | Twist share around phase 1 | at 1½ |
|---|---|---|---|---|---|---|---|---|---|---|
| 0.9 | 0.1 | 30 | 0.94 | 3.7 | 5.2 | 1.00 | 0.01 | 0.03 | 0.002 | 5·10⁻⁷ |
| 0.9 | 0.1 | 100 | 0.98 | 4.0 | 6.1 | 1.00 | 0.01 | 0.02 | 0.001 | 8·10⁻⁹ |
| 0.5 | 0.5 | 30 | 1.11 | 27 | 12 | 1.01 | 0.68 | 0.18 | 0.21 | 5·10⁻⁴ |
| 0.5 | 0.5 | 100 | 1.08 | 37 | 18 | 1.00 | 0.11 | 0.50 | 0.41 | 2·10⁻⁵ |
| 0.5 | 0.5 | 300 | 1.05 | 45 | 23 | 1.00 | 0.06 | 1.0 | 0.70 | 2·10⁻⁶ |
| 0.2 | 0.9 | 30 | 1.22 | 8.7 | 0.22 | 1.00 | 1.7 | 0.41 | 0.69 | 1·10⁻⁵ |
| 0.2 | 0.9 | 100 | 1.08 | 9.6 | 0.24 | 1.00 | 2.6 | 0.31 | 0.89 | 1·10⁻⁶ |
| 0 | 0.6 | 30 | 2.72 | 90 | 0 | 1.00 | 5.5 | 0 | 1.00 | 0.002 |
| 0 | 0.6 | 100 | 1.90 | 143 | 0 | 1.00 | 5.4 | 0 | 1.00 | 2·10⁻⁵ |

- **The second bounce is close to a uniform one.** When the space curvature and the light are negligible, the constraint gives σ² = E, whose maximum is E_c. That is what comes out.
- **The twist does take over in the quiet stretch around phase 1**, by up to 100% of the budget. The second bounce then wipes it out, by a factor of 450 or more. I had expected spin to hold it up.
- **The twist may come back.** In [QUIET_STRETCH.md](QUIET_STRETCH.md) it took over again before phase 2. These runs stop at phase 1.9. *Added later:* it does come back in the cases that could be followed far enough ([QUIET_STRETCH_SPIN.md](QUIET_STRETCH_SPIN.md)).
- **The interior gets old and uneven in age.** For (0.2, 0.9) with E_c = 100, 7400 units of proper time have passed at the equator at phase 1.9, but only 440 at the pole.

## 3. The size of the bounce

**Statement (DERIVED to leading order, not registered; the next order is below).** For large E_c the smallest cross-section is

A_min ≈ A₋ · exp( (2/3) √(c₁/E_c) ),

where A₋ is the area of the inner horizon in general relativity and c₁ is a number fixed by Q and a. "Leading order" means that I have no bound on the error, only the test below.

**Derivation.** It balances two effects at large |K|, where the slices come close to the inner horizon.

1. *General relativity shrinks the area towards A₋.* A slice of constant K at a proper time 1/|K| from the horizon sits at r = r₋ + δ with δ = d/(2ΣK²), where d = √(1 − Q² − a²) and Σ = r₋² + a²cos²θ. Its area is A₋(1 + c₁/K²), with c₁ the average over cosθ of

   (2r₋ + d a² sin²θ/A′) · d/(2ΣA′) − a⁴ sin²θ cos²θ/(2Σ³), A′ = r₋² + a².

   The first bracket is the growth of the horizon area with r. The last term comes from the tilt of the slice.
2. *The wall makes the area grow.* The z-direction is then the only one that shrinks. With σ² ≈ E, the lapse 1/(σ² + E/2) and K² = (3/2)E(1 − E/E_c), the area grows by d ln A/dφ = (2/9)φ/E_c for small phase. That adds φ²/(9E_c), and φ = |K| to this order.
3. The sum c₁/φ² + φ²/(9E_c) is smallest at φ⁴ = 9E_c c₁, with the value (2/3)√(c₁/E_c).

**Without spin** c₁ = √(1 − Q²)/r₋³.

**Test (COMPUTED).** Smallest area/4π from the full equations on 200 points, against the formula:

| Q | a | Inner horizon | c₁ | Error at E_c = 30 | 100 | 1000 | 10⁵ | ln(A_min/A₋) / predicted at 10⁷ |
|---|---|---|---|---|---|---|---|---|
| 0.9 | 0.1 | 0.3415 | 2.152 | +0.9% | +0.2% | 0.0% | 0.0% | 1.000 |
| 0.7 | 0.3 | 0.2139 | 8.966 | +0.6% | −0.5% | −0.2% | 0.0% | 1.001 |
| 0.5 | 0.5 | 0.3358 | 6.396 | +1.1% | −0.1% | −0.1% | 0.0% | 1.001* |
| 0.2 | 0.9 | 1.1854 | 0.2325 | −0.3% | −0.3% | −0.1% | 0.0% | 1.002* |
| 0 | 0.6 | 0.4000 | 4.712 | −3.2% | −2.5% | −0.8% | 0.0% | 1.013 |
| 0 | 0.3 | 0.0921 | 218.6 | **+108%** | +26% | −0.9% | −0.5% | 1.071 |

The last column is the strict test, since it looks at the small correction alone. The two values with a star are from 400 points, because 200 were not enough there (1.0013 and 1.0033 instead of 1.0008 and 1.0018).

**The next order (DERIVED without spin, added 2026-12-30).** Ahrazzle attacked the formula with independent code ([#106](https://github.com/Foundation-0/continuum/pull/106), `amin_attack`). The leading order stands. With ε = √(c₁/E_c) they estimate the next one as ln(A_min/A₋) = (2/3)ε(1 + κε) with a constant κ ≈ 1.2. The form is right, but κ is not a constant.

- **Why.** Their estimate adds the two effects above as if they were independent. At this order the wall also changes the rate at which the area falls, so the area has to be found from its own equation.
- **Without spin** every slice is uniform and that equation is an ordinary one. Expanding it to second order gives

  κ = C(Q) + (3d − 1)/(24d) · ln(E_c/c₁), d = √(1 − Q²).

  In detail: with u = ln(A/A₋) and V = 2/R² − 2Q²/R⁴,

  du/dφ = √(2E/3) · [√(1 + V/E) − √(1 − E/E_c)] / (3E/2 + V + Q²/R⁴).

  At second order the terms in 1/E_c alone integrate to a logarithm, (2c₁/3 − Q²/(6r₋⁴)) · ln(φ²)/(3E_c), and φ² ≈ 3√(c₁E_c) at the turning point.
  The logarithm comes from the whole way in, not from the turning point alone. That is why a local balance misses it. I have C(Q) only as a number: 0.40, −0.18 and −1.15 for Q = 0.5, 0.9 and 0.99.
- **Test (COMPUTED).** Solving the ordinary equations gives the slope of κ to better than 1% for these three charges. κ itself is 1.64, 0.30 and −3.90 at E_c = 10⁷c₁. The full equations with a = 0.001 agree with the ordinary ones to 10⁻⁵.
- **With spin the next order is much larger.** κ is 19 for (0, 0.6) at E_c = 10⁷. This is not a grid error: 400 points give the same.

**The next order with spin (DERIVED by Ahrazzle, checked here).** Ahrazzle then derived κ for charge and spin together ([#106](https://github.com/Foundation-0/continuum/pull/106), `kerr_newman_kappa_spin`, commit `0dcd449`):

κ = C + S · ln(E_c/c₁), S = h/(12 d c₁), C = −1/8 + c₂/(6c₁²) + h(1 + ln 3c₁)/(6 d c₁) + I₀/(3 d c₁).

- **What goes in** are properties of the slices of constant K = −φ in general relativity: ln(area/A₋) = c₁/φ² + c₂/φ⁴, volume/4π = d/φ + h/φ³, and I₀, the finite part of ∫φ²·volume dφ/4π. Their README has closed forms for all but I₀.
- **Check of these numbers (COMPUTED, `verify_bounce_size.py`).** I solved for the slices with my own code and measured all five numbers on them, without the closed forms. S and C agree with theirs to 10⁻⁴ or better in five cases.
- **Check against the full equations.** At E_c = 10⁴c₁ my solver and theirs give the same κ to 0.001:

  | Q | a | S | C | κ at E_c = 10⁴c₁, full equations: mine | Ahrazzle | Formula |
  |---|---|---|---|---|---|---|
  | 0.5 | 0.3 | 0.0692 | 0.110 | 0.7245 | 0.7245 | 0.747 |
  | 0.5 | 0.6 | 0.0292 | 0.646 | 0.7210 | 0.7217 | 0.915 |
  | 0 | 0.3 | −0.0041 | 34.07 | 10.106 | 10.106 | 34.0 |
  | 0 | 0.6 | −0.0442 | 22.46 | 9.085 | 9.085 | 22.1 |
  | 0 | 0.9 | −0.2673 | 19.85 | 7.288 | 7.288 | 17.4 |

  Without charge the formula is still far off there. In Ahrazzle's runs the gap for (0, 0.6) closes to 21.2 against 21.6 at E_c = 10⁸c₁.
- **Why it is large.** Nearly all of C comes from c₂ there, and c₂ from the shape of the slices next to the ring of the Kerr black hole. So the cause is general relativity, not the wall.
- **I have not checked their derivation step by step,** only its numbers. They give no bound on the error either.

**Where it fails.** Close to the largest possible spin c₁ is negative and the law does not apply. Without charge this happens above a = 0.996217 (found by Ahrazzle, checked here). They find that the bounce is then slightly smaller than the inner horizon, by a fixed amount for large E_c. My solver gives the same for a = 0.999: ln(A_min/A₋) = −1.4679·10⁻⁴ at E_c = 10⁶ (theirs −1.4680·10⁻⁴), with the limit −1.50899·10⁻⁴ from the slices of general relativity (COMPUTED, not part of the script).

With little charge and little spin c₁ is large. The formula needs E_c well above c₁. Ahrazzle points out a natural mark: without spin, no slice can get down to the inner horizon unless E_c ≥ 4c₁. For (0, 0.3) with E_c = 30 it is off by a factor of two. Without charge and spin there is no inner horizon and no formula, which fits the singularity of Theorem 3 in CLOCK_WALL.md.

**What it says.** To leading order, two black holes with the same inner horizon and the same c₁ bounce at the same size, whether charge or spin is responsible. For particles, with Q² + a² > M², there is no inner horizon and this formula says nothing. Section 4 still applies to them if they have an interior of this kind, which has not been shown.

## 4. One limit for charge and spin

In ROTATING_INTERIOR.md I proved a lower limit for the area set by spin and conjectured a sharper one. **Ahrazzle has proved the sharper one**, with charge included ([#106](https://github.com/Foundation-0/continuum/pull/106), report, section 1.2). With m = A/4π, l = E_c m/2 and s = Q²/m:

**(2J/m)² ≤ (1 + l − s)(1 + l/3 + s).**

- **I checked the proof.** I followed each step by hand, and the script confirms its central identity symbolically.
- **It fills a gap in my part D.** My limit holds for the spin that sits in the geometry. Theirs holds for the full J, with the part in the light.
- **All nine cases keep it** (COMPUTED):

| Q | a | E_c | Smallest A/4π | Formula of section 3 | Limit for both | Charge alone |
|---|---|---|---|---|---|---|
| 0.9 | 0.1 | 30 | 0.4046 | 0.4082 | 0.2060 | 0.2014 |
| 0.9 | 0.1 | 100 | 0.3758 | 0.3766 | 0.1203 | 0.1177 |
| 0.5 | 0.5 | 30 | 0.4517 | 0.4568 | 0.2712 | 0.1000 |
| 0.5 | 0.5 | 100 | 0.3980 | 0.3975 | 0.1602 | 0.0614 |
| 0.5 | 0.5 | 300 | 0.3709 | 0.3701 | 0.0962 | 0.0376 |
| 0.2 | 0.9 | 30 | 1.2615 | 1.2571 | 0.3938 | 0.0281 |
| 0.2 | 0.9 | 100 | 1.2274 | 1.2241 | 0.2295 | 0.0200 |
| 0 | 0.6 | 30 | 0.5382 | 0.5210 | 0.3136 | none |
| 0 | 0.6 | 100 | 0.4742 | 0.4623 | 0.1853 | none |

The limit is a guarantee that holds on every slice. The formula says where these black holes actually turn round, which is well above it.

## 5. What it means for the study

- **The test proposed for the theory is passed inside black holes:** it says the same about charge, about spin and about both. This holds for the limit (proved), the bounce size (derived and tested) and two bounces of the full equations (computed).
- **Two independent calculations meet.** Ahrazzle's first-order equations and this code share no code and agree to eight digits.

**Next steps:** the third bounce; a proof that the curvature stays bounded; an error bound for the formula in section 3.

**What would refute it:** a slice that obeys the constraints and breaks the limit; an independent calculation in which one of the nine cases becomes singular before phase 1.9; or a bounce size that stays away from the formula as E_c grows.

## Prior work

From searches on 2026-12-29 and 30, read through abstracts and summaries only:

- Limits on area by charge and spin are KNOWN for horizons: see ROTATING_INTERIOR.md and the sources in Ahrazzle's report.
- For black holes with charge and no spin, a closed-form solution in effective loop quantum gravity replaces the inner horizon by a transition surface, for small charge ([2312.11450](https://arxiv.org/abs/2312.11450)). A rotating version exists as a metric obtained by a transformation, not by solving equations ([2408.08542](https://arxiv.org/abs/2408.08542)).
- I found no calculation of a regular interior with both charge and spin from full equations, and no formula for the size of its bounce. That is a statement about my search, not about the literature.

## Reproduction

```bash
python3 -I -B verify_charge_and_spin.py         # sympy and numpy; four of the nine cases on coarse grids, about 2 min on 4 cores
python3 -I -B verify_charge_and_spin.py full    # the registered runs; about 10 min
python3 -I -B verify_bounce_size.py              # the next order with spin, section 3; half a minute
```

To test `verify_charge_and_spin.py`, 33 errors were planted one at a time: in the start, the equations, the limits, the formula of section 3 and the checks themselves. 32 were caught at first. A 5% error in the twist part of |Ric₃| got through. The script now also compares |Ric₃| and the magnetic part with their exact values on a slice of constant r in Kerr–Newman, where they agree to 10⁻¹², and catches that error too. In `verify_bounce_size.py` 11 more were planted, and all were caught.
