# Third bounce of the charged, spinning clock-wall interior

Units G = c = M = 1. Cases are (Q, a, E_c). d means 2 − phase. Not peer reviewed.

## Outcome

| Question | Answer |
|---|---|
| **1.** Why did \|Ric₃\| differ by 15%? | The peer's grid moves a fixed distance per step, whatever the step size. That is a numerical error at the pole. With the grid frozen from 2.001, (0.9, 0.1, 30) passes T1 to T7, and 400, 560 and 800 points agree to 0.1% on every number |
| **2.** (0.5, 0.5, 100) and (0.2, 0.9, 100) | **Not solved. No run crosses phase 2, so T1 to T7 have no values there.** The cause is neither float64 nor, as far as the runs go, a singularity: phase 2 lies many more decades of d away |
| **3.** What to divide the momentum error by | The energy-constraint terms. Divided by its own terms the error stays near 100% whatever is wrong or right |
| **4.** A formula for the curvature floor | An exact lower bound and a one-input upper estimate. A formula in κ(Q, a) and E_c alone was **not** found |

**Three premises of the task did not hold up:**

- There is no narrow curvature spike in phase, so there is no width δφ ~ E_c^(−α) to derive.
- The stall at 2 − 5·10⁻¹⁸ is not float64 exhaustion.
- Refining further in double precision makes T5 worse, not better.

**The solver is not independent of the peer's.** `interior.cpp` is a port of the finite-difference code of PR 102 to C++, for 64-bit, 80-bit, 113-bit and 67-digit arithmetic. The start slices come from PR 102's own code.

At 2 − 0.01 on 400 points it matches their Python to about 10⁻⁸ in σ², |Ric₃| and area, with the same number of steps. Agreement with the peer therefore checks the arithmetic and the grid, not the equations.

## 1. The 15% in T5

### Cause

In `verify_quiet_stretch.py`, `drift()` returns a displacement per step, and `step()` turns it into a velocity by dividing by the step. Halving the step doubles the number of moves without making them smaller. Each move adds an error at the pole, so the error does not vanish as the step goes to zero.

Largest |Ric₃| after phase 2, on 400 points from the same slice at 2.001:

| Step (cfl) | Frozen | Moving, as in PR 102 | Moving, pace scaled with the step |
|---|---|---|---|
| 0.9 | 1.215·10⁻⁵ | 2.00·10⁻⁵ | 2.00·10⁻⁵ |
| 0.45 | 1.217·10⁻⁵ | 2.98·10⁻⁴ | 1.51·10⁻⁵ |
| 0.225 | 1.223·10⁻⁵ | 0.139 | 1.36·10⁻⁵ |
| 0.1125 | 1.231·10⁻⁵ | 3.84 | 1.355·10⁻⁵ |

The last column is the causal test: once the displacement shrinks with the step, the blow-up is gone.

**The size of the gap.** With R₀ = 1.215·10⁻⁵, the moving grid at cfl 0.9 gives R₀ + e(N):

| N | Largest \|Ric₃\| | e(N) |
|---|---|---|
| 400 | 1.996·10⁻⁵ | 7.8·10⁻⁶ |
| 560 | 1.654·10⁻⁵ | 4.4·10⁻⁶ |
| 800 | 1.432·10⁻⁵ | 2.2·10⁻⁶ |

So e falls only like N^(−1.7) to N^(−2), although the stencils are eighth order. The gap is [e(560) − e(800)] / [R₀ + e(800)] = **15.5%**. The peer reported 15%. The power is measured, not derived.

### There is no spike

Near a bounce the lengths follow |sin x|^(−1/3) |tan(x/2)|^(±√(2/3) k), with x = π(phase − 2). A pole in the state (0, 0, 1) has k = 1/√6 across the axis, and both transverse lengths go like cos(x/2)^(−2/3). Curvature goes like 1/length², so

```text
|Ric3|(phase) = R2 cos(x/2)^(4/3)
```

- With R₂ fitted at 2.1 this holds from phase 2.05 to 2.9 to 0.07% on 560 points and to 0.4% on 800.
- It is broad: |Ric₃| falls to half its value at phase 2.59. E_c does not enter the shape.
- The maximum is a plateau between about 2.001 and 2.05, at an angle of about 0.01 from the pole.

Of the four options in the task: (a) is right, in the form above. (b) is wrong in phase. (c) is excluded by the smooth plateau, and (d) by the frozen runs.

### Benchmark for (0.9, 0.1, 30), grid frozen from 2.001

| | Limit | 400 | 560 | 800 |
|---|---|---|---|---|
| T1 | 0.99 to 1.01 | 1.000004 | 1.000004 | 1.000004 |
| T2 | 0.40825, 0.40825, −0.81650, ± 0.01 | 0.40825, 0.40825, −0.81650 | same | same |
| T3 | 1.23735, 1.23735, 0.65315, ± 1% | 1.23735, 1.23735, 0.65315 | same | same |
| T4 | < 0.01 | 1.22·10⁻⁸ | 1.22·10⁻⁸ | 1.22·10⁻⁸ |
| T5, σ²/E_c | < 1.01 | 1.000004 | 1.000004 | 1.000004 |
| **T5, \|Ric₃\|/E_c** | < 1.01 | **4.0511·10⁻⁷** | **4.0524·10⁻⁷** | **4.0500·10⁻⁷** |
| T5, light/E_c | < 1.01 | 1.466·10⁻⁷ | 1.467·10⁻⁷ | 1.467·10⁻⁷ |
| T6, smallest after 2 (4.474·10⁴ at 1.9) | larger | 2.190·10¹² | 2.190·10¹² | 2.191·10¹² |
| T7, largest error (limit 0.02) | 95% of the area | 4.6·10⁻⁶, 100% | same | same |
| Constraint error, 2.4 to 2.6 | < 5% | 2.7·10⁻⁶ | 2.7·10⁻⁶ | 2.7·10⁻⁶ |

**Precision.**

- 80-bit runs from phase 0 agree with 64-bit to about 10⁻⁵ on 400, 560 and 800 points.
- 67-digit runs from 2.001 on 400 and 560 points agree to 0.04%. They do not see the light maximum, which lies at phase 2.
- Crossing phase 2 itself, from 2 − 10⁻²⁰ on 400 points, gives |Ric₃| = 1.02573888393·10⁻⁵ in double and in 67 digits.

**Finer grids in double get worse.** 1200 points give 4.173·10⁻⁷ (+3.0% over 800) and 1600 points give 4.400·10⁻⁷ (+8.6%). The last pair differs by 5.4% and would fail the 5% rule.

In both the maximum sits on the grid point next to the pole. The growth, about N^3.6, looks like round-off in second derivatives, but **I have not proven that**: it needs an 80-bit run on 1200 points from the start. All other numbers stay converged to 0.1%.

**Our polar solver** cannot settle this. On 192 points it gives |Ric₃| = 2.905·10⁻⁵ at 2 − 10⁻⁷ for tolerances 10⁻⁹ and 10⁻¹¹, and at 2 − 10⁻⁸ its constraint error is 27% or more. Tolerance 10⁻¹³ was not run.

## 2. The two cases at E_c = 100

### Not float64

2 − 5·10⁻¹⁸ does round to 2. But the peer's code integrates the distance to phase 2 itself (`self.phi` starts at −2π/rate and ends at 0), where 5·10⁻¹⁸ is an ordinary number. The shifted variable asked for is already in use.

Extra digits do not move the breakdown of (0.2, 0.9, 100):

| N | 64-bit ends at d | 80-bit ends at d |
|---|---|---|
| 400 | 2.3·10⁻¹² | 2.3·10⁻¹² |
| 1600 | 2.1·10⁻¹³ | 2.7·10⁻¹³ |
| 2400 | 3.2·10⁻¹³ | 1.1·10⁻¹³ |

The constraint error is already above 5% from d = 10⁻¹⁰ on. For (0.5, 0.5, 100) on 1600 points the run ends at 5·10⁻²¹, and the error is below 5% only down to 10⁻¹⁶. A 50-digit run through phase 2 was **not** done: it would hit the same wall.

### The smallest scale

At the maximum of the lapse, (σ² + E/2 + light) N ≤ 1, so N ≤ 2/E. Close to phase 2, with E = 2φ²/3, an observer normal to the slices ages by at most 3/|φ|. To reach proper time T, a run therefore has to resolve

```text
d <= 3 w/(pi T),  w = sqrt(2/(3 E_c));      measured in the stretch:  d = w/(pi T)
```

The slice stops changing at **d\* ≈ w/(π T_max)**. For (0.9, 0.1, 30), T_max = 4.05·10¹⁵ gives d\* = 1.2·10⁻¹⁷, where the runs do level off. **I have no formula for T_max in terms of κ(Q, a) and E_c.** κ describes the first bounce and does not contain it.

### How far away phase 2 is

With the wall off, W = α√η obeys a flat wave equation, so W = C sin T sin y exactly. The ratio W/C at the equator is a clock that no slicing can change. In (0.9, 0.1, 30) it reaches 1 near d = 10⁻¹⁶ and is 0.84 at phase 2, already past its maximum.

| W/C at | (0.9, 0.1, 30) | (0.5, 0.5, 100) | (0.2, 0.9, 100) |
|---|---|---|---|
| 2 − 10⁻⁴ | 0.126 | 0.0006 | 0.0026 |
| 2 − 10⁻¹¹ | 0.547 | 0.0026 | 0.0100 |

I then evolved (0.5, 0.5, 100) from 2 − 10⁻⁴ in conformal gauge (lapse equal to the length per grid step), which needs hundreds of steps instead of 10⁵:

| At the end of the good part, 1600 points | |
|---|---|
| Proper time at the equator | 7.6·10²² (d ≈ 3·10⁻²⁵ on a constant-K slice) |
| Clock W/C | 0.0158, C constant to 0.1% |
| Largest \|Ric₃\| on the way | 1.41·10⁻⁴ |
| Constraint errors | below 0.2% |

800 points agree to 1% in |Ric₃| as far as they go (5·10¹⁶). So **(0.5, 0.5, 100) stays tame about seven decades of d beyond the peer's best run, and phase 2 is still far off.** With the present growth of 11% per decade, W/C would reach 0.84 at d ~ 10⁻⁶⁰. The same estimate for (0.2, 0.9, 100) gives about 10⁻⁴⁰. These are extrapolations over 30 decades or more, good for "far", not for a number.

**What this does not show.** Bounded curvature up to there is evidence against a singularity before phase 2, not a proof. |Ric₃| depends on the slice. For (0.2, 0.9, 100) the conformal run lost accuracy early and says nothing.

**What failed.** The conformal run cannot yet return to a constant-K slice after phase 2, which T1 to T7 need. In (0.9, 0.1, 30) it gets to W/C ≈ 0.95 and then loses a layer at the pole that keeps getting thinner. My attempt to relax back to constant K diverged. Grid points tied to the proper length at the pole are the next thing to try. More points or digits on constant-K slices are not.

## 3. Normalising the momentum constraint

**Own terms give 0/0.** For terms λt and −λt with an error ε, the ratio is about ε/(2λ|t| + ε) and tends to 1 as λ → 0 at fixed ε. With ε = 10⁻¹² and λ = 10⁻¹⁴ it is 98%. Near phase 2.5 the slice is uniform and huge, and this is what happens.

**Recommended:**

```text
C = sqrt(H^2/4 + |M|^2) / S,     S = sigma^2 + K^2/3 + |R3| + E + 2 (light energy)
```

- Both constraints have dimension 1/length², so no extra length is needed. At a bounce S ≥ σ² > 0.

- (H/2, M) is a four-vector. C is the same in every frame of the slice, but a boost mixes H/2 and M. Only H²/4 − M² is Lorentz invariant, and it vanishes for null errors. **So no positive residual is independent of the slicing.**

- |M|/S alone is a weak test, because gradients on a huge slice are tiny. |M|/(σ √|Ric₃|) is stricter and still never 0/0. It is 1.3·10⁻⁴ at phase 2.5.

**Effect on T1.** From the Hamiltonian constraint, |σ²/E_c − 1| ≤ (|R₃| + 2·light + |H|)/E_c at phase 2.5. If H dominates, T1 − 1 = 4C/(1 − 2C).

**Positive control:** σ_z multiplied by 1 + ε cos 2θ at phase 2.3, (0.9, 0.1, 30):

| ε | Own terms | C at 2.5 | T1 − 1 | 4C/(1 − 2C) |
|---|---|---|---|---|
| 0 | 1.000 | 8.9·10⁻⁷ | 3.8·10⁻⁶ | 3.6·10⁻⁶ |
| 10⁻⁴ | 1.000 | 2.49·10⁻⁵ | 1.00·10⁻⁴ | 1.00·10⁻⁴ |
| 10⁻³ | 1.000 | 2.41·10⁻⁴ | 9.66·10⁻⁴ | 9.66·10⁻⁴ |
| 10⁻² | 1.000 | 2.40·10⁻³ | 9.66·10⁻³ | 9.66·10⁻³ |

This injection enters mainly through H. C stays between 5·10⁻⁸ and 4·10⁻⁶ from phase 2.1 to 2.9. The other two cases never reach 2.5; at their second bounce (1.5) the own-terms ratio is 1.00 in both, and C is 6·10⁻⁶ and 4·10⁻⁵.

## 4. The curvature floor

E_c/10⁶ in the peer's rule is a threshold for comparing grids. It is not the size of the curvature: |Ric₃|/E_c at the end of the nine stored runs lies between 3.6·10⁻¹⁰ and 2.9·10⁻⁴, below the threshold in six of nine.

**Exact lower bound.** R₃ = σ² + 2·light − E is the trace of Ric₃, so |Ric₃| ≥ (σ² + 2·light − E)/√3. It holds in all nine cases, with a factor of 2.9 or more to spare.

**Cubic map at the pole.** Section 1's law meets E = E_c x² at x = (R/E_c)^(3/2)/4, so R → R³/(16 E_c²) from one bounce to the next. For (0.9, 0.1, 30) it predicts that the pole curvature meets E at 3 − 2·10⁻¹¹ with |Ric₃| ≈ 10⁻¹⁹. **Untested.** Regions away from the pole can be larger.

**Upper estimate.** The twist share s grows like d^(−10/3) until gradients enter the horizon, at d_s = d₁ s(d₁)^(3/10). From there curvature stops following E, so R_quiet ≲ E_c sin²(π d_s).

| Case | \|Ric₃\|/E_c | \|Ric₃\|/E(d_s) | Settled? |
|---|---|---|---|
| (0.9, 0.1, 30) | 9.7·10⁻⁷ | 0.46 | yes |
| (0.9, 0.1, 100) | 2.0·10⁻⁸ | 0.17 | yes |
| (0.5, 0.5, 30) | 2.9·10⁻⁴ | 0.43 | yes |
| (0.5, 0.5, 100) | 1.3·10⁻⁶ | 0.14 | yes |
| (0.5, 0.5, 300) | 1.3·10⁻⁸ | 0.13 | nearly |
| (0, 0.6, 30) | 1.7·10⁻⁵ | 0.010 | nearly |
| (0.2, 0.9, 30) | 3.2·10⁻⁸ | 0.0022 | still falling |
| (0.2, 0.9, 100) | 3.6·10⁻¹⁰ | 0.0002 | still falling |
| (0, 0.6, 100) | 1.7·10⁻⁷ | 0.0019 | still falling |

It is an upper estimate in all nine, not a bound that I can prove, and it is only useful to a factor of 8 in the charged cases. It needs one measured number, the twist share at one phase.

**Why not κ(Q, a) and E_c alone.** The plateau falls like E_c^(−2.2) for (0.9, 0.1) and E_c^(−3.5), then E_c^(−3.1), for (0.5, 0.5). The powers differ and drift, and κ only enters the size of the first bounce, at relative order 1/E_c. I found no such formula.

**Suggestion for the rule:** replace E_c/10⁶ by the size of the constraint error on the slice, S·C. That is the level below which a difference between grids means nothing, and it is measured in every run.

## What would refute this

- An 80-bit run on 1200 points or more, frozen from 2.001, whose |Ric₃|/E_c is more than 1% away from 4.05·10⁻⁷.
- A run of (0.5, 0.5, 100) with small constraint errors that crosses phase 2 above d = 10⁻²⁴.
- An independent code that breaks the cos^(4/3) law by more than 1% in a case where the pole contracts as (0, 0, 1).

## Files

| File | |
|---|---|
| `interior.cpp`, `mpfr_real.h` | the solver, four precisions, conformal gauge |
| `solve_third_bounce.py` | compiles, runs, collects `results_third_bounce.json` |
| `constraint_norm.py`, `curvature_floor.py` | sections 3 and 4 |
| `verify_third_bounce.py`, `run_r4.py`, `R4.json` | checks, three interpreter modes |
| `data/` | start slices and checkpoints for the live checks, the polar results of the companion study, and a quoted excerpt of the peer's phase variable |

```bash
python3 -I -B verify_third_bounce.py    # about 30 s; needs g++ and MPFR, no NumPy
python3 run_r4.py
sha256sum -c SHA256SUMS
```

The verifier re-checks all stored tables. It repeats live only the 400-point third bounce from 2.001, the moving-grid failure, the injections and the start of the conformal run. The long runs are stored, not repeated: they take 30 s to 8 minutes each. It plants 44 errors in data and formulas and 8 in the solver source, and all 52 are caught.

The stored runs were made while `interior.cpp` was still being extended (checkpoints, diagnostics, conformal gauge, compiler flags). The constant-K equations did not change, and `run A 400` with the final file gives the same T1 to T7.

Generating new start slices needs the peer's code of PR 102, which is not part of this study; the slices shipped in `data/` cover every live check. The raw outputs of the stored runs are not shipped; `results_third_bounce.json` holds them.
