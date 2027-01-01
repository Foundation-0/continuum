# Rotation inside the clock wall, in four dimensions (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. No novelty is claimed. The question, predictions and rules were fixed beforehand in [PREREGISTRATION_ROTATION_4D.md](PREREGISTRATION_ROTATION_4D.md). Labels as in [CLOCK_WALL.md](CLOCK_WALL.md): PROVED, CHECKED, COMPUTED, HAND, KNOWN. CHECKED and COMPUTED mean [`verify_rotating_interior.py`](verify_rotating_interior.py). Units G = c = 1.

## Result

An uncharged spinning black hole is the case closest to nature. With the clock wall, its interior goes through one full bounce without a singularity in every case tried.

| Registered part | Outcome |
|---|---|
| **A. Smallest size set by spin** | **Partial.** A positive lower limit is PROVED, but it is weaker than the form I predicted. The predicted form fits every numerical test. I did not prove it; Ahrazzle since has ([#106](https://github.com/Foundation-0/continuum/pull/106)) |
| **B. Evolution through one bounce** | **Pass.** All nine cases are regular (COMPUTED) |

**What this does not show:**

1. Part B is a computation for nine cases, not a proof. The proof in part A limits the size of the cross-section, which does not by itself rule out a singularity at a point.
2. It covers **one** bounce. The second is settled in only one case (section 4). In the charged case, endless bouncing without radiation turned out to be incomplete (CLOCK_WALL.md, Theorem 8). Whether that happens here too is open.
3. The interior is assumed to be the same all along z and round the axis. Nothing here tests its stability. This matters more than I first thought: the symmetry round the axis is what conserves the spin. In five dimensions the bounce is lost once the matching symmetry is broken (CLOCK_WALL.md, section 6).
4. It is still an extension beyond the last time slice of an outside observer, not a prediction from outside. Steady negative energy is not included, and it destroys the charged solution.

## 1. Setup

The theory is that of CLOCK_WALL.md section 2, unchanged: E = E_c sin²(wφ), w² = 2/(3E_c). The slices are

    h = α² dz² + η (dφ̂ + ω dz)² + γ dθ²,

where φ̂ is the angle and α, η, ω, γ depend on time and θ. The clock φ serves as time. The equations are

    R₃ + E = σ²,        D_j σ^j_i = 0,        (−∇² + σ² + E/2) N = 1.

The operator on the left is positive, so N > 0: the clock never stops. The spin is

    8πJ = ∫ σ(n, ∂_φ̂) dA

over the cross-section z = const, with n its unit normal. It does not change in time. The start is the K = 0 slice inside Kerr, between the horizons.

## 2. Part A: spin sets a smallest size

**Theorem (PROVED).** On every slice that obeys the constraints with 0 ≤ E ≤ E_c, the cross-section area A satisfies

    8π|J| ≤ A exp(E_c A/8π),      that is      A ≥ (8π/E_c) W(E_c|J|),

with W the Lambert function (W e^W = x). So the cross-section can never close while J ≠ 0. For E_c → 0 this is the known sharp limit A ≥ 8π|J|.

*Proof.* The identities marked (∗) are CHECKED.

**Step 1.** (∗) With R_q the curvature of the cross-section and Δ its Laplacian, R₃ = R_q − 2Δα/α − ηω′²/(2α²γ). The constraint therefore gives ½R_q ≥ ½(σ² − E) + Δα/α.

**Step 2.** Take any positive function a(θ). Since |∇a|² + a²Δα/α equals |∇a − a∇ln α|² up to a divergence (∗),

    ∫ (|∇a|² + ½R_q a² + ½E a²) dA ≥ ½ ∫ σ² a² dA ≥ ∫ P²a²/η dA ≥ (8πJ)² / ∫ (η/a²) dA,

with P = σ(n, ∂_φ̂). The last step is the Cauchy–Schwarz inequality.

**Step 3.** Choose θ so that η = e^s sin²θ and γ = e^{2c−s}, with s = c at the poles. Then A = 4πe^c. For a = e^{c−s/2} g (∗),

    ∫ (|∇a|² + ½R_q a²) dA = 2πe^c ∫ (g′² + g² − ¼g²s′² − g²s′ cot θ) sin θ dθ.

**Step 4.** Put u = s − c, v = max(u, 0), and choose a² = e^c min(e^{−u}, 1). So g = 1 where u ≥ 0, and g = e^{u/2} elsewhere. After an integration by parts of the last term,

    16J² ≤ [2 + E_c e^c − F] · e^{2c} ∫ e^{2v} sin³θ dθ,        F = ∫ (v + ¼v′²) sin θ dθ.

**Step 5.** For every v, ∫ e^{2v} sin³θ dθ ≤ 4e^{F−1}. To see this, put τ = ln tan(θ/2), p = v − 2 ln cosh τ and I = ∫ e^{2p} dτ, which is the integral on the left. Let K(τ) be the share of I collected up to τ, and f = 2(1 − 2K). Dropping the square ¼(p_τ − f)² ≥ 0 leaves (∗)

    F ≥ 2 − 4 ln 2 + 2 ∫ p K_τ dτ + 4 ∫ K(1 − K) dτ.

Here 2p = ln(I K_τ). Use x ln(x/y) ≥ x − y with x = K_τ and y = 4K(1 − K), and ∫₀¹ ln(4K(1 − K)) dK = 2 ln 2 − 2 (∗). The result is F ≥ ln(I/4) + 1. Equality holds for the profile of an extreme Kerr horizon.

**Step 6.** So 4J² ≤ e^{2c} (X − F) e^{F−1} with X = 2 + E_c e^c. The largest value over F is at F = X − 1, which gives 4J² ≤ e^{2c} exp(E_c e^c). Insert e^c = A/4π. ∎

**The sharper form is proved by Ahrazzle** ([#106](https://github.com/Foundation-0/continuum/pull/106), report, section 1.2, 2026-12-29), with charge included. I have checked the proof ([CHARGE_AND_SPIN.md](CHARGE_AND_SPIN.md), section 4). This section was written before and shows what the numbers said. The form reads 8π|J| ≤ A √((1 + E_cA/8π)(1 + E_cA/24π)). Step 4 uses a simple test function. Searching for the best one, and then for the worst shape, gives (COMPUTED):

| E_cA/8π | Largest 8πJ/A found | Predicted form | Proven limit |
|---|---|---|---|
| 0 | 1.000000 | 1.000000 | 1 |
| 0.3 | 1.195826 | 1.195826 | 1.350 |
| 1 | 1.632992 | 1.632993 | 2.718 |
| 3 | 2.828419 | 2.828427 | 20.09 |
| 10 | 6.903961 | 6.904105 | 22 026 |

So the prediction looked like the exact answer. The missing step, that no other shape does better, is what Ahrazzle's proof supplies.

**Test on random slices (COMPUTED).** 1200 random slices were built that obey both constraints to 10⁻⁵, half of them close to the extreme profile. None breaks either form. The closest reaches 0.966 of the proven limit and 0.971 of the sharper one.

## 3. Part B: through the bounce

**Control.** With E = (2/3)φ² the code must return the Kerr interior. Compared with slices computed separately from the exact metric, for a/M = 0.3, 0.6, 0.9 and down to K = −8/M, the largest error is 0.4%. The registered limit was 1%. At the last slice the area is within 0.5% of the inner horizon's for a/M = 0.9.

**Results (M = 1, COMPUTED).** The bounce runs from phase wφ/π = 0 to 1. The slices have their largest contraction near ¼ and turn from shrinking to growing at ½.

| a | E_c | Largest σ²/E_c | Largest curvature/E_c | Smallest A | Sharper form | Proven limit | A at the end | σ² at the end | Verdict |
|---|---|---|---|---|---|---|---|---|---|
| 0.3 | 30 | 3.12 | 7.72 | 3.362 | 2.606 | 1.407 | 110 | 2.24 | regular |
| 0.3 | 100 | 3.37 | 7.78 | 2.468 | 1.584 | 0.626 | 894 | 3.09 | regular |
| 0.3 | 300 | 3.37 | 7.08 | 1.943 | 0.967 | 0.277 | 8.8·10³ | 21.9 | regular |
| 0.6 | 30 | 2.72 | 4.59 | 6.764 | 3.940 | 1.787 | 4.6·10³ | 0.41 | regular |
| 0.6 | 100 | 1.90 | 2.90 | 5.959 | 2.328 | 0.753 | 7.0·10⁴ | 0.0093 | regular |
| 0.6 | 300 | 1.42 | 2.26 | 5.551 | 1.399 | 0.322 | 1.5·10⁶ | 0.0020 | regular |
| 0.9 | 30 | 1.27 | 2.12 | 15.208 | 4.975 | 2.023 | 9.5·10⁴ | 0.0010 | regular |
| 0.9 | 100 | 1.10 | 1.92 | 14.742 | 2.901 | 0.831 | 2.3·10⁶ | 0.00024 | regular |
| 0.9 | 300 | 1.04 | 1.85 | 14.499 | 1.731 | 0.349 | 6.4·10⁷ | 0.00008 | regular |

- **E_c sets the largest curvature.** In every case it stays below 8E_c. "Curvature" is the root of a sum of squares of everything the spacetime curvature is built from: the curvature of the slice, K_ij squared, the first derivatives of σ and the second derivatives of N, and the change of K.
- **Low spin is harder**, as expected in the registration. The peaks relative to E_c are about three times higher at a = 0.3 than at 0.9. Without spin the hole is singular (Theorem 3 of CLOCK_WALL.md).
- **The poles are the other weak spot**, also as expected. For a = 0.3 and E_c = 300 a small region at each pole contracts again near the end. Its shear there is 21.9, still far below E_c.

**Accuracy.** The three registered grids have 256, 320 and 384 points.

- The two finest agree on the peaks to 0.7% and on the shear at the end to 0.5% (registered limit 5%).
- The constraint R₃ + E = σ² holds to 0.4% or better in all runs (registered limit 1%). Until phase 0.99 it holds to 0.002%.
- **The second constraint, D_jσ^j_i = 0, is at the edge.** The registration named only the first. The second holds to 0.9% or better, except for one reading of 1.004% out of about 400 in the case a = 0.3, E_c = 300 on the finest grid. A stricter reader could call that case inconclusive.
- An extra grid of 512 points gives the same peaks to 0.7% and keeps the first constraint below 1%. The second rises to 3.0% and 1.4% for a moment in two cases. The errors grow with finer grids there, so more points do not help. The cause is not established: rounding in the last digit of a single state does not explain it.

**How the numerics were settled.** Finding a code that survives the last 1% of the bounce took several tries. The settings were chosen by the constraint error, not by the outcome. The peaks and the smallest areas come before these settings act, so they do not depend on them. The rejected settings broke the 1% rule near the end, the worst one in five of the nine cases. On grids of 256 points or more they still gave the same peaks. On a 192-point grid that worst one also produced a **false blow-up** (a = 0.9, E_c = 300) with a constraint error of 100%. It is absent on every finer grid. Details are under "Changes" in the registration.

## 4. After the bounce (not registered)

At phase 1 the slices have their largest volume and begin to contract again.

- **a = 0.3, E_c = 30** was followed to phase 1.9. The second bounce is regular and milder: the largest σ² is 1.47E_c and the area never drops below 103. Two grids agree to 0.5% (COMPUTED).
- **a = 0.3, E_c = 300:** the shear at the poles peaks at 22.8 shortly after phase 1 and then falls. Two grids agree to 1% (scratch run).
- **In the other cases** the constraint fails at some point in the second contraction, in the worst one right after phase 1. The structure near the poles becomes too fine for these grids. Nothing can be said about them here. A later method follows a = 0.6 with E_c = 30 and 100 to phase 1.9; both stay regular ([CHARGE_AND_SPIN.md](CHARGE_AND_SPIN.md)).

## 5. What it means for the study

- **Under exact symmetry, spin does the job of charge, now also in four dimensions.** CLOCK_WALL.md had a proof for charge, a proof for spin in five dimensions, and an estimate here.
- **The same statement holds for spin as for charge.** Charge sets a smallest radius of about |Q| when E_cQ² is small. Spin sets a smallest area of 8π|J| when E_c|J| is small. Both come from the same constraint. This is the test proposed for the theory: that it treats charge and spin alike, for particles and black holes. It is a statement about the interior of black holes. Nothing here derives a particle.
- **Theorem 6 of CLOCK_WALL.md** (waves as in general relativity) is for homogeneous interiors. This one is not homogeneous, so its waves are not covered.

**Next steps:** the quantum energy in the bouncing interior; waves on this rotating background; a proof that the curvature stays bounded. *Done since:* the second contraction, also with charge, up to phase 1.9 ([CHARGE_AND_SPIN.md](CHARGE_AND_SPIN.md)), and the proof of the sharper form (section 2).

**What would refute it:** a slice that obeys the constraints and lies below the proven limit; an error in steps 1 to 6; or a computation with independent code in which one of the nine cases becomes singular before phase 1.

## Prior work

From searches on 2026-12-29, read through abstracts and summaries only:

- Limits on area by spin are KNOWN: Dain and Reiris for zero cosmological constant, Jaramillo, Reiris and Dain ([1106.3743](https://arxiv.org/abs/1106.3743)), and Gabach Clement, Reiris and Simon with a positive one ([1501.07243](https://arxiv.org/abs/1501.07243)). As far as I can tell from the summaries, steps 1 to 4 follow the same strategy. Here E enters like a **negative** cosmological constant, where A ≥ 8π|J| is reported to fail ([1012.2413](https://arxiv.org/abs/1012.2413)).
- Slices of constant K inside Kerr are KNOWN ([1310.4699](https://arxiv.org/abs/1310.4699)).
- I found no paper on a regular rotating interior in this family of theories.

## Reproduction

```bash
python3 -I -B verify_rotating_interior.py          # sympy and numpy; about 1 min on 4 cores
python3 -I -B verify_rotating_interior.py --fine   # adds the 512-point grid; about 2 min
```

To test the script, 14 errors were planted one at a time in a shortened version (one case, two grids): in the equations, the limits and the control. All were caught.
