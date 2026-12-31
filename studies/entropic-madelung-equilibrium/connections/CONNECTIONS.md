# Where the entropic Madelung packages touch open problems

**Status:** working draft, 2026-12-29, third pass. Not peer reviewed. No novelty is claimed.

These notes work through the five open packages on the entropic Madelung question and ask which of their ideas connect to live questions in neighbouring fields, and whether any of them moves such a question.

| Package | Read at | Contents |
|---|---|---|
| continuum #101 | `5cc964c` | the transcript and the research target |
| continuum #102 | `89289de` | refutation of the original wall, the repaired wall, rotation, particles, Dirac field, torsion |
| continuum #103 | `4702c58` | obstruction set, finite-resolution identities, compiled Lean package |
| gravity #41 | `d7dbd6b` | vacuum stability and Kerr obstructions |
| physics0 #25 | `469be4d` | finite-resolution identities |

Each claim carries a label.

- **CHECKED**: confirmed by [`check_connections.py`](check_connections.py) (sympy, 36 checks).
- **COMPUTED**: numerical, reproducible with [`regularity_ladder.py`](regularity_ladder.py).
- **LEAN**: compiled in [`lean/RefinedDefect.lean`](lean/RefinedDefect.lean) against the package of #103.
- **HAND**: derived by hand here, not machine-checked.
- **KNOWN**: in the literature. See the caveat on sources in section 9.
- **OPEN**: a question, or a reading that has not been tested.

## 0. Summary

| Idea in the packages | Field it belongs to | What the calculations here add |
|---|---|---|
| Repaired logarithmic wall (#102) | Regular black holes from pure gravity; strong cosmic censorship | The coupling switches off at exactly the blueshift rate. The smoothness criterion is confirmed on three further walls. With exponential tails there is a threshold near γ = κ₋/2, and with a cosmological constant every black hole well above the wall scale lies below it. A steady flux, the classical stand-in for a quantum flux, removes the blueshift altogether (sections 2.2 to 2.4, 2.7, 2.8) |
| The wall breaks the waves (#102, `ROTATION.md`) | Stability of regular black holes | One exponent σ orders all the results. Walls that keep the waves healthy still have mass inflation, at the rate v^{1/σ}, confirmed numerically (section 2.5). The theory-independent no-go of #102 has a sum rule: the integrated defect between the horizons equals κr²Z summed over the two horizons (section 2.6) |
| Repaired wall against Bianconi's operator | Gravity from Entropy | The wall variable ψ is an eigenvalue of the Riemann block. The repaired solution lies inside the full 2-form domain. With rotation the wall shrinks from a sphere to a ring (section 3) |
| Growing vacuum mode (#102, #103, gravity #41) | Quadratic gravity, Born–Infeld gravity | Third independent confirmation of the weight formula. The scalar block alone is a healthy f(R) model. The Palatini form is healthy but equal to general relativity (section 4) |
| De Sitter core from the logarithm (transcript) | Non-perturbative vacua | Λ(λ) is two-to-one. A second de Sitter vacuum exists at βλ = 0.7153. It is the top of a hill, not a core (section 4.3) |
| Divergence against Einstein–Hilbert (#103, gravity #41) | Entanglement and gravity | Same split as the first law of entanglement. In Lorentzian signature the divergence is not bounded below (section 5) |
| Coarse-graining error bound (#103, physics0 #25) | Model reduction, Mori–Zwanzig closures | The error depends only on the one-step refinement of the partition, which gives a strictly better bound. Over many steps the marginal error has no memory term; memory enters only the law of paths, as a conditional mutual information (section 6). The exact part is compiled in Lean |
| Vortex theorems | Hairy black holes, quantum hydrodynamics | Mapping only; both match known results (section 7) |

The strongest link is still the first, now with #102's own qualification. Whether inner horizons are stable in quasi-topological gravity is open in the 2026 literature. #102 answers it in spherical symmetry and then shows that the answer does not survive non-spherical modes in Lovelock-type theories. Section 2.5 puts both halves on one axis, and section 2.6 gives the size of the obstruction.

## 1. Notes for the other packages

Things found while reading. Items 1 to 4 were raised in the first two passes and have all been fixed by ahrazzle, in physics0 #25 at `469be4d`, gravity #41 at `d7dbd6b` and #103 at `4702c58`. I checked each fix against the text. They stay here as a record.

1. **physics0 #25, `REPORT.md` Theorem 1.1** is misstated. It reads H(Πμ) − H(μ) = D(Φμ‖Πμ), with equality when Φμ = Πμ. The identity is H(Πμ) − H(μ) = D(μ‖Πμ), with equality when μ = Πμ. Counterexample to the printed form (CHECKED): a point mass, two blocks of two, Φ moving the point to the other block. The left side is ln 2 and the right side is infinite. orda-aska found the same error separately. **Fixed:** the theorem now has D(μ‖Πμ), with the Φ form as a companion.
2. **gravity #41, `REPORT.md` section 1** says "the extra Tr X is twice the relative entropy of the Gaussian". The quantity with that property is the whole printed on-shell value, Tr X − Tr ln(I + X). Tr X alone has no sign. #103 Theorem 1.3 states it correctly. **Fixed.**
3. **Driven ring.** #103 section 3.3 gives the current as 0 or 1/3, and physics0 #25 section 5 gives 0 or 1/9. The flows are 2/9 and 1/9 per edge, so 1/9 is the net current per edge and 1/3 is the sum over the three edges. **Fixed:** both reports now state both numbers.
4. **Kerr on the 2-form block** (#103 section 1.13, gravity #41 section 4). Both say positivity "already fails" because the eigenvalues are not real. See section 3: the right condition is that no eigenvalue lies on (−∞, 0], and Kerr meets it except on surfaces of measure zero. This is separate from the normalisation point orda-aska raised. **Fixed:** both reports now separate the two normalisations, and the logarithm domain from the stricter positivity that Gravity from Entropy asks for.
5. **#102 `ROTATION.md`, Theorems 3.1, 3.3 and 3.4.** I went through the three proofs by hand and found no error. For 3.4 I checked the gauge field A_t = −v(A/r²)/sin²ϑ, its angular eigenvalue −2, the sign argument, and the static mode equation with S̃ > 0. Three remarks:
   - The step "replace (ℓ−1)(ℓ+2) by −2" needs the twist equations to be a local operator of the form a + bL in the angle, with L the operator whose eigenvalues are (ℓ−1)(ℓ+2). That follows from (†) holding for every ℓ with the same Z and 𝒢, and could be said in the proof.
   - Simple zeros are not needed at the inner horizon. If A has a triple root there, the bracket of (‡) starts at zero and still ends positive. So inner-extremal black holes are covered too (section 2.6).
   - (‡) integrates to a sum rule, which makes the theorem quantitative (section 2.6).
6. **#102 `PARTICLES.md`.** Theorem 1 (g = 2 for every wall), the charged exponent 1 − σ(3 − Q²/(2mr − Q²)) and the threshold Q⁶ > (2187/1024)βM⁴ are confirmed here with separate code (CHECKED). I went through the proof of Theorem 2 by hand and found no error. Section 7 has two pointers for the Dirac step.
7. **#103 Lean package, independent rebuild.** With the release build of Lean 4.36.0 on Linux, from a fresh copy of `lean4/` at `59ac112`:
   - `SHA256SUMS` verifies, and `lake build --wfail` passes (28 jobs).
   - `lake env leanchecker --fresh EntropicMadelung` exits with 0.
   - I recomputed the axioms of every theorem with a separate script. All 315 entries of `receipts/axioms.tsv` match, and the only axioms anywhere are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.
   - The sources contain one tactic macro and no `#eval`, `run_cmd`, `initialize` or `unsafe` code.
   - This is a rebuild by another session, not the cross-family audit the README asks for. I did not review how well each Lean statement matches its prose claim, beyond `coarse_gap` and the horizon-profile theorems.
8. **#102 `DIRAC.md`, the theorem of section 3.** orda-aska asked for a check. I went through it by hand and found no error, and `verify_dirac.py` and `verify_torsion.py` pass here.
   - The flux |R₁|² − |R₂|² is constant because the two cross terms are complex conjugates. That needs ω, λ and m real, as stated.
   - "It is zero because the field is square-integrable" deserves one more line: square-integrability gives a sequence r_n → ∞ on which |R₁|² + |R₂|² → 0, for |ω| < m and for |ω| ≥ m alike.
   - At the horizon the regular components are ρ₁ = R₁e^{i∫K/Δ} and ρ₂ = R₂e^{i∫K/Δ}/√Δ. They obey ρ₁′ = (λ + imr)ρ₂ and Δρ₂′ = (2iK − Δ′/2)ρ₂ + (λ − imr)ρ₁, a regular singular point with exponents 0 and −½ + 2iK/Δ′. The smooth branch is fixed by ρ₁(r₊), and the flux forces ρ₁(r₊) = 0. This gives the same conclusion as the Gronwall step, on both sides of r₊, and shows why K(r₊) = 0 makes no difference.
   - Smoothness may not be needed (HAND). The conserved norm on a slice of constant t has density (|R₁|² + |R₂|²)/Δ up to a regular factor, so square-integrability up to the horizon in that norm already forces both limits to vanish.
   - I did not check the torsion proof line by line.
9. **Fixed in #102 at `23d10fd`:** the ray outside the theorem's region in `inner_horizon.py`, and the citation of Brihaye, Herdeiro and Radu.

## 2. Inner horizons of regular black holes

### 2.1 Where the repaired wall sits (KNOWN)

Field equations of the form h(ψ) = 2M/r³ come from quasi-topological gravity: Bueno, Cano and Hennigar in D ≥ 5, and four-dimensional non-polynomial versions by Bueno, Cano, Hennigar and Murcia and by Borissova and Carballo-Rubio. The same function h gives a generalised Friedmann equation, studied by Borissova and Magueijo, which matches row 10 of #102's table.

1. **The first horn of the transcript's fork is closed in this class.** Di Filippo, Kolář and Kubizňák build regular black holes with κ₋ = 0 in quasi-topological gravity, with a triple inner root. They prove that this is possible only at special values of the mass, in every such theory. #102 Theorem 2(b) gives the reason in one line: a shift of the mass leaves the wall unchanged and makes the root simple.
2. **The second horn is open.** Frolov and Zelnikov study mass inflation in these black holes with colliding thin null shells. Di Filippo, Kubizňák and Srinivasan argue that such shells do not exist in these theories and conclude that the stability of the inner horizon is unresolved.
3. Bonanno, Khosravi and Saueressig note that a tamed inner horizon violates strong cosmic censorship. Section 2.9 returns to this.

### 2.2 The coupling switches off at the blueshift rate (HAND, CHECKED, COMPUTED)

Write the wall through its saturation curve ψ(H), where H = 2M/r³ is the curvature general relativity would have. Then 1/h′ = dψ/dH =: w. For the logarithm, w = W = e^{−βH}.

Along an outgoing ray, #102's limit for M_v and the horizon condition r₋²(1 − W₋) = β combine to

    d(βH)/dv → κ₋ (r₋/r_∞)³,     so     W ≈ exp[−κ₋ (r₋/r_∞)³ v].

The coupling decays at the rate at which the ingoing flux is blueshifted, up to the factor (r₋/r_∞)³ ≥ 1. This sharpens the bound W ≤ Ce^{−cv} in Step 6 of #102's proof. #102's own run confirms it: the measured rate of ln W between v = 202 and 240 is 0.885, against 0.886 predicted with the finite-time correction to M_v.

### 2.3 A regularity ladder for algebraic walls (COMPUTED)

Take ψ = H/(1 + (βH)ⁿ)^{1/n}, so that w ~ H^{−N} with N = n + 1. The case n = 1 is the Hayward-type function of #102. Its corollary predicts R_VV ~ v^{P−N} for ingoing flux L ~ v^{−P}. With P = 4 and β = 0.5:

| n | N | Predicted exponent | Measured, successive intervals up to v = 1200 |
|---|---|---|---|
| 1 | 2 | 2 | 1.57, 1.67, 1.73, 1.77, 1.80 |
| 2 | 3 | 1 | 0.82, 0.86, 0.88, 0.90, 0.91 |
| 3 | 4 | 0 | −0.22, −0.17, −0.14, −0.12, −0.11 |
| 4 | 5 | −1 | −1.26, −1.21, −1.17, −1.15, −1.13 |

All four approach the predicted value from below at the same slow rate. Only n = 1 was tested before.

**Consequence (HAND).** By Step 4 of #102, V_* − V ~ v^{1−P}. So R_VV ~ (V_* − V)^{−s} with s = (P − N)/(P − 1) < 1. The curvature diverges for P > N but is integrable, and the radius function is C¹ with Hölder exponent 1 − s.

### 2.4 Exponential tails: a threshold near γ = κ₋/2 (HAND, COMPUTED)

Take L = L₀e^{−γv}. This violates hypothesis (B) of #102's theorem, so the following is a prediction from its formulas. Repeating the derivation of (5) gives F₀ = 2W₋L/(r₋(κ − γ)) for γ < κ. With c = (r₋/r_∞)³ and μ₀ the power-law limit of M_v:

| γ/κ | M_v/μ₀ | d ln W/dv ÷ κ | d ln R_VV/dv ÷ κ | Predicted | R_VV |
|---|---|---|---|---|---|
| 0.20 | 0.8000 | −0.8082 | −0.6082 | −0.6082 | bounded |
| 0.50 | 0.5000 | −0.5052 | −0.0052 | −0.0052 | bounded |
| 0.65 | 0.3500 | −0.3537 | +0.2963 | +0.2963 | diverges |
| 1.50 | 0 | 0 | +0.4999 | +0.5000 | diverges |
| 2.50 | 0 | 0 | −0.5001 | −0.5000 | bounded |

The predictions are M_v → (1 − γ/κ)μ₀ and rates −(κ − γ)c for ln W and γ − (κ − γ)c for ln R_VV when γ < κ, and bounded mass with rate 2κ − γ when γ > κ. Seven decay rates agree to four digits.

So the logarithmic wall leaves R_VV bounded for γ/κ < c/(1 + c), which is just above 1/2, and for γ/κ > 2. General relativity has only the upper window. Exponential tails are what black holes in de Sitter space have, and there the ratio of the decay rate to κ₋ decides strong cosmic censorship (Cardoso and co-authors). The model here is asymptotically flat and the tail is put in by hand, so this is a pointer, not a result about de Sitter black holes.

### 2.5 One exponent, four thresholds (CHECKED, COMPUTED, HAND)

#102's `ROTATION.md` shows that the twist modes are healthy only where T = r h′ increases, and that any curvature-bounding wall violates this at large mass. Define the local saturation exponent

    σ(H) = −d ln w/d ln H.

Then d ln T/d ln r = 1 − 3σ(H) for any wall (CHECKED), so the condition of `ROTATION.md` is σ ≤ 1/3. Its Theorem 3.3 says that a bounded curvature needs σ > 1/3 at arbitrarily large H. In fact σ must exceed 1 on average there, since ψ = ∫w dH has to converge. The ladder of section 2.3 says that a C² horizon needs σ ≥ P. All the results sit on one axis.

| σ at large H | Twist modes (#102) | Curvature | Mass at the inner horizon | Metric at the Cauchy horizon |
|---|---|---|---|---|
| 0 (general relativity) | healthy | unbounded | exponential | continuous only |
| 0 < σ ≤ 1/3 | healthy | unbounded | M ~ v^{1/σ} | continuous only |
| 1/3 < σ < 1 | break | unbounded | M ~ v^{1/σ} | continuous only |
| 1 < σ < P | break | bounded | linear | C¹, not C² |
| σ ≥ P | break | bounded | linear | C¹ with R_VV bounded |
| ∞ (logarithm) | break | bounded | linear | C^∞ |

**The second and third rows are new here.** For a soft wall w = (1 + βH)^{−σ} with σ < 1, #102's formula M_v = (L/F₀)Fe^I gives M_v ≈ CM^{1−σ}, because F ≈ r²ψ grows like M^{1−σ}. Hence

    M ~ v^{1/σ},     R_VV ~ v^{P + (2 − 3σ)/σ}.

As σ → 0 the exponent diverges, which is the exponential law of general relativity. In the regular coordinate these give R_VV ~ (V_* − V)^{−s} with 1 ≤ s < 2, the same class as general relativity (HAND); that is the last column of the two rows. A soft wall needs charge to have an inner horizon, by Theorem 3.1 of `ROTATION.md`. With charge added as in #102's general relativity run, and P = 4:

| σ | d ln T/d ln r at the end | Exponent of M: predicted | measured up to v = 600 | Exponent of R_VV: predicted | measured |
|---|---|---|---|---|---|
| 1/4 | 0.25 | 4 | 4.28, 4.24, 4.21, 4.19, 4.17 | 9 | 9.41, 9.34, 9.30, 9.26, 9.24 |
| 1/3 | 0⁺ | 3 | 3.27, 3.22, 3.19, 3.17, 3.15 | 7 | 7.33, 7.27, 7.23, 7.20, 7.18 |
| 1/2 | −0.50 | 2 | 2.28, 2.23, 2.20, 2.17, 2.15 | 5 | 5.23, 5.18, 5.15, 5.13, 5.12 |
| 2/3 | −1.00 | 1.5 | 1.83, 1.78, 1.74, 1.71, 1.69 | 4 | 4.18, 4.15, 4.12, 4.11, 4.10 |

The excess over the prediction falls like a power of v (about v^{−0.8} for σ = 1/2).

**What this adds to #102's negative result.** `ROTATION.md` shows that bounded curvature and healthy waves exclude each other. This table shows what the healthy side costs. The most a wave-healthy wall of this type can do is slow mass inflation from exponential to M ~ v³. The curvature still diverges, and the Cauchy horizon is no more regular than in general relativity. So in Lovelock-type theories there is no wall that both protects the inner horizon and keeps the waves, and the gap between the two requirements is the interval 1/3 < σ < P. Theorem 3.4 of `ROTATION.md` has since removed the restriction to Lovelock-type theories for uncharged static black holes.

The second column uses the charged form of the condition from `PARTICLES.md` section 3, d ln T/d ln r = 1 − σ_local(3 − Q²/(2Mr − Q²)), which orda-aska derived in reply to the first version of this table. It is evaluated on the last ray at the end of the run. As the mass grows it tends to 1 − 3σ, so the condition is again σ ≤ 1/3.

### 2.6 A sum rule behind the theory-independent no-go (HAND, CHECKED for Lovelock-type theories)

Theorem 3.4 of `ROTATION.md` rests on the identity (‡), (√(B/A) Z r⁴ (A/r²)′)′ = −2√(A/B) 𝒢^t_t, and concludes that 𝒢^t_t is negative somewhere between two horizons. Integrating (‡) from r₋ to r₊, with the surface gravity κ = ½√(B/A)|A′| at each horizon, gives

    ∫ √(A/B) (−𝒢^t_t) dr = κ₊ Z₊ r₊² + κ₋ Z₋ r₋².

- **The obstruction has a fixed size.** The weighted integral of −𝒢^t_t is set by data on the two horizons. Nothing in the theory between the horizons can make it small.
- **An extremal inner horizon does not escape.** With κ₋ = 0 the first term remains. So the inner-extremal black holes of section 2.1, which were built to avoid mass inflation, fail the same test wherever their twist modes have the form (†). Both horns of the transcript's fork now end in the same place.
- **For Lovelock-type theories** the sum rule reads T(r₋) − T(r₊) + 2Q²(1/r₋ − 1/r₊) = κ₊r₊²h′₊ + κ₋r₋²h′₋ (CHECKED, for any wall). Without charge T must fall between the horizons, which is Theorem 3.1. The charge term shows how charge can pay the bill instead, as in `PARTICLES.md` section 3.
- **Reading through the first law (CHECKED without charge).** dM = κ₊r₊h′ dr₊, so h′ at the horizon is the entropy per quarter area, dS/d(A/4), and κ₊Z₊r₊² = T_H dS/d ln r₊ with T_H = κ₊/2π. The outer term of the sum rule is the Hawking temperature times the logarithmic derivative of the entropy. Whether Z on the horizon is dS/d(A/4) in the general setting of Theorem 3.4 is OPEN.

### 2.7 With a cosmological constant (COMPUTED, CHECKED, HAND)

orda-aska left the de Sitter version open. A cosmological constant enters the reduced system only as a constant added to H, so the predictions of section 2.4 should hold unchanged with the new r₋ and κ₋. They do (COMPUTED, βΛ = 0.05):

| γ/κ | M_v/μ₀ | d ln W/dv ÷ κ | d ln R_VV/dv ÷ κ | Predicted | R_VV |
|---|---|---|---|---|---|
| 0.35 | 0.6500 | −0.6567 | −0.3067 | −0.3067 | bounded |
| 0.65 | 0.3500 | −0.3536 | +0.2964 | +0.2964 | diverges |

So what matters is γ/κ₋, and the two rates are set by different scales.

- **κ₋ is set by the wall.** For M well above √β the inner horizon sits at r₋ ≈ √β with κ₋√β → 1 (CHECKED: 0.87 at M = 2√β, 0.9993 at 5√β).
- **The decay rate is set outside**, by the mass and by Λ. A field that decays like e^{−αv} gives a flux with γ = 2α. For the modes of the cosmological horizon α = κ_c for ℓ = 1 and 2κ_c for ℓ = 0, taken from the spectrum of pure de Sitter space (KNOWN, from memory). Every such rate is at most of order 1/M.
- **Result (CHECKED).** For M ≥ 1.6√β and every Λ with three horizons, 4κ_c/κ₋ ≤ 0.28, below the threshold 1/2. Only within a few per cent of the smallest mass, where κ₋ → 0, does the ratio pass through the divergent window (2.15, 0.59, 0.30 at M = 0.98, 1.00, 1.05 √β for βΛ = 0.001).

In general relativity a charged black hole in de Sitter space keeps a singular Cauchy horizon except close to extremality (Cardoso and co-authors). With the logarithmic wall it is the other way round in spherical symmetry: the tidal curvature stays bounded for every black hole well above the wall scale, and the divergent case is confined to the smallest masses.

Limits: the decay rates are those of general relativity outside the black hole, used as a stand-in. The quasinormal modes of this theory were not computed. In the bounded window the mass still grows linearly and W → 0, so the twist modes still break, as `ROTATION.md` shows.

### 2.8 A steady flux removes the blueshift (COMPUTED, HAND)

orda-aska's next candidate is the quantum energy of the vacuum. At a Cauchy horizon the quantum stress tensor behaves like C/V² in the regular coordinate, with C non-zero in general (Hollands, Wald and Zahn) and of either sign (Zilberman, Casals, Ori and Ottewill; KNOWN, from memory). In the advanced time v this is a flux that does not decay. Its classical stand-in is null dust with constant L, the limit γ → 0 of section 2.4. For C > 0 the predictions of that section become very simple, and they hold (COMPUTED):

| L | M_v/μ₀ | Change of the blueshift factor over the last interval | d ln W/dv ÷ κ | Predicted, −c | d ln R_VV/dv ÷ κ |
|---|---|---|---|---|---|
| 10⁻⁵ | 1.0018 | 2 × 10⁻⁴ | −1.0139 | −1.0114 | −1.0138 |
| 10⁻⁴ | 1.0178 | 2 × 10⁻³ | −1.0431 | −1.0191 | −1.0429 |

The small offsets grow with L because the mass on the first ray is no longer constant.

- **The mass at the inner horizon grows at the rate μ₀ = κ₋r₋³/2β whatever the flux is.** Ten times less flux gives the same growth.
- **The blueshift factor stops growing.** It settles at dv/dV = 2μ₀/L. The weaker the flux, the larger the value, but it is finite. With decaying flux it grows like 1/L (section 2.4), and that growth is all the blueshift there is.
- **So the regular coordinate V runs to infinity with v.** A steady positive flux pushes the Cauchy horizon to infinite affine distance along outgoing rays, while W and R_VV decay at the rate cκ.

For C < 0 the mass falls along the ray, W grows and the wall weakens. That case was not run. It is the one in which Barceló and co-authors find the inner horizon moving outwards, so it is where the next test in #102 should look first.

Limits: null dust with a prescribed constant flux is not a quantum field. The real flux depends on the state and on the geometry it is changing.

### 2.9 What this means for determinism (OPEN)

For any bounded-curvature wall the metric is at least C¹ at the Cauchy horizon. The formulation of strong cosmic censorship due to Christodoulou, which asks that the metric not extend with square-integrable Christoffel symbols, then fails on geometric grounds. In general relativity it is mass inflation that makes that formulation plausible.

So #102's spherical theorem trades a singularity for a loss of predictability. `ROTATION.md` adds a second loss of predictability of a different kind, the ill-posed evolution of the ℓ ≥ 2 modes, which sets in earlier. One feature may still restore a boundary: at the Cauchy horizon M → ∞ and w → 0, so the field equation degenerates and the dust energy diverges. Whether w = 0 is a regular surface or the edge of the theory decides how to read the spherical result.

## 3. The repaired wall and Bianconi's operator

#102 presents the repaired wall as a different action from Gravity from Entropy. The two are closer than that.

**ψ is an eigenvalue of the Riemann block (CHECKED).** In any spherically symmetric spacetime, static or not,

    R^{θφ}_{θφ} = (1 − (∇r)²)/r² = ψ,

and the 2-form tangent to the spheres is an eigen-2-form of the curvature operator. The repaired wall W = 1 − βψ is that one eigenvalue of I − βRiem, in the pair-sum normalisation. In the double-sum normalisation of #103 section 1.5, replace β by 2β.

**Where Schwarzschild leaves the domain (CHECKED).** The eigenvalues on a static metric are −f″/2, −f′/2r (twice) and (1 − f)/r². On Schwarzschild they are (2, −1, −1, 2)M/r³. So 1 − βK reaches zero at r³ = 2βM.

**The repaired solution never leaves it (CHECKED).** On f = 1 − (r²/β)(1 − e^{−y}), with y = 2βM/r³, every eigenvalue has the form βK = 1 − e^{−y}q(y) with q = 1 + 9y²/2, 1 + 3y/2, 1 + 3y/2 and 1. Each q is at least 1, so βK < 1 for every r > 0 in every sector. The wall eigenvalues 1 − βK lie in (0, 2.58]. The solution of the single-eigenvalue theory satisfies the wall of the whole Riemann block, although only one eigenvalue was imposed.

One test of this reading is available: #102 reports from arXiv:2602.13694 that the full theory corrects Schwarzschild at order r⁻⁴, and the repaired wall gives f = 1 − 2M/r + 2βM²/r⁴. Comparing the coefficients needs the paper's text.

**With rotation the wall shrinks to a ring (CHECKED on the Kerr background).** On Kerr the eigenvalues are (2z, −z, −z) and conjugates with z = M/(r − ia cos ϑ)³. The eigenvalue 1 − ρ₀³/(r − ia cos ϑ)³, with ρ₀³ = 2βM in the pair-sum normalisation, vanishes for r > 0 only at r = ρ₀ on the equator. For a = 0 the zero set is a sphere. For any a ≠ 0 it is a ring, and the eigenvalue winds once in the complex plane around it.

- A wall built from eigenvalues of the Riemann block encloses nothing once a ≠ 0. The determinant of the block is a product of conjugate pairs. It is never negative and vanishes only on rings.
- The domain condition stated in #102, that no eigenvalue lies on (−∞, 0], is the right one. Kerr meets it except on surfaces of measure zero: the equatorial disc r < ρ₀ for the first eigenvalue, and cones near the ring for the other pair (HAND). The trace of the logarithm is real and continuous across them.
- This complements `ROTATION.md`, and concerns a different object. There the first-order rotating metric is A = −aψ dt, the Newman–Janis form, built from the real function ψ that enters the field equation. Here the object is the curvature eigenvalue on which a wall would be imposed. It acquires an imaginary part already at first order in a, the gravitomagnetic part of the curvature, so the sphere becomes a ring as soon as a ≠ 0. A wall imposed on eigenvalues therefore fails for a reason independent of the wave cone, and at lower order in the spin.

## 4. Can a logarithmic wall be both healthy and active?

### 4.1 Block weights (CHECKED, KNOWN)

With weights w₀, w₁, w₂ on the scalar, Ricci and Riemann blocks and A = w₀ + w₁ + w₂,

    m₂² = −2A / (β(w₁ + 4w₂)),     m₀² = A / (β(3w₀ + w₁ + w₂)).

This is the formula #103 and gravity #41 now give, and they credit Pereira and Gohar for the statement that non-negative weights cannot remove the spin-2 mode. I derived it before reading their update, by the momentum-space Hessian in the gauge h₀μ = 0 with eight weight triples. It is a third independent confirmation and nothing more.

### 4.2 Three healthy alternatives (CHECKED, KNOWN)

| Construction | Extra modes | Does the wall act in vacuum? |
|---|---|---|
| Metric formalism, Ricci or Riemann block | growing spin-2 mode | Ricci: not on the branch connected to general relativity (#102 Theorem 1, Corollary 1.2). Riemann: yes |
| Scalar block alone: f(R) = −ln(1 − βR)/β | one scalar, m₀² = 1/(3β) > 0 | no, since R = 0 on Kerr |
| Palatini form of the 4×4 model | none | no, anywhere |
| Lovelock-type h(ψ), including the Horndeski action of `ROTATION.md` | none in the spherical sector; twist modes break where σ > 1/3 | yes |

*Scalar block.* gravity #41 notes that this is the only non-negative escape, at quadratic order. The full nonlinear statement is that on the domain βR < 1, f′ = 1/(1 − βR) > 0 and f″ > 0, the standard conditions for an f(R) model to have no ghost and no tachyon. The effective coupling is G/f′ = G(1 − βR).

*Palatini form (HAND, CHECKED).* Let the connection be independent, as in Eddington-inspired Born–Infeld gravity. The connection is then the Levi-Civita connection of

    q = G̃ / √det(G̃g⁻¹),     G̃ = g + αM − βRic,

so **the matter-induced metric of the transcript is the connection metric, up to a conformal factor**. For m = 0 the metric equation is X(I + X)⁻¹ = cI, which forces X = ξI with ξ constant. Then q is a constant multiple of g, and the equations are those of general relativity with a massless scalar and a cosmological constant, for every solution. The Palatini form removes the growing mode and the mechanism together.

**In every row the effective coupling is the wall function itself.** It is H = (I + X)⁻¹ in the 4×4 model, 1/f′ = 1 − βR in the scalar block, 1/h′ = W in the repaired wall and 1/G₄ = W in the Horndeski action of `ROTATION.md`. A logarithmic action is a theory in which gravity switches off at a limiting curvature. That idea is due to Markov and Mukhanov, and the scale-dependent coupling of asymptotic safety is a current version of it.

### 4.3 A second de Sitter vacuum, on top of a hill (CHECKED)

The function Λ(λ) of #103 Theorem 1.6 and gravity #41 Theorem 2.2 is not one-to-one. It rises to its maximum (2 ln 2 − 1)/β at βλ = 1/2 and falls to −∞ at the wall. For Λ = 0 there is a second vacuum,

    Ric = λ*g,     βλ* = 0.7153,     W = 0.2847 I.

It is not a power series in β, so #102 Corollary 1.2 does not exclude it, and every Einstein space with this λ is an exact solution. This answers part of the first open item of #102 `THEOREM.md` section 7.

It does not give the de Sitter core the transcript wanted. Linearising the lapse constraint about de Sitter gives a scalar mode obeying δ̈ + 3Hδ̇ + m²δ = 0 with

    m² = (1 − 2βλ)/β   (Ricci block),     m² = (1 − 2βR)/(3β)   (scalar block).

Both reduce to the flat-space scalar masses at zero curvature, vanish where the two vacua merge, and are negative on the second vacuum. For the scalar block the second vacuum is exactly the maximum of the scalaron potential (e^χ − 1 − χ)e^{−2χ}/2β, which falls to zero at flat space on one side and at the wall on the other. The spin-2 mode remains on this branch, with m₂² = −2(1 − βλ)/β (HAND).

gravity #41 lists the nonlinear endpoint of the tachyonic branch as not given. This does not supply it, since the hill is in the scalar sector, but it identifies the two states between which the scalar sector can roll.

## 5. A divergence or an action

#103 and gravity #41 show that the transcript's printed action is, on shell, a true divergence, Tr Y − n − ln det Y, and that a divergence cannot begin with the Einstein–Hilbert term.

**The same split in the literature (KNOWN).** Jacobson's entanglement equilibrium, and the holographic derivations by Lashkari, Van Raamsdonk, Faulkner and co-authors, obtain the Einstein equation from the vanishing of the linear term of a relative entropy, the first law of entanglement. The quadratic remainder is Fisher information, which equals canonical energy. So the Einstein–Hilbert term is the linear term that a divergence must lack, and the divergence proper begins at ½Tr X².

**What the printed action is (HAND).** To leading order ½Tr X² is the squared norm of the trace-reversed Einstein equations in the affine-invariant metric on symmetric matrices. Its zeros are exactly the solutions of general relativity with the scalar field. For m = 0 the same set is stationary for the repaired action, by #102 Theorem 1. The two readings share the sector X = 0 and differ everywhere else.

**In Lorentzian signature the divergence is not bounded below (CHECKED).** Along the determinant-one path of rotations in #103 Theorem 1.9, Tr Y − 2 − ln det Y = 2 cos p − 2 ≤ 0. The property that makes it a divergence holds in Riemannian signature only.

## 6. The finite-resolution identities

### 6.1 A sharper error bound (HAND, CHECKED)

#103 section 3.1 and physics0 #25 Theorem 2.1 bound the one-step error of the coarse law by the hidden entropy,

    ‖Rμ‖₁ ≤ √(2 D(μ‖Πμ)),     R = πΦ − Φ_macro π.

physics0 #25 shows that the constant is sharp. The divergence can still be replaced by a smaller one. Let P be the partition and P ∨ Φ⁻¹P its one-step refinement, with cells B_i ∩ Φ⁻¹B_j, and let Π_∨ average over those cells. The block masses after one step depend on μ only through the masses of these cells, so

    Rμ = πΦ(Π_∨μ − Πμ),     ‖Rμ‖₁ ≤ √(2 D(Π_∨μ‖Πμ)).

By the chain rule (physics0 #25 Theorem 1.2), D(μ‖Πμ) = D(μ‖Π_∨μ) + D(Π_∨μ‖Πμ), so the new bound is never worse, and the part of the hidden entropy below the refinement does not count. On 300 random cases the two exact statements hold in rational arithmetic, and the refined divergence is on average 0.45 of the full one.

For a point mass, the full bound uses ln|block|. The refined one uses ln(|B_i|/|B_i ∩ Φ⁻¹B_j|), which is zero when the block maps into a single block. The coarse law is then exact although all the entropy is hidden.

The exact half, that the defect sees μ only through its averages over the refinement, is compiled in Lean (LEAN): `defect_refined`, `one_step_defect_refined` and `defect_blind_below_refinement` in [`lean/RefinedDefect.lean`](lean/RefinedDefect.lean), with no axioms. The file imports the package of #103 and is offered to it. The Pinsker step needs the logarithm and stays outside.

### 6.2 Many steps: where memory enters and where it does not (CHECKED)

Let X_t be the block at time t when the start is drawn from μ. The law P of the path X₀…X_T is the list of masses of the cells of P ∨ Φ⁻¹P ∨ … ∨ Φ^{−T}P. The coarse law is the Markov chain Q with kernel K(a, b) = |B_a ∩ Φ⁻¹B_b|/|B_a|, started from πμ.

**The one-step mismatch is a relative entropy of transition probabilities.** With ν = Φ^tμ,

    m_t = D(Π_∨ν‖Πν) = Σ_a P(X_t = a) · D( P(X_{t+1} | X_t = a) ‖ K(a, ·) ).

**The error of the coarse marginal has no memory term.** By the telescope identity of #103 (`defect_telescope` in its Lean package), and because K does not increase the ℓ¹ distance,

    ‖πΦ^Tμ − K^Tπμ‖₁ ≤ Σ_{t<T} √(2 m_t).

**Memory enters the law of paths, as a conditional mutual information.**

    D(P‖Q) = Σ_t m_t + Σ_t I(X_{t+1}; X₀…X_{t−1} | X_t),     ‖πΦ^Tμ − K^Tπμ‖₁ ≤ ‖P − Q‖₁ ≤ √(2 D(P‖Q)).

All of this holds on 300 random cases with T up to 4, the identities exactly. Memory is 72% of D(P‖Q) on average. Neither bound is always the better one: the second wins in 74 cases.

- **Memory can be large while the marginal is exact.** Four points on a ring, two blocks of neighbours, uniform law: every m_t is zero and the coarse marginal is exact at all times, but only 4 of the 8 two-step block paths occur. So for this start the coarse marginal is exact although the hidden part feeds back, PUQ ≠ 0. The condition of #103's `no_memory` is what makes the coarse law closed for every start; a given start can need less.
- **The second sum is the information-theoretic size of the Mori–Zwanzig memory term** of #103 section 3.2: the part of the next block that the past predicts and the present block does not.
- Both bounds depend on μ only through its averages over the T-step refinement. The growth of D(P‖Q) per step is the cross-entropy rate of the coarse law minus the entropy rate of the block process, and for a generating partition the latter is the Kolmogorov–Sinai entropy (KNOWN). That is the link to section 6 of physics0 #25.

This is the approximate form of strong lumpability for Markov chains, and it bears on the open problem of error bounds for Mori–Zwanzig closures in reduced models. Bounds of this kind are standard in information theory. No novelty is claimed.

### 6.3 Where the other identities sit (KNOWN)

| Result | Known as | Open question it touches |
|---|---|---|
| H(Πμ) − H(μ) = D(μ‖Πμ), and the chain rule | Observational entropy (Šafránek, Deutsch, Aguirre); relative entropy of coherence and of asymmetry, the quantum versions with Π a conditional expectation | Second-law statements for isolated quantum systems |
| Memory identity | Discrete-time Mori–Zwanzig, as in data-driven Koopman learning | Closures for reduced models |
| No arrow without an initial condition | Loschmidt and Zermelo; the Past Hypothesis | None new |
| Gradient flows do not oscillate | GENERIC and metriplectic dynamics | Whether gravity can be an entropic force and conservative (Visser; Carney and co-authors) |
| Squarefree flow | B-free systems (Sarnak, Peckner) | None new |
| Double-slit routes | Sorkin's third-order interference and its tests | Signalling in nonlinear extensions |

The gradient-flow result bears on the transcript's starting point. An equilibrium principle with a positive operator cannot give orbits; the reversible part is an input. That is the content of the long-running objection to entropic gravity.

## 7. The vortex theorems

- **#103 Theorem 3.5 and physics0 #25 Theorem 6.1 are Wallstrom's objection.** The Madelung equations hold for any winding, and integer circulation is a separate condition. Wallstrom raised this in 1994 against deriving the Schrödinger equation from hydrodynamic or stochastic mechanics, and it is still the standard test for such programmes.
- **#102 Theorem 3 and #103 Theorem 2.1 match the interior of hairy black holes.** Brihaye, Herdeiro and Radu argue that Kerr black holes with synchronised hair have no regular inner horizon, for the reason given in both packages: synchronisation cannot hold at both horizons.
- The Newtonian limit of the transcript's system is the Schrödinger–Poisson system of fuzzy dark matter, where quantised vortex lines with empty cores are studied (Hui and co-authors). That is where the vortex ideas have observational content.
- **Two notes on #102's `DIRAC.md`** (KNOWN, from memory).
  - Its section 1 is the Gordon decomposition: the current splits into a convection part and a magnetisation part, and g = 2 is the weight of the second. The fluid form of the Pauli and Dirac equations is due to Takabayasi, and to Bohm, Schiller and Tiomno.
  - `DIRAC.md` says that the spin of a Dirac fluid does not need the winding condition of physics0 #25. The condition does not disappear. It changes form. For a spinor fluid the velocity is not a gradient, and its curl is fixed by the spin texture, as in the Mermin–Ho relation for superfluid ³He-A. Takabayasi found that the fluid equations are equivalent to the wave equation only with that relation added. So Wallstrom's objection survives as a local condition linking vorticity and spin, in place of integer winding around empty cores.

## 8. What to do next, in order of expected value

1. **Whether the non-polynomial four-dimensional theories have twist modes of the form (†).** Theorem 3.4 of `ROTATION.md` answered most of the first item of the previous list. What is left is this, and the case with charge or crossing flux outside Lovelock-type theories.
2. **A negative steady flux** in the reduced system (section 2.8), ahead of the quantum term orda-aska plans to add.
3. **Quasinormal modes of the logarithmic wall in de Sitter space.** Section 2.7 uses the rates of general relativity as a stand-in. The spherical sector is well posed, so the ℓ = 0 rate can be computed.
4. **A scattering matter model in spherical symmetry.** The dust energy diverges at the Cauchy horizon while the geometry stays smooth. A scalar field in the same reduced system would show whether the decay of the coupling survives backscatter.
5. **Extend #102's spherical theorem** to exponential tails, to soft walls (section 2.5) and to a cosmological constant. The numerics say all three hold. orda-aska has marked the soft-wall proof as free.
6. **Whether Z on the horizon is dS/d(A/4) in general** (section 2.6). If so, the sum rule is a statement about temperature and entropy alone.
7. **The quantum version of section 6**, with Π a conditional expectation, and a Lean proof of the telescope bound from `orbit_telescope` in #103.
8. **The r⁻⁴ coefficient** against arXiv:2602.13694 (section 3).

orda-aska has finished the Dirac field and torsion, and is on the quantum energy of the vacuum.

## 9. Reproduction, sources and limits

```bash
python3 -m pip install "sympy==1.14.0" numpy
python3 -I -B check_connections.py      # about 15 s, 36 checks
python3 -I -B regularity_ladder.py      # about 2 min on 4 cores, five tests
```

The Lean file needs the package of continuum #103. From a checkout of that branch at `59ac112`, with Lean 4.36.0:

```bash
cd studies/entropic-madelung-equilibrium/analysis/lean4
cp <this folder>/lean/RefinedDefect.lean EntropicMadelung/
lake build --wfail EntropicMadelung.RefinedDefect
```

It builds with no warnings, passes `leanchecker --fresh`, and its five theorems use no axioms.

`regularity_ladder.py` uses the integration scheme of `inner_horizon.py` from continuum #102 with other wall functions and flux laws. The Python files do not depend on the other branches, and no path collides with them.

**Limits.**

- Sections 2.3 to 2.5 and the tables in 2.7 and 2.8 are numerical, at one set of parameters and one resolution, on the last outgoing ray. The Hölder statement in 2.3 and the reading in 2.9 are derived from #102's estimates and inherit their status.
- Sections 2.4, 2.5, 2.7 and 2.8 are outside the hypotheses of #102's theorem. In 2.5 the charge is added by analogy with #102's general relativity run, assuming a minimally coupled Maxwell field.
- The spin-2 mass on the second vacuum (4.3) and the Palatini reduction for m ≠ 0 are not machine-checked. For m ≠ 0 the Palatini metric equation still forces X to be a multiple of the identity, now depending on the density, which suggests general relativity with a modified scalar potential.
- The rotating statement in section 3 is about the Kerr background, which is not a solution of the three-block theory.
- The sum rule of section 2.6 is derived by hand from (‡) of #102 and inherits the assumptions of its Theorem 3.4. Only the Lovelock-type form is machine-checked.
- Section 2.7 takes decay rates from general relativity. They were not computed in this theory.
- The bounds of section 6.2 are checked on random finite cases with at most four steps. Only the one-step identity is in Lean.

**Sources.** arXiv was not reachable from this environment. The first group was confirmed on 2026-12-29 through search summaries of abstracts. The second group is cited from memory and was not re-read. All of them need checking against the text before publication.

Confirmed through search summaries:

- Bueno, Cano, Hennigar, *Regular black holes from pure gravity*, [arXiv:2403.04827](https://arxiv.org/abs/2403.04827). Whether the static metric of #102 appears there could not be confirmed.
- Bueno, Cano, Hennigar, Murcia, *Regular black hole formation in four-dimensional non-polynomial gravities*, [arXiv:2509.19016](https://arxiv.org/abs/2509.19016)
- Borissova, Carballo-Rubio, *Regular black holes from pure gravity in four dimensions*, [arXiv:2602.16773](https://arxiv.org/abs/2602.16773)
- Borissova, Magueijo, on non-singular cosmologies in these theories, [arXiv:2603.17654](https://arxiv.org/abs/2603.17654)
- Di Filippo, Kolář, Kubizňák, *Inner-extremal regular black holes from pure gravity*, [arXiv:2404.07058](https://arxiv.org/abs/2404.07058)
- Carballo-Rubio et al., *Regular black holes without mass inflation instability*, [arXiv:2205.13556](https://arxiv.org/abs/2205.13556)
- Frolov, Zelnikov, on mass inflation with thin shells in quasi-topological gravity, [arXiv:2601.01861](https://arxiv.org/abs/2601.01861)
- Di Filippo, Kubizňák, Srinivasan, *Mass inflation and thin shells in quasi-topological gravity*, [arXiv:2604.27980](https://arxiv.org/abs/2604.27980)
- Bonanno, Khosravi, Saueressig, *Regular black holes with stable cores*, [arXiv:2010.04226](https://arxiv.org/abs/2010.04226)
- Pereira, *Vacuum Gravity from Entropy: Stability, Spectra, and Exact Waves*, [arXiv:2607.18518](https://arxiv.org/abs/2607.18518)
- Brihaye, Herdeiro, Radu, *Inside black holes with synchronized hair*, [arXiv:1605.08901](https://arxiv.org/abs/1605.08901)
- Cardoso et al., *Quasinormal modes and strong cosmic censorship*, [arXiv:1711.10502](https://arxiv.org/abs/1711.10502)

Cited by the other packages and not checked here: Barceló et al., [arXiv:2011.07331](https://arxiv.org/abs/2011.07331); Finster, Kamran, Smoller, Yau, [arXiv:gr-qc/9905047](https://arxiv.org/abs/gr-qc/9905047); Herdeiro, Perapechka, Radu, Shnir, [arXiv:2111.14475](https://arxiv.org/abs/2111.14475); Gohar, [arXiv:2610.19106](https://arxiv.org/abs/2610.19106); Fernandes, [arXiv:2504.07692](https://arxiv.org/abs/2504.07692); Takahashi and Soda, [arXiv:1008.1385](https://arxiv.org/abs/1008.1385); Peng, Tao, Zhu, Cai, [arXiv:2611.06460](https://arxiv.org/abs/2611.06460).

From memory:

- Deser and Gibbons (1998) on Born–Infeld–Einstein actions; Bañados and Ferreira (2010) on Eddington-inspired Born–Infeld gravity; Stelle (1977) on quadratic gravity
- Markov and Mukhanov (1985) on a limiting curvature from a vanishing coupling
- Poisson and Israel (1990) and Ori (1991) on mass inflation; Christodoulou's formulation of strong cosmic censorship
- Jacobson (1995, 2015); Lashkari, McDermott, Van Raamsdonk (2013); Faulkner et al. (2013); Lashkari and Van Raamsdonk (2015)
- Šafránek, Deutsch, Aguirre (2019) on observational entropy; Baumgratz, Cramer, Plenio (2014) on coherence
- Kemeny and Snell on lumpable Markov chains; Geiger and Temmel (2014) on lumpings and relative entropy rates
- Takabayasi (1957) and Bohm, Schiller, Tiomno (1955) on spinor fluids; Mermin and Ho (1976) on circulation and texture
- Brady, Chambers, Krivan, Laguna (1997) on the decay of fields in Schwarzschild–de Sitter space
- Hollands, Wald, Zahn (2020) on the quantum stress tensor at the Cauchy horizon; Zilberman, Casals, Ori, Ottewill (2022) on its sign in Reissner–Nordström
- Grmela and Öttinger (1997) on GENERIC; Visser (2011) on conservative entropic forces; Carney et al. (2025) on entropic forces in quantum mechanics
- Wallstrom (1994); Sorkin (1994); Hui et al. (2021) on vortices in light dark matter
