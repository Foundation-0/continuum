# Independent peer audit, wave 2: horizon sum rules, steady flux, Dirac and torsion, coarse-graining

Zero-shared-code audit of the rotation PR (#102) at `3074709f` and the connections PR (#104) at `c0f35dab`, with new results. Ships as Commit #6 on #103. Not peer reviewed. No priority is claimed for anything marked NEW_THEOREM: the label means proved here and not in the audited texts.

Evidence labels: EXACT (symbolic or rational arithmetic in a script), NUM (numerical, with a grid or precision check), HAND (written proof, not machine-checked), TEXT (read only). Check numbers such as `sum 4c` refer to the four scripts in this directory. No Lean tool, GPU, `git push` or `gh` was used for the checks.

## 0. What matters most

1. Open question on Z: the answer is no in general. On a regular horizon Z is the derivative of the Wald entropy by A/4 with the other horizon fields held fixed. It equals the total dS/d(A/4) exactly when no entropy changes through those fields. An f(R) vacuum black hole with Z > 0 gives dS/d(A/4) = (3/2) Z.

2. The connections PR §2.8 needs a correction. With steady positive flux the regular coordinate V does run to infinity, but the affine length stays finite. The Cauchy horizon is not pushed to infinite affine distance. The parallel-frame tidal curvature also grows for 1/4 < L < 1.

3. Negative flux gives blow-up in finite advanced time. W grows without bound at finite radius, at a time given in closed form. It is tied to the one-sided logarithm: a wall bounded on both sides stays regular.

4. The many-step coarse-graining bound can be replaced by a sharp one: error <= sqrt(2 Σ m_t). It is never worse than either bound in the connections PR, and the constant cannot be improved.

5. Extreme Kerr is a real exception to the norm version of the Dirac theorem. An explicit square-integrable stationary state exists. It is not smooth at the horizon, so the rotation PR theorem as worded still stands.

6. The printed 0.28 of the de Sitter window is slightly exceeded: the maximum at M = 1.6√β is 0.28527572. The conclusion (below 1/2) is safe.

## 1. Claim ledger

| # | Claim | Verdict | Evidence |
|---|---|---|---|
| 1.1 | (‡) of the rotation PR Theorem 3.4, sign and factor 2 | CONFIRMED | EXACT for F(φ)R and f(R) (`sum 1a–1c`) |
| 1.2 | Connections PR §2.6 sum rule | CONFIRMED | EXACT boundary terms, NUM to 1e-20 (`sum 2a, 2b`) |
| 1.3 | An extremal horizon contributes 0, the other term remains | CONFIRMED | EXACT for double and triple zeros (`sum 2a`) |
| 1.4 | De Sitter extension, r₊ < r_c | CONFIRMED, sign flips | §2.1 |
| 1.5 | Z = dS_Wald/d(A/4) for Lovelock-type theories | CONFIRMED | EXACT (`sum 3d`) |
| 1.6 | The same in the general setting of Theorem 3.4 | FALSIFIED | two exact counterexamples (`sum 4a–4g`) |
| 1.7 | dS_Wald/d(A/4) is the local density −2π E ε̂ε̂ | FALSIFIED as an identity; normalisation is −8π | EXACT (`sum 5a, 5b`) |
| 1.8 | Z_H = ∂S_Wald/∂(A/4) at fixed horizon fields | NEW_THEOREM | §2.2, EXACT algebra + HAND |
| 1.9 | Sum rule with T·S for any covariant L, and with rotation | NEW_THEOREM (method is known) | §2.4 (`sum 6a–6e`) |
| 2.1 | μ₀ = κ₋r₋³/2β, independent of L | CONFIRMED_WITH_QUALIFICATIONS: limit Lv → 0 only | EXACT + NUM (`flux 0a, 1b`) |
| 2.2 | dv/dV saturates at 2μ₀/L | CONFIRMED_WITH_QUALIFICATIONS: drifts to 1/L | NUM (`flux 1e`) |
| 2.3 | Cauchy horizon at infinite affine distance | FALSIFIED | NUM, two grids (`flux 1c, 1e`) |
| 2.4 | W and R_VV decay at the rate cκ | CONFIRMED_WITH_QUALIFICATIONS: early time; not frame independent | `flux 1b, 0d, 1e` |
| 2.5 | C < 0: the mass falls and W grows | CONFIRMED, and completed by a blow-up law | `flux 2a–2f` |
| 2.6 | 4κ_c/κ₋ ≤ 0.28 for M ≥ 1.6√β | FALSIFIED as printed; 0.2853 holds on the masses tested | `flux 3c, 3e` |
| 2.7 | Those cases lie in the bounded window (< 1/2) | CONFIRMED, already from M = 1.27546√β | NUM (`flux 3d`) |
| 3.1 | DIRAC.md §3 theorem | CONFIRMED | EXACT + HAND (`dirac 1a–1c`) |
| 3.2 | \|R₁\|² − \|R₂\|² constant "for any Δ" | CONFIRMED_WITH_QUALIFICATIONS: Δ > 0 only | EXACT (`dirac 1b`) |
| 3.3 | Exponents 0 and −1/2 + 2iK/Δ′ | CONFIRMED | EXACT (`dirac 1c`) |
| 3.4 | Sequence argument for \|ω\| ≥ m; norm can replace smoothness | CONFIRMED for a simple root | HAND |
| 3.5 | "The proof does not apply to an extremal hole" | CONFIRMED; the result extends if K(r₊) ≠ 0 and fails in norm if K(r₊) = 0 | §4.2 (`dirac 2a–2d`) |
| 3.6 | Wallstrom condition survives "as a local condition … in place of integer winding" | CONFIRMED_WITH_QUALIFICATIONS: an integer condition remains on loops that do not contract | §4.3 (`dirac 3c, 3f`) |
| 3.7 | Obstruction theorem under the Hopf lift | NEW_THEOREM (assembled from known parts) | §4.3 |
| 3.8 | TORSION.md coefficients, signs, theorem | CONFIRMED | EXACT + NUM (`dirac 4a–4g`) |
| 4.1 | Connections PR §6.2 identities and both bounds | CONFIRMED | EXACT, 400 cases (`coarse 1b, 1c`) |
| 4.2 | "Neither bound is always the better one" | CONFIRMED, but superseded | `coarse 1e` |
| 4.3 | error ≤ √(2 Σ m_t), sharp | NEW_THEOREM | §5.1 (`coarse 1a–1d, 2a`) |
| 4.4 | RefinedDefect.lean: five theorems, axiom-free, non-vacuous | PARTIAL: text-consistent; not rebuilt | §5.3 |

## 2. Horizon sum rule and the meaning of Z

Setting: ds² = −A dt² + dr²/B + r²dΩ², κ = ½√(B/A)\|A′\| at a horizon.

### 2.1 Derivation

For L = F(φ)R + scalar terms (f(R) included, F = f_R), with field equations E_ab, off shell:

    (√(B/A) F r⁴ (A/r²)′)′ + 2√(A/B) F = 2r²√(A/B) (E^ϑ_ϑ − E^t_t).

So (‡) is the difference of two background equations, with Z = 𝒢^t_t = F. The twist equation of the same theory has the form (†) with the same Z for every angular eigenvalue. The relabelling φ → φ + vt is the case λ = −2.

At a simple zero of A the bracket is √(B/A) Z r² A′ = ±2κZr². At a double or higher zero it is 0. Integrating (‡):

| Region | Sign of A | Result |
|---|---|---|
| (r₋, r₊) | negative | ∫√(A/B)(−𝒢^t_t)dr = κ₊Z₊r₊² + κ₋Z₋r₋² |
| (r₊, r_c) | positive | ∫√(A/B)(+𝒢^t_t)dr = κ₊Z₊r₊² + κ_cZ_cr_c² |
| (r₋, r_c) | both | ∫√(A/B)(+𝒢^t_t)dr = κ_cZ_cr_c² − κ₋Z₋r₋² |

Needed: (‡), Z finite at the horizons, A/B finite and positive there. Z > 0 is needed for the sign conclusion only.

Logarithmic wall, β = 1, M = 2, Λ = 0.02, horizons 1.01044690128, 4.48697218412, 9.2888249647:

| Integral | Integral side | Horizon side |
|---|---|---|
| (r₋, r₊) | 44.3987419415346644 | 44.3987419415346644 |
| (r₊, r_c) | 4.67625556073447987 | 4.67625556073447987 |

### 2.2 Theorem on Z

Hypotheses. The reduced two-dimensional theory is second order, L₂ = Y(ρ, φ_I)R₂ + (two-derivative terms) + U. The horizon is a regular bifurcate one, and the fields φ_I are regular there, so their gradients vanish on it.

Statement. S_Wald = 4πY on the horizon, and

    Z_H = ∂S_Wald/∂(A/4) at fixed φ_I,
    dS_Wald/d(A/4) = Z_H + Σ_I (∂S_Wald/∂φ_I) dφ_I^H/d(A/4)    along a family of solutions.

Proof. In the ρ equation A″ appears with the coefficient −√(B/A) ∂_ρY, and it does not appear in the A equation (`sum 3a`). (‡) is a combination of these equations and carries A″ with the coefficient √(B/A) Z r². Matching gives Z = (2/r)∂_rY = ∂(4πY)/∂(πr²) (`sum 3b`). The chain rule gives the second line.

So Z_H = dS_Wald/d(A/4) exactly when Σ_I (∂_I S) dφ_I^H = 0 along the family. This covers general relativity with minimally coupled scalars and f(R) with the same horizon curvature R_H along the family. Lovelock-type walls are covered separately, by dM = T dS with dS/d(A/4) = h′(1/r₊²) = Z (`sum 3d`).

Limit (HAND). In the four-dimensional Horndeski form of the wall, the spherical scalar has (∇φ)² → 1/r² at the horizon in the static gauge. It is not regular in the sense above, so the theorem does not apply to that form directly. The Lovelock argument does.

### 2.3 Counterexamples

(a) Pure metric theory, vacuum, Z > 0 throughout. f(R) = 2a√(R − α), with

    A = B = ½(1 − αr²/6 − 2q/r²),   R = α + 1/r²,   Z = f_R = ar,   S = πar³.

Along the family in q, at fixed a and α, dS/d(A/4) = (3/2) Z_H on both horizons. For a = 1, α = 1/10, q = 2:

| Quantity | Value |
|---|---|
| r₊, r_c | 2.07594191697883, 7.46260444867141 |
| κ₊, κ_c | 0.206255490959, 0.0573760035432 |
| ∫𝒢^t_t dr | 25.6904651573302580 |
| κ₊Z₊r₊² + κ_cZ_cr_c² | 25.6904651573302580 |

Putting dS/d(A/4) in place of Z breaks the sum rule by the factor 3/2. Caveat: f_RR < 0 here, so this is a counterexample to the identity, not a physically preferred theory.

(b) Conformally coupled scalar. f = (1 − M/r)² − r²/ℓ². On the horizon Z_H = ℓ(2r − ℓ)/r², S = πℓ(2r − ℓ), dS/d(A/4) = ℓ/r, and dM = T dS holds exactly. The two agree only at r = ℓ. Caveat: Z₊ < 0 on the event horizon.

### 2.4 The Wald density, and what to use for higher-derivative theories

With E = ∂L/∂R_abcd the density normalised to 1 in general relativity is σ = −8π E ε̂ε̂. The factor −2π in the question gives 1/4. For L = [R + αR² + βRic² + γRiem²]/16π:

    σ = 1 + 2αR + β(R^0_0 + R^1_1) + 4γR^{01}_{01}.

σ, Z and dS/d(A/4) are three different things. For f(R) and scalar-tensor theories σ = Z, which differs from dS/d(A/4). For the four-dimensional Gauss-Bonnet term σ = 1 + 2γR_H, while Z = dS/d(A/4) = 1, because the term is topological.

On Kerr σ depends on the angle: σ = 1 + 2γR_H(ϑ) with R_H = 2(r₊² + a²)(r₊² − 3a²cos²ϑ)/(r₊² + a²cos²ϑ)³. It is not constant on the horizon, and R_H is negative at the poles for r₊² < 3a².

Generic Ric² or Riem² theories have higher-derivative twist modes, not of the form (†). Z is not defined there.

The relabelling proof does not extend to a rotating background, because g_tφ is already non-zero at zeroth order.

What does hold in every covariant theory uses S itself. The reduced action is invariant under A → s⁻⁴A, ρ → sρ, k → s²k, with k the curvature of the spheres. On a bifurcate horizon its Noether charge is proportional to T S, which gives

    T₊S₊ + T_cS_c = +∫ k ∂L₂/∂k dr   (A > 0),
    T₊S₊ + T₋S₋ = −∫ k ∂L₂/∂k dr   (A < 0),
    T₊S₊ + T₋S₋ = (Ω₋ − Ω₊)J + bulk term   (rotating).

Checked exactly for Schwarzschild-de Sitter in the full quadratic theory, and to 1e-24 for case (a). For Kerr both sides are (r₊ − r₋)/2. For the Gauss-Bonnet shift on Kerr (a = 3/5) both sides are 4.444444444444444. Scaling-charge arguments of this kind are established in the literature.

## 3. Steady flux and the de Sitter window

Double-null system with F = r²(1 − W)/β − 1 between the horizons and W = e^{−2βM/r³}. Here r_v = −F/2a, M_v = La, a = 1 on the first ray, and p = −r_u. K is the outgoing flux.

### 3.1 The law for both signs

On a thin layer behind the first ray r is constant, a = F/F₀ and F₀ = 2W₋L/(κr₋). At the horizon r²(1 − W₋) = β, so M_v = μ₀(1 − W/W₋) with μ₀ = κr₋³/2β, and

    d/dv (W₋/W) = κ(W₋/W − 1),    W₋/W = 1 + c e^{κv}.

L cancels, sign included. Only the sign of c remembers it: c > 0 saturates, c < 0 blows up at v* = κ⁻¹ ln(1/\|c\|).

For a general wall h(ψ) the same step gives y′ = κ(ψ(y) − ψ₋)/ψ′(y₋), where y = h(ψ) = 2M/r³:

| Wall | C > 0 | C < 0 |
|---|---|---|
| logarithm (bounded on one side) | linear growth of M | blow-up in finite v |
| bounded on both sides (artanh) | linear growth | regular linear fall |
| none (general relativity) | exponential | exponential |
| ψ ~ y^{1−σ} | M ~ v^{1/σ} | depends on the other side |

### 3.2 C > 0

| L | v | M_v (NUM) | μ₀(M₀(v)) | static μ₀ | d ln W/dv ÷ κ | −c of the connections PR |
|---|---|---|---|---|---|---|
| 1e-5 | 200 | 0.36095965 | 0.36096960 | 0.36026017 | −1.013514 | −1.010889 |
| 1e-4 | 200 | 0.36706429 | 0.36715568 | 0.36026017 | −1.044628 | −1.019092 |
| 1e-3 | 200 | 0.41361885 | 0.41407187 | 0.36026017 | −1.267715 | −1.075005 |
| 1e-2 | 200 | 0.49873831 | 0.49878587 | 0.36026017 | −1.579319 | −1.139688 |

(β = 0.5, m = 1, r₋ = 0.738679354, κ = 0.893816495.)

Hidden approximation. The first-ray mass is M₀ = m + Lv, not constant. The accurate form is M_v = μ₀(M₀(v))(1 + c₁L), with c₁ in closed form (`flux 0g`). That explains the factors 1.0018 and 1.0178 in the connections PR. Finite β enters only through r₋(M₀) and κ(M₀), and μ₀ → 1/2 for every β as M₀ → ∞.

Late time. a → max(1, 1/2L), so dv/dV → 1/L for L < 1/2, not 2μ₀(m)/L.

Affine distance. With the affine parameter dλ = (2p/a)dv = 4p dV, p decays exponentially, d ln p/dv → −1/(a√β). The affine length converges: 0.039062, 0.037008, 0.035423, 0.034357, 0.032092, 0.030367 for L = 0.02, 0.1, 0.2, 0.3, 0.7, 1.5. V is not affine along outgoing rays, which is the slip in the connections PR.

Curvature. In a parallel frame ln R(k,k) has the rate (4L − 1)/√β for L < 1/2 and (2 − 2L)/√β above. It decays only for L < 1/4 or L > 1. The measured rates agree to 1e-4 (for example −0.59999 and +0.60000 at L = 0.1 and 0.7).

So steady flux weakens the blueshift. It does not remove it in an affine frame, and the question of extension past the Cauchy horizon stays open in this regime.

### 3.3 C < 0, L = −ℓ

    v* − v₀ = κ⁻¹ ln[ κ r₋⁴ p₀ / (2β W₋ K ℓ (u − u₀)) ] + O(ℓ),     W → ∞ at r ≈ r₋.

| ℓ | u − u₀ | v* at h = 0.1 | 0.05 | 0.025 | Formula |
|---|---|---|---|---|---|
| 1e-6 | 1e-3 | 25.24788 | 25.25431 | 25.25543 | 25.25532 |
| 1e-6 | 1e-1 | 20.08918 | 20.09524 | 20.09642 | 20.10307 |
| 1e-5 | 1e-3 | 22.67399 | 22.68052 | 22.68164 | 22.67919 |
| 1e-4 | 1e-3 | 20.11594 | 20.12174 | 20.12284 | 20.10307 |
| 1e-3 | 1e-1 | 12.41568 | 12.42179 | 12.42283 | 12.37469 |

The last grid halving changes v* by at most 1.2e-3. The gap to the formula shrinks with ℓ, as expected of a leading-order law.

Phase portrait. W₋/W = 1 is the only fixed point of the frozen law, and it repels at the rate κ. The side c > 0 runs to W = 0 with linear mass growth. The side c < 0 reaches W = ∞ in finite v.

Nature of the singularity. dv*/du < 0, so it is spacelike. It lies at finite radius and finite affine length (about 0.045).

Inner horizon. It moves outwards at ℓW₋/(κr₋): 1.342487e-4 for ℓ = 1e-3 against 1.332273e-4 for the first ray.

Merger. With Λ = 0 the horizons merge when the first-ray mass falls to M_ext = 0.978377935√β. The ray then escapes after 2.33811·(\|F_rr\|Wℓ/4r)^{−1/3}, where 2.33811 is the first zero of Ai. Measured over predicted: 1.06335, 1.02634, 1.00821, 1.00230 for ℓ = 1e-4, 1e-6, 1e-8, 1e-10.

Which comes first. Below a threshold flux the ray hits the singularity. Above it the horizons merge and the ray escapes (followed to v = 80). The threshold lies in [0.02094, 0.02148] for u − u₀ = 1e-3 and in [0.04828, 0.04883] for 1e-1, the same on two grids. The simple first-ray criterion (0.01930, 0.03968) is good to 25 per cent.

No bounce occurs with the logarithmic wall in the runs made. With the artanh wall the fall is regular: M_v = −2.597541 against a predicted −2.607581.

Limits. This is prescribed null dust that violates the null energy condition, in the reduced spherical model. It is not a semiclassical calculation with a state-dependent flux.

### 3.4 De Sitter window (β = 1)

Degenerate horizons lie on the exact curve

    M = r³/(3(r² − 1)),    Λ = 3[ −ln(1 − 1/r²) − 2/(3(r² − 1)) ].

r < √3 is the extremal branch and r > √3 the Nariai branch. They meet in a cusp at M = √3/2 = 0.866025403784, Λ = 3 ln(3/2) − 1 = 0.216395324324.

| M/√β | Λ_Nariai·β | max over Λ of 4κ_c/κ₋ | at Λβ |
|---|---|---|---|
| 1 | 0.139117977751 | 2.0353891983 | 0.0391951458 |
| 1.1 | 0.109163100474 | 0.9092407466 | 0.0464669591 |
| 1.3 | 0.073718777180 | 0.4717467434 | 0.0345437585 |
| 1.6 | 0.046614732549 | 0.2852757203 | 0.0225640763 |
| 2 | 0.029030134147 | 0.1932744069 | 0.0142547274 |
| 5 | 0.004474430702 | 0.0667880659 | 0.0022315480 |
| 30 | 0.000123479660 | 0.0111114541 | 0.0000617355 |

Witness at M = 1.6: r₋ = 1.02688651358, r_c = 9.40647005598. The 40-point grid of the connections PR gives 0.28491749, which was printed as 0.28.

The maximum falls with M at every mass tested, and tends to √β/(3M), from the Schwarzschild-de Sitter bound κ_cM ≤ 1/12. Monotonicity between the tested masses is numerical, not proved.

The ratio is below 1/2 for every Λ from M = 1.2754553√β on. It diverges on the extremal branch, where κ₋ → 0. The three values 2.15, 0.59, 0.30 of the connections PR at βΛ = 0.001 are reproduced.

## 4. Dirac field, circulation, torsion

### 4.1 DIRAC.md §3

In components regular at the horizon, ρ₁ = R₁e^{i∫K/Δ} and ρ₂ = R₂e^{i∫K/Δ}/√Δ:

    ρ₁′ = (λ + imr)ρ₂,    Δρ₂′ = (2iK − Δ′/2)ρ₂ + (λ − imr)ρ₁,    exponents 0 and −1/2 + 2iK/Δ′.

| Edge case | Result |
|---|---|
| Between the horizons (Δ < 0) | \|R₁\|² + \|R₂\|² is conserved, not the difference. The extension to r₋ is then immediate |
| K(r₊) = 0, simple root | No change. The singular branch still has \|ρ₂\|² ~ 1/(r − r₊) |
| Superradiant band, K(r₊) < 0 | No change. The flux is a density and has no factor K |
| \|ω\| ≥ m, and ω = ±m | The norm gives a sequence r_n → ∞ on which \|R₁\|² + \|R₂\|² → 0, so the constant flux is 0 |
| No condition at the horizon | The theorem fails: for \|ω\| < m a decaying outer solution exists for any ω, with \|R₁\| = \|R₂\| ≠ 0 at r₊ (`dirac 1d`) |
| Square-integrable down to r₊, simple root | Enough in place of smoothness: the singular branch has a logarithmically divergent norm |

### 4.2 Extremal horizon, Δ ≈ c(r − r₊)²

K(r₊) ≠ 0: the theorem extends. The coupling 1/√Δ is not integrable, but it oscillates like e^{2i∫K/Δ}. One change of variable makes the coefficients bounded, so the limits at r₊ exist and the same argument applies (`dirac 2a`).

K(r₊) = 0: it fails in the norm version. The exponents are ±ν with ν² = (λ² + m²r₊²)/c − K′(r₊)²/c². The norm needs ν > 1/2.

Extreme Kerr with ω = n/(2M) has the exact radial state

    R = x^ν e^{−qx} (1, (ω + iq)/m),   x = r − M,   q² = m² − ω²,   ν = M(2ω² − m²)/q,   if λ = Mωm/q.

Solving the angular equation together with that condition, for M = a = 1, n = 1/2, ω = 1/4:

| mM | λ | qM | ν |
|---|---|---|---|
| 0.265393583771 | 0.744888130763 | 0.089071625 | 0.612610873 |

The complete four-component field satisfies the Dirac equation in the Kerr frame with a residual below 1e-9, using spin coefficients computed independently of the separation (`dirac 2d`). The joint condition also has a root at mM = 0.259340911323, which belongs to the other frame orientation. It fails this test and is discarded.

At the horizon ρ₂ ~ x^{ν−1+2iMω}, which is not smooth. The C^∞ hypothesis therefore excludes this state and the norm hypothesis does not. Two papers disagree on whether such states exist (read in summary only). The witness supports existence in the norm sense. It says nothing about either proof.

### 4.3 The Wallstrom-Mermin-Ho-Takabayasi theorem

Let U ⊂ ℝ³ be open and connected, ρ > 0, ℓ: U → S² and v smooth.

Scalar. (ρ, v) comes from a wave ψ: U → ℂ∖0 if and only if ∇×v = 0 and ∮v·dl ∈ (2πħ/m)ℤ on every loop.

Spin 1/2. (ρ, ℓ, v) comes from ψ: U → ℂ²∖0, with ψ†σψ = ρℓ and v = (ħ/m) Im(ψ†∇ψ)/ρ, if and only if

    (a)  ∇×v = (ħ/4m) ε_ijk ℓ_i ∇ℓ_j × ∇ℓ_k,
    (b)  (m/ħ)∮_γ v·dl − hol_ℓ(γ) ∈ 2πℤ on every loop γ,

where hol_ℓ(γ) is the holonomy of the Hopf connection along ℓ∘γ, equal to half the solid angle swept by ℓ, modulo 2π. ψ is unique up to a constant phase.

Proof. Unit spinors over ℓ form the pullback of the Hopf bundle S³ → S², a U(1) bundle with connection 𝒜 = Im(ψ†dψ). A section s with s*𝒜 = (m/ħ)v is a parallel section for the difference of the two connections. It exists exactly when that difference has trivial holonomy on every loop.

On small loops this says the curvatures agree. The curvature of 𝒜 is half the area form of S², which is (a) (`dirac 3c`). Once (a) holds, the holonomy depends only on the class of γ in H₁(U), and (b) is what remains. Two solutions differ by a constant.

| | Scalar | Spin 1/2 |
|---|---|---|
| Local condition | zero vorticity | vorticity fixed by the texture |
| Loops that contract in U | nothing more | (b) follows from (a) by Stokes |
| Loops that do not contract | integer | integer, shifted by half the solid angle |
| Closed surfaces | nothing | ℓ has degree 0 automatically. A hedgehog forces a node |
| Vortex core | needs a zero of ψ | can be filled by texture, since π₁(S³) = 0. Circulation 2π sin²(ϑ/2)·ħ/m takes every value |

Correction to the connections PR: the local relation is not enough by itself. With ℓ constant and v = (αħ/m)∇φ off an axis, both sides of (a) vanish for every α, but a spinor exists only for integer α (`dirac 3f`). On a simply connected region (a) alone suffices, and there the phrase "in place of integer winding" is right.

The ℤ₂ condition appears only if the data are a full frame (SO(3)) instead of (ρ, ℓ, v). The frame turns by twice the phase, so α = 1/2 is allowed for the frame and not for the spinor. The obstruction is a class in H¹(U; ℤ₂).

Coefficient. For spin 1/2 and wave mass m it is ħ/4m, not ħ/2m. In general it is sħ/2m for a fully polarised spin s, so ħ/2m belongs to spin 1 (`dirac 3d`). For ³He-A the pair has mass 2m₃, so the spin-1 formula gives the familiar ħ/4m₃.

More components. For ψ ∈ ℂⁿ the vorticity is the Fubini-Study form of the direction in ℂPⁿ⁻¹ (exact for n = 1 to 4). For a four-component Dirac field (ρ, ℓ, v) is therefore not a complete set of data. The theorem above is for the two-component field.

Scope. This is a statement at one instant. That the fluid equations preserve (a) and (b) in time was not checked here.

### 4.4 TORSION.md

The contact coefficient −(3/16)κ_G, the pressure ∓(3/8)κ_G\|j₁·j₂\|, \|λ\| = 3/(2ω₁ω₂), the two flux laws and the sign of (rp)_v for r < Q are all confirmed (`dirac 4a–4e`). Own integration with M = 1, Q² = 0.9, L₀ = v⁻⁴, to v = 64:

| λ | L/L₀ − 1 | K/K₀ − 1 | Growth rate of M_v | κ − P d ln v/dv |
|---|---|---|---|---|
| 0 | 0 | 0 | 0.61180 | 0.61182 |
| 1000 | 2.3085e-5 | 1.2491e-2 | 0.61182 | 0.61182 |
| −1000 | −2.3083e-5 | −1.2484e-2 | 0.61179 | 0.61182 |

Tightness. The bound \|L − L₀\| ≤ C\|λ\|L₀v^{−P}(u − u₀) has the sharp power. The local slope is −4.1739 near v = 44 and −4.1172 near v = 60, and extrapolates to −3.963 against −4. The K bound is of the right order, because the shift tends to a constant. The effect on M is odd in λ: a finite rescaling, not a change of rate. No counterexample was found.

## 5. Coarse-graining

### 5.1 One sharp bound

Theorem. With m_t as in the connections PR §6.2,

    ‖πΦ^Tμ − K^Tπμ‖₁ ≤ √(2 Σ_{t<T} m_t).

Proof. Let P be the true path law and P̃ the Markov chain with the start πμ and the true one-step laws P(X_{t+1} \| X_t). By induction P̃ has the true block marginal at every time. The chain rule gives D(P̃‖Q) = Σ_t m_t, with no memory term. Passing to the marginal at time T does not increase relative entropy, and Pinsker's inequality finishes the proof.

Against the connections PR. It is at most Σ√(2m_t) and at most √(2D(P‖Q)). It is strictly below both in 372 of 388 cases, with a mean ratio of 0.656 to the better one.

Meaning of the memory term. Σ_t I(X_{t+1}; X₀…X_{t−1} \| X_t) = D(P‖P̃), the distance of the path law from its own Markov version (exact).

### 5.2 Sharpness

Region t has mass s_t and keeps a hidden bias ε until time t, then splits. The error is exactly 2ε, m_t = s_tD exactly for any chosen shares, and error²/(2Σm_t) = 1 − 2ε²/3 + O(ε⁴).

| T | ε = 1/10 | ε = 1/1000 | Ratio of the error to Σ√(2m_t), ε = 1/1000 |
|---|---|---|---|
| 1 | 0.993269923295 | 0.999999333333 | 1.000000 |
| 2 | 0.993269923295 | 0.999999333333 | 0.707107 |
| 4 | 0.993269923295 | 0.999999333333 | 0.500000 |
| 6 | 0.993269923295 | 0.999999333333 | 0.408248 |

The constant is therefore sharp for every T and every profile of m_t, while the sum of square roots loses up to √T. Controls: the four-point ring has error 0 and bound 0, and the tempting bound √(2 max m_t) is false.

### 5.3 RefinedDefect.lean (text only)

| Theorem | Hypotheses |
|---|---|
| `avg_congr (b) (i) {u u'} (h : ∀ j, u j = u' j)` | satisfiable |
| `next_block_resolved {σ} (hσ : ∀ i j, c i = c j → b (σ i) = b (σ j)) (k)` | satisfiable |
| `defect_refined (hc : ∀ i, mass w c i ≠ 0) {g} (hg : Resolved c g) (f)` | satisfiable |
| `one_step_defect_refined (hc) {σ} (hσ) (k) (f)` | satisfiable |
| `defect_blind_below_refinement (hc) (hbc : ∀ i j, c i = c j → b i = b j) {g} (hg) {f f'} (h : ∀ i, avg w c f i = avg w c f' i)` | satisfiable |

Axioms. The text has no `sorry`, `axiom` or `native_decide`. The lemmas it uses from the Lean package (`sum_congr`, `inner_avg_left`, `avg_coarse_fine`) are listed as `[]` in `receipts/axioms.tsv`. The claim "axiom-free" is consistent with that, but it was not rebuilt here.

Not vacuous. All hypotheses hold together on one rational data set with n = 8, c strictly between b and the identity, f ≠ f′ and defect 439/56 (`coarse 4a–4c`). The hypothesis `hg` is needed.

Integration. Its one import is `EntropicMadelung.FiniteResolutionEquilibrium`, already in the Lean package. No name clashes were found. The build uses `autoImplicit = false` and `warningAsError = true`; the text declares its variables, and the connections PR reports a build without warnings.

Witness obligations. Five theorems need five `*_satisfiable_witness` statements. A draft exists but has not been compiled. Its data were evaluated in rational arithmetic: the averages of f and f′ over c agree and the defect is −65/56.

Small wording point. The docstring says that D(f‖Π_c f) cannot enter "any bound". The theorem shows that the defect does not depend on it. Better: "need not enter".

## 6. R4 receipt

Modes: `-I -B`, `-I -O -B`, `-I -B -W error`. The runner checks exit code 0, empty stderr, identical stdout, no `assert` statement (by syntax tree), no host path in source or output, and no bytecode written.

| Script | Checks | Modes | stdout SHA-256 (first 16) |
|---|---|---|---|
| `sum_rule_wald.py` | 27/27 | 3/3 | `5f282a8bb7e168bd` |
| `steady_flux_ds.py` | 23/23 | 3/3 | `11d9b636ee7d7e4e` |
| `dirac_torsion_wallstrom.py` | 23/23 | 3/3 | `eb9bc698368bb463` |
| `coarse_graining_multistep.py` | 13/13 | 3/3 | `3f2262de455c01cc` |

Total 86/86. Full hashes are in `R4.json`. The runner takes about 40 s on 16 cores. The numerical scripts were compared on one machine only. On another processor or library version the last printed digits could differ.

## 7. Limits

Written proofs in §2.2, §4.1, §4.3 and §5.1 are HAND. The scripts check the identities they rest on, not the logical steps.

The numerical scripts were run on one machine with one library version. Last printed digits could differ elsewhere.

Two papers on extreme Kerr bound states were read in summary only and are not cited here.

Scaling-charge and Smarr-relation literature supports §2.4 but was read through search summaries only; no specific citation is shipped.
