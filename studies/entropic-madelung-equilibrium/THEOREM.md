# The logarithmic wall does not control the inner horizon

**Status:** analytic proofs, with the algebra checked by [`verify.py`](verify.py) (sympy, 14 checks). Not peer reviewed.

This is the calculation requested in turns 19–21 of the session captured in PR #101. The question was a fork: does `det G̃ > 0` force the inner horizon of a rotating solution to be degenerate (κ₋ = 0), or does it lead to a tamed attractor with κ₋ ≠ 0?

**Answer: neither. The proposed mechanism does not exist in the model as written.**

1. Every solution of general relativity with a massless scalar field is an exact solution of the toy theory, and on all of them `G̃g̃⁻¹` is a constant multiple of the identity, equal to I when Λ = 0 (Theorem 1). Kerr is one of them, with its usual κ₋ ≠ 0, its ring singularity and its closed timelike curves.
2. So the wall never acts in that sector. Whatever general relativity does at a vacuum inner horizon, the toy theory does too, including forming null singularities (Corollary 1.3).
3. Within the Newman–Janis ansatz, no condition on the wall can determine κ₋ (Theorem 2).
4. A stationary quantized vortex cannot supply the missing stress: it cannot pass smoothly through the inner horizon (Theorem 3).
5. Adding the Riemann sector of the full theory does not restore the implication (Theorem 4).

This refutes the mechanism proposed in the session. It does not refute Bianconi's Gravity from Entropy (GfE), whose curvature operator is larger than the 4×4 one used here.

## 0. Setting

Signature (−+++), φ = √ρ e^{iθ/ħ}, inverse Compton length m, constants α, β > 0, and

    X = (αM − βRic) g⁻¹,     M_{μν} = Re(∇_μφ ∇_νφ*) + m²|φ|² g_{μν},     W = G̃g̃⁻¹ = I + X
    S = ℓ_P⁻⁴ ∫ √−g [ −Tr ln W − 2βΛ ],     Λ a fixed constant.

This is the transcript's "4×4 matrix sector". In Madelung variables the derivative part of M is ρ∇θ∇θ/ħ² + ∇ρ∇ρ/4ρ.

The transcript needs these corrections before anything can be derived from it. The first two were found by orda-aska in the PR #101 discussion.

| Transcript | Correction |
|---|---|
| Auxiliary term −Tr[(H − I)X] | It eliminates to −ln(I+X) + X, which has no Einstein–Hilbert term. Use −Tr[HX], which gives H = (I+X)⁻¹ and L = −Tr ln(I+X). |
| Λ varied freely | This would impose √−g = 0. Λ is held fixed here. |
| Bohm term with coefficient ½ "+ O(∇𝒢)" | The density equation is H^{μν}∇_μθ∇_νθ/ħ² + m² Tr H − ρ^{−1/2}∇_μ(H^{μν}∇_ν√ρ) = 0. The coefficient is 1 and there is no remainder. |
| "Exact Klein–Gordon" limit with mass m | The mass term is traced over four dimensions, so the limit has mass 2m. |
| `det G̃ > 0` as the domain of the logarithm | Not sufficient: diag(−1,−1,1,1) has determinant 1. The logarithm in the action is the principal one, and its condition is that the spectrum of W avoids (−∞, 0]. (This matrix does have other real logarithms, for example π(0, 1; −1, 0) on the negative block, but not the principal one.) |
| κ₋ = 0 from a double root of Δ | A root of multiplicity at least 3 is needed (§2). |

## 1. The embedding theorem

**Theorem 1.** Let m = 0 and let (g, φ) be a smooth solution of

    β(R_{μν} − ½R g_{μν} + Λ′g_{μν}) = α(Re ∇_μφ∇_νφ* − ½ g_{μν}|∇φ|²),     □φ = 0,     βΛ′ < 1.     (GR)

Then (g, φ) solves the full nonlinear toy theory with

    Λ = −(2/β) ln(1 − βΛ′) − Λ′/(1 − βΛ′) = Λ′ + O(β),

and W = (1 − βΛ′) I at every point. Conversely, every toy solution with W = wI, w > 0 constant, arises this way.

*Proof.* The trace-reversed form of (GR) is βRic = αM + βΛ′g, so X = −ξI with ξ = βΛ′. For any variation, δ Tr ln(I+X) = Tr[(I+X)⁻¹δX] = (1−ξ)⁻¹ Tr δX, because (I+X)⁻¹ is a constant multiple of the identity. Hence

    δS_toy ∝ ∫ −(1−ξ)⁻¹ √−g Tr δX + [−4 ln(1−ξ) − 2βΛ] δ√−g.

The general relativity action S_GR ∝ ∫ √−g[−Tr X − 2βΛ′] has variation ∫ −√−g Tr δX + [4ξ − 2ξ] δ√−g. The first is (1−ξ)⁻¹ times the second exactly when (1−ξ)[−4 ln(1−ξ) − 2βΛ] = 2ξ, which is the stated Λ. So δS_GR = 0 implies δS_toy = 0.

Conversely, W = wI means βRic = αM + (1−w)g, which is (GR) with βΛ′ = 1 − w. Then δS_GR = 0 under metric variations, so the δ√−g coefficients must match, which fixes Λ. The φ equation is ∇_μ(w⁻¹∇^μφ) = 0. ∎

*Remarks.*
- For Λ = Λ′ = 0 the argument uses only that the Lagrangian is Tr F(X) with F(0) = 0. The logarithm plays no role. The conclusion also holds for the uncorrected auxiliary action in the transcript.
- For m ≠ 0, solutions of the leading-order equations have X = −αm²ρ I. The strain is then a pure trace that follows the density, and the embedding is no longer exact.

**Corollary 1.1 (the requested rotating calculation).** Take φ = 0, Λ = 0. The static spherical branch is Schwarzschild. The Newman–Janis shift takes it to Kerr, which is Ricci-flat and therefore an exact solution with W = I. For 0 < a < M (G = c = 1),

    |κ₋| = √(M² − a²) / (2M r₋) = M/a² − 3/(4M) − a²/(16M³) + …,     r₋ = M − √(M² − a²).

- κ₋ vanishes only at extremality, a = M. As the spin goes to zero it **diverges**, which is the opposite of the conjecture.
- With the transcript's a = nħ/Mc and a ≪ M, |κ₋| ≈ (M/m_P)³/(n² ℓ_P). That relation assumes one quantum; for N quanta, J = Nnħ.
- Expanding in a around Schwarzschild at fixed r misses this, because r₋ ≈ a²/2M moves to r = 0.
- The curvature invariant R_{abcd}R^{abcd} diverges at the ring, and g_φφ < 0 near the ring in the extension to r < 0, while det W = 1. So the wall prevents neither the singularity nor closed timelike curves.

**Corollary 1.2 (the branch is rigid).** Let g = g₀ + βg₁ + β²g₂ + … be a formal power series solution of the toy equations with φ = 0, Λ = 0. Then Ric(g) = 0 to all orders. In particular the spherical branch is exactly Schwarzschild, with no de Sitter core, and Λ_𝒢 ≡ 0.

*Proof.* Expanding the logarithm gives E/β = G_{μν} + Σ_{k≥2} β^{k−1}E^{(k)}, where E^{(k)} comes from Tr(Ric^k)/k, so every term in it contains Ric or its derivatives at least once. If Ric = O(β^j), the sum is O(β^{j+1}), so G_{μν} = O(β^{j+1}) and Ric = O(β^{j+1}). Induct on j. Birkhoff's theorem gives the spherical statement. ∎

So a Newman–Janis metric with non-constant m(r) is not a solution on this branch.

**Corollary 1.3 (the inner-horizon instability is not tamed).** Every vacuum evolution of general relativity is a toy evolution with W = I throughout. Luk constructed vacuum spacetimes with weak null singularities, and Luk and Sbierski prove that such a singularity forms inside rotating vacuum black holes that settle down to subextremal Kerr, under their hypotheses. These are toy solutions on which the wall is constant up to the singularity. The second horn of the fork, the tamed attractor the transcript cites from [arXiv:2507.03581](https://arxiv.org/abs/2507.03581), is described there for regular-core collapse solutions; Corollary 1.2 excludes such a core on this branch.

*Explicit example with matter.* For ds² = −dt² + Σ t^{2p_i}dx_i² with p = (½, ⅓, ⅙) and φ = √(11β/18α) ln t, both αM and βRic diverge like t⁻² and cancel identically. The "lockstep cancellation" described in the transcript does happen, and the singularity at t = 0 is still there. `verify.py` confirms this by direct variation of the nonlinear action, without using Theorem 1.

## 2. The wall cannot determine κ₋ in the Newman–Janis class

Let g_m be the Kerr metric with M replaced by a function m(r): Σ = r² + a²cos²ϑ, Δ = r² − 2m(r)r + a², and κ = Δ′/2(r² + a²) at a horizon. These metrics are members of the ansatz, not solutions; the theorem tests whether the wall by itself can imply κ₋ = 0.

**Theorem 2.** (a) Ric has two double eigenvalues,

    λ₁ = (r m″Σ + 2a²cos²ϑ m′)/Σ²,     λ₂ = 2r²m′/Σ²,

so the spectrum of W = I − βRic g⁻¹ at each (r, ϑ) is unchanged by m → m + δM for constant δM.

(b) Suppose Δ₀ has a root of odd multiplicity k ≥ 3 at r₋ > 0, so that κ₋ = 0. For every sufficiently small δM ≠ 0, the metric with m₀ + δM has an inner horizon near r₋ with κ₋ ≠ 0, and exactly the same wall function.

Hence no condition stated in terms of the spectrum of W as a function of (r, ϑ) can imply κ₋ = 0.

*Proof.* (a) is a direct computation. For (b), put h = Δ₀/2r, so the new horizon function is 2r(h − δM). Near r₋, h = c(r − r₋)^k(1 + …) is strictly monotone with h′ ≠ 0 away from r₋. So h = δM has one nearby root, it differs from r₋, and there Δ′ = 2r h′ ≠ 0. ∎

*Why the multiplicity is odd.* Δ is positive at r = 0 and at infinity and negative between the horizons. If there is a single inner horizon, Δ changes sign there. So κ₋ = 0 requires Δ = Δ′ = Δ″ = 0, which was noted for regular black holes by Carballo-Rubio et al. Degeneracy is a fine-tuned condition, whereas W > 0 is an open one.

*Example.* With a = 1, m₀ = (7r² − 10r + 13)/(2(r² + 4)) gives Δ₀ = (r−1)³(r−4)/(r²+4). These three metrics have the same wall function, and for β ≤ ½ all of them satisfy the wall on their inner horizon:

| δM | r₋ | κ₋ | largest Ricci eigenvalue on the inner horizon |
|---|---|---|---|
| 0 | 1 | 0 | 1 |
| +1/100 | 0.7279 | −0.0620 | 1.77 |
| −1/100 | 1.4005 | −0.0280 | 0.38 |

*Slow rotation of a nondegenerate branch* (orda-aska, PR #101). If a static branch has a simple inner root and Δ(r, a) is smooth in a², then Δ′(r₋(a), a) = Δ₀′(r₀) + O(a²), which stays nonzero for small spin. This would also apply to any regular static solution found outside the branch of Corollary 1.2.

## 3. A stationary vortex cannot reach the inner horizon

Let φ have winding n ≠ 0 and real frequency ω, so ∂_tφ = −iωφ and ∂_φφ = inφ. The horizon generators are ξ_± = ∂_t + Ω_±∂_φ.

**Theorem 3.** (a) *Any metric theory.* Let both horizons be smooth bifurcate Killing horizons with κ_± ≠ 0 and Ω₊ ≠ Ω₋, and let φ be smooth on them. Then φ and all its derivatives vanish on at least one of the two horizons. If the vortex is synchronized with the outer horizon (ω = nΩ₊), that is the inner one, and the vortex contributes nothing to W there.

(b) *Newman–Janis class, a ≠ 0, r₋ < r₊, κ₊ ≠ 0, κ₋ zero or not.* A bound solution of □φ = μ²φ (ω² < μ², exponentially decaying at infinity) that is C¹ in ingoing coordinates across r₊ and continuous at r₋ is identically zero for r > r₋.

*Proof of (a).* We have ξ_±φ = iσ_±φ with σ_± = nΩ_± − ω, and these cannot both vanish. Take a horizon with σ ≠ 0. Near its bifurcation surface there are coordinates (Rácz–Wald) with ξ = κ(U∂_U − V∂_V). On U = 0, χ_j = ∂_U^jφ satisfies κ(j − V∂_V)χ_j = iσχ_j, so χ_j = c V^{j − iσ/κ}. Its j-th V-derivative oscillates without limit as V → 0 unless c = 0. The other branch is the same with U and V exchanged. ∎

*Proof of (b).* The equation separates for any Δ(r). With K = (r² + a²)ω − an and dy = dr/Δ, the radial function satisfies

    d²R/dy² + [K² − Δ(λ + μ²r²)] R = 0,

and the flux Im(R* dR/dy) is independent of y. The ingoing-regular function is ψ = R e^{i∫K dy}. The flux is zero outside because the solution is bound. At a horizon it equals −K|ψ|², so continuity across r₊ carries zero flux inside. Since a ≠ 0 and r₊ ≠ r₋, K(r₊) and K(r₋) cannot both vanish.

- *K(r₋) ≠ 0.* As r → r₋, R = A e^{−i∫K dy}(1+o(1)) + B e^{+i∫K dy}(1+o(1)) up to convergent phases. The WKB error integral is ∫O((r−r₋)^{k−1})dr, which is finite for every root multiplicity k ≥ 1. Then ψ tends to A plus an oscillating term proportional to B, so continuity gives B = 0. Zero flux gives |A| = |B|, so R ≡ 0 between the horizons and ψ(r₊) = 0. At r₊ the C¹ solution is fixed by ψ(r₊), so R ≡ 0 outside as well.
- *K(r₋) = 0.* Then K(r₊) ≠ 0, and zero flux gives ψ(r₊) = 0 directly, so R ≡ 0 on both sides.

Applying this to each spheroidal harmonic gives φ ≡ 0. ∎

Part (a) matches what Brihaye, Herdeiro and Radu report for black holes with synchronized hair ([1605.08901](https://arxiv.org/abs/1605.08901), pointed out in PR #104).

So the "vortex stress flattens the inner root" step has nothing to act with. If nontrivial stationary hair exists outside, as for Kerr black holes with synchronized hair, the conclusion is that there is no smooth inner horizon, not that κ₋ = 0. A Dirac field in place of the scalar has no such hair on these metrics ([DIRAC.md](DIRAC.md) §3). Part (b) is a test-field statement on the given metric. "No inner horizon with scalar hair" results are known for charged hair (Cai–Li–Yang), and arXiv:2110.06225 reportedly has an appendix on the rotating case, so this theorem may overlap with existing work.

## 4. Adding the Riemann sector does not restore the implication

The full GfE operator also contains the Riemann tensor acting on 2-forms, W₂ = I − βRiem. Kerr is then no longer expected to be an exact solution, although Pereira reports that Ricci-flat metrics still solve the equations through quadratic order in curvature. The implication "wall ⇒ κ₋ = 0" still fails.

*Normalization.* Here Riem acts on 2-forms by a sum over index pairs a < b. Gravity from Entropy appears to use the full double sum, V ↦ R_{mn}^{rs}V_{rs}, which is twice as large: only that choice reproduces the mode masses in §5. With it, replace β by 2β in the 2-form entries below. The conclusions do not change.

**Theorem 4.** Let the Lagrangian be any smooth function of the metric and the Riemann tensor, minus 2βΛ.

(a) For any ℓ > 0 and a suitable Λ, the metric ds² = dχ² + cosh²(χ/ℓ) ds²(rotating BTZ, 0 < r₋ < r₊) is an exact solution. Its wall operators are constant and larger than the identity in every sector (1 + β/ℓ² on 2-forms, 1 + 3β/ℓ² on vectors), and it has a smooth rotating inner Killing horizon with κ₋ = −(r₊² − r₋²)/(ℓ²r₋) ≠ 0.

(b) The plane waves ds² = −2du dv + h(u)(x² − y²)du² + dx² + dy² are exact solutions for Λ = 0 (Lagrangian vanishing at zero curvature) and **every** profile h, and the wall determinant is 1 in every sector.

*Proof.* (a) The metric is locally AdS₄. On a maximally symmetric space the field equations are a multiple of g, so one choice of Λ solves them. (b) Riem is built from two copies of the null covector du, so every curvature contraction beyond linear order vanishes, and Ric = 0. This is a known property of these waves (Horowitz–Steif; Pereira for GfE). Riem² = 0 as an operator on 2-forms, so its spectrum is {0}. ∎

The example in (a) is a black string that is locally AdS₄. It is a counterexample to the local implication, not an asymptotically flat black hole.

**Why the wall misses the blueshift.** The eigenvalues of W do not change under local Lorentz boosts, and the e^{κ₋v} blueshift is a boost. A one-directional null flux adds a term E k⊗k aligned with a null eigenvector k, which leaves det W unchanged for every E. Part (b) is the extreme case: tidal forces h(u) can diverge on a null surface with all eigenvalues equal to 1. For two crossing fluxes the invariant product can grow, but in the sector of Theorem 1 the field equations cancel it against βRic.

## 5. Stability

Expanding the toy action to second order in a transverse-traceless wave on flat space gives the dispersion relation

    P(1 + ½βP) = 0,     P = ω² − k².

Besides the graviton there is a spin-2 mode with mass² = −2/β. It grows at a rate up to √(2/β). Matching to Newton's constant gives β = ℓ_P²/16π, so the rate is about 10/ℓ_P. Pereira found the corresponding mode for the full theory, with mass² = −6/(5β).

There is also a scalar mode, found by Ahrazzle in PR #103, with mass² = +1/β for the 4×4 action and +3/(5β) for the full one. The two masses squared always have opposite signs, so changing the sign of β does not remove the instability. [`vacuum_modes.py`](vacuum_modes.py) confirms all four values by an independent method, with 5 polarizations for the spin-2 mode and 1 for the scalar.

There are two ways to read the model, and neither gives a tamed inner horizon:

- **Taken literally**, flat space itself is unstable on the Planck time.
- **Taken as an expansion in β**, the vacuum sector is exactly general relativity by Corollary 1.2, so Corollary 1.3 applies.

## 6. Status of the session's claims

| Claim | Status for the 4×4 toy action |
|---|---|
| Low-energy limit is GR plus a scalar | True after the corrections in §0. For m = 0 it is exact, not just a limit. |
| `det G̃ > 0` prevents singularities | False (Corollaries 1.1, 1.3) |
| De Sitter core from Λ_𝒢 | Absent on the branch connected to GR (Corollary 1.2) |
| `det G̃ > 0` forces κ₋ = 0 "for any spin" | False (Corollary 1.1, Theorems 2 and 4) |
| Exponential mass inflation is "variationally forbidden" | False (Corollary 1.3) |
| Quantized vortex flattens the inner root | False (Theorem 3) |
| No closed timelike curves | False (Kerr is a solution) |
| Franzin–Liberati geometry derived from the action | Not derived; excluded on the branch connected to GR (Corollary 1.2) |

## 7. What remains open

- Whether the toy theory has regular static solutions that are not power series in β. If one exists with a simple inner root, slow rotation keeps κ₋ ≠ 0 (§2). PR #104 found one family outside the power series: for Λ = 0 every Einstein space with Ric = λg and βλ = 0.7153 solves the equations. #104 finds that it is unstable.
- Rotating solutions of the full GfE theory with the Riemann sector. Theorem 4 removes the general argument for κ₋ = 0, but does not compute that solution.
- The massive, fully coupled rotating problem. Theorem 3(a) constrains it, but nothing here solves it.

Any future argument for κ₋ = 0 has to use something other than positivity of W.

## 8. Reproduction and sources

```bash
python3 -m pip install "sympy==1.14.0"
python3 -I -B verify.py | cmp - CERT.json     # about 25 s on 4 cores; silent on success
python3 -I -B vacuum_modes.py                 # about 1 s; the mode masses in section 5
```

The script checks the algebra: field equations by direct variation, curvature, surface gravities, separation, indicial exponents and the dispersion relation. It includes negative controls. The arguments in the proofs (the variation identity, the induction, the WKB and flux steps) are not machine-checked.

arXiv could not be reached from the environment where this was written. The works below were used through abstracts and search summaries, not read in full, and should be checked before publication. Only Corollary 1.3 depends on them, through the two theorems of Luk and Luk–Sbierski.

- G. Bianconi, *Gravity from entropy*, [arXiv:2408.14391](https://arxiv.org/abs/2408.14391); *Λ-Gravity from Entropy*, [arXiv:2610.34496](https://arxiv.org/abs/2610.34496)
- D. S. Pereira, *Vacuum Gravity from Entropy: Stability, Spectra, and Exact Waves*, [arXiv:2607.18518](https://arxiv.org/abs/2607.18518)
- K. S. Stelle, *Renormalization of higher-derivative quantum gravity*, Phys. Rev. D 16, 953 (1977), and *Classical gravity with higher derivatives*, Gen. Relativ. Gravit. 9, 353 (1978): the classic source for massive spin-2 and scalar modes like those of §5
- H. Gohar, *Gravity from generalized entropy*, [arXiv:2610.19106](https://arxiv.org/abs/2610.19106). Suggested by Ahrazzle; only the title was seen here
- *Spherically symmetric black holes in Gravity from Entropy and spontaneous emission*, [arXiv:2602.13694](https://arxiv.org/abs/2602.13694). It reports r⁻⁴ corrections to Schwarzschild in the full theory, which is consistent with Corollary 1.2 being specific to the 4×4 action.
- J. Luk, *Weak null singularities in general relativity*, [arXiv:1311.4970](https://arxiv.org/abs/1311.4970); J. Luk and J. Sbierski, [arXiv:2604.04877](https://arxiv.org/abs/2604.04877)
- R. Carballo-Rubio et al., *Regular black holes without mass inflation instability*, [arXiv:2205.13556](https://arxiv.org/abs/2205.13556); E. Franzin et al., *Stable Rotating Regular Black Holes*, [arXiv:2207.08864](https://arxiv.org/abs/2207.08864)
- R.-G. Cai, L. Li, R.-Q. Yang, [arXiv:2009.05520](https://arxiv.org/abs/2009.05520); O. Dias, G. Horowitz, J. Santos, [arXiv:2110.06225](https://arxiv.org/abs/2110.06225)
- I. Rácz and R. Wald, *Extensions of spacetimes with Killing horizons* (1992); G. Horowitz and A. Steif, *Spacetime singularities in string theory* (1990)

I found no earlier statement of Theorem 1 or Theorem 2 for this action, but the search was limited and novelty is not claimed.
