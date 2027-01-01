# Proof: the logarithmic wall leaves a smooth inner horizon

**Status:** written proof, not peer reviewed. The identities marked (✓) are checked by [`verify_wall.py`](verify_wall.py). The inequalities are argued by hand.

## Setting

Units G = c = 1, with 4π absorbed into the fluxes. Let β > 0 and

    H = 2M/r³,   y = βH,   W = e^{−y},   F = (r²/β)(1 − W) − 1 = −(∇r)²,   g = ∂F/∂r at fixed M.

The double-null equations for h(ψ) = −ln(1 − βψ)/β with ingoing flux L(v) and outgoing flux K(u) are equivalent, in the trapped region F > 0, to the following system (✓, for any h). Here p = −r_u, and a = 1 on the first ray u = u₀.

    r_v = −F/2a        r_u = −p                                 (1)
    M_v = L a          M_u = K F/2p                             (2)
    (ln p)_v = −g/2a   (ln a)_u = K W/(r p)                     (3)

Identities used below (✓):

    ∂F/∂M = 2W/r,      g = (r/β)(2 − 2e^{−y} − 3y e^{−y}),
    F_v = −gF/2a + 2WLa/r,      (F/a)_u = −g p/a.               (4)

The bracket in g is increasing for y > 1/3 and has its only positive zero at y ≈ 0.7627.

## Hypotheses

- **(A)** The static metric with mass m has a nondegenerate inner horizon r₋: F(r₋, m) = 0 and g(r₋, m) = 2κ > 0. Write W₋ for W there. F = 0 gives r₋² (1 − W₋) = β, so r₋ > √β.
- **(B)** L is smooth and positive, with c v^{−P} ≤ L ≤ C v^{−P} for some **P > 2**. The derivatives of ln L are bounded, and (ln L)′ → 0.
- **(C)** K is smooth, K ≥ 0, and ∫K du > 0 over [u₀, u] for every u > u₀.
- **(D)** On u = u₀, M = M₀(v) = m − ∫_v^∞ L. The ray starts just outside the inner horizon, in the trapped region.

By (D) and P > 2, the first ray obeys r → r₋, and with p₀ = p(u₀, v),

    F₀(v) := F(u₀, v) = (2W₋/κr₋) L (1 + o(1)),   F₀′/F₀ → 0,   p₀ ≍ e^{−κv}.      (5)

To see this, let x be the distance from r to r₋(M₀(v)). Then x_v = −κx(1 + o(1)) + (W₋/κr₋) L(1 + o(1)), and F₀ = 2κx(1 + o(1)). Since L varies slowly, x = (W₋/κ²r₋) L(1 + o(1)).

## Theorem

There are v₀ and u₁ > u₀ such that the solution exists for all u₀ ≤ u ≤ u₁, v ≥ v₀, stays trapped, and has these properties for every u in (u₀, u₁].

1. **Linear growth.** M(u, v) → ∞ as v → ∞, and

       M_v → (κ r₋ / 2W₋) (r₋²/β − 1).

   The limit does not depend on u or on the outgoing flux K.
2. **No collapse of the sphere.** r(u, v) decreases to a limit r_∞(u) > √β, and p tends to a positive limit.
3. **Smooth extension.** Fix u* in (u₀, u₁] and put V = ∫ dv/2a(u*, v). The Cauchy horizon is at finite V = V_*. In the coordinates (u, V) the metric extends as a **C^∞ metric** through V = V_*, for u in (u₀, u₁]. Beyond it, the extension may be taken to be de Sitter space of radius √β.

For any smooth increasing h with sup ψ = ψ_∞ < ∞, the proof of parts 1 and 2 works with W replaced by w(H) = 1/h′(ψ), provided (A) holds and g > 0 near r₋ for all H ≥ H(r₋, m). That gives a criterion.

**Corollary (what the logarithm adds).** If w(H) ≥ cH^{−N} for large H and P > N, then no C² extension through the Cauchy horizon exists along the radial null geodesics u = const. For the Hayward-type function w = (1 + βH)^{−2}, so N = 2 and this covers every P > 2 (given (A), which forces βH > 1/2 at r₋).

## Proof

Constants C, c do not depend on v or on the interval of existence. Fix a small ε, then a small δ, then v₀ large, then u₁ − u₀ small. Normalise p(u, v₀) = p̄, a constant.

**Step 0: elementary bounds.** M increases in u and in v by (2). Near r₋ and for M ≥ M₀(v₀) we have g > 0, by (A) and the monotonicity of the bracket in (4). So p decreases in v, p ≤ p̄, and r stays within δ of r₋ when p̄(u₁ − u₀) is small. By (3), a increases in u, so a ≥ 1. Integrating (4) along u gives the exact relation

    a = (F/F₀) e^I,      I(u, v) = ∫_{u₀}^{u} (g p/F) du′ ≥ 0.                       (6)

**Step 1: before the transition.** Let T(u) be the first v at which a(u, v) = 2. Since a increases in u, T is nonincreasing, and a ≤ 2 on the whole rectangle [u₀, u] × [v₀, T(u)].

On that rectangle M ≤ m + 2∫L, so g ≥ 2κ(1 − ε), and (3) gives p ≤ p̄ e^{−κ′(v − v₀)} with κ′ = κ(1 − ε)/2. Along u, F can fall below F₀ by at most C p̄(u₁ − u₀)e^{−κ′(v − v₀)}. Since F₀ falls only like v^{−P}, for u₁ − u₀ small we get F ≥ F₀/2 and I ≤ ε there.

T(u) is finite. Otherwise W stays bounded below and p ≤ p̄e^{−κ′(v − v₀)} for all time, and (3) gives ln a ≥ c e^{κ′(v − v₀)} ∫K du → ∞.

**Step 2: the transition.** From (4) and (6), using F/a ≤ F₀ and a ≥ F/F₀,

    F_v ≥ (2WL/rF₀) F − gF₀/2.                                                        (7)

By (5), 2L/F₀ → κr₋/W₋. At v = T(u) we have a = 2 and I ≤ ε, so F ≥ 1.9F₀.

- While F is below a small constant F₂, W is within a factor 1 − ε of W₋. Then z = F/F₀ satisfies z_v ≥ κ(1 − 4ε)z − κ(1 + 2ε). It grows exponentially from z ≥ 1.9, and F reaches F₂ within a time C ln T(u) + C.
- Fix a constant F₁ < (r₋ − δ)²/β − 1. While F₂ ≤ F ≤ F₁, W = 1 − β(1 + F)/r² is bounded below, so F_v ≥ cF₂/2 and F reaches F₁ in bounded time. Call this time T₁(u).
- After that, (7) gives F ≥ F₁ − C∫F₀ dv ≥ F₁/2.

**Step 3: I stays small.** At fixed v split the integral in (6) by u′.

- Where T(u′) ≥ v, Step 1 bounds the contribution by ε.
- Where T(u′) < v < T₁(u′), we have p(u′, v) ≤ p̄e^{−κ′(T(u′) − v₀)} and v ≤ T(u′) + C ln T(u′) + C. So p/F ≤ C(v₀)p̄ v^P e^{−κ′(v − v₀)/2}, which is small after multiplying by u₁ − u₀ and tends to 0 as v → ∞.
- Where T₁(u′) ≤ v, F ≥ F₁/2 and the contribution is at most C p̄(u₁ − u₀).

So I ≤ 3ε throughout. In particular F > 0 is never lost, every quantity is bounded on bounded v-intervals, and the solution continues for all v.

**Step 4: parts 1 and 2.** By (2) and (6), M_v = (L/F₀) F e^I. The factor L/F₀ tends to κr₋/2W₋, and F e^I lies between positive constants once v ≥ T₁(u). So M grows linearly from above and below, and W → 0 exponentially.

Then a ≥ F/F₀ ≥ c v^P, so ∫dv/a converges. By (1) and (3), r and ln p have finite limits, with r_∞ ≥ r₋ − δ > √β. As W → 0, F → r_∞²/β − 1. The part of I from T₁(u′) > v tends to 0. On the rest the integrand converges and is bounded, so by dominated convergence

    I → ∫_{r_∞}^{r₋} (2r/β)/(r²/β − 1) dr = ln[(r₋² − β)/(r_∞² − β)].

Hence F e^I → r₋²/β − 1, for every u.

**Step 5: derivatives of a.** Put λ = ln a and μ = KW/(rp), so λ = ∫μ du. From (1)–(3) (✓),

    μ_v = μB,   B = (1/2a)[ g − F(3y − 1)/r ] − 2βLa/r³,   y_v = 2βLa/r³ + 3yF/2ar.   (8)

Every term of B contains a factor 1/a or La. The other factors are polynomials in r, 1/r, y and e^{−y}, with y ≤ C(1 + v). The v-derivative maps such expressions to expressions of the same kind, with extra coefficients λ_v and derivatives of ln L.

Also ∫μ(1/a + La) du = ∫(1/a + La) da/a ≤ 1 + La ≤ C, because La = M_v is bounded. By induction on k, ∂_v^k λ = ∫μ(∂_v + B)^{k−1}B du is bounded by C_k(1 + v)^{N_k}, uniformly in u.

**Step 6: part 3.** Let a* = a(u*, v). By Step 4, a* ≍ v^P, so V_* is finite. Since ∂_V = 2a*∂_v, Step 5 shows that each V-derivative costs at most a power of v.

Fix u₂ in (u₀, u₁]. On [u₂, u₁] we have W ≤ Ce^{−cv}. Hence W, every V-derivative of W, and every V-derivative of ln(a/a*) = ∫_{u*}^{u} μ du′ are bounded by a power of v times e^{−cv}, and tend to 0 at V_*. Write 𝓔 for such terms. Then

    ds² = −4p (a*/a) du dV + r² dΩ²,   r_V = −(r²/β − 1) + 𝓔,   (ln p)_V = −2r/β + 𝓔.

The functions r and ln p converge at V_*. Differentiating these equations repeatedly, so do all their V-derivatives. Their u-derivatives obey the linearised equations, whose coefficients are bounded on a finite V-interval, so they converge too. The metric is therefore C^∞ up to V = V_*.

For V > V_* solve the same equations with 𝓔 = 0 and a = a*. All derivatives match at V_*. That metric has constant curvature 1/β (✓), so it is de Sitter space of radius √β. ∎

**Proof of the corollary.** Steps 0 to 4 use only ∂F/∂M = 2w/r > 0, the bounds on g, and w bounded below on bounded ranges of H. So a* ≍ v^P, H ≍ v, and a/a* and p lie between positive constants on [u₂, u₁]. The Ricci component is R_VV = 2L(2a*)²w/r² ≥ c v^{P − N} → ∞. The affine parameter on u = const is dλ = 4p(a*/a) dV, so the geodesic reaches the Cauchy horizon at finite λ with R(k, k) → ∞ for its affine tangent k. A C² extension containing the endpoint would keep R(k, k) bounded. ∎

## What the theorem does not say

- **The matter flux still diverges.** The energy flux of the dust in the V frame is proportional to L(2a*)² and grows like v^P. The geometry stays smooth because the effective coupling W falls faster than the flux grows. Treating such a flux as classical dust is not reliable physically.
- **The wall is reached at the Cauchy horizon.** M → ∞ and W → 0 there at finite r, whereas in the static solution this happens only at r = 0. The extension solves the field equation in the limiting sense ψ = 1/β. It is one possible smooth extension, not a unique prediction.
- It covers a neighbourhood of the early part of the Cauchy horizon, u₁ close to u₀, in spherical symmetry, with null dust that does not scatter.
- It says nothing about rotating black holes or non-spherical perturbations. Those are treated in [ROTATION.md](ROTATION.md), with a negative result beyond first order in spin.
