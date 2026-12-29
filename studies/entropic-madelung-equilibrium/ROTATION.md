# Adding rotation to the repaired wall (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. Labels as in [REPAIRED_WALL.md](REPAIRED_WALL.md): PROVED, CHECKED, HAND, KNOWN. Here CHECKED means [`verify_rotation.py`](verify_rotation.py): the full covariant field equations, evaluated on random time-dependent spacetimes to rounding error.

## Result

- **First order in spin works.** Frame dragging switches off at the wall and stays smooth across the inner horizon (§2). κ₋ stays nonzero.
- **Beyond first order, the mechanism fails in every theory of the type tested here.** Bounding the curvature forces the non-spherical modes to lose their wave character before the inner horizon is reached (§3). There they grow without limit as the angular scale shrinks, so the evolution is not predictable.
- So the smooth inner horizon of [REPAIRED_WALL.md](REPAIRED_WALL.md) depends on exact spherical symmetry in these theories. The transcript's "tamed attractor" does not extend to a realistic rotating black hole this way.

## The question

The repaired wall gives a smooth inner horizon in spherical symmetry. Does anything like it exist with spin?

The spherical model is defined only for spherical metrics, so spin has no meaning in it until the action is extended. That comes first.

## 1. A covariant four-dimensional action

Let φ be a scalar with X = −½(∇φ)², and put

    W = 1 − 2βX,     t = 2βX.

The logarithmic wall is the Horndeski theory

    L = G₂ − G₃□φ + G₄R + G₄′[(□φ)² − (∇∇φ)²] + G₅G_{ab}∇^a∇^bφ − ⅙G₅′[(□φ)³ − 3□φ(∇∇φ)² + 2(∇∇φ)³]

    G₂ = (2/β)[2t/W² − 5t/W − 3 ln W]        G₄ = 1/W
    G₃ = −2[2t/W² − 1/W]                     G₅ = −2β[ln|X| + t/W − ln W]

The wall sits at W = 0 and the effective coupling is again 1/G₄ = W. This is the regularized Lovelock tower in four dimensions (KNOWN: Fernandes, [2504.07692](https://arxiv.org/abs/2504.07692)), summed with the coefficients of the logarithm. I worked out the functions here and checked them, but have not compared them with that paper.

| Setting | Does the action give h(ψ) with the wall? | Label |
|---|---|---|
| Flat (planar) symmetry, any time dependence, φ = ln r | Yes, for the full logarithm | CHECKED |
| Round spheres, orders 1 and 2 in curvature | Yes, for every φ such that r e^{−φ} has unit gradient in e^{−2φ}g | CHECKED |
| Round spheres, orders 3 and 4 | **No**, for those same φ: no choice of the four functions works, with the powers of X fixed by scaling | CHECKED |

So the spherical logarithmic black hole is **not** a solution of this covariant action. Published four-dimensional theories that do have such solutions are "non-polynomial" ([2509.19016](https://arxiv.org/abs/2509.19016), [2510.25823](https://arxiv.org/abs/2510.25823)); in five or more dimensions, quasi-topological gravity does it ([2403.04827](https://arxiv.org/abs/2403.04827)). Everything below states which theories it covers.

## 2. First order in spin: frame dragging stays smooth

Write the rotating metric to first order as

    ds² = g₂ + r²[dϑ² + sin²ϑ (dφ + A)²],     A = A_a dx^a,     F = dA.

**The coupling (CHECKED).** In every case in the table where the action works, and in five-dimensional Gauss–Bonnet gravity, the action for A on any time-dependent background is

    −¼ √−g₂ h′(ψ) r⁴ F²         (r⁵ in five dimensions).

So frame dragging has the same effective coupling 1/h′ = W as the rest of gravity. I take this as the rule for the spherical logarithm as well. It is an assumption there, because step 1 found no covariant action of this type.

**Static consequence (HAND).** The equation gives F = 6J W/r⁴. Since ψ′ = −6MW/r⁴, the solution is

    A = −aψ dt,     a = J/M.

This is exactly the Newman–Janis metric with mass function m(r) = r³ψ/2, to first order in a. So at this order the Newman–Janis shift used in the transcript is correct for this class. The horizons rotate at Ω_± = a/r_±², and f is unchanged, so **κ₋ is unchanged at first order**. With a smooth family of rotating solutions, κ₋ then stays nonzero for small spin, by the argument orda-aska gave in #101.

**Theorem (first order in spin, PROVED given the coupling rule).** Take the hypotheses of [the spherical theorem](REPAIRED_WALL_PROOF.md), and dust that carries no angular momentum. Then the frame dragging extends as a C^∞ field across the Cauchy horizon, and its field strength vanishes there together with all V-derivatives. In the de Sitter continuation the first-order rotation is zero.

*Proof.* The equation ∂_a(√−g₂ h′r⁴F^{ab}) = 0 has the solution h′r⁴ F_{ab} = 6J ε_{ab}, with J constant, for any fluxes. In the coordinates (u, V) of the spherical proof, √−g₂ = 2p a*/a, so

    F_{uV} = ±12 J · p (a*/a) · W / r⁴.

By steps 5 and 6 of that proof, on u ≥ u₂ > u₀ the quantity W and all its V-derivatives are bounded by powers of v times e^{−cv}, while p, a*/a, r and their V-derivatives converge. So F_{uV} and all its V-derivatives tend to 0 at V_*. In the gauge A_V = 0, A_u(u, V) is an integral of F_{uV} and converges in the same sense. Beyond V_* put F = 0. There A = A_u(u, V_*) du, which the change of angle φ → φ + ∫A_u du removes. ∎

In general relativity W = 1, and the same formula gives a field strength that does not switch off.

## 3. Beyond first order: the wall breaks the waves

Spin at second order, and any realistic perturbation, excites modes with ℓ ≥ 2. For twist modes A_a(t, r) with angular number ℓ the action gains a second term:

    −¼ √−g₂ h′r⁴F² − ½ (ℓ−1)(ℓ+2) √−g₂ r² 𝒢^{ab}A_aA_b

    𝒢^{ab} = h′g^{ab} + h″[ (2/r)(∇^a∇^b r − g^{ab}□r) − 2ψg^{ab} ]          (∗)

**CHECKED** on time-dependent backgrounds for the planar action of §1 (order 3 and the full logarithm), and for five-dimensional Gauss–Bonnet gravity, where the bracket is divided by D − 3 = 2. Call a theory **Lovelock-type** if its spherical equation is h(ψ) = 2M/r³ with h(0) = 0, h′(0) = 1, h′ > 0, and its twist modes obey (∗).

On a static background (∗) reduces to 𝒢^{ab} = T′ g^{ab}, with

    T(r) = r h′(ψ(r)).

The condition T′ > 0 is the one Takahashi and Soda assume to exclude ghosts in Lovelock gravity (KNOWN, [1008.1385](https://arxiv.org/abs/1008.1385)). With Q = h′r⁴F_{tr} the modes obey

    −∂_t²Q/f + T′r² ∂_r( f ∂_rQ / T′r² ) = (ℓ−1)(ℓ+2) (T′/h′) Q/r²,                (∗∗)

which is the Regge–Wheeler equation when h′ = 1. The squared angular speed is T′/h′.

### Theorem 3.1 (healthy modes leave room for one horizon). PROVED

Let M > 0. If T′ ≥ 0 on [R, ∞), then f is strictly increasing on [R, ∞).

*Proof.* The field equation gives −ψ′ = 6M/(r⁴h′) = 6M/(r³T). Since T is nondecreasing, and unbounded because T ~ r at infinity,

    ψ(r) = ∫_r^∞ 6M/(ρ³T) dρ < (1/T(r)) ∫_r^∞ 6M/ρ³ dρ = 3M/(r²T(r)) = −rψ′/2.

So f′ = −2r(ψ + rψ′/2) > 0. ∎

If f has two horizons, it has a minimum between them, and T′ < 0 somewhere **outside** that minimum. The same holds for any solution with a regular centre, because then f(0) = f(∞) = 1. So in this class an uncharged black hole cannot have both an inner horizon and healthy non-spherical modes, whatever h is. In D dimensions the proof is the same with T = r^{D−3}h′.

### Theorem 3.2 (what goes wrong). PROVED

In a part of the trapped region where T′ < 0, take time-independent modes with Q = 1 and Q′ = 0 at r₁. Then at any r₂ < r₁ in that part, Q ≥ cosh(c√((ℓ−1)(ℓ+2))), with c > 0 independent of ℓ.

*Proof.* Put P = f/(T′r²) > 0 and S = 1/(h′r⁴) > 0. Then (∗∗) is (PQ′)′ = λSQ with λ = (ℓ−1)(ℓ+2). With dτ = |dr|/P this is d²Q/dτ² = λPS Q, and PS is bounded below on [r₂, r₁]. Compare with constant coefficients. ∎

Inside the black hole r plays the role of time. Data that are smooth, with amplitudes e^{−√ℓ}, are therefore amplified without bound over any interval. The linear evolution does not depend continuously on the data in any Sobolev norm.

### Theorem 3.3 (the wall and the waves are incompatible). PROVED

If h bounds the curvature, meaning ψ stays below some ψ_∞ < ∞ for all H = 2M/r³, then h′ − 3hh″/h′ is negative at arbitrarily large H.

*Proof.* If it were nonnegative for H ≥ H₀, then d ln h′/d ln H ≤ 1/3 there, so 1/h′ ≥ cH^{−1/3}, and ψ = ∫dH/h′ would diverge. ∎

This quantity is T′ in the static case. With crossing null dust it is still the coefficient 𝒢^{uv}/g^{uv}, by the field equations (CHECKED). In the spherical theorem M → ∞ at finite r on every ray, so H passes through all large values. **The bad region is always met before the smooth Cauchy horizon.** The mass growth that switches gravity off, and so protects the horizon, is what breaks the waves. Charge does not help, because the argument only uses M → ∞.

### The logarithmic wall in numbers

- T′/h′ = 1 − 3y with y = 2βM/r³, so the bad region is y > 1/3 (CHECKED).
- An inner horizon has y₋ > 0.763, so it always lies inside the bad region.
- Black holes exist for M > 0.978√β. For M < 1.104√β the bad region reaches outside the event horizon.
- For M = 1, β = 0.5, modes entering just inside y = 1/3 have grown by factors 10^5.2, 10^10.0, 10^19.3 for ℓ = 5, 10, 20 by the time they are 2% outside the inner horizon. In general relativity they do not grow over the same range (CHECKED).
- With crossing dust 𝒢^{ab} has 𝒢^{uu}𝒢^{vv}/(𝒢^{uv})² = 4β²a²LK/(p²r⁴(3y−1)²), which grows like v^{P−2} (HAND, from an identity that is CHECKED). Wherever K > 0 and P > 2 it exceeds 1 at late times, and the equation becomes elliptic in (u, v) for every ℓ ≥ 2, not only for large ℓ.

### Does the scalar field help?

Not at order 2 on spheres, the only spherical case where the action of §1 works. There the scalar adds a term proportional to m^am^b with m = ∇(re^{−φ}) spacelike (CHECKED). Along the timelike direction n orthogonal to m, 𝒢^{ab}n_an_b = −T′ on a static background, whichever scalar solution is chosen. So the sign problem remains.

## 4. What this does and does not settle

**Settled, for Lovelock-type theories:** a wall that bounds the curvature cannot protect the inner horizon of a black hole that is even slightly non-spherical in a predictable way.

**Not settled:**

- A stationary rotating solution may still exist order by order in the spin. Nothing here excludes it. The obstruction is to its evolution, not its existence.
- The "non-polynomial" four-dimensional theories and quasi-topological gravity at ℓ ≥ 2 were not tested. For them (∗) is an assumption.
- Theories with higher-derivative equations are outside the class. That includes Bianconi's full Gravity from Entropy, whose vacuum has its own instability (§5 of [THEOREM.md](THEOREM.md) and PR #103).
- Read as an effective theory valid only at scales longer than √β, the growth at large ℓ may be an artefact. But the inner horizon sits at r₋ ≈ √β, which is the scale where that reading stops working.

**What would refute it:** a covariant theory with bounded curvature whose spherical black holes have an inner horizon and whose twist modes keep T′ > 0, or an error in the proofs above.

## 5. Prior work

Read only through abstracts and search summaries, since arXiv is not reachable from this environment.

- **Closest:** Peng, Tao, Zhu and Cai, [2611.06460](https://arxiv.org/abs/2611.06460), report a no-go theorem for stable static regular black holes with a radial scalar in a broad class of scalar–tensor theories, including DHOST. It also uses the odd-parity wave cone. Theorem 3.1 looks like a counterpart without a scalar field, and may overlap with it.
- De Felice and Tsujikawa, [2507.11803](https://arxiv.org/abs/2507.11803): ghost and Laplacian instabilities near r = 0 for the planar black holes of the regularized tower. Consistent with §3.
- Static regular black holes in Horndeski theories, [2607.08228](https://arxiv.org/abs/2607.08228): obstructions that seem related to the failure on spheres in §1.
- Ye and Yang, [2610.30812](https://arxiv.org/abs/2610.30812): at most one inner horizon in Lovelock gravity under a curvature condition.
- Takahashi and Soda, [1008.1385](https://arxiv.org/abs/1008.1385), [1008.1618](https://arxiv.org/abs/1008.1618): perturbations and instability of small Lovelock black holes.
- Slow rotation in quasi-topological gravity: [2012.06618](https://arxiv.org/abs/2012.06618).

I did not find the statement for crossing flux, or Theorem 3.3, in these searches. No novelty is claimed.

## Reproduction

```bash
python3 -I -B verify_rotation.py     # numpy only, about 30 s on 4 cores
python3 -I -B verify_wall.py         # sympy; angular_coupling covers the identities in section 3
```
