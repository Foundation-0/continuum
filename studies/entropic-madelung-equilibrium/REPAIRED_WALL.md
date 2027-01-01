# A repaired logarithmic wall (working draft)

**Status:** work in progress, 2026-12-29. Each claim below carries its own label. Nothing here is peer reviewed.

- **PROVED**: written proof in [REPAIRED_WALL_PROOF.md](REPAIRED_WALL_PROOF.md), not peer reviewed.
- **CHECKED**: verified by computer algebra with [`verify_wall.py`](verify_wall.py).
- **COMPUTED**: a numerical result, reproducible with [`inner_horizon.py`](inner_horizon.py).
- **HAND**: derived by hand, not yet checked by machine.
- **KNOWN**: already in the literature.

## Main result

In spherical symmetry, replacing the transcript's wall by the logarithm of the curvature of the round spheres gives a black hole whose inner horizon keeps κ₋ ≠ 0 but stays smooth when ingoing and outgoing null flux cross there. The mass grows linearly in time instead of exponentially, and the metric extends smoothly across the Cauchy horizon into de Sitter space of radius √β (PROVED under the hypotheses listed with the proof, and COMPUTED).

This is the transcript's second option, a tamed attractor. It is obtained in a different action and without rotation, so it does not answer the original question about Kerr.

**It does not survive non-spherical perturbations in the theories tested so far.** [ROTATION.md](ROTATION.md) shows that in Lovelock-type theories, a wall that bounds the curvature makes modes with ℓ ≥ 2 grow without control before the inner horizon is reached.

## Why a repair is needed

[THEOREM.md](THEOREM.md) shows that the transcript's wall cannot work as written. It is built from the Ricci tensor, so it equals the identity on every vacuum solution, Kerr included, and it never sees the blueshift at the inner horizon.

The idea behind it, a logarithm that diverges before the geometry becomes singular, can be kept if the wall is built from a curvature that is nonzero in vacuum. In spherical symmetry there is a natural choice, the curvature of the round spheres:

    ψ = (1 − (∇r)²)/r²,     W = 1 − βψ,     wall at W = 0.

This is a **different action** from the transcript's and from Bianconi's. It is a model of the mechanism, restricted to spherical symmetry.

## The field equation

Impose −ln W = 2βM/r³, where M is the mass inside radius r (G = c = 1). Equivalently

    h(ψ) = 2M/r³,     h(ψ) = −ln(1 − βψ)/β = ψ + βψ²/2 + β²ψ³/3 + …

Theories with field equation h(ψ) = 2M/r³ for a chosen function h are KNOWN (two-dimensional Horndeski and quasi-topological gravity, see Prior work). Only the choice of h is suggested by the transcript, and that choice may also be in the literature already.

## Results so far

| # | Claim | Label |
|---|---|---|
| 1 | Static solution f = 1 − (r²/β)(1 − e^{−2βM/r³}). At large r, f = 1 − 2M/r + 2βM²/r⁴ + O(β²) | CHECKED |
| 2 | W = e^{−2βM/r³} is strictly between 0 and 1 for r > 0. The wall is reached only at r = 0 | CHECKED |
| 3 | f″, f′/r and (1−f)/r² equal 1/β times functions of y = 2βM/r³ alone, bounded for all y ≥ 0. So the curvature has a bound that depends on β and not on M | CHECKED |
| 4 | The centre is de Sitter with radius √β (the three functions tend to −2, −2, 1) | CHECKED |
| 5 | First law dM = T dS with M = −(r₊³/2β) ln(1 − β/r₊²) and S = πr₊² + πβ ln(r₊² − β) + const | CHECKED |
| 6 | The effective coupling is 1/h′(ψ) = W, so gravity switches off exponentially at the wall | CHECKED |
| 7 | The reduced 2D Horndeski action gives the two double-null equations used below: the null constraint (vacuum side) and the r_uv equation. The variation is exact for h = ψ, ψ², ψ³ and ψⁿ, and is compared at random points (n = 7/2 for the last) | CHECKED |
| 8 | For any h, those equations are equivalent to the first-order system below | CHECKED |
| 9 | If independent masses multiply W at fixed r, then h must be the logarithm | HAND |
| 10 | Homogeneous cosmology: H² + k/a² = (1 − e^{−8πβρ/3})/β, so de Sitter at high density and GR at low density. Marginally bound dust never reaches R = 0 | HAND |

## The main target: the inner horizon

κ₋ ≠ 0 here in general, so the exponential blueshift is still present. The question is what it does to the geometry.

arXiv:2604.27980 argues that null thin shells do not exist in ordinary distribution theory for this class of theories, which would undermine the usual thin-shell argument. So everything below uses **continuous** ingoing and outgoing null flux.

### Reduced system

    ds² = −e^{2σ} du dv + r² dΩ²
    r_uv = −e^{2σ} (r/4h′)(3h − 2ψh′)
    ∂_v(e^{−2σ} r_v) = −L(v) e^{−2σ}/(r h′)
    ∂_u(e^{−2σ} r_u) = −K(u) e^{−2σ}/(r h′)

The factor 4π is absorbed into the fluxes L and K. In the trapped region put p = −r_u, q = −r_v, F = −(∇r)² > 0 and a = F/2q. The whole system becomes (CHECKED, for any h)

    M_v = L F/2q = L a,     M_u = K F/2p,     p_v = q_u = f_r pq/F,     (ln a)_u = K/(r p h′),

where F and f_r are the static functions evaluated at (r, M). The gauge is a = 1 on the first outgoing ray that carries flux.

### Numerical result (COMPUTED)

Ingoing flux L = v⁻⁴, constant outgoing flux, β = 0.5, final mass 1. Here κ = |κ₋|, V = ∫dv/2a is a coordinate that stays finite at the Cauchy horizon, and R_VV is the Ricci component along the ingoing null direction in that coordinate.

| Theory | Growth of M | Final M_v ÷ prediction | R_VV at the Cauchy horizon |
|---|---|---|---|
| General relativity with charge, h = ψ | exponential, measured rate 0.5873 against 0.5873 expected | 0.9945 | grows exponentially |
| Hayward type, h = ψ/(1 − βψ) | linear | 0.9999 | grows like a power of v, exponent rising 1.55, 1.68, 1.75, 1.79 towards 2 |
| **Logarithmic wall**, h = −ln(1 − βψ)/β | linear | 0.9999 | falls faster than any power, about 10⁻⁷¹ by v = 240 |

The table follows a ray that starts just below r₋, which is outside the region the theorem covers (pointed out in PR #104). `inner_horizon.py` therefore also follows a ray that is trapped from the start. It gives the same ratios, 0.9945, 0.9999 and 0.9999.

The prediction is M_v = F(r₋, M) · κr₋h′(r₋)/2 · (1 − P/κv + …) for L ∝ v^{−P}. At late times F tends to r₋²/β − 1 in the last two theories, so M_v tends to a constant.

Both bounded theories stop the exponential growth. **Only the logarithm also removes the null singularity in this comparison.** With the Hayward-type function the scalars stay bounded, but the curvature felt by an observer crossing the horizon still diverges.

### Theorem (PROVED)

Take ingoing flux L ≍ v^{−P} with P > 2, and any smooth outgoing flux K ≥ 0 that is present from the start. For the logarithmic wall, near the early part of the Cauchy horizon:

1. M_v → (κr₋/2W₋)(r₋²/β − 1), where W₋ = 1/h′ at r₋. The limit is the same on every outgoing ray and does not depend on K.
2. The spheres keep a finite radius, larger than √β.
3. The metric extends as a C^∞ metric across the Cauchy horizon, and may be continued as de Sitter space of radius √β.

**What singles out the logarithm.** The mass growth is linear for every bounded-curvature function h that meets the same conditions. Smoothness is decided by how fast the coupling 1/h′ switches off as M grows. If it falls only like M^{−N}, there is no C² extension once P > N. The Hayward-type function has N = 2, so it always fails. The logarithm gives e^{−2βM/r³}, which beats every power.

**What would refute it:** an error in the proof, or a run of `inner_horizon.py` with an admissible flux that shows exponential growth or a diverging R_VV for the logarithm.

## Limits

- Spherical symmetry only. Nothing here applies yet to Kerr, which was the transcript's actual question. Work on spin is in [ROTATION.md](ROTATION.md).
- κ₋ is not forced to zero.
- **The energy flux of the dust still diverges at the Cauchy horizon.** The geometry stays smooth because the effective coupling falls faster than the flux grows. Classical dust is not a reliable description there.
- The wall is reached at the Cauchy horizon (M → ∞, W → 0 at finite r). The de Sitter continuation solves the field equation only in that limiting sense, and other continuations are possible.
- The theorem covers outgoing rays close to the first one.
- The fluxes are null dust that crosses without scattering. Scattering, and fields other than null dust, are not covered.
- The Madelung or vortex sector plays no part yet.

## Prior work

These papers were read only through abstracts and search summaries, because arXiv is not reachable from this environment. Each needs checking against its text.

- Regular black holes from pure gravity, D ≥ 5: Bueno, Cano, Hennigar, [2403.04827](https://arxiv.org/abs/2403.04827). A static metric of the form in row 1 may already appear in this line of work.
- Reduced action and collapse: [2412.02742](https://arxiv.org/abs/2412.02742), [2505.09680](https://arxiv.org/abs/2505.09680). Four-dimensional versions: [2509.19016](https://arxiv.org/abs/2509.19016), [2510.25823](https://arxiv.org/abs/2510.25823).
- **Slower mass growth is already known.** Thin-shell (Ori) models of regular black holes, Hayward's included, give a late-time power law or a logarithm after a transient exponential phase: Bonanno and co-authors, [2010.04226](https://arxiv.org/abs/2010.04226), [2507.03581](https://arxiv.org/abs/2507.03581), and Borissova, [2611.04618](https://arxiv.org/abs/2611.04618), for limiting-curvature black holes. A published comment, [2212.07458](https://arxiv.org/abs/2212.07458), disputes that such black holes are free of mass inflation. The runs here also show the transient exponential phase before the linear one.
- Null shells in quasi-topological gravity: [2601.01861](https://arxiv.org/abs/2601.01861), and the objection to thin shells, [2604.27980](https://arxiv.org/abs/2604.27980).

**What was not found in the searches of 2026-12-29:** a treatment with continuous crossing flux, a proof of smoothness at the Cauchy horizon, or the criterion based on how fast 1/h′ decays. No novelty is claimed, because the papers above have not been read in full.
