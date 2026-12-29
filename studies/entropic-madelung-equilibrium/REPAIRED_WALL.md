# A repaired logarithmic wall (working draft)

**Status:** work in progress, 2026-12-29. Each claim below carries its own label. Nothing here is peer reviewed.

- **CHECKED**: verified by computer algebra.
- **HAND**: derived by hand, not yet checked by machine.
- **CONJECTURE**: a target, not a result.
- **KNOWN**: already in the literature.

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
| 7 | A reduced 2D Horndeski action gives the null constraint `∂_v(e^{−2σ} r_v) = −4πL e^{−2σ}/(r h′)`. The vacuum side was compared at random points for h = ψ, ψ², ψ³ and ψⁿ at n = 7/2 | CHECKED (vacuum side) |
| 8 | The r_uv equation from the same action | HAND, comparison in progress |
| 9 | If independent masses multiply W at fixed r, then h must be the logarithm | HAND |
| 10 | Homogeneous cosmology: H² + k/a² = (1 − e^{−8πβρ/3})/β, so de Sitter at high density and GR at low density. Marginally bound dust never reaches R = 0 | HAND |

## The main target: the inner horizon

κ₋ ≠ 0 here in general, so the exponential blueshift is still present. The question is what it does to the geometry.

**CONJECTURE.** With continuous ingoing and outgoing null flux, the Misner–Sharp-type mass M at the inner horizon grows only linearly in advanced time, instead of exponentially as in general relativity. Because every curvature in row 3 is bounded uniformly in M, the metric then extends smoothly across the Cauchy horizon.

The hand argument uses a thin outgoing shell and goes as follows. The mass outside the shell obeys dm₊/dv ∝ f₊(r₋, m₊). In general relativity f₊ is linear in m₊, which gives e^{κv}. Here f₊ is bounded, which gives linear growth.

**Known weakness.** arXiv:2604.27980 argues that null thin shells do not exist in ordinary distribution theory for this class of theories. The argument above is therefore only motivation. The test that matters uses continuous fluxes:

    ds² = −e^{2σ} du dv + r² dΩ²
    r_uv = −e^{2σ} (r/4h′)(3h − 2ψh′)
    ∂_v(e^{−2σ} r_v) = −4πL(v) e^{−2σ}/(r h′)
    ∂_u(e^{−2σ} r_u) = −4πK(u) e^{−2σ}/(r h′)

**What would refute it:** a run with continuous fluxes in which M grows exponentially, or stays linear while the metric fails to extend.

## Limits

- Spherical symmetry only. Nothing here applies yet to Kerr, which was the transcript's actual question.
- κ₋ is not forced to zero. This is the transcript's second option, a tamed attractor.
- The Madelung or vortex sector plays no part yet.

## Prior work

These papers were read only through abstracts and search summaries, because arXiv is not reachable from this environment. Each needs checking against its text.

- Regular black holes from pure gravity, D ≥ 5: Bueno, Cano, Hennigar, [2403.04827](https://arxiv.org/abs/2403.04827). A static metric of the form in row 1 may already appear in this line of work.
- Reduced action and collapse: [2412.02742](https://arxiv.org/abs/2412.02742), [2505.09680](https://arxiv.org/abs/2505.09680). Four-dimensional versions: [2509.19016](https://arxiv.org/abs/2509.19016), [2510.25823](https://arxiv.org/abs/2510.25823).
- Mass inflation in these theories: [2601.01861](https://arxiv.org/abs/2601.01861), [2604.27980](https://arxiv.org/abs/2604.27980), [2611.04618](https://arxiv.org/abs/2611.04618).
