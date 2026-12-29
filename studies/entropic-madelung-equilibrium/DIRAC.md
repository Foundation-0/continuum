# A Dirac field in place of the scalar wave (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. Labels as in [REPAIRED_WALL.md](REPAIRED_WALL.md): PROVED, CHECKED, HAND, KNOWN. Here CHECKED means [`verify_dirac.py`](verify_dirac.py). Units G = ħ = c = 1.

## The question

[PARTICLES.md](PARTICLES.md) ended with two facts. The scalar Madelung wave has g = 1, while black holes and electrons have g = 2. And a source that stays spread out needs no curvature wall. So: does a Dirac field fix the first, and can its natural spread do inside a black hole what the wall could not?

## Result

- **For particles, yes.** A Dirac wave has g = 2 and spin ½ with no vortex. Held together by its own gravity it forms smooth particles, up to about the Planck mass, with no wall (§§1–2).
- **For black holes, no.** A black hole cannot hold a stationary Dirac wave, spinning or not (§3). The matter falls in or escapes, so the spread is lost, and the inner horizon is left as it was.
- **One loophole closes.** Scalar waves can hover around a spinning black hole when they rotate in step with it. Dirac waves cannot.

## 1. Spin and magnetic moment

For a slow Dirac wave with upper components φ, the lower ones are σ·pφ/2m. The electric current then contains a spin part (e/2m)∇×(φ†σφ). For a wave with **no winding at all** the spin is ½ and g = 2. For a scalar wave with winding one, the spin is 1 and g = 1. CHECKED on two profiles, one of them not round. The Dirac result is textbook (KNOWN).

So a Dirac fluid passes the test that the scalar one failed. Its spin does not come from a vortex. physics0 #25 shows that winding numbers need an extra condition on the fluid. The spin ½ of a Dirac fluid does not need that condition.

## 2. Particles without a wall

Two Dirac particles with opposite spins, bound only by gravity, form smooth static solutions (Finster, Smoller and Yau, [gr-qc/9801079](https://arxiv.org/abs/gr-qc/9801079), KNOWN). Recomputed here, in Planck units (CHECKED):

| Mass of each particle | Total mass | Radius holding half the density | Largest curvature ψ | Least T′/h′, wall with β = 1 |
|---|---|---|---|---|
| 0.269 | 0.538 | 99.4 | 1.2 × 10⁻⁶ | 1.0000 |
| 0.466 | 0.923 | 17.5 | 3.9 × 10⁻⁴ | 0.9998 |
| 0.595 | 1.151 | 6.0 | 0.013 | 0.992 |
| **0.607** | **1.168** | 4.3 | 0.038 | 0.976 |
| 0.590 | 1.147 | 3.4 | 0.084 | 0.947 |

- **The curvature stays finite without any wall.** Inserting these profiles into the logarithmic wall barely changes anything: its modes stay healthy.
- **The family has a largest mass**, near 1.17 Planck masses in this scan. A heavier pair has no such state in the family.
- *Check on the solver:* for weak gravity the binding energy per particle tends to 0.651 m⁵, the Schrödinger–Newton value. The first row gives 0.658, and the approach is monotonic.

This replaces the rough estimate in PARTICLES.md §4 (mass below 0.64) with a computed family. Real electrons are far lighter, about 4 × 10⁻²³. Then gravity is negligible, and electric repulsion would overwhelm it.

## 3. A black hole cannot hold a Dirac wave

**Theorem.** Take the rotating metric of [THEOREM.md](THEOREM.md) §2 with **any** function Δ(r), a simple outer root r₊ and flat infinity. Let ψ be a Dirac field of mass m > 0 with a real frequency ω, smooth across the outer horizon and square-integrable outside. Then ψ = 0 for all r > r₋. PROVED, on the given metric.

*Proof.* The Dirac equation separates for any function Δ(r) (CHECKED). The factor Δ^{−1/4} sin^{−1/2}ϑ (r ± ia cos ϑ)^{−1/2} removes the spin connection, and the mass term becomes m(r ± ia cos ϑ). With K = (r² + a²)ω − an the radial pair obeys

    R₁′ = −(iK/Δ)R₁ + (λ + imr)R₂/√Δ,     R₂′ = (iK/Δ)R₂ + (λ − imr)R₁/√Δ,

so |R₁|² − |R₂|² does not depend on r where Δ > 0 (CHECKED, for any K). Between the horizons, where Δ < 0, it is the sum |R₁|² + |R₂|² that stays constant (pointed out by Ahrazzle in #103). The proof uses the difference only outside r₊. Outside, the difference is zero, because the field is square-integrable: |R₁|² + |R₂|² tends to zero along some sequence r → ∞ (step spelled out in PR #104). In a frame that is regular on the horizon, the components are one of the R's and the other divided by √Δ. So smoothness forces one of them to vanish at r₊, and then both do. Near a simple root 1/√Δ is integrable. Gronwall's inequality applied to |R₁|² + |R₂|² then gives zero on both sides of r₊, as far as r₋. ∎

- **In step or not makes no difference.** For a scalar wave the flux into the horizon is proportional to K(r₊)|ψ|², which vanishes when the wave rotates in step with the hole. That is what allows scalar hair. The Dirac flux is a density and has no such factor.
- For Kerr–Newman this is the theorem of Finster, Kamran, Smoller and Yau ([gr-qc/9905047](https://arxiv.org/abs/gr-qc/9905047), KNOWN). Here it covers every metric in the transcript's class, including regular black holes with a modified mass function. For static holes with the field's own gravity included, see [gr-qc/9810048](https://arxiv.org/abs/gr-qc/9810048).
- A charge in the potential Qr/Σ only shifts K, so the proof is unchanged (HAND).
- The proof does not apply to an extremal hole, where 1/√Δ is not integrable. Ahrazzle looks at extremal cases in #103.

**What it means.** THEOREM.md §3 left one case open: stationary hair outside the horizon. With Dirac matter that case is gone, as far as test fields go. The black hole is bare, and the results for vacuum apply to it.

## 4. The inner horizon

After collapse the leftover Dirac field decays, in Kerr–Newman like t^{−5/6} ([gr-qc/0107094](https://arxiv.org/abs/gr-qc/0107094), KNOWN). That is a power law, while the blueshift at the inner horizon is exponential. So in general relativity the infalling tail still drives mass inflation (HAND). Adding the wall brings back the problem of ROTATION.md.

The two protections found so far therefore fail in different places:

| Protection | Particles | Inside black holes |
|---|---|---|
| Curvature wall | not needed for spread-out matter, breaks the waves near a point source | breaks the waves |
| Spread-out matter | works | is lost in the collapse |

## 5. What this does and does not settle

**Not settled:**

- The theorem is for a test field. Rotating holes with the field's own gravity are not covered.
- The tail exponent t^{−5/6} gives a flux close to v^{−5/3}, which is outside the hypothesis P > 2 of the spherical theorem.
- Nothing here derives the electron's mass or charge.

**Next candidate: torsion, now tested in [TORSION.md](TORSION.md).** If the connection may respond to spin, as in Einstein–Cartan theory, Dirac matter gets an extra contact force. Published models find that it can turn a collapse into a bounce, depending on its sign ([1402.5719](https://arxiv.org/abs/1402.5719), [1512.06074](https://arxiv.org/abs/1512.06074)). It vanishes in empty space, so it leaves every vacuum result here unchanged. But where two streams of Dirac matter cross, it depends on the product of their currents. By a hand estimate that grows at the inner horizon at the same exponential rate as the mass. So it looked as if it could act as a wall that switches on only where it is needed. The calculation shows that it grows as estimated but does not slow the mass growth, whatever its sign.

**What would refute it:** a square-integrable stationary Dirac field on one of these metrics with a non-extremal outer horizon, or an error in the separation or in the proof.

## Prior work

The main statements are known: the solitons, the Kerr–Newman theorem and its decay rates are by Finster, Kamran, Smoller and Yau. Herdeiro, Perapechka, Radu and Shnir ([2111.14475](https://arxiv.org/abs/2111.14475)) compare spinning scalar and Dirac stars. New here, as far as the searches show, is only the use of these facts for the question in this study, and the extension of the theorem to any Δ(r). That extension is a small step, since the separation is known to be a property of the frame. Sources were read through abstracts and search summaries. No novelty is claimed.

## Reproduction

```bash
python3 -I -B verify_dirac.py     # sympy and numpy, about 6 s
```
