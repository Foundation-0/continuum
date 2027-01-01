# Particles and black holes under the same wall (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. Labels as in [REPAIRED_WALL.md](REPAIRED_WALL.md): PROVED, CHECKED, HAND, KNOWN. Here CHECKED means [`verify_particles.py`](verify_particles.py).

## The test

If the theory is right, it should say the same thing about a black hole with spin or charge as about a particle with spin or charge. They solve the same equations. A particle is the case that is too light for its charge, or too spread out, to have a horizon.

## Result

| Question | Black hole | Particle | Same? |
|---|---|---|---|
| Magnetic moment | g = 2, for every wall (§1) | the real electron has g ≈ 2, but the study's scalar Madelung wave has **g = 1** | **No**, until the matter has spin ½ |
| Mass at a point, curvature bounded | twist modes grow without limit | the same (§2) | Yes |
| Charge at a point, logarithmic wall | healthy modes if the charge is large enough (§3), unbounded curvature at the centre (§2) | healthy modes by a huge margin, unbounded curvature at the centre | Yes |
| Spread-out source | cannot stay spread out once it has collapsed | healthy, and the wall is not needed (§4) | One criterion for both |

Two conclusions:

- **The wall treats both alike, and fails both alike.** Bounding the curvature of a point source breaks the non-spherical modes, whether the source is a mass or a charge and whether or not there is a horizon.
- **The test points to a missing ingredient.** The matter field has to be a spinor. The scalar wave used so far gives half the magnetic moment that black holes and electrons share.

## Setting

A "Lovelock-type" theory as in [ROTATION.md](ROTATION.md) §3, with ordinary Maxwell theory added, G = ħ = c = 1. A static point source of mass M and charge Q gives

    h(ψ) = H(r) = 2M/r³ − Q²/r⁴,     f = 1 − r²ψ,     T = r h′(ψ(r)).

As before, the coupling rule Z = h′ is an assumption for the spherical logarithm. Mass makes H positive. Close to a point charge H is negative.

## 1. Magnetic moment

**Theorem 1.** For every wall h with h′ > 0, the charged black hole has g = 2 at first order in spin. PROVED (the two equations are CHECKED, derived from the action).

*Proof.* With frame dragging ω(r) and magnetic potential A_φ = α(r) sin²ϑ, the first-order equations are

    h′r⁴ω′ = 4Qα − 6J,          (fα′)′ = 2α/r² + Qω′.

They are solved by ω = aψ, α = aQ/r with a = J/M. This is a spin J with magnetic moment aQ = 2·QJ/(2M), so g = 2.

The solution is unique. The difference of two solutions with the same J that are regular on the outer horizon and vanish at infinity obeys (fα′)′ = [2/r² + 4Q²/(h′r⁴)]α. Multiply by α and integrate outside the horizon. The boundary terms vanish, so ∫(fα′² + [2/r² + 4Q²/(h′r⁴)]α²) = 0, and α = 0. ∎

- For general relativity this is Carter's result (KNOWN). The value matches the Dirac electron, whose small excess over 2 is a quantum correction.
- **The wall does not explain g = 2.** It only preserves it.
- **Without a horizon g is not fixed.** Uniqueness used regularity at the horizon. A point particle can carry an extra dipole, so its g depends on what it is made of.

**The scalar wave has g = 1 (HAND).** For a weakly bound charged wave √ρ e^{i(mφ − ωt)}, charge and mass flow together. The charge is 2eω∫ρ, the spin 2ωm∫ρ, the moment em∫ρ and the mass 2ω²∫ρ, up to a common factor. So g = 1. Its spin also comes in whole units of ħ, never ½.

Herdeiro, Perapechka, Radu and Shnir ([2111.14475](https://arxiv.org/abs/2111.14475)) compare full spinning charged stars and find g near 1 for scalar fields and near 2 for Dirac fields (KNOWN, read from the abstract and search summary).

This is a mismatch with the electron, not a contradiction with black holes. Matter with g = 1 can collapse to a hole with g = 2, because the magnetic moment is not conserved. But a theory in which the *same* statement holds for both needs Dirac matter.

## 2. A point source: bounded curvature breaks the modes

**Theorem 2.** Let H be monotonic near r = 0 with ∫₀ r|H′|dr = ∞. That includes any point mass and any point charge. If the curvature ψ stays bounded as r → 0, then T′ < 0 at arbitrarily small r. PROVED.

*Proof.* ψ′ = H′/h′ = rH′/T. If T′ ≥ 0 on (0, r₁], then T ≤ T(r₁) there, so |ψ(r₁) − ψ(r)| ≥ ∫_r^{r₁} ρ|H′|dρ / T(r₁) → ∞. ∎

Nothing here depends on whether a horizon exists. Where T′ < 0, the modes with angular number ℓ grow at a rate proportional to ℓ, so the evolution is not predictable:

- **Between horizons:** Theorem 3.2 of ROTATION.md.
- **Around a particle with no horizon:** the squared growth rate, divided by (ℓ−1)(ℓ+2), approaches the largest value of f|T′/h′|/r². CHECKED numerically for a mass and for a charge, including the coupling between gravitational and electromagnetic modes: 3.81 and 62.96 at (ℓ−1)(ℓ+2) = 10⁶, against limits of 3.95 and 65.25. The limit does not depend on how strong that coupling is.

**The logarithm is one-sided.** It bounds positive H only. Near a point charge

    ψ = −(e^{βQ²/r⁴ − 2βM/r³} − 1)/β,

which is far worse than without the wall. The modes stay healthy there, as Theorem 2 requires. A wall that also bounds negative H, such as h = artanh(βψ)/β, makes the charged core regular and breaks its modes (CHECKED for two such walls).

## 3. Charge can keep the modes healthy

For the logarithm T′/h′ = 1 − β(6M/r³ − 4Q²/r⁴). This is positive at every r exactly when (CHECKED)

    Q⁶ > (2187/1024) β M⁴ ≈ 2.14 β M⁴.

- **Charged black holes can pass.** With M = 1, Q = 0.9, β = 0.2 there are two horizons, at 0.758 and 1.285, and T′/h′ ≥ 0.196 everywhere. So the no-go for uncharged holes does not extend to static charged ones. In its place (‡) becomes (h′r⁴(f/r²)′)′ = −2T′ + 4Q²/r², and the charge term supplies what was missing.
- **That does not rescue the inner horizon.** Infalling and outgoing radiation raise the local mass m there, and T′/h′ depends on the local mass (HAND). It turns negative at r₋ once m > r₋³/(6β) + 2Q²/(3r₋). In the example that is 1.076, an increase of 8%. Mass inflation passes that quickly.
- **Softer walls with charge.** PR #104 describes a wall by the exponent σ = −d ln(1/h′)/d ln H and finds healthy waves for σ ≤ 1/3 without charge. With charge, wherever H > 0 (CHECKED),

      d ln T/d ln r = 1 − σ(3 − Q²/(2mr − Q²)).

  So charge only relaxes the condition, and it returns to σ ≤ 1/3 as the local mass m grows. #104's conclusion therefore holds with charge too: a wall with σ ≤ 1/3 keeps the twist modes healthy, but the curvature at the inner horizon still diverges.
- **An electron passes by a huge margin.** As a point charge it is healthy for any √β below about 4,000 km. It has far more charge than mass in these units.

## 4. A spread-out source needs no wall

Take a ball of mass M and radius R with uniform density. Outside it T′/h′ ≥ 1 − 6βM/R³, so the modes there are healthy exactly when

    R³ > 6βM.                                                          (HAND)

- **A quantum particle** is spread over at least its Compton size, R ≈ 1/M. The criterion becomes M < (6β)^{−1/4}. For β equal to the Planck length squared this is 0.64 Planck masses. For an electron 6βM/R³ is about 10⁻⁸⁹. This is an order-of-magnitude estimate, since it treats the wave as a classical source. [DIRAC.md](DIRAC.md) §2 computes actual solutions, with a largest mass near 1.17.
- **A black hole** without charge exists only for M > 0.978√β, about one Planck mass for the same β. Its mass has collapsed past any fixed R, so it always fails.

So one inequality separates the two, and the changeover is near the Planck mass. Particles are safe because their waves are spread out, which is the Madelung picture. The wall plays no part in it.

## 5. What this does and does not settle

**Settled, for these theories:** g = 2 for charged black holes with any wall, and the incompatibility of bounded curvature with healthy modes for point particles as well as black holes.

**Not settled:**

- Nothing here derives spin ½, the electron's charge or its mass.
- A real electron has a = ħ/(2Mc), far larger than its gravitational radius. The first-order result then holds only far away from it. A full spinning solution is not known in these theories.
- At the electron's own scale the classical metric is not a good description, so §§2–3 describe the theory's point solutions, not a measured electron.
- Charged black holes with healthy static modes were tested only for the twist sector.

**Next step, now done in [DIRAC.md](DIRAC.md):** replace the scalar wave by a Dirac field, whose g is 2. It gives smooth particles without a wall, but a black hole cannot hold it.

**What would refute it:** a wall with h′ > 0 whose charged black hole has g ≠ 2 at first order, a point source with bounded curvature and T′ ≥ 0 near it, or an error in the proofs.

## Prior work

- Carter (1968) for g = 2 of Kerr–Newman. It is also the preferred tree-level value for particles of any spin (Ferrara, Porrati and Telegdi, [PRD 46, 3529](https://doi.org/10.1103/PhysRevD.46.3529)).
- Takahashi, [1209.2867](https://arxiv.org/abs/1209.2867): charged Lovelock black holes are stable to vector-type perturbations. Consistent with §3.
- Dymnikova and Galaktionov, [1510.01353](https://arxiv.org/abs/1510.01353): regular spinning charged solutions from nonlinear electrodynamics, used as electron models. There the source is smooth, so Theorem 2 does not apply.

Read only through abstracts and search summaries. No novelty is claimed.

## Reproduction

```bash
python3 -I -B verify_particles.py     # sympy and numpy, about 5 s
```
