# Adding rotation to the repaired wall (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. Labels as in [REPAIRED_WALL.md](REPAIRED_WALL.md): PROVED, CHECKED, HAND, KNOWN. Here CHECKED means [`verify_rotation.py`](verify_rotation.py): the full covariant field equations, evaluated on random time-dependent spacetimes to rounding error.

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

## 3. Beyond first order

In progress. Spin at second order excites non-spherical modes (ℓ ≥ 2), whose coupling is different from the one above. `verify_rotation.py` already measures it, and it can change sign.

## Reproduction

```bash
python3 -I -B verify_rotation.py     # numpy only, about 15 s on 4 cores
```
