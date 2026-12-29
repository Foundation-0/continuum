# Does torsion protect the inner horizon? (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. Labels as in [REPAIRED_WALL.md](REPAIRED_WALL.md): PROVED, CHECKED, HAND, KNOWN. Here CHECKED means [`verify_torsion.py`](verify_torsion.py). Units G = ħ = c = 1.

## The question

[DIRAC.md](DIRAC.md) ended with one more candidate. If spacetime can respond to spin (Einstein–Cartan theory), Dirac matter feels an extra contact force. It vanishes in empty space, and where two streams cross at the inner horizon it grows as fast as the mass. Could it act as a wall that switches on only where it is needed?

## Result

**No, whichever way the force pushes.** The estimate of its size was right, but size is not enough. The force enters the equations only through terms that die away at the inner horizon. The mass still grows exponentially at the same rate.

## 1. The contact force

Torsion does not propagate, so it can be solved for and removed. For the minimal theory this leaves general relativity plus

    −(3/16) κ_G A_a A^a,     κ_G = 8π,     A^a the axial current of the Dirac field.

KNOWN (Hehl and co-workers; cited from memory). The coefficient is CHECKED here from the three facts it rests on.

Take two crossing radial streams of light-like Dirac matter. For each one A^a = ±j^a, with the sign set by its handedness. Then, up to a term that only renames the fluxes (CHECKED):

- **The uv part of the stress cancels.** Only a sideways pressure is left, P = 2g e^{−2σ}n k/r⁴ = ∓(3/8)κ_G |j₁·j₂|. It is negative for streams of equal handedness and positive for opposite ones.
- **The two fluxes are no longer separately conserved.** With q = −r_v and p = −r_u,

      L_u = λ q n k/r³,     K_v = λ p n k/r³,

  where L, K are the energy fluxes, n(v) and k(u) the particle fluxes, and λ is a constant of either sign.
- Everything else in the system of REPAIRED_WALL.md is unchanged.

If n and k are measured by the energy fluxes the streams start with, then |λ| = 3/(2ω₁ω₂) for frequencies ω₁, ω₂ (HAND).

## 2. Theorem: mass inflation survives

**Theorem.** Take a charged black hole in general relativity with κ = |κ₋| > 0. Let the ingoing flux be L₀(v) ≍ v^{−P} with P > 1, the outgoing flux K₀(u) > 0 and smooth for u ≥ u₀, and λ any real number. Then near the early part of the Cauchy horizon

1. L/L₀ → 1 as v → ∞, and |K/K₀ − 1| is as small as we like if the initial v₀ is large;
2. for every ε > 0, the mass on each later ray grows at least like v^{−P}e^{κ(1−ε)v}.

PROVED, in the mean-field description of §1.

*Proof of 1.* The uv Einstein equation contains the charge but no contact term, and it can be written in two ways:

    (rp)_v = (rq)_u = (e^{2σ}/4)(1 − Q²/r²).

At the inner horizon r₋² < r₋r₊ = Q², so for r < Q both products decrease. Hence p ≤ Cp(u, v₀), and q ≤ Cq(u₀, v), which is half of F on the first ray and falls like v^{−P}. The radius stays above r₋/2 for u close to u₀, because r(u₀, v) − r(u, v) = ∫p du. Now integrate the two flux equations:

    |L − L₀| ≤ C|λ| L₀(v) v^{−P} (u − u₀),     |K − K₀| ≤ C|λ| K₀ ∫_{v₀}^∞ L₀ dv.

*Proof of 2.* Let a = F/2q and y = ln a, so a = 1 on u = u₀. The remaining equations are M_v = La, y_u = K/(rp) and (ln p)_v = f_r/2a. They give

    ∂_v y_u = y_u [ −(f_r/2) e^{−y} + q/r + K_v/K ].

By part 1 the last term is at most Cν(v) with ν = |λ|L₀ integrable. While M is within a small δ of its initial value, −f_r/2 ≥ κ(1 − ε). Integrating over u,

    y_v ≥ κ(1 − ε)(1 − e^{−y*}) − C(ν + L) y,

where y* is the value of y at which M has moved by δ, or y itself if it has not. The part of the integral with M > m + δ is included in the last term. There f_r ≤ 2M/r², and M e^{−y} ≤ m e^{−y} + CL as long as a has been growing exponentially, which the inequality itself guarantees. Where M has moved by δ, a is at least of order 1/L, so e^{−y*} → 0. For u > u₀ we have y > 0 at the start, so y grows at the rate κ(1 − ε), and M_v = La. ∎

**Why a force of that size does nothing.** The contact pressure does grow like e^{κv}. But it acts on the mass only through L and K. There it is multiplied by r_v or r_u, and both of these vanish on the approach to the Cauchy horizon. What drives the mass is the blueshift, set by κ₋, and the contact force does not change κ₋.

**Numerical check (COMPUTED).** Charged hole with M = 1, Q² = 0.9, κ = 0.6764, L₀ = v⁻⁴, on the last ray at v = 40:

| λ | M | L/L₀ | K/K₀ | 8πP | Growth rate of M_v |
|---|---|---|---|---|---|
| 0 | 4639 | 1 | 1 | 0 | 0.5663 |
| 100 | 4660 | 1.00002 | 1.0012 | 3.4 × 10⁶ | 0.5663 |
| −100 | 4619 | 0.99998 | 0.9988 | −3.4 × 10⁶ | 0.5663 |
| 1000 | 4852 | 1.0002 | 1.0123 | 3.6 × 10⁷ | 0.5664 |
| −1000 | 4436 | 0.9998 | 0.9877 | −3.3 × 10⁷ | 0.5662 |

The expected rate without torsion is 0.5664 at this v. |λ| = 1000 corresponds to frequencies near 0.04/M, so this covers waves much longer than the hole.

## 3. What this does and does not settle

**Settled, in spherical symmetry:** the spin contact force of Einstein–Cartan theory does not stop mass inflation near the start of the Cauchy horizon.

**Not settled:**

- **The deep interior.** Published models find a bounce when a collapsing Dirac cloud reaches very high density ([1402.5719](https://arxiv.org/abs/1402.5719)). That concerns r → 0, not the inner horizon.
- The streams are treated as averages. Exchange effects between identical particles can change the coefficient, but not the form of the terms, so the theorem should still apply (HAND).
- The particle mass is neglected. The blueshift makes that a better approximation with time (HAND).
- Rotation is not covered.

## 4. Where the search stands

| Candidate protection | Why it fails at the inner horizon |
|---|---|
| The transcript's wall, det G̃ > 0 | does not act in vacuum ([THEOREM.md](THEOREM.md)) |
| Repaired curvature wall | works for exact spheres, breaks the waves otherwise ([ROTATION.md](ROTATION.md)) |
| Softer wall | keeps the waves, leaves the singularity (PR #104) |
| Spread-out Dirac matter | is lost in the collapse ([DIRAC.md](DIRAC.md)) |
| Torsion | acts too weakly on the mass (here) |

All five are classical and act locally. The next candidate is different in kind: the quantum energy of empty space, which does not vanish in vacuum and is known to be large at inner horizons. In an approximate model, Barceló, Boyanov, Carballo-Rubio and Garay ([2011.07331](https://arxiv.org/abs/2011.07331)) find that it pushes the inner horizon outwards, against the direction of mass inflation. They also say that their calculation holds only for the initial stage. This was the next thing to compute. The answer, and a different approach that gets further, are in [CLOCK_WALL.md](CLOCK_WALL.md).

**What would refute it:** a run of `verify_torsion.py` with an admissible flux in which the mass stops growing exponentially, or an error in the proof.

## Prior work

Mass inflation is due to Poisson and Israel (1990) and Ori (1991). A search on 2026-12-29 found no earlier study of torsion at a Cauchy horizon, but it was a single search, read through summaries. No novelty is claimed.

## Reproduction

```bash
python3 -I -B verify_torsion.py     # sympy and numpy, about 2 s
```
