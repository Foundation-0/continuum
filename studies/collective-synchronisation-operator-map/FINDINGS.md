# Findings

160 theorems on collective synchronisation, proved in Lean 4 with Mathlib. No theorem uses `sorry` or an added axiom: 157 use only `propext`, `Classical.choice` and `Quot.sound`, and 3 use none.

## Exact results

- **Invariants.** Heading norms are constant and `s·v` decays as `exp(-ηt/χ)` for any driving field. With symmetric weights, `dE/dt = -(η/χ²) Σ s·s` and total spin decays as `exp(-ηt/χ)`.
- **Reversible and dissipative split.** The spin equations are a Lie-Poisson flow on se(3) plus a positive semidefinite friction operator. Friction annihilates the energy gradient only when a bath energy coordinate is included.
- **Damping.** Modes oscillate iff `λ > η²/(4Jχ)`. For the lowest nonzero mode of a free segment this means `L < 2π sqrt(Jχ)/η`. The best worst-case relaxation uses `η = 2 sqrt(χJλ_1)`.
- **Time step.** Centred friction decays iff `0 < Δt²(J/χ)λ < 4`. One-sided friction tightens the upper limit to `4 - 2ηΔt/χ`.
- **Delay.** Stable iff `τ < arctan(η/(χω_c))/ω_c`, and `τ < η/K` always suffices.
- **Kernels.** The normalised one-dimensional kernel is a loxodromic one-parameter subgroup with rate `-κ` and twist `k`.
- **Far field.** For the `1/r` kernel the relative order-`p` remainder is at most `ρ^(p+1)/(1-ρ)`, attained by aligned points.
- **Schedules.** A wavefront never finishes later than a barrier. When the slow stage rotates over an odd number `M` of stages, the barrier loses at least `(b-a)((M-1)q - M)` over `Mq` waves.

## Obstructions

- Friction with a symmetric Hessian cannot generate rotation: `v × b = -MHv` for all `v` forces `b = 0`.
- At zero friction every positive delay destabilises every mode with `λ > 0`.
- At zero friction, total spin is conserved for every configuration iff the weights are symmetric. The points 0, 2, 3 with `k = 1` already break this.
- A directed nearest-neighbour graph on five planar points has a non-real Laplacian eigenvalue and grows at zero friction.
- At zero friction, the union graph restores spin conservation, though it can still be disconnected (0, 1, 10, 11 with `k = 1`).
- For two opposite rays with distinct positive radii in each list, the spherical cross-kernel matrix has full rank for every sample size. No fixed-rank separable representation is exact on all such inputs.
- A matrix with an eigenvalue of modulus other than 1 preserves no inner product, and neither does the parabolic `[[1,1],[0,1]]`.
- For inverse-square kernels no truncation constant is independent of `p`.

## Evidence and limits

The archived default replay of the pre-docstring-edit source records acceptance of all 46366 used declarations and second-checker agreement. This receipt does not replay the current source; the README lists both source hashes and the exact scope of the changes. The additional replay of unused imports was not completed. The archived oracle run passed 49 checks (46 exact, 3 floating point) and rejected 35 controls. The C49 label in the transcript was mechanically corrected without rerunning the oracle.

Many of these facts are classical, and no novelty is claimed. Well-posedness, screened kernels and the cost of building expansions are not proved; section 9 of the operator map has the full list.
