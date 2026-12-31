# Equilibrium resolution obstructions

What happens when you try to close a coarse description of a physical system, and what breaks when you cannot. This study proves four things about that gap and formalizes the algebraic core in Lean.

## What is here

**A sharp area bound for charged rotating configurations.** In an axisymmetric tube with a scalar curvature constraint, one family of test functions proves `(8 pi J / A)^2 <= (1 + lambda - s)(1 + lambda/3 + s)`, where `lambda` measures the curvature bound and `s` the charge squared. Smooth constraint data attain equality. The proof gives a computable loss when the constraint is only approximately satisfied.

**A stronger entropy budget for coarse graining.** Tracking actual versus predicted block probabilities over many steps, the one-norm error `e_T` satisfies `e_T^2/2 + e_T^4/36 <= D_0 + sum(m_t - b_t)`, where `m_t` is the forward transition mismatch and `b_t` is an exact reverse-conditional subtraction. Both constants are sharp; three atoms suffice to show it.

**Cutoff-dependent contraction.** For Fourier-truncated equilibria, the linear error costs `max(delta, C_N) + L/lambda_1(N)` in the direct sum one-norm. Sixteen scalar certificates (12 Kuramoto-Sivashinsky, 3 Swift-Hohenberg, 1 vorticity) are included with exact rational arithmetic.

**Counterexamples to a universal commutator identification.** Nine explicit constructions show that a single scalar operator norm cannot simultaneously fix the sign of entropy change, determine a spectral gap, guarantee symplecticity, invert a single measurement, or decide how a clock continues.

## Verification

`lean/` contains 33 theorems in Lean 4.37.1 with `Init` as the only import. Zero `sorry`, zero project axioms. Build with `lake build` inside `lean/`.

`verify_equilibrium_obstructions_exact.py` replays all arithmetic in exact rational arithmetic: 162 four-step finite trials, 16 scalar rows, equality data at 17 rational latitudes, and 519 mutation rejections (349 pinned input changes, 170 independent controls). Run `python3 run_r4.py` to execute under three interpreter profiles and compare against `R4.txt`.

The root `SHA256SUMS` covers the root study files; the related substudies below keep their own manifests. `ProofDependencies.tsv` lists each theorem's axiomatic dependencies.

## Context

This study responds to the entropic Madelung equilibrium thread in #101, the rotating interior and clock wall results in #102, and the saturation exponent and coarse-graining connections in #104. The full mathematical arguments, hypotheses, and open questions are in [REPORT.md](REPORT.md).

Related substudies: [amin attack](amin_attack/README.md), [kappa spin](kerr_newman_kappa_spin/README.md), [phase 2 polar](kerr_newman_phase2_polar/README.md), [bounce 4](kerr_newman_phase2_polar/bounce4/README.md), [third-bounce diagnosis](kerr_newman_third_bounce_diagnosis/README.md), and [fourth-bounce replication](kerr_newman_fourth_bounce_replication/README.md).
