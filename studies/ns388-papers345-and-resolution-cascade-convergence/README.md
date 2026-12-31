# NS388 Papers III-V and resolution-cascade convergence

This study verifies the discrete mathematical operators inside three unforced 3D Navier-Stokes preprints (Papers III, IV, V) and tests whether they share exact structure with the continuum coarse-graining formalism. All 377 checks pass in pure integer and rational arithmetic. The infinite-dimensional PDE claims are explicitly marked as not verified here.

## What is here

**Discrete operators from Papers III, IV, V.** 37 exact checks cover the shear-instability generator, sublinear harmonic gain, balance equations, energy identities, Leray projection symbols, Couette flow integrals, return operator contractions, and dimension counts.

Further checks cover cascade clock recursions, frame scaling laws, direct transfer bounds, truncation estimates, viscosity reduction, amplitude-viscosity scaling, dilation operators, and returning profile conditions.

The remaining checks cover spectral count algebra, perturbation scaling, kick thresholds, Lorentz space formulas, and basin convergence rates. Every check is mutant-killing: each one fails under a targeted perturbation.

**Convergence bridges and obstructions.** 46 exact checks test whether the continuum coarse-graining commutation defect shares structure with the Navier-Stokes cascade operators.

Four bridges are verified exactly: the commutation-defect formalism, the Mori-Zwanzig memory identity as pressure feedback, the resolution-horizon masking paradox, and an early-warning witness that fires strictly before macro energy explosion.

Ten boundaries are marked NO_FORCED_LINK, meaning no exact shared operator exists.

**Independent re-derivation.** 294 checks re-derive every claim from the raw preprint sources with zero shared code. Matched nulls throughout: every positive check carries a paired negative control.

## Verification

All three scripts run under three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout, zero stderr, and no bytecode cache. Pure `int`/`Fraction` arithmetic throughout. Zero floats in exact-claim paths. Zero bare asserts.

```bash
python3 -I -B verify_ns388_papers345.py
python3 -I -B verify_continuum_ns388_convergence.py
python3 -I -B verify_ns388_p345_independent.py
sha256sum -c SHA256SUMS.txt
```

## Contents

| File | Role |
| :--- | :--- |
| `NS388_PAPERS345_OPERATORS.md` | Discrete operators extracted from Papers III, IV, V with line-level citations |
| `CONTINUUM_NS388_CONVERGENCE.md` | Bridges and obstructions between coarse-graining and cascade operators |
| `RECURSIVE_WHY_PEEL_NS388_P345.md` | Independent audit method: provenance, discrimination, boundary, and exactness sieves |
| `verify_ns388_papers345.py` | 37-check verifier for Papers III-V discrete operators |
| `verify_continuum_ns388_convergence.py` | 46-check verifier for convergence bridges and obstructions |
| `verify_ns388_p345_independent.py` | 294-check independent re-derivation with matched nulls |
| `SHA256SUMS.txt` | Checksums for all files in this directory |

## NO_FORCED_LINK boundaries

The following are analytic PDE claims that depend on infinite-dimensional function spaces. They are not reducible to finite-dimensional exact arithmetic and are explicitly not verified here:

1. Existence of the chamber solution (Paper III, Theorem 1.1)

2. Exact local control of velocity readings (Paper III, Theorem 1.2)

3. Persistence under viscous preparation (Paper III, Theorem 1.3)

4. Stable first singularities (Paper IV, Theorem 1.1)

5. Localization from transfers (Paper IV, Theorem 3.2)

6. Stable returning profiles (Paper V, Theorem 1.5)

7. Preparation across viscosities (Paper V, Theorem 1.1)

8. Homotopy type of the common basin (Paper V, Theorem 1.8)

9. All exponential-in-shear stability estimates

10. The actual cascade construction (the discrete operators verified here are scaffolding, not the fluid realization)

Additional NO_FORCED_LINK boundaries in the convergence stream: no local-resolution operator exists in the continuum repo, no equilibrium-entropy functional is instantiated, no discrete shell-cascade map exists.

No exact pressure-feedback threshold exists, the mod-10007 certificate shares no operator with coarse-graining, the Pinsker `sqrt(2D)` bound is not decidable in pure rational arithmetic.

The "sustained ratchet" reading of the Q^2 instance is falsified (it is a one-step transient).
