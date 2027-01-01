# NS388 Papers III-V and resolution-cascade convergence

This study checks finite arithmetic examples motivated by transcriptions of three unforced 3D Navier–Stokes preprints and synthetic coarse-graining examples. The upstream manuscripts are not included or pinned, so source fidelity is not replayable here. No PDE theorem or exact bridge to an NS388 operator is established.

## What is here

**Transcribed formulas attributed to Papers III, IV, V.** 37 check groups (including literal and constructed-example comparisons) cover the shear-instability generator, sublinear harmonic gain, balance equations, energy identities, Leray projection symbols, Couette flow integrals, return operator contractions, and dimension counts.

Further checks cover cascade clock recursions, frame scaling laws, direct transfer bounds, truncation estimates, viscosity reduction, amplitude-viscosity scaling, dilation operators, and returning profile conditions.

The remaining checks cover spectral count algebra, perturbation scaling, kick thresholds, Lorentz space formulas, and basin convergence rates. Some checks contrast alternative values; others are literal or circular constructions. No universal mutation coverage is claimed; P3-13 is transcription only.

**Synthetic coarse-graining calculations and registry.** 46 checks include finite examples and hygiene/registry checks; no NS388 operator enters them.

Four example themes are the commutation-defect formula, generic Mori-Zwanzig projection identity, finite masking, and early-warning in a chosen feedback recurrence. Zero defect is equivalent to kernel invariance, not commutation.

Ten boundaries are marked NO_FORCED_LINK, meaning no exact shared operator is established here.

**Separate finite arithmetic implementation.** 278 comparisons pass; 16 marker or reflexive entries are now uncounted notes. It includes negative controls and literal checks, does not read the source preprints, and does not establish source fidelity.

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
| `NS388_PAPERS345_OPERATORS.md` | Transcribed formulas with historical line references |
| `CONTINUUM_NS388_CONVERGENCE.md` | Synthetic examples and comparison boundaries |
| `RECURSIVE_WHY_PEEL_NS388_P345.md` | Independent audit method: provenance, discrimination, boundary, and exactness sieves |
| `verify_ns388_papers345.py` | 37 check groups on transcribed formulas |
| `verify_continuum_ns388_convergence.py` | 46-check synthetic verifier (includes hygiene and registry) |
| `verify_ns388_p345_independent.py` | 278-comparison separate arithmetic implementation; 16 uncounted notes |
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

10. The actual cascade construction (the transcribed formulas and examples do not establish the fluid realization)

Additional NO_FORCED_LINK boundaries: [equilibrium-resolution-obstructions](../equilibrium-resolution-obstructions/REPORT.md), §§4.1–4.4, defines local block coarse-graining, uniform lift and coarse entropy/relative-entropy identities with a many-step budget. No connection to an NS388 operator is established here; no discrete shell-cascade map is identified in this study.

No exact pressure-feedback threshold exists, the mod-10007 certificate shares no operator with coarse-graining, the Pinsker `sqrt(2D)` bound is not decidable in pure rational arithmetic.

The "sustained ratchet" reading of the Q^2 instance is falsified (it is a one-step transient).
