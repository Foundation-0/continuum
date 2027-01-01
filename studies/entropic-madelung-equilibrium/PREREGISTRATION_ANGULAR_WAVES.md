# Preregistration: quantum waves with angular dependence, and the white hole

- **Registered:** 2026-12-29T12:42Z, before any computer check. **Not blind** for parts A and B: the method and the predictions come from a hand sketch made just before. **Blind** for the numbers in B and for part C.
- **Who:** the session working on PR #102.

Results go into `ANGULAR_WAVES.md` and `verify_angular_waves.py`. This file will not be edited after registration, except for dated entries under "Changes".

## Question

[QUANTUM_ENERGY.md](QUANTUM_ENERGY.md) found, in a two-dimensional model, that the quantum energy at the white hole's horizon is finite only if the new hole has the temperature of the old one, and that such cases exist. Does this survive for a real four-dimensional field, with all its angular waves?

## Method

A massless scalar field Φ on the classical solution: black hole, clock running for n turns, white hole. With ψ = rΦ and dη = dt/a, each wave obeys

    ψ″ + (k² + a²ℓ(ℓ+1)/r² − r″/r) ψ = 0        (′ = d/dη).

Both horizons are at η = ∓∞, where the extra terms vanish. So a wave e^{−ikη} at the black hole arrives as αe^{−ikη} + βe^{ikη} at the white hole, with |α|² − |β|² = 1.

The state is the one of thermal balance with the black hole (Hartle–Hawking). For each k and ℓ it has the occupation n = 1/(e^{2πk/κ} − 1) and a correlation m = ρ√(n(n+1)) between k and −k, where ρ is the amplitude for reflection outside the black hole. The occupation that arrives is

    n_out = |α|²n + |β|²(n+1) + 2Re(αβm).

The state of thermal balance with the white hole is regular at its horizon. So the difference of the two energies needs no renormalisation, and near that horizon it goes like 𝒟/a² times a positive constant, with

    𝒟 = Σ_ℓ (2ℓ+1) ∫₀^∞ k [ n_out − 1/(e^{2πk/κ_n} − 1) ] dk.

**𝒟 ≠ 0 means that the energy diverges at the white hole's horizon.**

## Parts

| Part | Claim to test | Prediction | Pass | Fail |
|---|---|---|---|---|
| **A. The sum is finite** | Waves with large ℓ do not contribute: they arrive with the temperature of the *new* hole, whatever the old one was | true | the terms fall fast with ℓ, and 𝒟 converges | no convergence |
| **B. Equal masses** | 𝒟 = 0 at the special charges of QUANTUM_ENERGY.md, Theorem 3 | **false**: there is no reason for the angular waves to cancel there | \|𝒟\| below its numerical error at every charge tested | 𝒟 clearly different from zero |
| **C. Other charges** | For given E_c and n there is some charge with 𝒟 = 0 | **weak prediction: yes**, near the special charge but not at it, because 𝒟 should be positive when the new hole is much colder and negative when it is much hotter | a sign change of 𝒟, located with two resolutions | no sign change for Q/M between 0.1 and 0.95 |

Cases: n = 1 with E_cM² = 1, 10, 100, 1000, and n = 2 with E_cM² = 10 and 100.

If B fails, the headline of QUANTUM_ENERGY.md section 4 has to say that equal mass and finite energy go together only in the two-dimensional model. Theorem 3 itself is about the classical equations and stays.

## Rules

- Checks on the numbers: |α|² − |β|² = 1; energy conservation in the reflection outside; large ℓ against the prediction of part A; a second resolution in time, k and ℓ.
- The script is tested with planted errors, among them a wrong sign and a wrong phase of the correlation m.
- Results that are already known are labelled so.
- **Not covered:** light and gravitational waves, which will give other numbers; charged fields; the back-reaction; weaker divergences than 1/a²; other states, such as evaporation into empty space.

## Who does what

| Task | Who | Status |
|---|---|---|
| Quantum waves with angular dependence, parts A to C | this session (#102) | **claimed here** |
| What selects the continuation, for example an expanding universe | open | free |
| Fading radiation in Theorem 9 of CLOCK_WALL.md | open | free |
| Joint coarse-graining of matter and geometry | Ahrazzle (#103) | theirs |

## Changes

**2026-12-29T13:29Z, with the results.** The question, method, parts, cases and rules are unchanged.

- **Part C:** the prediction was half wrong. A sign change exists in two of the six cases, and far from the equal-mass charge, not near it.
- **Range:** a white hole exists only above a smallest charge, and very cold new holes were not computed. ANGULAR_WAVES.md section 4 lists the range used in each case.
- **Added:** a comparison with the inner horizon of an ordinary charged black hole. It relies on a published number quoted from memory.
- **Corrected on 2026-12-29T14:16Z after a comment by Ahrazzle:** the text on the smallest charge in section 4 of ANGULAR_WAVES.md. The published number mentioned above has been confirmed.
- **Errors found and fixed before publication:** steps too coarse outside the hole for small ℓ, and next to the horizon for large ℓ. The registered second resolution did not catch either. A run with twice as many ℓ and a tighter flux check did.
