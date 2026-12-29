# Quantum waves with angular dependence, and the white hole (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. No novelty is claimed. Registered beforehand in [PREREGISTRATION_ANGULAR_WAVES.md](PREREGISTRATION_ANGULAR_WAVES.md). Labels as in [CLOCK_WALL.md](CLOCK_WALL.md); COMPUTED means [`verify_angular_waves.py`](verify_angular_waves.py). Units G = c = 1 and black-hole mass M = 1 unless stated.

## Result

**The equal-mass white hole is not a safe ending once waves around the sphere are included.** [QUANTUM_ENERGY.md](QUANTUM_ENERGY.md) found, in a two-dimensional model, that the quantum energy at the white hole's horizon stays finite exactly when both holes have the same temperature. For a real four-dimensional field that is wrong.

| Registered part | Outcome |
|---|---|
| **A.** The sum over angular waves is finite | **Pass** (COMPUTED). Waves with large ℓ arrive with the temperature of the *new* hole, whatever the old one was |
| **B.** The energy cancels at the equal-mass charges | **Fail, as predicted** (COMPUTED). In all six cases it diverges, and is positive |
| **C.** It cancels at some other charge | **Yes in two of six cases** (COMPUTED): one turn with E_cM² = 100 and 1000. **Not where I predicted** |

- **Why it fails.** The bounce is sudden, so it creates quanta. Their energy is set by the wall, not by the temperature of the black hole. In the two-dimensional model this does not happen.
- **What survives.** The classical results do: the bounce, and the white hole with exactly equal mass (Theorem 3 of QUANTUM_ENERGY.md). What fails is the claim that quantum energy singles out that white hole.

## 1. Method

A massless scalar field Φ, without coupling to curvature, on the classical solution: black hole, clock running for n turns, white hole. With ψ = rΦ and dη = dt/a,

    ψ″ + (k² + a²ℓ(ℓ+1)/r² − r″/r) ψ = 0.

At both horizons a → 0 and the waves are free. A wave e^{−ikη} at the black hole arrives as αe^{−ikη} + βe^{ikη} at the white hole.

The state is thermal balance with the black hole (Hartle–Hawking). It has occupation n = 1/(e^{2πk/κ} − 1) and a correlation m = ρ√(n(n+1)) between k and −k. Here ρ is the reflection amplitude outside the black hole. The occupation that arrives is

    n_out = |α|²n + |β|²(n+1) + 2Re(αβm).

Thermal balance with the white hole is regular at its horizon. So the difference between the two needs no renormalisation. On the slices the energy density near that horizon goes like 𝒟/(a²r²) times a positive constant, with

    𝒟 = Σ_ℓ (2ℓ+1) ∫₀^∞ k [n_out − 1/(e^{2πk/κ_n} − 1)] dk.

**𝒟 ≠ 0 means that the energy diverges there.** Below, 𝒟 is given in units of κ²/24, the stream of a single thermal wave of the black hole.

## 2. Large ℓ: the new temperature takes over

Arriving occupation divided by the thermal one of the new hole, for E_c = 100, one turn and k = κ/10 (COMPUTED):

| Q | κ_n/κ | Old thermal occupation | ℓ = 4 | ℓ = 8 | ℓ = 12 | ℓ = 16 |
|---|---|---|---|---|---|---|
| 0.40 | 5.21 | 0.147 | 0.965 | 0.9996 | 1.0000 | 1.0000 |
| 0.55 | 0.363 | 5.30 | 1.070 | 0.998 | 1.0000 | 1.0000 |

**How fast the difference falls** (found by Ahrazzle, checked here). At the moment the clock stops, the fourth time derivative of the metric jumps. That leaves a small mixing

    |β| ≈ a⁴ J₄ / (16 ω⁴),        ω² = k² + a²ℓ(ℓ+1)/r²,        J₄ = (8/9E_c)(2/r² − Q²/r⁴)³,

with a and r taken at that moment and J₄ the jump in the fourth derivative of ln r (HAND). The start of the clock adds a similar term. At fixed k the occupation differs from the thermal one by an oscillating term of order ℓ⁻⁴. For Q = 0.4, E_c = 100, k = κ/10 and ℓ = 50, Ahrazzle finds −1.407·10⁻⁸. My less precise run gives −1.50·10⁻⁸ and is still approaching that value as the steps shrink. The two jumps together allow at most 1.70·10⁻⁸.

**When k and ℓ grow together** the sum still converges (HAND). The formula for |β| holds in every direction. The term linear in β carries the factor √(n(n+1)), which falls like e^{−πk/κ_n}, so it matters only at bounded k. There the terms of the sum fall like ℓ⁻³. In all other directions only |β|² ~ ω⁻⁸ is left, and ∫∫ kℓ ω⁻⁸ dk dℓ converges. Ahrazzle has done this sum exactly for the mixing at the two joins and also finds that it converges ([comment in #102](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8189894298)). Still missing for a proof is a bound on the error in the layers next to the horizons that holds for all k and ℓ at once.

The reason for the new temperature (HAND): for large ℓ a wave oscillates much faster than the geometry changes, except next to the horizons. In between it stays in its local vacuum. What an observer near the new horizon sees is then set by that horizon alone.

So the two-dimensional condition κ_n = κ has no special meaning for these waves. Only a few low values of ℓ can make the energy diverge.

## 3. At equal mass

| Turns | E_c | Q | 𝒟 | Share of ℓ = 0, 1, 2 |
|---|---|---|---|---|
| 1 | 1 | 0.8882 | 90.4 | 86%, 13%, 1% |
| 1 | 10 | 0.6925 | 3.09·10³ | 85%, 15%, 0.3% |
| 1 | 100 | 0.4942 | 1.294·10⁵ | 61%, 35%, 4% |
| 1 | 1000 | 0.3420 | 5.785·10⁶ | 35%, 44%, 17% |
| 2 | 10 | 0.3838 | 3.665·10⁴ | 38%, 37%, 18% |
| 2 | 100 | 0.1895 | 1.293·10⁶ | 31%, 32%, 19% |

Two resolutions in time, k and ℓ agree to 0.02% (COMPUTED). In every case 𝒟κ²/24 is between 0.2 and 1.5 times the largest value of a²E_c. That is what one expects from quanta with wavelengths of about 1/√E_c, made during the bounce.

Even the wave with ℓ = 0 is disturbed, because the size of the sphere changes. The two-dimensional model leaves that out.

## 4. Other charges

A white hole exists only above a smallest charge Q_min. Just above it, the new hole is nearly extremal, with a mass close to |Q|. Exactly at Q_min there is no white hole: the sphere keeps the constant size r = |Q|, and a ∝ cos(t/|Q|).

| Turns | E_c | Q_min | 𝒟 at a charge just above Q_min | Lowest 𝒟 computed | Sign change (COMPUTED) |
|---|---|---|---|---|---|
| 1 | 1 | 0.6881 | +358 at 0.6885 | +35 at 0.95 | none |
| 1 | 10 | 0.3838 | +456 at 0.3842 | +359 at 0.9 | none |
| 1 | 100 | 0.1895 | −5.7·10⁵ at 0.1897 | the same | **Q = 0.206**, M_n = 0.207 |
| 1 | 1000 | 0.0899 | −4.4·10⁷ at 0.0899 | the same | **Q = 0.1015**, M_n = 0.102 |
| 2 | 10 | 0.1860 | +9.4·10⁵ at 0.1862 | +1.3·10⁴ at 0.5 | none |
| 2 | 100 | 0.0733 | +5.7·10⁷ at 0.0734 | +8.3·10⁵ at 0.22 | none |

> **Correction, 2026-12-29T14:16Z.** An earlier version said that 𝒟 is always lowest at Q_min and called the hole there extremal. Ahrazzle pointed out that both are wrong. 𝒟 is lowest next to Q_min only for one turn with E_c = 100 and 1000. The sign changes are not affected.

- So for one turn and a strong wall, 𝒟 vanishes at one charge. The new hole there is about five to ten times lighter than the old one and close to extremal (Q/M_n above 0.99).
- **My prediction was wrong in two ways.** The zero is far from the equal-mass charge, and it does not always exist: a hotter new hole is not enough to make 𝒟 negative.
- **This is weaker than it looks.** The zero belongs to one scalar field. Every other field moves it. And 𝒟 = 0 removes only the strongest divergence.
- Range: up to Q = 0.95 for E_c = 1, 0.9 for E_c = 10, 0.7 for 100 and 0.4 for 1000 with one turn; up to 0.5 and 0.22 with two turns. The registered range went to 0.95 throughout. Beyond the values computed, the new hole is so cold that the thermal part it subtracts is negligible. Then 𝒟 cannot be clearly negative, because occupations are not (HAND).

## 5. A test against known results

With the clock switched off, the same code gives the flux at the inner horizon of an ordinary charged black hole. 𝒟 changes sign between Q/M = 0.965 and 0.970. Zilberman, Levi and Ori ([1906.11303](https://arxiv.org/abs/1906.11303), p. 3) put it at Q/M ≈ 0.9675. I had this number only from memory; Ahrazzle read it in the paper.

**Independent values.** Ahrazzle also finds a positive 𝒟 at all six equal-mass charges, and 129436.64 for one turn at E_c = 100. Section 3 has 129435.

Two of my own errors were found on the way: steps too coarse outside the hole for small ℓ, and next to the horizon for large ℓ. The second made the terms grow with ℓ beyond ℓ = 16, and a run with 33 waves exposed it. After the fix, 17 and 33 waves agree to 0.3% of the largest term or better.

## 6. What this means

- **The white hole that follows a stopped clock is not a safe ending** for a quantum field in thermal balance, at any charge except possibly isolated ones. What the geometry then does is not known.
- **The endless interior is not affected in the same way.** It has no second horizon. Created quanta add positive energy, which is what Theorem 2 of QUANTUM_ENERGY.md needs, but this has not been computed with back-reaction (HAND).
- Selection stays open. Quantum energy at the horizon does not single out the equal-mass holes.

**Not covered:** light and gravitational waves, charged fields, back-reaction, weaker divergences, and other states such as evaporation into empty space.

**What would refute it:** a different value of 𝒟 at one of the charges of section 3 from independent code, or a field content for which all six vanish.

## Reproduction

```bash
python3 -I -B verify_angular_waves.py           # numpy; about a minute and a half
python3 -I -B verify_angular_waves.py --all     # all cases of sections 3 and 4
python3 -I -B verify_angular_waves.py --scan    # the scan behind section 4; several minutes
```

16 errors were planted one at a time in the script, among them a wrong sign and a wrong phase of the correlation m. The final version catches all of them.
