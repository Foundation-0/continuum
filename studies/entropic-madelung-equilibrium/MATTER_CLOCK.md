# Can matter supply the clock? (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. No novelty is claimed. Registered beforehand, but not blind, in [PREREGISTRATION_MATTER_CLOCK.md](PREREGISTRATION_MATTER_CLOCK.md). The question is from Ahrazzle on [#102](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8184759577). Labels as in [CLOCK_WALL.md](CLOCK_WALL.md): PROVED, CHECKED, COMPUTED, HAND, KNOWN. CHECKED and COMPUTED mean [`verify_matter_clock.py`](verify_matter_clock.py). Units G = c = 1.

## Result

| Registered part | Outcome |
|---|---|
| **A.** The clock is a field in spacetime | **Pass.** It is a known kind of field, a "cuscuton", with a potential that repeats after each full turn |
| **B.** Ordinary matter can be the clock | **Fail.** PROVED for all matter without negative energy along light rays. That includes every Madelung wave with normal kinetic energy, vortices too |
| **C.** Unusual matter can be the clock with healthy waves | **Fail** for the two types tested: a field with waves of its own, and a clock carried by a conserved current |
| **D.** Evolution from outside selects the bounce | **Fail.** The covariant equations allow several continuations of the same data |

**One of those continuations is better than what I had before** (Theorem 4). The clock may rest after a whole number of turns. What follows is then exactly the white hole of an ordinary charged black hole, and light gets out of it. With quantum energy counted, this is not a safe ending, except possibly at isolated charges ([ANGULAR_WAVES.md](ANGULAR_WAVES.md)). If the clock never rests and there is no radiation, the interior is **not** complete (CLOCK_WALL.md, Theorem 8).

**In short:** the clock wall cannot be derived from ordinary matter. It is a separate ingredient with negative energy, and the theory does not say when it starts or stops.

## 1. The clock as a field

**Theorem 1 (PROVED, identities CHECKED).** Let n be a unit timelike field with expansion K = ∇·n, and

    L = R + (4/3) ψ(φ) ∇·n − V(φ),     ψ = φ + k(φ),   V = (2/3)k² − E,   k = −(3/4)E′.

Written on the slices orthogonal to n, this is the clock-wall action minus (2/3)(K − k)². Its clock equation is ψ′(φ)(K − k) = 0. So wherever the clock runs, K = k(φ), the extra square and its first variation vanish, and the solutions are those of the clock wall.

- For the clock wall, with u = 2wφ,

      ψ = (u − sin u)/2w,        V = −E_c sin⁴(u/2).

  V repeats when u grows by 2π, which is one full bounce. So ψ behaves like the phase of a wave, and **each bounce is one full turn**. This sharpens the analogy in CLOCK_WALL.md section 2.
- Eliminating n gives the usual form, −μ²√(−(∂χ)²) − V with μ²χ proportional to ψ. This is a cuscuton (KNOWN). For general relativity, ψ = V = 0 and the clock is gone.
- In the clock wall itself K = k also holds at every point, not only on average: N(K − k) obeys the lapse equation without a source, and that operator is positive (CHECKED).
- The bouncing interior solves Einstein's equations with this field and the electric field (CHECKED). In units with 8πG = 1, its energy density is −(E_c/2) sin⁴(wφ), and

      energy density + pressure = −(4/3) sin²(wφ) φ̇ ≤ 0.

## 2. Ordinary matter cannot do it

**Theorem 2 (PROVED).** Take a spherical spacetime whose matter obeys T_kk ≥ 0 for every light ray k. If the spheres shrink along both radial light rays from some point, they keep shrinking along those rays.

*Proof.* Along a radial ray with affine length λ, G_kk = −2r″/r (CHECKED). So r″ ≤ 0, and r′ stays below its negative starting value. The ray reaches r = 0 after a length of at most r/|r′|, or it ends before. ∎

Without spherical symmetry, Penrose's theorem (KNOWN) says that such a region is incomplete, if it is determined by data on an infinite initial slice.

**What this rules out.**

- For any number of minimally coupled scalar fields with positive kinetic energy, T_kk is a sum of squares, whatever the potential (CHECKED). This holds for time-dependent and many-component vortices with their own gravity as well. They cannot prevent the inner horizon without putting something incomplete in its place.
- Seen as a Madelung fluid without the quantum-pressure term, the clock has density ρ = −μ²/√(2X) and self-energy −μ⁴/2ρ (CHECKED), with 2X = −(∂χ)². **The density is negative**, so it cannot be |Ψ|². It vanishes only for an infinitely fast clock, and it is infinite where the clock rests.

## 3. Unusual matter

**A field with waves of its own.** For a Lagrangian P(X, χ), energy density plus pressure is 2X P_X. A short wave has kinetic term P_X + 2X P_XX and gradient term P_X (CHECKED). The bounce needs P_X < 0. Then either

- the kinetic term is positive, and the wave grows without limit at short wavelengths, or
- it is negative, and the wave is a ghost, or
- it is zero for every X. That happens only for P_X ∝ 1/√X, which is the cuscuton (CHECKED).

So within this class **the clock wall is the only case without a sick wave**, because it has no wave. The first two points are KNOWN ([hep-th/0512260](https://arxiv.org/abs/hep-th/0512260), [0811.0827](https://arxiv.org/abs/0811.0827)).

**A clock carried by a conserved current.** Here the clock is the proper time along the flow of a dust-like fluid, and the action contains a bound F(K) on its expansion. Its scalar wave ζ on a flat expanding universe has

    L₂ = 6F″/(4/3 + F″) ζ̇² + 2(∇ζ)²        (CHECKED for any F with F″ ≠ −4/3).

The gradient term always has the wrong sign for a positive kinetic term. So the wave either grows without limit or is a ghost. For the F of the clock wall the squared speed is −(2/3) sin²(wφ). This agrees with the KNOWN instability of mimetic gravity ([1604.08586](https://arxiv.org/abs/1604.08586), [1703.02923](https://arxiv.org/abs/1703.02923)). I expect the same for short waves on any background, since these terms dominate there (HAND).

**Not covered:** fields that couple to curvature, actions with further second derivatives, and Dirac matter. Healthy examples with T_kk < 0 are reported there, for instance with a ghost condensate ([hep-th/0606090](https://arxiv.org/abs/hep-th/0606090)). This is the open door.

## 4. The theory does not choose

**Theorem 3 (PROVED).** At φ = nπ/w with n a whole number, V, V′ and ψ′ all vanish. So φ = nπ/w with **any** solution of ordinary gravity and light solves all equations, for any n-field and any K. The clock can start or stop only on a slice with K = 0, since k(nπ/w) = 0.

From the same black hole, up to the slice K = 0 between the horizons, the following therefore all solve the equations:

1. **The clock never starts.** The interior is that of general relativity, with its inner horizon.
2. **The clock makes n turns and rests** (Theorem 4).
3. **The clock never rests** (CLOCK_WALL.md, Theorems 8 and 9).

The reason is visible in V: near rest it goes like −ψ^{4/3} (CHECKED). Its second derivative is infinite there, so the usual uniqueness argument fails. In the original form, with φ = φ(t) only, the first option is excluded, but there the slices of an outside observer stop at the same surface. For no charge that is r = 3M/2, KNOWN as the universal horizon of this theory ([1310.4143](https://arxiv.org/abs/1310.4143)).

**A general lesson (HAND).** Suppose a local theory contains every black hole of general relativity as an exact solution with the extra fields switched off, and its evolution is unique. Then the inside is that of general relativity as well, up to the inner horizon. So a theory that selects a bounce must already differ outside.

## 5. One bounce, then a white hole

**Theorem 4 (PROVED).** Let 0 < |Q| < M and μ = 0. After some number of turns n the sphere is growing when the clock reaches phase n. Let it rest there. Then the rest of the spacetime is exactly the Reissner–Nordström white hole with the same charge and mass

    M_n = (2r_n² + Q²)/(3r_n),

entered between its horizons and moving outwards. Up to the white hole's outer horizon the curvature is bounded, there is no inner horizon, and every light ray or freely falling body that enters comes through in finite affine length.

*Proof.* By CLOCK_WALL.md, Theorem 8, every whole phase is reached in finite time, and from some n on the sphere is growing there. At rest the equations are those of general relativity with K = 0. A homogeneous spherical solution with charge is Reissner–Nordström (Birkhoff's theorem), and its slice K = 0 lies at 2r² − 3M_n r + Q² = 0. Since s < 0, r grows and reaches the outer horizon, not the inner one. The part with the clock running lasts a finite time with a and r bounded away from zero, so the metric there is bounded and no ray ends in it. The two sides join with three continuous derivatives, as at the start. ∎

| Q | E_c | Mass after 1 turn | after 2 turns |
|---|---|---|---|
| 0.9 | 30 | 7.95 | 1.6·10⁵ |
| 0.5 | 30 | 0.660 | 51 |
| 0.2 | 300 | 0.220 | 12 |
| 0.9 | 300 | 73 | 1.2·10⁹ |

(M = 1 at the start, COMPUTED. For Q = 0.05 and E_c = 1000 the sphere still shrinks after one turn, so two are needed.)

- **The mass is not kept** in general. It can rise or fall. The new outside region is a different one, so no conservation law is broken, but it shows how much the clock's negative energy does. For large r each turn multiplies it as M → (32/3)E_cM³ (COMPUTED to 2%).
- **There is an exception:** for every E_c and every number of turns, one charge gives back exactly the same mass. ([QUANTUM_ENERGY.md](QUANTUM_ENERGY.md), Theorem 3.)
- **Quantum energy spoils this ending.** For a scalar field in thermal balance with the black hole, it diverges at the new horizon, at the equal-mass charges too ([ANGULAR_WAVES.md](ANGULAR_WAVES.md)).
- The new outside region has a future black hole of its own, where the same choice comes up again. I have not studied the endless chain.
- White holes are known to be unstable to infalling matter in general relativity (KNOWN). That is not tested here, and neither are waves across the moment when the clock stops.

## 6. What this means for the study

- The transcript's hope was that quantum matter and geometry settle into a safe equilibrium. **For ordinary scalar matter in ordinary gravity, Theorem 2 closes that road**, whatever the matter does in time.
- The clock wall survives as a consistent field theory with exact regular solutions. It is an extra ingredient, not a consequence of matter, and it does not predict.
- **The most useful next question is selection.** By the lesson in section 4, the clock would have to be switched on outside already. An expanding universe has K ≠ 0 and does exactly that. Whether its slices then enter black holes, and where they go, is not worked out here.

**What would refute it:** an error in the identities; ordinary matter with T_kk ≥ 0 that makes trapped spheres grow again; or a uniqueness proof for the equations of section 1 that covers a clock at rest.

## Prior work

From searches on 2026-12-29, read through abstracts and summaries only:

- Bounces with a cuscuton, without ghosts: Boruah, Kim, Rouben and Geshnizjani, [1802.06818](https://arxiv.org/abs/1802.06818). As a theory of limited curvature: Quintin and Yoshida, [1911.06040](https://arxiv.org/abs/1911.06040). **Closest to Theorem 1.**
- How the cuscuton relates to theories with an imposed clock: De Felice, Maeda, Mukohyama and Pookkillath, [2204.08294](https://arxiv.org/abs/2204.08294). They find that every acceptable cuscuton solution also solves the other theory, but not the reverse.
- From black to white hole for a charged black hole, by a quantum transition: Rignon-Bret and Rovelli, [2108.12823](https://arxiv.org/abs/2108.12823). Trouble with geodesics that cycle through repeated bounces: [2207.03183](https://arxiv.org/abs/2207.03183).

I did not find Theorem 3, Theorem 4 or the potential of section 1 in these searches.

## Reproduction

```bash
python3 -I -B verify_matter_clock.py     # sympy and numpy; about 20 s
```

18 errors were planted one at a time in the script. The final version catches all of them.
