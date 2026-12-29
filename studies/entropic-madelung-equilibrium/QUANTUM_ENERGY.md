# The quantum energy in the bouncing interior (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. No novelty is claimed. Registered beforehand in [PREREGISTRATION_QUANTUM_ENERGY.md](PREREGISTRATION_QUANTUM_ENERGY.md); parts A to C were not blind. Labels as in [CLOCK_WALL.md](CLOCK_WALL.md): PROVED, CHECKED, COMPUTED, HAND, KNOWN. CHECKED and COMPUTED mean [`verify_quantum_energy.py`](verify_quantum_energy.py). Units G = c = 1, and M = 1 in the tables.

## Result

> **Update, 2026-12-29.** The test announced in section 5 is done ([ANGULAR_WAVES.md](ANGULAR_WAVES.md)). For a four-dimensional field, the quantum energy diverges at the white hole's horizon **also at the equal-mass charges**. So the last row of the table holds for the two-dimensional model only, except for the existence of the equal-mass white holes (Theorem 3), which is a statement about the classical equations. Parts A to C were not tested in four dimensions.

| Registered part | Outcome |
|---|---|
| **A.** The steady quantum stream is never negative | **Pass** (PROVED in the model) |
| **B.** The bouncing interior survives the quantum energy | **Pass** (PROVED in the model): the smallest radius stays exactly the classical one, if it is larger than about three times √q |
| **C.** In thermal balance the endless interior is complete | **Pass** (PROVED in the model) |
| **D.** The white hole after n turns is safe | **Fail, as predicted.** The quantum energy diverges at its horizon, unless old and new hole have the same temperature |
| **D, second half** (blind) | **Such cases exist.** For every E_c and every number of turns there is a charge at which the white hole has the **same mass and the same temperature** as the black hole (existence PROVED) |

**The main limit.** All of this uses a two-dimensional model of the quantum energy. It leaves out the waves with angular dependence, and these carry most of the energy in four dimensions. In particular, I expect them to spoil the finite energy in the last row (section 5).

## 1. The model

N massless quantum fields that depend only on t and z, with their energy spread over the sphere (the "Polyakov" estimate, KNOWN). On ds² = −dt² + a²dz² + r²dΩ², the energy density per length along z is

    N(κ_s² − ȧ²)/(24π a²).

It is conserved, has the correct trace, and agrees with the known formula for a charged black hole (CHECKED).

- −ȧ² is fixed by the geometry.
- κ_s² is a steady stream, fixed by the quantum state. In **thermal balance** with the outer horizon (the Hartle–Hawking state) κ_s = κ, the surface gravity of that horizon. Only then is the energy finite there.

Let q = Nħ/12π. The constraint of CLOCK_WALL.md then reads

    6s² + 2Q²/r⁴ + 2(μ − qȧ²)/(a²r²) = E(φ) + 2/r²,        μ = qκ_s².

So the steady part acts exactly like the radiation μ that was put in by hand before. In an ordinary charged black hole, ȧ² grows to κ₋² > κ² at the inner horizon, where a → 0. That gives the known negative divergence. In the clock wall ȧ/a is bounded, so **that divergence cannot occur**.

**Part A (PROVED in the model).** In a state that is the same everywhere along an infinite z axis, the quanta moving in one direction are independent, with an occupation number n(p) ≥ 0. Their stream is ∫ħp n(p) dp/2π ≥ 0. So μ ≥ 0, and the steady negative stream that destroys the interior does not occur. If the z axis closes on itself, a negative Casimir energy is possible, and this argument fails.

## 2. The interior survives

**Theorem 1 (PROVED in the model).** Let Q ≠ 0 and μ ≥ 0, and let r_min² = (√(1+2E_cQ²) − 1)/E_c be at least 8q. Then every solution that starts with r ≥ r_min exists for all later times and has

    r ≥ r_min,

the same floor as without quantum energy. The curvature on the slices is bounded, and the clock never stops or runs backwards.

*Proof.* Let H = ȧ/a = K/3 + 2s. Then H² ≤ 2K²/9 + 8s², so the constraint gives

    (6 − 16q/r²)s² + 2Q²/r⁴ + 2μ/(a²r²) ≤ E + 4qK²/(9r²) + 2/r².

With K² = (3/2)E(1 − E/E_c) the right side is largest at E = E_c, where K = 0 (CHECKED). So 2Q²/r⁴ ≤ E_c + 2/r², which is the old bound on r. It also bounds s and μ/(a²r²). The equations of motion are

    3φ̇(3r² − 4q + q cos 2wφ) = 9r²E + 27r²s² + 9 − q(9E + 18Q²/r⁴ + 18s² + 6sK − K²)

and a similar one for ṡ (CHECKED, derived from an action). For r² ≥ 8q the right side is positive (CHECKED), and all rates are bounded. ∎

The condition says that the smallest radius must be at least a few Planck lengths times √N. Below that the model itself makes no sense.

## 3. Its own warmth completes it

**Theorem 2 (PROVED in the model).** Under the conditions of Theorem 1, let μ > 0. Then every light ray and every freely falling body runs on forever in the future.

*Proof.* As for Theorem 9 of CLOCK_WALL.md. The constraint gives ar ≥ c₀ > 0, so the energy of any body measured on the slices is at most Cr, and it is enough that ∫dt/r diverges. With y = r times the distance to the last whole phase, dy/dτ < 6 while y ≤ 1, where dτ = dt/r. So each turn adds a fixed amount. The clock passes every whole phase: near one, ẏ ≤ −const/r, because the remaining quadratic form is negative (both CHECKED for all r² ≥ 8q). ∎

In thermal balance μ = qκ² > 0. **So the radiation that Theorem 9 needed does not have to be sent in. The black hole's own quantum warmth is enough, however weak it is.**

| Q | E_c | q | Affine length at phase 1 | 4 | 8 |
|---|---|---|---|---|---|
| 0.9 | 30 | 0.01 | 0.98 | 12 | 29 |
| 0.5 | 30 | 0.01 | 3.1 | 22 | 150 |
| 0.5 | 30 | 0.0001 | 3.1 | 5.5 | 9.0 |
| 0.9 | 30 | 0.01, but μ = 0 | – | converges near 1.09 | |

- In the state with μ = 0 the length still converges (COMPUTED), as in Theorem 8 of CLOCK_WALL.md.
- Thermal balance needs a warm bath around the hole. A black hole that evaporates into empty space has a one-sided stream, and that case is open.

## 4. The white hole

[MATTER_CLOCK.md](MATTER_CLOCK.md), Theorem 4, lets the clock rest after n turns. A white hole of mass M_n follows, and its outer horizon has a surface gravity κ_n, measured in the same units of z.

**Proposition (PROVED in the model, on the classical solution).** If the quantum energy is finite at the horizon of the black hole, then near the horizon of the white hole it goes like

    N(κ² − κ_n²)/(24π a²),        a → 0.

It is finite there only if κ_n = κ.

So in general the white hole is **not** a safe ending. A hotter one meets negative energy without limit, a colder one positive energy. What the geometry then does was not computed. On all grid points that could be resolved, the new hole is hotter exactly when it is lighter (COMPUTED). The ratio κ_n/κ runs from 10⁻²⁰ to 900, so this is not a small effect.

### The case that fits

**Theorem 3 (PROVED, classical equations, μ = 0).** For every E_c > 0 and every n ≥ 1 there is a charge 0 < Q_n < M such that the white hole after n turns has **exactly the mass, charge and temperature of the black hole**. Black hole, interior and white hole together are then their own mirror image in time. In the middle the sphere has radius r_min if n is odd, and |Q| if n is even.

*Proof.*

1. *Mirror.* The equations do not change under t → −t, s → −s, φ → nπ/w − φ (CHECKED). If s = 0 at phase n/2, where K = 0 anyway, the second half is therefore the mirror image of the first. At phase n, r and a have their starting values and s the opposite one. So M_n = M and κ_n = κ.
2. *Large charge.* For μ = 0 the equations for r, s and φ do not contain a. They make sense up to Q = M, where the start is r = M, s = 0 and ṡ = −1/(3M²) < 0. By step 1 of Theorem 8 in CLOCK_WALL.md, s stays negative afterwards. So s < 0 at phase n/2 for Q close to M.
3. *Small charge.* For Q = 0, s is always positive (Theorem 3 there). The clock reaches every phase. If there is a singularity, r shrinks to zero at a bounded rate, so ∫dt/r² diverges before it. If there is none, the Lemma of CLOCK_WALL.md applies. Hence s > 0 at phase n/2 for small Q.
4. The value of s at phase n/2 depends continuously on Q, so it vanishes somewhere in between. ∎

The charges, as Q/M (COMPUTED, with M_n/M and κ_n/κ equal to 1 within 2·10⁻¹⁰, and unchanged with half the step):

| E_c M² | 1 turn | 2 turns | 3 turns |
|---|---|---|---|
| 1 | 0.8882 | 0.6881 | 0.5366 |
| 10 | 0.6925 | 0.3838 | 0.2537 |
| 100 | 0.4942 | 0.1895 | 0.1088 |
| 1000 | 0.3420 | 0.0899 | 0.0452 |
| 10⁴ | 0.2343 | 0.0420 | not computed |

- In every case computed there is exactly one such charge, and it is also the only one with κ_n = κ. That it is always the only one is not proved.
- **In the two-dimensional model, finite quantum energy therefore picks out the holes that give back exactly what went in.** With angular waves this is no longer so (see the update above). At fixed E_c, mass and charge then lie on separate curves, one for each number of turns. This looks like a list of allowed states. I do not claim that it is a quantisation rule: nothing here says what a hole off these curves does.
- It does not tell a given hole when its clock stops. The missing selection rule of MATTER_CLOCK.md, section 4, is narrowed by this, not found.
- With the back-reaction of Theorem 1 included, the mirror symmetry still holds, because the quantum term does not change when time is reversed. The special charges then move slightly (HAND).

## 5. What this does not cover

- **Waves with angular dependence.** In two dimensions the fields pass the bounce undisturbed. In four, the bounce creates quanta in these waves. For a stream along z this adds positive energy, which helps Theorem 2. But the state that arrives at the white hole is then no longer thermal, so its energy diverges at the horizon even at the special charges. This was a guess here and is now COMPUTED in [ANGULAR_WAVES.md](ANGULAR_WAVES.md).
- The coupling of the fields to the changing size of the sphere.
- One-sided streams, as from an evaporating hole, and a closed z axis.
- Whether the mirror-symmetric solution is stable. White holes are unstable to infalling matter in general relativity (KNOWN), and I expect no better here.
- Spin. With two shears instead of one, two conditions would have to hold at once (HAND).

**What would refute it:** a homogeneous state with μ < 0 on an infinite axis; a solution of the equations of section 2 that goes below r_min; or an E_c for which s does not change sign.

## Prior work

From searches on 2026-12-29, read through abstracts and summaries only:

- **Closest to Theorem 3:** Olmedo, Saini and Singh, [1707.07333](https://arxiv.org/abs/1707.07333), find conditions for a symmetric bounce with equal masses inside an uncharged hole in loop quantum gravity. There the bounce is otherwise asymmetric, as here. Bodendorfer, Mele and Münch, [1911.12646](https://arxiv.org/abs/1911.12646) and [1912.00774](https://arxiv.org/abs/1912.00774), discuss which mass ratios to allow.
- **Closest to section 2:** Boyanov, Hilditch and Semião, [2506.04845](https://arxiv.org/abs/2506.04845), evolve a charged black hole with the same Polyakov estimate and no clock wall. They report a transition from black to white hole from this quantum energy alone. I have not compared the two.
- Quantum energy at the inner horizon of a charged black hole: Zilberman, Levi and Ori, [1906.11303](https://arxiv.org/abs/1906.11303).

## Reproduction

```bash
python3 -I -B verify_quantum_energy.py     # sympy and numpy; about a minute
```

15 errors were planted one at a time in the script. It catches all of them.
