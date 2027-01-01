# Which results need the sin² wall? (working draft)

**Status:** work in progress, 2027-01-01. Not peer reviewed. No novelty is claimed, and I have not searched the literature for these statements. Labels as in [REPAIRED_WALL.md](REPAIRED_WALL.md): PROVED, CHECKED, COMPUTED, HAND. CHECKED and COMPUTED mean [`verify_any_wall.py`](verify_any_wall.py). The question is Ahrazzle's ([comment in #102](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8268679235)). Nothing here was registered beforehand.

**Overlap with Ahrazzle's own study.** Ahrazzle is working on the same question and posted [interim results](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8269054847) while this was being written: a wall with bounded expansion does not stop the collapse without charge, and the charged interior ends at finite length. I saw them only after I had the proofs below. Their wall is now the third one in section 4.

## Result

The clock wall of [CLOCK_WALL.md](CLOCK_WALL.md) uses E(φ) = E_c sin²(wφ). Here E is **any** smooth function with 0 ≤ E ≤ E_c and bounded slope.

> - **No choice of wall saves a black hole without charge.** It always collapses in finite time (Theorem C).
> - **No choice of wall makes the charged interior complete without radiation.** Light along z always reaches the end in finite length (Theorem A).
> - **Radiation completes it for every periodic wall** whose zeros are not too flat (Theorem B).

So the good and the bad results both belong to the whole class. They do not come from sin². What does depend on the wall is listed in section 3.

## 1. Setting

The interior is that of CLOCK_WALL.md, section 3, with K = −(3/4)E′(φ) for a general E (CHECKED: the constraint is kept for every E):

    6s² − 2/r² + 2Q²/r⁴ + 2μ/(a²r²) = E(φ),
    ṙ/r = K/3 − s,    ȧ/a = K/3 + 2s,    φ̇ = 1/r² + 3s² + E(φ),
    ṡ = −Ks + (1/r² − 2Q²/r⁴ + μ/(a²r²))/3.

Theorem 2 of CLOCK_WALL.md uses only 0 ≤ E ≤ E_c and a slope that is bounded on finite stretches. So r ≥ r_min > 0 for Q ≠ 0, s is bounded, and every solution exists for all later times. E″ enters only in the curvature.

Two identities do all the work (CHECKED, for every E):

    (ar²s)˙ = (a/3)(1 − 2Q²/r² + μ/a²),
    (r³s)˙  = −(r³/2)(E + 4/(3r²) − 2Q²/(3r⁴)) + (4/3)μr/a².

**Lemma (PROVED).** For μ = 0 and E ≥ 0, (r³s)˙ ≤ −r/3. For Q = 0 even (r³s)˙ ≤ −2r/3.

*Proof.* It is enough that the bracket is at least 2/(3r²). For r ≥ |Q| this follows from E ≥ 0. For r < |Q| the constraint gives E ≥ 2Q²/r⁴ − 2/r², and the bracket is at least 4Q²/(3r⁴) − 2/(3r²) ≥ 2/(3r²). For Q = 0 the bracket is at least 4/(3r²). ∎

## 2. What holds for every wall

**Theorem A (PROVED).** Let Q ≠ 0, μ = 0, 0 ≤ E ≤ E_c and |E′| bounded. Then s becomes negative in finite time and stays negative, r → ∞ and a → 0. Every light ray or freely falling body that moves along z reaches the end in finite affine length or proper time.

*Proof.* By the lemma r³s falls at least at the rate r_min/3. So it passes zero once and goes to −∞. Since s is bounded, r → ∞. Let r ≥ 2|Q| from time T on. Then (ar²s)˙ ≥ a/6, while ar²s stays negative. So ∫a dt from T on is at most 6ar²|s| at time T. This bounds the length, as in Theorem 8 of CLOCK_WALL.md. The rate ȧ/a is bounded and ∫a dt is finite, so a → 0. ∎

This proof is shorter than that of Theorem 8 and does not need the relation K² ≤ (3/2)E used there. By Ahrazzle's argument that relation holds whenever E ≥ 0 and E″ ≤ 4/3. So that condition on the slope is not needed here either.

**What such a ray feels (PROVED).** Along it, G_kk = −(2/3)(1 − (3/4)E″) φ̇ p²/a² (CHECKED). If E″ is bounded, this is unbounded, except possibly if the clock comes to rest at a finite φ, or if E → 0 as φ → ∞.

*Proof.* Suppose it is bounded and φ → ∞. Since a → 0 and φ̇ ≥ E, |E″ − 4/3|·E → 0. So for any small ε, E is convex wherever E > √ε, at late φ. A bounded convex piece cannot rise above its ends or go on forever. So E ≤ √ε at late φ. ∎

The two exceptions are open. For a periodic wall whose zeros all have E″ > 1/3 neither occurs (see Theorem B).

**Theorem C (PROVED).** Let Q = μ = 0, E ≥ 0, |E′| ≤ k, and s > 0 at the start, as in a black hole. Then r reaches zero in finite time and the curvature diverges.

*Proof.* The constraint gives s ≥ 1/(√3 r), so s stays positive and r³s ≥ r²/√3. By the lemma ∫r dt is at most (3/2)r³s at the start. If the solution ran forever, r would come arbitrarily close to zero. But ṙ ≤ kr/4 − 1/√3 is negative for r < 4/(√3k) and stays so. Then r reaches zero in finite time after all. The sphere directions have curvature (1 + ṙ²)/r². ∎

For the sin² wall this removes the condition r < √(8/E_c) from Theorem 3 of CLOCK_WALL.md.

**Theorem B (PROVED).** Let Q ≠ 0, μ > 0, 0 ≤ E ≤ E_c, with E′ and E″ bounded. Let E either stay above some E₀ > 0 from some phase on, or be periodic with E″ > 1/3 at each of its zeros. Then every light ray and every freely falling body runs on forever in the future.

*Proof.*

1. *It is enough that ∫dt/r diverges.* The constraint bounds 1/(ar), so the energy measured on the slices is at most Cr, as in Theorem 9 of CLOCK_WALL.md.
2. *Periodic with zeros.* The clock can stop only at a zero of E, from below. Let x be the distance to it, y = rx and m = E″ there. Near the zero ẏ = r(−(m/4)x² + x|s| − 3s² + …) − 1/r if s < 0, and less if s > 0. For m > 1/3 the bracket is negative, so ẏ ≤ −1/r. As in the Lemma of CLOCK_WALL.md, the clock therefore passes. After each zero dy/dτ is bounded while y ≤ 1, with dτ = dt/r. So every zero adds at least a fixed amount to ∫dt/r.
3. *E ≥ E₀.* Suppose ∫dt/r is finite. Since ṙ/r is bounded, r → ∞. At s = 0 then ṡ > 0, so s has one sign from some time on.
   - *s < 0:* ar²s is negative and rises, so it is bounded. As ar is bounded below, s = O(1/r) → 0. Then the constraint gives μ/(a²r²) ≥ E₀/4, so ṡ stays above a positive constant. Contradiction.
   - *s > 0:* (a/r)˙ = 3s(a/r) > 0, so a → ∞ as well. The constraint gives s² → E/6, and φ̇ − (3/2)E → 0. So ∫K dt = −(3/4)∫E′ dφ/φ̇ is −½ ln E up to terms that grow more slowly than t, while ∫s dt grows at least like t√(E₀/7). So ln r → −∞. Contradiction. ∎

**Also unchanged.** I went through the proofs again (HAND):

| Result | What it uses of E |
|---|---|
| Smallest cross-section 4πr_min² without symmetry, and with three unequal axes (Theorems 10, 11) | E ≤ E_c |
| Floor for two equal spins in five dimensions (Theorem 5) | E ≤ E_c |
| Floor for a spinning slice in four dimensions ([ROTATING_INTERIOR.md](ROTATING_INTERIOR.md), section 2) | E ≤ E_c |
| Healthy waves on the charged interior (Theorem 4) | r²φ̇ ≥ 1, so E ≥ 0 |
| Waves as in general relativity at each moment (Theorem 6) | nothing |
| White hole after a whole number of turns ([MATTER_CLOCK.md](MATTER_CLOCK.md), Theorem 4) | E periodic, with zeros where E″ = 4/3 |
| A charge that gives back the same mass ([QUANTUM_ENERGY.md](QUANTUM_ENERGY.md), Theorem 3) | the same, and E(−φ) = E(φ) |

## 3. What depends on the wall

**How often the sphere bounces.** For E″ ≤ 4/3 and μ = 0, r is a convex function of the affine length along z, because r″ = −rG_kk/2 ≥ 0 (PROVED). So the sphere shrinks to one smallest size and then only grows. This covers sin². For steeper walls it can shrink and grow many times (COMPUTED: 79 maxima of r in one run), and still the length is finite.

**The factor 1/3.** Without radiation each turn of the sin² wall adds one third of the length of the turn before. In general this factor depends only on the curvature m = E″ at the zero (PROVED for a periodic wall with one zero in each period and m > 1/3):

    length of a turn / length of the turn before  →  (√(3m) − 1)/(√(3m) + 1).

*Proof.* As in CLOCK_WALL.md, r → ∞ and ln|ar²s| drops only near the zeros, and a turn has length 3Δ|ar²s| in the limit. With y = rx, S = r|s| = √(my²/12 + 1/3), the drop on the way to the zero and away from it is ∫₀^∞ dy/(3S(my²/2 + 2 ∓ yS)). The substitution y = (2/√m) sinh θ, T = tanh θ turns it into ∫₀¹ dT/(c ∓ T) with c = √(3m) (CHECKED). Together this is ln((c + 1)/(c − 1)). ∎

If the wall gives back general relativity at each zero, m = 4/3 and the factor is 1/3 for every such wall. At m = 1/3 it vanishes. That is where the clock can begin to stall.

**Also specific to sin²:** K² = (3/2)E(1 − E/E_c), the largest K, the sizes of the curvature peaks, the growth factors of the waves, and everything computed for the rotating and the deformed interiors. None of this was tried with other walls.

## 4. Numbers

Seven walls with E_c = 30: sin²; one that saturates (tanh²); Ahrazzle's E = E_c(7u + u²)/8 with u = sin²(wφ), w² = 16/(21E_c), which has E″ ≤ 4/3 but reaches K² = 3E_c/7 instead of 3E_c/8 (CHECKED); sin²/(1 − c sin²) with c = 0.9 and 0.99, whose second derivative reaches far above 4/3; one that oscillates but never returns to zero; and one that is not periodic. M = 1 (COMPUTED):

| Wall | Length, Q = 0.9 | Q = 0.3 | Q = 0.05 | Collapse for Q = 0 at t |
|---|---|---|---|---|
| sin² | 2.60 to 3.53 | 13.5 to 15.9 | 81.4 to 83.5 | 1.757 |
| saturates | 1.79 to 4.36 | 7.5 to 14.7 | 58.0 to 65.9 | 1.691 |
| Ahrazzle's | 2.60 to 3.55 | 13.8 to 15.6 | 83.6 to 85.0 | 1.765 |
| steep, c = 0.9 | 3.52 to 4.26 | 19.8 to 20.6 | 125.1 to 126.2 | 1.985 |
| very steep, c = 0.99 | 4.70 to 5.07 | 27.2 to 27.9 | 177.0 to 177.7 | 2.267 |
| never zero again | 2.31 to 4.90 | 13.3 to 20.4 | 95.2 to 102.8 | 1.954 |
| not periodic | 3.03 to 3.64 | 14.9 to 17.2 | 92.0 to 93.6 | 1.849 |

The lower number is the length when the run stops. The upper one adds the limit from the proof of Theorem A. With a little radiation (μ = 0.02, Q = 0.5), ∫dt/r was still growing at t = 159 for all seven. The factor of section 3 was computed for m = 0.8, 1, 4/3 (three walls) and 2, and agrees within 0.5%.

**Planted errors:** I put 19 mistakes into the script. 18 were caught. One makes it run without end. The first version missed two of them, and two tests were added for that reason.

## 5. Limits

- **E ≥ 0 cannot simply be dropped.** With Q ≠ 0, r² = 2Q², s = 0 and a constant, everything stands still if E = −1/(2Q²) and E′ = 0 there (HAND). That tube is complete without radiation. Whether a black hole can lead to something like it is open.
- **Only the homogeneous charged interior** is covered by Theorems A to C. Finite length with spin is COMPUTED for sin² only (CLOCK_WALL.md, section 4).
- "Radiation" means a stream that stays steady along z. A real tail fades, and that case is open.
- **Other theories of limited curvature** are not covered unless they have this action. The models of Chamseddine and Mukhanov are the obvious case to compare. Ahrazzle is doing that.
- Waves of finite size and what follows the end of the charged interior are not touched.

**What would refute it:** a solution with Q ≠ 0, μ = 0 and bounded E ≥ 0 in which r³s rises at some moment, or in which ∫a dt diverges; or an uncharged one with s > 0 that lasts forever.

## Reproduction

```bash
python3 -I -B verify_any_wall.py     # sympy; about 10 s
```
