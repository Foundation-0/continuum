# A wall on the clock instead of on the curvature (working draft)

**Status:** work in progress, 2026-12-29. Not peer reviewed. No novelty is claimed. Labels as in [REPAIRED_WALL.md](REPAIRED_WALL.md): PROVED, CHECKED, COMPUTED, HAND, KNOWN. Here CHECKED and COMPUTED mean [`verify_clock_wall.py`](verify_clock_wall.py), [`verify_matter_clock.py`](verify_matter_clock.py) for Theorems 8 and 9, [`verify_clock_spin.py`](verify_clock_spin.py) and [`verify_unequal_axes.py`](verify_unequal_axes.py) in section 6 and for Theorem 11 and [`verify_spin_waves.py`](verify_spin_waves.py) in section 7. Units G = c = 1.

> **Update, 2027-01-01.** Most results here do not depend on the sin² form. Theorems 2, 3, 8 and 9 hold for a whole class of walls, and the first three need little more than 0 ≤ E ≤ E_c ([ANY_WALL.md](ANY_WALL.md)).

## The question

Every wall so far tried to make the **inner** horizon safe, and every one failed. [ROTATION.md](ROTATION.md) showed why: healthy waves leave no room for a second horizon in an uncharged black hole. So turn it around. Is there a healthy theory in which the inner horizon never forms?

## Result

> **Second correction, 2026-12-29.** An audit by Ahrazzle ([#103](https://github.com/Foundation-0/continuum/pull/103), commit `d47c8ab`) found two claims too strong. I checked both with separate code, and the audit is right.
>
> - **Spin does not do the same job as charge.** Theorem 5 needs two exactly equal axes. If they differ, the spin leaks away and the interior falls below the floor (section 6).
> - **The longest waves do not fade.** They keep growing for as long as they were followed (section 5).

> **Correction, 2026-12-29.** Earlier versions called the charged interior "regular" without a limit. That is too strong. The curvature is bounded on every slice, but if the clock runs forever and there is no radiation, light rays and moving observers cross infinitely many bounces in a **finite** affine length, and the tidal forces they feel grow without limit (Theorem 8). By the usual definition that is a singularity. It is absent with steady radiation from both sides (Theorem 9), or, for the classical equations, if the clock stops after a whole number of turns ([MATTER_CLOCK.md](MATTER_CLOCK.md), Theorem 4). Quantum energy spoils that second way out ([ANGULAR_WAVES.md](ANGULAR_WAVES.md)).

**Partly yes, and it is the first wall here whose non-spherical waves have no ghost.** Put the wall on the expansion rate of a clock that has no waves of its own.

- **A charged black hole bounces.** There is no inner horizon, and no singularity on any slice: the sphere shrinks to a smallest size set by the charge, bounces, and grows again. This holds for any charge Q ≠ 0, and also with steady streams of radiation from both sides, the situation that ruins the inner horizon in general relativity (Theorem 2, PROVED). What happens after infinitely many bounces is a separate matter (section 4).
- **The waves have no ghost.** Inside there are the two waves of gravity and the two of light, and all move at the speed of light. The kinetic part is PROVED for every angular number, wavelength and time. That is not yet stability: very long twist waves grow by large factors (section 5). In nine runs of the full equations a twist deformed the charged interior strongly but did not break it, through two bounces ([DEFORMED_CHARGE.md](DEFORMED_CHARGE.md), COMPUTED). Most of the growth comes after that. With another method the curvature does not run away there either, as far as each case can be followed ([QUIET_STRETCH.md](QUIET_STRETCH.md), COMPUTED).
- **Spin does the same job as charge only under exact symmetry.** In five dimensions, a black hole with two equal spins can be treated exactly. Any spin then gives an interior that bounces, with bounded curvature on every slice (Theorem 5, PROVED). In the cases computed, a small deformation of the sphere destroys this (section 6). Charge is different: its flux is conserved whatever the shape, so the smallest cross-section it sets needs no symmetry at all (Theorem 10, PROVED, section 4). In four dimensions, the case closest to nature, all nine cases computed from a Kerr start pass through a full bounce without a singularity. There is no proof of this, only of a smallest cross-section ([ROTATING_INTERIOR.md](ROTATING_INTERIOR.md)).
- **There is a simple reason why it works.** At any moment the waves obey the same action as in general relativity (Theorem 6, PROVED). The wall changes only how the interior as a whole moves. The curvature walls changed the waves themselves, and that is what broke them.
- **Outside, nothing changes.** Charged and rotating black holes stay exact solutions, with g = 2, as [PARTICLES.md](PARTICLES.md) requires.

**What it does not do.** These limits are as important as the result.

1. **It is not a prediction from outside.** In this theory the time slices of an outside observer pile up at a surface between the horizons and stop there. The interior described here is an extension beyond that surface. It is a natural one, but the theory does not force it.
2. **A black hole with no charge and no spin still ends in a singularity** (Theorem 3).
3. **Steady negative energy destroys it** in finite time. Quantum theory gives such energy at an ordinary inner horizon. In a two-dimensional model it does not do so in the bouncing interior, but the full four-dimensional case is open (section 8).
4. **Endless bouncing without radiation is incomplete** (Theorem 8). For the spinning interior in five dimensions the computation shows the same. In four dimensions with rotation it has not been studied.
5. **Rotation inside is computed, not proved, in four dimensions**, for two bounces, with and without charge ([CHARGE_AND_SPIN.md](CHARGE_AND_SPIN.md)), for a third in one case with a strong wall and for four in three cases with a weak one ([THIRD_BOUNCE_CHECK.md](THIRD_BOUNCE_CHECK.md)), without waves, and with exact symmetry round the axis. That symmetry conserves the spin. Without it the spin may leak away as in five dimensions, which has not been tested. In five, only one family of waves was followed through the bounce.
6. The clock picks out a preferred time inside the black hole. It is a field with negative energy and cannot be ordinary matter ([MATTER_CLOCK.md](MATTER_CLOCK.md)).

## 1. Health allows only one horizon

**Theorem 1 (PROVED).** Take a static uncharged black hole ds² = −A dt² + dx²/B + r(x)² dΩ² in a theory covered by Theorem 3.4 of ROTATION.md, with a simple outer horizon. Suppose the twist modes are healthy: Z > 0 and 𝒢^t_t ≥ 0. Then

- A/r² keeps falling all the way in, so there is no second horizon;
- if the curvature is bounded, r never reaches zero. The interior is a changing universe, not a centre.

*Proof.* The relabelling identity reads (√(B/A) Z r⁴ (A/r²)′)′ = −2√(A/B) 𝒢^t_t ≤ 0. The bracket is positive at the outer horizon, so it is positive everywhere further in, and A/r² increases with x there. It is therefore negative at every inner point. For the second part, (∇r)² = B r′² ≤ 0 inside, so the curvature of the sphere directions, (1 − (∇r)²)/r², is at least 1/r². ∎

So a healthy regular black hole must look like a "black universe". Such solutions are KNOWN (Bronnikov and co-workers, [gr-qc/0611022](https://arxiv.org/abs/gr-qc/0611022)), and for scalar fields the horizon count goes back to them ([gr-qc/0109027](https://arxiv.org/abs/gr-qc/0109027)). One example is CHECKED. But they need a ghost field. The question is whether one can do without.

## 2. The theory

Slice spacetime by a clock. Write K for the expansion rate of the slices, σ for their shear and R₃ for their curvature. The action is

    L = N√h [ R₃ + σ_ij σ^ij + (4/3) K φ + E(φ) ]  + Maxwell,       φ = φ(t) only.

- With E = (2/3)φ² this is general relativity in slices of constant K.
- The clock wall is **E(φ) = E_c sin²(wφ), w² = 2/(3E_c)**. Then K² = (3/2) E (1 − E/E_c) (CHECKED). The expansion rate can never exceed √(3E_c/8), and E lies between 0 and E_c.
- φ depends on time only, so it cannot carry a wave. KNOWN: this is a member of the family of De Felice, Doll and Mukohyama (VCDM, a "minimally modified gravity" with only the two waves of general relativity; cited from memory).

**Link to the transcript (HAND, an analogy only).** The transcript wanted a logarithmic wall that switches on by itself, tied to the phase of a Madelung wave. Here φ enters only through sin²(wφ), so it behaves like a phase, and each bounce is half a turn.

**Outside the black hole.** With K = φ = 0 the equations are those of general relativity in slices with K = 0, because E and E′ vanish at φ = 0 (HAND). The static and rotating charged black holes have such slices (KNOWN), so they are exact solutions here and keep g = 2.

## 3. The interior equations

Inside, use ds² = −dt² + a² dz² + r² dΩ². Let s be the shear, so a and r change at the rates K/3 + 2s and K/3 − s. With charge Q and radiation of strength μ streaming both ways along z (CHECKED from the action):

    6s² − 2/r² + 2Q²/r⁴ + 2μ/(a²r²) = E(φ),
    ṡ = −Ks + (1/r² − 2Q²/r⁴ + μ/(a²r²))/3,
    φ̇ = 1/r² + 3s² + E(φ).

The last line is a sum of positive terms, so **the clock never stops**.

The starting surface is the slice K = 0 between the horizons, at 2r² − 3Mr + Q² = 0. For Q = 0 that is r = 3M/2. The metric joins the ordinary black hole there with three continuous derivatives, since E differs from (2/3)φ² only at order φ⁴ (HAND). The acceleration of the clock slices jumps there.

## 4. Charge makes the interior bounce

**Theorem 2 (PROVED).** Let Q ≠ 0 and μ ≥ 0. Every solution exists for all later times, and

    r² ≥ r_min² = (√(1 + 2E_cQ²) − 1)/E_c > 0,        6s² ≤ E_c + 2/r_min².

The curvature seen by observers at rest in the slices stays below a fixed bound. There is no inner horizon.

*Proof.* The constraint gives 2Q²/r⁴ ≤ E_c + 2/r², which is the bound on r. It also gives 6s² ≤ E_c + 2/r² and 2μ/(a²r²) ≤ E_c + 2/r². So K, s, φ̇ and the matter terms are bounded, and ln r, ln a and φ cannot run off in finite time. The curvature is built from K, s, 1/r², K̇ and ṡ, all bounded. A horizon would need a = 0. ∎

**Theorem 3 (PROVED).** Let Q = μ = 0 and start with s > 0, as a black hole does. Once r < √(8/E_c), r reaches zero in finite time and the curvature diverges.

*Proof.* Now 6s² = E + 2/r² ≥ 2/r², so s never changes sign, and it starts positive. Then ṙ = r(K/3 − s) ≤ r√(E_c/24) − 1/√3, which which is negative for r < √(8/E_c) and stays so. ∎

The condition on r is not needed. r always gets that small, for this wall and for any other ([ANY_WALL.md](ANY_WALL.md), Theorem C).

| Q | E_c | μ | Ends at t | Smallest r | Floor r_min | Outcome (M = 1, COMPUTED) |
|---|---|---|---|---|---|---|
| 0.9 | 30 | 0 | not by 40 | 0.618 | 0.449 | regular |
| 0.1 | 1000 | 0 | not by 40 | 0.092 | 0.060 | regular |
| 0.9 | 30 | 0.3 | not by 30 | 0.4496 | 0.4488 | regular, strong radiation |
| 0.5 | 1000 | 0.3 | not by 30 | 0.149 | 0.146 | regular, strong radiation |
| 0 | 1000 | 0 | 1.41 | 0 | none | singular after many bounces |
| 0.9 | 30 | −0.01 | 3.97 | – | – | singular, negative energy |

In this table and the one in section 6, "regular" means that the curvature on the slices stays bounded up to the end of the run.

- **Why charge matters.** The electric field adds an energy that grows as 1/r⁴, faster than the 1/r² of the sphere's curvature. The clock wall caps the total, so r cannot shrink further. The tiniest charge is enough, but the floor is then tiny too: for Q² ≪ 1/E_c it is just r_min ≈ |Q|.
- **Same statement as for particles.** A point charge needs its field cut off at some radius. The clock wall does that for the black hole, at a radius fixed by the charge.
- The general floor on r holds for any extra homogeneous matter with non-negative energy density. The rest of the proof was done only for radiation along z.
- Whether light rays can run on forever is a separate question. Theorems 8 and 9 answer it.

### Charge does not need the symmetry

The audit in #103 asked, in effect, whether the bounce depends on exact symmetry. For spin it does (section 6). For charge the smallest size does not. Theorems 10 and 11 were found while answering the audit and were not registered beforehand.

**Theorem 10 (PROVED).** Take any slice of the clock-wall theory with a light field and any further uncharged matter of non-negative energy density. No symmetry is assumed. Let the slice be a tube S² × ℝ that repeats along its length, or is the same all along it, and let 4πQ be the electric flux through it. Then every cross-section has an area of at least

    A_min = 4π r_min²,        r_min² = (√(1 + 2E_cQ²) − 1)/E_c.

This is the same floor as in Theorem 2, so exact spheres are the worst case.

*Proof.* The lapse may vary in space, so the constraint holds at every point: R₃ + E(φ) = σ² + 2(E² + B²) + …, with all terms on the right non-negative. If the tube is the same all along its length, cut out a piece and join its ends, so that the slice becomes S² × S¹. Among all closed surfaces there that wrap the tube once, take one of least area. It exists and is smooth (KNOWN). At least one of its connected parts, S, is not the boundary of a region. Such a part wraps the tube exactly once, up to direction, so the full flux passes through it, and it is no larger than the whole. (This step was spelled out by Ahrazzle.) Its mean curvature is zero, and moving it by a constant distance cannot reduce its area to second order. Together with Gauss's equation this gives

    ∫_S R₃ dA ≤ ∫_S R_S dA ≤ 8π.

By the Cauchy–Schwarz inequality ∫_S (E·n)² dA ≥ (4πQ)²/A. Integrating the constraint over S gives 32π²Q²/A ≤ 8π + E_c A, which is the bound. ∎

- For E_c → 0 this is the known inequality A ≥ 4πQ² of general relativity, which also needs no symmetry (Dain, Jaramillo and Reiris, [1109.5602](https://arxiv.org/abs/1109.5602); read through summaries). The proof is an adaptation of theirs. The matching limit for spin, A ≥ 8π|J|, is known only with symmetry about an axis. That is the same split as here.
- **Why the difference:** the flux of charge through a closed surface is the same for every surface that wraps the tube. Spin has such a conserved flux only if there is a symmetry.
- **What it does not show:** it limits the area, not the curvature at each point. It does not say that solutions exist for all times, or what the growing long waves of section 5 lead to.

**Theorem 11 (PROVED).** In the five-dimensional interior of section 6, let the three axes be different and change in any way, with any frame dragging, but the same at every point. If there is an electric flux q ≠ 0, every solution exists for all later times. The geometric mean v = (r₁r₂b)^{1/3} of the axes obeys E_c v⁶ + 6v⁴ ≥ q². Here q²/(r₁r₂b)² is the energy of the electric field along z in the constraint.

*Proof.* Let A, B, C be the squares of the axes, so v⁶ = ABC. The 3-sphere has curvature 2(4AB − (A + B − C)²)/(ABC). By Schur's inequality this is at most 18/(A + B + C), and that is at most 6/v². Frame dragging only lowers the curvature of the slice (CHECKED). The flux is conserved because A_z enters the action only through its time derivative. The electric energy is at least q²/v⁶. The constraint gives q²/v⁶ ≤ E_c + 6/v², which is the bound on v. It also bounds the shear, the dragging and the energy of light by E_c + 6/v². So all rates are bounded, and the axes, a, the light field and φ stay finite and non-zero for any finite time. In particular one axis cannot vanish while another grows. ∎

This sharper form is Ahrazzle's ([comment in #102](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8189894298)). My first version had 8 in place of 6 and limited only the largest axis. The floor is exact: round data with no shear and only the flux q at E = E_c reach it.

The same deformed shapes that collapse without charge, now with it (COMPUTED, [`verify_unequal_axes.py`](verify_unequal_axes.py); β is the deformation defined in section 6):

| J | E_c | β | q | Followed to | J at the end | Smallest v | Floor |
|---|---|---|---|---|---|---|---|
| 2 | 30 | 0.2 | 0.1 | t = 12 | −0.008 | 0.214 | 0.194 |
| 2 | 30 | 0.2 | 0.5 | t = 12 | 1.63 | 0.439 | 0.392 |
| 0.4 | 1000 | 0.3 | 0.02 | t = 4 | −0.003 | 0.092 | 0.076 |
| 0.4 | 1000 | 0.05 | 0.1 | t = 7 | 0.039 | 0.188 | 0.140 |
| 0 | 30 | 0.2 | 0.3 | t = 8 | 0 | 0.324 | 0.316 |

The spin still leaks away in most runs, but the interior no longer collapses. In the fourth case small step errors grow quickly after t = 7, so later details are not reliable. The starting slices are made up for this test. They are not slices of a known charged black hole.

### After many bounces

**Lemma (PROVED).** For Q ≠ 0 and μ ≥ 0 the clock passes every whole phase wφ = nπ, each in finite time.

*Proof.* The constraint turns the clock equation into φ̇ = E + 1/r² + 3s². If φ stopped at a finite value, E would have to vanish there, so it would be a whole phase, approached from below. Let x be the distance to it and y = rx. For small x, |K| ≤ x and E ≥ x²/2, so

    ẏ ≤ r(x²/3 + x|s| − 3s² − x²/2) − 1/r ≤ −1/r,

because the bracket is never positive (CHECKED). Hence y does not grow, and then ṙ ≤ (2/3)y + 1/√3 is bounded, so r grows at most linearly in t. Then ∫dt/r diverges and y would become negative. ∎

**Theorem 8 (PROVED).** Let Q ≠ 0 and μ = 0, and let the clock run forever. From some time on, r grows without limit and a shrinks to zero. Every light ray or freely falling body that moves along z reaches the end in **finite** affine length or proper time, and the curvature along its path is unbounded.

*Proof.*

1. *s changes sign at most once, from plus to minus.* At s = 0 the constraint gives 2Q²/r⁴ ≥ 2/r², so ṡ = (1/r² − 2Q²/r⁴)/3 < 0.
2. *While r ≥ |Q|, r falls if s > 0 and rises if s < 0.* There 6s² ≥ E, and |K|/3 ≤ √(E/6) ≤ |s|. In each full turn ln r changes by at least a fixed amount. At every whole phase r ≥ |Q|, since E = 0.
3. *s becomes negative.* If s stayed positive, then going back in time from any whole phase r would only be larger. So r would always be at least |Q| and would fall by a fixed factor in each of infinitely many turns, which is impossible.
4. *Then r → ∞.* At the next whole phase r ≥ |Q|, and from then on r rises by a fixed factor in each turn. Also ȧ/a = K/3 + 2s ≤ −|s|, so a → 0.
5. *The length is finite.* The field equations give (CHECKED)

       (a r² s)˙ = (a/3)(1 − 2Q²/r²).

   The left side is the rate of a quantity that stays negative. Once r ≥ 2|Q| the right side is at least a/6. So ∫a dt from then on is at most 6ar²|s|. For a light ray with momentum p along z, the affine length is at most ∫a dt/|p|, and the same bound holds for the proper time of a moving body.
6. *The curvature.* Along a light ray in the z direction, G_kk = −(4/3) sin²(wφ) φ̇ p²/a². At each half phase φ̇ ≥ E_c, while a → 0. ∎

After many turns, each turn adds one third of the length of the turn before (COMPUTED: 0.334 to 0.337). In the limit the factor is exactly 1/3 (HAND, found by Ahrazzle, checked here). Let x be the distance of φ to the nearest whole phase and z = rx/√(3 + r²x²). On the way to a whole phase ln(−ar²s) falls by ∫₀¹dz/(2 − z) = ln 2, and on the way out by ∫₀¹dz/(2 + z) = ln(3/2), together ln 3. The length of a turn is three times the drop of −ar²s, up to terms that vanish as r grows. For Q = 0.9 and E_c = 30 the length converges to about 1.10 M, although infinite time passes for an observer at rest.

**Theorem 9 (PROVED).** Let Q ≠ 0 and μ > 0. Then every light ray and every freely falling body runs on forever in the future. The interior is complete.

*Proof.* The constraint gives 2μ/(a²r²) ≤ E_c + 2/r_min², so ar ≥ c₀ > 0. For a path with momentum p, angular momentum L and mass m, the energy measured in the slices is at most m + |p|/a + |L|/r ≤ Cr. Its affine length is therefore at least ∫dt/(Cr). After each whole phase let x be the distance from it, y = rx and dτ = dt/r. With E ≤ (2/3)x² one finds dy/dτ ≤ (5/3)y² + y/√3 + 2 < 5 while y ≤ 1. To reach the next whole phase y must grow from 0 to at least r_min π/w. So every turn adds at least min(1, r_min π/w)/5 to ∫dt/r, and by the lemma there are infinitely many turns. ∎

- **So radiation, which destroys the inner horizon in general relativity, repairs the far end here.** Even μ = 10⁻⁴ does (COMPUTED: the affine length is still growing after eight turns).
- This needs radiation that stays steady along z. A real tail fades, and that case is open.
- The curvature felt along a path still grows with r in Theorem 9, but it takes infinitely long.
- **In five dimensions with spin** and no radiation, the affine length also converges (COMPUTED: 0.382, 0.619, 0.630, 0.6304 at phases 0.5, 1.5, 2.5, 3.5 for J = 2, E_c = 30). So Theorem 5 needs the same correction as Theorem 2.

## 5. The waves are healthy

This is where the earlier walls failed. The full action was expanded to second order for ℓ = 2 to 6 and all wavelengths along z, coupled to light, on the interior of section 3 without radiation streams (μ = 0). The dependence on L = ℓ(ℓ+1) is a cubic fitted with two points to spare. Two independent tests hold exactly (CHECKED): every symmetry under changes of space coordinates and electromagnetic gauge, for an arbitrary K(t); and, for E = (2/3)φ², symmetry under changes of time as well.

**Theorem 4 (PROVED, given that expansion).** Write κ = k²r²/a².

- **Even modes, ℓ ≥ 2.** Two moving fields remain, one of gravity and one of light, and

      det(kinetic) = 16 L²(L−2) (L + κ + r²φ̇)² / D.

  With L = 6 + n, D is a polynomial in n, κ, (rs)² and Q²/r² with 81 terms, all positive. So the kinetic matrix is positive always and everywhere.
- **Twist modes.** Kinetic matrix diag(L(L−2)/(L−2+κ), 4L), also positive.
- **ℓ = 1** carries only light, and **ℓ = 0** carries no wave.
- **The instantaneous part never breaks down.** Its determinants vanish only if L + κ + r²φ̇ = 0 or D = 0. Neither happens, because r²φ̇ ≥ 1.

All four waves move at the speed of light at high frequency (CHECKED: the error falls as 1/frequency).

**Through the bounce (COMPUTED).** Waves cross it with finite growth. The table gives the largest value up to t = 3 or t = 8.

| Wave | Q | E_c | k | ℓ | Largest gravity amplitude | Largest light amplitude |
|---|---|---|---|---|---|---|
| even | 0.9 | 30 | 1 | 2 | 1.8 | 1.3 |
| even | 0.2 | 300 | 0.03 | 3 | 2.5 | 5.0 |
| twist | 0.9 | 30 | 1 | 2 | 1.7 | 1.3 |
| twist | 0.2 | 300 | 0.3 | 3 | 43 | 3.1 |
| twist | 0.2 | 300 | 0.03 | 3 | 163 | 3.7 |
| twist | 0.2 | 300 | 0.0001 | 3 | 230 | 3.9 |

So long twist waves are amplified, by up to 230 in these runs. **They do not fade soon, and the longest do not fade at all** (corrected after the audit in #103):

| Q | E_c | ℓ | k | Followed to | Largest gravity amplitude | At the end |
|---|---|---|---|---|---|---|
| 0.2 | 300 | 3 | 0.0001 | t = 8 | 230 | 204 |
| 0.2 | 300 | 3 | 0.0001 | t = 100 | 275 | about 4 |
| 0.9 | 30 | 2 | 0 | t = 8 | 161 | 161 |
| 0.9 | 30 | 2 | 0 | t = 40 | 3.5·10³ | 3.5·10³ |
| 0.9 | 30 | 2 | 0 | t = 1000 | 2.4·10⁵ | 2.4·10⁵ |

(Corrected 2026-12-29T14:19Z. The first version of the last two rows had 4.2·10³ and 1.5·10⁵, from steps that were too coarse. The new values agree with separate code for k = 0 to 0.02%.)

A wave of finite length did fade, but only after the third bounce. For k = 0 the growth had not stopped when the run ended. It is then proportional to t, so no single bound covers all wavelengths. A small long disturbance therefore leaves the range where this linear treatment holds. **What the full equations do then** has been computed for the charged interior with a twist that is the same all along z ([DEFORMED_CHARGE.md](DEFORMED_CHARGE.md)). The twist comes to dominate between the bounces, the curvature stays bounded through two bounces in all nine cases, and the second bounce undoes most of the deformation. These runs end at phase 1.9, where the linear growth for (0.9, 30) is about 120-fold. The factor 2.4·10⁵ in the table is reached at phase 1.99995, in the quiet stretch after the second bounce. **That stretch has now been followed with a better method** ([QUIET_STRETCH.md](QUIET_STRETCH.md)): the twist takes over completely and draws the slice out into a very long spindle, but the curvature stays below its earlier maximum, apart from one case that exceeds it by 2%. Only two of the nine cases reach phase 2 by the registered rule. The third bounce is open, and there is no proof.

## 6. Spin

A rotating interior in four dimensions depends on the angle, so the equations of section 3 do not apply. In **five** dimensions there is an exact shortcut. If the two spins are equal, the interior is the same at every point of the sphere:

    ds² = −dt² + a² dz² + (r²/4)(σ₁² + σ₂²) + (b²/4)(σ₃ + w dz)²,

with σ₁, σ₂, σ₃ the standard frame on the 3-sphere and w(t) the frame dragging. The clock wall becomes K = −(2/3)E′, E = E_c sin²(cφ), c² = 3/(4E_c). With Σ² the shear of the three stretching rates and J the conserved spin, the action gives (CHECKED)

    Σ² + 2J²/(r⁴b⁴) − 8/r² + 2b²/r⁴ = E(φ),        φ̇ = E/3 + Σ² + 2J²/(r⁴b⁴).

The clock again never runs backwards. For E = (3/4)φ² the known spinning black hole of Myers and Perry solves these equations exactly (CHECKED). In general relativity it has an inner horizon.

**Theorem 5 (PROVED).** Let J ≠ 0. Every solution exists for all later times, the curvature seen by observers at rest in the slices stays below a fixed bound, there is no inner horizon, and

    r² ≥ (√(16 + 2E_c |J|^{2/3}) − 4)/E_c > 0.

*Proof.* Put X = E_c + 8/r². The constraint gives Σ² + 2J²/(r⁴b⁴) + 2b²/r⁴ ≤ X, and all three terms are non-negative, so each is at most X. From the last, b⁴ ≤ X²r⁸/4. Put into the second, X³r¹² ≥ 8J², so E_c r⁴ + 8r² ≥ 2|J|^{2/3}, which is the bound. Then X is bounded, and with it every rate and φ̇, so a, r and b stay finite and positive for any finite time. The curvature is built from these rates, their first derivatives, 1/r², b²/r⁴ and the frame dragging J/(r²b²), all bounded. ∎

A sharper floor, with 2 replaced by 3·2^{1/3} ≈ 3.78, is proved in the audit in #103.

| J | E_c | Ends at t | Smallest r | Floor | Outcome (M = 1, COMPUTED) |
|---|---|---|---|---|---|
| 2 | 30 | not by 40 | 0.664 | 0.467 | regular |
| 0.4 | 1000 | not by 40 | 0.234 | 0.171 | regular |
| 0.04 | 1000 | not by 40 | 0.196 | 0.109 | regular |
| 0 | 1000 | 0.885 | 0 | none | singular |

**Without the exact symmetry it fails.** Let the axes be r₁ and r₂ instead of r and r. Then J is no longer conserved (CHECKED; found in the audit in #103):

    dJ/dt = −b w (r₁² − r₂²)² / (a r₁ r₂).

Starting with r₁ = r e^β and r₂ = r e^{−β}, the full equations give (COMPUTED, [`verify_unequal_axes.py`](verify_unequal_axes.py)):

| J | E_c | β | Followed to | J at the end | Largest axis at the end |
|---|---|---|---|---|---|
| 2 | 30 | 0.1 | t = 24.7 | 0.003 | 0.3 × floor |
| 2 | 30 | 0.2 | t = 6.6 | −0.003 | 0.3 × floor |
| 0.4 | 1000 | 0.05 | t = 5.6 | 0.0001 | 0.3 × floor |
| 0.4 | 1000 | 0.3 | t = 2.5 | 0.0001 | 0.3 × floor |

The runs stop at 0.3 times the floor of Theorem 5. All three axes are then smaller than the theorem allows, so its protection is gone. One run was followed to a tenth of the floor and was still shrinking. That it ends in a singularity is likely but not proved. The audit also found cases that were still open when stopped.

**In four dimensions (HAND, an estimate).** To second order in spin, the frame dragging has shear energy 12J²/r⁶ when averaged over the sphere (CHECKED). That grows faster than the 1/r² of the sphere's curvature, just as charge does, so it should stop the collapse as well. But the average leaves out the dependence on angle, and near the bounce the spin terms are no longer small. So this is a reason to expect the same result, not a derivation. The full calculation has since been done in [ROTATING_INTERIOR.md](ROTATING_INTERIOR.md) and agrees.

The uncharged spinning case matters most for nature, since real black holes spin and are nearly neutral.

## 7. Why the waves stay healthy, also with spin

**Theorem 6 (PROVED).** Take a homogeneous interior in any dimension, with matter that does not couple to the clock. For waves that vary in space, the second-order action at a given moment is the same function of the state (slice geometry, shear, matter) as in general relativity in slices of uniform K. The function E(φ) does not appear.

*Proof.* For d space dimensions both theories have the form N√h[R + σ² + 2(1−1/d)Kφ + E(φ)] plus matter, with φ uniform. In general relativity this is the choice of slices with uniform K. It is allowed because the equation for the lapse has the operator λ + φ̇, with λ the eigenvalue of −∇², and this is positive in all the interiors here. Since φ is uniform, waves do not disturb it. After integration by parts φ enters the action only through the numbers E and φ̇. The constraint fixes E in terms of the state, and the condition that the constraint is preserved fixes φ̇. Neither relation mentions the function E(φ). ∎

So the clock wall adds no wave, changes no wave speed, and has no ghost that general relativity does not have. It acts only through the motion of the background. In section 5 this showed up as an action that does not depend on K.

**Theorem 7 (PROVED for interiors without matter, spin included).** Describe the waves by transverse trace-free tensors. Put Λ = λ + φ̇ > 0 and let Σ² be the total shear. The inverse of the kinetic matrix is the identity, except in one direction for each scalar harmonic, where it is

    1 − s²[(3d−2)Λ − 2dΣ²] / ((d−1)Λ²),        0 ≤ s² ≤ Σ²,

with s² the size of the transverse part of the shear times that harmonic. 
*Proof.* Write the slice metric as e^{2ψ}e^X with X transverse and trace-free, and the lapse as 1 + n. Put u = dψ − n. Only the shear depends on the shift, and removing the shift leaves the transverse part of ½Ẋ + uΣ. With S the transverse part of the shear times the harmonic, s² = |S|², this gives ¼|Ẋ|² + u S·Ẋ + (s² − Σ²)u². Add the terms in ψ and n from R, E and φ̇, and use the constraint R + E = Σ² and φ̇ = (dΣ² − R)/(d−1). The part quadratic in ψ and u is then

    W ψ² − 2(d−1)Λ ψu + s² u²,        W = (d−1)[(3d−2)Λ − 2dΣ²].

Eliminating ψ and then u turns the kinetic matrix into 1 + S Sᵀ/((d−1)²Λ²/W − s²). Its inverse is 1 − S Sᵀ W/((d−1)²Λ²), which is the formula. The other terms contain X without a time derivative and do not affect it. ∎ (Algebra CHECKED for any d.)

- **In four dimensions** this gives the polynomial D of section 5 exactly for Q = 0 (CHECKED). The two derivations use different gauges and different methods, one by hand and one by brute force. The spinning case has no such second derivation yet.
- **In five dimensions** it is positive for short waves, whenever λ + E/3 > Σ². For a few long waves it can dip slightly below zero for a moment, but never below −1/24.
- **That dip is not a disease of the clock wall.** By the same formula it occurs inside the ordinary spinning black hole of general relativity as well (COMPUTED), as Theorem 6 says it must. I read it as a sign that these variables are a poor choice for long waves at that moment, since general relativity has no ghost. I have not found better variables that show this directly.
- Nothing in the wave equations diverges, because Λ never vanishes. So each wave grows by a finite factor in any finite time. How large that factor is has been computed only for the family below.

**One family followed through the bounce (COMPUTED).** With two equal spins, the waves of highest charge decouple completely. For j = 0, ½, 1, … and P = j + 2 they obey (CHECKED)

    (V ẋ)˙ + V ω² x = 0,    ω² = (k + Pw)²/a² + 4P²/b² − 4P/r²,    V = a r² b.

In nine runs with J from 0.04 to 2 they never doubled, and had faded to less than 0.15 of their starting size at the end. That depends on the wavelengths chosen: the audit in #103 finds growth by 10 to 37 times for waves tuned to the frame dragging, k ≈ −2w (I have not repeated this). The other waves of the spinning interior are covered by Theorems 6 and 7, but were not followed in time.

## 8. The quantum energy of empty space

[TORSION.md](TORSION.md) named this as the next candidate. It does not protect the inner horizon.

- For a charged black hole with nothing sent in, the two-dimensional (Polyakov) estimate gives a steady ingoing flux −Nκ₋²/48π at the inner horizon, for N fields (CHECKED). It is negative and does not fade, so it beats any radiation tail that does.
- Added by hand to the evolution of `verify_torsion.py` as a constant flux ±10⁻⁴, it sends the mass at v = 40 to −1.7·10⁶ or +6·10⁵, against 4.6·10³ without it (COMPUTED, scratch run: add the constant to `ingoing` and its integral to `first_mass`). Either sign runs away. This is not self-consistent quantum gravity.
- In four dimensions the sign depends on the charge. Zilberman, Ori and co-workers computed the true fluxes ([2105.06521](https://arxiv.org/abs/2105.06521)). They say that the sign tells whether the horizon is pushed outwards or crushed. I read only summaries.
- PR #104 studies the positive steady flux for the repaired curvature wall, where it does help in spherical symmetry.

In the clock-wall interior, a steady **negative** stream is the one thing found that destroys the charged solution. [QUANTUM_ENERGY.md](QUANTUM_ENERGY.md) shows that in the two-dimensional estimate this does not happen: the steady part is never negative, the smallest radius does not change, and in thermal balance the quantum energy even makes the endless interior complete. Waves with angular dependence are not included there, so the four-dimensional answer is OPEN.

## 9. Where the search stands

| Candidate | Outcome |
|---|---|
| The transcript's wall, det G̃ > 0 | does not act in vacuum ([THEOREM.md](THEOREM.md)) |
| Repaired curvature wall | works for exact spheres, breaks the waves otherwise ([ROTATION.md](ROTATION.md)) |
| Softer wall | keeps the waves, leaves the singularity (PR #104) |
| Spread-out Dirac matter | is lost in the collapse ([DIRAC.md](DIRAC.md)) |
| Torsion | acts too weakly on the mass ([TORSION.md](TORSION.md)) |
| Quantum energy of empty space | moves the singularity, does not remove it (section 8) |
| **Clock wall** | **bounded curvature on every slice and healthy with charge, but complete only with steady radiation or if the clock stops; but the longest waves keep growing; the same bound with spin in five dimensions only for two exactly equal axes; regular with spin in four dimensions for two bounces, with and without charge (computed); an extension, not a prediction; fails without charge and spin, or with steady negative energy** |

**Next steps**, in order of importance:

1. A proof that the curvature of a deformed charged interior stays bounded, or a case where it does not. Nine deformed cases survive two bounces ([DEFORMED_CHARGE.md](DEFORMED_CHARGE.md)), and so do nine with charge, spin or both ([CHARGE_AND_SPIN.md](CHARGE_AND_SPIN.md)). In the quiet stretch after the second the curvature does not run away either, as far as they can be followed ([QUIET_STRETCH.md](QUIET_STRETCH.md)). With charge and spin seven of nine cases count, and they say the same ([QUIET_STRETCH_SPIN.md](QUIET_STRETCH_SPIN.md)). One case, with much charge and little spin, has been followed through a third bounce, as Ahrazzle predicted, and three with a weaker wall through a fourth ([THIRD_BOUNCE_CHECK.md](THIRD_BOUNCE_CHECK.md)). Before phase 3 the first case leaves the quiet stretch in steps that follow a simple rule ([CASCADE.md](CASCADE.md)). For the others it is open.
2. What selects the continuation: the covariant theory allows several ([MATTER_CLOCK.md](MATTER_CLOCK.md), section 4).
3. The back-reaction of the quanta that the bounce creates. How many there are is known for a scalar field ([ANGULAR_WAVES.md](ANGULAR_WAVES.md)); what they do to the interior is not.
4. Waves on the rotating interior in four dimensions, also without symmetry round the axis. Theorem 6 is for homogeneous interiors, which this one is not.
5. Waves that vary along z in a nonlinear way, such as a real fading tail of radiation.

**What would refute it:** a negative kinetic eigenvalue for allowed (r, s, Q, κ, L) with E ≥ 0; a solution of section 3 with Q ≠ 0, μ ≥ 0 and r below r_min, or of section 6 with J ≠ 0 below its floor; an error in the second-order action that passes both symmetry tests; or a homogeneous interior where the wave action differs from that of general relativity at the same state.

## Prior work

From searches on 2026-12-29, read through summaries only:

- Chamseddine and Mukhanov, [1612.05861](https://arxiv.org/abs/1612.05861): bounded curvature inside a neutral black hole in mimetic gravity, with ever smaller black holes nested like Russian dolls. **Closest.** They report a regular end state for the neutral case. In the theory here the neutral case ends singular. The theories differ and I have not compared the equations.
- Quintin and Yoshida, [1911.06040](https://arxiv.org/abs/1911.06040), and Sakakihara, Yoshida, Takahashi and Quintin, [2005.10844](https://arxiv.org/abs/2005.10844): the same idea of limiting the expansion rate with a field that has no waves, for universes.
- De Felice, Maeda, Mukohyama and Pookkillath, [2211.14760](https://arxiv.org/abs/2211.14760), and Jalali, Martens and Mukohyama, [2306.10672](https://arxiv.org/abs/2306.10672): collapse in this family of theories. Their slices stop inside the horizon, which the first of them reads as a sign that the theory needs completing there. This is limit 1 above.
- [2312.11450](https://arxiv.org/abs/2312.11450): in loop quantum gravity the inner horizon of a charged black hole is replaced by a transition surface. A similar picture from a different theory.

The equal-spin shortcut in five dimensions is a standard tool, used for example in [1605.08901](https://arxiv.org/abs/1605.08901).

I did not find Theorem 2, Theorem 5 or the wave action of section 5 in these searches. Theorem 10 is a small change to a known theorem.

## Reproduction

```bash
python3 -I -B verify_clock_wall.py     # sympy, mpmath and numpy; about 35 s on 4 cores
python3 -I -B verify_clock_spin.py     # sympy and numpy; about 4 s
python3 -I -B verify_spin_waves.py     # numpy; about 3 s
python3 -I -B verify_unequal_axes.py   # sympy and numpy; about a minute and a half
python3 -I -B verify_matter_clock.py   # sympy and numpy; about 20 s
python3 -I -B verify_any_wall.py       # sympy; about 10 s
```
