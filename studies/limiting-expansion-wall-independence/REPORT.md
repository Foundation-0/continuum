# Limiting expansion in a homogeneous interior: what the conclusions need, and what no wall in the class can do

**Research note for continuum | 1 January 2027**

Scope: classical mathematical physics and internal consistency of a reduced model. The statements below are theorems about one system of ordinary differential equations, (Σ) of section 1, and about the metric it defines. Nothing here is a claim about real black holes, about singularity resolution or about cosmic censorship, and no physical applicability is inferred from the reduced model.

Labels: **PROVED** (complete argument in this note), **CHECKED** (exact rational replay by the shipped verifier), **COMPUTED** (double-precision numerics, illustration only), **KNOWN** (standard result, cited), **HAND** (derived by hand, not independently checked), **REPORTED** (statement about a primary source checked by someone else and relayed; not re-read in this session), **OPEN**.

## Main results

The matter and geometry equilibrium idea of [#101](https://github.com/Foundation-0/continuum/pull/101) was made precise in [#102](https://github.com/Foundation-0/continuum/pull/102) as a *clock wall*: a slicing field φ whose potential E(φ) replaces the (2/3)K² of general relativity and caps the expansion rate K of the slices. All interior theorems there are stated and proved for one potential, E = E_c sin²(wφ), and several proofs use its periodicity. This note asks which of those conclusions belong to the principle "the expansion rate is limited" and which belong to that one function.

Let the wall E be twice continuously differentiable with K(φ) = −(3/4)E′(φ), and define the class

    𝒲(E_c):   (3/8) E′(φ)²  ≤  E(φ)  ≤  E_c     for all φ.

The left inequality says (2/3)K² ≤ E: the wall never exceeds the general-relativity value of E at the same K. It is equivalent to non-positive energy density of the effective clock fluid (section 1). The sin² wall of #102, a tanh² wall, a rational wall, a mixed trigonometric wall and the zero wall are members (CHECKED).

1. **Floor and no horizon (PROVED, Theorem 2.2).** For charge Q ≠ 0 the bounds of #102 Theorem 2 need only E ≤ E_c and bounded K. No Killing horizon is reached at finite proper time t of the slicing, in either time direction. This is forced by the bounded trace alone (Proposition 2.1).
2. **Neutral interiors end (PROVED, Theorems 3.1 and 3.2).** For every wall in 𝒲 and every neutral vacuum state with s > 0, the sphere radius is strictly decreasing, with ṙ ≤ −1/√(6E_c r² + 12), and reaches zero within proper time r₀√(6E_c r₀² + 12). The Kretschmann scalar diverges. #102 Theorem 3 had this for the sin² wall below r = √(8/E_c). With comoving matter and a wall in 𝒲, r keeps falling at rate at least δ/√(6E_c r² + 12) while r²ρ ≤ 1 − δ, so a floor needs r²ρ to come arbitrarily close to 1 or exceed it. A fluid with |p| ≤ ρ cannot do that from small enough radius and density (Theorem 3.2).
3. **The hypothesis E ≥ 0 cannot simply be dropped (PROVED, Proposition 3.3).** A wall has a static neutral interior of Nariai type exactly at clock values where E = −(3/4)E′² < 0. So a bounded wall that dips below zero in that way can hold a neutral interior at fixed radius forever. This does not make E ≥ 0 necessary: some negative walls still collapse.
4. **Charged interiors are incomplete at both ends (PROVED, Theorem 4.1).** For every wall in 𝒲 and Q ≠ 0, every stream-free solution has exactly one shear zero. After it the radius grows without bound and ∫a dt converges, so every geodesic with momentum along the tube reaches the end of the slicing at finite affine length. The same holds toward the past. #102 Theorem 8 had the future half for the sin² wall, by an argument that counts phases.
5. **That end admits no C² continuation along the tube's light rays, for every wall in the class (PROVED, Theorem 4.3).** Along each light ray that moves purely along the tube, Ric(k,k) is unbounded. No curvature scalar is shown to diverge in the charged case. The proof does not use periodicity. It separates the case in which the clock runs on from the case in which it stalls, and shows (Lemma 4.2) that a stall is only possible at a zero of E with (3/4)E″ ≤ 1/4.
6. **An exact member (PROVED, CHECKED, section 5).** For the zero wall the charged interior is r² = Q² + τ²/3, a = V/r². It has floor |Q|, bounded and decaying sectional curvatures, total affine length √3 πV/|Q| along the tube, total clock advance 3√3 π/(2|Q|), and Ric(k,k) → −∞. It shows that the clock can stall, so the Lemma of #102 ("the clock passes every phase") is a property of walls with (3/4)E″ > 1/4 at their zeros and not of the class.
7. **A budget identity (PROVED, CHECKED, section 4.4).** For any wall, ∫(a²/p²) Ric(k,k) dt = −(2/3)[φ + K(φ)]. It vanishes identically in general relativity. With K bounded, the integrated violation of null convergence is fixed by how far the clock runs.

**What does not follow.** No member of 𝒲 gives a geodesically complete homogeneous interior without streams: the neutral ones crush, the charged ones bounce and then end at finite affine length with Ric(k,k) unbounded along the tube's light rays. Whether steady radiation repairs the far end for general walls (#102 Theorem 9 does this for sin²) is open. Whether Theorems 4.1 and 4.3 survive without the left inequality of 𝒲 is open; one run outside the class behaves the same way but with a non-monotone radius (COMPUTED).

**Comparison with established regular black holes (section 7).** Models of Bardeen and Hayward type, black bounces and polymer models all pass through a regular Killing horizon at finite proper time. Proposition 2.1 excludes that on any homogeneous slicing with bounded K. This locates the difference precisely; it does not say which behaviour is physical. For the limiting-curvature model of Chamseddine and Mukhanov, the sin² wall is the Legendre-dual form of their f(χ) on the principal branch. Their nested-interior recursion is reproduced in the regime where it is derived, with the sphere's curvature dropped; the exact system, which keeps it, ends singular by Theorem 3.1. No conflict with their published conclusion is asserted, because one identification (the branch continuation of f) remains unchecked.

No novelty is claimed. Results were not searched against the literature beyond the summaries listed in section 8.

## 1. Setting and the assumptions taken over

### 1.1 The reduced system

From [#102, CLOCK_WALL §2–3](https://github.com/Foundation-0/continuum/blob/f96a4a56d16ceaeb350e9a1917d6b0fda956b0d4/studies/entropic-madelung-equilibrium/CLOCK_WALL.md), taken as the definition of the model:

    L = N √h [ R₃ + σ_ij σ^ij + (4/3) K φ + E(φ) ] + Maxwell,        φ = φ(t).

Varying φ gives K = −(3/4)E′(φ) =: K(φ). With E = (2/3)φ² this is general relativity in slices of constant K, and K = −φ. On the homogeneous interior

    ds² = −dt² + a(t)² dz² + r(t)² dΩ²,      ȧ/a = K/3 + 2s,      ṙ/r = K/3 − s,

with radial electric charge Q and no streams (μ = 0 in the notation of #102), the equations are

    (Σ)    ṙ = r (K(φ)/3 − s)
           ȧ = a (K(φ)/3 + 2s)
           ṡ = −K(φ) s + (1/r² − 2Q²/r⁴)/3
           φ̇ = 1/r² + 3s² + E(φ)
           C := 6s² − 2/r² + 2Q²/r⁴ − E(φ) = 0.                                   (1.1)

These are #102's interior equations with E left arbitrary. In the derivation there, nothing uses the form of E.

**Assumptions inherited, not examined here.** (a) The action above, including that φ depends on time only. (b) Homogeneity of the interior. (c) No streams and no matter other than the Maxwell field, except in Theorem 3.2. (d) Units with 8πG = 1 in the convention where the charge term is 2Q²/r⁴. The attachment of this interior to an exterior, the wave content and the rotating case of #102 are outside this note.

### 1.2 Identities valid for every wall

The verifier treats E, E′, E″ as free symbols and the time derivative along (Σ) as a derivation, so each line holds for every C² wall at once (CHECKED, 10 identities, 12 planted errors each rejected).

    Ċ = −(4/3) K C                                   (off shell)                     (1.2)
    (s a r²)˙ = (a/3)(1 − 2Q²/r²)                    (off shell)                     (1.3)
    (a r²)˙ = K a r²,        (a/r)˙ = 3 s a/r.

(1.3) is stated for any wall in [#103's audit, §3.2](https://github.com/Foundation-0/continuum/blob/e6cd37f222a5e76ec94f6da9abfe26893ffc579e/studies/entropic-madelung-equilibrium/analysis/peer_audit_clockwall/REPORT.md). The mixed Einstein tensor of the metric is (KNOWN, standard Kantowski–Sachs form; H_a = ȧ/a, H_r = ṙ/r)

    G^t_t = −(1/r² + H_r² + 2H_aH_r),   G^z_z = −(2r̈/r + H_r² + 1/r²),   G^θ_θ = −(ä/a + r̈/r + H_aH_r).

On solutions of (Σ) the metric solves Einstein–Maxwell with an additional comoving **isotropic** fluid, the clock fluid:

    ρ_c = K²/3 − E/2                                                                   (1.4)
    G^θ_θ − G^z_z = 2Q²/r⁴        (the clock adds no anisotropic stress, off shell)    (1.5)
    ρ_c + p_c = −(2/3) φ̇ (1 + K′(φ))                                                  (1.6)
    Ric(k,k) = (p²/a²)(−2r̈/r + 2H_aH_r) = −(2p²/(3a²)) φ̇ (1 + K′(φ))                (1.7)
    ρ̇_c = −K (ρ_c + p_c).                                                             (1.8)

In (1.7), k = (p/a)∂_t + (p/a²)∂_z is the affinely parametrised tangent of a light ray along the tube with conserved momentum p. In general relativity K′ = −1 and the right sides of (1.6) and (1.7) vanish.

**Reading of the class.** By (1.4), (2/3)K² ≤ E is the same as ρ_c ≤ 0. So 𝒲(E_c) consists of the walls whose clock fluid never has positive energy density and whose E is bounded by E_c. Consequences used below:

    E ≥ 0,      |K| ≤ K_m := √(3E_c/2),      |K|/3 ≤ √(E/6).                          (1.9)

At a zero φ* of a wall in 𝒲, E′(φ*) = 0 and κ := (3/4)E″(φ*) = −K′(φ*) lies in [0, 1]. (Expand (3/8)E′² ≤ E to second order: (3/8)E″² ≤ E″/2.)

Members (CHECKED on rational grids, 0 ≤ (3/8)E′² ≤ E ≤ E_c):

| Wall | E(φ) | Relation | κ at zeros |
|---|---|---|---|
| sin² (#102) | E_c sin²(wφ), w² = 2/(3E_c) | (3/8)E′² = E(1 − E/E_c) | 1 |
| tanh² | E_c tanh²(φ/φ_s), φ_s² = 3E_c/2 | (3/8)E′² = E(1 − E/E_c)² | 1 |
| rational | (2/3)φ²/(1 + u), u = (2/3)φ²/E_c | (3/8)E′²(1 + u)³ = E | 1 |
| mixed | E_c(7u + u²)/8, u = sin²(wφ), w² = 16/(21E_c) | 1 + K′ = (8/7)(u + u²) | 1 |
| zero | 0 | K ≡ 0 | 0 |

The mixed wall is the non-sine control proposed in [a review comment on #102](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8269054847). At u = 1/2 it has K² = 3E_c/7, already above the peak 3E_c/8 of the sin² wall (CHECKED). Its own maximum lies at 8u² + 8u − 7 = 0, where K′ = 0, and is about 0.435 E_c (HAND). So the peak constant of #102 is a property of the sine and not of the class; the class bound is K_m² = 3E_c/2.

**Lemma 1.1 (PROVED; sufficient condition, from the same comment).** If E ≥ 0 everywhere and E″ ≤ 4/3 everywhere, then (3/8)E′² ≤ E. So 0 ≤ E ≤ E_c together with K′ ≥ −1 implies E ∈ 𝒲(E_c).

*Proof.* Taylor's bound gives E(y) ≤ E(φ) + E′(φ)(y − φ) + (2/3)(y − φ)². At y = φ − (3/4)E′(φ) the right side is E − (3/8)E′² (CHECKED as an identity), and the left side is non-negative. ∎

The converse fails: membership in 𝒲 forces E″ ≤ 4/3 only at zeros of E.

**Time reversal.** If (r, a, s, φ)(t) solves (Σ) for E, then (r, a, −s, −φ)(−t) solves (Σ) for Ẽ(φ) = E(−φ), and Ẽ ∈ 𝒲(E_c) when E is (HAND, by substitution). So every forward statement for the class has a backward twin.

## 2. The floor, and why a bounded trace excludes horizons

**Proposition 2.1 (PROVED).** Let a metric −dt² + a²dz² + r²dΩ² have |K| ≤ K_m on an interval of t, where K = ȧ/a + 2ṙ/r. Then V = ar² satisfies V(t₀)e^{−K_m|t−t₀|} ≤ V(t) ≤ V(t₀)e^{K_m|t−t₀|}. In particular a = 0 with r > 0 cannot occur at a finite t of that interval.

*Proof.* d ln V/dt = K. ∎

This is elementary and is the core of the comparison in section 7: on a homogeneous slicing, reaching a Killing horizon of ∂_z at finite proper time forces K to be unbounded. In the Reissner–Nordström interior sliced by r, K behaves like 1/t at each horizon (KNOWN).

**Theorem 2.2 (PROVED; generalises #102 Theorem 2 at μ = 0).** Let Q ≠ 0, E ≤ E_c and K(φ) bounded. Every solution of (Σ) exists for all t ∈ ℝ, and

    r² ≥ r_min² = (√(1 + 2E_cQ²) − 1)/E_c,        6s² ≤ E_c + 2/r_min²,        a(t) > 0 for all t.

*Proof.* C = 0 and 6s² ≥ 0 give 2Q²/r⁴ ≤ E + 2/r² ≤ E_c + 2/r², that is E_c r⁴ + 2r² − 2Q² ≥ 0, which is the floor (CHECKED on grids). Then 6s² ≤ E + 2/r² gives the shear bound. The right sides of the equations for ln r and ln a are bounded. E′ is bounded, so |E| grows at most linearly in φ and φ̇ cannot blow up in finite time. The vector field is locally Lipschitz, so solutions extend to all t. ∎

What this uses: the upper bound E ≤ E_c and bounded K. It does not use E ≥ 0 or the left inequality of 𝒲. The formula for r_min is read as its limit |Q| when E_c → 0, which the zero wall attains (section 5). Throughout, "time" means the proper time t of the slicing; in terms of the clock value φ the same events can lie at finite φ when the clock stalls.

## 3. Neutral interiors

### 3.1 Vacuum

**Theorem 3.1 (PROVED; generalises #102 Theorem 3).** Let E ∈ 𝒲(E_c), Q = 0, and take a state with s > 0 and radius r₀. Then s > 0 for as long as the solution exists,

    ṙ ≤ −1/√(6E_c r² + 12) < 0,

and r reaches 0 at a finite proper time T* ≤ r₀ √(6E_c r₀² + 12). On [0, T*) the volume V = ar² stays between V₀e^{−K_m T*} and V₀e^{K_m T*}, so a → ∞, and the Kretschmann scalar is at least 4/r⁴ → ∞.

*Proof.* The constraint reads 6s² = E + 2/r² ≥ 2/r² > 0, so s cannot vanish. With (1.9),

    ṙ/r = K/3 − s ≤ √(E/6) − √((E + 2/r²)/6)
        = −(1/(3r²)) / ( √(E/6) + √((E + 2/r²)/6) )
        ≤ −(1/(3r²)) / ( 2√((E_c + 2/r²)/6) ),

which is the stated rate. Since r ≤ r₀, ṙ ≤ −1/√(6E_c r₀² + 12) and r reaches zero by the stated time. As long as r ≥ ε > 0 all rates are bounded, so the solution exists until r → 0. The volume bound is Proposition 2.1. The sectional curvature of the plane tangent to the sphere is W = (1 + ṙ²)/r², and the Kretschmann scalar is 4(X² + 2Y² + 2Z² + W²) ≥ 4/r⁴ in the notation of the six sectional curvatures (KNOWN form, quoted in #103). ∎

So the end state is a spindle: the sphere closes while the tube stretches, at finite proper time of the comoving observers, with a divergent curvature scalar. The statement is global in r₀: there is no threshold radius.

*Remark (s < 0).* By time reversal the branch s < 0 is singular in the past. Toward the future it has r → ∞, and (1.3) with Q = 0 gives (|s|ar²)˙ = −a/3, so ∫a dt ≤ 3|s|ar² at any starting time. Here r ≥ r₀ gives 6s² ≤ E_c + 2/r₀², so the solution is global to the future and ȧ/a is bounded; hence a → 0, and the argument of Theorem 4.3 applies unchanged. Neither time direction of a neutral vacuum solution is complete.

### 3.2 Matter

Let homogeneous matter that does not couple to φ have energy density ρ ≥ 0 with respect to the slices. Then K = K(φ) is unchanged and the constraint becomes 6s² = E + 2/r² − 2ρ (HAND, by varying N; the charge is the case ρ = Q²/r⁴).

**Theorem 3.2 (PROVED, conditional).** Suppose s(0) > 0 and that on [0, T] the solution exists with r > 0 and the matter satisfies r²ρ ≤ 1 − δ for some δ ∈ (0, 1].

(a) If E ≥ 0, |K| ≤ K_m and r₀ < √(3δ)/K_m, then r(t) ≤ r₀ − (√(δ/3) − r₀K_m/3) t on [0, T]. So T < T₀ := r₀/(√(δ/3) − r₀K_m/3).

(b) If E ∈ 𝒲(E_c), then ṙ ≤ −δ/√(6E_c r² + 12) on [0, T], with no condition on r₀. So T < r₀√(6E_c r₀² + 12)/δ.

(c) If the matter is a comoving perfect fluid with |p| ≤ ρ, the hypothesis r²ρ ≤ 1 − δ holds automatically on [0, T₀] in case (a) whenever r₀² ρ₀ e^{2K_m T₀} < 1 − δ.

*Proof.* 6s² = E + 2(1 − r²ρ)/r² ≥ E + 2δ/r² > 0, so s stays positive. (a) s ≥ √(δ/3)/r, so ṙ = rK/3 − rs ≤ r₀K_m/3 − √(δ/3) < 0 while r ≤ r₀, which persists. (b) As in Theorem 3.1, ṙ/r ≤ √(E/6) − √((E + 2δ/r²)/6) ≤ −(δ/(3r²))/(2√((E_c + 2/r²)/6)). (c) ρ̇ = −K(ρ + p) gives ρ ≤ ρ₀e^{2K_m t}, and r ≤ r₀, so r²ρ ≤ r₀²ρ₀e^{2K_m t} < 1 − δ up to T₀; a continuity argument closes the bootstrap. ∎

The theorem bounds how long a solution with r > 0 can satisfy the hypothesis. It does not assert how the solution ends, because the matter's own equations are not specified. Only the constraint and the definition of s enter, so anisotropic pressures do not matter. The reading is a criterion and not a no-go: by (b), for a wall in 𝒲 **a floor requires r²ρ to come arbitrarily close to 1 or exceed it**, that is an energy density growing at least like 1/r². Charge has r²ρ = Q²/r². A limit on the expansion rate bounds the growth rate of any density tied to the volume, which is the content of (c).

### 3.3 What happens when the hypotheses are weakened

**Proposition 3.3 (PROVED, CHECKED; static tubes).** Let Q = 0 and let E be any C² wall. The state r = r*, s = s*, φ = φ* is a rest point of the (r, s, φ) equations of (Σ) satisfying the constraint if and only if, with K* = K(φ*) ≠ 0,

    E(φ*) = −(4/3) K*² = −(3/4) E′(φ*)²,        r* = 1/|K*|,        s* = K*/3.

Then a = a₀e^{K* t}, and the metric is the Nariai product dS₂ × S² with both radii 1/|K*| (KNOWN solution).

*Proof.* ṙ = 0 gives s = K/3. ṡ = 0 gives K² = 1/r². The constraint gives E = (2/3)K² − 2K². Then φ̇ = K² + K²/3 − (4/3)K² = 0, so φ rests and K is constant. ∎

Hence E ≥ 0 cannot simply be dropped from Theorem 3.1: a bounded wall that satisfies E = −(3/4)E′² at a clock value with K* > 0 has a neutral state with s > 0 that never collapses. For E = (2/3)φ² − 2Λ this is general relativity with a cosmological constant and K*² = Λ. This is not a statement that E ≥ 0 is necessary. The constant wall E ≡ −c < 0 has K ≡ 0 and ṙ = −√((2 − cr²)/6) for s > 0, so it still collapses (HAND). Nothing is shown about the necessity of the left inequality of 𝒲 in Theorem 3.1. Whether the rest points attract nearby interior states is not examined here (OPEN).

**Remark 3.4 (HAND; what the sphere's curvature does).** Drop the 1/r² terms from (Σ), which is the flat-slice (Bianchi I) truncation. Then 6s² = E ≤ E_c for Q = 0, all rates are bounded, and no finite-time singularity exists for any bounded wall. In that truncation sV is constant and φ̇ = (3/2)E. For the sin² wall the clock takes infinite time to move from one zero of E to the next, so a truncated solution has exactly one bounce of the volume, at E = E_c. On the branch s > 0 the late state has K/3 − s = O(t⁻³), which is integrable, so r tends to a constant while a ∝ t. So the truncation sends a Schwarzschild-like Kasner state to a state that looks like the region just inside a smaller horizon, and stops there. In the full system the 1/r² term does two things the truncation cannot: it carries the clock across the zero, which starts the next stage, and it drives Theorem 3.1. This is relevant to section 7.3.

## 4. Charged interiors

Throughout, Q ≠ 0, E ∈ 𝒲(E_c), and solutions are global by Theorem 2.2. Write g(r) = 2(r² − Q²)/r⁴, so the constraint is 6s² = E + g.

### 4.1 One bounce, then an end at finite affine length

**Theorem 4.1 (PROVED; generalises #102 Theorem 8).** Every solution has exactly one time t_f with s(t_f) = 0; s > 0 before and s < 0 after, and r(t_f) ≤ |Q|. There is t₁ ≥ t_f such that for t ≥ t₁ the radius satisfies r ≥ |Q|, is non-decreasing, and r → ∞. Once r ≥ 2|Q|, at time t₃ say,

    ∫_{t₃}^{∞} a dt ≤ 6 |s| a r² (t₃) < ∞,        and a → 0.

Every causal geodesic with z-momentum p ≠ 0 therefore reaches t = ∞ within affine length (or proper time) ∫a dt/|p|. By time reversal the same holds as t → −∞.

*Proof.*

(i) *Each zero of s is a strict down-crossing.* At s = 0 the constraint gives E = −g ≥ 0, so r ≤ |Q|, and then ṡ = (r² − 2Q²)/(3r⁴) < 0. So there is at most one zero.

(ii) *s cannot stay positive.* Suppose s > 0 on [t₀, ∞). Where r > |Q| we have g > 0, so by (1.9)

    ṙ/r = K/3 − s ≤ √(E/6) − √((E + g)/6) = −(g/6)/(√(E/6) + √((E+g)/6)) ≤ −(g/6)/(2√((E_c+g)/6)) < 0.   (4.1)

Hence r ≤ max(r₀, |Q|), and r falls below any level above |Q| in finite time because the right side of (4.1) is bounded away from zero on compact subsets of r > |Q|. So from some t₁ on, r² ≤ (3/2)Q². Integrating ṙ/r = K/3 − s with r_min ≤ r and s > 0 gives ∫K dt ≥ 3 ln(r_min/r₀), so V = ar² ≥ V_low > 0. By (1.3), Y = s a r² obeys

    Ẏ = V (r² − 2Q²)/(3r⁴) ≤ −V_low (Q²/2)/(3·(9/4)Q⁴) = −(2/27) V_low/Q²      for t ≥ t₁,

so Y becomes negative, contradicting s > 0. With the time-reversed statement, s has exactly one zero.

(iii) *After t_f the radius leaves |Q| and never returns.* Let s < 0. If r < |Q| for all t > t_f, then (1.3) gives (|s|V)˙ = V(2Q² − r²)/(3r⁴) ≥ V/(3Q²) ≥ |s|V/(3Q² s_max) with s_max from Theorem 2.2, so |s|V grows exponentially. But r is confined to [r_min, |Q|], so ∫(K/3 + |s|) dt is bounded, ∫K dt is bounded above, V is bounded, and |s|V ≤ s_max V is bounded. Contradiction. So r(t₁) ≥ |Q| for some t₁ > t_f. Where r ≥ |Q| and s < 0, as in (4.1),

    ṙ/r = K/3 + |s| ≥ √((E + g)/6) − √(E/6) ≥ (g/6)/(2√((E_c+g)/6)) ≥ 0.                    (4.2)

The set {r ≥ |Q|} is forward invariant from t₁ on. Suppose h = r² − Q² is negative at some t₄ > t₁, and let t₂ = sup{t < t₄ : h(t) ≥ 0}, so h(t₂) = 0 and h < 0 on (t₂, t₄]. Since t₂ > t_f, s(t₂) ≠ 0 and the constraint gives E = 6s² > 0 at t₂. So just after t₂ the denominators in the difference of roots are bounded below and ḣ ≥ L h with some L > 0, on an interval where h < 0. Then h(t)e^{−Lt} is non-decreasing there and h ≥ 0, a contradiction. The radius cannot equal |Q| on all of [t₁, ∞), since that would force K = −3|s| and then ṡ = −3s² − 1/(3Q²), which drives s to −∞ in finite time against Theorem 2.2. (It can equal |Q| on a finite interval: where E = (2/3)(φ − c)² on a stretch, r ≡ |Q| with s = K/3 is an exact solution there, and r(t_f) = |Q| occurs whenever E(φ(t_f)) = 0.) Once r > |Q|, (4.2) is bounded below on bounded sets of r, so r → ∞.

(iv) *Affine length.* By (1.3), (|s| a r²)˙ = −(a/3)(1 − 2Q²/r²) ≤ −a/6 for r ≥ 2|Q|, and |s|ar² ≥ 0. Since |ȧ/a| is bounded and ∫a dt < ∞, a → 0. A causal geodesic with conserved p = a²ż, angular momentum ℓ and mass m ≥ 0 has ṫ² = m² + p²/a² + ℓ²/r² ≥ p²/a² in its affine parameter λ, so dλ ≤ a dt/|p|. ∎

What each step uses: (i) only E ≥ 0; (ii) and (iii) the left inequality of 𝒲 through (4.1) and (4.2), and the bounds of Theorem 2.2; (iv) identity (1.3), which holds for every wall, together with s < 0 and r ≥ 2|Q| from (iii) and the bounded rate of a from Theorem 2.2. No periodicity is used and the clock is not assumed to advance.

### 4.2 When can the clock stall?

Since φ̇ > 0, φ increases to a limit φ_∞ ≤ ∞. If φ_∞ is finite then E(φ_∞) = 0, because φ̇ ≥ E.

**Lemma 4.2 (PROVED; generalises the Lemma of #102).** Let Q ≠ 0, E ≥ 0, E ≤ E_c, K bounded. If φ(t) → φ_∞ < ∞ as t → ∞, then κ = (3/4)E″(φ_∞) ≤ 1/4.

*Proof.* Suppose κ > 1/4. Put x = φ_∞ − φ > 0, y = rx, ξ = y, σ = r|s|. Near φ_∞, K = κx(1 + o(1)) and E = (2κ/3)x²(1 + o(1)). Whatever the sign of s,

    r ẏ = r² x (K/3 − s) − 1 − 3σ² − r²E ≤ −1 + [ −(κ/3)(1 + o(1)) ξ² + ξσ − 3σ² ].

The quadratic form −αξ² + ξσ − 3σ² is non-positive when α ≥ 1/12 (CHECKED on a grid; discriminant 1 − 12α), so for κ > 1/4 and t large, ẏ ≤ −1/r. Then y is bounded, hence r√E and r|K| are bounded. The constraint gives r|s| ≤ r√(E/6) + r√(max(g,0)/6) ≤ r√(E/6) + 1/√3, because r²g ≤ 2. So |ṙ| ≤ r|K|/3 + r|s| is bounded. So r grows at most linearly, ∫dt/r = ∞, and y would become negative. ∎

For κ = 1, as for the sin², tanh², rational and mixed walls, the clock therefore passes every zero of E in finite time. For κ = 0 it need not (section 5). The range 0 < κ ≤ 1/4 is OPEN as a theorem. In an unshipped experiment run during the internal review of this note, walls E_c tanh²(φ/φ_s) with φ_s² = 3E_c/(2κ) stalled for κ = 0.05 to 0.24 and crossed for κ = 0.26 to 1, which suggests that 1/4 is the true threshold (COMPUTED, not reproducible from this directory).

### 4.3 The far end admits no C² continuation along the tube

**Theorem 4.3 (PROVED).** Let E ∈ 𝒲(E_c) and Q ≠ 0. Along every light ray with p ≠ 0 and ℓ = 0, sup |Ric(k,k)| = ∞ as t → ∞, and by time reversal also as t → −∞. Consequently no C² extension of the metric exists in which such a ray continues beyond its affine endpoint.

*Proof.* Suppose |Ric(k,k)| ≤ B p² for t ≥ t₃. By (1.7), φ̇ |1 + K′(φ)| ≤ (3/2) B a². Since a is bounded and ∫a dt < ∞, ∫a² dt < ∞, so

    ∫_{φ(t₃)}^{φ_∞} |1 + K′(φ)| dφ < ∞.                                              (4.3)

*Case φ_∞ = ∞.* Then φ + K(φ) has a finite limit as φ → ∞, so K is unbounded, against (1.9).

*Case φ_∞ < ∞.* Then E(φ_∞) = E′(φ_∞) = 0 and κ ≤ 1/4 by Lemma 4.2, so 1 + K′(φ) → 1 − κ ≥ 3/4 and eventually φ̇ ≤ 3B a². As φ̇ = 1/r² + 3s² + E, this gives s² ≤ Ba² and E ≤ 3Ba², hence |K| ≤ √(3E/2) ≤ 3√(B/2) a. Then d ln r/dt = K/3 + |s| ≤ C a for a constant C, and ∫a dt < ∞ makes r bounded, against r → ∞.

A C² extension through which the ray continued would have Ric(k,k) continuous, hence bounded, on a compact affine interval. ∎

For the sin² wall 1 + K′ = 2 sin²(wφ), and the statement reduces to step 6 of #102 Theorem 8, where it follows from the phases. The argument above replaces the phases by (4.3) and the stall analysis, which is why it covers walls that are not periodic and walls whose clock stops.

*What this does not say.* The quantity shown to be unbounded is Ric(k,k) for the affinely parametrised tangent of rays with ℓ = 0. No curvature scalar is shown to diverge for Q ≠ 0, and rays with ℓ ≠ 0 or timelike paths are covered by the length bound of Theorem 4.1 but not by this curvature statement. In the zero wall every curvature component in the frame of the slices tends to zero and the growth of Ric(k,k) comes entirely from the factor p²/a² (section 5).

### 4.4 The budget identity

**Proposition 4.4 (PROVED, CHECKED).** For every C² wall and every solution,

    ∫_{t₁}^{t₂} (a²/p²) Ric(k,k) dt = −(2/3) [ φ + K(φ) ]_{t₁}^{t₂}.

*Proof.* Integrate (1.7): φ̇(1 + K′(φ)) is the derivative of φ + K(φ). ∎

In general relativity φ + K ≡ 0. For a bounded wall the bracket is φ up to at most 2K_m, so the weighted violation of null convergence along the tube is fixed by the clock advance alone. Where K′ ≥ −1, Ric(k,k) ≤ 0 by (1.7). That holds everywhere for the four non-trivial walls of section 1.2: 1 + K′ equals 2 sin²(wφ) for sin², 1 − sech⁴ + 2 tanh² sech² for tanh² in the variable φ/φ_s, 1 − (1 − 3u)/(1 + u)³ for the rational wall (HAND), and (8/7)(u + u²) for the mixed wall (CHECKED). By Lemma 1.1 it is sufficient for membership in 𝒲 when 0 ≤ E ≤ E_c, but it is not necessary.

*Remark 4.5.* For r ≥ 2|Q| the constraint gives s² ≥ (r² − Q²)/(3r⁴) ≥ 1/(4r²) (CHECKED), so the shear stays at least of order 1/r all the way out.

## 5. An exactly solvable member: the zero wall

E ≡ 0 belongs to 𝒲(E_c) for every E_c. Then K ≡ 0, the volume V = ar² is constant, and φ acts as a multiplier that holds the slices maximal.

**Charged (PROVED, CHECKED at 328 rational points).** With τ = t − t_f,

    r² = Q² + τ²/3,      a = V/r²,      s = −τ/(3r²),      φ̇ = (2r² − Q²)/r⁴.

- The floor is r_min = |Q|, the E_c → 0 limit of Theorem 2.2, attained at the single shear zero τ = 0.
- Affine length along the tube: ∫_{−∞}^{∞} a dτ = √3 πV/|Q|, finite in both directions.
- Total clock advance: ∫φ̇ dτ = 3√3 π/(2|Q|), finite. The antiderivative is (√3/|Q|)(3θ/2 − sin(2θ)/4) with tan θ = τ/(√3|Q|). **The clock stalls.**
- Ric(k,k) = −(2p²/(3V²))(2r² − Q²) → −∞ as τ → ±∞. With D = 3Q² + τ², the sectional curvatures in the frame of the slices are ä/a = 6(τ² − Q²)/D², r̈/r = 3Q²/D², H_aH_r = −2τ²/D² and (1 + ṙ²)/r² = (9Q² + 4τ²)/D² (CHECKED). All are bounded by 2/Q² and decay like 1/τ². So the end is not visible in the curvature measured by observers at rest in the slices; the divergence along the rays is the blueshift factor p²/a².

This is the finite checked example for Theorems 2.2, 4.1 and 4.3 and for the κ = 0 exception in Lemma 4.2. The sphere radius has the same functional form r² = b² + (const·τ)² as a black bounce, but there is no horizon on either side (section 7).

**Neutral (PROVED, CHECKED).** r = r₀ − t/√3, a = V/r², 6s² = 2/r², G^t_t = 0, Kretschmann ≥ 64/(9r⁴). The lifetime √3 r₀ obeys the bound of Theorem 3.1.

## 6. Ledger: which hypothesis carries which conclusion

| Conclusion | #102 statement (sin² wall) | Needed here | Fails without it |
|---|---|---|---|
| Floor r ≥ r_min, bounded shear, a > 0 at finite t | Theorem 2 | E ≤ E_c, K bounded | General relativity: E unbounded, inner horizon at finite t (KNOWN) |
| Neutral vacuum interior ends at r = 0 | Theorem 3, for r < √(8/E_c) | E ∈ 𝒲; from every s > 0 state | E < 0 somewhere: static tube, Proposition 3.3 |
| Matter cannot hold the sphere open | remark after Theorem 3 (floor only) | E ≥ 0, K bounded, r²ρ ≤ 1 − δ | r²ρ ≥ 1: charge |
| Exactly one shear zero, r → ∞, ∫a dt < ∞ | Theorem 8 steps 1–5, via phases | E ∈ 𝒲 | OPEN outside 𝒲; one run below |
| Clock passes each zero of E | Lemma | κ > 1/4 at that zero | κ = 0: zero wall |
| Ric(k,k) unbounded along the tube | Theorem 8 step 6, via half phases | E ∈ 𝒲 | OPEN outside 𝒲 |
| Completeness with steady radiation | Theorem 9 | not treated | OPEN for general walls |

The particular relation K² = (3/2)E(1 − E/E_c) that defines the sin² wall is not needed for any row treated here. Solving (3/8)E′² = E(1 − E/E_c) gives sin² or a constant (HAND), so that relation singles out one member; the conclusions do not.

**Outside the class (COMPUTED, not a theorem).** The "super" wall E_c sin²(2wφ) violates (3/8)E′² ≤ E. In three runs it still shows one shear zero and a converging ∫a dt, but r is no longer monotone after it leaves |Q|, so the proofs of (ii) and (iii) do not transfer.

**COMPUTED illustration** (`explore_walls.py`, M = 1, start on the K = 0 slice of Reissner–Nordström; t₃ is where r = 2|Q|; "bound" is ∫₀^{t₃}a dt + 6|s|ar²(t₃)):

| Wall | Q | E_c | min r | floor | shear zeros | ∫a dt at stop | bound | log₁₀ max Ric(k,k)/p² |
|---|---|---|---|---|---|---|---|---|
| sin² | 0.9 | 30 | 0.617626 | 0.448803 | 1 | 2.59704 | 4.27833 | 9.4 |
| sin² | 0.2 | 300 | 0.143792 | 0.11547 | 1 | 13.4752 | 18.8064 | 11.2 |
| sin² | 0.5 | 3 | 0.484416 | 0.440128 | 1 | 12.0488 | 14.8873 | 7.6 |
| tanh² | 0.9 | 30 | 0.635265 | 0.448803 | 1 | 1.78487 | 4.35866 | 72.7 |
| tanh² | 0.2 | 300 | 0.115671 | 0.11547 | 1 | 5.10693 | 13.5485 | 73.6 |
| tanh² | 0.5 | 3 | 0.440225 | 0.440128 | 1 | 8.7583 | 13.774 | 70.1 |
| rational | 0.9 | 30 | 0.647782 | 0.448803 | 1 | 1.82273 | 4.42628 | 73.2 |
| rational | 0.2 | 300 | 0.11812 | 0.11547 | 1 | 5.2911 | 13.6847 | 75.2 |
| rational | 0.5 | 3 | 0.443062 | 0.440128 | 1 | 9.05896 | 14.1157 | 70.0 |
| mixed | 0.9 | 30 | 0.611179 | 0.448803 | 1 | 2.59052 | 4.25937 | 8.9 |
| mixed | 0.2 | 300 | 0.151144 | 0.11547 | 1 | 13.6392 | 19.1314 | 10.2 |
| mixed | 0.5 | 3 | 0.471641 | 0.440128 | 1 | 12.0126 | 14.89 | 6.2 |
| zero | 0.9 | – | 0.900002 | 0.9 | 1 | 5.61822 (exact 5.61822; total 5.66831) | 6.53509 | 3.2 |
| zero | 0.2 | – | 0.200001 | 0.2 | 1 | 57.4543 (exact 57.4543; total 57.5399) | 64.0931 | 2.7 |
| zero | 0.5 | – | 0.5 | 0.5 | 1 | 19.1044 (exact 19.1044; total 19.1813) | 21.5444 | 2.8 |
| super (outside 𝒲) | 0.9 | 30 | 0.451599 | 0.448803 | 1 | 2.55303 | 4.26561 | 7.0 |
| super (outside 𝒲) | 0.2 | 300 | 0.120023 | 0.11547 | 1 | 11.3852 | 16.6995 | 8.2 |
| super (outside 𝒲) | 0.5 | 3 | 0.450152 | 0.440128 | 1 | 11.6867 | 14.5662 | 6.0 |

Runs stop at t = 80 or at ln r = 40. The first sin² row reproduces the 0.618 and 0.449 of #102's table. The budget identity of Proposition 4.4 holds in every run to relative error below 10⁻¹⁰. The Ricci column is the largest value seen before the stop and only shows growth; it is not a limit.

Neutral, M = 1, from r = 3M/2 (COMPUTED): time to r = 10⁻³ is 2.14541 and 1.75688 (sin², E_c = 3 and 30), 2.08622 and 1.69137 (tanh²), 2.11792 and 1.71954 (rational), 2.15118 and 1.76465 (mixed), 2.59634 (zero; exact √3(1.5 − 10⁻³) = 2.59634). The bounds of Theorem 3.1 are 10.8685 and 30.6309. In every run r is strictly decreasing, ln V stays within [−1.37, 0], and ln a at the stop is between 12.4 and 13.9.

## 7. Comparison with established regular black-hole models

Literature statements in this section are quoted from memory or from search summaries, as marked in section 8. None was re-read in the primary source by the authoring session. For section 7.2 and 7.3 a primary-source check of arXiv:1612.05861v1 was supplied by the requester and is recorded in [a review comment on #102](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8269054847); statements resting on it are marked REPORTED.

### 7.1 Where the interiors differ

| Model (KNOWN, as cited) | Sphere radius in the interior | How the interior ends | Trace K on the slicing by r or by the model's clock |
|---|---|---|---|
| Reissner–Nordström | decreases to r₋ | regular inner Killing horizon at finite proper time | unbounded at both horizons |
| Bardeen, Hayward and similar de Sitter cores | decreases to an inner horizon, then a static core with a regular centre | regular inner Killing horizon at finite proper time | unbounded at the horizons |
| Black bounce (Simpson and Visser) | minimum b > 0 on a spacelike surface, then grows | regular horizon into a second exterior, at finite proper time | unbounded at the horizons |
| Polymer models (Ashtekar, Olmedo and Singh) | minimum on a transition surface, then grows | white-hole type horizon at finite proper time | both expansion rates bounded near the transition surface; the horizon is still reached |
| Clock wall, Q ≠ 0, E ∈ 𝒲 (this note) | minimum ≥ r_min, then grows without bound | a → 0 only as t → ∞, at finite affine length, Ric(k,k) unbounded along the tube's light rays | bounded by construction |
| Clock wall, Q = 0, E ∈ 𝒲 (this note) | decreases to 0 | curvature singularity at finite proper time | bounded by construction |

The structural point is Proposition 2.1. Every established model in the table continues through a regular Killing horizon of ∂_z at finite proper time. On a homogeneous slicing that requires unbounded K. A principle that bounds K on the slicing on which the interior is homogeneous therefore cannot reproduce any of these continuations within that slicing; its only way to reach a = 0 is asymptotically, and Theorem 4.3 shows that for the class 𝒲 the asymptotic end is not a regular horizon. This agrees with #102's MATTER_CLOCK Theorem 4, where a white-hole continuation is obtained only by letting the clock rest, which leaves the homogeneous running branch studied here.

Two qualifications. First, this is a statement about the clock's own slicing. The same spacetime region may have other slicings with unbounded trace, and the theorems say nothing about them. Second, the comparison is between reduced models. It does not rank them physically.

Other differences that can be stated exactly:

- **Which rate is limited.** Polymer models bound both H_a and H_r. The limiting-expansion principle bounds only the trace K = H_a + 2H_r. The shear s is bounded only through the constraint, and only when a 1/r⁴ source is present (Theorem 2.2). That is the mechanism behind Theorem 3.1: with Q = 0 nothing bounds s, and 6s² ≥ 2/r².
- **What violates null convergence.** A trapped sphere cannot re-expand along a ray with Ric(k,k) ≥ 0 (KNOWN, Penrose; Raychaudhuri). Here the violation is supplied by the clock fluid through (1.6), with a fixed budget (Proposition 4.4). In static regular models it is supplied by an anisotropic effective stress with a de Sitter-like core. The clock fluid is isotropic by (1.5).
- **Mass inflation.** Static regular models with an inner horizon of non-zero surface gravity inherit the inner-horizon instability (KNOWN, Carballo-Rubio and co-authors). The clock interior has no inner horizon, so that mechanism has no object to act on. What it has in its place is the far end of Theorems 4.1 and 4.3. Neither is evidence of regularity.
- **Completeness classes.** Carballo-Rubio, Di Filippo, Liberati and Visser classify geodesically complete spherical geometries into a short list that includes bounces of the radius (KNOWN, from memory). The charged clock interior has such a bounce but is not in the list, because it is not complete.

### 7.2 Limiting curvature in mimetic gravity: a dictionary

Eliminating φ from the action gives N√h[R₃ + σ² + P(K)] with P(K) = ext_φ[(4/3)Kφ + E(φ)]. Writing P = −(2/3)K² + 2f, the sin² wall gives on its principal branch (HAND by Legendre transform; the coefficient identities are CHECKED)

    f(K) = K²/3 + (E_c/4) [ 1 − √(1 − K²/K_c²) − (K/K_c) arcsin(K/K_c) ],     K_c² = 3E_c/8,
    f(K) = −(2/(27E_c)) K⁴ + O(K⁶).

Chamseddine and Mukhanov add a function f(χ), χ = □φ, to the mimetic action and choose (REPORTED: their eq. (8))

    f(χ) = χ_m² [ 1 + χ²/(3χ_m²) − √(2/3)(χ/χ_m) arcsin(√(2/3) χ/χ_m) − √(1 − 2χ²/(3χ_m²)) ].

With χ = K and E_c = 4χ_m² the two expressions coincide term by term (HAND; the same identification is REPORTED by the source check). So on the principal branch |K| < K_c, the homogeneous sector of that model with vanishing mimetic dust is (Σ) with the sin² wall (HAND reduction). In the clock form the several branches of f are one smooth function of φ, and the solution passes K = ±K_c without any choice being made.

**One identification remains unchecked.** f is multivalued beyond |χ| = √(3/2) χ_m. The statements below bear on the published model only if its continuation of f across that branch point is the one that the single-valued clock form produces. That has not been compared.

### 7.3 The nested interior: what is derived where

Search summaries of Chamseddine and Mukhanov's abstract report a non-singular, geodesically complete neutral black hole whose interior passes through nested Schwarzschild-like regions of radius ∝ r_g^{1/3}, r_g^{1/9}, and so on. The source check distinguishes three layers (REPORTED; equation numbers of arXiv:1612.05861v1):

| Layer in the paper | REPORTED content | Counterpart here |
|---|---|---|
| Exact interior equations, eqs. (47)–(50) | retain the sphere's curvature, P = 2/b², that is −1/b² in ε | (Σ) with Q = 0, which keeps every 1/r² term |
| Approximate equations, eqs. (60)–(63) | drop the curvature contribution under a stated asymptotic condition; the nested recursion is derived from these | the flat-slice truncation of Remark 3.4 |
| After eq. (78) | the nested approximation is said to break down near the minimal scale; the regular final state is asserted, not derived from the exact spherical system | Theorem 3.1, which concerns the exact system |

With that distinction the comparison is as follows.

- **The recursion agrees where it is derived.** (Σ) reproduces the nesting for large masses (COMPUTED). For the sin² wall with E_c = 1, successive masses, read off as 2r/3 at whole phases wφ = nπ, are 10⁴ → 9.79463 → 0.976196 → 0.398142 and 10² → 2.12235 → 0.558951 → 0.297522. The ratios to the law M′ = (3M/(32E_c))^{1/3}, which is the time reverse of #102's M → (32/3)E_cM³, are 1.0008, 1.0043, 0.88349 and 1.0065, 0.95744, 0.79507. The law holds while M²E_c ≫ 1 and fails as the masses approach its fixed point M* = √(3/(32E_c)), which is the regime where the paper itself is REPORTED to say the approximation fails. Remark 3.4 gives the mechanism for one stage: without the 1/r² terms the bounce lands on a state with r constant and a ∝ t, which looks like the region just inside a smaller horizon. The truncation has only that one bounce; the passage to the next stage needs the 1/r² term.
- **The exact system behaves differently at the end.** In the same runs r is strictly decreasing throughout, and Theorem 3.1 proves that for the exact system r reaches zero in finite proper time with divergent curvature. The truncation cannot see this, because the term that drives it, 6s² ≥ 2/r², is the one dropped.

**Status.** There is no conflict between this note and anything REPORTED as derived in the paper: the recursion is an approximation, it is reproduced in its regime, and its breakdown is acknowledged there. Theorem 3.1 does not support the asserted regular, complete final state for the exact neutral system. Whether it contradicts that assertion for the published model depends on the unchecked branch identification of 7.2. **Until that continuation is compared, no conflict with the published conclusion is asserted.** #102 had noted that its neutral case ends singular while the paper reports a regular end, and left the equations uncompared; this section narrows that to one remaining check.

Related work, as summarised by search: Ben Achour, Lamy, Liu and Noui give a Hamiltonian treatment of the same mechanism and relate it to, and distinguish it from, polymer models; Yoshida and Brandenberger report that limiting curvature invariants does not remove singularities in spherical symmetry in general; Chamseddine, Mukhanov and Russ study remnants. Quintin and Yoshida, and Sakakihara and co-authors, limit the expansion rate with a non-propagating field in cosmology (listed in #102).

## 8. Evidence, verification and limits

### Files

| File | Role |
|---|---|
| `REPORT.md` | this note |
| `verify_limiting_expansion_exact.py` | exact rational replay: 10 wall-independent identities, 8 closed-form groups (10,918 checks), 12 planted-error controls |
| `run_r4.py`, `R4.txt` | three interpreter profiles, byte-identical output, receipt |
| `explore_walls.py`, `computed.json` | double-precision runs behind every COMPUTED number |
| `SHA256SUMS` | manifest |

### Coverage

| Statement | Status |
|---|---|
| Identities (1.2)–(1.8), budget identity | CHECKED for arbitrary wall (symbolic jets over ℚ) |
| Mixed Einstein tensor of the metric | KNOWN; recomputed once from the metric with a computer-algebra system outside the repository, not part of the receipt |
| Proposition 2.1, Theorems 2.2, 3.1, 3.2, 4.1, 4.3, Lemma 4.2, Propositions 3.3, 4.4 | PROVED in this note by hand; the algebraic steps marked CHECKED are replayed; the analytic steps (limits, Grönwall, continuation) are not machine-checked |
| Zero-wall solutions, Nariai and static tubes, class membership, Legendre coefficients | CHECKED on rational grids |
| Tables of section 6, nesting in 7.3 | COMPUTED |
| Dictionary of 7.2 | HAND on the principal branch; f(χ) REPORTED from the source; branch continuation unchecked |

### Sources

Repository sources, read in full at the pinned commits: [CLOCK_WALL.md and MATTER_CLOCK.md of #102](https://github.com/Foundation-0/continuum/tree/f96a4a56d16ceaeb350e9a1917d6b0fda956b0d4/studies/entropic-madelung-equilibrium); [peer audit of the clock wall in #103](https://github.com/Foundation-0/continuum/blob/e6cd37f222a5e76ec94f6da9abfe26893ffc579e/studies/entropic-madelung-equilibrium/analysis/peer_audit_clockwall/REPORT.md) §3; pull-request texts of [#101](https://github.com/Foundation-0/continuum/pull/101), [#103](https://github.com/Foundation-0/continuum/pull/103), [#104](https://github.com/Foundation-0/continuum/pull/104); the merged study `studies/equilibrium-resolution-obstructions` ([#106](https://github.com/Foundation-0/continuum/pull/106)). Other files of those branches were read in part.

External literature. arxiv.org and link.springer.com were not reachable from the session that wrote this note. Nothing below was read in the primary source by that session. The entries marked REPORTED rest on the requester's direct check of the PDF, recorded in the review comment linked in section 7.

| Reference | Used for | How obtained |
|---|---|---|
| Chamseddine, Mukhanov, "Nonsingular black hole", Eur. Phys. J. C 77 (2017) 183, arXiv:1612.05861 | 7.2, 7.3 | abstract via search summary; eq. (8), eqs. (47)–(50), (60)–(63) and the text after (78) REPORTED, not re-read here |
| Ben Achour, Lamy, Liu, Noui, arXiv:1712.03876 | 7.3 | search summary |
| Yoshida, Brandenberger, arXiv:1801.05070 | 7.3 | search summary |
| Chamseddine, Mukhanov, Russ, arXiv:1908.03498 | 7.3 | search summary |
| Quintin, Yoshida, arXiv:1911.06040; Sakakihara et al., arXiv:2005.10844 | 7.3 | as listed in #102 |
| Bardeen (1968); Hayward, Phys. Rev. Lett. 96 (2006) 031103, arXiv:gr-qc/0506126 | 7.1 | memory |
| Simpson, Visser, JCAP 02 (2019) 042, arXiv:1812.07114 | 7.1, 5 | memory |
| Ashtekar, Olmedo, Singh, Phys. Rev. Lett. 121 (2018) 241301, arXiv:1806.00648 | 7.1 | memory |
| Carballo-Rubio, Di Filippo, Liberati, Pacilio, Visser, arXiv:1805.02675; Carballo-Rubio, Di Filippo, Liberati, Visser, arXiv:1911.11200 | 7.1 | memory |
| Penrose, Phys. Rev. Lett. 14 (1965) 57; Nariai (1950, 1951); Kantowski, Sachs (1966) | 2, 3.3, 7.1 | memory |
| De Felice, Doll, Mukohyama, arXiv:2004.12549 | model family, via #102 | as listed in #102 |

Identifiers quoted from memory may be wrong in detail and should be checked before reuse.

### Limits

- One reduced system. Homogeneous interior, spherical symmetry, no streams, no rotation, no perturbations. The action and its reduction are taken from #102 and were not re-derived beyond the identities of section 1.2.
- The theorems concern the clock's slicing and the metric it defines. They do not address how the interior is attached to an exterior.
- The class 𝒲 is sufficient for sections 3 and 4. It is not shown to be necessary. Proposition 3.3 shows only that E ≥ 0 cannot be dropped without replacement.
- "Singular" is used only for the neutral end, where a curvature scalar diverges at finite proper time. For the charged end the statement is finite affine length together with unbounded Ric(k,k) along ℓ = 0 light rays.
- Proofs are by hand, written in one session by one author. A separate automated referee pass in the same session re-derived sections 1 to 5, found one factual error in a sentence about the mixed wall and several imprecise statements, all corrected here, and ran unshipped experiments on five further walls of the class (non-even, with flat stretches, with a general-relativity stretch) that agreed with Theorems 3.1 and 4.1. That is not a human review and not a formal proof. The exact replay covers algebra only.
- The numerics use one integrator on one machine and are illustrations. They integrate s freely and monitor the constraint, which is adequate for the run lengths used; by (1.2) a constraint error decays more slowly than the terms it is compared with in long expanding runs, so much longer runs should eliminate s through the constraint.
- No statement about novelty, and none about physical black holes.

### Open

1. Do Theorems 4.1 and 4.3 hold for bounded walls with E ≥ 0 that violate (3/8)E′² ≤ E? The monotonicity of r fails there (COMPUTED), so a different argument is needed.
2. Can the clock stall at a zero with 0 < κ ≤ 1/4? Numerical evidence says yes for κ < 1/4.
3. Does steady radiation (μ > 0) restore completeness for every wall in 𝒲, as #102 Theorem 9 shows for sin²?
4. Are the static tubes of Proposition 3.3 attractors for interior data when the wall dips below zero?
5. Does the published continuation of f(χ) beyond its branch point coincide with the smooth clock form? If so, Theorem 3.1 applies to the exact neutral system of that model.
