# Limiting expansion: wall independence and an obstruction

A consistency study of the "limiting-expansion" (clock wall) form of the matter and geometry equilibrium idea discussed in #101 to #104. The interior theorems of #102 are proved there for one wall function, E = E_c sin²(wφ). This study asks what those conclusions actually need, proves them for a class of walls, and records what no wall in the class can do.

Scope: one reduced system of ordinary differential equations for a homogeneous, spherically symmetric interior. Classical mathematics only. No claim about physical black holes, singularity resolution or censorship, and no claim of novelty.

## What is here

**A hypothesis class.** 𝒲(E_c): walls with (3/8)E′² ≤ E ≤ E_c. The left inequality is equivalent to non-positive energy density of the effective clock fluid. The sin² wall of #102, a tanh² wall, a rational wall, a mixed trigonometric wall proposed in review and the zero wall are members.

**Conditional theorems, proved without periodicity.**

- Charged interiors have a floor r ≥ r_min and reach no Killing horizon at finite proper time of the slicing. This needs only E ≤ E_c and bounded K.
- Every neutral vacuum interior in the class ends at r = 0 in finite proper time, from every state with s > 0, with an explicit rate and lifetime bound. With comoving matter, a floor needs r²ρ to come arbitrarily close to 1 or exceed it.
- Every charged stream-free interior in the class has exactly one shear zero, then r → ∞ and ∫a dt < ∞ in both time directions: geodesics moving along the tube end at finite affine length.
- Along light rays moving purely along the tube, Ric(k,k) is unbounded for every wall in the class, including walls whose clock stalls. No curvature scalar is shown to diverge in the charged case.

**Sharpness and examples.**

- A wall admits a static neutral Nariai-type interior exactly where E = −(3/4)E′² < 0, so E ≥ 0 cannot simply be dropped. It is not shown to be necessary.
- The zero wall is solved in closed form: r² = Q² + τ²/3, finite affine length √3 πV/|Q|, finite clock advance 3√3 π/(2|Q|), Ric(k,k) → −∞ with bounded sectional curvatures.
- A budget identity ∫(a²/p²)Ric(k,k) dt = −(2/3)[φ + K(φ)] for any wall.

**A comparison with established regular black-hole models.** Models with a regular inner or white-hole horizon need unbounded trace K on a homogeneous slicing, which a limit on K excludes. The sin² wall is the Legendre-dual form of the f(χ) of Chamseddine and Mukhanov on its principal branch. Their nested-interior recursion, derived with the sphere's curvature dropped, is reproduced in that regime; the exact system ends singular. No conflict with their published conclusion is asserted, since the branch continuation of f has not been compared. External papers could not be read in the primary source from the authoring session; every such citation is marked, and statements relayed from a reviewer's source check are labelled REPORTED.

Full statements, proofs, the assumption ledger, limits and open questions are in [REPORT.md](REPORT.md).

## Verification

`verify_limiting_expansion_exact.py` uses the standard library only and exact rational arithmetic. It checks 10 identities that hold for an arbitrary wall (E, E′, E″ are free symbols and the time derivative is a derivation), 8 closed-form groups with 10,918 checks, and 12 planted errors that must each break a named identity.

    python3 run_r4.py            # three interpreter profiles, writes R4.txt
    python3 run_r4.py --check    # compare against R4.txt
    sha256sum -c SHA256SUMS

`explore_walls.py` produces the double-precision illustrations in `computed.json` (five walls of the class and one outside it, charged and neutral runs, the nested-mass check). These are COMPUTED evidence and not part of any proof.

    python3 -I -B explore_walls.py --check

The comparison uses a relative tolerance of 2·10⁻⁴ because the last digits of a floating-point integration can depend on the platform.

The analytic steps of the proofs are by hand. An automated referee pass was run and its corrections applied. There is no formal proof and no independent human review.

## Context

Responds to the clock-wall interior results of #102 (CLOCK_WALL.md Theorems 2, 3, 8 and the Lemma), the any-wall shear identity and the null-incompleteness audit of #103, and the prior-work note in #102 that left the comparison with mimetic limiting curvature open. It does not overlap the merged study `studies/equilibrium-resolution-obstructions` (#106), which treats area bounds, entropy budgets and Fourier equilibria.
