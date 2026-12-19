# H4 / 600-cell isotropy audit

The 600-cell's 120 icosians in Z[φ]⁴ form a spherical 11-design. Its
projected 3D hop stencil cancels the degree-6, -8 and -10 anisotropies
exactly (B₆ = B₈ = B₁₀ = 0). The same icosahedral arithmetic is then read
against a finite seam-net screen and a gauge-group question. Those two
readings are interpretation, stated in sections 2 and 3.

What each part checks, stated plainly:

- `verify.py` does the geometric work in exact Q(√5) arithmetic: the
  design, the stencil moments, the screen counts and the holonomy. It
  passes 85 checks standalone. Six further checks need carrier records
  from an external repository, run only with `--oph-repo`, and are
  reported as skipped in a standalone run.
- `H4IsotropyCert.lean` (pure-`Init` Lean 4.36.0) certifies only the
  arithmetic of the stated coefficients and counts: that the quoted
  beta values cancel at the quoted weights, the cut-count witness, the
  record count 775,200, the deficit identities, and the dimension list
  arithmetic. It does not formalise the icosians, the design, the
  stationarity law or the holonomy. Of its 27 theorems, 18 are
  `by decide` on small integer literals, 6 are `by rfl`, and 3 are
  tactic proofs. No `sorry`, no
  `native_decide`, and CI requires every theorem to report only axioms
  from `[propext, Classical.choice, Quot.sound]`.

## 1. Spherical design and stencil isotropy

The 120 icosians (unit quaternions with coordinates in Z[φ], |q|² = 4 after clearing) are
closed under multiplication and form the binary icosahedral group 2.A₅. Their inner-product
distribution from any vertex — 1, 12, 20, 12, 30, 12, 20, 12, 1 — satisfies the Sidelnikov
equalities through degree 10 and fails at degree 12: a spherical 11-design, not a 12-design.

Projected to 3D, the hop vectors fall into shells of 12 ports, 30 seams and 20 faces. Each
orbit individually is only a 5-design; the degree-6 remainder is a single harmonic I₆ taking
the exact values β_port = 64/175, β_seam = −2/7, β_face = −64/189. Weighted mixes cancel it. The weights are per point: each point in an
orbit carries the stated weight, so the orbit totals differ by the
orbit sizes (12, 30, 20). Read as per-orbit totals, none of the three
mixes cancels:

| mix | weights | cancels | design strength |
|-----|---------|---------|-----------------|
| port:seam | 25 : 32 | B₆ | weighted 9-design |
| port:face (McLaren) | 25 : 27 | B₆ | degree-9 rule |
| all three orbits | 625 : 512 : 243 | B₆ and B₁₀ together | weighted 11-design |

The lower coefficients C₄ = −1/20 and B₀ = 1/840 are orbit-independent (any 3D 4-design
resp. 6-design), so every mix preserves them. The full 600-cell stencil is SO(4)-isotropic
through k¹⁰; the projected 3D stencil kills B₆, B₈ and B₁₀ simultaneously.

## 2. Finite Jacobson stationarity on the OPH screen (interpretation)

OPH is observer-patch holography. This section reads the seam-net counts
in that frame. The counts themselves are checked in `verify.py`; the
stationarity reading is interpretation, and the Lean file checks only
the cut-count arithmetic behind it.

On the product (opening) ensemble of the level-0 seam-net screen — 20 icosahedral homes, 30
seams, 12 pentagonal corners — the exact first variation of S + K along a fixed-volume
tangent is

> d(S+K)[e_i − e_j] = (C_i − C_j) · ln 5

where C counts the nonsingle loads inside the region. Since ln 5 ≠ 0, stationarity at fixed
volume holds exactly when the cut counts agree: d⟨C⟩ = 0. The microcanonical ensemble at
global load counts (3, 14, 3) on the 20 homes is stationary exactly, with
Z = 20!/(3!·14!·3!) = 775,200 joint records.

The fixed-volume non-stationarity witness is explicit: on the contact ball B₁(home 0), the
configurations (0,1,1,1) and (1,1,1,1) differ by one cut, giving

> d(S+K)[e_0111 − e_1111] = ln 5 ≠ 0

The openness term K is cut-blind: it depends only on region volume, not on where the cut
falls, so the entire variation lives in S. The discrete area deficit on the seam net is
linear in the radius (A_flat − A_cone = r per enclosed π/3 defect), not cubic as smooth
curvature would give. The geometric checks behind the deficit
(1D.15 to 1D.17 in `verify.py`: corner-disc geometry, A² = (6 − n5)V,
and the linear-in-radius deficit) run only with `--oph-repo`. A
standalone run does not check them at all; it reports them as skipped.
The Lean file checks only the arithmetic identities (5r)² = 5(5r²) and
6r − 5r = r.

## 3. Global gauge-group holonomy

The seam net carries a flat 2.A₅ cocycle. The question is which global form
G_Γ = (SU(3) × SU(2) × U(1)) / Γ, for Γ ≤ Z₆, this holonomy can single out. The Brauer
commutator κ = (1, −1₂, 1) — the lift of two commuting involutions of A₅ that anticommute on
the double cover — lies in no subgroup Γ ≤ Z₆. It is therefore nontrivial in all four
quotients (Γ of order 1, 2, 3, 6), which means 2.A₅ embeds in every G_Γ and A₅ lifts to none.
Seam-net holonomy alone does not select Z₆; the four candidate global forms remain
indistinguishable by this observable.

## Reproducibility

```bash
lake build
lake env lean VerifyAxioms.lean                 # #print axioms for every theorem
lake env leanchecker --fresh H4IsotropyCert    # independent kernel re-check
python3 -I -B verify.py                         # 85/85 exact-arithmetic checks, 6 skipped
python3 -I -B verify.py --cert /tmp/cert.json   # then: cmp /tmp/cert.json CERT.json
sha256sum -c SHA256SUMS
```

`verify.py` runs identically under `-I -B`, `-I -O -B` and `-I -B -W error` (matching
SHA-256 across all three). Six upstream-carrier checks are skipped without `--oph-repo`.
`CERT.json` is the standalone certificate, so the replay can be compared
byte for byte. CI runs the build, the axiom audit, `leanchecker --fresh`
and the three interpreter modes on every change to this directory.

`packages/lattice-isotropy-upgrade` in this repository formalises the
same 120 icosians in pure-Init Lean (design degrees 1 to 4). It is the
natural base if the B₆ moments are ever formalised from orbit
coordinates.

Licence: MIT for code, CC BY 4.0 for prose.
