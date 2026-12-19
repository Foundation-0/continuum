# Boundary leakage on paths and triangle grids

A boundary edge joins two different labels. On a path with different endpoint
labels, the number of such edges is odd. On a triangular grid with Sperner
boundary labels, the number of triangles carrying all three labels is odd.
Both statements hold at every positive resolution.

## Proofs

[DiscreteIVT](BoundaryLeakage/DiscreteIVT.lean) counts transitions on the
edges from 0 through N−1. Their exclusive-or telescopes to the exclusive-or
of the endpoint labels. A fuel induction connects this computation to
Lean's natural-number remainder. An interior flip affects just two adjacent
edges, so the count changes by −2, 0 or 2. An endpoint flip reverses parity.
Deleting edge m permits a constant false label through m and a constant true
label thereafter, with zero transitions on the retained edges.

[SpernerParity](BoundaryLeakage/SpernerParity.lean) uses vertices (i,j) with
i+j ≤ n. The origin, east corner and north corner have colors 0, 1 and 2.
The bottom, left and diagonal sides exclude colors 2, 1 and 0 respectively.
A door is an edge with colors 0 and 1 in either order. A triangle has one
door exactly when its vertices have three distinct colors. Otherwise it
has zero or two.

Each strip of width w+1 consists of w squares split along the edge from
(i+1,j) to (i,j+1), then one upward triangle. Extending the strip cancels
its previous diagonal and the new vertical shared edge modulo two.
Stacking strips cancels horizontal shared edges. The left and diagonal
sides have no doors, so only the bottom path contributes. At n=2, changing
the bottom midpoint to color 2 while keeping the other two midpoints at
color 2 gives zero tricolored triangles and violates just one side rule.

[MatrixWallAndMargin](BoundaryLeakage/MatrixWallAndMargin.lean) represents
integers as differences of naturals. The function `matrix` accepts four
integer entries in row order. At parameter t/q the cleared matrix is
(q−t)A+tB, so its determinant is scaled by q². For opposite endpoint signs
(+ then −), every positive mesh has consecutive samples with determinant
positive then nonpositive. Each such bracket admits a half-width bracket
on the doubled mesh. The indicator of positive determinant has difference
quotient q across the bracket.

A singular sample need not exist. For example, interpolating from the identity
to the matrix with rows (1,1) and (2,1) gives determinant 1−2s² at parameter s.
The real root is irrational. The Lean results prove sign bracketing and
refinement. Existence of a real root also follows from the ordinary
intermediate value theorem for polynomials, outside this formalization.

For a normalized rational vector with two distinguished coordinates and
any number of remaining coordinates, the signed margin is p₁−p₂. Cross
multiplication by both positive denominators gives the exact bound

    |(p₁−p₂) − (r₁−r₂)| ≤ ‖p−r‖₁.

For N ≥ 1 compare (N,N) and (N−1,N+1), both divided by 2N. Their distance
is 1/N. Breaking a tie toward the first coordinate gives a hard score jump
of 2 and quotient 2N. The proof uses scores translated from ±1 to 0 and 2.

## Independent checks

The Python program exhausts all binary paths of lengths 1 through 10 and
all allowed grid colorings through n=3. It also checks deterministic larger
examples, reconstructs edge multiplicities, tests the broken side and
deleted edge, and bisects rational brackets for three matrix families.
For n=3 the 192 allowed colorings give 108, 72 and 12 examples with one,
three and five tricolored triangles respectively. The program additionally
checks the largest-minus-second-largest margin and label stability on mesh
edges. These last two checks are finite experiments.

The certificate records 88,366 checks. Its `cert_sha256` hashes the UTF-8
JSON object with that field removed, keys sorted and compact separators
(`,` and `:`). The checksum manifest covers the complete formatted file.

## Reproduce

Run from this directory with the pinned Lean version and Python 3. The Lean
library imports only Init and local modules. The verification module lists
all 91 theorems for axiom inspection.

```sh
flock /tmp/lean_build.lock bash -c '
  lake build BoundaryLeakage BoundaryLeakage.VerifyAxioms &&
  lake env "$HOME/.local/bin/leanchecker" --fresh BoundaryLeakage &&
  lake env "$HOME/.local/bin/leanchecker" --fresh BoundaryLeakage.VerifyAxioms'
python3 -I -B verify_boundary_leakage.py
sha256sum -c SHA256SUMS
python3 -I -O -B verify_boundary_leakage.py
sha256sum -c SHA256SUMS
python3 -I -B -W error verify_boundary_leakage.py
sha256sum -c SHA256SUMS
```
