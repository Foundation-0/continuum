# Schur complements, Kirchhoff determinants, Foster and Rayleigh

Author: Ahraz Arifuddin

One Lean file with no imports and one independent exact Python verifier. The Lean file proves the block
Schur determinant identity, Kron reduction, the reduced Laplacian determinants of `K_n`, `K_{a,b}` and the
wheels `W_n`, Foster's theorem, the Sherman-Morrison update and Rayleigh monotonicity. It audits 51
declarations (50 theorems and the ordered ring instance for `Int`). Each reports
`does not depend on any axioms`, enforced by `#guard_msgs in #print axioms`.

Scope labels:
`[PROVED]` general Lean theorem; `[CERTIFIED]` Lean kernel check of a finite instance;
`[COMPUTED]` exact Python only; `[NOT PROVED]` outside what was formalized.

## Method

- Core `Int` ring lemmas use `propext`, so the file proves its own commutative ring class `CR`, an ordered
  version `OCR`, and `Int` instances from scratch.
- `det` is Laplace expansion along the first column, for any size. Column linearity, the alternating
  property, column operations and the block triangular formula are all proved for any size.
- `InvS t k A G` means `A G = t I`, so `A^-1 = G/t`. This clears denominators: over `Int` it covers every
  rational inverse, and `t = 1` is a true inverse in any commutative ring.

## Lean results

| Result | Theorem | Scope | Tag |
|---|---|---|---|
| `det M = det A * det(D - C A^-1 B)` | `schur_det` | all block sizes | [PROVED] |
| `t^m det M = det A * det(t D - C G B)` | `schur_cleared` | all block sizes | [PROVED] |
| Blocks 1+1, 1+2, 2+1, 2+2, no invertibility needed | `schur_1_1` ... `schur_2_2` | any commutative ring | [PROVED] |
| Symmetric congruence, as a bilinear form identity | `haynsworth_congruence` | all block sizes | [PROVED] |
| Kron reduction keeps zero row sums | `kron_row_sum` | all sizes | [PROVED] |
| Kron reduction keeps symmetry and PSD | `kron_symm`, `kron_psd` | all sizes | [PROVED] |
| `det(a I + u v^T) = a^n (a + v.u)`, size `n+1` | `det_rank_one` | all `n` | [PROVED] |
| `det L'(K_n) = n^(n-2)` | `cayley`, `cayley_int` | all `n >= 2` | [PROVED] |
| `det L'(K_{a,b}) = a^(b-1) b^(a-1)` | `bipartite`, `bipartite_int` | all `a, b >= 1` | [PROVED] |
| `T(n+2) = 3 T(n+1) - T(n)`, `T(n) = F(2n+2)` | `tri_rec`, `T_fib` | all `n` | [PROVED] |
| `det L'(W_n) = L(2n) - 2` | `wheel` | all rims `n >= 3` | [PROVED] |
| `tr(AB) = tr(BA)`, rectangular | `trace_cyclic` | all sizes | [PROVED] |
| Foster: `sum w_e R_eff(e) = n - 1` | `foster`, `foster_unit` | any weights, given an inverse | [PROVED] |
| Sherman-Morrison inverse and `R_eff` update | `sherman_morrison`, `reff_update` | all sizes | [PROVED] |
| Rayleigh: `R_old - R_new >= 0` for `dw >= 0` | `rayleigh`, `rayleigh_denominator` | any ordered ring | [PROVED] |
| `B^T W B` is PSD for `w >= 0` | `wlap_psd` | all sizes | [PROVED] |
| `(I + J)/n` inverts `L'(K_n)` | `complete_inv` | all `n >= 2` | [PROVED] |

Resistance statements are cleared: with `L' G = t I`, the Lean quantity is `x^T G x = t R_eff`, and Foster
reads `sum w_e (x_e^T G x_e) = t (n - 1)`. `sherman_morrison`, `kron_symm` and `kron_psd` assume the
symmetry they need. `rayleigh` treats one conductance increase at a time.

## Platonic certificates

| Solid | n | m | Trees | R_eff | Foster sum | Tag |
|---|---|---|---|---|---|---|
| Tetrahedron | 4 | 6 | 16 | 1/2 | 3 | [CERTIFIED] |
| Cube | 8 | 12 | 384 | 7/12 | 7 | [CERTIFIED] |
| Octahedron | 6 | 12 | 384 | 5/12 | 5 | [CERTIFIED] |
| Dodecahedron | 20 | 30 | 5184000 | 19/30 | 19 | [COMPUTED]; count also by Lean `bdet` |
| Icosahedron | 12 | 30 | 5184000 | 11/30 | 11 | [COMPUTED]; count also by Lean `bdet` |

For the first three, Lean checks the determinant, the inverse and every edge resistance; the Foster sum
follows from the general theorem. The finite checks use `decide +kernel`, not `native_decide`.

## Wheel values

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| `L(2n) - 2` | 16 | 45 | 121 | 320 | 841 | 2205 | 5776 | 15125 |

## Independent Python verifier `[COMPUTED]`

90378 exact checks pass, using `int` and `Fraction` only, on `K_2..K_8`, `K_{a,b}` for `a,b <= 5`,
`W_3..W_10`, all five Platonic solids and 12 weighted graphs. For each graph it checks that all principal
cofactors agree, plus Kron reductions (row sums, symmetry, preserved resistances, Schur determinant), the
Foster sum, and Sherman-Morrison against a fresh inverse. Rayleigh drops are strict exactly when the
transfer term `u^T L^-1 v` is nonzero. Stdout is byte-identical in the three isolated modes listed below,
with empty stderr. For the weighted graphs, the `trees` column is the weighted tree sum.

## What is not proved in Lean

- [NOT PROVED] That a reduced Laplacian determinant counts spanning trees. The Lean theorems evaluate
  determinants; the tree interpretation is the classical matrix-tree theorem.
- [NOT PROVED] That a connected graph with positive weights has an invertible reduced Laplacian. `foster`
  takes the inverse as a hypothesis.
- [NOT PROVED] Inertia as a count of eigenvalue signs. The congruence identity behind Haynsworth
  additivity is proved; Sylvester's law is not formalized.
- [NOT PROVED] Bareiss correctness in general. `bdet` is checked equal to the known determinant on eight
  matrices; the dodecahedron and icosahedron values are evaluations of `bdet`.
- [NOT PROVED] A `CR` instance for `Q`. Rational statements are the cleared `Int` forms.
- `kron_psd` concludes `t * z^T S z >= 0`, which gives PSD when `t > 0`.
- `lapK` and `lapB` are proved to be graph Laplacians; `lapW` is defined directly as the
  circulant matrix `(3; -1, -1)`.

## Prior art

The mathematics is classical and no new theorem is claimed. The sources are Kirchhoff (matrix-tree theorem),
Cayley (tree count of `K_n`), Schur (block determinants), Kron (network reduction), Haynsworth (inertia
additivity), Sherman and Morrison (rank-one update), Foster (resistance sum), Rayleigh (monotonicity) and
Bareiss (fraction-free elimination). Mathlib already has block Schur determinant lemmas and graph Laplacians.
The contribution here is a self-contained development that uses no axioms and an independent exact check.
No systematic search for earlier formalizations was made, so no priority is claimed.

## SHA-256

| File | Hash |
|---|---|
| `KirchhoffSchurFoster.lean` | `c22c3dd5e63559ac84e08204ff1197d9d64bd304b4201370424aa9e3f190e85f` |
| `verify_kirchhoff_foster.py` | `93c940194b12d9d972c6b7f1c348eb7db06563b599ee4fa56228ff16bd6a302e` |
| verifier stdout | `e65983ccbe33a3fc7e4d2597671cc64a9ae14a6ca8c1b779197162603ae305b7` |

## Reproduce

Run from this directory:

```sh
lean KirchhoffSchurFoster.lean
python3 -I -B verify_kirchhoff_foster.py
python3 -I -O -B verify_kirchhoff_foster.py
python3 -I -B -W error verify_kirchhoff_foster.py
```

The Lean file compiles with no output on Lean 4.36.0 and 4.37.1. CI pins the 4.36.0 release archive by
SHA-256, matching the other studies here.
