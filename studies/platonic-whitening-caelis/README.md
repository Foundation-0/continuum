# Whitening, row geometry and orientation

For a full column rank matrix X, the row Gram matrix after whitening is the
projector P(X) = X (XᵀX)⁻¹ Xᵀ. It records the column space. The original
row Gram matrix G(X) = XXᵀ also records lengths and pairwise inner products.
Neither matrix distinguishes a reflection from a rotation. A nonzero signed
determinant distinguishes them.

## Formal results

* For any number of rows and two columns, `projector_maximal` proves that
  full rank frames have equal projectors exactly when an invertible rational
  change of coordinates relates them. `gl_nuisance_boundary` proves that
  every nonorthogonal invertible right action on such a frame changes G.
  A full rank perturbation outside this orbit has positive projector
  discrepancy. Preserving a task readout alone does not imply orbit membership.
* In every dimension, `gram_orthogonal_invariant` proves G(XQ) = G(X) for
  QQᵀ = I. For skew K, `cayley_orthogonal` proves both orthogonality identities
  for (tI − K)(tI + K)⁻¹ given a scaled two-sided inverse.
  `householder_orthogonal` proves the Gram identity for I − 2vvᵀ/(vᵀv)
  after clearing the denominator.
* The dimension-independent sign proofs take a determinant satisfying the
  product, transpose, nonsingular scalar identity and rank-one update laws.
  The D2 and D3 namespaces prove these laws for explicit determinants.
  In both dimensions, `cayley_so` constructs the inverse numerator and proves
  determinant +1 for every skew parameter tuple and nonzero t.
  Every nonzero reflection vector gives determinant −1. Right multiplication
  preserves the signed determinant in the first case and negates it in the second.

The proofs use integer matrices. A pair (Q, s) with s ≠ 0 represents Q/s.
Orthogonality means QQᵀ = s²I, and the sign tests compare det Q with
±det(sI). The projector numerator and denominator are stored separately.
The squared discrepancy uses cross multiplication, so its zero test agrees
with equality of the rational projectors. The magnitude depends on the
denominators.

## Reproduction

Lean 4.36.0 uses only Init. The Python verifier uses standard library fractions.
Run from this directory with the independent checker on the search path.

```sh
lake build
lake env leanchecker --fresh PlatonicWhitening
lake env leanchecker --fresh PlatonicWhitening.VerifyAxioms
python3 -I -B verify_platonic_whitening.py
python3 -I -O -B verify_platonic_whitening.py
python3 -I -B -W error verify_platonic_whitening.py
sha256sum -c SHA256SUMS
```

The build reports the axioms of every public theorem. Each Python run rewrites
`PLATONIC_WHITENING_CERT.json` with 45 exact checks. These include a preserved
readout with a changed full projector, seven changes of coordinates detected
by both characteristic coefficients and triangle determinants, and 20 row
permutations with lower alignment. These counts describe the fixed examples.
