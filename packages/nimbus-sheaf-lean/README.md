# NimbusSheaf — Pure-`Init` Lean 4.36.0 Exact Rational Theorem Library

Clean-room, zero-Mathlib, zero-`Float` Lean 4.36.0 (`packages = []`) formalization
of three exact algebraic theorem modules built over a self-contained constructive
ordered rational field (`RatQ`):

1. **`NimbusSheaf.RatQ`** (`271` public declarations, `187` theorems)
   - Constructive ordered field `RatQ := Quot PreRat.eqv` with decidable equality
     and order, Bernoulli inequality, Archimedean property, finite sums/products
     (`finSum`, `finProd`, `listSum`), and finite-dimensional rational vector,
     matrix, commutator, Frobenius norm, and Kronecker product algebra.
2. **`NimbusSheaf.NimbusVietaCollapse`** (`63` public declarations, `44` theorems)
   - Exact duplicate-free combinatorial enumeration (`chooseMasks`) of all
     $\binom{n}{r}$ binary multi-indices $\alpha \in \{0,1\}^n$ with $|\alpha| = r$.
   - Face-centroid peak normalization (`normalizedFaceBezier_peak_one`).
   - **Exact Vieta Collapse Theorem** (`vieta_collapse_general`,
     `vieta_collapse_r1`, `vieta_collapse_r2`, `vieta_collapse_r3`): summing
     normalized degree-$r$ face Bézier simplex polynomials with shared control
     point $P_r$ collapses identically to $r^r e_r(w) P_r$.
   - Vieta generating polynomial identity $\prod_i (1 + t w_i) = \sum_r e_r(w) t^r$,
     Newton $O(N)$ power-sum identities for $r \in \{1, 2, 3\}$, rank-$\le 3$
     subspace equivalence (`bezierManifold3_eq_vieta`), exact vertex interpolation
     ($e_r(\mathbf{e}_k) = 0$ for $r \ge 2$), and strict non-linearity /
     curved-simplex witnesses (`curved_simplex_not_affine`,
     `curved_simplex_delta2_witness`).
3. **`NimbusSheaf.CellularSheafNormality`** (`60` public declarations, `42` theorems)
   - Finite cellular sheaf coboundary operators $B$, symmetric sheaf Laplacians
     $\Delta = B^\top B$, exact PSD quadratic form $\langle x, \Delta x \rangle = \|Bx\|^2 \ge 0$,
     zero commutator $[\Delta^\top, \Delta] = 0$, zero Henrici non-normality
     defect $\|[\Delta^\top, \Delta]\|_F^2 = 0$, and zero skew-symmetric curl
     $\Delta - \Delta^\top = 0$ (`cellularSheafLaplacian_psd_and_normal`).
   - Directed non-normal obstructions: nilpotent Jordan shear blocks $J(\alpha)$
     and 3-node directed chains (`directedChain3_witness`) with zero eigenvalues
     ($\rho = 0$), strictly positive commutator defect $\|[T^\top, T]\|_F^2 > 0$,
     and transient norm amplification $\|T^2 e_2\|^2 = 16 > \|T e_2\|^2 = 4 > \|e_2\|^2 = 1$
     before collapse, proving no undirected sheaf Laplacian can realize any
     non-normal operator (`nonnormal_not_sheafLaplacian`).
   - Exact rational `SO(2)` Cayley parameterization (`cayleySO2_orthogonal_and_det_one`),
     circulant orthogonal shift $C_3$, gauge conjugacy and flatness invariance of
     cycle holonomy on $C_3$ and $C_4$, and flat vs. non-flat cycle holonomy
     witnesses with harmonic-section obstruction (`c3_flat_holonomy_witness`,
     `c3_nonflat_holonomy_witness`, `c4_flat_holonomy_witness`,
     `c4_nonflat_mobius_witness`).
4. **`NimbusSheaf.StepanovWeilToy`** (`41` public declarations, `27` theorems)
   - Finite-dimensional rational Weil-type quadratic self-pairings
     $W(v) = \langle v, G v \rangle$ on $v = \mathbf{1}_A + c\,\mathbf{1}_B$.
   - **Exact 2x2 Hodge-Index / Cauchy-Schwarz Determinant Equivalence**
     (`quadPoly_nonneg_iff_det2_nonneg`, `weil_self_pairing_nonneg_iff_det2`,
     `det2_neg_explicit_violator`).
   - Kronecker tensor-power PSD preservation (`matKronPow_gram_psd`), exact
     power-tower determinant identity $(ad)^k - (b^2)^k$
     (`gramDet2_matKronPow_exact`), normalized gap monotonicity, and constructive
     power-tower sign-flip threshold (`power_tower_amplification_threshold`).
   - Indefinite signature $(1, n)$ and $(2, n)$ obstruction witnesses
     (`lorentz_1_n_indefinite`, `signature_1_2_det2_obstruction_witness`,
     `signature_2_2_o2n_minor_obstruction_witness`) demonstrating how single-vector
     positivity passes on indefinite metrics while auxiliary 2x2/3x3 minors
     isolate the exact sign obstruction.

## Strict Mathematical Scope Disclosure

- All theorems in `NimbusSheaf.StepanovWeilToy` are strictly finite-dimensional
  rational algebraic results over `RatQ`. This package makes **zero** claim
  regarding the analytic Riemann Hypothesis, infinite-dimensional adelic
  automorphic forms, or convergence of infinite period determinants.
- All theorems in `NimbusSheaf.CellularSheafNormality` cover finite-graph
  rational cellular sheaves and finite-dimensional matrices; continuous manifold
  heat-kernel limits and infinite-dimensional Hilbert bundle trivializations lie
  outside Pure-`Init` `RatQ`.
- All definitions and proofs are derived 100% clean-room from standard elementary
  symmetric polynomial algebra, linear algebra, and cellular sheaf theory under
  the Apache-2.0 license.

## Trust Boundary & Verification

- **Toolchain:** Lean `4.36.0`, Pure `Init` (`lake-manifest.json` has `"packages": []`).
- **Axioms:** Strictly `<= {propext, Quot.sound}` across all `435` public
  declarations (`VerifyAxioms.lean`) and all `742` environment constants
  (full-environment `Lean.collectAxioms`), with `0` `Classical.choice`,
  `0` `sorryAx`, `0` `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`.
- **Verifier:** Run standalone verification (exact `int`/`Fraction`, zero floats).
  When exporting as a standalone package without external anchors, regenerate the
  standalone verdict and report before checking:

```bash
python3 -I -B verify_nimbus_sheaf.py --standalone --generate
python3 -I -B verify_nimbus_sheaf.py --standalone --check --test
```

## License

Apache License, Version 2.0 (see `LICENSE`).
