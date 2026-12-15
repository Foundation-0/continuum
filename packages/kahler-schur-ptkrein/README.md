<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact $\mathbb{Z}[i]/\mathbb{Q}(i)$ Kähler–Schur–Plücker, Singular Schur Associator, Scaled $LDL^*$/DD & $\mathcal{PT}$-Krein Invariants

A Hermitian matrix $G$ over the Gaussian integers $\mathbb{Z}[i]$ decomposes directly into a symmetric real metric $g = \operatorname{Re} G$ and a skew-symmetric imaginary curvature $\Omega = 2\operatorname{Im} G$. Once that decomposition is tracked through block Schur reduction, four algebraic structures lock together over $\mathbb{Z}[i]$ and $\mathbb{Q}(i)$ without leaving exact arithmetic: the Kähler–Plücker uncertainty law on a visible block, the exact associator defect when a singular dark block is eliminated in two stages rather than jointly, integer scaled $LDL^\top/LDL^*$ plus diagonal-dominance PSD certificates, and indefinite $\mathcal{PT}$-symmetric Krein-space invariants.

This package formalises twenty-eight headline theorems across those four parts in pure Lean 4 (`v4.36.0`, `Init` only, zero external dependencies, zero `Classical.choice`, zero `sorry` in all proof modules). To keep the review surface self-contained and free of custom data encodings, [`Challenge.lean`](Challenge.lean) (`300` lines, zero imports, zero custom data types) states every theorem over standard Lean `Int × Int` for $\mathbb{Z}[i]$ and cleared `(Int × Int) × Int` with positive denominators for $\mathbb{Q}(i)$. [`KahlerSchurPTKrein/Bridge.lean`](KahlerSchurPTKrein/Bridge.lean) transports the proofs from the internal `GaussInt` and quotient `RatQI` modules into [`Solution.lean`](Solution.lean).

## What is proved

1. **Kähler–Schur–Plücker & cleared Hermitian Schur reduction (`Part A1`, 9 theorems):**
   - Exact symmetry of $g$, skew-symmetry of $\Omega$, vanishing diagonal $\Omega_{ii} = 0$, and real-valued Hermitian quadratic forms (`kahler_split_sym_skew`).
   - Exact $2\times 2$ Hermitian PSD biconditional $G \succeq 0 \iff g_{00} \ge 0 \wedge g_{11} \ge 0 \wedge \Omega_{01}^2 \le 4(g_{00}g_{11} - g_{01}^2)$ (`kahler_uncertainty_2x2_psd_iff`).
   - Exact Lagrange–Plücker sum-of-squares identity and vanishing characterisation (`kahler_schur_lagrange_sos`, `kahler_saturation_iff_plucker_zero`).
   - Cleared-denominator Hermitian Schur congruence $d^2 Q_{\text{block}}(x,y) = d\,Q_{S_d}(x) + Q_D(d y + D_{\text{adj}} B^* x)$ and PSD equivalence (`herm_schur_congruence_cleared`, `herm_schur_psd_iff`).
   - Dark-mode correction positivity $L_d = B D_{\text{adj}} B^* \succeq 0$, additive splitting of $g$ and $\Omega$, and the split 2D inequality $\Omega(S_d)^2 + \Omega(L_d)^2 \le 4 d^2 \det g_A$ (`dark_mode_correction_psd`, `kahler_dark_mode_split_bound`).
   - Exact $\mathbb{Z}[i]$ octahedral Bargmann witness: all eight spinor triangles evaluate to $1+i$, the northern four-product to $-4$, and the full eight-product to $16$ (`octahedron_bargmann_product`).

2. **Singular 3-block Schur associator over $\mathbb{Z}[i]$ and $\mathbb{Q}(i)$ (`Part A2`, 6 theorems):**
   - Field invertibility of nonzero Gaussian rationals modulo cross-multiplied equality (`qi_field_inverse`).
   - Closed-form singular 3-block associator over both $\mathbb{Z}[i]$ and $\mathbb{Q}(i)$ expressed explicitly in terms of the dark-sector cross-coupling defects $U = M_{CD}(I - D^+ M_{DD})$ and $V = (I - M_{DD} D^+) M_{DC}$, together with vanishing whenever $U = V = 0$ (`zi_singular_schur_associator_closed_form`, `qi_singular_schur_associator`).
   - Singular Hermitian Schur congruence, PSD biconditional, and dark-mode positivity under reflexive $D^+$ and range inclusion (`singular_herm_schur_congruence`, `singular_herm_schur_psd_and_dark_correction`).
   - Concrete $4\times 4$ Hermitian witness satisfying all six closed-form hypotheses with $U \neq 0$, $V \neq 0$, zero real-metric defect ($\Delta g = 0$), and nonzero imaginary Berry-curvature leakage ($\Delta \Omega_{01} = -2$) (`dark_mode_berry_leakage_witness_4x4`).

3. **Scaled $LDL^\top / LDL^*$ and diagonal-dominance PSD checkers (`Part B`, 6 theorems):**
   - Soundness of exact integer scaled $LDL^\top$ + diagonal dominance, exact cleared $LDL^\top$ (deriving symmetry automatically), and Hermitian $\mathbb{Z}[i]$ scaled $LDL^*$ + $\ell_1$-diagonal dominance (`scaled_ldlt_dd_psd_sound`, `cleared_ldlt_psd_sound`, `cholesky_dd_psd_sound`, `herm_scaled_ldlt_dd_psd_sound`, `herm_cholesky_dd_psd_sound`).
   - Non-vacuity and sharpness bundle: three nontrivial acceptance witnesses ($4\times 4$ real, $2\times 2$ scaled $d=2$ exact zero residual, $4\times 4$ Hermitian) and two positive-diagonal non-PSD refusal witnesses with explicit negative quadratic-form vectors (`cholesky_dd_nonvacuity_and_sharpness`).

4. **$\mathcal{PT}$-symmetric and Krein-space invariants over $\mathbb{Z}[i]$ (`Part C`, 7 theorems):**
   - Krein symmetry, nullity of eigenvectors for non-real eigenvalues, and biorthogonality whenever $\bar{\lambda} \neq \mu$ (`krein_spectral_laws`).
   - 2D EP2 Jordan obstruction ($\langle v, v\rangle_\eta = 0$ and $\langle v, w\rangle_\eta \neq 0$) and separation of non-null Krein modes from square-zero Jordan chains and non-real eigenvalues (`ep2_jordan_obstruction_2d`, `krein_dark_mode_separates_ep2`).
   - Single-step Schur intertwining preservation over $\mathbb{Z}[i]$ (`ptkrein_schur_preserves_intertwining`).
   - Exact $2\times 2$ $\mathcal{PT}$ phase-diagram characterisations: unbroken strict positive definiteness ($0 < \kappa \wedge \gamma^2 < \kappa^2$), broken indefiniteness ($\kappa^2 < \gamma^2$), and EP2 defectiveness ($\gamma = \pm\kappa \wedge \kappa \neq 0$) with an explicit dark-mode kernel vector (`pt2_unbroken_metric_posdef_iff`, `pt2_broken_metric_indefinite_iff`, `ep2_dark_mode_and_defective_iff`).

## Scope boundaries and axioms

- **Exact algebraic scope:** Every theorem is a finite-dimensional algebraic result over $\mathbb{Z}[i]$ or $\mathbb{Q}(i)$. Continuous complex Hilbert spaces, analytic Kähler manifolds, and continuous Chern-number integrals are outside scope (`octahedron_bargmann_product` computes a finite $\mathbb{Z}[i]$ spinor product).
- **Certificate verification, not elimination:** Part B certifies supplied integer scaled $LDL^\top/LDL^*$ factors and diagonally dominant residuals; no Bareiss elimination solver is formalised in Lean.
- **Single-step intertwining:** `ptkrein_schur_preserves_intertwining` establishes one cleared Schur reduction step without claiming categorical functor laws.
- **Incomparable split bound:** `kahler_dark_mode_split_bound` bounds $\Omega(S_d)^2 + \Omega(L_d)^2$ by $4 d^2 \det g_A$; because the cross term $2\,\Omega(S_d)\Omega(L_d)$ can have either sign, this inequality neither implies nor is implied by $(d\,\Omega_A)^2 \le 4 d^2 \det g_A$ in general.
- **Axioms:** Across all `28` exported theorems in `Solution.lean` and all `1,334` local declarations across all `9` modules, the exact axiom union is `[propext, Quot.sound]` (`octahedron_bargmann_product` uses `[propext]`; `Quot.sound` arises from function extensionality and the internal `RatQI` quotient). `Classical.choice`, `sorryAx`, and `Lean.ofReduceBool` do not appear anywhere in the proof library.

## Reproducing all checks

```bash
./scripts/check.sh
```

`scripts/check.sh` runs `lake build`, source hygiene checks, byte-for-byte `Challenge.lean`/`Defs.lean` and four-file theorem-signature parity checks, exact kernel `Expr` + `levelParams` parity and full local-declaration axiom verification, from-scratch replay via `lake env leanchecker --fresh Solution`, and three-mode (`-I -B`, `-I -O -B`, `-I -B -W error`) exact-arithmetic and mutation verification under [`verification/`](verification/).

## Licence and provenance

Copyright (c) 2026 Ahraz Arifuddin. Released under the Apache License, Version 2.0 (see the repository root [`LICENSE`](../../LICENSE) and [`ATTRIBUTION.md`](ATTRIBUTION.md) for classical mathematical references).
