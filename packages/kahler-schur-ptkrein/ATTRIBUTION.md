<!-- SPDX-License-Identifier: Apache-2.0 -->
# Attribution

Copyright (c) 2026 Ahraz Arifuddin. Released under the Apache License, Version 2.0 (see the repository root `LICENSE`).

## Package layout

- `Challenge.lean`: Self-contained `Init`-only statement file (`300` lines, zero custom data types, zero external imports) exposing `28` theorems across four parts: Gaussian-integer Kähler–Schur–Plücker identities, singular 3-block Schur associators over `ℤ[i]` and `ℚ(i)`, exact integer scaled `LDLᵀ`/`LDL*` + diagonal-dominance PSD certificate checkers, and `ℤ[i]` `PT`/Krein invariants.
- `Solution.lean`: Exports the exact `28` `Challenge.lean` theorem statements backed by `KahlerSchurPTKrein.Defs` and `KahlerSchurPTKrein.Bridge`.
- `KahlerSchurPTKrein/`: Internal proof library (`Defs.lean`, `GaussInt.lean`, `KahlerSchur.lean`, `SingularAssociator.lean`, `CholeskyDD.lean`, `PTKrein.lean`, `Bridge.lean`).
- `verification/`: Exact-arithmetic Python cross-check and mutation test suite (`verify_kahler_schur_ptkrein.py`, `test_kahler_schur_ptkrein_r5.py`).
- `scripts/check.sh`: End-to-end verification script (`lake build`, `Challenge`/`Solution` kernel `Expr` + `levelParams` parity, full local-declaration axiom audit, `leanchecker --fresh Solution`, and 3-mode Python exact verification).

## Prior art (mathematics, not code)

No third-party code is included. The formalised results build on, and in several cases restate in exact `ℤ[i]`/`ℚ(i)` algebraic form, classical work:

- A. Albert, *Conditions for positive and nonnegative definiteness in terms of pseudoinverses*, SIAM J. Appl. Math. 17 (1969), 434–440.
- D. E. Crabtree and E. V. Haynsworth, *An identity for the Schur complement of a matrix*, Proc. Amer. Math. Soc. 22 (1969), 364–366; A. M. Ostrowski, quotient identities for Schur complements (1971–1973).
- D. Carlson, E. Haynsworth and T. Markham, *A generalization of the Schur complement by means of the Moore–Penrose inverse*, SIAM J. Appl. Math. 26 (1974), 169–175.
- W. N. Anderson Jr. and G. E. Trapp, *Shorted operators. II*, SIAM J. Appl. Math. 28 (1975), 60–71.
- Y. Tian, rank, inertia and quotient identities for generalised Schur complements (2004–2010), including *Equalities and inequalities for inertias of Hermitian matrices with applications*, Linear Algebra Appl. 433 (2010), 263–296.
- J. P. Provost and G. Vallée, *Riemannian structure on manifolds of quantum states*, Comm. Math. Phys. 76 (1980), 289–301.
- V. Bargmann, *Note on Wigner's theorem on symmetry operations*, J. Math. Phys. 5 (1964), 862–868 (the three-point Bargmann invariant used in the finite octahedral witness).
- J. Bognár, *Indefinite Inner Product Spaces*, Springer (1974); A. Mostafazadeh, *Pseudo-Hermiticity versus PT symmetry*, J. Math. Phys. 43 (2002), 205–214.
- E. H. Bareiss, *Sylvester's identity and multistep integer-preserving Gaussian elimination*, Math. Comp. 22 (1968), 565–578 (background only: no Bareiss solver is formalised here; the theorems certify supplied integer scaled `LDLᵀ`/`LDL*` factors plus diagonally dominant residuals).
