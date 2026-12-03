/-
SPDX-License-Identifier: Apache-2.0
ISPPureInit.lean

Root module for the Pure-Init Lean 4.36.0 ISPPureInit library:
  1. ISPPureInit.RatQ — Constructive ordered rational field, finite sums,
     and exact rational vector, matrix, polynomial, and adjoint algebra.
  2. ISPPureInit.InvariantSubspaceLattice — Constructive linear subspaces,
     invariant-subspace lattice closure (intersection, sum, ker/im of p(T),
     orthogonal complement under T^T), Lomonosov/commutant invariance and
     involution projection splitting (Z^2 +- xZ = 2x^2 E_+-), exact
     block-triangular reduction equivalence, and the rational 2D rotation
     irreducibility (zero 1D/proper rational invariant subspace) obstruction.
  3. ISPPureInit.CyclicKrylovObstruction — Constructive Krylov subspaces,
     exact 2D/3D Cayley-Hamilton and cyclic-vector determinant dichotomies,
     constructive cross-product non-cyclic invariant subspace witnesses,
     complete unichain invariant-lattice classification for nilpotent 3x3
     Jordan shift J_3, and 2^n diagonalizable lattice contrast.
  4. ISPPureInit.ShiftSequenceOperator — Constructive finitely-supported
     sequence space c_00(Q) via quotient of bounded-support sequences,
     right/left/weighted shift operators, exact left-inverse / non-invertibility
     (L o R = id, R o L = I - P_0 != id), rank-1 commutator non-normality
     ([L, R] = P_0 != 0), Beurling-type strictly descending tail invariant chain
     T_k = im(R^k), and exact zero-eigenvalue obstruction over c_00(Q).

Zero Mathlib, zero external packages, zero Float, zero Classical.choice.
Axioms <= {propext, Quot.sound}.
-/

import ISPPureInit.RatQ
import ISPPureInit.InvariantSubspaceLattice
import ISPPureInit.CyclicKrylovObstruction
import ISPPureInit.ShiftSequenceOperator
