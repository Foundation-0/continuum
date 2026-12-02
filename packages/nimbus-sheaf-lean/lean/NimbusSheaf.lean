/-
SPDX-License-Identifier: Apache-2.0
NimbusSheaf.lean

Root module for the Pure-Init Lean 4.36.0 NimbusSheaf theorem library:
  1. NimbusSheaf.RatQ — Constructive ordered rational field, finite sums/products,
     and exact rational vector/matrix/Kronecker algebra.
  2. NimbusSheaf.NimbusVietaCollapse — Exact Vieta elementary-symmetric collapse of
     shared-control-point Bezier simplex polynomials, Newton power-sum identities,
     vertex/subface vanishing, and curved-simplex non-linearity witnesses.
  3. NimbusSheaf.CellularSheafNormality — Symmetric cellular sheaf Laplacian PSD and
     zero-commutator normality, directed non-normal shear/chain obstructions with
     transient norm amplification, and exact rational SO(2) / C_3 / C_4 holonomy.
  4. NimbusSheaf.StepanovWeilToy — Finite-dimensional rational Weil-type quadratic
     self-pairing, exact 2x2 Hodge-index / Cauchy-Schwarz determinant equivalence,
     Kronecker power-tower positivity & amplification, and indefinite (1,n)/(2,n)
     signature obstructions (strict finite algebraic scope).

Zero Mathlib, zero external packages, axioms <= {propext, Quot.sound}.
-/

import NimbusSheaf.RatQ
import NimbusSheaf.NimbusVietaCollapse
import NimbusSheaf.CellularSheafNormality
import NimbusSheaf.StepanovWeilToy
