-- SPDX-License-Identifier: MIT
/-
CoxeterPiDichotomy.lean
Root module for CoxeterPiDichotomy (Pure-Init Lean 4.36.0):
  1. CoxeterPiDichotomy.NonADECoxeterGeo:
       Homogenized Z[sqrt 2] / Z[phi] norm-obstruction & exact root-shell combinatorics
       for B_n/C_n, F_4 (48 roots), and H_3 (30 roots, pentagonal deep hole).
  2. CoxeterPiDichotomy.NonADECoxeterVoronoi:
       Branch-free constructive CReal global Weyl-chamber Voronoi optimality & attainment
       for B_2, B_n (all n >= 3), F_4, and H_3.
  3. CoxeterPiDichotomy.PiDichotomyUpgrade:
       1-to-1 unconditional CReal upgrade of all 59 directly-upgradable theorems + 1
       partially-upgraded theorem (leech_conditional_spherical_pi_defect) from PiDichotomy.
  4. CoxeterPiDichotomy.NonADECoxeter:
       Unconditional CReal non-ADE Coxeter root-shell classification (I_2(m), G_2, B_n/C_n,
       F_4, H_3, H_4) and the master theorem `all_irreducible_finite_coxeter_pi_dichotomy`.
-/

import CoxeterPiDichotomy.NonADECoxeterGeo
import CoxeterPiDichotomy.NonADECoxeterVoronoi
import CoxeterPiDichotomy.PiDichotomyUpgrade
import CoxeterPiDichotomy.NonADECoxeter
