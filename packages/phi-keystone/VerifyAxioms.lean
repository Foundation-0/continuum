-- SPDX-License-Identifier: MIT
/-
VerifyAxioms.lean
Axiom audit of all 54 theorems and the commutative ring instance.
Permitted dependencies are propext, Classical.choice, and Quot.sound.
-/

import PhiKeystone

#print axioms PhiKeystone.ZMu.ext
#print axioms PhiKeystone.ZMu.mul_coords
#print axioms PhiKeystone.ZMu.add_coords
#print axioms PhiKeystone.ZMu.neg_coords
#print axioms PhiKeystone.ZMu.mul_comm
#print axioms PhiKeystone.ZMu.commRing
#print axioms PhiKeystone.ZMu.norm_mul
#print axioms PhiKeystone.metallic_unit
#print axioms PhiKeystone.metallic_carry_iff
#print axioms PhiKeystone.metallic_carry_cleared_iff
#print axioms PhiKeystone.ZPhi.mul_coords
#print axioms PhiKeystone.ZPhi.N_mul
#print axioms PhiKeystone.ZPhi.phi_norm
#print axioms PhiKeystone.ZPhi.phi_unit
#print axioms PhiKeystone.ZPhi.phi_carry
#print axioms PhiKeystone.ZPhi.phi_carry_cleared
#print axioms PhiKeystone.ZPhi.div_phi
#print axioms PhiKeystone.ZPhi.mul_div_phi
#print axioms PhiKeystone.ZPhi.div_mul_phi
#print axioms PhiKeystone.ZPhi.norm_phi_pow
#print axioms PhiKeystone.ZPhi.ico_radius_sq
#print axioms PhiKeystone.F_add
#print axioms PhiKeystone.F_bounds
#print axioms PhiKeystone.F_ne_zero
#print axioms PhiKeystone.phi_pow_succ
#print axioms PhiKeystone.phi_pow
#print axioms PhiKeystone.cassini_succ
#print axioms PhiKeystone.cassini
#print axioms PhiKeystone.r_zero
#print axioms PhiKeystone.r_step
#print axioms PhiKeystone.ladder_difference
#print axioms PhiKeystone.wrong_sign_at_one
#print axioms PhiKeystone.ladder_cell_step
#print axioms PhiKeystone.conjugate_product
#print axioms PhiKeystone.ladder_error
#print axioms PhiKeystone.error_equality_at_one
#print axioms PhiKeystone.square_mod_five
#print axioms PhiKeystone.norm_mod_five
#print axioms PhiKeystone.no_norm_two_or_three
#print axioms PhiKeystone.phi_relation
#print axioms PhiKeystone.phi_gap
#print axioms PhiKeystone.ico_signed
#print axioms PhiKeystone.v120_doubled
#print axioms PhiKeystone.v120_no_half
#print axioms PhiKeystone.v120_no_integral_root
#print axioms PhiKeystone.ramified_five
#print axioms PhiKeystone.schur10_row
#print axioms PhiKeystone.metallic_residual
#print axioms PhiKeystone.metallic_fourth_residual
#print axioms PhiKeystone.metallic_mixed_residual
#print axioms PhiKeystone.metallic_fourth_iff
#print axioms PhiKeystone.ico_mixed_fourth
#print axioms PhiKeystone.ico_fourth
#print axioms PhiKeystone.ico_sixth_defect
#print axioms PhiKeystone.ico_sixth_fails
