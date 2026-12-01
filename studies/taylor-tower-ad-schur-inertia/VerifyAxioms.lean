/-
TaylorAD live axiom audit: Challenge-spec bridges plus one print-axioms line per
comparator theorem. Permitted axioms are propext and Quot.sound only.
-/

import TaylorAD
import TaylorAD.Challenge
import TaylorAD.TaylorRing
import TaylorAD.RecipPow
import TaylorAD.GuwHessian
import TaylorAD.SchurInertia
import TaylorAD.EpochRegion

theorem bridge_polarization_spec (a b c : Int) :
    TaylorAD.Challenge.polarizationSpec a b c := by
  have hpol := TaylorAD.GuwHessian.hessian_polarization_q a b c
  simp only [TaylorAD.Challenge.polarizationSpec, TaylorAD.Challenge.quadDirC2Spec,
    TaylorAD.GuwHessian.dirD2, TaylorAD.GuwHessian.quadDirC2,
    TaylorAD.GuwHessian.hessOffDiag, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_comm, Int.mul_left_comm] at *
  omega

theorem bridge_recip_spec (w0 w1 w2 : Int) :
    TaylorAD.Challenge.recipClearedSpec w0 w1 w2 := by
  intro _hw
  have h1 := TaylorAD.RecipPow.recip_recurrence_c1 (w0, w1, w2)
  have h2 := TaylorAD.RecipPow.recip_recurrence_c2 (w0, w1, w2)
  simp only [TaylorAD.RecipPow.recipNumer] at h1 h2
  refine ⟨?_, ?_⟩ <;>
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm,
      Int.mul_left_comm] at * <;>
    omega

theorem bridge_schur2_spec (a b c : Int) :
    TaylorAD.Challenge.schur2Spec a b c := by
  intro h x1 x2
  have hpsd := TaylorAD.SchurInertia.schur2_psd a b c x1 x2 h.1 h.2
  have heq : TaylorAD.Challenge.quadForm2Spec a b c x1 x2 =
      TaylorAD.SchurInertia.quadForm2 a b c x1 x2 := by
    simp only [TaylorAD.Challenge.quadForm2Spec, TaylorAD.SchurInertia.quadForm2,
      Int.mul_comm, Int.mul_left_comm]
    omega
  rw [heq]
  exact hpsd

theorem bridge_epoch_spec (issued : List Nat) (next : Nat) :
    TaylorAD.Challenge.epochNeverIssuedSpec issued next :=
  fun h => TaylorAD.EpochRegion.fresh_epoch_not_issued issued next h

theorem bridge_hessian_schur_spec (a b c : Int) :
    TaylorAD.Challenge.hessianSchurSpec a b c := by
  intro h x y
  have hbr := TaylorAD.SchurInertia.hessian_schur_psd_bridge a b c x y h.1 h.2
  have e1 : TaylorAD.Challenge.quadDirC2Spec a b c x y =
      TaylorAD.SchurInertia.quadForm2 a b c x y := by
    simp only [TaylorAD.Challenge.quadDirC2Spec, TaylorAD.SchurInertia.quadForm2,
      Int.mul_assoc]
    omega
  rw [e1, ← TaylorAD.SchurInertia.dirD2_eq_two_quad]
  exact hbr

theorem bridge_hessian_schur_obstruction_spec (a b c : Int) :
    TaylorAD.Challenge.hessianSchurObstructionSpec a b c := by
  intro h
  have hbr := TaylorAD.SchurInertia.hessian_schur_obstruction_bridge a b c h.1 h.2
  have e1 : TaylorAD.Challenge.quadDirC2Spec a b c (-b) a =
      TaylorAD.SchurInertia.quadForm2 a b c (-b) a := by
    simp only [TaylorAD.Challenge.quadDirC2Spec, TaylorAD.SchurInertia.quadForm2,
      Int.mul_assoc]
    omega
  rw [e1, ← TaylorAD.SchurInertia.dirD2_eq_two_quad]
  exact hbr

#print axioms TaylorAD.TaylorRing.sadd_comm
#print axioms TaylorAD.TaylorRing.sadd_assoc
#print axioms TaylorAD.TaylorRing.szero_add
#print axioms TaylorAD.TaylorRing.sadd_sneg
#print axioms TaylorAD.TaylorRing.smul_comm
#print axioms TaylorAD.TaylorRing.smul_assoc
#print axioms TaylorAD.TaylorRing.smul_sadd_distrib
#print axioms TaylorAD.TaylorRing.sone_mul
#print axioms TaylorAD.TaylorRing.seed_mul_seed_c1
#print axioms TaylorAD.TaylorRing.cauchy_coeff_zero
#print axioms TaylorAD.TaylorRing.cauchy_coeff_one
#print axioms TaylorAD.TaylorRing.cauchy_coeff_two
#print axioms TaylorAD.TaylorRing.nonvacuity_taylor_ring
#print axioms TaylorAD.RecipPow.recip_cleared_identity
#print axioms TaylorAD.RecipPow.recip_recurrence_c0
#print axioms TaylorAD.RecipPow.recip_recurrence_c1
#print axioms TaylorAD.RecipPow.recip_recurrence_c2
#print axioms TaylorAD.RecipPow.recip_unique_c0
#print axioms TaylorAD.RecipPow.recip_unique_c1
#print axioms TaylorAD.RecipPow.recip_unique
#print axioms TaylorAD.RecipPow.div_cleared_identity
#print axioms TaylorAD.RecipPow.spow_one
#print axioms TaylorAD.RecipPow.seed_pow_two_deriv
#print axioms TaylorAD.RecipPow.seed_pow_three_deriv
#print axioms TaylorAD.RecipPow.seed_pow_two_second
#print axioms TaylorAD.RecipPow.nonvacuity_recip_pow
#print axioms TaylorAD.GuwHessian.quad_eval_c0
#print axioms TaylorAD.GuwHessian.quad_eval_c1
#print axioms TaylorAD.GuwHessian.quad_eval_c2
#print axioms TaylorAD.GuwHessian.quad_eval_second_deriv
#print axioms TaylorAD.GuwHessian.dirD2_e1
#print axioms TaylorAD.GuwHessian.dirD2_e2
#print axioms TaylorAD.GuwHessian.hessian_polarization_q
#print axioms TaylorAD.GuwHessian.hessian_polarization_series
#print axioms TaylorAD.GuwHessian.quadDirC2_swap
#print axioms TaylorAD.GuwHessian.nonvacuity_guw_hessian
#print axioms TaylorAD.SchurInertia.sq_nonneg
#print axioms TaylorAD.SchurInertia.nonneg_of_pos_mul_nonneg
#print axioms TaylorAD.SchurInertia.schur2_sos_identity
#print axioms TaylorAD.SchurInertia.schur2_psd
#print axioms TaylorAD.SchurInertia.schur2_obstruction
#print axioms TaylorAD.SchurInertia.det3_leading_minor_eval
#print axioms TaylorAD.SchurInertia.dirD2_eq_two_quad
#print axioms TaylorAD.SchurInertia.hessian_schur_psd_bridge
#print axioms TaylorAD.SchurInertia.hessian_schur_obstruction_bridge
#print axioms TaylorAD.SchurInertia.nonvacuity_schur_inertia
#print axioms TaylorAD.EpochRegion.combine_same_epoch_live
#print axioms TaylorAD.EpochRegion.combine_diff_epoch_none
#print axioms TaylorAD.EpochRegion.combine_not_live_none
#print axioms TaylorAD.EpochRegion.fresh_epoch_not_issued
#print axioms TaylorAD.EpochRegion.issued_ne_fresh
#print axioms TaylorAD.EpochRegion.issue_epoch_preserves_bound
#print axioms TaylorAD.EpochRegion.issue_epoch_next_not_issued
#print axioms TaylorAD.EpochRegion.useOk_of_mem
#print axioms TaylorAD.EpochRegion.useOk_false_of_not_mem
#print axioms TaylorAD.EpochRegion.strictInc_head_lt
#print axioms TaylorAD.EpochRegion.nonvacuity_epoch_region
#print axioms bridge_polarization_spec
#print axioms bridge_recip_spec
#print axioms bridge_schur2_spec
#print axioms bridge_epoch_spec
#print axioms bridge_hessian_schur_spec
#print axioms bridge_hessian_schur_obstruction_spec
