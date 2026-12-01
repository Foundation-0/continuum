/-
VerifyAxioms.lean
Live Lean 4.36.0 axiom audit covering EVERY exported theorem across all six
SchurSteklov modules. Permitted axioms: [propext, Quot.sound] ONLY
(0 sorryAx, 0 Classical.choice, 0 Lean.ofReduceBool / Lean.trustCompiler).
-/

import SchurSteklov
import SchurSteklov.PolyIdentity
import SchurSteklov.ConcreteRings
import SchurSteklov.GaloisDescent
import SchurSteklov.SteklovEnvelope
import SchurSteklov.AquariusA2
import SchurSteklov.TaylorJet7A12

-- Module: SchurSteklov.PolyIdentity (66 exported theorems)
#print axioms SchurSteklov.PolyIdentity.add_zero
#print axioms SchurSteklov.PolyIdentity.mul_one
#print axioms SchurSteklov.PolyIdentity.right_distrib
#print axioms SchurSteklov.PolyIdentity.neg_add
#print axioms SchurSteklov.PolyIdentity.add_left_cancel
#print axioms SchurSteklov.PolyIdentity.add_four
#print axioms SchurSteklov.PolyIdentity.mul_zero
#print axioms SchurSteklov.PolyIdentity.zero_mul
#print axioms SchurSteklov.PolyIdentity.neg_unique
#print axioms SchurSteklov.PolyIdentity.neg_zero
#print axioms SchurSteklov.PolyIdentity.neg_neg
#print axioms SchurSteklov.PolyIdentity.neg_add_distrib
#print axioms SchurSteklov.PolyIdentity.mul_neg
#print axioms SchurSteklov.PolyIdentity.neg_mul
#print axioms SchurSteklov.PolyIdentity.mul_rsub
#print axioms SchurSteklov.PolyIdentity.rsub_mul
#print axioms SchurSteklov.PolyIdentity.ofNat_add
#print axioms SchurSteklov.PolyIdentity.ofNat_mul
#print axioms SchurSteklov.PolyIdentity.ofInt_zero
#print axioms SchurSteklov.PolyIdentity.ofInt_one
#print axioms SchurSteklov.PolyIdentity.ofInt_add
#print axioms SchurSteklov.PolyIdentity.ofInt_neg
#print axioms SchurSteklov.PolyIdentity.ofInt_sub
#print axioms SchurSteklov.PolyIdentity.ofInt_mul
#print axioms SchurSteklov.PolyIdentity.rpow_add
#print axioms SchurSteklov.PolyIdentity.rpow_mul
#print axioms SchurSteklov.PolyIdentity.mul_rpow
#print axioms SchurSteklov.PolyIdentity.rpow_one_base
#print axioms SchurSteklov.PolyIdentity.rsum_add
#print axioms SchurSteklov.PolyIdentity.rsum_mul_left
#print axioms SchurSteklov.PolyIdentity.rsum_mul_right
#print axioms SchurSteklov.PolyIdentity.rsum_zero
#print axioms SchurSteklov.PolyIdentity.rsum_const
#print axioms SchurSteklov.PolyIdentity.rsum_congr
#print axioms SchurSteklov.PolyIdentity.rsum_swap
#print axioms SchurSteklov.PolyIdentity.geom_sum_mul
#print axioms SchurSteklov.PolyIdentity.lin_geom_sum_mul
#print axioms SchurSteklov.PolyIdentity.evalPoly5_add
#print axioms SchurSteklov.PolyIdentity.evalPoly5_shift
#print axioms SchurSteklov.PolyIdentity.one_sub_sq
#print axioms SchurSteklov.PolyIdentity.one_sub_sq_mul_const_xM
#print axioms SchurSteklov.PolyIdentity.one_sub_mul_one_sub_xM
#print axioms SchurSteklov.PolyIdentity.odd_ring_step_aux
#print axioms SchurSteklov.PolyIdentity.odd_ring_poly_identity
#print axioms SchurSteklov.PolyIdentity.odd_ring_root_eval
#print axioms SchurSteklov.PolyIdentity.schur_step_aux
#print axioms SchurSteklov.PolyIdentity.schur_poly_identity
#print axioms SchurSteklov.PolyIdentity.schur_root_eval
#print axioms SchurSteklov.PolyIdentity.isum_eq_rsum
#print axioms SchurSteklov.PolyIdentity.isum_lin
#print axioms SchurSteklov.PolyIdentity.faulhaber_m_sub_m_sum
#print axioms SchurSteklov.PolyIdentity.all_even_n_schur_eigenvalue_identity
#print axioms SchurSteklov.PolyIdentity.all_even_n_schur_diag_formula
#print axioms SchurSteklov.PolyIdentity.root_geom_sum_zero
#print axioms SchurSteklov.PolyIdentity.coupling_eq_odd_ring_poly_c
#print axioms SchurSteklov.PolyIdentity.coupling_eq_odd_ring_poly
#print axioms SchurSteklov.PolyIdentity.rsum_delta
#print axioms SchurSteklov.PolyIdentity.rsum_split
#print axioms SchurSteklov.PolyIdentity.rsum_rev
#print axioms SchurSteklov.PolyIdentity.rsum_reindex_sub
#print axioms SchurSteklov.PolyIdentity.all_even_n_csc_sum_rule_and_dft
#print axioms SchurSteklov.PolyIdentity.all_even_n_sum_rule_and_eigenvalues
#print axioms SchurSteklov.PolyIdentity.schur_block_solve
#print axioms SchurSteklov.PolyIdentity.clearedSchurMat_eq_circulant
#print axioms SchurSteklov.PolyIdentity.all_even_n_schur_entry_closed_form
#print axioms SchurSteklov.PolyIdentity.nonvacuity_poly_identity

-- Module: SchurSteklov.ConcreteRings (27 exported theorems)
#print axioms SchurSteklov.ConcreteRings.ZQuad.ext
#print axioms SchurSteklov.ConcreteRings.cancel_of_scaled_inv
#print axioms SchurSteklov.ConcreteRings.cancel_eq_of_zero_cancel
#print axioms SchurSteklov.ConcreteRings.intCRing_ofNat
#print axioms SchurSteklov.ConcreteRings.intCRing_torsion_free
#print axioms SchurSteklov.ConcreteRings.zSqrtCRing_ofNat
#print axioms SchurSteklov.ConcreteRings.zSqrtCRing_torsion_free
#print axioms SchurSteklov.ConcreteRings.zCyc6CRing_ofNat
#print axioms SchurSteklov.ConcreteRings.zCyc6CRing_torsion_free
#print axioms SchurSteklov.ConcreteRings.zCyc8CRing_ofNat
#print axioms SchurSteklov.ConcreteRings.zCyc8CRing_torsion_free
#print axioms SchurSteklov.ConcreteRings.zCyc12CRing_ofNat
#print axioms SchurSteklov.ConcreteRings.zCyc12CRing_torsion_free
#print axioms SchurSteklov.ConcreteRings.zCyc10CRing_ofNat
#print axioms SchurSteklov.ConcreteRings.zCyc10CRing_torsion_free
#print axioms SchurSteklov.ConcreteRings.derived_hr_cancel
#print axioms SchurSteklov.ConcreteRings.concrete_sum_rule_instances
#print axioms SchurSteklov.ConcreteRings.embed_sqrt_ring_homs
#print axioms SchurSteklov.ConcreteRings.ring_n2_exact
#print axioms SchurSteklov.ConcreteRings.ring_n4_exact
#print axioms SchurSteklov.ConcreteRings.ring_n6_exact
#print axioms SchurSteklov.ConcreteRings.ring_n8_galois_descent
#print axioms SchurSteklov.ConcreteRings.ring_n12_A12_odd_spectrum
#print axioms SchurSteklov.ConcreteRings.ring_n12_galois_descent
#print axioms SchurSteklov.ConcreteRings.ring_n12_schur_eigenbasis
#print axioms SchurSteklov.ConcreteRings.ring_n10_galois_obstruction
#print axioms SchurSteklov.ConcreteRings.nonvacuity_concrete_rings

-- Module: SchurSteklov.GaloisDescent (28 exported theorems)
#print axioms SchurSteklov.GaloisDescent.ipow_natAbs
#print axioms SchurSteklov.GaloisDescent.ipow_one
#print axioms SchurSteklov.GaloisDescent.chebHom_sub_pow_dvd
#print axioms SchurSteklov.GaloisDescent.coprime_pow_left
#print axioms SchurSteklov.GaloisDescent.cheb_root_is_integer
#print axioms SchurSteklov.GaloisDescent.cheb_step
#print axioms SchurSteklov.GaloisDescent.cheb_strict_mono_ge_three
#print axioms SchurSteklov.GaloisDescent.cheb_ge_three_of_ge_three
#print axioms SchurSteklov.GaloisDescent.cheb_neg
#print axioms SchurSteklov.GaloisDescent.cheb_ne_two_of_le_neg_three
#print axioms SchurSteklov.GaloisDescent.cheb_small_values
#print axioms SchurSteklov.GaloisDescent.niven_chebyshev_finiteness
#print axioms SchurSteklov.GaloisDescent.galois_descent_iff_1_2_3_4_6
#print axioms SchurSteklov.GaloisDescent.galois_descent_even_n_max_12
#print axioms SchurSteklov.GaloisDescent.strict_galois_descent_iff_8_or_12
#print axioms SchurSteklov.GaloisDescent.schur_entry_s1_rational_forces_2_3_4_6
#print axioms SchurSteklov.GaloisDescent.chebCRing_unit_sum
#print axioms SchurSteklov.GaloisDescent.chebCRing_of_rational
#print axioms SchurSteklov.GaloisDescent.ofInt_injective_of_torsion_free
#print axioms SchurSteklov.GaloisDescent.rational_lowest_terms
#print axioms SchurSteklov.GaloisDescent.unit_sum_exact_cheb_order_of_rational
#print axioms SchurSteklov.GaloisDescent.one_sub_mul_one_add
#print axioms SchurSteklov.GaloisDescent.unit_sum_int_of_order_1_2_3_4_6
#print axioms SchurSteklov.GaloisDescent.zeta_prim_cancel
#print axioms SchurSteklov.GaloisDescent.schur_matrix_rational_iff_1_2_3_4_6
#print axioms SchurSteklov.GaloisDescent.odd_ring_couplings_rational_iff_1_2_3
#print axioms SchurSteklov.GaloisDescent.strict_schur_galois_descent_iff_8_or_12
#print axioms SchurSteklov.GaloisDescent.nonvacuity_galois_descent

-- Module: SchurSteklov.SteklovEnvelope (31 exported theorems)
#print axioms SchurSteklov.SteklovEnvelope.sq_nonneg
#print axioms SchurSteklov.SteklovEnvelope.qle_refl
#print axioms SchurSteklov.SteklovEnvelope.qle_trans
#print axioms SchurSteklov.SteklovEnvelope.qlt_of_le_of_lt
#print axioms SchurSteklov.SteklovEnvelope.qlt_of_lt_of_le
#print axioms SchurSteklov.SteklovEnvelope.qeq_symm
#print axioms SchurSteklov.SteklovEnvelope.qeq_trans
#print axioms SchurSteklov.SteklovEnvelope.qeq_add_compat
#print axioms SchurSteklov.SteklovEnvelope.qlt_add_compat
#print axioms SchurSteklov.SteklovEnvelope.qle_mul_pos_left
#print axioms SchurSteklov.SteklovEnvelope.qle_mul_left_comm
#print axioms SchurSteklov.SteklovEnvelope.qsum_lt_of_pointwise
#print axioms SchurSteklov.SteklovEnvelope.qsum_eq_congr
#print axioms SchurSteklov.SteklovEnvelope.qsum_add_const_one
#print axioms SchurSteklov.SteklovEnvelope.defect_lower_poly_id
#print axioms SchurSteklov.SteklovEnvelope.steklov_defect_ratio_sandwich
#print axioms SchurSteklov.SteklovEnvelope.steklov_riesz_archimedes_sandwich
#print axioms SchurSteklov.SteklovEnvelope.steklov_schur_symbol_convergence
#print axioms SchurSteklov.SteklovEnvelope.piSqOver8_eq_archimedes
#print axioms SchurSteklov.SteklovEnvelope.qle_add_compat
#print axioms SchurSteklov.SteklovEnvelope.qadd_assoc_le
#print axioms SchurSteklov.SteklovEnvelope.qlt_of_add_right_lt
#print axioms SchurSteklov.SteklovEnvelope.oddBasel_step_upper
#print axioms SchurSteklov.SteklovEnvelope.oddBasel_step_lower
#print axioms SchurSteklov.SteklovEnvelope.oddBasel_telescoping_envelope
#print axioms SchurSteklov.SteklovEnvelope.oddBasel_base3_exact
#print axioms SchurSteklov.SteklovEnvelope.euler_odd_basel_archimedes_sandwich_all_K
#print axioms SchurSteklov.SteklovEnvelope.euler_odd_basel_archimedes_asymptotic_bracket
#print axioms SchurSteklov.SteklovEnvelope.euler_odd_basel_sandwich_from_sum_rule
#print axioms SchurSteklov.SteklovEnvelope.euler_odd_basel_order_lemma_n4_instance
#print axioms SchurSteklov.SteklovEnvelope.nonvacuity_steklov_envelope

-- Module: SchurSteklov.AquariusA2 (10 exported theorems)
#print axioms SchurSteklov.AquariusA2.qeq_zero_iff
#print axioms SchurSteklov.AquariusA2.qmul_eq_zero_iff
#print axioms SchurSteklov.AquariusA2.qsub_eq_zero_iff
#print axioms SchurSteklov.AquariusA2.sq_eq_zero_of_u_eq_one
#print axioms SchurSteklov.AquariusA2.a2_u1_counterexample
#print axioms SchurSteklov.AquariusA2.a2_u1_counterexample_witness
#print axioms SchurSteklov.AquariusA2.a2_repaired_interior_iff
#print axioms SchurSteklov.AquariusA2.seq_on_boundary
#print axioms SchurSteklov.AquariusA2.a2_repaired_continuity_at_u1
#print axioms SchurSteklov.AquariusA2.nonvacuity_aquarius_a2

-- Module: SchurSteklov.TaylorJet7A12 (68 exported theorems)
#print axioms SchurSteklov.TaylorJet7A12.Ser7.ext
#print axioms SchurSteklov.TaylorJet7A12.sadd_comm
#print axioms SchurSteklov.TaylorJet7A12.sadd_assoc
#print axioms SchurSteklov.TaylorJet7A12.szero_add
#print axioms SchurSteklov.TaylorJet7A12.sadd_sneg
#print axioms SchurSteklov.TaylorJet7A12.smul_comm
#print axioms SchurSteklov.TaylorJet7A12.smul_assoc
#print axioms SchurSteklov.TaylorJet7A12.sone_mul
#print axioms SchurSteklov.TaylorJet7A12.smul_sone
#print axioms SchurSteklov.TaylorJet7A12.smul_szero
#print axioms SchurSteklov.TaylorJet7A12.szero_smul
#print axioms SchurSteklov.TaylorJet7A12.smul_sadd_distrib
#print axioms SchurSteklov.TaylorJet7A12.sadd_smul_distrib
#print axioms SchurSteklov.TaylorJet7A12.sscale_eq_smul
#print axioms SchurSteklov.TaylorJet7A12.sscale_smul_left
#print axioms SchurSteklov.TaylorJet7A12.sscale_smul_right
#print axioms SchurSteklov.TaylorJet7A12.sconst_eq_sscale
#print axioms SchurSteklov.TaylorJet7A12.nilpotent4_of_c0_c1_zero
#print axioms SchurSteklov.TaylorJet7A12.inv_sqrt_1_minus_of_nilp4
#print axioms SchurSteklov.TaylorJet7A12.inv_sqrt_1_minus_ser7_exact
#print axioms SchurSteklov.TaylorJet7A12.half_zero
#print axioms SchurSteklov.TaylorJet7A12.half_add
#print axioms SchurSteklov.TaylorJet7A12.half_neg
#print axioms SchurSteklov.TaylorJet7A12.D_half
#print axioms SchurSteklov.TaylorJet7A12.ev0_half
#print axioms SchurSteklov.TaylorJet7A12.D_rsub
#print axioms SchurSteklov.TaylorJet7A12.I_rsub
#print axioms SchurSteklov.TaylorJet7A12.D_const_mul
#print axioms SchurSteklov.TaylorJet7A12.I_const_mul
#print axioms SchurSteklov.TaylorJet7A12.eq_zero_of_D_zero_ev0_zero
#print axioms SchurSteklov.TaylorJet7A12.eq_I_of_D_eq_ev0_zero
#print axioms SchurSteklov.TaylorJet7A12.Jet7.ext
#print axioms SchurSteklov.TaylorJet7A12.jinvSqrt_of_order4
#print axioms SchurSteklov.TaylorJet7A12.jetEq_full
#print axioms SchurSteklov.TaylorJet7A12.list_eq_of_zip_eq
#print axioms SchurSteklov.TaylorJet7A12.stateEq_full
#print axioms SchurSteklov.TaylorJet7A12.jetEq_add
#print axioms SchurSteklov.TaylorJet7A12.jetEq_sub
#print axioms SchurSteklov.TaylorJet7A12.jetEq_scale
#print axioms SchurSteklov.TaylorJet7A12.jetEq_half
#print axioms SchurSteklov.TaylorJet7A12.jetEq_int
#print axioms SchurSteklov.TaylorJet7A12.jetEq_mul
#print axioms SchurSteklov.TaylorJet7A12.jetEq_mul_shift
#print axioms SchurSteklov.TaylorJet7A12.jetEq_shift1
#print axioms SchurSteklov.TaylorJet7A12.jetEq_shift2
#print axioms SchurSteklov.TaylorJet7A12.jetEq_mono
#print axioms SchurSteklov.TaylorJet7A12.jetEq_jlistSum
#print axioms SchurSteklov.TaylorJet7A12.a12PicardStep_contractive
#print axioms SchurSteklov.TaylorJet7A12.a12PicardStep_preserves_lengths
#print axioms SchurSteklov.TaylorJet7A12.iterN_lengths
#print axioms SchurSteklov.TaylorJet7A12.a12PicardStep_init_eq0
#print axioms SchurSteklov.TaylorJet7A12.a12a_ode_fixed_point_7jet
#print axioms SchurSteklov.TaylorJet7A12.bath_energy_derived_orders_0_1_2
#print axioms SchurSteklov.TaylorJet7A12.bath_force_c0
#print axioms SchurSteklov.TaylorJet7A12.a12a_derived_7jet_expansion
#print axioms SchurSteklov.TaylorJet7A12.a12a_derived_quartic_isolation
#print axioms SchurSteklov.TaylorJet7A12.a12a_derived_unshifted_bath_and_ell_tangent
#print axioms SchurSteklov.TaylorJet7A12.QRed.ext_val
#print axioms SchurSteklov.TaylorJet7A12.mkQRed_cross
#print axioms SchurSteklov.TaylorJet7A12.mkQRed_eq_iff
#print axioms SchurSteklov.TaylorJet7A12.mkQRed_self
#print axioms SchurSteklov.TaylorJet7A12.qredAdd_mk
#print axioms SchurSteklov.TaylorJet7A12.qredMul_mk
#print axioms SchurSteklov.TaylorJet7A12.rsum_cauchy_assoc
#print axioms SchurSteklov.TaylorJet7A12.qsConst_isConst
#print axioms SchurSteklov.TaylorJet7A12.concreteParamsA_const
#print axioms SchurSteklov.TaylorJet7A12.a12a_concrete_qseries_instance
#print axioms SchurSteklov.TaylorJet7A12.nonvacuity_taylor_jet7_a12
