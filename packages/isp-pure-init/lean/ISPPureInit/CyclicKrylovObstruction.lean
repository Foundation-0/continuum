/-
SPDX-License-Identifier: Apache-2.0
ISPPureInit/CyclicKrylovObstruction.lean

Constructive Krylov subspace theory, cyclic-vector dichotomies, and non-normal
Jordan lattice collapse over RatQ:
  1. Constructive Krylov subspaces `K_m(T, v) = im [v | Tv | ... | T^{m-1}v]`,
     monotonicity, minimal-polynomial closure invariance, and cyclic-vector
     obstruction to proper invariant subspaces.
  2. Exact 2D determinant/adjugate, general 2D Cayley-Hamilton (`T^2 - tr(T)T
     + det(T)I = 0`), exact 2D cyclic-vector dichotomy (`IsCyclic T v <->
     det2 (krylovMat T v 2) != 0`), and constructive non-cyclic invariant witness.
  3. Exact 3D determinant/adjugate/cross-product, 3D companion/diagonal
     Cayley-Hamilton, exact 3D cyclic-vector dichotomy (`IsCyclic T v <->
     det3 (krylovMat T v 3) != 0`), and constructive cross-product non-cyclic
     proper invariant-subspace witness (`K_1` or `K_2`).
  4. Complete Jordan / Nilpotent Unichain Invariant Lattice Classification for
     `J_3`: every `J_3`-invariant subspace (`U : Subspace 3`) admits no 5th
     subspace outside the 4 nested subspaces `{0} < span{e_0} < span{e_0, e_1} < Q^3`
     (with the finitely-generated explicit disjunction corollary
     `jordan3_unichain_classification_fg`), `span{e_0}` admits no `J_3`-invariant
     complement, contrasted with normal diagonalizable operators having `2^n`
     (`8` for `n = 3`) pairwise distinct coordinate invariant subspaces.

Zero Mathlib, zero external packages, zero Float, zero Classical.choice.
Axioms <= {propext, Quot.sound}.
-/

import ISPPureInit.InvariantSubspaceLattice

namespace ISPPureInit

-- ============================================================================
-- 1. Constructive Krylov Subspace K_m(T, v)
-- ============================================================================

def iterVec {n : Nat} (T : Mat n n) (v : Vec n) : Nat → Vec n
  | 0 => v
  | k + 1 => matVec T (iterVec T v k)

theorem iterVec_zero {n : Nat} (T : Mat n n) (v : Vec n) : iterVec T v 0 = v := rfl

theorem iterVec_succ {n : Nat} (T : Mat n n) (v : Vec n) (k : Nat) :
    iterVec T v (k + 1) = matVec T (iterVec T v k) := rfl

theorem iterVec_eq_matPow {n : Nat} (T : Mat n n) (v : Vec n) (k : Nat) :
    iterVec T v k = matVec (matPow T k) v := by
  induction k with
  | zero =>
    unfold iterVec matPow
    exact (matVec_id v).symm
  | succ m ih =>
    unfold iterVec matPow
    rw [ih, matVec_matMul]

def krylovMat {n : Nat} (T : Mat n n) (v : Vec n) (m : Nat) : Mat n m :=
  fun i j => iterVec T v j.val i

def krylovSubspace {n : Nat} (T : Mat n n) (v : Vec n) (m : Nat) : Subspace n :=
  Subspace.im (krylovMat T v m)

def IsCyclic {n : Nat} (T : Mat n n) (v : Vec n) : Prop :=
  krylovSubspace T v n = Subspace.top n

theorem mem_krylovSubspace_iter {n : Nat} (T : Mat n n) (v : Vec n) {j m : Nat} (hj : j < m) :
    (krylovSubspace T v m).mem (iterVec T v j) := by
  refine ⟨stdBasis ⟨j, hj⟩, ?_⟩
  rw [matVec_stdBasis]
  rfl

theorem krylovSubspace_mono {n : Nat} (T : Mat n n) (v : Vec n) {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    Subspace.le (krylovSubspace T v m₁) (krylovSubspace T v m₂) := by
  intro w hw
  rcases hw with ⟨c, rfl⟩
  let c' : Vec m₂ := fun j => if h : j.val < m₁ then c ⟨j.val, h⟩ else 0
  refine ⟨c', ?_⟩
  funext i
  unfold matVec krylovMat
  have h1 : finSum m₂ (fun j : Fin m₂ => iterVec T v j.val i * c' j) =
      finSum m₂ (fun j : Fin m₂ => (fun k : Nat => if h : k < m₁ then iterVec T v k i * c ⟨k, h⟩ else 0) j.val) := by
    refine finSum_ext (fun j => ?_)
    by_cases hj : j.val < m₁
    · change iterVec T v j.val i * (if h : j.val < m₁ then c ⟨j.val, h⟩ else 0) =
        if h : j.val < m₁ then iterVec T v j.val i * c ⟨j.val, h⟩ else 0
      rw [dite_eq_left hj, dite_eq_left hj]
    · change iterVec T v j.val i * (if h : j.val < m₁ then c ⟨j.val, h⟩ else 0) =
        if h : j.val < m₁ then iterVec T v j.val i * c ⟨j.val, h⟩ else 0
      rw [dite_eq_right hj, dite_eq_right hj, RatQ.mul_zero]
  rw [h1]
  rw [← finSum_extend_zero m₁ m₂ hle
    (fun k => if h : k < m₁ then iterVec T v k i * c ⟨k, h⟩ else 0)
    (fun k hk => dite_eq_right (by omega))]
  refine finSum_ext (fun j => ?_)
  exact dite_eq_left j.isLt

theorem krylovSubspace_le_of_invariant {n : Nat} {T : Mat n n} {U : Subspace n}
    (hinv : IsInvariant T U) {v : Vec n} (hv : U.mem v) (m : Nat) :
    Subspace.le (krylovSubspace T v m) U := by
  have hcol : ∀ j : Fin m, U.mem (iterVec T v j.val) := by
    intro j
    rw [iterVec_eq_matPow]
    exact isInvariant_pow hinv j.val v hv
  have hspan : krylovSubspace T v m = Subspace.span (fun j : Fin m => iterVec T v j.val) := rfl
  rw [hspan]
  exact (Subspace.span_le_iff (fun j : Fin m => iterVec T v j.val) U).mpr hcol

theorem cyclic_not_in_proper_invariant {n : Nat} {T : Mat n n} {U : Subspace n} {v : Vec n}
    (hcyc : IsCyclic T v) (hinv : IsInvariant T U) (hv : U.mem v) :
    U = Subspace.top n := by
  apply Subspace.le_antisymm (Subspace.le_top U)
  have hle := krylovSubspace_le_of_invariant hinv hv n
  rw [hcyc] at hle
  exact hle

theorem krylovSubspace_invariant_of_closure {n : Nat} {T : Mat n n} {v : Vec n} {m : Nat}
    (hclose : (krylovSubspace T v m).mem (iterVec T v m)) :
    IsInvariant T (krylovSubspace T v m) := by
  have hspan : krylovSubspace T v m = Subspace.span (fun j : Fin m => iterVec T v j.val) := rfl
  rw [hspan, isInvariant_span_iff]
  intro j
  change (krylovSubspace T v m).mem (iterVec T v (j.val + 1))
  by_cases hj : j.val + 1 < m
  · exact mem_krylovSubspace_iter T v hj
  · have heq : j.val + 1 = m := by
      have := j.isLt
      omega
    rw [heq]
    exact hclose

-- ============================================================================
-- 2. Exact 2D Determinant, Adjugate, Cayley-Hamilton & Cyclic Dichotomy
-- ============================================================================

def det2 (A : Mat 2 2) : RatQ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

def tr2 (A : Mat 2 2) : RatQ :=
  A 0 0 + A 1 1

def adj2 (A : Mat 2 2) : Mat 2 2 :=
  mat2 (A 1 1) (-(A 0 1)) (-(A 1 0)) (A 0 0)

theorem mul_adj2 (A : Mat 2 2) : matMul A (adj2 A) = matScale (det2 A) matId := by
  funext i j
  rcases i with ⟨iv, hilt⟩
  rcases j with ⟨jv, hjlt⟩
  match iv, jv with
  | 0, 0 =>
    unfold matMul adj2 matScale det2 matId
    rw [finSum_two]
    change A 0 0 * A 1 1 + A 0 1 * (-(A 1 0)) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * 1
    rw [RatQ.mul_neg, RatQ.mul_one, ← RatQ.sub_eq_add_neg]
  | 0, 1 =>
    unfold matMul adj2 matScale det2 matId
    rw [finSum_two]
    change A 0 0 * (-(A 0 1)) + A 0 1 * A 0 0 = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * 0
    rw [RatQ.mul_neg, RatQ.mul_comm (A 0 1) (A 0 0), RatQ.neg_add_cancel, RatQ.mul_zero]
  | 1, 0 =>
    unfold matMul adj2 matScale det2 matId
    rw [finSum_two]
    change A 1 0 * A 1 1 + A 1 1 * (-(A 1 0)) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * 0
    rw [RatQ.mul_neg, RatQ.mul_comm (A 1 1) (A 1 0), RatQ.add_neg_cancel, RatQ.mul_zero]
  | 1, 1 =>
    unfold matMul adj2 matScale det2 matId
    rw [finSum_two]
    change A 1 0 * (-(A 0 1)) + A 1 1 * A 0 0 = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * 1
    rw [RatQ.mul_neg, RatQ.mul_one, RatQ.mul_comm (A 1 0) (A 0 1), RatQ.mul_comm (A 1 1) (A 0 0),
      RatQ.add_comm, RatQ.sub_eq_add_neg]
  | _ + 2, _ => omega
  | _, _ + 2 => omega

theorem det2_id : det2 matId = 1 := by
  unfold det2 matId
  change (1 : RatQ) * 1 - 0 * 0 = 1
  rw [RatQ.one_mul, RatQ.zero_mul, RatQ.sub_zero]

theorem rat_sub_cancel_mid (a b c : RatQ) : (a + b) - (b + c) = a - c := by
  rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_assoc,
    ← RatQ.add_assoc b (-b), RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]

theorem rat_sub_same_right (a b c : RatQ) : (a + c) - (b + c) = a - b := by
  rw [RatQ.add_comm a c, RatQ.add_comm b c, RatQ.sub_eq_add_neg, RatQ.neg_add,
    RatQ.add_assoc, RatQ.add_left_comm a (-c), ← RatQ.add_assoc c (-c),
    RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]

theorem rat_cancel_outer (a b c : RatQ) :
    (a + (-b)) + (c + (-a)) = c + (-b) := by
  rw [RatQ.add_comm a (-b), RatQ.add_assoc (-b) a, RatQ.add_comm c (-a),
    ← RatQ.add_assoc a (-a), RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_comm (-b) c]

theorem rat_cancel_pair2 (a b : RatQ) : a + (b + ((-b) + (-a))) = 0 := by
  rw [← RatQ.add_assoc b (-b), RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_neg_cancel]

theorem cayley_hamilton_2 (T : Mat 2 2) :
    matAdd (matSub (matMul T T) (matScale (tr2 T) T)) (matScale (det2 T) matId) = matZero := by
  funext i j
  rcases i with ⟨iv, hilt⟩
  rcases j with ⟨jv, hjlt⟩
  match iv, jv with
  | 0, 0 =>
    unfold matAdd matSub matMul matScale tr2 det2 matId matZero
    rw [finSum_two]
    change ((T 0 0 * T 0 0 + T 0 1 * T 1 0) - (T 0 0 + T 1 1) * T 0 0) +
        (T 0 0 * T 1 1 - T 0 1 * T 1 0) * 1 = 0
    rw [RatQ.right_distrib, RatQ.mul_one]
    rw [RatQ.sub_eq_add_neg, RatQ.neg_add]
    rw [RatQ.add_assoc (T 0 0 * T 0 0), RatQ.add_left_comm (T 0 1 * T 1 0) (-(T 0 0 * T 0 0)),
      ← RatQ.add_assoc (T 0 0 * T 0 0), RatQ.add_neg_cancel, RatQ.zero_add]
    rw [RatQ.sub_eq_add_neg, RatQ.mul_comm (T 1 1) (T 0 0)]
    rw [RatQ.add_assoc, RatQ.add_left_comm (-(T 0 0 * T 1 1)) (T 0 0 * T 1 1)]
    exact rat_cancel_pair2 (T 0 1 * T 1 0) (T 0 0 * T 1 1)
  | 0, 1 =>
    unfold matAdd matSub matMul matScale tr2 det2 matId matZero
    rw [finSum_two]
    change ((T 0 0 * T 0 1 + T 0 1 * T 1 1) - (T 0 0 + T 1 1) * T 0 1) +
        (T 0 0 * T 1 1 - T 0 1 * T 1 0) * 0 = 0
    rw [RatQ.mul_zero, RatQ.add_zero, RatQ.right_distrib, RatQ.mul_comm (T 1 1) (T 0 1),
      RatQ.sub_self]
  | 1, 0 =>
    unfold matAdd matSub matMul matScale tr2 det2 matId matZero
    rw [finSum_two]
    change ((T 1 0 * T 0 0 + T 1 1 * T 1 0) - (T 0 0 + T 1 1) * T 1 0) +
        (T 0 0 * T 1 1 - T 0 1 * T 1 0) * 0 = 0
    rw [RatQ.mul_zero, RatQ.add_zero, RatQ.right_distrib, RatQ.mul_comm (T 0 0) (T 1 0),
      RatQ.sub_self]
  | 1, 1 =>
    unfold matAdd matSub matMul matScale tr2 det2 matId matZero
    rw [finSum_two]
    change ((T 1 0 * T 0 1 + T 1 1 * T 1 1) - (T 0 0 + T 1 1) * T 1 1) +
        (T 0 0 * T 1 1 - T 0 1 * T 1 0) * 1 = 0
    rw [RatQ.right_distrib, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.neg_add]
    rw [RatQ.add_comm (T 1 0 * T 0 1) (T 1 1 * T 1 1), RatQ.add_comm (-(T 0 0 * T 1 1))]
    rw [RatQ.add_assoc (T 1 1 * T 1 1), RatQ.add_left_comm (T 1 0 * T 0 1) (-(T 1 1 * T 1 1)),
      ← RatQ.add_assoc (T 1 1 * T 1 1), RatQ.add_neg_cancel, RatQ.zero_add]
    rw [RatQ.sub_eq_add_neg, RatQ.mul_comm (T 1 0) (T 0 1)]
    rw [RatQ.add_assoc, RatQ.add_left_comm (-(T 0 0 * T 1 1)) (T 0 0 * T 1 1)]
    exact rat_cancel_pair2 (T 0 1 * T 1 0) (T 0 0 * T 1 1)
  | _ + 2, _ => omega
  | _, _ + 2 => omega

theorem det2_ne_zero_of_surjective (K : Mat 2 2) (hsurj : Subspace.im K = Subspace.top 2) :
    det2 K ≠ 0 := by
  intro hdet
  have h00_11 : K 0 0 * K 1 1 = K 0 1 * K 1 0 := RatQ.eq_of_sub_eq_zero hdet
  by_cases hrow0 : K 0 0 = 0 ∧ K 0 1 = 0
  · have he0 : (Subspace.im K).mem (stdBasis 0) := by
      rw [hsurj]
      trivial
    rcases he0 with ⟨x, hx⟩
    have h0 := congrFun hx 0
    unfold matVec stdBasis at h0
    rw [finSum_two] at h0
    change K 0 0 * x 0 + K 0 1 * x 1 = 1 at h0
    rw [hrow0.1, hrow0.2, RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero] at h0
    exact RatQ.one_ne_zero h0.symm
  · let n : Vec 2 := vec2 (-(K 1 0)) (K 0 0)
    by_cases hn0 : K 0 0 = 0
    · have h01 : K 0 1 ≠ 0 := fun hz => hrow0 ⟨hn0, hz⟩
      have h10 : K 1 0 = 0 := by
        rw [hn0, RatQ.zero_mul] at h00_11
        rcases (RatQ.mul_eq_zero_iff (K 0 1) (K 1 0)).mp h00_11.symm with h1 | h2
        · exact absurd h1 h01
        · exact h2
      let m : Vec 2 := vec2 (-(K 1 1)) (K 0 1)
      have hm_orth : ∀ x : Vec 2, dot m (matVec K x) = 0 := by
        intro x
        unfold dot matVec
        rw [finSum_two, finSum_two, finSum_two]
        change (-(K 1 1)) * (K 0 0 * x 0 + K 0 1 * x 1) +
            K 0 1 * (K 1 0 * x 0 + K 1 1 * x 1) = 0
        rw [hn0, h10, RatQ.zero_mul, RatQ.zero_add, RatQ.zero_add]
        rw [RatQ.neg_mul, ← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.mul_comm (K 1 1) (K 0 1),
          RatQ.neg_add_cancel]
      have hm_in : (Subspace.im K).mem m := by
        rw [hsurj]
        trivial
      rcases hm_in with ⟨x, hx⟩
      have hnorm : normSq m = 0 := by
        calc normSq m = dot m m := rfl
          _ = dot m (matVec K x) := congrArg (dot m) hx.symm
          _ = 0 := hm_orth x
      have hm0 : m = vecZero := (normSq_eq_zero_iff m).mp hnorm
      have h1 : K 0 1 = 0 := congrFun hm0 1
      exact h01 h1
    · have hn_orth : ∀ x : Vec 2, dot n (matVec K x) = 0 := by
        intro x
        unfold dot matVec
        rw [finSum_two, finSum_two, finSum_two]
        change (-(K 1 0)) * (K 0 0 * x 0 + K 0 1 * x 1) +
            K 0 0 * (K 1 0 * x 0 + K 1 1 * x 1) = 0
        rw [RatQ.left_distrib, RatQ.left_distrib, RatQ.neg_mul, RatQ.neg_mul]
        rw [← RatQ.mul_assoc (K 1 0), ← RatQ.mul_assoc (K 1 0),
          ← RatQ.mul_assoc (K 0 0), ← RatQ.mul_assoc (K 0 0)]
        rw [RatQ.mul_comm (K 1 0) (K 0 0), RatQ.mul_comm (K 1 0) (K 0 1), ← h00_11]
        rw [RatQ.add_assoc, RatQ.add_left_comm (-(K 0 0 * K 1 1 * x 1)) (K 0 0 * K 1 0 * x 0),
          ← RatQ.add_assoc (-(K 0 0 * K 1 0 * x 0)), RatQ.neg_add_cancel, RatQ.zero_add,
          RatQ.neg_add_cancel]
      have hn_in : (Subspace.im K).mem n := by
        rw [hsurj]
        trivial
      rcases hn_in with ⟨x, hx⟩
      have hnorm : normSq n = 0 := by
        calc normSq n = dot n n := rfl
          _ = dot n (matVec K x) := congrArg (dot n) hx.symm
          _ = 0 := hn_orth x
      have hn_zero : n = vecZero := (normSq_eq_zero_iff n).mp hnorm
      have h1 : K 0 0 = 0 := congrFun hn_zero 1
      exact hn0 h1

theorem cyclic_dichotomy_2d (T : Mat 2 2) (v : Vec 2) :
    IsCyclic T v ↔ det2 (krylovMat T v 2) ≠ 0 := by
  constructor
  · intro hcyc
    exact det2_ne_zero_of_surjective (krylovMat T v 2) hcyc
  · intro hdet
    apply Subspace.ext
    intro w
    constructor
    · intro _; trivial
    · intro _
      let d := det2 (krylovMat T v 2)
      refine ⟨vecScale (RatQ.inv d) (matVec (adj2 (krylovMat T v 2)) w), ?_⟩
      rw [matVec_smul, ← matVec_matMul, mul_adj2, matVec_matScale, matVec_id,
        ← vecScale_mul, RatQ.inv_mul_cancel hdet, vecScale_one]

theorem noncyclic_2d_invariant_witness (T : Mat 2 2) (v : Vec 2)
    (hv : v ≠ vecZero) (hdet : det2 (krylovMat T v 2) = 0) :
    IsInvariant T (Subspace.span1 v) ∧
    Subspace.span1 v ≠ Subspace.bot 2 ∧
    Subspace.span1 v ≠ Subspace.top 2 := by
  have hrel : v 0 * matVec T v 1 = matVec T v 0 * v 1 := RatQ.eq_of_sub_eq_zero hdet
  have heig : ∃ lam : RatQ, matVec T v = vecScale lam v := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun hv1 => hv (vec2_ext h0 hv1)
      refine ⟨matVec T v 1 / v 1, ?_⟩
      apply vec2_ext
      · rw [h0, RatQ.zero_mul] at hrel
        have hTv0 : matVec T v 0 = 0 := by
          rcases (RatQ.mul_eq_zero_iff (matVec T v 0) (v 1)).mp hrel.symm with ha | hb
          · exact ha
          · exact absurd hb h1
        change matVec T v 0 = (matVec T v 1 / v 1) * v 0
        rw [h0, RatQ.mul_zero, hTv0]
      · change matVec T v 1 = (matVec T v 1 / v 1) * v 1
        exact (RatQ.div_mul_cancel h1).symm
    · refine ⟨matVec T v 0 / v 0, ?_⟩
      apply vec2_ext
      · change matVec T v 0 = (matVec T v 0 / v 0) * v 0
        exact (RatQ.div_mul_cancel h0).symm
      · change matVec T v 1 = (matVec T v 0 / v 0) * v 1
        apply RatQ.mul_left_cancel h0
        calc v 0 * matVec T v 1
            = matVec T v 0 * v 1 := hrel
          _ = ((matVec T v 0 / v 0) * v 0) * v 1 := by rw [RatQ.div_mul_cancel h0]
          _ = v 0 * ((matVec T v 0 / v 0) * v 1) := by
              rw [RatQ.mul_assoc, RatQ.mul_left_comm (matVec T v 0 / v 0) (v 0)]
  refine ⟨(isInvariant_span1_iff_eigen T v).mpr heig, ?_, ?_⟩
  · intro hbot
    have hm : (Subspace.span1 v).mem v := Subspace.mem_span1_self v
    rw [hbot] at hm
    exact hv hm
  · intro htop
    let w : Vec 2 := vec2 (-(v 1)) (v 0)
    have hm : (Subspace.span1 v).mem w := by
      rw [htop]
      trivial
    rcases hm with ⟨c, hc⟩
    have hdot : dot w v = 0 := by
      unfold dot
      rw [finSum_two]
      change (-(v 1)) * v 0 + v 0 * v 1 = 0
      rw [RatQ.neg_mul, RatQ.mul_comm (v 1) (v 0), RatQ.neg_add_cancel]
    have hnorm : normSq w = 0 := by
      calc normSq w = dot w w := rfl
        _ = dot w (vecScale c v) := congrArg (dot w) hc
        _ = c * dot w v := dot_smul_right c w v
        _ = 0 := by rw [hdot, RatQ.mul_zero]
    have hw0 : w = vecZero := (normSq_eq_zero_iff w).mp hnorm
    have hv1 : v 1 = 0 := by
      have h := congrFun hw0 0
      change -(v 1) = 0 at h
      calc v 1 = -(-(v 1)) := (RatQ.neg_neg (v 1)).symm
        _ = -(0 : RatQ) := by rw [h]
        _ = 0 := RatQ.neg_zero
    have hv0 : v 0 = 0 := congrFun hw0 1
    exact hv (vec2_ext hv0 hv1)

-- ============================================================================
-- 3. Exact 3D Determinant, Adjugate, Cross Product & Cyclic Dichotomy
-- ============================================================================

def det3 (A : Mat 3 3) : RatQ :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

def adj3 (A : Mat 3 3) : Mat 3 3 :=
  mat3
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)
    (-(A 0 1 * A 2 2 - A 0 2 * A 2 1))
    (A 0 1 * A 1 2 - A 0 2 * A 1 1)
    (-(A 1 0 * A 2 2 - A 1 2 * A 2 0))
    (A 0 0 * A 2 2 - A 0 2 * A 2 0)
    (-(A 0 0 * A 1 2 - A 0 2 * A 1 0))
    (A 1 0 * A 2 1 - A 1 1 * A 2 0)
    (-(A 0 0 * A 2 1 - A 0 1 * A 2 0))
    (A 0 0 * A 1 1 - A 0 1 * A 1 0)

def cross3 (u v : Vec 3) : Vec 3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

theorem rat_cyclic3_cancel (x y z a b c : RatQ) :
    x * (y * c - z * b) + y * (z * a - x * c) + z * (x * b - y * a) = 0 := by
  rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub]
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
  have t1 : x * (z * b) = z * (x * b) := RatQ.mul_left_comm x z b
  have t2 : y * (x * c) = x * (y * c) := RatQ.mul_left_comm y x c
  have t3 : z * (y * a) = y * (z * a) := RatQ.mul_left_comm z y a
  rw [t1, t2, t3]
  let u := x * (y * c)
  let v := z * (x * b)
  let w := y * (z * a)
  change (u + (-v)) + (w + (-u)) + (v + (-w)) = 0
  rw [rat_cancel_outer u v w, RatQ.add_assoc w (-v), ← RatQ.add_assoc (-v) v,
    RatQ.neg_add_cancel, RatQ.zero_add, RatQ.add_neg_cancel]

theorem rat_cyclic3_alt (a b c d e f : RatQ) :
    a * (-(b * f - c * e)) + b * (a * f - c * d) + c * (-(a * e - b * d)) = 0 := by
  have h1 : -(b * f - c * e) = c * e - b * f := by
    rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
  have h2 : -(a * e - b * d) = b * d - a * e := by
    rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
  rw [h1, h2]
  have h3 := rat_cyclic3_cancel a b c d e f
  rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub] at h3 ⊢
  have s1 : a * (c * e) - a * (b * f) = -(a * (b * f) - a * (c * e)) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
  have s2 : b * (a * f) - b * (c * d) = -(b * (c * d) - b * (a * f)) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
  have s3 : c * (b * d) - c * (a * e) = -(c * (a * e) - c * (b * d)) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
  rw [s1, s2, s3, ← RatQ.neg_add, ← RatQ.neg_add, h3, RatQ.neg_zero]

theorem rat_det3_row1 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : RatQ) :
    a10 * (-(a01 * a22 - a02 * a21)) + a11 * (a00 * a22 - a02 * a20) +
      a12 * (-(a00 * a21 - a01 * a20)) =
    a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
      a02 * (a10 * a21 - a11 * a20) := by
  have h1 : -(a01 * a22 - a02 * a21) = a02 * a21 - a01 * a22 := by
    rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
  have h2 : -(a00 * a21 - a01 * a20) = a01 * a20 - a00 * a21 := by
    rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
  rw [h1, h2]
  rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub]
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
    RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
  have e1 : a10 * (a02 * a21) = a02 * (a10 * a21) := RatQ.mul_left_comm a10 a02 a21
  have e2 : a10 * (a01 * a22) = a01 * (a10 * a22) := RatQ.mul_left_comm a10 a01 a22
  have e3 : a11 * (a00 * a22) = a00 * (a11 * a22) := RatQ.mul_left_comm a11 a00 a22
  have e4 : a11 * (a02 * a20) = a02 * (a11 * a20) := RatQ.mul_left_comm a11 a02 a20
  have e5 : a12 * (a01 * a20) = a01 * (a12 * a20) := RatQ.mul_left_comm a12 a01 a20
  have e6 : a12 * (a00 * a21) = a00 * (a12 * a21) := RatQ.mul_left_comm a12 a00 a21
  rw [e1, e2, e3, e4, e5, e6]
  let p1 := a00 * (a11 * a22)
  let p2 := -(a00 * (a12 * a21))
  let p3 := -(a01 * (a10 * a22))
  let p4 := a01 * (a12 * a20)
  let p5 := a02 * (a10 * a21)
  let p6 := -(a02 * (a11 * a20))
  change (p5 + p3) + (p1 + p6) + (p4 + p2) = ((p1 + p2) + (p3 + p4)) + (p5 + p6)
  calc (p5 + p3) + (p1 + p6) + (p4 + p2)
      = ((p5 + p6) + (p1 + p3)) + (p2 + p4) := by
        rw [RatQ.add_comm p4 p2, RatQ.add_assoc p5 p3, RatQ.add_left_comm p3 p1 p6,
          RatQ.add_comm p3 p6, ← RatQ.add_assoc p1 p6 p3, RatQ.add_comm p1 p6,
          RatQ.add_assoc p6 p1 p3, ← RatQ.add_assoc p5 p6 (p1 + p3)]
    _ = ((p1 + p3) + (p2 + p4)) + (p5 + p6) := by
        rw [RatQ.add_comm (p5 + p6) (p1 + p3), RatQ.add_assoc (p1 + p3) (p5 + p6) (p2 + p4),
          RatQ.add_comm (p5 + p6) (p2 + p4), ← RatQ.add_assoc (p1 + p3) (p2 + p4) (p5 + p6)]
    _ = ((p1 + p2) + (p3 + p4)) + (p5 + p6) := by
        rw [RatQ.add_assoc p1 p3 (p2 + p4), RatQ.add_left_comm p3 p2 p4,
          ← RatQ.add_assoc p1 p2 (p3 + p4)]

theorem rat_det3_row2 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : RatQ) :
    a20 * (a01 * a12 - a02 * a11) + a21 * (-(a00 * a12 - a02 * a10)) +
      a22 * (a00 * a11 - a01 * a10) =
    a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
      a02 * (a10 * a21 - a11 * a20) := by
  have h1 : -(a00 * a12 - a02 * a10) = a02 * a10 - a00 * a12 := by
    rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
  rw [h1]
  rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub]
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
    RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
  have e1 : a20 * (a01 * a12) = a01 * (a12 * a20) := by
    rw [RatQ.mul_left_comm, RatQ.mul_comm a20 a12]
  have e2 : a20 * (a02 * a11) = a02 * (a11 * a20) := by
    rw [RatQ.mul_left_comm, RatQ.mul_comm a20 a11]
  have e3 : a21 * (a02 * a10) = a02 * (a10 * a21) := by
    rw [RatQ.mul_left_comm, RatQ.mul_comm a21 a10]
  have e4 : a21 * (a00 * a12) = a00 * (a12 * a21) := by
    rw [RatQ.mul_left_comm, RatQ.mul_comm a21 a12]
  have e5 : a22 * (a00 * a11) = a00 * (a11 * a22) := by
    rw [RatQ.mul_left_comm, RatQ.mul_comm a22 a11]
  have e6 : a22 * (a01 * a10) = a01 * (a10 * a22) := by
    rw [RatQ.mul_left_comm, RatQ.mul_comm a22 a10]
  rw [e1, e2, e3, e4, e5, e6]
  let p1 := a00 * (a11 * a22)
  let p2 := -(a00 * (a12 * a21))
  let p3 := -(a01 * (a10 * a22))
  let p4 := a01 * (a12 * a20)
  let p5 := a02 * (a10 * a21)
  let p6 := -(a02 * (a11 * a20))
  change (p4 + p6) + (p5 + p2) + (p1 + p3) = ((p1 + p2) + (p3 + p4)) + (p5 + p6)
  calc (p4 + p6) + (p5 + p2) + (p1 + p3)
      = ((p4 + p2) + (p5 + p6)) + (p1 + p3) := by
        rw [RatQ.add_comm p5 p2, RatQ.add_assoc p4 p6, RatQ.add_left_comm p6 p2 p5,
          RatQ.add_comm p6 p5, ← RatQ.add_assoc p4 p2 (p5 + p6)]
    _ = ((p1 + p3) + (p2 + p4)) + (p5 + p6) := by
        rw [RatQ.add_comm p4 p2, RatQ.add_assoc (p2 + p4) (p5 + p6) (p1 + p3),
          RatQ.add_comm (p5 + p6) (p1 + p3), ← RatQ.add_assoc (p2 + p4) (p1 + p3) (p5 + p6),
          RatQ.add_comm (p2 + p4) (p1 + p3)]
    _ = ((p1 + p2) + (p3 + p4)) + (p5 + p6) := by
        rw [RatQ.add_assoc p1 p3 (p2 + p4), RatQ.add_left_comm p3 p2 p4,
          ← RatQ.add_assoc p1 p2 (p3 + p4)]

theorem mul_adj3 (A : Mat 3 3) : matMul A (adj3 A) = matScale (det3 A) matId := by
  funext i j
  rcases i with ⟨iv, hilt⟩
  rcases j with ⟨jv, hjlt⟩
  match iv, jv with
  | 0, 0 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
        A 0 1 * (-(A 1 0 * A 2 2 - A 1 2 * A 2 0)) +
        A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) =
      (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
        A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
        A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) * 1
    rw [RatQ.mul_neg, RatQ.mul_one, ← RatQ.sub_eq_add_neg]
  | 0, 1 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 0 0 * (-(A 0 1 * A 2 2 - A 0 2 * A 2 1)) +
        A 0 1 * (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        A 0 2 * (-(A 0 0 * A 2 1 - A 0 1 * A 2 0)) = _ * 0
    rw [RatQ.mul_zero]
    exact rat_cyclic3_alt (A 0 0) (A 0 1) (A 0 2) (A 2 0) (A 2 1) (A 2 2)
  | 0, 2 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 0 0 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) +
        A 0 1 * (-(A 0 0 * A 1 2 - A 0 2 * A 1 0)) +
        A 0 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = _ * 0
    rw [RatQ.mul_zero]
    have hflip : -(A 0 0 * A 1 2 - A 0 2 * A 1 0) = A 0 2 * A 1 0 - A 0 0 * A 1 2 := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
    rw [hflip]
    exact rat_cyclic3_cancel (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2)
  | 1, 0 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 1 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
        A 1 1 * (-(A 1 0 * A 2 2 - A 1 2 * A 2 0)) +
        A 1 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) = _ * 0
    rw [RatQ.mul_zero]
    have hflip : -(A 1 0 * A 2 2 - A 1 2 * A 2 0) = A 1 2 * A 2 0 - A 1 0 * A 2 2 := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
    rw [hflip]
    exact rat_cyclic3_cancel (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)
  | 1, 1 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 1 0 * (-(A 0 1 * A 2 2 - A 0 2 * A 2 1)) +
        A 1 1 * (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        A 1 2 * (-(A 0 0 * A 2 1 - A 0 1 * A 2 0)) =
      (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
        A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
        A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) * 1
    rw [RatQ.mul_one]
    exact rat_det3_row1 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)
  | 1, 2 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 1 0 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) +
        A 1 1 * (-(A 0 0 * A 1 2 - A 0 2 * A 1 0)) +
        A 1 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = _ * 0
    rw [RatQ.mul_zero]
    have s1 : A 0 1 * A 1 2 - A 0 2 * A 1 1 = -(A 1 1 * A 0 2 - A 1 2 * A 0 1) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 1 2) (A 0 1), RatQ.mul_comm (A 1 1) (A 0 2)]
    have s2 : -(A 0 0 * A 1 2 - A 0 2 * A 1 0) = A 1 0 * A 0 2 - A 1 2 * A 0 0 := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 0 2) (A 1 0), RatQ.mul_comm (A 0 0) (A 1 2), ← RatQ.sub_eq_add_neg]
    have s3 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = -(A 1 0 * A 0 1 - A 1 1 * A 0 0) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 1 1) (A 0 0), RatQ.mul_comm (A 1 0) (A 0 1)]
    rw [s1, s2, s3]
    exact rat_cyclic3_alt (A 1 0) (A 1 1) (A 1 2) (A 0 0) (A 0 1) (A 0 2)
  | 2, 0 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 2 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
        A 2 1 * (-(A 1 0 * A 2 2 - A 1 2 * A 2 0)) +
        A 2 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) = _ * 0
    rw [RatQ.mul_zero]
    have s1 : A 1 1 * A 2 2 - A 1 2 * A 2 1 = -(A 2 1 * A 1 2 - A 2 2 * A 1 1) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 2 2) (A 1 1), RatQ.mul_comm (A 2 1) (A 1 2)]
    have s2 : -(A 1 0 * A 2 2 - A 1 2 * A 2 0) = A 2 0 * A 1 2 - A 2 2 * A 1 0 := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 1 2) (A 2 0), RatQ.mul_comm (A 1 0) (A 2 2), ← RatQ.sub_eq_add_neg]
    have s3 : A 1 0 * A 2 1 - A 1 1 * A 2 0 = -(A 2 0 * A 1 1 - A 2 1 * A 1 0) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 2 1) (A 1 0), RatQ.mul_comm (A 2 0) (A 1 1)]
    rw [s1, s2, s3]
    exact rat_cyclic3_alt (A 2 0) (A 2 1) (A 2 2) (A 1 0) (A 1 1) (A 1 2)
  | 2, 1 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 2 0 * (-(A 0 1 * A 2 2 - A 0 2 * A 2 1)) +
        A 2 1 * (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        A 2 2 * (-(A 0 0 * A 2 1 - A 0 1 * A 2 0)) = _ * 0
    rw [RatQ.mul_zero]
    have s1 : -(A 0 1 * A 2 2 - A 0 2 * A 2 1) = A 2 1 * A 0 2 - A 2 2 * A 0 1 := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 0 2) (A 2 1), RatQ.mul_comm (A 0 1) (A 2 2), ← RatQ.sub_eq_add_neg]
    have s2 : A 0 0 * A 2 2 - A 0 2 * A 2 0 = A 2 2 * A 0 0 - A 2 0 * A 0 2 := by
      rw [RatQ.mul_comm (A 0 0) (A 2 2), RatQ.mul_comm (A 0 2) (A 2 0)]
    have s3 : -(A 0 0 * A 2 1 - A 0 1 * A 2 0) = A 2 0 * A 0 1 - A 2 1 * A 0 0 := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
        RatQ.mul_comm (A 0 1) (A 2 0), RatQ.mul_comm (A 0 0) (A 2 1), ← RatQ.sub_eq_add_neg]
    rw [s1, s2, s3]
    exact rat_cyclic3_cancel (A 2 0) (A 2 1) (A 2 2) (A 0 0) (A 0 1) (A 0 2)
  | 2, 2 =>
    unfold matMul adj3 matScale det3 matId
    rw [finSum_three]
    change A 2 0 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) +
        A 2 1 * (-(A 0 0 * A 1 2 - A 0 2 * A 1 0)) +
        A 2 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) =
      (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
        A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
        A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) * 1
    rw [RatQ.mul_one]
    exact rat_det3_row2 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)
  | _ + 3, _ => omega
  | _, _ + 3 => omega

theorem dot_cross3_left (u v : Vec 3) : dot (cross3 u v) u = 0 := by
  unfold dot cross3
  rw [finSum_three]
  change (u 1 * v 2 - u 2 * v 1) * u 0 + (u 2 * v 0 - u 0 * v 2) * u 1 +
      (u 0 * v 1 - u 1 * v 0) * u 2 = 0
  rw [RatQ.mul_comm _ (u 0), RatQ.mul_comm _ (u 1), RatQ.mul_comm _ (u 2)]
  exact rat_cyclic3_cancel (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

theorem dot_cross3_right (u v : Vec 3) : dot (cross3 u v) v = 0 := by
  unfold dot cross3
  rw [finSum_three]
  change (u 1 * v 2 - u 2 * v 1) * v 0 + (u 2 * v 0 - u 0 * v 2) * v 1 +
      (u 0 * v 1 - u 1 * v 0) * v 2 = 0
  rw [RatQ.mul_comm (u 1 * v 2 - u 2 * v 1) (v 0),
    RatQ.mul_comm (u 2 * v 0 - u 0 * v 2) (v 1),
    RatQ.mul_comm (u 0 * v 1 - u 1 * v 0) (v 2)]
  have s1 : u 1 * v 2 - u 2 * v 1 = -(v 1 * u 2 - v 2 * u 1) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
      RatQ.mul_comm (v 2) (u 1), RatQ.mul_comm (v 1) (u 2)]
  have s2 : u 2 * v 0 - u 0 * v 2 = -(v 2 * u 0 - v 0 * u 2) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
      RatQ.mul_comm (v 0) (u 2), RatQ.mul_comm (v 2) (u 0)]
  have s3 : u 0 * v 1 - u 1 * v 0 = -(v 0 * u 1 - v 1 * u 0) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm,
      RatQ.mul_comm (v 1) (u 0), RatQ.mul_comm (v 0) (u 1)]
  rw [s1, s2, s3, RatQ.mul_neg, RatQ.mul_neg, RatQ.mul_neg, ← RatQ.neg_add, ← RatQ.neg_add]
  rw [rat_cyclic3_cancel (v 0) (v 1) (v 2) (u 0) (u 1) (u 2), RatQ.neg_zero]

theorem dot_cross3_eq_det3 (K : Mat 3 3) :
    dot (cross3 (fun i => K i 0) (fun i => K i 1)) (fun i => K i 2) = det3 K := by
  unfold dot cross3 det3
  rw [finSum_three]
  change (K 1 0 * K 2 1 - K 2 0 * K 1 1) * K 0 2 +
      (K 2 0 * K 0 1 - K 0 0 * K 2 1) * K 1 2 +
      (K 0 0 * K 1 1 - K 1 0 * K 0 1) * K 2 2 =
    K 0 0 * (K 1 1 * K 2 2 - K 1 2 * K 2 1) -
      K 0 1 * (K 1 0 * K 2 2 - K 1 2 * K 2 0) +
      K 0 2 * (K 1 0 * K 2 1 - K 1 1 * K 2 0)
  rw [RatQ.mul_comm (K 2 0) (K 1 1), RatQ.mul_comm (K 2 0) (K 0 1), RatQ.mul_comm (K 1 0) (K 0 1)]
  rw [RatQ.mul_comm _ (K 0 2), RatQ.mul_comm _ (K 1 2), RatQ.mul_comm _ (K 2 2)]
  have hflip : K 0 1 * K 2 0 - K 0 0 * K 2 1 = -(K 0 0 * K 2 1 - K 0 1 * K 2 0) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
  rw [hflip]
  have hr := rat_det3_row2 (K 0 0) (K 1 0) (K 2 0) (K 0 1) (K 1 1) (K 2 1) (K 0 2) (K 1 2) (K 2 2)
  have heq_lhs : K 0 2 * (K 1 0 * K 2 1 - K 1 1 * K 2 0) +
      K 1 2 * (-(K 0 0 * K 2 1 - K 0 1 * K 2 0)) +
      K 2 2 * (K 0 0 * K 1 1 - K 0 1 * K 1 0) =
      K 0 2 * (K 1 0 * K 2 1 - K 2 0 * K 1 1) +
      K 1 2 * (-(K 0 0 * K 2 1 - K 2 0 * K 0 1)) +
      K 2 2 * (K 0 0 * K 1 1 - K 1 0 * K 0 1) := by
    rw [RatQ.mul_comm (K 2 0) (K 1 1), RatQ.mul_comm (K 2 0) (K 0 1), RatQ.mul_comm (K 1 0) (K 0 1)]
  rw [heq_lhs, hr]
  rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub]
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
    RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
    RatQ.neg_add, RatQ.neg_neg, RatQ.neg_add, RatQ.neg_neg]
  have m1 : K 0 0 * (K 2 1 * K 1 2) = K 0 0 * (K 1 2 * K 2 1) := by rw [RatQ.mul_comm (K 2 1) (K 1 2)]
  have m2 : K 1 0 * (K 0 1 * K 2 2) = K 0 1 * (K 1 0 * K 2 2) := RatQ.mul_left_comm (K 1 0) (K 0 1) (K 2 2)
  have m3 : K 1 0 * (K 2 1 * K 0 2) = K 0 2 * (K 1 0 * K 2 1) := by
    rw [RatQ.mul_comm (K 2 1) (K 0 2), RatQ.mul_left_comm (K 1 0) (K 0 2) (K 2 1)]
  have m4 : K 2 0 * (K 0 1 * K 1 2) = K 0 1 * (K 1 2 * K 2 0) := by
    rw [RatQ.mul_left_comm (K 2 0) (K 0 1) (K 1 2), RatQ.mul_comm (K 2 0) (K 1 2)]
  have m5 : K 2 0 * (K 1 1 * K 0 2) = K 0 2 * (K 1 1 * K 2 0) := by
    rw [RatQ.mul_comm (K 1 1) (K 0 2), RatQ.mul_left_comm (K 2 0) (K 0 2) (K 1 1),
      RatQ.mul_comm (K 2 0) (K 1 1)]
  rw [m1, m2, m3, m4, m5]
  let p1 := K 0 0 * (K 1 1 * K 2 2)
  let p2 := -(K 0 0 * (K 1 2 * K 2 1))
  let p3 := -(K 0 1 * (K 1 0 * K 2 2))
  let p4 := K 0 1 * (K 1 2 * K 2 0)
  let p5 := K 0 2 * (K 1 0 * K 2 1)
  let p6 := -(K 0 2 * (K 1 1 * K 2 0))
  change ((p1 + p2) + (p3 + p5)) + (p4 + p6) = ((p1 + p2) + (p3 + p4)) + (p5 + p6)
  rw [RatQ.add_assoc (p1 + p2) (p3 + p5) (p4 + p6),
    RatQ.add_assoc p3 p5 (p4 + p6), RatQ.add_left_comm p5 p4 p6,
    ← RatQ.add_assoc p3 p4 (p5 + p6), ← RatQ.add_assoc (p1 + p2) (p3 + p4) (p5 + p6)]

theorem cross3_eq_zero_imp_scale (u v : Vec 3) (hu : u ≠ vecZero) (hc : cross3 u v = vecZero) :
    ∃ lam : RatQ, v = vecScale lam u := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun hc 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun hc 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun hc 2
  have e0 : u 1 * v 2 = u 2 * v 1 := RatQ.eq_of_sub_eq_zero h0
  have e1 : u 2 * v 0 = u 0 * v 2 := RatQ.eq_of_sub_eq_zero h1
  have e2 : u 0 * v 1 = u 1 * v 0 := RatQ.eq_of_sub_eq_zero h2
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, vec3_ext ?_ ?_ ?_⟩
    · change v 0 = (v 0 / u 0) * u 0
      exact (RatQ.div_mul_cancel hu0).symm
    · change v 1 = (v 0 / u 0) * u 1
      apply RatQ.mul_left_cancel hu0
      calc u 0 * v 1 = u 1 * v 0 := e2
        _ = u 1 * ((v 0 / u 0) * u 0) := by rw [RatQ.div_mul_cancel hu0]
        _ = u 0 * ((v 0 / u 0) * u 1) := by
            rw [RatQ.mul_comm (v 0 / u 0) (u 0), ← RatQ.mul_assoc, RatQ.mul_comm (u 1) (u 0),
              RatQ.mul_assoc, RatQ.mul_comm (u 1) (v 0 / u 0)]
    · change v 2 = (v 0 / u 0) * u 2
      apply RatQ.mul_left_cancel hu0
      calc u 0 * v 2 = u 2 * v 0 := e1.symm
        _ = u 2 * ((v 0 / u 0) * u 0) := by rw [RatQ.div_mul_cancel hu0]
        _ = u 0 * ((v 0 / u 0) * u 2) := by
            rw [RatQ.mul_comm (v 0 / u 0) (u 0), ← RatQ.mul_assoc, RatQ.mul_comm (u 2) (u 0),
              RatQ.mul_assoc, RatQ.mul_comm (u 2) (v 0 / u 0)]
  · have hz0 : u 0 = 0 := by
      by_cases h : u 0 = 0
      · exact h
      · exact absurd h hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, vec3_ext ?_ ?_ ?_⟩
      · change v 0 = (v 1 / u 1) * u 0
        rw [hz0, RatQ.mul_zero]
        rw [hz0, RatQ.zero_mul] at e2
        rcases (RatQ.mul_eq_zero_iff (u 1) (v 0)).mp e2.symm with h | hv0
        · exact absurd h hu1
        · exact hv0
      · change v 1 = (v 1 / u 1) * u 1
        exact (RatQ.div_mul_cancel hu1).symm
      · change v 2 = (v 1 / u 1) * u 2
        apply RatQ.mul_left_cancel hu1
        calc u 1 * v 2 = u 2 * v 1 := e0
          _ = u 2 * ((v 1 / u 1) * u 1) := by rw [RatQ.div_mul_cancel hu1]
          _ = u 1 * ((v 1 / u 1) * u 2) := by
              rw [RatQ.mul_comm (v 1 / u 1) (u 1), ← RatQ.mul_assoc, RatQ.mul_comm (u 2) (u 1),
                RatQ.mul_assoc, RatQ.mul_comm (u 2) (v 1 / u 1)]
    · have hz1 : u 1 = 0 := by
        by_cases h : u 1 = 0
        · exact h
        · exact absurd h hu1
      have hu2 : u 2 ≠ 0 := fun hz2 => hu (vec3_ext hz0 hz1 hz2)
      refine ⟨v 2 / u 2, vec3_ext ?_ ?_ ?_⟩
      · change v 0 = (v 2 / u 2) * u 0
        rw [hz0, RatQ.mul_zero]
        rw [hz0, RatQ.zero_mul] at e1
        rcases (RatQ.mul_eq_zero_iff (u 2) (v 0)).mp e1 with h | hv0
        · exact absurd h hu2
        · exact hv0
      · change v 1 = (v 2 / u 2) * u 1
        rw [hz1, RatQ.mul_zero]
        rw [hz1, RatQ.zero_mul] at e0
        rcases (RatQ.mul_eq_zero_iff (u 2) (v 1)).mp e0.symm with h | hv1
        · exact absurd h hu2
        · exact hv1
      · change v 2 = (v 2 / u 2) * u 2
        exact (RatQ.div_mul_cancel hu2).symm

theorem exists_nonzero_orth_one (u : Vec 3) :
    ∃ z : Vec 3, z ≠ vecZero ∧ dot z u = 0 := by
  by_cases h0 : u 0 = 0
  · refine ⟨stdBasis 0, stdBasis_ne_zero 0, ?_⟩
    rw [dot_stdBasis_left]
    exact h0
  · refine ⟨vec3 (-(u 1)) (u 0) 0, ?_, ?_⟩
    · intro hz
      have h1 : u 0 = 0 := congrFun hz 1
      exact h0 h1
    · unfold dot
      rw [finSum_three]
      change (-(u 1)) * u 0 + u 0 * u 1 + 0 * u 2 = 0
      rw [RatQ.zero_mul, RatQ.add_zero, RatQ.neg_mul, RatQ.mul_comm (u 1) (u 0),
        RatQ.neg_add_cancel]

theorem vec3_eq_zero_iff (u : Vec 3) :
    u = vecZero ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩
  · intro ⟨h0, h1, h2⟩
    exact vec3_ext h0 h1 h2

theorem exists_nonzero_orth_two (u v : Vec 3) :
    ∃ z : Vec 3, z ≠ vecZero ∧ dot z u = 0 ∧ dot z v = 0 := by
  by_cases hc : cross3 u v 0 = 0 ∧ cross3 u v 1 = 0 ∧ cross3 u v 2 = 0
  · have hc0 : cross3 u v = vecZero := (vec3_eq_zero_iff (cross3 u v)).mpr hc
    by_cases hu : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0
    · have hu0 : u = vecZero := (vec3_eq_zero_iff u).mpr hu
      rcases exists_nonzero_orth_one v with ⟨z, hzne, hzv⟩
      refine ⟨z, hzne, ?_, hzv⟩
      rw [hu0]
      exact dot_zero_right z
    · have hune : u ≠ vecZero := fun h => hu ((vec3_eq_zero_iff u).mp h)
      rcases cross3_eq_zero_imp_scale u v hune hc0 with ⟨lam, rfl⟩
      rcases exists_nonzero_orth_one u with ⟨z, hzne, hzu⟩
      refine ⟨z, hzne, hzu, ?_⟩
      rw [dot_smul_right, hzu, RatQ.mul_zero]
  · have hcne : cross3 u v ≠ vecZero := fun h => hc ((vec3_eq_zero_iff (cross3 u v)).mp h)
    exact ⟨cross3 u v, hcne, dot_cross3_left u v, dot_cross3_right u v⟩

theorem det3_ne_zero_of_surjective (K : Mat 3 3) (hsurj : Subspace.im K = Subspace.top 3) :
    det3 K ≠ 0 := by
  intro hdet
  let c0 : Vec 3 := fun i => K i 0
  let c1 : Vec 3 := fun i => K i 1
  let c2 : Vec 3 := fun i => K i 2
  have hex : ∃ z : Vec 3, z ≠ vecZero ∧ dot z c0 = 0 ∧ dot z c1 = 0 ∧ dot z c2 = 0 := by
    by_cases hc : cross3 c0 c1 0 = 0 ∧ cross3 c0 c1 1 = 0 ∧ cross3 c0 c1 2 = 0
    · have hc0 : cross3 c0 c1 = vecZero := (vec3_eq_zero_iff (cross3 c0 c1)).mpr hc
      by_cases h0 : c0 0 = 0 ∧ c0 1 = 0 ∧ c0 2 = 0
      · have h0z : c0 = vecZero := (vec3_eq_zero_iff c0).mpr h0
        rcases exists_nonzero_orth_two c1 c2 with ⟨z, hzne, hz1, hz2⟩
        refine ⟨z, hzne, ?_, hz1, hz2⟩
        rw [h0z]
        exact dot_zero_right z
      · have h0ne : c0 ≠ vecZero := fun h => h0 ((vec3_eq_zero_iff c0).mp h)
        rcases cross3_eq_zero_imp_scale c0 c1 h0ne hc0 with ⟨lam, hlam⟩
        rcases exists_nonzero_orth_two c0 c2 with ⟨z, hzne, hz0, hz2⟩
        refine ⟨z, hzne, hz0, ?_, hz2⟩
        rw [hlam, dot_smul_right, hz0, RatQ.mul_zero]
    · have hcne : cross3 c0 c1 ≠ vecZero := fun h => hc ((vec3_eq_zero_iff (cross3 c0 c1)).mp h)
      refine ⟨cross3 c0 c1, hcne, dot_cross3_left c0 c1, dot_cross3_right c0 c1, ?_⟩
      rw [dot_cross3_eq_det3 K]
      exact hdet
  rcases hex with ⟨z, hzne, hz0, hz1, hz2⟩
  have hzin : (Subspace.im K).mem z := by
    rw [hsurj]
    trivial
  rcases hzin with ⟨x, hx⟩
  have hdot0 : normSq z = 0 := by
    have hexpand : matVec K x = vecAdd (vecAdd (vecScale (x 0) c0) (vecScale (x 1) c1)) (vecScale (x 2) c2) := by
      funext i
      unfold matVec vecAdd vecScale
      rw [finSum_three]
      change K i 0 * x 0 + K i 1 * x 1 + K i 2 * x 2 = x 0 * c0 i + x 1 * c1 i + x 2 * c2 i
      rw [RatQ.mul_comm (K i 0), RatQ.mul_comm (K i 1), RatQ.mul_comm (K i 2)]
    calc normSq z = dot z z := rfl
      _ = dot z (matVec K x) := congrArg (dot z) hx.symm
      _ = dot z (vecAdd (vecAdd (vecScale (x 0) c0) (vecScale (x 1) c1)) (vecScale (x 2) c2)) :=
          congrArg (dot z) hexpand
      _ = x 0 * dot z c0 + x 1 * dot z c1 + x 2 * dot z c2 := by
          rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
      _ = 0 := by rw [hz0, hz1, hz2, RatQ.mul_zero, RatQ.mul_zero, RatQ.mul_zero,
          RatQ.add_zero, RatQ.add_zero]
  exact hzne ((normSq_eq_zero_iff z).mp hdot0)

theorem cyclic_dichotomy_3d (T : Mat 3 3) (v : Vec 3) :
    IsCyclic T v ↔ det3 (krylovMat T v 3) ≠ 0 := by
  constructor
  · intro hcyc
    exact det3_ne_zero_of_surjective (krylovMat T v 3) hcyc
  · intro hdet
    apply Subspace.ext
    intro w
    constructor
    · intro _; trivial
    · intro _
      let d := det3 (krylovMat T v 3)
      refine ⟨vecScale (RatQ.inv d) (matVec (adj3 (krylovMat T v 3)) w), ?_⟩
      rw [matVec_smul, ← matVec_matMul, mul_adj3, matVec_matScale, matVec_id,
        ← vecScale_mul, RatQ.inv_mul_cancel hdet, vecScale_one]

theorem solve_planar_combination (u v w : Vec 3)
    (hcross : cross3 u v ≠ vecZero) (horth : dot (cross3 u v) w = 0) :
    ∃ a b : RatQ, w = vecAdd (vecScale a u) (vecScale b v) := by
  let n := cross3 u v
  have hd : n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0 := by
    unfold dot at horth
    rw [finSum_three] at horth
    exact horth
  by_cases h2 : n 2 ≠ 0
  · let a : RatQ := (w 0 * v 1 - w 1 * v 0) / n 2
    let b : RatQ := (u 0 * w 1 - u 1 * w 0) / n 2
    have h0 : a * u 0 + b * v 0 = w 0 := by
      apply RatQ.mul_right_cancel h2
      rw [RatQ.right_distrib]
      have ha : a * u 0 * n 2 = (w 0 * v 1 - w 1 * v 0) * u 0 := by
        rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h2]
      have hb : b * v 0 * n 2 = (u 0 * w 1 - u 1 * w 0) * v 0 := by
        rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h2]
      rw [ha, hb, RatQ.sub_mul, RatQ.sub_mul]
      change (w 0 * v 1 * u 0 - w 1 * v 0 * u 0) + (u 0 * w 1 * v 0 - u 1 * w 0 * v 0) =
        w 0 * (u 0 * v 1 - u 1 * v 0)
      rw [RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
      have s1 : w 0 * v 1 * u 0 = w 0 * (u 0 * v 1) := by
        rw [RatQ.mul_assoc, RatQ.mul_comm (v 1) (u 0)]
      have s2 : w 1 * v 0 * u 0 = u 0 * w 1 * v 0 := by
        rw [RatQ.mul_comm (w 1 * v 0) (u 0), ← RatQ.mul_assoc]
      have s3 : u 1 * w 0 * v 0 = w 0 * (u 1 * v 0) := by
        rw [RatQ.mul_comm (u 1) (w 0), RatQ.mul_assoc]
      rw [s1, s2, s3, RatQ.add_assoc, ← RatQ.add_assoc (-(u 0 * w 1 * v 0)),
        RatQ.neg_add_cancel, RatQ.zero_add]
    have h1 : a * u 1 + b * v 1 = w 1 := by
      apply RatQ.mul_right_cancel h2
      rw [RatQ.right_distrib]
      have ha : a * u 1 * n 2 = (w 0 * v 1 - w 1 * v 0) * u 1 := by
        rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h2]
      have hb : b * v 1 * n 2 = (u 0 * w 1 - u 1 * w 0) * v 1 := by
        rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h2]
      rw [ha, hb, RatQ.sub_mul, RatQ.sub_mul]
      change (w 0 * v 1 * u 1 - w 1 * v 0 * u 1) + (u 0 * w 1 * v 1 - u 1 * w 0 * v 1) =
        w 1 * (u 0 * v 1 - u 1 * v 0)
      rw [RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
      have s1 : w 0 * v 1 * u 1 = u 1 * w 0 * v 1 := by
        rw [RatQ.mul_comm (w 0 * v 1) (u 1), ← RatQ.mul_assoc]
      have s2 : w 1 * v 0 * u 1 = w 1 * (u 1 * v 0) := by
        rw [RatQ.mul_assoc, RatQ.mul_comm (v 0) (u 1)]
      have s3 : u 0 * w 1 * v 1 = w 1 * (u 0 * v 1) := by
        rw [RatQ.mul_comm (u 0) (w 1), RatQ.mul_assoc]
      rw [s1, s2, s3]
      exact rat_cancel_outer (u 1 * w 0 * v 1) (w 1 * (u 1 * v 0)) (w 1 * (u 0 * v 1))
    have h2eq : a * u 2 + b * v 2 = w 2 := by
      have hdot_comb : n 0 * (a * u 0 + b * v 0) + n 1 * (a * u 1 + b * v 1) +
          n 2 * (a * u 2 + b * v 2) = 0 := by
        have hdu : dot n u = 0 := dot_cross3_left u v
        have hdv : dot n v = 0 := dot_cross3_right u v
        unfold dot at hdu hdv
        rw [finSum_three] at hdu hdv
        calc n 0 * (a * u 0 + b * v 0) + n 1 * (a * u 1 + b * v 1) + n 2 * (a * u 2 + b * v 2)
            = a * (n 0 * u 0 + n 1 * u 1 + n 2 * u 2) + b * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) := by
              rw [RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib,
                RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib]
              rw [RatQ.mul_left_comm (n 0) a, RatQ.mul_left_comm (n 1) a, RatQ.mul_left_comm (n 2) a,
                RatQ.mul_left_comm (n 0) b, RatQ.mul_left_comm (n 1) b, RatQ.mul_left_comm (n 2) b]
              let x0 := a * (n 0 * u 0)
              let y0 := b * (n 0 * v 0)
              let x1 := a * (n 1 * u 1)
              let y1 := b * (n 1 * v 1)
              let x2 := a * (n 2 * u 2)
              let y2 := b * (n 2 * v 2)
              change (x0 + y0) + (x1 + y1) + (x2 + y2) = (x0 + x1 + x2) + (y0 + y1 + y2)
              rw [RatQ.add_assoc x0 y0 (x1 + y1), RatQ.add_left_comm y0 x1 y1,
                ← RatQ.add_assoc x0 x1 (y0 + y1),
                RatQ.add_assoc (x0 + x1) (y0 + y1) (x2 + y2),
                RatQ.add_left_comm (y0 + y1) x2 y2,
                ← RatQ.add_assoc (x0 + x1) x2 (y0 + y1 + y2)]
          _ = a * 0 + b * 0 := by rw [hdu, hdv]
          _ = 0 := by rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]
      rw [h0, h1] at hdot_comb
      have heq_n2 : n 2 * (a * u 2 + b * v 2) = n 2 * w 2 := by
        have hsub : n 2 * (a * u 2 + b * v 2) - n 2 * w 2 = 0 := by
          have hzero : (n 0 * w 0 + n 1 * w 1 + n 2 * (a * u 2 + b * v 2)) -
              (n 0 * w 0 + n 1 * w 1 + n 2 * w 2) = 0 := by
            rw [hdot_comb, hd, RatQ.sub_self]
          rw [RatQ.add_comm (n 0 * w 0 + n 1 * w 1) (n 2 * (a * u 2 + b * v 2)),
            RatQ.add_comm (n 0 * w 0 + n 1 * w 1) (n 2 * w 2),
            rat_sub_same_right] at hzero
          exact hzero
        exact RatQ.eq_of_sub_eq_zero hsub
      exact RatQ.mul_left_cancel h2 heq_n2
    exact ⟨a, b, vec3_ext h0.symm h1.symm h2eq.symm⟩
  · by_cases h1 : n 1 ≠ 0
    · let a : RatQ := (w 2 * v 0 - w 0 * v 2) / n 1
      let b : RatQ := (u 2 * w 0 - u 0 * w 2) / n 1
      have h0 : a * u 0 + b * v 0 = w 0 := by
        apply RatQ.mul_right_cancel h1
        rw [RatQ.right_distrib]
        have ha : a * u 0 * n 1 = (w 2 * v 0 - w 0 * v 2) * u 0 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h1]
        have hb : b * v 0 * n 1 = (u 2 * w 0 - u 0 * w 2) * v 0 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h1]
        rw [ha, hb, RatQ.sub_mul, RatQ.sub_mul]
        change (w 2 * v 0 * u 0 - w 0 * v 2 * u 0) + (u 2 * w 0 * v 0 - u 0 * w 2 * v 0) =
          w 0 * (u 2 * v 0 - u 0 * v 2)
        rw [RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
        have s1 : w 2 * v 0 * u 0 = u 0 * w 2 * v 0 := by
          rw [RatQ.mul_comm (w 2 * v 0) (u 0), ← RatQ.mul_assoc]
        have s2 : w 0 * v 2 * u 0 = w 0 * (u 0 * v 2) := by
          rw [RatQ.mul_assoc, RatQ.mul_comm (v 2) (u 0)]
        have s3 : u 2 * w 0 * v 0 = w 0 * (u 2 * v 0) := by
          rw [RatQ.mul_comm (u 2) (w 0), RatQ.mul_assoc]
        rw [s1, s2, s3]
        exact rat_cancel_outer (u 0 * w 2 * v 0) (w 0 * (u 0 * v 2)) (w 0 * (u 2 * v 0))
      have h2eq : a * u 2 + b * v 2 = w 2 := by
        apply RatQ.mul_right_cancel h1
        rw [RatQ.right_distrib]
        have ha : a * u 2 * n 1 = (w 2 * v 0 - w 0 * v 2) * u 2 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h1]
        have hb : b * v 2 * n 1 = (u 2 * w 0 - u 0 * w 2) * v 2 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h1]
        rw [ha, hb, RatQ.sub_mul, RatQ.sub_mul]
        change (w 2 * v 0 * u 2 - w 0 * v 2 * u 2) + (u 2 * w 0 * v 2 - u 0 * w 2 * v 2) =
          w 2 * (u 2 * v 0 - u 0 * v 2)
        rw [RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
        have s1 : w 2 * v 0 * u 2 = w 2 * (u 2 * v 0) := by
          rw [RatQ.mul_assoc, RatQ.mul_comm (v 0) (u 2)]
        have s2 : w 0 * v 2 * u 2 = u 2 * w 0 * v 2 := by
          rw [RatQ.mul_comm (w 0 * v 2) (u 2), ← RatQ.mul_assoc]
        have s3 : u 0 * w 2 * v 2 = w 2 * (u 0 * v 2) := by
          rw [RatQ.mul_comm (u 0) (w 2), RatQ.mul_assoc]
        rw [s1, s2, s3, RatQ.add_assoc, ← RatQ.add_assoc (-(u 2 * w 0 * v 2)),
          RatQ.neg_add_cancel, RatQ.zero_add]
      have h1eq : a * u 1 + b * v 1 = w 1 := by
        have hdot_comb : n 0 * (a * u 0 + b * v 0) + n 1 * (a * u 1 + b * v 1) +
            n 2 * (a * u 2 + b * v 2) = 0 := by
          have hdu : dot n u = 0 := dot_cross3_left u v
          have hdv : dot n v = 0 := dot_cross3_right u v
          unfold dot at hdu hdv
          rw [finSum_three] at hdu hdv
          calc n 0 * (a * u 0 + b * v 0) + n 1 * (a * u 1 + b * v 1) + n 2 * (a * u 2 + b * v 2)
              = a * (n 0 * u 0 + n 1 * u 1 + n 2 * u 2) + b * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) := by
                rw [RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib,
                  RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib]
                rw [RatQ.mul_left_comm (n 0) a, RatQ.mul_left_comm (n 1) a, RatQ.mul_left_comm (n 2) a,
                  RatQ.mul_left_comm (n 0) b, RatQ.mul_left_comm (n 1) b, RatQ.mul_left_comm (n 2) b]
                let x0 := a * (n 0 * u 0)
                let y0 := b * (n 0 * v 0)
                let x1 := a * (n 1 * u 1)
                let y1 := b * (n 1 * v 1)
                let x2 := a * (n 2 * u 2)
                let y2 := b * (n 2 * v 2)
                change (x0 + y0) + (x1 + y1) + (x2 + y2) = (x0 + x1 + x2) + (y0 + y1 + y2)
                rw [RatQ.add_assoc x0 y0 (x1 + y1), RatQ.add_left_comm y0 x1 y1,
                  ← RatQ.add_assoc x0 x1 (y0 + y1),
                  RatQ.add_assoc (x0 + x1) (y0 + y1) (x2 + y2),
                  RatQ.add_left_comm (y0 + y1) x2 y2,
                  ← RatQ.add_assoc (x0 + x1) x2 (y0 + y1 + y2)]
            _ = a * 0 + b * 0 := by rw [hdu, hdv]
            _ = 0 := by rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]
        rw [h0, h2eq] at hdot_comb
        have heq_n1 : n 1 * (a * u 1 + b * v 1) = n 1 * w 1 := by
          have hsub : n 1 * (a * u 1 + b * v 1) - n 1 * w 1 = 0 := by
            have hzero : (n 0 * w 0 + n 1 * (a * u 1 + b * v 1) + n 2 * w 2) -
                (n 0 * w 0 + n 1 * w 1 + n 2 * w 2) = 0 := by
              rw [hdot_comb, hd, RatQ.sub_self]
            have hr1 : n 0 * w 0 + n 1 * (a * u 1 + b * v 1) + n 2 * w 2 =
                n 1 * (a * u 1 + b * v 1) + (n 0 * w 0 + n 2 * w 2) := by
              rw [RatQ.add_comm (n 0 * w 0), RatQ.add_assoc]
            have hr2 : n 0 * w 0 + n 1 * w 1 + n 2 * w 2 =
                n 1 * w 1 + (n 0 * w 0 + n 2 * w 2) := by
              rw [RatQ.add_comm (n 0 * w 0), RatQ.add_assoc]
            rw [hr1, hr2, rat_sub_same_right] at hzero
            exact hzero
          exact RatQ.eq_of_sub_eq_zero hsub
        exact RatQ.mul_left_cancel h1 heq_n1
      exact ⟨a, b, vec3_ext h0.symm h1eq.symm h2eq.symm⟩
    · have hz2 : n 2 = 0 := by
        by_cases h : n 2 = 0
        · exact h
        · exact absurd h h2
      have hz1 : n 1 = 0 := by
        by_cases h : n 1 = 0
        · exact h
        · exact absurd h h1
      have h0 : n 0 ≠ 0 := fun hz0 => hcross (vec3_ext hz0 hz1 hz2)
      let a : RatQ := (w 1 * v 2 - w 2 * v 1) / n 0
      let b : RatQ := (u 1 * w 2 - u 2 * w 1) / n 0
      have h1eq : a * u 1 + b * v 1 = w 1 := by
        apply RatQ.mul_right_cancel h0
        rw [RatQ.right_distrib]
        have ha : a * u 1 * n 0 = (w 1 * v 2 - w 2 * v 1) * u 1 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h0]
        have hb : b * v 1 * n 0 = (u 1 * w 2 - u 2 * w 1) * v 1 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h0]
        rw [ha, hb, RatQ.sub_mul, RatQ.sub_mul]
        change (w 1 * v 2 * u 1 - w 2 * v 1 * u 1) + (u 1 * w 2 * v 1 - u 2 * w 1 * v 1) =
          w 1 * (u 1 * v 2 - u 2 * v 1)
        rw [RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
        have s1 : w 1 * v 2 * u 1 = w 1 * (u 1 * v 2) := by
          rw [RatQ.mul_assoc, RatQ.mul_comm (v 2) (u 1)]
        have s2 : w 2 * v 1 * u 1 = u 1 * w 2 * v 1 := by
          rw [RatQ.mul_comm (w 2 * v 1) (u 1), ← RatQ.mul_assoc]
        have s3 : u 2 * w 1 * v 1 = w 1 * (u 2 * v 1) := by
          rw [RatQ.mul_comm (u 2) (w 1), RatQ.mul_assoc]
        rw [s1, s2, s3, RatQ.add_assoc, ← RatQ.add_assoc (-(u 1 * w 2 * v 1)),
          RatQ.neg_add_cancel, RatQ.zero_add]
      have h2eq : a * u 2 + b * v 2 = w 2 := by
        apply RatQ.mul_right_cancel h0
        rw [RatQ.right_distrib]
        have ha : a * u 2 * n 0 = (w 1 * v 2 - w 2 * v 1) * u 2 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h0]
        have hb : b * v 2 * n 0 = (u 1 * w 2 - u 2 * w 1) * v 2 := by
          rw [RatQ.mul_right_comm, RatQ.div_mul_cancel h0]
        rw [ha, hb, RatQ.sub_mul, RatQ.sub_mul]
        change (w 1 * v 2 * u 2 - w 2 * v 1 * u 2) + (u 1 * w 2 * v 2 - u 2 * w 1 * v 2) =
          w 2 * (u 1 * v 2 - u 2 * v 1)
        rw [RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
        have s1 : w 1 * v 2 * u 2 = u 2 * w 1 * v 2 := by
          rw [RatQ.mul_comm (w 1 * v 2) (u 2), ← RatQ.mul_assoc]
        have s2 : w 2 * v 1 * u 2 = w 2 * (u 2 * v 1) := by
          rw [RatQ.mul_assoc, RatQ.mul_comm (v 1) (u 2)]
        have s3 : u 1 * w 2 * v 2 = w 2 * (u 1 * v 2) := by
          rw [RatQ.mul_comm (u 1) (w 2), RatQ.mul_assoc]
        rw [s1, s2, s3]
        exact rat_cancel_outer (u 2 * w 1 * v 2) (w 2 * (u 2 * v 1)) (w 2 * (u 1 * v 2))
      have h0eq : a * u 0 + b * v 0 = w 0 := by
        have hdot_comb : n 0 * (a * u 0 + b * v 0) + n 1 * (a * u 1 + b * v 1) +
            n 2 * (a * u 2 + b * v 2) = 0 := by
          have hdu : dot n u = 0 := dot_cross3_left u v
          have hdv : dot n v = 0 := dot_cross3_right u v
          unfold dot at hdu hdv
          rw [finSum_three] at hdu hdv
          calc n 0 * (a * u 0 + b * v 0) + n 1 * (a * u 1 + b * v 1) + n 2 * (a * u 2 + b * v 2)
              = a * (n 0 * u 0 + n 1 * u 1 + n 2 * u 2) + b * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) := by
                rw [RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib,
                  RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib]
                rw [RatQ.mul_left_comm (n 0) a, RatQ.mul_left_comm (n 1) a, RatQ.mul_left_comm (n 2) a,
                  RatQ.mul_left_comm (n 0) b, RatQ.mul_left_comm (n 1) b, RatQ.mul_left_comm (n 2) b]
                let x0 := a * (n 0 * u 0)
                let y0 := b * (n 0 * v 0)
                let x1 := a * (n 1 * u 1)
                let y1 := b * (n 1 * v 1)
                let x2 := a * (n 2 * u 2)
                let y2 := b * (n 2 * v 2)
                change (x0 + y0) + (x1 + y1) + (x2 + y2) = (x0 + x1 + x2) + (y0 + y1 + y2)
                rw [RatQ.add_assoc x0 y0 (x1 + y1), RatQ.add_left_comm y0 x1 y1,
                  ← RatQ.add_assoc x0 x1 (y0 + y1),
                  RatQ.add_assoc (x0 + x1) (y0 + y1) (x2 + y2),
                  RatQ.add_left_comm (y0 + y1) x2 y2,
                  ← RatQ.add_assoc (x0 + x1) x2 (y0 + y1 + y2)]
            _ = a * 0 + b * 0 := by rw [hdu, hdv]
            _ = 0 := by rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]
        rw [h1eq, h2eq] at hdot_comb
        have heq_n0 : n 0 * (a * u 0 + b * v 0) = n 0 * w 0 := by
          have hsub : n 0 * (a * u 0 + b * v 0) - n 0 * w 0 = 0 := by
            have hzero : (n 0 * (a * u 0 + b * v 0) + (n 1 * w 1 + n 2 * w 2)) -
                (n 0 * w 0 + (n 1 * w 1 + n 2 * w 2)) = 0 := by
              rw [← RatQ.add_assoc, ← RatQ.add_assoc, hdot_comb, hd, RatQ.sub_self]
            rw [rat_sub_same_right] at hzero
            exact hzero
          exact RatQ.eq_of_sub_eq_zero hsub
        exact RatQ.mul_left_cancel h0 heq_n0
      exact ⟨a, b, vec3_ext h0eq.symm h1eq.symm h2eq.symm⟩

theorem noncyclic_3d_invariant_witness (T : Mat 3 3) (v : Vec 3)
    (hv : v ≠ vecZero) (hdet : det3 (krylovMat T v 3) = 0) :
    ∃ U : Subspace 3, IsInvariant T U ∧ U ≠ Subspace.bot 3 ∧ U ≠ Subspace.top 3 := by
  by_cases hc : cross3 v (matVec T v) 0 = 0 ∧ cross3 v (matVec T v) 1 = 0 ∧ cross3 v (matVec T v) 2 = 0
  · have hc0 : cross3 v (matVec T v) = vecZero := (vec3_eq_zero_iff (cross3 v (matVec T v))).mpr hc
    refine ⟨Subspace.span1 v, ?_, ?_, ?_⟩
    · exact (isInvariant_span1_iff_eigen T v).mpr (cross3_eq_zero_imp_scale v (matVec T v) hv hc0)
    · intro hbot
      have hm : (Subspace.span1 v).mem v := Subspace.mem_span1_self v
      rw [hbot] at hm
      exact hv hm
    · intro htop
      rcases exists_nonzero_orth_one v with ⟨z, hzne, hzv⟩
      have hzm : (Subspace.span1 v).mem z := by
        rw [htop]
        trivial
      rcases hzm with ⟨c, hcz⟩
      have hnorm : normSq z = 0 := by
        calc normSq z = dot z z := rfl
          _ = dot z (vecScale c v) := congrArg (dot z) hcz
          _ = c * dot z v := dot_smul_right c z v
          _ = 0 := by rw [hzv, RatQ.mul_zero]
      exact hzne ((normSq_eq_zero_iff z).mp hnorm)
  · have hcne : cross3 v (matVec T v) ≠ vecZero :=
      fun h => hc ((vec3_eq_zero_iff (cross3 v (matVec T v))).mp h)
    refine ⟨krylovSubspace T v 2, ?_, ?_, ?_⟩
    · apply krylovSubspace_invariant_of_closure
      have horth : dot (cross3 v (matVec T v)) (iterVec T v 2) = 0 := by
        have h := dot_cross3_eq_det3 (krylovMat T v 3)
        rw [hdet] at h
        exact h
      rcases solve_planar_combination v (matVec T v) (iterVec T v 2) hcne horth with ⟨a, b, hab⟩
      refine ⟨vec2 a b, ?_⟩
      funext i
      unfold matVec krylovMat
      rw [finSum_two]
      have hi := congrFun hab i
      unfold vecAdd vecScale at hi
      change v i * a + matVec T v i * b = iterVec T v 2 i
      rw [RatQ.mul_comm (v i) a, RatQ.mul_comm (matVec T v i) b]
      exact hi.symm
    · intro hbot
      have hm : (krylovSubspace T v 2).mem v := mem_krylovSubspace_iter T v (j := 0) (m := 2) (by decide)
      rw [hbot] at hm
      exact hv hm
    · intro htop
      let n := cross3 v (matVec T v)
      have hnm : (krylovSubspace T v 2).mem n := by
        rw [htop]
        trivial
      rcases hnm with ⟨c, hcn⟩
      have hnorm : normSq n = 0 := by
        have hexp : matVec (krylovMat T v 2) c =
            vecAdd (vecScale (c 0) v) (vecScale (c 1) (matVec T v)) := by
          funext i
          unfold matVec krylovMat vecAdd vecScale
          rw [finSum_two]
          change v i * c 0 + matVec T v i * c 1 = c 0 * v i + c 1 * matVec T v i
          rw [RatQ.mul_comm (v i), RatQ.mul_comm (matVec T v i)]
        calc normSq n = dot n n := rfl
          _ = dot n (matVec (krylovMat T v 2) c) := congrArg (dot n) hcn.symm
          _ = dot n (vecAdd (vecScale (c 0) v) (vecScale (c 1) (matVec T v))) :=
              congrArg (dot n) hexp
          _ = c 0 * dot n v + c 1 * dot n (matVec T v) := by
              rw [dot_add_right, dot_smul_right, dot_smul_right]
          _ = 0 := by
              rw [dot_cross3_left v (matVec T v), dot_cross3_right v (matVec T v),
                RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]
      exact hcne ((normSq_eq_zero_iff n).mp hnorm)

-- 3D Companion Matrix Canonical Cayley-Hamilton & Cyclic Generator

def companionMat3 (c0 c1 c2 : RatQ) : Mat 3 3 :=
  mat3 0 0 (-c0) 1 0 (-c1) 0 1 (-c2)

theorem companionMat3_e0_cyclic (c0 c1 c2 : RatQ) :
    IsCyclic (companionMat3 c0 c1 c2) (stdBasis 0) := by
  apply (cyclic_dichotomy_3d (companionMat3 c0 c1 c2) (stdBasis 0)).mpr
  have h1 : matVec (companionMat3 c0 c1 c2) (stdBasis 0) = stdBasis 1 := by
    apply vec3_ext
    · unfold matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 1 + 0 * 0 + (-c0) * 0 = 0
      rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold matVec companionMat3 stdBasis
      rw [finSum_three]
      change (1 : RatQ) * 1 + 0 * 0 + (-c1) * 0 = 1
      rw [RatQ.one_mul, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 1 + 1 * 0 + (-c2) * 0 = 0
      rw [RatQ.zero_mul, RatQ.one_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
  have h2 : matVec (companionMat3 c0 c1 c2) (stdBasis 1) = stdBasis 2 := by
    apply vec3_ext
    · unfold matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 0 + 0 * 1 + (-c0) * 0 = 0
      rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold matVec companionMat3 stdBasis
      rw [finSum_three]
      change (1 : RatQ) * 0 + 0 * 1 + (-c1) * 0 = 0
      rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 0 + 1 * 1 + (-c2) * 0 = 1
      rw [RatQ.zero_mul, RatQ.one_mul, RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero]
  have hK : krylovMat (companionMat3 c0 c1 c2) (stdBasis 0) 3 = matId := by
    funext i j
    rcases j with ⟨jv, hjlt⟩
    match jv with
    | 0 =>
      unfold krylovMat iterVec stdBasis matId
      rfl
    | 1 =>
      change matVec (companionMat3 c0 c1 c2) (stdBasis 0) i = matId i 1
      rw [h1]
      rfl
    | 2 =>
      change matVec (companionMat3 c0 c1 c2) (matVec (companionMat3 c0 c1 c2) (stdBasis 0)) i = matId i 2
      rw [h1, h2]
      rfl
    | _ + 3 => omega
  rw [hK]
  have hdet : det3 matId = 1 := by
    unfold det3 matId
    change (1 : RatQ) * (1 * 1 - 0 * 0) - 0 * (0 * 1 - 0 * 0) + 0 * (0 * 0 - 1 * 0) = 1
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.sub_zero,
      RatQ.one_mul, RatQ.sub_zero, RatQ.add_zero]
  rw [hdet]
  exact RatQ.one_ne_zero

theorem cayley_hamilton_3_companion (c0 c1 c2 : RatQ) :
    polyEvalMat [c0, c1, c2, 1] (companionMat3 c0 c1 c2) = matZero := by
  let C := companionMat3 c0 c1 c2
  let P := polyEvalMat [c0, c1, c2, 1] C
  have h1 : matVec C (stdBasis 0) = stdBasis 1 := by
    apply vec3_ext
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 1 + 0 * 0 + (-c0) * 0 = 0
      rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (1 : RatQ) * 1 + 0 * 0 + (-c1) * 0 = 1
      rw [RatQ.one_mul, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 1 + 1 * 0 + (-c2) * 0 = 0
      rw [RatQ.zero_mul, RatQ.one_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
  have h2 : matVec C (stdBasis 1) = stdBasis 2 := by
    apply vec3_ext
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 0 + 0 * 1 + (-c0) * 0 = 0
      rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (1 : RatQ) * 0 + 0 * 1 + (-c1) * 0 = 0
      rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 0 + 1 * 1 + (-c2) * 0 = 1
      rw [RatQ.zero_mul, RatQ.one_mul, RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero]
  have h3 : matVec C (stdBasis 2) = vec3 (-c0) (-c1) (-c2) := by
    apply vec3_ext
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 0 + 0 * 0 + (-c0) * 1 = -c0
      rw [RatQ.zero_mul, RatQ.add_zero, RatQ.zero_add, RatQ.mul_one]
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (1 : RatQ) * 0 + 0 * 0 + (-c1) * 1 = -c1
      rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero, RatQ.zero_add, RatQ.mul_one]
    · unfold C matVec companionMat3 stdBasis
      rw [finSum_three]
      change (0 : RatQ) * 0 + 1 * 0 + (-c2) * 1 = -c2
      rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add, RatQ.mul_one]
  have hPe0 : matVec P (stdBasis 0) = vecZero := by
    change matVec (matAdd (matScale c0 matId) (matMul C
      (matAdd (matScale c1 matId) (matMul C
        (matAdd (matScale c2 matId) (matMul C
          (matAdd (matScale 1 matId) (matMul C matZero)))))))) (stdBasis 0) = vecZero
    rw [matVec_matAdd, matVec_matScale, matVec_id, matVec_matMul]
    rw [matVec_matAdd, matVec_matScale, matVec_id, matVec_matMul]
    rw [matVec_matAdd, matVec_matScale, matVec_id, matVec_matMul]
    rw [matVec_matAdd, matVec_matScale, matVec_id, matVec_matMul, matVec_matZero,
      matVec_zero, vecAdd_zero, vecScale_one]
    rw [h1, matVec_add, matVec_smul, h1, matVec_add, matVec_smul, h1, h2,
      matVec_add, matVec_smul, h2, h3]
    apply vec3_ext
    · change c0 * 1 + (c1 * 0 + (c2 * 0 + (-c0))) = 0
      rw [RatQ.mul_one, RatQ.mul_zero, RatQ.mul_zero, RatQ.zero_add, RatQ.zero_add,
        RatQ.add_neg_cancel]
    · change c0 * 0 + (c1 * 1 + (c2 * 0 + (-c1))) = 0
      rw [RatQ.mul_zero, RatQ.mul_one, RatQ.mul_zero, RatQ.zero_add, RatQ.zero_add,
        RatQ.add_neg_cancel]
    · change c0 * 0 + (c1 * 0 + (c2 * 1 + (-c2))) = 0
      rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.mul_one, RatQ.zero_add, RatQ.zero_add,
        RatQ.add_neg_cancel]
  have hcomm : matMul C P = matMul P C := polyEvalMat_comm_self C [c0, c1, c2, 1]
  have hPe1 : matVec P (stdBasis 1) = vecZero := by
    rw [← h1, ← matVec_matMul, ← hcomm, matVec_matMul, hPe0, matVec_zero]
  have hPe2 : matVec P (stdBasis 2) = vecZero := by
    rw [← h2, ← matVec_matMul, ← hcomm, matVec_matMul, hPe1, matVec_zero]
  funext i j
  rcases j with ⟨jv, hjlt⟩
  match jv with
  | 0 =>
    have h := congrFun hPe0 i
    rw [matVec_stdBasis] at h
    exact h
  | 1 =>
    have h := congrFun hPe1 i
    rw [matVec_stdBasis] at h
    exact h
  | 2 =>
    have h := congrFun hPe2 i
    rw [matVec_stdBasis] at h
    exact h
  | _ + 3 => omega

-- ============================================================================
-- 4. Jordan Nilpotent Unichain Classification (J_3) vs Diagonalizable 2^n
-- ============================================================================

def jordan3 : Mat 3 3 :=
  mat3 0 1 0 0 0 1 0 0 0

theorem jordan3_vec (v : Vec 3) : matVec jordan3 v = vec3 (v 1) (v 2) 0 := by
  apply vec3_ext
  · unfold matVec jordan3
    rw [finSum_three]
    change (0 : RatQ) * v 0 + 1 * v 1 + 0 * v 2 = v 1
    rw [RatQ.zero_mul, RatQ.one_mul, RatQ.zero_mul, RatQ.zero_add, RatQ.add_zero]
  · unfold matVec jordan3
    rw [finSum_three]
    change (0 : RatQ) * v 0 + 0 * v 1 + 1 * v 2 = v 2
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.one_mul, RatQ.add_zero, RatQ.zero_add]
  · unfold matVec jordan3
    rw [finSum_three]
    change (0 : RatQ) * v 0 + 0 * v 1 + 0 * v 2 = 0
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero, RatQ.add_zero]

theorem jordan3_sq_ne_zero : matPow jordan3 2 ≠ matZero := by
  intro h
  have hact := congrFun (congrArg (fun M => matVec M (stdBasis 2)) h) 0
  rw [matPow_succ, matPow_succ, matPow_zero,
    matVec_matMul, matVec_matMul, matVec_id, jordan3_vec, jordan3_vec, matVec_matZero] at hact
  change (1 : RatQ) = 0 at hact
  exact RatQ.one_ne_zero hact

theorem jordan3_cube_eq_zero : matPow jordan3 3 = matZero := by
  have hvec : ∀ v : Vec 3, matVec (matPow jordan3 3) v = vecZero := by
    intro v
    rw [matPow_succ, matPow_succ, matPow_succ, matPow_zero,
      matVec_matMul, matVec_matMul, matVec_matMul, matVec_id,
      jordan3_vec, jordan3_vec, jordan3_vec]
    exact vec3_ext rfl rfl rfl
  funext i j
  have h := congrFun (hvec (stdBasis j)) i
  rw [matVec_stdBasis] at h
  exact h

theorem jordan3_nonnormal : matComm (matTrans jordan3) jordan3 ≠ matZero := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  unfold matComm matSub matMul matTrans jordan3 matZero at h00
  rw [finSum_three, finSum_three] at h00
  change ((0 : RatQ) * 0 + 0 * 0 + 0 * 0) - ((0 : RatQ) * 0 + 1 * 1 + 0 * 0) = 0 at h00
  rw [RatQ.zero_mul, RatQ.one_mul, RatQ.add_zero, RatQ.zero_add, RatQ.add_zero,
    RatQ.zero_sub] at h00
  exact RatQ.neg_one_ne_zero h00

theorem jordan3_e2_cyclic : IsCyclic jordan3 (stdBasis 2) := by
  apply (cyclic_dichotomy_3d jordan3 (stdBasis 2)).mpr
  have h1 : matVec jordan3 (stdBasis 2) = stdBasis 1 := by
    rw [jordan3_vec]
    exact vec3_ext rfl rfl rfl
  have h2 : matVec jordan3 (stdBasis 1) = stdBasis 0 := by
    rw [jordan3_vec]
    exact vec3_ext rfl rfl rfl
  have hi1 : iterVec jordan3 (stdBasis 2) 1 = stdBasis 1 := h1
  have hi2 : iterVec jordan3 (stdBasis 2) 2 = stdBasis 0 := by
    rw [iterVec_succ, hi1]
    exact h2
  have hdet : det3 (krylovMat jordan3 (stdBasis 2) 3) = -1 := by
    unfold det3 krylovMat
    change iterVec jordan3 (stdBasis 2) 0 0 *
          (iterVec jordan3 (stdBasis 2) 1 1 * iterVec jordan3 (stdBasis 2) 2 2 -
            iterVec jordan3 (stdBasis 2) 2 1 * iterVec jordan3 (stdBasis 2) 1 2) -
        iterVec jordan3 (stdBasis 2) 1 0 *
          (iterVec jordan3 (stdBasis 2) 0 1 * iterVec jordan3 (stdBasis 2) 2 2 -
            iterVec jordan3 (stdBasis 2) 2 1 * iterVec jordan3 (stdBasis 2) 0 2) +
      iterVec jordan3 (stdBasis 2) 2 0 *
        (iterVec jordan3 (stdBasis 2) 0 1 * iterVec jordan3 (stdBasis 2) 1 2 -
          iterVec jordan3 (stdBasis 2) 1 1 * iterVec jordan3 (stdBasis 2) 0 2) = -1
    rw [iterVec_zero, hi1, hi2]
    change (0 : RatQ) * (1 * 0 - 0 * 0) - 0 * (0 * 0 - 0 * 1) + 1 * (0 * 0 - 1 * 1) = -1
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.one_mul, RatQ.sub_zero, RatQ.zero_add,
      RatQ.one_mul, RatQ.zero_sub]
  rw [hdet]
  exact RatQ.neg_one_ne_zero

def chain0 : Subspace 3 := coordSubspace 3 0
def chain1 : Subspace 3 := coordSubspace 3 1
def chain2 : Subspace 3 := coordSubspace 3 2
def chain3 : Subspace 3 := coordSubspace 3 3

theorem chain0_eq_bot : chain0 = Subspace.bot 3 := by
  apply Subspace.ext
  intro v
  constructor
  · intro hv
    funext i
    exact hv i (Nat.zero_le i.val)
  · intro hv i _
    rw [hv]
    rfl

theorem chain3_eq_top : chain3 = Subspace.top 3 := by
  apply Subspace.ext
  intro v
  constructor
  · intro _; trivial
  · intro _ i hi
    have hlt := i.isLt
    omega

theorem jordan3_chain_invariants :
    IsInvariant jordan3 chain0 ∧ IsInvariant jordan3 chain1 ∧
    IsInvariant jordan3 chain2 ∧ IsInvariant jordan3 chain3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chain0_eq_bot]
    exact isInvariant_bot jordan3
  · rw [chain1, block_triangular_coord_iff]
    intro i j hi hj
    rcases i with ⟨iv, hilt⟩
    rcases j with ⟨jv, hjlt⟩
    change 1 ≤ iv at hi
    change jv < 1 at hj
    match iv, jv with
    | 1, 0 => rfl
    | 2, 0 => rfl
    | 0, _ => omega
    | _, _ + 1 => omega
    | _ + 3, _ => omega
  · rw [chain2, block_triangular_coord_iff]
    intro i j hi hj
    rcases i with ⟨iv, hilt⟩
    rcases j with ⟨jv, hjlt⟩
    change 2 ≤ iv at hi
    change jv < 2 at hj
    match iv, jv with
    | 2, 0 => rfl
    | 2, 1 => rfl
    | 0, _ => omega
    | 1, _ => omega
    | _, _ + 2 => omega
    | _ + 3, _ => omega
  · rw [chain3_eq_top]
    exact isInvariant_top jordan3

theorem jordan3_chain_strict :
    Subspace.le chain0 chain1 ∧ chain0 ≠ chain1 ∧
    Subspace.le chain1 chain2 ∧ chain1 ≠ chain2 ∧
    Subspace.le chain2 chain3 ∧ chain2 ≠ chain3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv i hi
    exact hv i (by omega)
  · intro heq
    have h0 : chain1.mem (stdBasis 0) := by
      intro i hi
      rcases i with ⟨iv, hilt⟩
      change 1 ≤ iv at hi
      match iv with
      | 0 => omega
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => omega
    rw [← heq] at h0
    have h1 : (1 : RatQ) = 0 := h0 0 (Nat.zero_le 0)
    exact RatQ.one_ne_zero h1
  · intro v hv i hi
    exact hv i (by omega)
  · intro heq
    have h1 : chain2.mem (stdBasis 1) := by
      intro i hi
      rcases i with ⟨iv, hilt⟩
      change 2 ≤ iv at hi
      match iv with
      | 0 => omega
      | 1 => omega
      | 2 => rfl
      | _ + 3 => omega
    rw [← heq] at h1
    have h10 : (1 : RatQ) = 0 := h1 1 (Nat.le_refl 1)
    exact RatQ.one_ne_zero h10
  · intro v hv i hi
    exact hv i (by omega)
  · intro heq
    have h2 : chain3.mem (stdBasis 2) := by
      intro i hi
      have := i.isLt
      omega
    rw [← heq] at h2
    have h20 : (1 : RatQ) = 0 := h2 2 (Nat.le_refl 2)
    exact RatQ.one_ne_zero h20

theorem jordan3_inv_eq_chain3_of_coord2 {U : Subspace 3} (hinv : IsInvariant jordan3 U)
    {v : Vec 3} (hvU : U.mem v) (hv2 : v 2 ≠ 0) : U = chain3 := by
  rw [chain3_eq_top]
  have hJv : U.mem (matVec jordan3 v) := hinv v hvU
  have hJ2v : U.mem (matVec jordan3 (matVec jordan3 v)) := hinv _ hJv
  have he0 : U.mem (stdBasis 0) := by
    have hsc : vecScale (RatQ.inv (v 2)) (matVec jordan3 (matVec jordan3 v)) = stdBasis 0 := by
      rw [jordan3_vec, jordan3_vec]
      apply vec3_ext
      · change RatQ.inv (v 2) * v 2 = 1
        exact RatQ.inv_mul_cancel hv2
      · change RatQ.inv (v 2) * 0 = 0
        exact RatQ.mul_zero _
      · change RatQ.inv (v 2) * 0 = 0
        exact RatQ.mul_zero _
    rw [← hsc]
    exact U.smul_mem _ _ hJ2v
  have he1 : U.mem (stdBasis 1) := by
    have hsub : vecScale (RatQ.inv (v 2)) (vecSub (matVec jordan3 v) (vecScale (v 1) (stdBasis 0))) =
        stdBasis 1 := by
      rw [jordan3_vec]
      apply vec3_ext
      · change RatQ.inv (v 2) * (v 1 - v 1 * 1) = 0
        rw [RatQ.mul_one, RatQ.sub_self, RatQ.mul_zero]
      · change RatQ.inv (v 2) * (v 2 - v 1 * 0) = 1
        rw [RatQ.mul_zero, RatQ.sub_zero, RatQ.inv_mul_cancel hv2]
      · change RatQ.inv (v 2) * (0 - v 1 * 0) = 0
        rw [RatQ.mul_zero, RatQ.sub_zero, RatQ.mul_zero]
    rw [← hsub]
    exact U.smul_mem _ _ (U.sub_mem hJv (U.smul_mem _ _ he0))
  have he2 : U.mem (stdBasis 2) := by
    have hsub : vecScale (RatQ.inv (v 2))
        (vecSub (vecSub v (vecScale (v 0) (stdBasis 0))) (vecScale (v 1) (stdBasis 1))) =
        stdBasis 2 := by
      apply vec3_ext
      · change RatQ.inv (v 2) * ((v 0 - v 0 * 1) - v 1 * 0) = 0
        rw [RatQ.mul_one, RatQ.sub_self, RatQ.mul_zero, RatQ.sub_zero, RatQ.mul_zero]
      · change RatQ.inv (v 2) * ((v 1 - v 0 * 0) - v 1 * 1) = 0
        rw [RatQ.mul_zero, RatQ.sub_zero, RatQ.mul_one, RatQ.sub_self, RatQ.mul_zero]
      · change RatQ.inv (v 2) * ((v 2 - v 0 * 0) - v 1 * 0) = 1
        rw [RatQ.mul_zero, RatQ.sub_zero, RatQ.mul_zero, RatQ.sub_zero, RatQ.inv_mul_cancel hv2]
    rw [← hsub]
    exact U.smul_mem _ _ (U.sub_mem (U.sub_mem hvU (U.smul_mem _ _ he0)) (U.smul_mem _ _ he1))
  apply Subspace.ext
  intro w
  constructor
  · intro _; trivial
  · intro _
    have hw : w = vecAdd (vecAdd (vecScale (w 0) (stdBasis 0)) (vecScale (w 1) (stdBasis 1)))
        (vecScale (w 2) (stdBasis 2)) := by
      apply vec3_ext
      · change w 0 = (w 0 * 1 + w 1 * 0) + w 2 * 0
        rw [RatQ.mul_one, RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
      · change w 1 = (w 0 * 0 + w 1 * 1) + w 2 * 0
        rw [RatQ.mul_zero, RatQ.mul_one, RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero]
      · change w 2 = (w 0 * 0 + w 1 * 0) + w 2 * 1
        rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.mul_one, RatQ.add_zero, RatQ.zero_add]
    rw [hw]
    exact U.add_mem _ _ (U.add_mem _ _ (U.smul_mem _ _ he0) (U.smul_mem _ _ he1)) (U.smul_mem _ _ he2)

theorem jordan3_inv_eq_chain2_of_coord1 {U : Subspace 3} (hinv : IsInvariant jordan3 U)
    (h2z : ∀ u, U.mem u → u 2 = 0) {v : Vec 3} (hvU : U.mem v) (hv1 : v 1 ≠ 0) : U = chain2 := by
  have hv2 : v 2 = 0 := h2z v hvU
  have hJv : U.mem (matVec jordan3 v) := hinv v hvU
  have he0 : U.mem (stdBasis 0) := by
    have hsc : vecScale (RatQ.inv (v 1)) (matVec jordan3 v) = stdBasis 0 := by
      rw [jordan3_vec, hv2]
      apply vec3_ext
      · change RatQ.inv (v 1) * v 1 = 1
        exact RatQ.inv_mul_cancel hv1
      · change RatQ.inv (v 1) * 0 = 0
        exact RatQ.mul_zero _
      · change RatQ.inv (v 1) * 0 = 0
        exact RatQ.mul_zero _
    rw [← hsc]
    exact U.smul_mem _ _ hJv
  have he1 : U.mem (stdBasis 1) := by
    have hsc : vecScale (RatQ.inv (v 1)) (vecSub v (vecScale (v 0) (stdBasis 0))) = stdBasis 1 := by
      apply vec3_ext
      · change RatQ.inv (v 1) * (v 0 - v 0 * 1) = 0
        rw [RatQ.mul_one, RatQ.sub_self, RatQ.mul_zero]
      · change RatQ.inv (v 1) * (v 1 - v 0 * 0) = 1
        rw [RatQ.mul_zero, RatQ.sub_zero, RatQ.inv_mul_cancel hv1]
      · change RatQ.inv (v 1) * (v 2 - v 0 * 0) = 0
        rw [hv2, RatQ.mul_zero, RatQ.sub_zero, RatQ.mul_zero]
    rw [← hsc]
    exact U.smul_mem _ _ (U.sub_mem hvU (U.smul_mem _ _ he0))
  apply Subspace.ext
  intro w
  constructor
  · intro hw i hi
    rcases i with ⟨iv, hilt⟩
    change 2 ≤ iv at hi
    match iv with
    | 2 => exact h2z w hw
    | 0 => omega
    | 1 => omega
    | _ + 3 => omega
  · intro hw
    have hw2 : w 2 = 0 := hw 2 (Nat.le_refl 2)
    have hrep : w = vecAdd (vecScale (w 0) (stdBasis 0)) (vecScale (w 1) (stdBasis 1)) := by
      apply vec3_ext
      · change w 0 = w 0 * 1 + w 1 * 0
        rw [RatQ.mul_one, RatQ.mul_zero, RatQ.add_zero]
      · change w 1 = w 0 * 0 + w 1 * 1
        rw [RatQ.mul_zero, RatQ.mul_one, RatQ.zero_add]
      · change w 2 = w 0 * 0 + w 1 * 0
        rw [hw2, RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]
    rw [hrep]
    exact U.add_mem _ _ (U.smul_mem _ _ he0) (U.smul_mem _ _ he1)

theorem jordan3_inv_eq_chain1_of_coord0 {U : Subspace 3}
    (h12z : ∀ u, U.mem u → u 1 = 0 ∧ u 2 = 0) {v : Vec 3} (hvU : U.mem v) (hv0 : v 0 ≠ 0) :
    U = chain1 := by
  have ⟨hv1, hv2⟩ := h12z v hvU
  have he0 : U.mem (stdBasis 0) := by
    have hsc : vecScale (RatQ.inv (v 0)) v = stdBasis 0 := by
      apply vec3_ext
      · change RatQ.inv (v 0) * v 0 = 1
        exact RatQ.inv_mul_cancel hv0
      · change RatQ.inv (v 0) * v 1 = 0
        rw [hv1, RatQ.mul_zero]
      · change RatQ.inv (v 0) * v 2 = 0
        rw [hv2, RatQ.mul_zero]
    rw [← hsc]
    exact U.smul_mem _ _ hvU
  apply Subspace.ext
  intro w
  constructor
  · intro hw i hi
    rcases i with ⟨iv, hilt⟩
    change 1 ≤ iv at hi
    match iv with
    | 1 => exact (h12z w hw).1
    | 2 => exact (h12z w hw).2
    | 0 => omega
    | _ + 3 => omega
  · intro hw
    have hw1 : w 1 = 0 := hw 1 (Nat.le_refl 1)
    have hw2 : w 2 = 0 := hw 2 (by decide)
    have hrep : w = vecScale (w 0) (stdBasis 0) := by
      apply vec3_ext
      · change w 0 = w 0 * 1
        rw [RatQ.mul_one]
      · change w 1 = w 0 * 0
        rw [hw1, RatQ.mul_zero]
      · change w 2 = w 0 * 0
        rw [hw2, RatQ.mul_zero]
    rw [hrep]
    exact U.smul_mem _ _ he0

theorem jordan3_inv_eq_chain0_of_zero {U : Subspace 3}
    (hz : ∀ u, U.mem u → u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) : U = chain0 := by
  rw [chain0_eq_bot]
  apply Subspace.ext
  intro w
  constructor
  · intro hw
    have ⟨h0, h1, h2⟩ := hz w hw
    exact vec3_ext h0 h1 h2
  · intro hw
    have hw0 : w = vecZero := hw
    rw [hw0]
    exact U.zero_mem

theorem jordan3_unichain_no_fifth_subspace (U : Subspace 3) (hinv : IsInvariant jordan3 U)
    (h0 : U ≠ chain0) (h1 : U ≠ chain1) (h2 : U ≠ chain2) (h3 : U ≠ chain3) : False := by
  have h2z : ∀ u, U.mem u → u 2 = 0 := by
    intro u hu
    by_cases hu2 : u 2 = 0
    · exact hu2
    · exact absurd (jordan3_inv_eq_chain3_of_coord2 hinv hu hu2) h3
  have h1z : ∀ u, U.mem u → u 1 = 0 := by
    intro u hu
    by_cases hu1 : u 1 = 0
    · exact hu1
    · exact absurd (jordan3_inv_eq_chain2_of_coord1 hinv h2z hu hu1) h2
  have h0z : ∀ u, U.mem u → u 0 = 0 := by
    intro u hu
    by_cases hu0 : u 0 = 0
    · exact hu0
    · exact absurd (jordan3_inv_eq_chain1_of_coord0 (fun w hw => ⟨h1z w hw, h2z w hw⟩) hu hu0) h1
  exact h0 (jordan3_inv_eq_chain0_of_zero (fun u hu => ⟨h0z u hu, h1z u hu, h2z u hu⟩))

theorem decidable_exists_fin (k : Nat) (P : Fin k → Prop) [∀ j, Decidable (P j)] :
    (∃ j : Fin k, P j) ∨ (∀ j : Fin k, ¬ P j) := by
  induction k with
  | zero => exact Or.inr (fun j => Fin.elim0 j)
  | succ m ih =>
    by_cases hlast : P ⟨m, Nat.lt_succ_self m⟩
    · exact Or.inl ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · rcases ih (fun j => P j.castSucc) with ⟨j, hj⟩ | hall
      · exact Or.inl ⟨j.castSucc, hj⟩
      · right
        intro j
        by_cases hj : j.val = m
        · have heq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj
          rw [heq]
          exact hlast
        · have hlt : j.val < m := by
            have := j.isLt
            omega
          have heq : j = (⟨j.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
          rw [heq]
          exact hall ⟨j.val, hlt⟩

theorem im_coord_zero_of_cols_zero {k : Nat} (M : Mat 3 k) (r : Fin 3)
    (hcols : ∀ j : Fin k, M r j = 0) : ∀ u, (Subspace.im M).mem u → u r = 0 := by
  intro u hu
  rcases hu with ⟨c, rfl⟩
  unfold matVec
  rw [finSum_ext (fun j => by rw [hcols j, RatQ.zero_mul])]
  exact finSum_const_zero k

theorem jordan3_unichain_classification_fg {k : Nat} (M : Mat 3 k)
    (hinv : IsInvariant jordan3 (Subspace.im M)) :
    Subspace.im M = chain0 ∨ Subspace.im M = chain1 ∨
    Subspace.im M = chain2 ∨ Subspace.im M = chain3 := by
  rcases decidable_exists_fin k (fun j => M 2 j ≠ 0) with ⟨j, hj⟩ | h2all
  · right; right; right
    have hcol : (Subspace.im M).mem (fun i => M i j) := ⟨stdBasis j, matVec_stdBasis M j⟩
    exact jordan3_inv_eq_chain3_of_coord2 hinv hcol hj
  · have h2z : ∀ j : Fin k, M 2 j = 0 := fun j => by
      by_cases h : M 2 j = 0
      · exact h
      · exact absurd h (h2all j)
    have h2u := im_coord_zero_of_cols_zero M 2 h2z
    rcases decidable_exists_fin k (fun j => M 1 j ≠ 0) with ⟨j, hj⟩ | h1all
    · right; right; left
      have hcol : (Subspace.im M).mem (fun i => M i j) := ⟨stdBasis j, matVec_stdBasis M j⟩
      exact jordan3_inv_eq_chain2_of_coord1 hinv h2u hcol hj
    · have h1z : ∀ j : Fin k, M 1 j = 0 := fun j => by
        by_cases h : M 1 j = 0
        · exact h
        · exact absurd h (h1all j)
      have h1u := im_coord_zero_of_cols_zero M 1 h1z
      rcases decidable_exists_fin k (fun j => M 0 j ≠ 0) with ⟨j, hj⟩ | h0all
      · right; left
        have hcol : (Subspace.im M).mem (fun i => M i j) := ⟨stdBasis j, matVec_stdBasis M j⟩
        exact jordan3_inv_eq_chain1_of_coord0 (fun u hu => ⟨h1u u hu, h2u u hu⟩) hcol hj
      · left
        have h0z : ∀ j : Fin k, M 0 j = 0 := fun j => by
          by_cases h : M 0 j = 0
          · exact h
          · exact absurd h (h0all j)
        have h0u := im_coord_zero_of_cols_zero M 0 h0z
        exact jordan3_inv_eq_chain0_of_zero (fun u hu => ⟨h0u u hu, h1u u hu, h2u u hu⟩)

theorem jordan3_chain1_no_invariant_complement (V : Subspace 3)
    (hinv : IsInvariant jordan3 V)
    (hinter : chain1.inter V = Subspace.bot 3)
    (hsum : chain1.sum V = Subspace.top 3) : False := by
  have he1_in : (chain1.sum V).mem (stdBasis 1) := by
    rw [hsum]
    trivial
  rcases he1_in with ⟨u, v, hu, hv, hadd⟩
  have hu1 : u 1 = 0 := hu 1 (Nat.le_refl 1)
  have hu2 : u 2 = 0 := hu 2 (by decide)
  have hv1 : v 1 = 1 := by
    have h1 := congrFun hadd 1
    unfold vecAdd at h1
    rw [hu1, RatQ.zero_add] at h1
    exact h1.symm
  have hv2 : v 2 = 0 := by
    have h2 := congrFun hadd 2
    unfold vecAdd at h2
    rw [hu2, RatQ.zero_add] at h2
    exact h2.symm
  have hJv : matVec jordan3 v = stdBasis 0 := by
    rw [jordan3_vec, hv1, hv2]
    exact vec3_ext rfl rfl rfl
  have he0_V : V.mem (stdBasis 0) := by
    rw [← hJv]
    exact hinv v hv
  have hc1 : chain1.mem (stdBasis 0) := by
    intro i hi
    rcases i with ⟨iv, hilt⟩
    change 1 ≤ iv at hi
    match iv with
    | 0 => omega
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  have hboth : (chain1.inter V).mem (stdBasis 0) := ⟨hc1, he0_V⟩
  rw [hinter] at hboth
  exact stdBasis_ne_zero 0 hboth

-- Diagonalizable Normal Operator Contrast (2^n Coordinate Invariant Subspaces)

def diagMat {n : Nat} (d : Vec n) : Mat n n :=
  fun i j => if i = j then d i else 0

theorem diagMat_symm {n : Nat} (d : Vec n) : matTrans (diagMat d) = diagMat d := by
  funext i j
  unfold matTrans diagMat
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · have hne : i ≠ j := fun heq => h heq.symm
    rw [ite_eq_right h, ite_eq_right hne]

theorem diagMat_normal {n : Nat} (d : Vec n) :
    matComm (matTrans (diagMat d)) (diagMat d) = matZero := by
  rw [diagMat_symm]
  funext i j
  unfold matComm matSub matZero
  exact RatQ.sub_self _

theorem diagMat_vec {n : Nat} (d v : Vec n) : matVec (diagMat d) v = fun i => d i * v i := by
  funext i
  unfold matVec diagMat
  rw [finSum_ext (g := fun j => if j = i then d i * v i else 0)]
  · exact finSum_single n i (d i * v i)
  · intro j
    by_cases h : j = i
    · rw [ite_eq_left h.symm, ite_eq_left h, h]
    · have hne : i ≠ j := fun heq => h heq.symm
      rw [ite_eq_right hne, ite_eq_right h, RatQ.zero_mul]

def coordMaskSubspace {n : Nat} (mask : Fin n → Bool) : Subspace n where
  mem v := ∀ i : Fin n, mask i = false → v i = 0
  zero_mem _ _ := rfl
  add_mem u v hu hv i hi := by
    unfold vecAdd
    rw [hu i hi, hv i hi, RatQ.add_zero]
  smul_mem c v hv i hi := by
    unfold vecScale
    rw [hv i hi, RatQ.mul_zero]

theorem diagMat_mask_invariant {n : Nat} (d : Vec n) (mask : Fin n → Bool) :
    IsInvariant (diagMat d) (coordMaskSubspace mask) := by
  intro v hv i hi
  rw [diagMat_vec]
  change d i * v i = 0
  rw [hv i hi, RatQ.mul_zero]

theorem coordMaskSubspace_injective {n : Nat} {m₁ m₂ : Fin n → Bool}
    (h : coordMaskSubspace m₁ = coordMaskSubspace m₂) : m₁ = m₂ := by
  funext k
  cases hm1 : m₁ k with
  | false =>
    cases hm2 : m₂ k with
    | false => rfl
    | true =>
      have hk2 : (coordMaskSubspace m₂).mem (stdBasis k) := by
        intro i hi
        have hne : i ≠ k := by
          intro heq
          rw [heq, hm2] at hi
          exact Bool.noConfusion hi
        unfold stdBasis
        exact ite_eq_right hne
      rw [← h] at hk2
      have h1 := hk2 k hm1
      unfold stdBasis at h1
      rw [ite_eq_left rfl] at h1
      exact False.elim (RatQ.one_ne_zero h1)
  | true =>
    cases hm2 : m₂ k with
    | true => rfl
    | false =>
      have hk1 : (coordMaskSubspace m₁).mem (stdBasis k) := by
        intro i hi
        have hne : i ≠ k := by
          intro heq
          rw [heq, hm1] at hi
          exact Bool.noConfusion hi
        unfold stdBasis
        exact ite_eq_right hne
      rw [h] at hk1
      have h1 := hk1 k hm2
      unfold stdBasis at h1
      rw [ite_eq_left rfl] at h1
      exact False.elim (RatQ.one_ne_zero h1)

def diag3 : Mat 3 3 := diagMat (vec3 1 2 3)

def mask3OfFin8 (idx : Fin 8) : Fin 3 → Bool :=
  fun i => ((idx.val / (2 ^ i.val)) % 2) == 1

def diag3InvFamily (idx : Fin 8) : Subspace 3 :=
  coordMaskSubspace (mask3OfFin8 idx)

theorem diag3_eight_distinct_invariants :
    (∀ idx : Fin 8, IsInvariant diag3 (diag3InvFamily idx)) ∧
    (∀ a b : Fin 8, a ≠ b → diag3InvFamily a ≠ diag3InvFamily b) := by
  refine ⟨fun idx => diagMat_mask_invariant (vec3 1 2 3) (mask3OfFin8 idx), ?_⟩
  have hmask_inj : ∀ a b : Fin 8, (∀ i : Fin 3, mask3OfFin8 a i = mask3OfFin8 b i) → a = b := by
    decide
  intro a b hne heq
  have hm : mask3OfFin8 a = mask3OfFin8 b := coordMaskSubspace_injective heq
  exact hne (hmask_inj a b (fun i => congrFun hm i))

theorem diag3_all_ones_cyclic : IsCyclic diag3 (vec3 1 1 1) := by
  apply (cyclic_dichotomy_3d diag3 (vec3 1 1 1)).mpr
  have h1 : matVec diag3 (vec3 1 1 1) = vec3 1 2 3 := by
    rw [diag3, diagMat_vec]
    apply vec3_ext
    · change (1 : RatQ) * 1 = 1; exact RatQ.mul_one 1
    · change (2 : RatQ) * 1 = 2; exact RatQ.mul_one 2
    · change (3 : RatQ) * 1 = 3; exact RatQ.mul_one 3
  have h2 : matVec diag3 (vec3 1 2 3) = vec3 1 4 9 := by
    rw [diag3, diagMat_vec]
    apply vec3_ext
    · change (1 : RatQ) * 1 = 1; exact RatQ.mul_one 1
    · change (2 : RatQ) * 2 = 4
      refine RatQ.sound ?_; unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt; decide
    · change (3 : RatQ) * 3 = 9
      refine RatQ.sound ?_; unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt; decide
  have hi1 : iterVec diag3 (vec3 1 1 1) 1 = vec3 1 2 3 := h1
  have hi2 : iterVec diag3 (vec3 1 1 1) 2 = vec3 1 4 9 := by
    rw [iterVec_succ, hi1]
    exact h2
  have hdet : det3 (krylovMat diag3 (vec3 1 1 1) 3) = 2 := by
    unfold det3 krylovMat
    change iterVec diag3 (vec3 1 1 1) 0 0 *
          (iterVec diag3 (vec3 1 1 1) 1 1 * iterVec diag3 (vec3 1 1 1) 2 2 -
            iterVec diag3 (vec3 1 1 1) 2 1 * iterVec diag3 (vec3 1 1 1) 1 2) -
        iterVec diag3 (vec3 1 1 1) 1 0 *
          (iterVec diag3 (vec3 1 1 1) 0 1 * iterVec diag3 (vec3 1 1 1) 2 2 -
            iterVec diag3 (vec3 1 1 1) 2 1 * iterVec diag3 (vec3 1 1 1) 0 2) +
      iterVec diag3 (vec3 1 1 1) 2 0 *
        (iterVec diag3 (vec3 1 1 1) 0 1 * iterVec diag3 (vec3 1 1 1) 1 2 -
          iterVec diag3 (vec3 1 1 1) 1 1 * iterVec diag3 (vec3 1 1 1) 0 2) = 2
    rw [iterVec_zero, hi1, hi2]
    change (1 : RatQ) * (2 * 9 - 4 * 3) - 1 * (1 * 9 - 4 * 1) + 1 * (1 * 3 - 2 * 1) = 2
    exact RatQ.sound (by decide)
  rw [hdet]
  exact RatQ.two_ne_zero

end ISPPureInit
