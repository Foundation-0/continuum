/-
SPDX-License-Identifier: Apache-2.0
ISPPureInit/InvariantSubspaceLattice.lean

Constructive invariant-subspace lattice theory over Vec n (Fin n -> RatQ):
  1. Constructive linear subspaces (`Subspace n`), lattice operations
     (`bot`, `top`, `inter`, `sum`, `ker`, `im`, `span`, `span1`, `orth`).
  2. Invariant-subspace lattice closure (`Lat(T)`): closure under `inter`,
     `sum`, `matPow`, `polyEvalMat`, `ker(p(T))`, `im(p(T))`, and orthogonal
     complement `U^perp` under `T^T` (and reducing complement for symmetric `T`).
  3. Exact Lomonosov / Commutant Lemma (`S T = T S` => `ker(S - lambda I)` and
     `im(S - lambda I)` are `T`-invariant) plus commuting involution projection
     splitting (`E_+- = (I +- sigma)/2`, `Z^2 +- XZ = 2 X^2 E_+-`).
  4. Exact Block-Triangular Reduction Equivalence (`U` is `T`-invariant iff in
     an adapted basis `P`, the lower-left block of `P^-1 T P` vanishes) and
     block-diagonal reducing equivalence.
  5. Explicit Rational Irreducibility Obstruction: `rotMat2 = [[0,-1],[1,0]]`
     has ZERO rational eigenvalues, ZERO 1D rational invariant subspaces, and
     NO proper non-trivial rational invariant subspaces (`Lat(rotMat2) = {bot, top}`),
     contrasted with the split reflection `reflMat2 = [[0,1],[1,0]]`.

Zero Mathlib, zero external packages, zero Float, zero Classical.choice.
Axioms <= {propext, Quot.sound}.
-/

import ISPPureInit.RatQ

namespace ISPPureInit

-- ============================================================================
-- 1. Constructive Linear Subspaces of Vec n
-- ============================================================================

structure Subspace (n : Nat) where
  mem : Vec n → Prop
  zero_mem : mem vecZero
  add_mem : ∀ u v, mem u → mem v → mem (vecAdd u v)
  smul_mem : ∀ c v, mem v → mem (vecScale c v)

namespace Subspace

theorem ext {n : Nat} {U V : Subspace n} (h : ∀ v, U.mem v ↔ V.mem v) : U = V := by
  cases U with
  | mk mU zU aU sU =>
    cases V with
    | mk mV zV aV sV =>
      have hm : mU = mV := funext (fun v => propext (h v))
      subst hm
      rfl

theorem neg_mem {n : Nat} (U : Subspace n) {v : Vec n} (hv : U.mem v) : U.mem (vecNeg v) := by
  have h := U.smul_mem (-1) v hv
  rw [vecScale_neg_one] at h
  exact h

theorem sub_mem {n : Nat} (U : Subspace n) {u v : Vec n} (hu : U.mem u) (hv : U.mem v) :
    U.mem (vecSub u v) := by
  have h : vecSub u v = vecAdd u (vecNeg v) := rfl
  rw [h]
  exact U.add_mem u (vecNeg v) hu (U.neg_mem hv)

def le {n : Nat} (U V : Subspace n) : Prop :=
  ∀ v, U.mem v → V.mem v

theorem le_refl {n : Nat} (U : Subspace n) : le U U := fun _ hv => hv

theorem le_trans {n : Nat} {U V W : Subspace n} (h1 : le U V) (h2 : le V W) : le U W :=
  fun v hv => h2 v (h1 v hv)

theorem le_antisymm {n : Nat} {U V : Subspace n} (h1 : le U V) (h2 : le V U) : U = V :=
  ext (fun v => ⟨h1 v, h2 v⟩)

def bot (n : Nat) : Subspace n where
  mem v := v = vecZero
  zero_mem := rfl
  add_mem _ _ hu hv := by rw [hu, hv, vecZero_add]
  smul_mem c _ hv := by rw [hv, vecScale_vecZero]

def top (n : Nat) : Subspace n where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial

def inter {n : Nat} (U V : Subspace n) : Subspace n where
  mem v := U.mem v ∧ V.mem v
  zero_mem := ⟨U.zero_mem, V.zero_mem⟩
  add_mem u v hu hv := ⟨U.add_mem u v hu.1 hv.1, V.add_mem u v hu.2 hv.2⟩
  smul_mem c v hv := ⟨U.smul_mem c v hv.1, V.smul_mem c v hv.2⟩

def sum {n : Nat} (U V : Subspace n) : Subspace n where
  mem w := ∃ u v, U.mem u ∧ V.mem v ∧ w = vecAdd u v
  zero_mem := ⟨vecZero, vecZero, U.zero_mem, V.zero_mem, (vecZero_add vecZero).symm⟩
  add_mem w₁ w₂ h₁ h₂ := by
    rcases h₁ with ⟨u₁, v₁, hu₁, hv₁, rfl⟩
    rcases h₂ with ⟨u₂, v₂, hu₂, hv₂, rfl⟩
    refine ⟨vecAdd u₁ u₂, vecAdd v₁ v₂, U.add_mem u₁ u₂ hu₁ hu₂, V.add_mem v₁ v₂ hv₁ hv₂, ?_⟩
    funext i
    unfold vecAdd
    rw [RatQ.add_assoc, RatQ.add_left_comm (v₁ i), ← RatQ.add_assoc]
  smul_mem c w hw := by
    rcases hw with ⟨u, v, hu, hv, rfl⟩
    refine ⟨vecScale c u, vecScale c v, U.smul_mem c u hu, V.smul_mem c v hv, ?_⟩
    exact vecScale_vecAdd c u v

def ker {m n : Nat} (A : Mat m n) : Subspace n where
  mem v := matVec A v = vecZero
  zero_mem := matVec_zero A
  add_mem u v hu hv := by rw [matVec_add, hu, hv, vecZero_add]
  smul_mem c v hv := by rw [matVec_smul, hv, vecScale_vecZero]

def im {m n : Nat} (A : Mat m n) : Subspace m where
  mem w := ∃ x : Vec n, matVec A x = w
  zero_mem := ⟨vecZero, matVec_zero A⟩
  add_mem w₁ w₂ h₁ h₂ := by
    rcases h₁ with ⟨x₁, rfl⟩
    rcases h₂ with ⟨x₂, rfl⟩
    exact ⟨vecAdd x₁ x₂, matVec_add A x₁ x₂⟩
  smul_mem c w hw := by
    rcases hw with ⟨x, rfl⟩
    exact ⟨vecScale c x, matVec_smul A c x⟩

def matOfCols {n k : Nat} (cols : Fin k → Vec n) : Mat n k :=
  fun i j => cols j i

def span {n k : Nat} (cols : Fin k → Vec n) : Subspace n :=
  im (matOfCols cols)

def span1 {n : Nat} (v : Vec n) : Subspace n where
  mem w := ∃ c : RatQ, w = vecScale c v
  zero_mem := ⟨0, (vecScale_zero v).symm⟩
  add_mem w₁ w₂ h₁ h₂ := by
    rcases h₁ with ⟨c₁, rfl⟩
    rcases h₂ with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, (vecScale_add c₁ c₂ v).symm⟩
  smul_mem c w hw := by
    rcases hw with ⟨d, rfl⟩
    exact ⟨c * d, (vecScale_mul c d v).symm⟩

def orth {n : Nat} (U : Subspace n) : Subspace n where
  mem v := ∀ u, U.mem u → dot u v = 0
  zero_mem u _ := dot_zero_right u
  add_mem v₁ v₂ h₁ h₂ u hu := by
    rw [dot_add_right, h₁ u hu, h₂ u hu, RatQ.add_zero]
  smul_mem c v hv u hu := by
    rw [dot_smul_right, hv u hu, RatQ.mul_zero]

-- Lattice order & algebraic identities

theorem bot_le {n : Nat} (U : Subspace n) : le (bot n) U := by
  intro v hv
  have hv0 : v = vecZero := hv
  rw [hv0]
  exact U.zero_mem

theorem le_top {n : Nat} (U : Subspace n) : le U (top n) := fun _ _ => trivial

theorem inter_le_left {n : Nat} (U V : Subspace n) : le (inter U V) U := fun _ h => h.1

theorem inter_le_right {n : Nat} (U V : Subspace n) : le (inter U V) V := fun _ h => h.2

theorem le_inter {n : Nat} {W U V : Subspace n} (h1 : le W U) (h2 : le W V) :
    le W (inter U V) := fun v hv => ⟨h1 v hv, h2 v hv⟩

theorem le_sum_left {n : Nat} (U V : Subspace n) : le U (sum U V) :=
  fun u hu => ⟨u, vecZero, hu, V.zero_mem, (vecAdd_zero u).symm⟩

theorem le_sum_right {n : Nat} (U V : Subspace n) : le V (sum U V) :=
  fun v hv => ⟨vecZero, v, U.zero_mem, hv, (vecZero_add v).symm⟩

theorem sum_le {n : Nat} {U V W : Subspace n} (h1 : le U W) (h2 : le V W) :
    le (sum U V) W := by
  intro w hw
  rcases hw with ⟨u, v, hu, hv, rfl⟩
  exact W.add_mem u v (h1 u hu) (h2 v hv)

theorem inter_comm {n : Nat} (U V : Subspace n) : inter U V = inter V U :=
  ext (fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)

theorem sum_comm {n : Nat} (U V : Subspace n) : sum U V = sum V U :=
  ext (fun _ => by
    constructor
    · intro ⟨u, v, hu, hv, h⟩
      exact ⟨v, u, hv, hu, by rw [h, vecAdd_comm]⟩
    · intro ⟨v, u, hv, hu, h⟩
      exact ⟨u, v, hu, hv, by rw [h, vecAdd_comm]⟩)

theorem orth_antitone {n : Nat} {U V : Subspace n} (h : le U V) : le (orth V) (orth U) :=
  fun _ hw u hu => hw u (h u hu)

theorem le_orth_orth {n : Nat} (U : Subspace n) : le U (orth (orth U)) := by
  intro u hu v hv
  rw [dot_comm]
  exact hv u hu

theorem orth_bot_eq_top (n : Nat) : orth (bot n) = top n := by
  apply ext
  intro v
  constructor
  · intro _; trivial
  · intro _ u hu
    have hu0 : u = vecZero := hu
    rw [hu0]
    exact dot_zero_left v

theorem orth_top_eq_bot (n : Nat) : orth (top n) = bot n := by
  apply ext
  intro v
  constructor
  · intro hv
    have hdot : normSq v = 0 := hv v trivial
    exact (normSq_eq_zero_iff v).mp hdot
  · intro hv u _
    have hv0 : v = vecZero := hv
    rw [hv0]
    exact dot_zero_right u

theorem mem_span_col {n k : Nat} (cols : Fin k → Vec n) (j : Fin k) :
    (span cols).mem (cols j) := by
  refine ⟨stdBasis j, ?_⟩
  rw [matVec_stdBasis]
  rfl

theorem mem_finComb {n k : Nat} (U : Subspace n) (cols : Fin k → Vec n)
    (hcols : ∀ j, U.mem (cols j)) (c : Vec k) :
    U.mem (matVec (matOfCols cols) c) := by
  induction k with
  | zero =>
    have hz : matVec (matOfCols cols) c = vecZero := funext (fun _ => rfl)
    rw [hz]
    exact U.zero_mem
  | succ m ih =>
    have hsplit : matVec (matOfCols cols) c =
        vecAdd (matVec (matOfCols (fun j : Fin m => cols j.castSucc)) (fun j => c j.castSucc))
          (vecScale (c ⟨m, Nat.lt_succ_self m⟩) (cols ⟨m, Nat.lt_succ_self m⟩)) := by
      funext i
      unfold matVec matOfCols vecAdd vecScale
      rw [finSum_succ]
      rw [RatQ.mul_comm (cols ⟨m, Nat.lt_succ_self m⟩ i) (c ⟨m, Nat.lt_succ_self m⟩)]
    rw [hsplit]
    exact U.add_mem _ _
      (ih (fun j => cols j.castSucc) (fun j => hcols j.castSucc) (fun j => c j.castSucc))
      (U.smul_mem _ _ (hcols ⟨m, Nat.lt_succ_self m⟩))

theorem span_le_iff {n k : Nat} (cols : Fin k → Vec n) (U : Subspace n) :
    le (span cols) U ↔ ∀ j, U.mem (cols j) := by
  constructor
  · intro h j
    exact h (cols j) (mem_span_col cols j)
  · intro h w hw
    rcases hw with ⟨c, rfl⟩
    exact mem_finComb U cols h c

theorem mem_span1_self {n : Nat} (v : Vec n) : (span1 v).mem v :=
  ⟨1, (vecScale_one v).symm⟩

end Subspace

-- ============================================================================
-- 2. Invariant Subspace Lattice Closure (Lat(T))
-- ============================================================================

def IsInvariant {n : Nat} (T : Mat n n) (U : Subspace n) : Prop :=
  ∀ v, U.mem v → U.mem (matVec T v)

theorem isInvariant_bot {n : Nat} (T : Mat n n) : IsInvariant T (Subspace.bot n) := by
  intro v hv
  have hv0 : v = vecZero := hv
  rw [hv0]
  exact matVec_zero T

theorem isInvariant_top {n : Nat} (T : Mat n n) : IsInvariant T (Subspace.top n) :=
  fun _ _ => trivial

theorem isInvariant_inter {n : Nat} {T : Mat n n} {U V : Subspace n}
    (hU : IsInvariant T U) (hV : IsInvariant T V) : IsInvariant T (U.inter V) :=
  fun v hv => ⟨hU v hv.1, hV v hv.2⟩

theorem isInvariant_sum {n : Nat} {T : Mat n n} {U V : Subspace n}
    (hU : IsInvariant T U) (hV : IsInvariant T V) : IsInvariant T (U.sum V) := by
  intro w hw
  rcases hw with ⟨u, v, hu, hv, rfl⟩
  exact ⟨matVec T u, matVec T v, hU u hu, hV v hv, matVec_add T u v⟩

theorem isInvariant_pow {n : Nat} {T : Mat n n} {U : Subspace n}
    (hU : IsInvariant T U) (k : Nat) : IsInvariant (matPow T k) U := by
  induction k with
  | zero =>
    intro v hv
    rw [matPow_zero, matVec_id]
    exact hv
  | succ m ih =>
    intro v hv
    rw [matPow_succ, matVec_matMul]
    exact hU _ (ih v hv)

theorem isInvariant_poly {n : Nat} {T : Mat n n} {U : Subspace n}
    (hU : IsInvariant T U) (p : List RatQ) : IsInvariant (polyEvalMat p T) U := by
  induction p with
  | nil =>
    intro v _
    unfold polyEvalMat
    rw [matVec_matZero]
    exact U.zero_mem
  | cons c cs ih =>
    intro v hv
    unfold polyEvalMat
    rw [matVec_matAdd, matVec_matScale, matVec_id, matVec_matMul]
    exact U.add_mem _ _ (U.smul_mem c v hv) (hU _ (ih v hv))

theorem isInvariant_orth_transpose {n : Nat} {T : Mat n n} {U : Subspace n}
    (hU : IsInvariant T U) : IsInvariant (matTrans T) (U.orth) := by
  intro v hv u hu
  rw [← dot_matVec_left T u v]
  exact hv (matVec T u) (hU u hu)

theorem isInvariant_orth_of_symmetric {n : Nat} {T : Mat n n} {U : Subspace n}
    (hsym : matTrans T = T) (hU : IsInvariant T U) : IsInvariant T (U.orth) := by
  have h := isInvariant_orth_transpose hU
  rw [hsym] at h
  exact h

theorem isInvariant_span_iff {n k : Nat} (T : Mat n n) (cols : Fin k → Vec n) :
    IsInvariant T (Subspace.span cols) ↔ ∀ j, (Subspace.span cols).mem (matVec T (cols j)) := by
  constructor
  · intro h j
    exact h (cols j) (Subspace.mem_span_col cols j)
  · intro h w hw
    rcases hw with ⟨c, rfl⟩
    have hcomp : matVec T (matVec (Subspace.matOfCols cols) c) =
        matVec (Subspace.matOfCols (fun j => matVec T (cols j))) c := by
      rw [← matVec_matMul]
      funext i
      unfold matVec matMul Subspace.matOfCols
      rfl
    rw [hcomp]
    exact Subspace.mem_finComb (Subspace.span cols) (fun j => matVec T (cols j)) h c

theorem isInvariant_span1_iff_eigen {n : Nat} (T : Mat n n) (v : Vec n) :
    IsInvariant T (Subspace.span1 v) ↔ ∃ lam : RatQ, matVec T v = vecScale lam v := by
  constructor
  · intro h
    exact h v (Subspace.mem_span1_self v)
  · intro ⟨lam, hlam⟩ w hw
    rcases hw with ⟨c, rfl⟩
    refine ⟨c * lam, ?_⟩
    rw [matVec_smul, hlam, vecScale_mul]

-- ============================================================================
-- 3. Lomonosov / Commutant Lemma & Involution Projection Splitting
-- ============================================================================

def Commutes {n : Nat} (S T : Mat n n) : Prop :=
  matMul S T = matMul T S

def matShift {n : Nat} (S : Mat n n) (lam : RatQ) : Mat n n :=
  matSub S (matScale lam matId)

theorem commutes_shift {n : Nat} {S T : Mat n n} (h : Commutes S T) (lam : RatQ) :
    Commutes (matShift S lam) T := by
  unfold Commutes at h ⊢
  unfold matShift
  rw [matMul_sub_left, matMul_sub_right, matMul_scale_left, matMul_scale_right,
    matMul_id_left, matMul_id_right, h]

theorem commutes_poly {n : Nat} {S T : Mat n n} (h : Commutes S T) (p : List RatQ) :
    Commutes (polyEvalMat p S) T :=
  (polyEvalMat_comm h.symm p).symm

theorem commutant_ker_invariant {n : Nat} {S T : Mat n n} (h : Commutes S T) :
    IsInvariant T (Subspace.ker S) := by
  intro v hv
  change matVec S (matVec T v) = vecZero
  rw [← matVec_matMul, h, matVec_matMul]
  have hv0 : matVec S v = vecZero := hv
  rw [hv0, matVec_zero]

theorem commutant_im_invariant {n : Nat} {S T : Mat n n} (h : Commutes S T) :
    IsInvariant T (Subspace.im S) := by
  intro w hw
  rcases hw with ⟨x, rfl⟩
  refine ⟨matVec T x, ?_⟩
  rw [← matVec_matMul, h, matVec_matMul]

theorem isInvariant_ker_poly {n : Nat} (T : Mat n n) (p : List RatQ) :
    IsInvariant T (Subspace.ker (polyEvalMat p T)) :=
  commutant_ker_invariant (polyEvalMat_comm_self T p).symm

theorem isInvariant_im_poly {n : Nat} (T : Mat n n) (p : List RatQ) :
    IsInvariant T (Subspace.im (polyEvalMat p T)) :=
  commutant_im_invariant (polyEvalMat_comm_self T p).symm

theorem lomonosov_commutant_eigenspace_invariant {n : Nat} {S T : Mat n n}
    (h : Commutes S T) (lam : RatQ) :
    IsInvariant T (Subspace.ker (matShift S lam)) :=
  commutant_ker_invariant (commutes_shift h lam)

theorem lomonosov_commutant_range_invariant {n : Nat} {S T : Mat n n}
    (h : Commutes S T) (lam : RatQ) :
    IsInvariant T (Subspace.im (matShift S lam)) :=
  commutant_im_invariant (commutes_shift h lam)

theorem lomonosov_commutant_poly_ker_invariant {n : Nat} {S T : Mat n n}
    (h : Commutes S T) (p : List RatQ) :
    IsInvariant T (Subspace.ker (polyEvalMat p S)) :=
  commutant_ker_invariant (commutes_poly h p)

theorem lomonosov_commutant_poly_im_invariant {n : Nat} {S T : Mat n n}
    (h : Commutes S T) (p : List RatQ) :
    IsInvariant T (Subspace.im (polyEvalMat p S)) :=
  commutant_im_invariant (commutes_poly h p)

theorem lomonosov_nontrivial_invariant_of_commutant_eigen {n : Nat} {S T : Mat n n}
    (hST : Commutes S T) (lam : RatQ) (v w : Vec n)
    (hv_ne : v ≠ vecZero) (hv_eig : matVec S v = vecScale lam v)
    (hw_non : matVec (matShift S lam) w ≠ vecZero) :
    IsInvariant T (Subspace.ker (matShift S lam)) ∧
    Subspace.ker (matShift S lam) ≠ Subspace.bot n ∧
    Subspace.ker (matShift S lam) ≠ Subspace.top n := by
  refine ⟨lomonosov_commutant_eigenspace_invariant hST lam, ?_, ?_⟩
  · intro hbot
    have hv_in : (Subspace.ker (matShift S lam)).mem v := by
      change matVec (matShift S lam) v = vecZero
      unfold matShift
      rw [matVec_matSub, matVec_matScale, matVec_id, hv_eig]
      funext i
      exact RatQ.sub_self _
    rw [hbot] at hv_in
    exact hv_ne hv_in
  · intro htop
    have hw_in : (Subspace.ker (matShift S lam)).mem w := by
      rw [htop]
      trivial
    exact hw_non hw_in

-- Commuting Involution Spectral Splitting (Z^2 +/- XZ = 2 X^2 E_+/-)

def splitProjPos {n : Nat} (sigma : Mat n n) : Mat n n :=
  matScale RatQ.half (matAdd matId sigma)

def splitProjNeg {n : Nat} (sigma : Mat n n) : Mat n n :=
  matScale RatQ.half (matSub matId sigma)

theorem splitProj_sum_eq_id {n : Nat} (sigma : Mat n n) :
    matAdd (splitProjPos sigma) (splitProjNeg sigma) = matId := by
  funext i j
  unfold splitProjPos splitProjNeg matAdd matSub matScale
  rw [← RatQ.left_distrib]
  have h1 : (matId i j + sigma i j) + (matId i j - sigma i j) = matId i j + matId i j := by
    rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_left_comm (sigma i j),
      RatQ.add_neg_cancel, RatQ.add_zero]
  rw [h1, RatQ.left_distrib, ← RatQ.right_distrib, RatQ.half_add_half, RatQ.one_mul]

theorem splitProjPos_idempotent {n : Nat} {sigma : Mat n n} (hinv : matMul sigma sigma = matId) :
    matMul (splitProjPos sigma) (splitProjPos sigma) = splitProjPos sigma := by
  unfold splitProjPos
  rw [matMul_scale_left, matMul_scale_right, matMul_add_left, matMul_add_right, matMul_add_right]
  rw [matMul_id_left, matMul_id_left, matMul_id_right, hinv]
  funext i j
  unfold matScale matAdd
  have hdup : (matId i j + sigma i j) + (sigma i j + matId i j) =
      2 * (matId i j + sigma i j) := by
    rw [RatQ.add_comm (sigma i j) (matId i j)]
    have h2 : (2 : RatQ) = 1 + 1 := by
      refine RatQ.sound ?_
      unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
      decide
    rw [h2, RatQ.right_distrib, RatQ.one_mul]
  rw [hdup, ← RatQ.mul_assoc RatQ.half 2, RatQ.half_mul_two, RatQ.one_mul]

theorem splitProjNeg_idempotent {n : Nat} {sigma : Mat n n} (hinv : matMul sigma sigma = matId) :
    matMul (splitProjNeg sigma) (splitProjNeg sigma) = splitProjNeg sigma := by
  unfold splitProjNeg
  rw [matMul_scale_left, matMul_scale_right, matMul_sub_left, matMul_sub_right, matMul_sub_right]
  rw [matMul_id_left, matMul_id_left, matMul_id_right, hinv]
  funext i j
  unfold matScale matSub
  have hdup : (matId i j - sigma i j) - (sigma i j - matId i j) =
      2 * (matId i j - sigma i j) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    rw [RatQ.add_comm (-(sigma i j)) (matId i j)]
    have h2 : (2 : RatQ) = 1 + 1 := by
      refine RatQ.sound ?_
      unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
      decide
    rw [h2, RatQ.right_distrib, RatQ.one_mul]
  rw [hdup, ← RatQ.mul_assoc RatQ.half 2, RatQ.half_mul_two, RatQ.one_mul]

theorem splitProj_orth_pos_neg {n : Nat} {sigma : Mat n n} (hinv : matMul sigma sigma = matId) :
    matMul (splitProjPos sigma) (splitProjNeg sigma) = matZero := by
  unfold splitProjPos splitProjNeg
  rw [matMul_scale_left, matMul_scale_right, matMul_add_left, matMul_sub_right, matMul_sub_right]
  rw [matMul_id_left, matMul_id_left, matMul_id_right, hinv]
  funext i j
  unfold matScale matAdd matSub matZero
  have h0 : (matId i j - sigma i j) + (sigma i j - matId i j) = 0 := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.add_assoc,
      ← RatQ.add_assoc (-(sigma i j)), RatQ.neg_add_cancel, RatQ.zero_add, RatQ.add_neg_cancel]
  rw [h0, RatQ.mul_zero, RatQ.mul_zero]

theorem splitProj_direct_sum {n : Nat} {sigma : Mat n n} (hinv : matMul sigma sigma = matId) :
    (Subspace.im (splitProjPos sigma)).inter (Subspace.im (splitProjNeg sigma)) = Subspace.bot n ∧
    (Subspace.im (splitProjPos sigma)).sum (Subspace.im (splitProjNeg sigma)) = Subspace.top n := by
  constructor
  · apply Subspace.ext
    intro v
    constructor
    · intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      change v = vecZero
      have h1 : matVec (splitProjPos sigma) v = v := by
        rw [← hx, ← matVec_matMul, splitProjPos_idempotent hinv]
      have h2 : matVec (splitProjPos sigma) v = vecZero := by
        rw [← hy, ← matVec_matMul, splitProj_orth_pos_neg hinv, matVec_matZero]
      rw [← h1, h2]
    · intro hv
      have hv0 : v = vecZero := hv
      rw [hv0]
      exact ⟨(Subspace.im (splitProjPos sigma)).zero_mem, (Subspace.im (splitProjNeg sigma)).zero_mem⟩
  · apply Subspace.ext
    intro v
    constructor
    · intro _; trivial
    · intro _
      refine ⟨matVec (splitProjPos sigma) v, matVec (splitProjNeg sigma) v,
        ⟨v, rfl⟩, ⟨v, rfl⟩, ?_⟩
      rw [← matVec_matAdd, splitProj_sum_eq_id, matVec_id]

theorem split_operator_quadratic_pos {n : Nat} {X sigma : Mat n n}
    (hinv : matMul sigma sigma = matId) (hcomm : Commutes X sigma) :
    matAdd (matMul (matMul X sigma) (matMul X sigma)) (matMul X (matMul X sigma)) =
    matScale 2 (matMul (matMul X X) (splitProjPos sigma)) := by
  have hz2 : matMul (matMul X sigma) (matMul X sigma) = matMul X X := by
    calc matMul (matMul X sigma) (matMul X sigma)
        = matMul X (matMul (matMul sigma X) sigma) := by rw [matMul_assoc, ← matMul_assoc sigma]
      _ = matMul X (matMul (matMul X sigma) sigma) := by rw [hcomm.symm]
      _ = matMul X (matMul X (matMul sigma sigma)) := by rw [matMul_assoc X sigma sigma]
      _ = matMul X (matMul X matId) := by rw [hinv]
      _ = matMul X X := by rw [matMul_id_right]
  rw [hz2]
  unfold splitProjPos
  rw [matMul_scale_right, ← matScale_mul, RatQ.two_mul_half, matScale_one,
    matMul_add_right, matMul_id_right, matMul_assoc]

theorem split_operator_quadratic_neg {n : Nat} {X sigma : Mat n n}
    (hinv : matMul sigma sigma = matId) (hcomm : Commutes X sigma) :
    matSub (matMul (matMul X sigma) (matMul X sigma)) (matMul X (matMul X sigma)) =
    matScale 2 (matMul (matMul X X) (splitProjNeg sigma)) := by
  have hz2 : matMul (matMul X sigma) (matMul X sigma) = matMul X X := by
    calc matMul (matMul X sigma) (matMul X sigma)
        = matMul X (matMul (matMul sigma X) sigma) := by rw [matMul_assoc, ← matMul_assoc sigma]
      _ = matMul X (matMul (matMul X sigma) sigma) := by rw [hcomm.symm]
      _ = matMul X (matMul X (matMul sigma sigma)) := by rw [matMul_assoc X sigma sigma]
      _ = matMul X (matMul X matId) := by rw [hinv]
      _ = matMul X X := by rw [matMul_id_right]
  rw [hz2]
  unfold splitProjNeg
  rw [matMul_scale_right, ← matScale_mul, RatQ.two_mul_half, matScale_one,
    matMul_sub_right, matMul_id_right, matMul_assoc]

theorem splitProj_commutant_invariant {n : Nat} {sigma T : Mat n n} (hcomm : Commutes sigma T) :
    IsInvariant T (Subspace.im (splitProjPos sigma)) ∧
    IsInvariant T (Subspace.im (splitProjNeg sigma)) := by
  have hcPos : Commutes (splitProjPos sigma) T := by
    unfold Commutes at hcomm ⊢
    unfold splitProjPos
    rw [matMul_scale_left, matMul_scale_right, matMul_add_left, matMul_add_right,
      matMul_id_left, matMul_id_right, hcomm]
  have hcNeg : Commutes (splitProjNeg sigma) T := by
    unfold Commutes at hcomm ⊢
    unfold splitProjNeg
    rw [matMul_scale_left, matMul_scale_right, matMul_sub_left, matMul_sub_right,
      matMul_id_left, matMul_id_right, hcomm]
  exact ⟨commutant_im_invariant hcPos, commutant_im_invariant hcNeg⟩

-- ============================================================================
-- 4. Exact Block-Triangular Reduction Equivalence
-- ============================================================================

def coordSubspace (n k : Nat) : Subspace n where
  mem v := ∀ i : Fin n, k ≤ i.val → v i = 0
  zero_mem _ _ := rfl
  add_mem u v hu hv i hi := by
    unfold vecAdd
    rw [hu i hi, hv i hi, RatQ.add_zero]
  smul_mem c v hv i hi := by
    unfold vecScale
    rw [hv i hi, RatQ.mul_zero]

def compCoordSubspace (n k : Nat) : Subspace n where
  mem v := ∀ i : Fin n, i.val < k → v i = 0
  zero_mem _ _ := rfl
  add_mem u v hu hv i hi := by
    unfold vecAdd
    rw [hu i hi, hv i hi, RatQ.add_zero]
  smul_mem c v hv i hi := by
    unfold vecScale
    rw [hv i hi, RatQ.mul_zero]

def HasVanishingLowerLeftBlock {n : Nat} (M : Mat n n) (k : Nat) : Prop :=
  ∀ i j : Fin n, k ≤ i.val → j.val < k → M i j = 0

def HasVanishingUpperRightBlock {n : Nat} (M : Mat n n) (k : Nat) : Prop :=
  ∀ i j : Fin n, i.val < k → k ≤ j.val → M i j = 0

theorem block_triangular_coord_iff {n : Nat} (M : Mat n n) (k : Nat) :
    IsInvariant M (coordSubspace n k) ↔ HasVanishingLowerLeftBlock M k := by
  constructor
  · intro hinv i j hi hj
    have hej : (coordSubspace n k).mem (stdBasis j) := by
      intro r hr
      unfold stdBasis
      have hne : r ≠ j := by
        intro heq
        have hv : r.val = j.val := congrArg Fin.val heq
        omega
      exact ite_eq_right hne
    have hmej := hinv (stdBasis j) hej i hi
    rw [matVec_stdBasis] at hmej
    exact hmej
  · intro hblock v hv i hi
    unfold matVec
    rw [finSum_ext (g := fun _ => (0 : RatQ))]
    · exact finSum_const_zero n
    · intro j
      by_cases hj : j.val < k
      · rw [hblock i j hi hj, RatQ.zero_mul]
      · have hjge : k ≤ j.val := by omega
        rw [hv j hjge, RatQ.mul_zero]

theorem block_upper_coord_iff {n : Nat} (M : Mat n n) (k : Nat) :
    IsInvariant M (compCoordSubspace n k) ↔ HasVanishingUpperRightBlock M k := by
  constructor
  · intro hinv i j hi hj
    have hej : (compCoordSubspace n k).mem (stdBasis j) := by
      intro r hr
      unfold stdBasis
      have hne : r ≠ j := by
        intro heq
        have hv : r.val = j.val := congrArg Fin.val heq
        omega
      exact ite_eq_right hne
    have hmej := hinv (stdBasis j) hej i hi
    rw [matVec_stdBasis] at hmej
    exact hmej
  · intro hblock v hv i hi
    unfold matVec
    rw [finSum_ext (g := fun _ => (0 : RatQ))]
    · exact finSum_const_zero n
    · intro j
      by_cases hj : k ≤ j.val
      · rw [hblock i j hi hj, RatQ.zero_mul]
      · have hjlt : j.val < k := by omega
        rw [hv j hjlt, RatQ.mul_zero]

def adaptedSubspace {n : Nat} (Pinv : Mat n n) (k : Nat) : Subspace n where
  mem v := (coordSubspace n k).mem (matVec Pinv v)
  zero_mem := by
    rw [matVec_zero]
    exact (coordSubspace n k).zero_mem
  add_mem u v hu hv := by
    rw [matVec_add]
    exact (coordSubspace n k).add_mem _ _ hu hv
  smul_mem c v hv := by
    rw [matVec_smul]
    exact (coordSubspace n k).smul_mem c _ hv

def adaptedCompSubspace {n : Nat} (Pinv : Mat n n) (k : Nat) : Subspace n where
  mem v := (compCoordSubspace n k).mem (matVec Pinv v)
  zero_mem := by
    rw [matVec_zero]
    exact (compCoordSubspace n k).zero_mem
  add_mem u v hu hv := by
    rw [matVec_add]
    exact (compCoordSubspace n k).add_mem _ _ hu hv
  smul_mem c v hv := by
    rw [matVec_smul]
    exact (compCoordSubspace n k).smul_mem c _ hv

def matConj {n : Nat} (Pinv T P : Mat n n) : Mat n n :=
  matMul Pinv (matMul T P)

theorem adaptedSubspace_iff_basis_image {n : Nat} {P Pinv : Mat n n}
    (hPPinv : matMul P Pinv = matId) (hPinvP : matMul Pinv P = matId)
    (k : Nat) (v : Vec n) :
    (adaptedSubspace Pinv k).mem v ↔ ∃ c : Vec n, (coordSubspace n k).mem c ∧ matVec P c = v := by
  constructor
  · intro hv
    refine ⟨matVec Pinv v, hv, ?_⟩
    rw [← matVec_matMul, hPPinv, matVec_id]
  · intro ⟨c, hc, hPc⟩
    change (coordSubspace n k).mem (matVec Pinv v)
    rw [← hPc, ← matVec_matMul, hPinvP, matVec_id]
    exact hc

theorem block_triangular_reduction_iff {n : Nat} {T P Pinv : Mat n n}
    (hPPinv : matMul P Pinv = matId) (hPinvP : matMul Pinv P = matId) (k : Nat) :
    IsInvariant T (adaptedSubspace Pinv k) ↔ HasVanishingLowerLeftBlock (matConj Pinv T P) k := by
  rw [← block_triangular_coord_iff (matConj Pinv T P) k]
  constructor
  · intro hinv c hc
    have hv : (adaptedSubspace Pinv k).mem (matVec P c) := by
      change (coordSubspace n k).mem (matVec Pinv (matVec P c))
      rw [← matVec_matMul, hPinvP, matVec_id]
      exact hc
    have hTv := hinv (matVec P c) hv
    unfold matConj
    rw [matVec_matMul, matVec_matMul]
    exact hTv
  · intro hinv v hv
    change (coordSubspace n k).mem (matVec Pinv (matVec T v))
    have hrew : matVec Pinv (matVec T v) = matVec (matConj Pinv T P) (matVec Pinv v) := by
      unfold matConj
      rw [matVec_matMul, matVec_matMul, ← matVec_matMul P Pinv, hPPinv, matVec_id]
    rw [hrew]
    exact hinv (matVec Pinv v) hv

theorem block_diagonal_reducing_iff {n : Nat} {T P Pinv : Mat n n}
    (hPPinv : matMul P Pinv = matId) (hPinvP : matMul Pinv P = matId) (k : Nat) :
    (IsInvariant T (adaptedSubspace Pinv k) ∧ IsInvariant T (adaptedCompSubspace Pinv k)) ↔
    (HasVanishingLowerLeftBlock (matConj Pinv T P) k ∧
     HasVanishingUpperRightBlock (matConj Pinv T P) k) := by
  have h1 := block_triangular_reduction_iff (T := T) hPPinv hPinvP k
  have h2 : IsInvariant T (adaptedCompSubspace Pinv k) ↔
      HasVanishingUpperRightBlock (matConj Pinv T P) k := by
    rw [← block_upper_coord_iff (matConj Pinv T P) k]
    constructor
    · intro hinv c hc
      have hv : (adaptedCompSubspace Pinv k).mem (matVec P c) := by
        change (compCoordSubspace n k).mem (matVec Pinv (matVec P c))
        rw [← matVec_matMul, hPinvP, matVec_id]
        exact hc
      have hTv := hinv (matVec P c) hv
      unfold matConj
      rw [matVec_matMul, matVec_matMul]
      exact hTv
    · intro hinv v hv
      change (compCoordSubspace n k).mem (matVec Pinv (matVec T v))
      have hrew : matVec Pinv (matVec T v) = matVec (matConj Pinv T P) (matVec Pinv v) := by
        unfold matConj
        rw [matVec_matMul, matVec_matMul, ← matVec_matMul P Pinv, hPPinv, matVec_id]
      rw [hrew]
      exact hinv (matVec Pinv v) hv
  exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩

-- ============================================================================
-- 5. Rational Irreducible-Over-Q No-1D-Invariant-Subspace Obstruction
-- ============================================================================

def rotMat2 : Mat 2 2 := mat2 0 (-1) 1 0

theorem rotMat2_vec (v : Vec 2) : matVec rotMat2 v = vec2 (-(v 1)) (v 0) := by
  apply vec2_ext
  · unfold matVec rotMat2
    rw [finSum_two]
    change (0 : RatQ) * v 0 + (-1) * v 1 = -(v 1)
    rw [RatQ.zero_mul, RatQ.zero_add, RatQ.neg_one_mul]
  · unfold matVec rotMat2
    rw [finSum_two]
    change (1 : RatQ) * v 0 + 0 * v 1 = v 0
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero]

theorem rotMat2_sq_eq_neg_id : matMul rotMat2 rotMat2 = matNeg matId := by
  funext i j
  rcases i with ⟨iv, hilt⟩
  rcases j with ⟨jv, hjlt⟩
  match iv, jv with
  | 0, 0 =>
    unfold matMul rotMat2 matNeg matId
    rw [finSum_two]
    change (0 : RatQ) * 0 + (-1) * 1 = -1
    rw [RatQ.zero_mul, RatQ.zero_add, RatQ.mul_one]
  | 0, 1 =>
    unfold matMul rotMat2 matNeg matId
    rw [finSum_two]
    change (0 : RatQ) * (-1) + (-1) * 0 = -(0 : RatQ)
    rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.neg_zero]
  | 1, 0 =>
    unfold matMul rotMat2 matNeg matId
    rw [finSum_two]
    change (1 : RatQ) * 0 + 0 * 1 = -(0 : RatQ)
    rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero, RatQ.neg_zero]
  | 1, 1 =>
    unfold matMul rotMat2 matNeg matId
    rw [finSum_two]
    change (1 : RatQ) * (-1) + 0 * 0 = -1
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero]
  | _ + 2, _ => omega
  | _, _ + 2 => omega

theorem rotMat2_no_rational_eigenvalue (lam : RatQ) (v : Vec 2)
    (heig : matVec rotMat2 v = vecScale lam v) : v = vecZero := by
  rw [rotMat2_vec] at heig
  have h0 : -(v 1) = lam * v 0 := congrFun heig 0
  have h1 : v 0 = lam * v 1 := congrFun heig 1
  have hquad : (lam * lam + 1) * v 1 = 0 := by
    calc (lam * lam + 1) * v 1
        = lam * (lam * v 1) + 1 * v 1 := by rw [RatQ.right_distrib, RatQ.mul_assoc]
      _ = lam * v 0 + v 1 := by rw [← h1, RatQ.one_mul]
      _ = -(v 1) + v 1 := by rw [← h0]
      _ = 0 := RatQ.neg_add_cancel (v 1)
  have hv1 : v 1 = 0 := by
    rcases (RatQ.mul_eq_zero_iff (lam * lam + 1) (v 1)).mp hquad with hlam | hv1
    · exact absurd hlam (RatQ.sq_add_one_ne_zero lam)
    · exact hv1
  have hv0 : v 0 = 0 := by
    rw [h1, hv1, RatQ.mul_zero]
  exact vec2_ext hv0 hv1

theorem rotMat2_no_1d_invariant_subspace (v : Vec 2) (hv : v ≠ vecZero) :
    ¬ IsInvariant rotMat2 (Subspace.span1 v) := by
  intro hinv
  rcases (isInvariant_span1_iff_eigen rotMat2 v).mp hinv with ⟨lam, hlam⟩
  exact hv (rotMat2_no_rational_eigenvalue lam v hlam)

theorem rotMat2_irreducible_over_Q (U : Subspace 2) (v : Vec 2)
    (hinv : IsInvariant rotMat2 U) (hvU : U.mem v) (hv : v ≠ vecZero) :
    U = Subspace.top 2 := by
  apply Subspace.ext
  intro w
  constructor
  · intro _; trivial
  · intro _
    let a : RatQ := v 0
    let b : RatQ := v 1
    let d : RatQ := a * a + b * b
    have hd : d ≠ 0 := by
      intro hd0
      have ⟨ha, hb⟩ := (RatQ.sq_add_sq_eq_zero_iff a b).mp hd0
      exact hv (vec2_ext ha hb)
    let c1 : RatQ := (a * w 0 + b * w 1) / d
    let c2 : RatQ := (-(b * w 0) + a * w 1) / d
    have hcomb : vecAdd (vecScale c1 v) (vecScale c2 (matVec rotMat2 v)) = w := by
      rw [rotMat2_vec]
      apply vec2_ext
      · change c1 * a + c2 * (-b) = w 0
        have hnum : (a * w 0 + b * w 1) * a + (-(b * w 0) + a * w 1) * (-b) = d * w 0 := by
          rw [RatQ.right_distrib, RatQ.right_distrib, RatQ.mul_neg, RatQ.neg_mul, RatQ.neg_neg,
            RatQ.mul_neg]
          have t1 : a * w 0 * a = a * a * w 0 := by
            rw [RatQ.mul_right_comm]
          have t2 : b * w 1 * a = a * b * w 1 := by
            rw [RatQ.mul_right_comm, RatQ.mul_comm b a]
          have t3 : b * w 0 * b = b * b * w 0 := by
            rw [RatQ.mul_right_comm]
          have t4 : a * w 1 * b = a * b * w 1 := by
            rw [RatQ.mul_right_comm]
          rw [t1, t2, t3, t4]
          calc (a * a * w 0 + a * b * w 1) + (b * b * w 0 + -(a * b * w 1))
              = (a * a * w 0 + b * b * w 0) + (a * b * w 1 + -(a * b * w 1)) := by
                rw [RatQ.add_assoc, RatQ.add_left_comm (a * b * w 1), ← RatQ.add_assoc]
            _ = (a * a + b * b) * w 0 + 0 := by
                rw [RatQ.add_neg_cancel, ← RatQ.right_distrib]
            _ = d * w 0 := RatQ.add_zero _
        calc c1 * a + c2 * (-b)
            = ((a * w 0 + b * w 1) * a + (-(b * w 0) + a * w 1) * (-b)) * RatQ.inv d := by
              change (a * w 0 + b * w 1) * RatQ.inv d * a +
                  (-(b * w 0) + a * w 1) * RatQ.inv d * (-b) = _
              rw [RatQ.mul_right_comm _ (RatQ.inv d) a, RatQ.mul_right_comm _ (RatQ.inv d) (-b),
                ← RatQ.right_distrib]
          _ = (d * w 0) * RatQ.inv d := by rw [hnum]
          _ = w 0 * (d * RatQ.inv d) := by rw [RatQ.mul_comm d (w 0), RatQ.mul_assoc]
          _ = w 0 := by rw [RatQ.mul_inv_cancel hd, RatQ.mul_one]
      · change c1 * b + c2 * a = w 1
        have hnum : (a * w 0 + b * w 1) * b + (-(b * w 0) + a * w 1) * a = d * w 1 := by
          rw [RatQ.right_distrib, RatQ.right_distrib, RatQ.neg_mul]
          have t1 : a * w 0 * b = a * b * w 0 := by rw [RatQ.mul_right_comm]
          have t2 : b * w 1 * b = b * b * w 1 := by rw [RatQ.mul_right_comm]
          have t3 : b * w 0 * a = a * b * w 0 := by rw [RatQ.mul_right_comm, RatQ.mul_comm b a]
          have t4 : a * w 1 * a = a * a * w 1 := by rw [RatQ.mul_right_comm]
          rw [t1, t2, t3, t4]
          calc (a * b * w 0 + b * b * w 1) + (-(a * b * w 0) + a * a * w 1)
              = (a * a * w 1 + b * b * w 1) + (a * b * w 0 + -(a * b * w 0)) := by
                rw [RatQ.add_assoc, RatQ.add_left_comm (b * b * w 1), ← RatQ.add_assoc,
                  RatQ.add_comm (a * b * w 0 + -(a * b * w 0)), RatQ.add_comm (b * b * w 1)]
            _ = (a * a + b * b) * w 1 + 0 := by
                rw [RatQ.add_neg_cancel, ← RatQ.right_distrib]
            _ = d * w 1 := RatQ.add_zero _
        calc c1 * b + c2 * a
            = ((a * w 0 + b * w 1) * b + (-(b * w 0) + a * w 1) * a) * RatQ.inv d := by
              change (a * w 0 + b * w 1) * RatQ.inv d * b +
                  (-(b * w 0) + a * w 1) * RatQ.inv d * a = _
              rw [RatQ.mul_right_comm _ (RatQ.inv d) b, RatQ.mul_right_comm _ (RatQ.inv d) a,
                ← RatQ.right_distrib]
          _ = (d * w 1) * RatQ.inv d := by rw [hnum]
          _ = w 1 * (d * RatQ.inv d) := by rw [RatQ.mul_comm d (w 1), RatQ.mul_assoc]
          _ = w 1 := by rw [RatQ.mul_inv_cancel hd, RatQ.mul_one]
    rw [← hcomb]
    exact U.add_mem _ _ (U.smul_mem c1 v hvU) (U.smul_mem c2 (matVec rotMat2 v) (hinv v hvU))

-- Contrast: Rational split reflection [[0, 1], [1, 0]] DOES have proper 1D invariant subspaces

def reflMat2 : Mat 2 2 := mat2 0 1 1 0

theorem reflMat2_vec (v : Vec 2) : matVec reflMat2 v = vec2 (v 1) (v 0) := by
  apply vec2_ext
  · unfold matVec reflMat2
    rw [finSum_two]
    change (0 : RatQ) * v 0 + 1 * v 1 = v 1
    rw [RatQ.zero_mul, RatQ.zero_add, RatQ.one_mul]
  · unfold matVec reflMat2
    rw [finSum_two]
    change (1 : RatQ) * v 0 + 0 * v 1 = v 0
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero]

theorem reflMat2_has_nontrivial_invariant_pos :
    IsInvariant reflMat2 (Subspace.span1 (vec2 1 1)) ∧
    Subspace.span1 (vec2 1 1) ≠ Subspace.bot 2 ∧
    Subspace.span1 (vec2 1 1) ≠ Subspace.top 2 := by
  refine ⟨(isInvariant_span1_iff_eigen reflMat2 (vec2 1 1)).mpr ⟨1, ?_⟩, ?_, ?_⟩
  · rw [reflMat2_vec]
    apply vec2_ext
    · change (1 : RatQ) = 1 * 1
      rw [RatQ.one_mul]
    · change (1 : RatQ) = 1 * 1
      rw [RatQ.one_mul]
  · intro hbot
    have hmem : (Subspace.span1 (vec2 1 1)).mem (vec2 1 1) := Subspace.mem_span1_self (vec2 1 1)
    rw [hbot] at hmem
    have h0 : (1 : RatQ) = 0 := congrFun hmem 0
    exact RatQ.one_ne_zero h0
  · intro htop
    have hmem : (Subspace.span1 (vec2 1 1)).mem (vec2 1 0) := by
      rw [htop]
      trivial
    rcases hmem with ⟨c, hc⟩
    have h0 : (1 : RatQ) = c * 1 := congrFun hc 0
    have h1 : (0 : RatQ) = c * 1 := congrFun hc 1
    rw [RatQ.mul_one] at h0 h1
    rw [← h1] at h0
    exact RatQ.one_ne_zero h0

theorem reflMat2_has_nontrivial_invariant_neg :
    IsInvariant reflMat2 (Subspace.span1 (vec2 1 (-1))) ∧
    Subspace.span1 (vec2 1 (-1)) ≠ Subspace.bot 2 ∧
    Subspace.span1 (vec2 1 (-1)) ≠ Subspace.top 2 := by
  refine ⟨(isInvariant_span1_iff_eigen reflMat2 (vec2 1 (-1))).mpr ⟨-1, ?_⟩, ?_, ?_⟩
  · rw [reflMat2_vec]
    apply vec2_ext
    · change (-1 : RatQ) = (-1) * 1
      rw [RatQ.mul_one]
    · change (1 : RatQ) = (-1) * (-1)
      rw [RatQ.neg_mul_neg, RatQ.one_mul]
  · intro hbot
    have hmem : (Subspace.span1 (vec2 1 (-1))).mem (vec2 1 (-1)) :=
      Subspace.mem_span1_self (vec2 1 (-1))
    rw [hbot] at hmem
    have h0 : (1 : RatQ) = 0 := congrFun hmem 0
    exact RatQ.one_ne_zero h0
  · intro htop
    have hmem : (Subspace.span1 (vec2 1 (-1))).mem (vec2 1 0) := by
      rw [htop]
      trivial
    rcases hmem with ⟨c, hc⟩
    have h0 : (1 : RatQ) = c * 1 := congrFun hc 0
    have h1 : (0 : RatQ) = c * (-1) := congrFun hc 1
    rw [RatQ.mul_one] at h0
    rw [← h0, RatQ.one_mul] at h1
    exact RatQ.neg_one_ne_zero h1.symm

end ISPPureInit
