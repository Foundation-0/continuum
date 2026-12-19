/-
SPDX-License-Identifier: Apache-2.0
ISPPureInit/ShiftSequenceOperator.lean

Constructive finitely-supported rational sequence space c_00(Q) (`SeqQ`) and
non-normal unilateral shift operator theory:
  1. Quotient construction `SeqQ := Quot PreSeqQ.eqv` of finitely-supported
     sequences (`coeff : Nat -> RatQ`, `bound : Nat`, `vanish`), exact
     finitely-supported inner product `seqDot`, norm `seqNormSq`, and linear
     subspace lattice `SeqSubspace`.
  2. Unilateral right shift `R`, left shift `L`, weighted shifts `W_w` / `W_w^*`,
     rank-1 coordinate-0 projection `P_0`, exact adjoint identities (`R^* = L`,
     `W_w^*`), right-shift isometry `||Rx||^2 = ||x||^2`, and left-shift
     contraction defect `||Lx||^2 + x_0^2 = ||x||^2`.
  3. Exact Left-Inverse / Non-Invertibility Identity (`L o R = id`,
     `R o L = I - P_0 != id`, `R` injective and non-surjective).
  4. Exact Right-Shift Non-Normality (`[L, R] = L R - R L = P_0 != 0`, `P_0`
     idempotent, self-adjoint, rank-1 onto `e_0`) and weighted-shift
     self-commutator non-normality.
  5. Exact Beurling-Type Tail Invariant Chain (`T_k = {x | forall i < k, x_i = 0}`):
     `R`- and `W_w`-invariant, `T_k = im(R^k)`, strictly descending
     `T_{k+1} < T_k`, trivial intersection `bigcap_k T_k = {0}`, non-reducing
     (`T_k` not `L`-invariant for `k > 0`), and `e_0` cyclic for `R` in `c_00(Q)`.
  6. Exact Zero-Eigenvalue Obstruction: `R` (and every nonzero-weight `W_w`) has
     NO nonzero finitely-supported eigenvector for any `lambda in Q`; `L` has
     1D kernel `span{e_0}` at `lambda = 0` and NO nonzero finitely-supported
     eigenvector for `lambda != 0` (strict Law-4 `c_00(Q)` scope; zero `l^2` claim).

Zero Mathlib, zero external packages, zero Float, zero Classical.choice.
Axioms <= {propext, Quot.sound}.
-/

import ISPPureInit.RatQ

namespace ISPPureInit

-- ============================================================================
-- 1. Constructive Finitely-Supported Sequence Space SeqQ (c_00(Q))
-- ============================================================================

structure PreSeqQ where
  coeff : Nat → RatQ
  bound : Nat
  vanish : ∀ i : Nat, bound ≤ i → coeff i = 0

namespace PreSeqQ

def eqv (a b : PreSeqQ) : Prop :=
  ∀ i : Nat, a.coeff i = b.coeff i

theorem eqv_refl (a : PreSeqQ) : eqv a a := fun _ => rfl
theorem eqv_symm {a b : PreSeqQ} (h : eqv a b) : eqv b a := fun i => (h i).symm
theorem eqv_trans {a b c : PreSeqQ} (h1 : eqv a b) (h2 : eqv b c) : eqv a c :=
  fun i => Eq.trans (h1 i) (h2 i)

def zero : PreSeqQ where
  coeff _ := 0
  bound := 0
  vanish _ _ := rfl

def add (a b : PreSeqQ) : PreSeqQ where
  coeff i := a.coeff i + b.coeff i
  bound := Nat.max a.bound b.bound
  vanish i hi := by
    have ha : a.bound ≤ i := Nat.le_trans (Nat.le_max_left a.bound b.bound) hi
    have hb : b.bound ≤ i := Nat.le_trans (Nat.le_max_right a.bound b.bound) hi
    rw [a.vanish i ha, b.vanish i hb, RatQ.add_zero]

def neg (a : PreSeqQ) : PreSeqQ where
  coeff i := -(a.coeff i)
  bound := a.bound
  vanish i hi := by
    rw [a.vanish i hi, RatQ.neg_zero]

def scale (c : RatQ) (a : PreSeqQ) : PreSeqQ where
  coeff i := c * a.coeff i
  bound := a.bound
  vanish i hi := by
    rw [a.vanish i hi, RatQ.mul_zero]

def basis (k : Nat) : PreSeqQ where
  coeff i := if i = k then 1 else 0
  bound := k + 1
  vanish i hi := by
    have hne : i ≠ k := by omega
    exact ite_eq_right hne

def rshift (a : PreSeqQ) : PreSeqQ where
  coeff i := match i with | 0 => 0 | j + 1 => a.coeff j
  bound := a.bound + 1
  vanish i hi := by
    cases i with
    | zero => rfl
    | succ j =>
      have hj : a.bound ≤ j := by omega
      exact a.vanish j hj

def lshift (a : PreSeqQ) : PreSeqQ where
  coeff i := a.coeff (i + 1)
  bound := a.bound
  vanish i hi := by
    have h1 : a.bound ≤ i + 1 := by omega
    exact a.vanish (i + 1) h1

def wshift (w : Nat → RatQ) (a : PreSeqQ) : PreSeqQ where
  coeff i := match i with | 0 => 0 | j + 1 => w j * a.coeff j
  bound := a.bound + 1
  vanish i hi := by
    cases i with
    | zero => rfl
    | succ j =>
      have hj : a.bound ≤ j := by omega
      change w j * a.coeff j = 0
      rw [a.vanish j hj, RatQ.mul_zero]

def wlshift (w : Nat → RatQ) (a : PreSeqQ) : PreSeqQ where
  coeff i := w i * a.coeff (i + 1)
  bound := a.bound
  vanish i hi := by
    have h1 : a.bound ≤ i + 1 := by omega
    rw [a.vanish (i + 1) h1, RatQ.mul_zero]

def proj0 (a : PreSeqQ) : PreSeqQ where
  coeff i := match i with | 0 => a.coeff 0 | _ + 1 => 0
  bound := 1
  vanish i hi := by
    cases i with
    | zero => omega
    | succ _ => rfl

def dot (a b : PreSeqQ) : RatQ :=
  finSum (Nat.max a.bound b.bound) (fun i => a.coeff i.val * b.coeff i.val)

theorem dot_eq_of_ge (a b : PreSeqQ) (N : Nat) (ha : a.bound ≤ N) (hb : b.bound ≤ N) :
    dot a b = finSum N (fun i => a.coeff i.val * b.coeff i.val) := by
  unfold dot
  have hmax : Nat.max a.bound b.bound ≤ N := Nat.max_le.mpr ⟨ha, hb⟩
  exact finSum_extend_zero (Nat.max a.bound b.bound) N hmax
    (fun k => a.coeff k * b.coeff k)
    (fun k hk => by
      have hka : a.bound ≤ k := Nat.le_trans (Nat.le_max_left a.bound b.bound) hk
      rw [a.vanish k hka, RatQ.zero_mul])

theorem dot_resp {a₁ a₂ b₁ b₂ : PreSeqQ} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    dot a₁ b₁ = dot a₂ b₂ := by
  let N := Nat.max (Nat.max a₁.bound b₁.bound) (Nat.max a₂.bound b₂.bound)
  have h1 : dot a₁ b₁ = finSum N (fun i => a₁.coeff i.val * b₁.coeff i.val) :=
    dot_eq_of_ge a₁ b₁ N
      (Nat.le_trans (Nat.le_max_left a₁.bound b₁.bound) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right a₁.bound b₁.bound) (Nat.le_max_left _ _))
  have h2 : dot a₂ b₂ = finSum N (fun i => a₂.coeff i.val * b₂.coeff i.val) :=
    dot_eq_of_ge a₂ b₂ N
      (Nat.le_trans (Nat.le_max_left a₂.bound b₂.bound) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right a₂.bound b₂.bound) (Nat.le_max_right _ _))
  rw [h1, h2]
  exact finSum_ext (fun i => by rw [ha i.val, hb i.val])

end PreSeqQ

def SeqQ : Type := Quot PreSeqQ.eqv

namespace SeqQ

def mk (a : PreSeqQ) : SeqQ := Quot.mk PreSeqQ.eqv a

theorem sound {a b : PreSeqQ} (h : PreSeqQ.eqv a b) : mk a = mk b :=
  Quot.sound h

def coeff (x : SeqQ) (i : Nat) : RatQ :=
  Quot.lift (fun a : PreSeqQ => a.coeff i) (fun _ _ h => h i) x

theorem ext {x y : SeqQ} (h : ∀ i : Nat, x.coeff i = y.coeff i) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact sound h

theorem exists_bound (x : SeqQ) : ∃ N : Nat, ∀ i : Nat, N ≤ i → x.coeff i = 0 := by
  induction x using Quot.ind with
  | _ a => exact ⟨a.bound, a.vanish⟩

def lift2 {α : Sort u} (f : PreSeqQ → PreSeqQ → α)
    (h : ∀ a₁ a₂ b₁ b₂, PreSeqQ.eqv a₁ a₂ → PreSeqQ.eqv b₁ b₂ → f a₁ b₁ = f a₂ b₂) :
    SeqQ → SeqQ → α :=
  Quot.lift
    (fun a => Quot.lift (f a) (fun b₁ b₂ hb => h a a b₁ b₂ (PreSeqQ.eqv_refl a) hb))
    (fun a₁ a₂ ha => funext (fun q =>
      @Quot.ind PreSeqQ PreSeqQ.eqv
        (fun q => Quot.lift (f a₁) (fun b₁ b₂ hb => h a₁ a₁ b₁ b₂ (PreSeqQ.eqv_refl a₁) hb) q =
          Quot.lift (f a₂) (fun b₁ b₂ hb => h a₂ a₂ b₁ b₂ (PreSeqQ.eqv_refl a₂) hb) q)
        (fun b => h a₁ a₂ b b ha (PreSeqQ.eqv_refl b)) q))

end SeqQ

def seqZero : SeqQ := SeqQ.mk PreSeqQ.zero

def seqAdd : SeqQ → SeqQ → SeqQ :=
  SeqQ.lift2 (fun a b => SeqQ.mk (PreSeqQ.add a b))
    (fun _ _ _ _ ha hb => SeqQ.sound (fun i => by
      change _ + _ = _ + _
      rw [ha i, hb i]))

def seqNeg : SeqQ → SeqQ :=
  Quot.lift (fun a => SeqQ.mk (PreSeqQ.neg a))
    (fun _ _ ha => SeqQ.sound (fun i => by
      change -(_ : RatQ) = -(_ : RatQ)
      rw [ha i]))

def seqSub (x y : SeqQ) : SeqQ := seqAdd x (seqNeg y)

def seqScale (c : RatQ) : SeqQ → SeqQ :=
  Quot.lift (fun a => SeqQ.mk (PreSeqQ.scale c a))
    (fun _ _ ha => SeqQ.sound (fun i => by
      change c * _ = c * _
      rw [ha i]))

def seqBasis (k : Nat) : SeqQ := SeqQ.mk (PreSeqQ.basis k)

def seqDot : SeqQ → SeqQ → RatQ :=
  SeqQ.lift2 PreSeqQ.dot (fun _ _ _ _ ha hb => PreSeqQ.dot_resp ha hb)

def seqNormSq (x : SeqQ) : RatQ := seqDot x x

-- Coordinate evaluation lemmas

theorem seqZero_coeff (i : Nat) : seqZero.coeff i = 0 := rfl

theorem seqAdd_coeff (x y : SeqQ) (i : Nat) :
    (seqAdd x y).coeff i = x.coeff i + y.coeff i := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => rfl

theorem seqNeg_coeff (x : SeqQ) (i : Nat) :
    (seqNeg x).coeff i = -(x.coeff i) := by
  induction x using Quot.ind with
  | _ a => rfl

theorem seqSub_coeff (x y : SeqQ) (i : Nat) :
    (seqSub x y).coeff i = x.coeff i - y.coeff i := by
  unfold seqSub
  rw [seqAdd_coeff, seqNeg_coeff]
  rfl

theorem seqScale_coeff (c : RatQ) (x : SeqQ) (i : Nat) :
    (seqScale c x).coeff i = c * x.coeff i := by
  induction x using Quot.ind with
  | _ a => rfl

theorem seqBasis_coeff (k i : Nat) :
    (seqBasis k).coeff i = if i = k then 1 else 0 := rfl

theorem seqBasis_ne_zero (k : Nat) : seqBasis k ≠ seqZero := by
  intro h
  have hk := congrArg (fun x : SeqQ => x.coeff k) h
  rw [seqBasis_coeff, ite_eq_left rfl, seqZero_coeff] at hk
  exact RatQ.one_ne_zero hk

-- Vector-space laws on SeqQ

theorem seqAdd_comm (x y : SeqQ) : seqAdd x y = seqAdd y x :=
  SeqQ.ext (fun i => by rw [seqAdd_coeff, seqAdd_coeff, RatQ.add_comm])

theorem seqAdd_assoc (x y z : SeqQ) : seqAdd (seqAdd x y) z = seqAdd x (seqAdd y z) :=
  SeqQ.ext (fun i => by
    rw [seqAdd_coeff, seqAdd_coeff, seqAdd_coeff, seqAdd_coeff, RatQ.add_assoc])

theorem seqZero_add (x : SeqQ) : seqAdd seqZero x = x :=
  SeqQ.ext (fun i => by rw [seqAdd_coeff, seqZero_coeff, RatQ.zero_add])

theorem seqAdd_zero (x : SeqQ) : seqAdd x seqZero = x :=
  SeqQ.ext (fun i => by rw [seqAdd_coeff, seqZero_coeff, RatQ.add_zero])

theorem seqScale_zero (x : SeqQ) : seqScale 0 x = seqZero :=
  SeqQ.ext (fun i => by rw [seqScale_coeff, seqZero_coeff, RatQ.zero_mul])

theorem seqScale_seqZero (c : RatQ) : seqScale c seqZero = seqZero :=
  SeqQ.ext (fun i => by rw [seqScale_coeff, seqZero_coeff, RatQ.mul_zero])

theorem seqScale_one (x : SeqQ) : seqScale 1 x = x :=
  SeqQ.ext (fun i => by rw [seqScale_coeff, RatQ.one_mul])

theorem seqDot_comm (x y : SeqQ) : seqDot x y = seqDot y x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreSeqQ.dot a b = PreSeqQ.dot b a
      let N := Nat.max a.bound b.bound
      rw [PreSeqQ.dot_eq_of_ge a b N (Nat.le_max_left _ _) (Nat.le_max_right _ _)]
      rw [PreSeqQ.dot_eq_of_ge b a N (Nat.le_max_right _ _) (Nat.le_max_left _ _)]
      exact finSum_ext (fun i => RatQ.mul_comm (a.coeff i.val) (b.coeff i.val))

theorem seqNormSq_nonneg (x : SeqQ) : 0 ≤ seqNormSq x := by
  induction x using Quot.ind with
  | _ a =>
    change 0 ≤ PreSeqQ.dot a a
    unfold PreSeqQ.dot
    exact finSum_nonneg _ _ (fun i => RatQ.sq_nonneg (a.coeff i.val))

theorem seqNormSq_eq_zero_iff (x : SeqQ) : seqNormSq x = 0 ↔ x = seqZero := by
  constructor
  · intro h
    induction x using Quot.ind with
    | _ a =>
      have hdot : finSum (Nat.max a.bound a.bound) (fun i => a.coeff i.val * a.coeff i.val) = 0 := h
      have hzero := finSum_eq_zero_of_nonneg (fun i => RatQ.sq_nonneg (a.coeff i.val)) hdot
      apply SeqQ.ext
      intro i
      change a.coeff i = 0
      by_cases hi : i < a.bound
      · have hlt : i < Nat.max a.bound a.bound := Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)
        exact (RatQ.sq_eq_zero_iff (a.coeff i)).mp (hzero ⟨i, hlt⟩)
      · exact a.vanish i (by omega)
  · intro h
    rw [h]
    rfl

-- ============================================================================
-- 2. Unilateral Right Shift, Left Shift, Weighted Shift, and Projection P_0
-- ============================================================================

def rightShift : SeqQ → SeqQ :=
  Quot.lift (fun a => SeqQ.mk (PreSeqQ.rshift a))
    (fun _ _ ha => SeqQ.sound (fun i => by
      cases i with
      | zero => rfl
      | succ j => exact ha j))

def leftShift : SeqQ → SeqQ :=
  Quot.lift (fun a => SeqQ.mk (PreSeqQ.lshift a))
    (fun _ _ ha => SeqQ.sound (fun i => ha (i + 1)))

def weightedShift (w : Nat → RatQ) : SeqQ → SeqQ :=
  Quot.lift (fun a => SeqQ.mk (PreSeqQ.wshift w a))
    (fun _ _ ha => SeqQ.sound (fun i => by
      cases i with
      | zero => rfl
      | succ j =>
        change w j * _ = w j * _
        rw [ha j]))

def weightedLeftShift (w : Nat → RatQ) : SeqQ → SeqQ :=
  Quot.lift (fun a => SeqQ.mk (PreSeqQ.wlshift w a))
    (fun _ _ ha => SeqQ.sound (fun i => by
      change w i * _ = w i * _
      rw [ha (i + 1)]))

def proj0 : SeqQ → SeqQ :=
  Quot.lift (fun a => SeqQ.mk (PreSeqQ.proj0 a))
    (fun _ _ ha => SeqQ.sound (fun i => by
      cases i with
      | zero => exact ha 0
      | succ _ => rfl))

def rightShiftPow : Nat → SeqQ → SeqQ
  | 0, x => x
  | k + 1, x => rightShift (rightShiftPow k x)

def leftShiftPow : Nat → SeqQ → SeqQ
  | 0, x => x
  | k + 1, x => leftShift (leftShiftPow k x)

theorem rightShift_coeff_zero (x : SeqQ) : (rightShift x).coeff 0 = 0 := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem rightShift_coeff_succ (x : SeqQ) (i : Nat) :
    (rightShift x).coeff (i + 1) = x.coeff i := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem leftShift_coeff (x : SeqQ) (i : Nat) :
    (leftShift x).coeff i = x.coeff (i + 1) := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem weightedShift_coeff_zero (w : Nat → RatQ) (x : SeqQ) :
    (weightedShift w x).coeff 0 = 0 := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem weightedShift_coeff_succ (w : Nat → RatQ) (x : SeqQ) (i : Nat) :
    (weightedShift w x).coeff (i + 1) = w i * x.coeff i := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem weightedLeftShift_coeff (w : Nat → RatQ) (x : SeqQ) (i : Nat) :
    (weightedLeftShift w x).coeff i = w i * x.coeff (i + 1) := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem proj0_coeff_zero (x : SeqQ) : (proj0 x).coeff 0 = x.coeff 0 := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem proj0_coeff_succ (x : SeqQ) (i : Nat) : (proj0 x).coeff (i + 1) = 0 := by
  induction x using Quot.ind with
  | _ _ => rfl

theorem rightShift_add (x y : SeqQ) :
    rightShift (seqAdd x y) = seqAdd (rightShift x) (rightShift y) := by
  apply SeqQ.ext
  intro i
  cases i with
  | zero =>
    rw [rightShift_coeff_zero, seqAdd_coeff, rightShift_coeff_zero, rightShift_coeff_zero,
      RatQ.add_zero]
  | succ j =>
    rw [rightShift_coeff_succ, seqAdd_coeff, seqAdd_coeff,
      rightShift_coeff_succ, rightShift_coeff_succ]

theorem rightShift_smul (c : RatQ) (x : SeqQ) :
    rightShift (seqScale c x) = seqScale c (rightShift x) := by
  apply SeqQ.ext
  intro i
  cases i with
  | zero =>
    rw [rightShift_coeff_zero, seqScale_coeff, rightShift_coeff_zero, RatQ.mul_zero]
  | succ j =>
    rw [rightShift_coeff_succ, seqScale_coeff, seqScale_coeff, rightShift_coeff_succ]

theorem rightShiftPow_coeff (k : Nat) (x : SeqQ) (i : Nat) :
    (rightShiftPow k x).coeff i = if i < k then 0 else x.coeff (i - k) := by
  induction k generalizing i with
  | zero =>
    have hnot : ¬ i < 0 := by omega
    rw [ite_eq_right hnot, Nat.sub_zero]
    rfl
  | succ m ih =>
    unfold rightShiftPow
    cases i with
    | zero =>
      rw [rightShift_coeff_zero, ite_eq_left (Nat.zero_lt_succ m)]
    | succ j =>
      rw [rightShift_coeff_succ, ih j]
      by_cases hlt : j < m
      · have hlt' : j + 1 < m + 1 := by omega
        rw [ite_eq_left hlt, ite_eq_left hlt']
      · have hlt' : ¬ (j + 1 < m + 1) := by omega
        rw [ite_eq_right hlt, ite_eq_right hlt', Nat.succ_sub_succ]

theorem leftShiftPow_coeff (k : Nat) (x : SeqQ) (i : Nat) :
    (leftShiftPow k x).coeff i = x.coeff (i + k) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero]
    rfl
  | succ m ih =>
    unfold leftShiftPow
    rw [leftShift_coeff, ih (i + 1)]
    have hidx : i + 1 + m = i + (m + 1) := by omega
    rw [hidx]

-- Exact adjoint and isometry identities on c_00(Q)

theorem finSum_shift_succ (N : Nat) (f : Nat → RatQ) :
    finSum (N + 1) (fun i => f i.val) = f 0 + finSum N (fun i => f (i.val + 1)) := by
  induction N with
  | zero =>
    unfold finSum
    unfold finSum
    rw [RatQ.zero_add, RatQ.add_zero]
  | succ k ih =>
    have hL : finSum (k + 1 + 1) (fun i => f i.val) =
        finSum (k + 1) (fun i => f i.val) + f (k + 1) := rfl
    have hR : finSum (k + 1) (fun i => f (i.val + 1)) =
        finSum k (fun i => f (i.val + 1)) + f (k + 1) := rfl
    rw [hL, hR, ih, RatQ.add_assoc]

theorem seqDot_rightShift_leftShift (x y : SeqQ) :
    seqDot (rightShift x) y = seqDot x (leftShift y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreSeqQ.dot (PreSeqQ.rshift a) b = PreSeqQ.dot a (PreSeqQ.lshift b)
      let N := Nat.max a.bound b.bound
      have h1 : PreSeqQ.dot (PreSeqQ.rshift a) b =
          finSum (N + 1) (fun i => (PreSeqQ.rshift a).coeff i.val * b.coeff i.val) :=
        PreSeqQ.dot_eq_of_ge (PreSeqQ.rshift a) b (N + 1)
          (Nat.succ_le_succ (Nat.le_max_left _ _))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ N))
      have h2 : PreSeqQ.dot a (PreSeqQ.lshift b) =
          finSum N (fun i => a.coeff i.val * (PreSeqQ.lshift b).coeff i.val) :=
        PreSeqQ.dot_eq_of_ge a (PreSeqQ.lshift b) N
          (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      rw [h1, h2, finSum_shift_succ N (fun k => (PreSeqQ.rshift a).coeff k * b.coeff k)]
      change (0 : RatQ) * b.coeff 0 + finSum N (fun i => a.coeff i.val * b.coeff (i.val + 1)) =
        finSum N (fun i => a.coeff i.val * b.coeff (i.val + 1))
      rw [RatQ.zero_mul, RatQ.zero_add]

theorem seqDot_weightedShift_adjoint (w : Nat → RatQ) (x y : SeqQ) :
    seqDot (weightedShift w x) y = seqDot x (weightedLeftShift w y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreSeqQ.dot (PreSeqQ.wshift w a) b = PreSeqQ.dot a (PreSeqQ.wlshift w b)
      let N := Nat.max a.bound b.bound
      have h1 : PreSeqQ.dot (PreSeqQ.wshift w a) b =
          finSum (N + 1) (fun i => (PreSeqQ.wshift w a).coeff i.val * b.coeff i.val) :=
        PreSeqQ.dot_eq_of_ge (PreSeqQ.wshift w a) b (N + 1)
          (Nat.succ_le_succ (Nat.le_max_left _ _))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ N))
      have h2 : PreSeqQ.dot a (PreSeqQ.wlshift w b) =
          finSum N (fun i => a.coeff i.val * (PreSeqQ.wlshift w b).coeff i.val) :=
        PreSeqQ.dot_eq_of_ge a (PreSeqQ.wlshift w b) N
          (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      rw [h1, h2, finSum_shift_succ N (fun k => (PreSeqQ.wshift w a).coeff k * b.coeff k)]
      change (0 : RatQ) * b.coeff 0 +
          finSum N (fun i => (w i.val * a.coeff i.val) * b.coeff (i.val + 1)) =
        finSum N (fun i => a.coeff i.val * (w i.val * b.coeff (i.val + 1)))
      rw [RatQ.zero_mul, RatQ.zero_add]
      exact finSum_ext (fun i => by
        rw [RatQ.mul_assoc, RatQ.mul_left_comm (w i.val) (a.coeff i.val)])

-- ============================================================================
-- 3. Left-Inverse / Non-Invertibility Identity & Right-Shift Non-Normality
-- ============================================================================

theorem leftShift_rightShift (x : SeqQ) : leftShift (rightShift x) = x := by
  apply SeqQ.ext
  intro i
  rw [leftShift_coeff, rightShift_coeff_succ]

theorem leftShiftPow_rightShiftPow (k : Nat) (x : SeqQ) :
    leftShiftPow k (rightShiftPow k x) = x := by
  apply SeqQ.ext
  intro i
  rw [leftShiftPow_coeff, rightShiftPow_coeff]
  have hnot : ¬ (i + k < k) := by omega
  rw [ite_eq_right hnot, Nat.add_sub_cancel]

theorem rightShift_isometry (x : SeqQ) : seqNormSq (rightShift x) = seqNormSq x := by
  unfold seqNormSq
  rw [seqDot_rightShift_leftShift, leftShift_rightShift]

theorem leftShift_contraction_identity (x : SeqQ) :
    seqNormSq (leftShift x) + x.coeff 0 * x.coeff 0 = seqNormSq x := by
  induction x using Quot.ind with
  | _ a =>
    change PreSeqQ.dot (PreSeqQ.lshift a) (PreSeqQ.lshift a) + a.coeff 0 * a.coeff 0 =
      PreSeqQ.dot a a
    have h1 : PreSeqQ.dot (PreSeqQ.lshift a) (PreSeqQ.lshift a) =
        finSum a.bound (fun i => a.coeff (i.val + 1) * a.coeff (i.val + 1)) :=
      PreSeqQ.dot_eq_of_ge (PreSeqQ.lshift a) (PreSeqQ.lshift a) a.bound
        (Nat.le_refl _) (Nat.le_refl _)
    have h2 : PreSeqQ.dot a a =
        finSum (a.bound + 1) (fun i => a.coeff i.val * a.coeff i.val) :=
      PreSeqQ.dot_eq_of_ge a a (a.bound + 1) (Nat.le_succ _) (Nat.le_succ _)
    rw [h1, h2, finSum_shift_succ a.bound (fun k => a.coeff k * a.coeff k), RatQ.add_comm]

theorem rightShift_leftShift_eq_sub_proj0 (x : SeqQ) :
    rightShift (leftShift x) = seqSub x (proj0 x) := by
  apply SeqQ.ext
  intro i
  cases i with
  | zero =>
    rw [rightShift_coeff_zero, seqSub_coeff, proj0_coeff_zero, RatQ.sub_self]
  | succ j =>
    rw [rightShift_coeff_succ, leftShift_coeff, seqSub_coeff, proj0_coeff_succ, RatQ.sub_zero]

theorem rightShift_leftShift_basis0 :
    rightShift (leftShift (seqBasis 0)) = seqZero := by
  apply SeqQ.ext
  intro i
  cases i with
  | zero => rw [rightShift_coeff_zero, seqZero_coeff]
  | succ j =>
    rw [rightShift_coeff_succ, leftShift_coeff, seqBasis_coeff, seqZero_coeff]
    have hne : j + 1 ≠ 0 := by omega
    exact ite_eq_right hne

theorem rightShift_leftShift_ne_id : ∃ x : SeqQ, rightShift (leftShift x) ≠ x := by
  refine ⟨seqBasis 0, ?_⟩
  rw [rightShift_leftShift_basis0]
  exact (seqBasis_ne_zero 0).symm

theorem rightShift_injective {x y : SeqQ} (h : rightShift x = rightShift y) : x = y := by
  calc x = leftShift (rightShift x) := (leftShift_rightShift x).symm
    _ = leftShift (rightShift y) := congrArg leftShift h
    _ = y := leftShift_rightShift y

theorem rightShift_not_surjective (x : SeqQ) : rightShift x ≠ seqBasis 0 := by
  intro h
  have h0 := congrArg (fun s : SeqQ => s.coeff 0) h
  rw [rightShift_coeff_zero, seqBasis_coeff, ite_eq_left rfl] at h0
  exact RatQ.one_ne_zero h0.symm

-- Exact Rank-1 Commutator Non-Normality: [L, R] = L R - R L = P_0 != 0

theorem commutator_leftShift_rightShift (x : SeqQ) :
    seqSub (leftShift (rightShift x)) (rightShift (leftShift x)) = proj0 x := by
  apply SeqQ.ext
  intro i
  rw [seqSub_coeff, leftShift_rightShift, rightShift_leftShift_eq_sub_proj0, seqSub_coeff]
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg,
    ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]

theorem proj0_idempotent (x : SeqQ) : proj0 (proj0 x) = proj0 x := by
  apply SeqQ.ext
  intro i
  cases i with
  | zero => rw [proj0_coeff_zero, proj0_coeff_zero]
  | succ j => rw [proj0_coeff_succ, proj0_coeff_succ]

theorem proj0_rank_one (x : SeqQ) : proj0 x = seqScale (x.coeff 0) (seqBasis 0) := by
  apply SeqQ.ext
  intro i
  cases i with
  | zero =>
    rw [proj0_coeff_zero, seqScale_coeff, seqBasis_coeff, ite_eq_left rfl, RatQ.mul_one]
  | succ j =>
    rw [proj0_coeff_succ, seqScale_coeff, seqBasis_coeff]
    have hne : j + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, RatQ.mul_zero]

theorem proj0_self_adjoint (x y : SeqQ) : seqDot (proj0 x) y = seqDot x (proj0 y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreSeqQ.dot (PreSeqQ.proj0 a) b = PreSeqQ.dot a (PreSeqQ.proj0 b)
      let N := Nat.max 1 (Nat.max a.bound b.bound)
      have h1 : PreSeqQ.dot (PreSeqQ.proj0 a) b =
          finSum (N + 1) (fun i => (PreSeqQ.proj0 a).coeff i.val * b.coeff i.val) :=
        PreSeqQ.dot_eq_of_ge (PreSeqQ.proj0 a) b (N + 1)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ N))
          (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_succ N))
      have h2 : PreSeqQ.dot a (PreSeqQ.proj0 b) =
          finSum (N + 1) (fun i => a.coeff i.val * (PreSeqQ.proj0 b).coeff i.val) :=
        PreSeqQ.dot_eq_of_ge a (PreSeqQ.proj0 b) (N + 1)
          (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_succ N))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ N))
      rw [h1, h2, finSum_shift_succ N (fun k => (PreSeqQ.proj0 a).coeff k * b.coeff k),
        finSum_shift_succ N (fun k => a.coeff k * (PreSeqQ.proj0 b).coeff k)]
      have hz1 : finSum N (fun i : Fin N => (PreSeqQ.proj0 a).coeff (i.val + 1) * b.coeff (i.val + 1)) = 0 := by
        rw [finSum_ext (g := fun _ => (0 : RatQ))]
        · exact finSum_const_zero N
        · intro i
          change (0 : RatQ) * b.coeff (i.val + 1) = 0
          exact RatQ.zero_mul _
      have hz2 : finSum N (fun i : Fin N => a.coeff (i.val + 1) * (PreSeqQ.proj0 b).coeff (i.val + 1)) = 0 := by
        rw [finSum_ext (g := fun _ => (0 : RatQ))]
        · exact finSum_const_zero N
        · intro i
          change a.coeff (i.val + 1) * 0 = 0
          exact RatQ.mul_zero _
      rw [hz1, hz2, RatQ.add_zero, RatQ.add_zero]
      rfl

theorem rightShift_nonnormal :
    ∃ x : SeqQ, leftShift (rightShift x) ≠ rightShift (leftShift x) := by
  refine ⟨seqBasis 0, ?_⟩
  intro h
  have hsub : seqSub (leftShift (rightShift (seqBasis 0))) (rightShift (leftShift (seqBasis 0))) =
      seqZero := by
    rw [h]
    exact SeqQ.ext (fun i => by rw [seqSub_coeff, seqZero_coeff, RatQ.sub_self])
  rw [commutator_leftShift_rightShift, proj0_rank_one, seqBasis_coeff, ite_eq_left rfl,
    seqScale_one] at hsub
  exact seqBasis_ne_zero 0 hsub

theorem weightedShift_commutator_coeff_zero (w : Nat → RatQ) (x : SeqQ) :
    (seqSub (weightedLeftShift w (weightedShift w x))
      (weightedShift w (weightedLeftShift w x))).coeff 0 = (w 0 * w 0) * x.coeff 0 := by
  rw [seqSub_coeff, weightedLeftShift_coeff, weightedShift_coeff_succ, weightedShift_coeff_zero,
    RatQ.sub_zero, RatQ.mul_assoc]

theorem weightedShift_commutator_coeff_succ (w : Nat → RatQ) (x : SeqQ) (i : Nat) :
    (seqSub (weightedLeftShift w (weightedShift w x))
      (weightedShift w (weightedLeftShift w x))).coeff (i + 1) =
    (w (i + 1) * w (i + 1) - w i * w i) * x.coeff (i + 1) := by
  rw [seqSub_coeff, weightedLeftShift_coeff, weightedShift_coeff_succ,
    weightedShift_coeff_succ, weightedLeftShift_coeff]
  rw [← RatQ.mul_assoc, ← RatQ.mul_assoc, ← RatQ.sub_mul]

theorem weightedShift_nonnormal_of_w0_ne_zero (w : Nat → RatQ) (hw0 : w 0 ≠ 0) :
    ∃ x : SeqQ, weightedLeftShift w (weightedShift w x) ≠
      weightedShift w (weightedLeftShift w x) := by
  refine ⟨seqBasis 0, ?_⟩
  intro heq
  have h0 := congrArg (fun s : SeqQ => s.coeff 0)
    (show seqSub (weightedLeftShift w (weightedShift w (seqBasis 0)))
        (weightedShift w (weightedLeftShift w (seqBasis 0))) = seqZero by
      rw [heq]
      exact SeqQ.ext (fun i => by rw [seqSub_coeff, seqZero_coeff, RatQ.sub_self]))
  rw [weightedShift_commutator_coeff_zero, seqBasis_coeff, ite_eq_left rfl, RatQ.mul_one,
    seqZero_coeff] at h0
  exact hw0 ((RatQ.sq_eq_zero_iff (w 0)).mp h0)

-- ============================================================================
-- 4. Beurling-Type Strictly Descending Tail Invariant Chain (T_k)
-- ============================================================================

structure SeqSubspace where
  mem : SeqQ → Prop
  zero_mem : mem seqZero
  add_mem : ∀ x y, mem x → mem y → mem (seqAdd x y)
  smul_mem : ∀ c x, mem x → mem (seqScale c x)

namespace SeqSubspace

theorem ext {U V : SeqSubspace} (h : ∀ x, U.mem x ↔ V.mem x) : U = V := by
  cases U with
  | mk mU zU aU sU =>
    cases V with
    | mk mV zV aV sV =>
      have hm : mU = mV := funext (fun x => propext (h x))
      subst hm
      rfl

def le (U V : SeqSubspace) : Prop :=
  ∀ x, U.mem x → V.mem x

def top : SeqSubspace where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial

def bot : SeqSubspace where
  mem x := x = seqZero
  zero_mem := rfl
  add_mem _ _ hx hy := by rw [hx, hy, seqZero_add]
  smul_mem c _ hx := by rw [hx, seqScale_seqZero]

end SeqSubspace

def IsSeqInvariant (T : SeqQ → SeqQ) (U : SeqSubspace) : Prop :=
  ∀ x, U.mem x → U.mem (T x)

def tailSubspace (k : Nat) : SeqSubspace where
  mem x := ∀ i : Nat, i < k → x.coeff i = 0
  zero_mem _ _ := rfl
  add_mem x y hx hy i hi := by
    rw [seqAdd_coeff, hx i hi, hy i hi, RatQ.add_zero]
  smul_mem c x hx i hi := by
    rw [seqScale_coeff, hx i hi, RatQ.mul_zero]

theorem tailSubspace_zero : tailSubspace 0 = SeqSubspace.top := by
  apply SeqSubspace.ext
  intro x
  constructor
  · intro _; trivial
  · intro _ i hi
    omega

theorem tailSubspace_rightShift_invariant (k : Nat) :
    IsSeqInvariant rightShift (tailSubspace k) := by
  intro x hx i hi
  cases i with
  | zero => exact rightShift_coeff_zero x
  | succ j =>
    rw [rightShift_coeff_succ]
    exact hx j (by omega)

theorem tailSubspace_weightedShift_invariant (w : Nat → RatQ) (k : Nat) :
    IsSeqInvariant (weightedShift w) (tailSubspace k) := by
  intro x hx i hi
  cases i with
  | zero => exact weightedShift_coeff_zero w x
  | succ j =>
    rw [weightedShift_coeff_succ, hx j (by omega), RatQ.mul_zero]

theorem tailSubspace_eq_im_rightShiftPow (k : Nat) (x : SeqQ) :
    (tailSubspace k).mem x ↔ ∃ y : SeqQ, rightShiftPow k y = x := by
  constructor
  · intro hx
    refine ⟨leftShiftPow k x, ?_⟩
    apply SeqQ.ext
    intro i
    rw [rightShiftPow_coeff]
    by_cases hi : i < k
    · rw [ite_eq_left hi]
      exact (hx i hi).symm
    · rw [ite_eq_right hi, leftShiftPow_coeff]
      have hidx : i - k + k = i := by omega
      rw [hidx]
  · intro ⟨y, hy⟩ i hi
    rw [← hy, rightShiftPow_coeff, ite_eq_left hi]

theorem tailSubspace_strictly_descending (k : Nat) :
    SeqSubspace.le (tailSubspace (k + 1)) (tailSubspace k) ∧
    tailSubspace (k + 1) ≠ tailSubspace k := by
  constructor
  · intro x hx i hi
    exact hx i (by omega)
  · intro heq
    have hk_in : (tailSubspace k).mem (seqBasis k) := by
      intro i hi
      rw [seqBasis_coeff]
      have hne : i ≠ k := by omega
      exact ite_eq_right hne
    rw [← heq] at hk_in
    have hbad := hk_in k (Nat.lt_succ_self k)
    rw [seqBasis_coeff, ite_eq_left rfl] at hbad
    exact RatQ.one_ne_zero hbad

theorem tailSubspace_inter_trivial (x : SeqQ) (h : ∀ k : Nat, (tailSubspace k).mem x) :
    x = seqZero := by
  apply SeqQ.ext
  intro i
  rw [seqZero_coeff]
  exact h (i + 1) i (Nat.lt_succ_self i)

theorem tailSubspace_not_leftShift_invariant (k : Nat) (hk : 0 < k) :
    ¬ IsSeqInvariant leftShift (tailSubspace k) := by
  intro hinv
  have hmem : (tailSubspace k).mem (seqBasis k) := by
    intro i hi
    rw [seqBasis_coeff]
    have hne : i ≠ k := by omega
    exact ite_eq_right hne
  have hl := hinv (seqBasis k) hmem (k - 1) (by omega)
  rw [leftShift_coeff, seqBasis_coeff] at hl
  have heq : k - 1 + 1 = k := by omega
  rw [heq, ite_eq_left rfl] at hl
  exact RatQ.one_ne_zero hl

def seqFinSum : (n : Nat) → (Fin n → SeqQ) → SeqQ
  | 0, _ => seqZero
  | n + 1, f => seqAdd (seqFinSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem seqFinSum_coeff (n : Nat) (f : Fin n → SeqQ) (idx : Nat) :
    (seqFinSum n f).coeff idx = finSum n (fun i => (f i).coeff idx) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold seqFinSum
    rw [seqAdd_coeff, ih, finSum_succ]

theorem rightShift_e0_cyclic_c00 (x : SeqQ) :
    ∃ N : Nat, x = seqFinSum N (fun j => seqScale (x.coeff j.val) (rightShiftPow j.val (seqBasis 0))) := by
  rcases x.exists_bound with ⟨N, hvan⟩
  refine ⟨N, ?_⟩
  apply SeqQ.ext
  intro i
  rw [seqFinSum_coeff]
  have hterm : ∀ j : Fin N,
      (seqScale (x.coeff j.val) (rightShiftPow j.val (seqBasis 0))).coeff i =
      if j.val = i then x.coeff i else 0 := by
    intro j
    rw [seqScale_coeff, rightShiftPow_coeff]
    by_cases hj : j.val = i
    · have hnot : ¬ (i < j.val) := by omega
      rw [ite_eq_right hnot, seqBasis_coeff]
      have hsub : i - j.val = 0 := by omega
      rw [hsub, ite_eq_left rfl, RatQ.mul_one, ite_eq_left hj, hj]
    · rw [ite_eq_right hj]
      by_cases hlt : i < j.val
      · rw [ite_eq_left hlt, RatQ.mul_zero]
      · rw [ite_eq_right hlt, seqBasis_coeff]
        have hne0 : i - j.val ≠ 0 := by omega
        rw [ite_eq_right hne0, RatQ.mul_zero]
  rw [finSum_ext hterm]
  by_cases hi : i < N
  · have hconv : finSum N (fun j : Fin N => if j.val = i then x.coeff i else 0) =
        finSum N (fun j : Fin N => if j = ⟨i, hi⟩ then x.coeff i else 0) := by
      refine finSum_ext (fun j => ?_)
      by_cases hj : j = ⟨i, hi⟩
      · have hv : j.val = i := congrArg Fin.val hj
        rw [ite_eq_left hv, ite_eq_left hj]
      · have hv : j.val ≠ i := fun h => hj (Fin.ext h)
        rw [ite_eq_right hv, ite_eq_right hj]
    rw [hconv, finSum_single N ⟨i, hi⟩ (x.coeff i)]
  · have hge : N ≤ i := by omega
    rw [hvan i hge]
    rw [finSum_ext (g := fun _ => (0 : RatQ))]
    · exact (finSum_const_zero N).symm
    · intro j
      have hne : j.val ≠ i := by
        have := j.isLt
        omega
      exact ite_eq_right hne

-- ============================================================================
-- 5. Zero-Eigenvalue Obstruction Over c_00(Q)
-- ============================================================================

theorem rightShift_no_eigenvalue (lam : RatQ) (x : SeqQ)
    (heig : rightShift x = seqScale lam x) : x = seqZero := by
  rcases x.exists_bound with ⟨N, hvan⟩
  have hdown : ∀ d : Nat, ∀ i : Nat, N ≤ i + d → x.coeff i = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact hvan i (by omega)
    | succ m ih =>
      intro i hi
      have hnext : x.coeff (i + 1) = 0 := ih (i + 1) (by omega)
      have hstep := congrArg (fun s : SeqQ => s.coeff (i + 1)) heig
      rw [rightShift_coeff_succ, seqScale_coeff, hnext, RatQ.mul_zero] at hstep
      exact hstep
  apply SeqQ.ext
  intro i
  rw [seqZero_coeff]
  exact hdown N i (by omega)

theorem weightedShift_no_eigenvalue (w : Nat → RatQ) (hw : ∀ i : Nat, w i ≠ 0)
    (lam : RatQ) (x : SeqQ) (heig : weightedShift w x = seqScale lam x) : x = seqZero := by
  rcases x.exists_bound with ⟨N, hvan⟩
  have hdown : ∀ d : Nat, ∀ i : Nat, N ≤ i + d → x.coeff i = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact hvan i (by omega)
    | succ m ih =>
      intro i hi
      have hnext : x.coeff (i + 1) = 0 := ih (i + 1) (by omega)
      have hstep := congrArg (fun s : SeqQ => s.coeff (i + 1)) heig
      rw [weightedShift_coeff_succ, seqScale_coeff, hnext, RatQ.mul_zero] at hstep
      rcases (RatQ.mul_eq_zero_iff (w i) (x.coeff i)).mp hstep with hwi | hxi
      · exact absurd hwi (hw i)
      · exact hxi
  apply SeqQ.ext
  intro i
  rw [seqZero_coeff]
  exact hdown N i (by omega)

theorem leftShift_zero_eigenvalue_ker (x : SeqQ) :
    leftShift x = seqZero ↔ x = seqScale (x.coeff 0) (seqBasis 0) := by
  constructor
  · intro h
    apply SeqQ.ext
    intro i
    cases i with
    | zero =>
      rw [seqScale_coeff, seqBasis_coeff, ite_eq_left rfl, RatQ.mul_one]
    | succ j =>
      have hj := congrArg (fun s : SeqQ => s.coeff j) h
      rw [leftShift_coeff, seqZero_coeff] at hj
      rw [seqScale_coeff, seqBasis_coeff]
      have hne : j + 1 ≠ 0 := by omega
      rw [ite_eq_right hne, RatQ.mul_zero]
      exact hj
  · intro h
    apply SeqQ.ext
    intro i
    rw [leftShift_coeff, h, seqScale_coeff, seqBasis_coeff, seqZero_coeff]
    have hne : i + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, RatQ.mul_zero]

theorem leftShift_no_nonzero_eigenvalue (lam : RatQ) (hlam : lam ≠ 0) (x : SeqQ)
    (heig : leftShift x = seqScale lam x) : x = seqZero := by
  rcases x.exists_bound with ⟨N, hvan⟩
  have hdown : ∀ d : Nat, ∀ i : Nat, N ≤ i + d → x.coeff i = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact hvan i (by omega)
    | succ m ih =>
      intro i hi
      have hnext : x.coeff (i + 1) = 0 := ih (i + 1) (by omega)
      have hstep := congrArg (fun s : SeqQ => s.coeff i) heig
      rw [leftShift_coeff, seqScale_coeff, hnext] at hstep
      rcases (RatQ.mul_eq_zero_iff lam (x.coeff i)).mp hstep.symm with hl | hxi
      · exact absurd hl hlam
      · exact hxi
  apply SeqQ.ext
  intro i
  rw [seqZero_coeff]
  exact hdown N i (by omega)

end ISPPureInit
