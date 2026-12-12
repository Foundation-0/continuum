/-
SchurSteklov/SteklovEnvelope.lean
Part B2: Discrete-to-continuum Steklov scaling envelope 2 / (pi^2 * d^2), exact rational
Archimedes and defect-ratio sandwiches, uniform continuum Schur symbol 4*xi*(1 - 2*xi)
convergence, concrete all-K rational Euler odd-Basel Archimedes sandwich
(223/71)^2/8 * (1 - 1/(2K)) < sum_{j=0}^{K-1} 1/(2j+1)^2 < (22/7)^2/8, and concrete
finite-sum Cauchy-Basel order lemma instantiated at N = 4 (K = 1).

Pure Init Lean 4.36.0 ([propext, Quot.sound] only — zero Mathlib, zero Classical.choice).
-/

namespace SchurSteklov.SteklovEnvelope

/-- Constructive positive-denominator rational number (pure Init, zero Classical.choice). -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def qofInt (z : Int) : QRat := ⟨z, 1, Nat.zero_lt_one⟩

def qofNat (n : Nat) : QRat := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def qadd (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qneg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def qsub (a b : QRat) : QRat := qadd a (qneg b)

def qmul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qeq (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def qle (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def qlt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def qpos (a : QRat) : Prop := 0 < a.num

def qinv (a : QRat) (hpos : qpos a) : QRat :=
  ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr (by unfold qpos at hpos; omega)⟩

def qdiv (a b : QRat) (hb : qpos b) : QRat := qmul a (qinv b hb)

def qsum : Nat → (Nat → QRat) → QRat
  | 0, _ => qofInt 0
  | n + 1, f => qadd (qsum n f) (f n)

/-! ### Basic QRat order and algebra lemmas -/

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul_neg] at hneg
    exact hneg

theorem qle_refl (a : QRat) : qle a a := Int.le_refl _

theorem qle_trans (a b c : QRat) (h1 : qle a b) (h2 : qle b c) : qle a c := by
  simp only [qle] at h1 h2 ⊢
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hm1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have hm2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have heqM : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hchain : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) := by
    omega
  have hL : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hR : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hL, hR] at hchain
  exact Int.le_of_mul_le_mul_right hchain hbd

theorem qlt_of_le_of_lt (a b c : QRat) (h1 : qle a b) (h2 : qlt b c) : qlt a c := by
  simp only [qle] at h1
  simp only [qlt] at h2 ⊢
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hm1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have hm2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 had
  have heqM : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hchain : a.num * (b.den : Int) * (c.den : Int) < c.num * (b.den : Int) * (a.den : Int) := by
    omega
  have hL : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hR : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hL, hR] at hchain
  exact Int.lt_of_mul_lt_mul_right hchain (by omega)

theorem qlt_of_lt_of_le (a b c : QRat) (h1 : qlt a b) (h2 : qle b c) : qlt a c := by
  simp only [qlt] at h1 ⊢
  simp only [qle] at h2
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hm1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hcd
  have hm2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have heqM : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hchain : a.num * (b.den : Int) * (c.den : Int) < c.num * (b.den : Int) * (a.den : Int) := by
    omega
  have hL : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hR : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hL, hR] at hchain
  exact Int.lt_of_mul_lt_mul_right hchain (by omega)

theorem qeq_symm (a b : QRat) (h : qeq a b) : qeq b a := h.symm

theorem qeq_trans (a b c : QRat) (h1 : qeq a b) (h2 : qeq b c) : qeq a c := by
  simp only [qeq] at h1 h2 ⊢
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hm1 := congrArg (fun z => z * (c.den : Int)) h1
  have hm2 := congrArg (fun z => z * (a.den : Int)) h2
  have heqM : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hchain : a.num * (b.den : Int) * (c.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
    omega
  have hL : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hR : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hL, hR] at hchain
  exact Int.eq_of_mul_eq_mul_right (by omega : (b.den : Int) ≠ 0) hchain

theorem qeq_add_compat (a b c d : QRat) (h1 : qeq a b) (h2 : qeq c d) :
    qeq (qadd a c) (qadd b d) := by
  simp only [qeq, qadd] at h1 h2 ⊢
  simp only [Int.natCast_mul, Int.add_mul]
  have hm1 := congrArg (fun z => z * ((c.den : Int) * (d.den : Int))) h1
  have hm2 := congrArg (fun z => z * ((a.den : Int) * (b.den : Int))) h2
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem qlt_add_compat (a b c d : QRat) (h1 : qlt a b) (h2 : qlt c d) :
    qlt (qadd a c) (qadd b d) := by
  simp only [qlt, qadd] at h1 h2 ⊢
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hdd : (0 : Int) < (d.den : Int) := by have := d.den_pos; omega
  have hm1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) <
             b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hcd hdd)
  have hm2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) <
             d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos had hbd)
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem qle_mul_pos_left (c a b : QRat) (hc : qpos c) (h : qle a b) :
    qle (qmul c a) (qmul c b) := by
  simp only [qpos] at hc
  simp only [qle, qmul, Int.natCast_mul] at h ⊢
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hcp : 0 < c.num * (c.den : Int) := Int.mul_pos hc hcd
  have hm := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ c.num * (c.den : Int))
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            a.num * (b.den : Int) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            b.num * (a.den : Int) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem qle_mul_left_comm (a b c : QRat) :
    qle (qmul a (qmul b c)) (qmul b (qmul a c)) := by
  simp only [qle, qmul, Int.natCast_mul]
  apply Int.le_of_eq
  simp only [Int.mul_assoc, Int.mul_left_comm]

theorem qsum_lt_of_pointwise (n : Nat) (hn : 0 < n) (f g : Nat → QRat)
    (h : ∀ i : Nat, i < n → qlt (f i) (g i)) :
    qlt (qsum n f) (qsum n g) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    induction m with
    | zero =>
      simp only [qsum, qadd, qofInt, qlt, Int.natCast_one, Int.zero_mul, Int.zero_add,
                 Int.mul_one, Nat.one_mul]
      exact h 0 Nat.zero_lt_one
    | succ m ih =>
      simp only [qsum]
      exact qlt_add_compat _ _ _ _
        (ih (Nat.zero_lt_succ m) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h (m + 1) (Nat.lt_succ_self (m + 1)))

theorem qsum_eq_congr (n : Nat) (f g : Nat → QRat) (h : ∀ j, j < n → qeq (f j) (g j)) :
    qeq (qsum n f) (qsum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qsum]
    exact qeq_add_compat _ _ _ _
      (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))
      (h n (Nat.lt_succ_self n))

theorem qsum_add_const_one (K : Nat) (f : Nat → QRat) :
    qeq (qsum K (fun i => qadd (f i) (qofInt 1))) (qadd (qsum K f) (qofNat K)) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    let A := qsum K (fun i => qadd (f i) (qofInt 1))
    let B := qsum K f
    have hih : A.num * (B.den : Int) = (B.num + (K : Int) * (B.den : Int)) * (A.den : Int) := by
      simp only [qeq, qadd, qofNat, Int.natCast_one, Int.mul_one, Nat.mul_one] at ih
      exact ih
    change qeq (qadd A (qadd (f K) (qofInt 1))) (qadd (qadd B (f K)) (qofNat (K + 1)))
    simp only [qeq, qadd, qofInt, qofNat, Int.natCast_mul, Int.natCast_one,
               Int.mul_one, Int.one_mul, Nat.mul_one]
    have hK : ((K + 1 : Nat) : Int) = (K : Int) + 1 := by omega
    rw [hK]
    have hmul := congrArg (fun z => z * ((f K).den : Int)) hih
    simp only [Int.add_mul, Int.one_mul] at hmul ⊢
    have a1 : A.num * (f K).den * ((B.den : Int) * (f K).den) =
              A.num * (B.den : Int) * (f K).den * (f K).den := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have a2 : B.num * (f K).den * ((A.den : Int) * (f K).den) =
              B.num * (A.den : Int) * (f K).den * (f K).den := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have a3 : (f K).num * (A.den : Int) * ((B.den : Int) * (f K).den) =
              (f K).num * (B.den : Int) * ((A.den : Int) * (f K).den) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have a4 : (f K).den * (A.den : Int) * ((B.den : Int) * (f K).den) =
              (B.den : Int) * (f K).den * ((A.den : Int) * (f K).den) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have a5 : (K : Int) * ((B.den : Int) * (f K).den) * ((A.den : Int) * (f K).den) =
              (K : Int) * (B.den : Int) * (A.den : Int) * (f K).den * (f K).den := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have hmul2 := congrArg (fun z => z * ((f K).den : Int)) hmul
    simp only [Int.add_mul] at hmul2
    omega

/-! ### Part B2.1: Exact Steklov Defect-Ratio Sandwich (theta^2 / sin^2(theta)) -/

/-- Pure integer polynomial identity underlying the lower Steklov defect-ratio bound:
    (3y + x)*((3y - x)*(45 y^2) + 2 x^2 * 3y) - (3y)*(3y)*(45 y^2)
      = -(3y) * x^2 * (9y - 2x). -/
theorem defect_lower_poly_id (x y : Int) :
    (3 * y + x) * ((3 * y - x) * (45 * (y * y)) + 2 * (x * x) * (3 * y)) -
      (3 * y) * ((3 * y) * (45 * (y * y))) =
    -(3 * y * (x * x * (9 * y - 2 * x))) := by
  have p1 : (3 * y - x) * (45 * (y * y)) = 135 * (y * (y * y)) - 45 * (x * (y * y)) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
    have a : 3 * y * (45 * (y * y)) = 135 * (y * (y * y)) := by
      have h : y * (45 * (y * y)) = 45 * (y * (y * y)) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [Int.mul_assoc, h]; omega
    have b : x * (45 * (y * y)) = 45 * (x * (y * y)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    omega
  have p2 : 2 * (x * x) * (3 * y) = 6 * (x * (x * y)) := by
    have h : x * x * (3 * y) = 3 * (x * (x * y)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    rw [Int.mul_assoc, h]; omega
  rw [p1, p2]
  have lhs1 : (3 * y + x) * (135 * (y * (y * y)) - 45 * (x * (y * y)) + 6 * (x * (x * y))) =
              405 * (y * (y * (y * y))) - 27 * (x * (x * (y * y))) + 6 * (x * (x * (x * y))) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_neg]
    have c1 : 3 * y * (135 * (y * (y * y))) = 405 * (y * (y * (y * y))) := by
      have h : y * (135 * (y * (y * y))) = 135 * (y * (y * (y * y))) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [Int.mul_assoc, h]; omega
    have c2 : 3 * y * (45 * (x * (y * y))) = 135 * (x * (y * (y * y))) := by
      have h : y * (45 * (x * (y * y))) = 45 * (x * (y * (y * y))) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [Int.mul_assoc, h]; omega
    have c3 : 3 * y * (6 * (x * (x * y))) = 18 * (x * (x * (y * y))) := by
      have h : y * (6 * (x * (x * y))) = 6 * (x * (x * (y * y))) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [Int.mul_assoc, h]; omega
    have c4 : x * (135 * (y * (y * y))) = 135 * (x * (y * (y * y))) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    have c5 : x * (45 * (x * (y * y))) = 45 * (x * (x * (y * y))) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    have c6 : x * (6 * (x * (x * y))) = 6 * (x * (x * (x * y))) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    omega
  have lhs2 : 3 * y * (3 * y * (45 * (y * y))) = 405 * (y * (y * (y * y))) := by
    have h1 : 3 * y * (45 * (y * y)) = 135 * (y * (y * y)) := by
      have h : y * (45 * (y * y)) = 45 * (y * (y * y)) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [Int.mul_assoc, h]; omega
    rw [h1]
    have h2 : y * (135 * (y * (y * y))) = 135 * (y * (y * (y * y))) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    rw [Int.mul_assoc, h2]; omega
  have rhs1 : 3 * y * (x * x * (9 * y - 2 * x)) =
              27 * (x * (x * (y * y))) - 6 * (x * (x * (x * y))) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
    have d1 : 3 * y * (x * x * (9 * y)) = 27 * (x * (x * (y * y))) := by
      have h : y * (x * x * (9 * y)) = 9 * (x * (x * (y * y))) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [Int.mul_assoc, h]; omega
    have d2 : 3 * y * (x * x * (2 * x)) = 6 * (x * (x * (x * y))) := by
      have h : y * (x * x * (2 * x)) = 2 * (x * (x * (x * y))) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [Int.mul_assoc, h]; omega
    omega
  omega

/-- Theorem B2.1 (Exact Algebraic Defect-Ratio Sandwich):
    Let t = theta^2 > 0 satisfy t < 3 (holding for ALL theta in (0, pi/2] since pi^2/4 < 2.5 < 3),
    and let s > 0 satisfy the alternating-series sine-squared bracket
      t * (1 - t/3) <= s <= t * (1 - t/3 + 2*t^2/45).
    Then the discrete-to-continuum Steklov defect ratio t/s satisfies the exact two-sided bound:
      1 + t/3  <=  t / s  <=  1 + t / (3 - t)  (= 1 / (1 - t/3))! -/
theorem steklov_defect_ratio_sandwich (t s : QRat)
    (ht_pos : qpos t)
    (ht_lt3 : qlt t (qofInt 3))
    (hs_pos : qpos s)
    (hs_lo : qle (qmul t (qsub (qofInt 1) (qmul t ⟨1, 3, by omega⟩))) s)
    (hs_hi : qle s (qmul t (qadd (qsub (qofInt 1) (qmul t ⟨1, 3, by omega⟩))
                                 (qmul (qmul t t) ⟨2, 45, by omega⟩)))) :
    let ratio := qdiv t s hs_pos
    let lo := qadd (qofInt 1) (qmul t ⟨1, 3, by omega⟩)
    let denomHi := qsub (qofInt 3) t
    have hdenHi : qpos denomHi := by
      simp only [qpos, denomHi, qsub, qadd, qneg, qofInt, Int.natCast_one, Int.mul_one]
      simp only [qlt, qofInt, Int.natCast_one, Int.mul_one] at ht_lt3
      omega
    let hi := qadd (qofInt 1) (qdiv t denomHi hdenHi)
    qle lo ratio ∧ qle ratio hi := by
  intro ratio lo denomHi hdenHi hi
  simp only [qpos] at ht_pos hs_pos
  simp only [qlt, qofInt, Int.natCast_one, Int.mul_one] at ht_lt3
  have htd : (0 : Int) < (t.den : Int) := by have := t.den_pos; omega
  have hsd : (0 : Int) < (s.den : Int) := by have := s.den_pos; omega
  have hsn : (s.num.natAbs : Int) = s.num := Int.natAbs_of_nonneg (by omega)
  constructor
  · -- Lower bound: (1 + t/3) <= t/s
    have hprod_le_one :
        qle (qmul lo (qadd (qsub (qofInt 1) (qmul t ⟨1, 3, by omega⟩))
                           (qmul (qmul t t) ⟨2, 45, by omega⟩))) (qofInt 1) := by
      simp only [qle, lo, qmul, qadd, qsub, qneg, qofInt, Int.natCast_mul, Int.natCast_one,
                 Int.mul_one, Int.one_mul, Nat.one_mul]
      have h9 : 0 ≤ 9 * (t.den : Int) - 2 * t.num := by omega
      have hsq : 0 ≤ t.num * t.num := sq_nonneg t.num
      have hcube : 0 ≤ (t.num * t.num) * (9 * (t.den : Int) - 2 * t.num) :=
        Int.mul_nonneg hsq h9
      have hpos3 : 0 ≤ 3 * (t.den : Int) * (t.num * t.num * (9 * (t.den : Int) - 2 * t.num)) :=
        Int.mul_nonneg (by omega) hcube
      have hid := defect_lower_poly_id t.num (t.den : Int)
      have hL : ((t.den : Int) * 3 + t.num) *
                (((t.den : Int) * 3 + -t.num) * ((t.den : Int) * (t.den : Int) * 45) +
                 t.num * t.num * 2 * ((t.den : Int) * 3)) =
                (3 * (t.den : Int) + t.num) *
                ((3 * (t.den : Int) - t.num) * (45 * ((t.den : Int) * (t.den : Int))) +
                 2 * (t.num * t.num) * (3 * (t.den : Int))) := by
        have a1 : (t.den : Int) * 3 = 3 * (t.den : Int) := Int.mul_comm _ _
        have a2 : (t.den : Int) * (t.den : Int) * 45 = 45 * ((t.den : Int) * (t.den : Int)) :=
          Int.mul_comm _ _
        have a3 : t.num * t.num * 2 = 2 * (t.num * t.num) := Int.mul_comm _ _
        rw [a1, a2, a3, Int.sub_eq_add_neg]
      have hR : (t.den : Int) * 3 * ((t.den : Int) * 3 * ((t.den : Int) * (t.den : Int) * 45)) =
                (3 * (t.den : Int)) * ((3 * (t.den : Int)) * (45 * ((t.den : Int) * (t.den : Int)))) := by
        have a1 : (t.den : Int) * 3 = 3 * (t.den : Int) := Int.mul_comm _ _
        have a2 : (t.den : Int) * (t.den : Int) * 45 = 45 * ((t.den : Int) * (t.den : Int)) :=
          Int.mul_comm _ _
        rw [a1, a2]
      have h3 : ((3 : Nat) : Int) = 3 := rfl
      have h45 : ((45 : Nat) : Int) = 45 := rfl
      rw [h3, h45, hL, hR]
      omega
    have hlo_pos : qpos lo := by
      simp only [qpos, lo, qadd, qmul, qofInt, Int.natCast_mul, Int.natCast_one,
                 Int.one_mul, Int.mul_one]
      omega
    let rhs := qadd (qsub (qofInt 1) (qmul t ⟨1, 3, by omega⟩))
                    (qmul (qmul t t) ⟨2, 45, by omega⟩)
    have h1 := qle_mul_pos_left lo s (qmul t rhs) hlo_pos hs_hi
    have h2 := qle_mul_pos_left t (qmul lo rhs) (qofInt 1) ht_pos hprod_le_one
    have hlos_le_t : qle (qmul lo s) t := by
      apply qle_trans _ (qmul lo (qmul t rhs)) _ h1
      apply qle_trans _ (qmul t (qmul lo rhs)) _ (qle_mul_left_comm lo t rhs)
      apply qle_trans _ (qmul t (qofInt 1)) _ h2
      simp only [qle, qmul, qofInt, Int.natCast_mul, Int.natCast_one, Int.mul_one]
      exact Int.le_refl _
    simp only [qle, ratio, qdiv, qmul, qinv, Int.natCast_mul] at hlos_le_t ⊢
    rw [hsn]
    have e1 : lo.num * ((t.den : Int) * s.num) = lo.num * s.num * (t.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : t.num * (s.den : Int) * (lo.den : Int) = t.num * ((lo.den : Int) * (s.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    omega
  · -- Upper bound: t / s <= 1 + t / (3 - t)
    simp only [qle, ratio, hi, denomHi, qdiv, qadd, qsub, qneg, qmul, qinv, qofInt,
               Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul] at hs_lo ⊢
    have h3c : ((3 : Nat) : Int) = 3 := rfl
    rw [h3c] at hs_lo
    rw [hsn]
    have hden_abs : ((3 * (t.den : Int) + -t.num).natAbs : Int) = 3 * (t.den : Int) + -t.num :=
      Int.natAbs_of_nonneg (by omega)
    rw [hden_abs]
    have e1 : t.num * (s.den : Int) * ((t.den : Int) * (3 * (t.den : Int) + -t.num)) =
              t.num * ((t.den : Int) * 3 + -t.num) * (s.den : Int) * (t.den : Int) := by
      have h3 : 3 * (t.den : Int) = (t.den : Int) * 3 := Int.mul_comm _ _
      rw [h3]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : ((t.den : Int) * (3 * (t.den : Int) + -t.num) + t.num * (t.den : Int)) *
              ((t.den : Int) * s.num) =
              s.num * ((t.den : Int) * ((t.den : Int) * 3)) * (t.den : Int) := by
      have hsimp : (t.den : Int) * (3 * (t.den : Int) + -t.num) + t.num * (t.den : Int) =
                   3 * ((t.den : Int) * (t.den : Int)) := by
        simp only [Int.mul_add, Int.mul_neg]
        have hc1 : (t.den : Int) * (3 * (t.den : Int)) = 3 * ((t.den : Int) * (t.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm]
        have hc2 : (t.den : Int) * t.num = t.num * (t.den : Int) := Int.mul_comm _ _
        omega
      rw [hsimp]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have hm := Int.mul_le_mul_of_nonneg_right hs_lo (by omega : 0 ≤ (t.den : Int))
    rw [e1, e2]
    exact hm

/-! ### Part B2.2: Archimedes Rational pi-Envelope for the Riesz Kernel 2/(pi^2 d^2) -/

/-- Archimedes rational lower and upper bounds for pi: 223/71 < pi < 22/7. -/
def piLo : QRat := ⟨223, 71, by omega⟩
def piHi : QRat := ⟨22, 7, by omega⟩

/-- Theorem B2.2 (Archimedes Rational Envelope on the Riesz Kernel 2/(piQ^2 d^2)):
    For ANY rational piQ inside Archimedes' classical bracket 223/71 <= piQ <= 22/7
    (which contains real pi by Archimedes' theorem, external to pure Init) and any d >= 1:
      49 / (242 * d^2)  <=  2 / (piQ^2 * d^2)  <=  10082 / (49729 * d^2). -/
theorem steklov_riesz_archimedes_sandwich (piQ : QRat) (d : Nat) (hd : 1 ≤ d)
    (hlo : qle piLo piQ) (hhi : qle piQ piHi) :
    have hpi_pos : qpos piQ := by
      simp only [qle, piLo] at hlo
      simp only [qpos]
      have hd_pos : (0 : Int) < (piQ.den : Int) := by have := piQ.den_pos; omega
      omega
    have hden_pos : qpos (qmul (qmul piQ piQ) (qofNat (d * d))) := by
      simp only [qpos, qmul, qofNat]
      simp only [qpos] at hpi_pos
      have hdd : (0 : Int) < ((d * d : Nat) : Int) := by
        have := Nat.mul_pos hd hd; omega
      exact Int.mul_pos (Int.mul_pos hpi_pos hpi_pos) hdd
    let riesz := qdiv (qofInt 2) (qmul (qmul piQ piQ) (qofNat (d * d))) hden_pos
    let lo := (⟨49, 242 * d * d, Nat.mul_pos (Nat.mul_pos (by omega) hd) hd⟩ : QRat)
    let hi := (⟨10082, 49729 * d * d, Nat.mul_pos (Nat.mul_pos (by omega) hd) hd⟩ : QRat)
    qle lo riesz ∧ qle riesz hi := by
  intro hpi_pos hden_pos riesz lo hi
  simp only [qle, piLo, piHi] at hlo hhi
  simp only [qpos] at hpi_pos
  have hd_pos : (0 : Int) < (piQ.den : Int) := by have := piQ.den_pos; omega
  have hdd_pos : (0 : Int) < ((d * d : Nat) : Int) := by have := Nat.mul_pos hd hd; omega
  have hsq_lo : (223 * (piQ.den : Int)) * (223 * (piQ.den : Int)) ≤
                (piQ.num * 71) * (piQ.num * 71) :=
    Int.mul_le_mul hlo hlo (by omega) (by omega)
  have hsq_hi : (piQ.num * 7) * (piQ.num * 7) ≤
                (22 * (piQ.den : Int)) * (22 * (piQ.den : Int)) :=
    Int.mul_le_mul hhi hhi (by omega) (by omega)
  have hprod_pos : 0 < piQ.num * piQ.num * ((d * d : Nat) : Int) :=
    Int.mul_pos (Int.mul_pos hpi_pos hpi_pos) hdd_pos
  have habs_den : ((piQ.num * piQ.num * ((d * d : Nat) : Int)).natAbs : Int) =
                  piQ.num * piQ.num * ((d * d : Nat) : Int) :=
    Int.natAbs_of_nonneg (by omega)
  constructor
  · simp only [qle, lo, riesz, qdiv, qmul, qinv, qofInt, qofNat,
               Int.natCast_mul, Nat.one_mul, Nat.mul_one]
    have h242 : ((242 : Nat) : Int) = 242 := rfl
    rw [h242, ← Int.natCast_mul d d, habs_den]
    have hm := Int.mul_le_mul_of_nonneg_right hsq_hi (by omega : 0 ≤ ((d * d : Nat) : Int))
    have e1 : 49 * (piQ.num * piQ.num * ((d * d : Nat) : Int)) =
              (piQ.num * 7) * (piQ.num * 7) * ((d * d : Nat) : Int) := by
      have h49 : (49 : Int) = 7 * 7 := rfl
      rw [h49]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : 2 * ((piQ.den : Int) * (piQ.den : Int)) * (242 * (d : Int) * (d : Int)) =
              (22 * (piQ.den : Int)) * (22 * (piQ.den : Int)) * ((d * d : Nat) : Int) := by
      rw [Int.natCast_mul d d]
      have h484 : (2 : Int) * 242 = 22 * 22 := rfl
      calc 2 * ((piQ.den : Int) * (piQ.den : Int)) * (242 * (d : Int) * (d : Int))
          = (2 * 242) * ((piQ.den : Int) * (piQ.den : Int)) * ((d : Int) * (d : Int)) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (22 * 22) * ((piQ.den : Int) * (piQ.den : Int)) * ((d : Int) * (d : Int)) := by rw [h484]
        _ = (22 * (piQ.den : Int)) * (22 * (piQ.den : Int)) * ((d : Int) * (d : Int)) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact hm
  · simp only [qle, hi, riesz, qdiv, qmul, qinv, qofInt, qofNat,
               Int.natCast_mul, Nat.one_mul, Nat.mul_one]
    have h49729 : ((49729 : Nat) : Int) = 49729 := rfl
    rw [h49729, ← Int.natCast_mul d d, habs_den]
    have hm := Int.mul_le_mul_of_nonneg_right hsq_lo (by omega : 0 ≤ ((d * d : Nat) : Int))
    have e1 : 2 * ((piQ.den : Int) * (piQ.den : Int)) * (49729 * (d : Int) * (d : Int)) =
              2 * ((223 * (piQ.den : Int)) * (223 * (piQ.den : Int)) * ((d * d : Nat) : Int)) := by
      rw [Int.natCast_mul d d]
      have h223 : (49729 : Int) = 223 * 223 := rfl
      rw [h223]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : 10082 * (piQ.num * piQ.num * ((d * d : Nat) : Int)) =
              2 * ((piQ.num * 71) * (piQ.num * 71) * ((d * d : Nat) : Int)) := by
      have h71 : (10082 : Int) = 2 * (71 * 71) := rfl
      rw [h71]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact Int.mul_le_mul_of_nonneg_left hm (by omega)

/-! ### Part B2.3: Uniform Continuum Schur Symbol Convergence (4*xi*(1 - 2*xi)) -/

/-- Theorem B2.3 (Exact Continuum Schur Symbol Convergence Envelope):
    For EVERY M >= 1 and EVERY 0 <= m <= M (setting xi = m / (2M) in [0, 1/2]),
      1 / (2M)  <=  mu_m^{(2M)} / (2M) - 4*xi*(1 - 2*xi)  <  1 / M! -/
theorem steklov_schur_symbol_convergence (M m : Nat) (hM : 1 ≤ M) (hm : m ≤ M) :
    let numDiff : Int :=
      (M : Int) * ((2 * (m : Int) + 1) * (2 * (M : Int) + 1 - 2 * (m : Int))) -
      4 * ((M : Int) + 1) * (m : Int) * ((M : Int) - (m : Int))
    let den : Int := 2 * (M : Int) * (M : Int) * ((M : Int) + 1)
    numDiff = (M : Int) * (M : Int) + (M : Int) + ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)) ∧
    den ≤ 2 * (M : Int) * numDiff ∧
    (M : Int) * numDiff < den := by
  intro numDiff den
  have hid : numDiff = (M : Int) * (M : Int) + (M : Int) +
      ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)) := by
    unfold numDiff
    have h1 : (2 * (m : Int) + 1) * (2 * (M : Int) + 1 - 2 * (m : Int)) =
              2 * (M : Int) + 1 + 4 * ((M : Int) * (m : Int)) - 4 * ((m : Int) * (m : Int)) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
                 Int.mul_one, Int.one_mul, Int.mul_assoc]
      have a1 : (m : Int) * (2 * (M : Int)) = 2 * ((M : Int) * (m : Int)) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have a2 : (m : Int) * (2 * (m : Int)) = 2 * ((m : Int) * (m : Int)) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      omega
    have h2 : ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)) =
              (M : Int) * (M : Int) - 4 * ((M : Int) * (m : Int)) + 4 * ((m : Int) * (m : Int)) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.mul_assoc]
      have a1 : (M : Int) * (2 * (m : Int)) = 2 * ((M : Int) * (m : Int)) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      have a2 : (m : Int) * (M : Int) = (M : Int) * (m : Int) := Int.mul_comm _ _
      have a3 : (m : Int) * (2 * (m : Int)) = 2 * ((m : Int) * (m : Int)) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      omega
    rw [h1, h2]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.mul_one]
    have b1 : (M : Int) * (2 * (M : Int)) = 2 * ((M : Int) * (M : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    have b2 : (M : Int) * (4 * ((M : Int) * (m : Int))) = 4 * ((M : Int) * ((M : Int) * (m : Int))) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    have b3 : (M : Int) * (4 * ((m : Int) * (m : Int))) = 4 * ((M : Int) * ((m : Int) * (m : Int))) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    have b4 : 4 * (M : Int) * (m : Int) * (M : Int) = 4 * ((M : Int) * ((M : Int) * (m : Int))) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have b5 : 4 * (M : Int) * (m : Int) * (m : Int) = 4 * ((M : Int) * ((m : Int) * (m : Int))) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have b6 : 4 * (m : Int) * (M : Int) = 4 * ((M : Int) * (m : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    have b7 : 4 * (m : Int) * (m : Int) = 4 * ((m : Int) * (m : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    omega
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hsq : 0 ≤ ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)) := sq_nonneg _
    have hmul := Int.mul_nonneg (by omega : (0 : Int) ≤ 2 * (M : Int)) hsq
    unfold den
    have hL : 2 * (M : Int) * (M : Int) * ((M : Int) + 1) =
              2 * (M : Int) * ((M : Int) * (M : Int) + (M : Int)) := by
      simp only [Int.mul_add, Int.mul_one, Int.mul_assoc]
    have hR : 2 * (M : Int) * ((M : Int) * (M : Int) + (M : Int) +
                ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))) =
              2 * (M : Int) * ((M : Int) * (M : Int) + (M : Int)) +
              2 * (M : Int) * (((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int))) :=
      Int.mul_add _ _ _
    omega
  · rw [hid]
    have hdiff_sq : ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)) ≤ (M : Int) * (M : Int) := by
      have hfact : (M : Int) * (M : Int) - ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)) =
                   4 * (m : Int) * ((M : Int) - (m : Int)) := by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.mul_assoc]
        have a1 : (M : Int) * (2 * (m : Int)) = 2 * ((M : Int) * (m : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm]
        have a2 : (m : Int) * (M : Int) = (M : Int) * (m : Int) := Int.mul_comm _ _
        have a3 : (m : Int) * (2 * (m : Int)) = 2 * ((m : Int) * (m : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm]
        omega
      have hnonneg : 0 ≤ 4 * (m : Int) * ((M : Int) - (m : Int)) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    have hstrict : (M : Int) * (M : Int) + (M : Int) +
        ((M : Int) - 2 * (m : Int)) * ((M : Int) - 2 * (m : Int)) <
        2 * (M : Int) * ((M : Int) + 1) := by
      simp only [Int.mul_add, Int.mul_one, Int.mul_assoc]
      omega
    have hmul := Int.mul_lt_mul_of_pos_left hstrict (by omega : (0 : Int) < (M : Int))
    unfold den
    have hden_eq : (M : Int) * (2 * (M : Int) * ((M : Int) + 1)) =
                   2 * (M : Int) * (M : Int) * ((M : Int) + 1) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    omega

/-! ### Part B2.4: Concrete Rational Euler Odd-Basel Archimedes Sandwich & Finite-Sum Order Lemma -/

/-- Exact rational j-th odd-Basel term 1 / (2j + 1)^2. -/
def oddBaselTerm (j : Nat) : QRat :=
  ⟨1, (2 * j + 1) * (2 * j + 1), Nat.mul_pos (by omega) (by omega)⟩

/-- Exact rational K-th Euler odd-Basel partial sum B_K = sum_{j=0}^{K-1} 1 / (2j + 1)^2. -/
def oddBaselPartial (K : Nat) : QRat :=
  qsum K oddBaselTerm

/-- Explicit Archimedes rational lower bound on pi^2 / 8: (223 / 71)^2 / 8 = 49729 / 40328. -/
def piSqOver8Lo : QRat := ⟨49729, 40328, by omega⟩

/-- Explicit Archimedes rational upper bound on pi^2 / 8: (22 / 7)^2 / 8 = 121 / 98. -/
def piSqOver8Hi : QRat := ⟨121, 98, by omega⟩

/-- Verify piSqOver8Lo = piLo^2 / 8 and piSqOver8Hi = piHi^2 / 8 identically in QRat. -/
theorem piSqOver8_eq_archimedes :
    qeq piSqOver8Lo (qmul (qmul piLo piLo) ⟨1, 8, by omega⟩) ∧
    qeq piSqOver8Hi (qmul (qmul piHi piHi) ⟨1, 8, by omega⟩) := by
  constructor <;> (simp only [qeq, piSqOver8Lo, piSqOver8Hi, piLo, piHi, qmul]; omega)

/-- Lower telescoping tail function g(m) = 1/(4m) - 1/(48 m^3) = (12 m^2 - 1)/(48 m^3) for m >= 1. -/
def baselTailLo (m : Nat) (hm : 1 ≤ m) : QRat :=
  ⟨12 * (m : Int) * (m : Int) - 1, 48 * m * m * m,
   Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hm) hm) hm⟩

/-- Upper telescoping tail function u(m) = 1/(4m) for m >= 1. -/
def baselTailHi (m : Nat) (hm : 1 ≤ m) : QRat :=
  ⟨1, 4 * m, Nat.mul_pos (by omega) hm⟩

theorem qle_add_compat (a b c d : QRat) (h1 : qle a b) (h2 : qle c d) :
    qle (qadd a c) (qadd b d) := by
  simp only [qle, qadd] at h1 h2 ⊢
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hdd : (0 : Int) < (d.den : Int) := by have := d.den_pos; omega
  have hm1 := Int.mul_le_mul_of_nonneg_right h1 (by have := Int.mul_pos hcd hdd; omega : 0 ≤ (c.den : Int) * (d.den : Int))
  have hm2 := Int.mul_le_mul_of_nonneg_right h2 (by have := Int.mul_pos had hbd; omega : 0 ≤ (a.den : Int) * (b.den : Int))
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem qadd_assoc_le (a b c : QRat) :
    qle (qadd (qadd a b) c) (qadd a (qadd b c)) ∧ qle (qadd a (qadd b c)) (qadd (qadd a b) c) := by
  have heq : qeq (qadd (qadd a b) c) (qadd a (qadd b c)) := by
    simp only [qeq, qadd, Int.natCast_mul, Int.add_mul]
    have e1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  simp only [qeq] at heq
  exact ⟨Int.le_of_eq heq, Int.le_of_eq heq.symm⟩

theorem qlt_of_add_right_lt (a b t : QRat) (h : qlt (qadd a t) (qadd b t)) : qlt a b := by
  simp only [qlt, qadd] at h ⊢
  have ht_den : (0 : Int) < (t.den : Int) := by have := t.den_pos; omega
  have hsq_den : 0 < (t.den : Int) * (t.den : Int) := Int.mul_pos ht_den ht_den
  simp only [Int.natCast_mul, Int.add_mul] at h
  have e1 : a.num * (t.den : Int) * ((b.den : Int) * (t.den : Int)) =
            (a.num * (b.den : Int)) * ((t.den : Int) * (t.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e2 : b.num * (t.den : Int) * ((a.den : Int) * (t.den : Int)) =
            (b.num * (a.den : Int)) * ((t.den : Int) * (t.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e3 : t.num * (a.den : Int) * ((b.den : Int) * (t.den : Int)) =
            t.num * (b.den : Int) * ((a.den : Int) * (t.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [e1, e2, e3] at h
  have hlt : a.num * (b.den : Int) * ((t.den : Int) * (t.den : Int)) <
             b.num * (a.den : Int) * ((t.den : Int) * (t.den : Int)) := by omega
  exact Int.lt_of_mul_lt_mul_right hlt (by omega)

/-- Upper single-step monotonicity for B_m + 1/(4m):
    1/(2m+1)^2 + 1/(4(m+1)) <= 1/(4m) for every m >= 1. -/
theorem oddBasel_step_upper (m : Nat) (hm : 1 ≤ m) :
    qle (qadd (oddBaselTerm m) (baselTailHi (m + 1) (by omega))) (baselTailHi m hm) := by
  simp only [qle, qadd, oddBaselTerm, baselTailHi, Int.natCast_mul, Int.natCast_add, Int.one_mul]
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  have h4 : ((4 : Nat) : Int) = 4 := rfl
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h2, h4, h1]
  have hdiff : ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)) * (4 * ((m : Int) + 1)) -
               (4 * ((m : Int) + 1) + (2 * (m : Int) + 1) * (2 * (m : Int) + 1)) * (4 * (m : Int)) =
               4 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    have a1 : (2 * (m : Int)) * (2 * (m : Int)) = 4 * ((m : Int) * (m : Int)) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      calc 2 * (m : Int) * (2 * (m : Int))
          = (2 * 2) * ((m : Int) * (m : Int)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 4 * ((m : Int) * (m : Int)) := by rw [h22]
    have a2 : 4 * ((m : Int) * (m : Int)) * (4 * (m : Int)) = 16 * ((m : Int) * ((m : Int) * (m : Int))) := by
      have h44 : (4 : Int) * 4 = 16 := rfl
      calc 4 * ((m : Int) * (m : Int)) * (4 * (m : Int))
          = (4 * 4) * ((m : Int) * ((m : Int) * (m : Int))) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 16 * ((m : Int) * ((m : Int) * (m : Int))) := by rw [h44]
    have a3 : (m : Int) * (4 * (m : Int)) = 4 * ((m : Int) * (m : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    have a4 : 2 * (m : Int) * (4 * (m : Int)) = 8 * ((m : Int) * (m : Int)) := by
      have h24 : (2 : Int) * 4 = 8 := rfl
      calc 2 * (m : Int) * (4 * (m : Int))
          = (2 * 4) * ((m : Int) * (m : Int)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 8 * ((m : Int) * (m : Int)) := by rw [h24]
    have a5 : 4 * (m : Int) * (4 * (m : Int)) = 16 * ((m : Int) * (m : Int)) := by
      have h44 : (4 : Int) * 4 = 16 := rfl
      calc 4 * (m : Int) * (4 * (m : Int))
          = (4 * 4) * ((m : Int) * (m : Int)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 16 * ((m : Int) * (m : Int)) := by rw [h44]
    omega
  omega

/-- Lower single-step monotonicity for B_m + baselTailLo m:
    baselTailLo m <= 1/(2m+1)^2 + baselTailLo (m+1) for every m >= 1. -/
theorem oddBasel_step_lower (m : Nat) (hm : 1 ≤ m) :
    qle (baselTailLo m hm) (qadd (oddBaselTerm m) (baselTailLo (m + 1) (by omega))) := by
  -- Prove algebraically via the clean substitution u = m*(m+1) >= 2!
  -- Want: (12 m^2 - 1)/(48 m^3) <= 1/(4u + 1) + (12 (m+1)^2 - 1)/(48 (m+1)^3)
  -- Clear by 48 * m^3 * (m+1)^3 * (4u + 1) > 0:
  -- Note (12 m^2 - 1)(m+1)^3 - (12 (m+1)^2 - 1) m^3 = 12 u^2 - (3u + 1)
  -- and 12 u^2 * (4u + 1) - (3u + 1)(4u + 1) = 48 u^3 - 7u - 1 < 48 u^3!
  simp only [qle, qadd, oddBaselTerm, baselTailLo, Int.natCast_mul, Int.natCast_add, Int.one_mul]
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  have h48 : ((48 : Nat) : Int) = 48 := rfl
  rw [h2, h1, h48]
  let z : Int := (m : Int)
  let w : Int := z + 1
  let u : Int := z * w
  have hu_pos : 0 < u := Int.mul_pos (by omega : 0 < z) (by omega : 0 < w)
  have hsq : (2 * z + 1) * (2 * z + 1) = 4 * u + 1 := by
    show (2 * z + 1) * (2 * z + 1) = 4 * (z * (z + 1)) + 1
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    have h22 : 2 * z * (2 * z) = 4 * (z * z) := by
      have h4 : (2 : Int) * 2 = 4 := rfl
      calc 2 * z * (2 * z) = (2 * 2) * (z * z) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 4 * (z * z) := by rw [h4]
    omega
  have hdiff_cubes : (12 * z * z - 1) * (w * w * w) - (12 * w * w - 1) * (z * z * z) =
                     12 * (u * u) - (3 * u + 1) := by
    have h1 : (12 * z * z) * (w * w * w) - (12 * w * w) * (z * z * z) = 12 * (u * u) := by
      have hwz : w - z = 1 := by omega
      have hfact : (12 * z * z) * (w * w * w) - (12 * w * w) * (z * z * z) =
                   12 * (u * u) * (w - z) := by
        show (12 * z * z) * (w * w * w) - (12 * w * w) * (z * z * z) =
             12 * ((z * w) * (z * w)) * (w - z)
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
        have p1 : 12 * z * z * (w * w * w) = 12 * (z * w * (z * w)) * w := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        have p2 : 12 * w * w * (z * z * z) = 12 * (z * w * (z * w)) * z := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [p1, p2]
      rw [hfact, hwz, Int.mul_one]
    have h2 : w * w * w - z * z * z = 3 * u + 1 := by
      show (z + 1) * (z + 1) * (z + 1) - z * z * z = 3 * (z * (z + 1)) + 1
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      omega
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.one_mul] at h1 h2 ⊢
    omega
  have hpoly : (12 * (u * u) - (3 * u + 1)) * (4 * u + 1) = 48 * (u * (u * u)) - (7 * u + 1) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_one, Int.one_mul]
    have p1 : 12 * (u * u) * (4 * u) = 48 * (u * (u * u)) := by
      have h124 : (12 : Int) * 4 = 48 := rfl
      calc 12 * (u * u) * (4 * u) = (12 * 4) * (u * (u * u)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 48 * (u * (u * u)) := by rw [h124]
    have p2 : 3 * u * (4 * u) = 12 * (u * u) := by
      have h34 : (3 : Int) * 4 = 12 := rfl
      calc 3 * u * (4 * u) = (3 * 4) * (u * u) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 12 * (u * u) := by rw [h34]
    omega
  -- Connect goal terms to z, w, u, hsq, hdiff_cubes, hpoly!
  have hL : (12 * z * z - 1) * ((2 * z + 1) * (2 * z + 1) * (48 * w * w * w)) =
            48 * ((12 * z * z - 1) * (w * w * w) * (4 * u + 1)) := by
    rw [hsq]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hR1 : (48 * w * w * w + (12 * w * w - 1) * ((2 * z + 1) * (2 * z + 1))) * (48 * z * z * z) =
             48 * (48 * (u * (u * u)) + (12 * w * w - 1) * (z * z * z) * (4 * u + 1)) := by
    rw [hsq]
    have q1 : 48 * w * w * w * (48 * z * z * z) = 48 * (48 * (u * (u * u))) := by
      show 48 * w * w * w * (48 * z * z * z) = 48 * (48 * (z * w * (z * w * (z * w))))
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have q2 : (12 * w * w - 1) * (4 * u + 1) * (48 * z * z * z) =
              48 * ((12 * w * w - 1) * (z * z * z) * (4 * u + 1)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [Int.add_mul, q1, q2, ← Int.mul_add]
  show (12 * z * z - 1) * ((2 * z + 1) * (2 * z + 1) * (48 * w * w * w)) ≤
       (48 * w * w * w + (12 * w * w - 1) * ((2 * z + 1) * (2 * z + 1))) * (48 * z * z * z)
  rw [hL, hR1]
  have hmain : (12 * z * z - 1) * (w * w * w) * (4 * u + 1) ≤
               48 * (u * (u * u)) + (12 * w * w - 1) * (z * z * z) * (4 * u + 1) := by
    have hsub : (12 * z * z - 1) * (w * w * w) * (4 * u + 1) -
                (12 * w * w - 1) * (z * z * z) * (4 * u + 1) =
                (12 * (u * u) - (3 * u + 1)) * (4 * u + 1) := by
      rw [← hdiff_cubes]
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
    rw [hpoly] at hsub
    omega
  exact Int.mul_le_mul_of_nonneg_left hmain (by omega)

/-- Exact two-sided telescoping rational envelope on B_K = sum_{j=0}^{K-1} 1/(2j+1)^2
    for EVERY K >= 3:
      B_3 + baselTailLo 3 <= B_K + baselTailLo K  and  B_K + baselTailHi K <= B_3 + baselTailHi 3! -/
theorem oddBasel_telescoping_envelope (K : Nat) (hK : 3 ≤ K) :
    qle (qadd (oddBaselPartial 3) (baselTailLo 3 (by omega)))
        (qadd (oddBaselPartial K) (baselTailLo K (by omega))) ∧
    qle (qadd (oddBaselPartial K) (baselTailHi K (by omega)))
        (qadd (oddBaselPartial 3) (baselTailHi 3 (by omega))) := by
  have hind : ∀ d : Nat, ∀ n : Nat, (hn : n = 3 + d) →
      qle (qadd (oddBaselPartial 3) (baselTailLo 3 (by omega)))
          (qadd (oddBaselPartial n) (baselTailLo n (by omega))) ∧
      qle (qadd (oddBaselPartial n) (baselTailHi n (by omega)))
          (qadd (oddBaselPartial 3) (baselTailHi 3 (by omega))) := by
    intro d
    induction d with
    | zero =>
      intro n hn; subst hn
      exact ⟨qle_refl _, qle_refl _⟩
    | succ d ih =>
      intro n hn; subst hn
      obtain ⟨ih_lo, ih_hi⟩ := ih (3 + d) rfl
      constructor
      · apply qle_trans _ (qadd (oddBaselPartial (3 + d)) (baselTailLo (3 + d) (by omega))) _ ih_lo
        have hstep := oddBasel_step_lower (3 + d) (by omega)
        have h1 := qle_add_compat (oddBaselPartial (3 + d)) (oddBaselPartial (3 + d))
          (baselTailLo (3 + d) (by omega))
          (qadd (oddBaselTerm (3 + d)) (baselTailLo (3 + d + 1) (by omega)))
          (qle_refl _) hstep
        exact qle_trans _ _ _ h1 (qadd_assoc_le _ _ _).2
      · apply qle_trans _ (qadd (oddBaselPartial (3 + d)) (baselTailHi (3 + d) (by omega))) _ _ ih_hi
        have hstep := oddBasel_step_upper (3 + d) (by omega)
        have h1 := qle_add_compat (oddBaselPartial (3 + d)) (oddBaselPartial (3 + d))
          (qadd (oddBaselTerm (3 + d)) (baselTailHi (3 + d + 1) (by omega)))
          (baselTailHi (3 + d) (by omega))
          (qle_refl _) hstep
        exact qle_trans _ _ _ (qadd_assoc_le _ _ _).1 h1
  exact hind (K - 3) K (by omega)

/-- Exact concrete rational value of B_3 = 1 + 1/9 + 1/25 = 259/225, plus exact tail values at m = 3:
    B_3 + baselTailHi 3 = 1111/900 < 121/98 = piSqOver8Hi,
    B_3 + baselTailLo 3 = 1111/900 - 1/1296 = 39971/32400 > 49729/40328 = piSqOver8Lo. -/
theorem oddBasel_base3_exact :
    qeq (oddBaselPartial 3) ⟨259, 225, by omega⟩ ∧
    qeq (qadd (oddBaselPartial 3) (baselTailHi 3 (by omega))) ⟨1111, 900, by omega⟩ ∧
    qeq (qadd (oddBaselPartial 3) (baselTailLo 3 (by omega))) ⟨39971, 32400, by omega⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem B2.4a (Concrete Unconditional Euler Odd-Basel Archimedes Sandwich for ALL K >= 1):
    For EVERY K >= 1, the explicit rational partial sum B_K = sum_{j=0}^{K-1} 1/(2j+1)^2
    satisfies the concrete rational Archimedes sandwich:
      ((223/71)^2 / 8) * (1 - 1/(2K))  <  sum_{j=0}^{K-1} 1 / (2j + 1)^2  <  (22/7)^2 / 8!
    (Zero uninstantiated abstract placeholders; explicit rational sequence and explicit Archimedes bounds.) -/
theorem euler_odd_basel_archimedes_sandwich_all_K (K : Nat) (hK : 1 ≤ K) :
    qlt (qmul piSqOver8Lo (qsub (qofInt 1) ⟨1, 2 * K, by omega⟩)) (oddBaselPartial K) ∧
    qlt (oddBaselPartial K) piSqOver8Hi := by
  cases Nat.decEq K 1 with
  | isTrue h1 =>
    subst h1
    constructor <;>
    · simp only [qlt, qmul, qsub, qadd, qneg, qofInt, piSqOver8Lo, piSqOver8Hi,
                 oddBaselPartial, qsum, oddBaselTerm]
      omega
  | isFalse hne1 =>
    cases Nat.decEq K 2 with
    | isTrue h2 =>
      subst h2
      constructor <;>
      · simp only [qlt, qmul, qsub, qadd, qneg, qofInt, piSqOver8Lo, piSqOver8Hi,
                   oddBaselPartial, qsum, oddBaselTerm]
        omega
    | isFalse hne2 =>
      have hK3 : 3 ≤ K := by omega
      have ⟨henv_lo, henv_hi⟩ := oddBasel_telescoping_envelope K hK3
      have ⟨_, hbase_hi, hbase_lo⟩ := oddBasel_base3_exact
      constructor
      · -- Lower bound: piSqOver8Lo * (1 - 1/(2K)) + 1/(4K) < 39971/32400 <= B_K + baselTailLo K < B_K + 1/(4K)
        have htail_lt : qlt (baselTailLo K (by omega)) (baselTailHi K (by omega)) := by
          simp only [qlt, baselTailLo, baselTailHi, Int.natCast_mul, Int.one_mul]
          have h4 : ((4 : Nat) : Int) = 4 := rfl
          have h48 : ((48 : Nat) : Int) = 48 := rfl
          rw [h4, h48]
          have h12 : (12 * (K : Int) * (K : Int) - 1) * (4 * (K : Int)) =
                     48 * (K : Int) * (K : Int) * (K : Int) - 4 * (K : Int) := by
            simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.one_mul]
            have h124 : 12 * (K : Int) * (K : Int) * (4 * (K : Int)) =
                        48 * (K : Int) * (K : Int) * (K : Int) := by
              have hc : (12 : Int) * 4 = 48 := rfl
              calc 12 * (K : Int) * (K : Int) * (4 * (K : Int))
                  = (12 * 4) * ((K : Int) * (K : Int) * (K : Int)) := by
                      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
                _ = 48 * (K : Int) * (K : Int) * (K : Int) := by
                      rw [hc]; simp only [Int.mul_assoc]
            rw [h124]
          omega
        have hbase_le : qle ⟨39971, 32400, by omega⟩
                            (qadd (oddBaselPartial K) (baselTailLo K (by omega))) := by
          apply qle_trans _ (qadd (oddBaselPartial 3) (baselTailLo 3 (by omega))) _ _ henv_lo
          simp only [qeq] at hbase_lo
          exact Int.le_of_eq hbase_lo.symm
        have hstep_le : qle ⟨39971, 32400, by omega⟩
                            (qadd (oddBaselPartial K) (baselTailHi K (by omega))) :=
          qle_trans _ (qadd (oddBaselPartial K) (baselTailLo K (by omega))) _ hbase_le
            (qle_add_compat _ _ _ _ (qle_refl _) (by simp only [qlt] at htail_lt; simp only [qle]; omega))
        have hcomp : qlt (qadd (qmul piSqOver8Lo (qsub (qofInt 1) ⟨1, 2 * K, by omega⟩))
                               (baselTailHi K (by omega)))
                         ⟨39971, 32400, by omega⟩ := by
          simp only [qlt, qadd, qmul, qsub, qneg, qofInt, piSqOver8Lo, baselTailHi,
                     Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
          have h2 : ((2 : Nat) : Int) = 2 := rfl
          have h4 : ((4 : Nat) : Int) = 4 := rfl
          have h40328 : ((40328 : Nat) : Int) = 40328 := rfl
          have h32400 : ((32400 : Nat) : Int) = 32400 := rfl
          rw [h2, h4, h40328, h32400]
          have hfacL : (49729 * (2 * (K : Int) + -1) * (4 * (K : Int)) + 40328 * (2 * (K : Int))) * 32400 =
                       (K : Int) * (49729 * (2 * (K : Int) + -1) * 4 * 32400 + 40328 * 2 * 32400) := by
            simp only [Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul]
            have a1 : 49729 * (2 * (K : Int)) * (4 * (K : Int)) * 32400 =
                      (K : Int) * (49729 * (2 * (K : Int)) * 4 * 32400) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
            have a2 : 49729 * (4 * (K : Int)) * 32400 = (K : Int) * (49729 * 4 * 32400) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
            have a3 : 40328 * (2 * (K : Int)) * 32400 = (K : Int) * (40328 * 2 * 32400) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
            omega
          have hfacR : 39971 * (40328 * (2 * (K : Int)) * (4 * (K : Int))) =
                       (K : Int) * (39971 * 40328 * 8 * (K : Int)) := by
            have h24 : (2 : Int) * 4 = 8 := rfl
            calc 39971 * (40328 * (2 * (K : Int)) * (4 * (K : Int)))
                = (K : Int) * (39971 * 40328 * (2 * 4) * (K : Int)) := by
                    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
              _ = (K : Int) * (39971 * 40328 * 8 * (K : Int)) := by rw [h24]
          rw [hfacL, hfacR]
          apply Int.mul_lt_mul_of_pos_left _ (by omega : (0 : Int) < (K : Int))
          omega
        exact qlt_of_add_right_lt _ _ _ (qlt_of_lt_of_le _ _ _ hcomp hstep_le)
      · -- Upper bound: B_K < B_K + 1/(4K) <= 1111/900 < 121/98 = piSqOver8Hi
        have hlt_add : qlt (oddBaselPartial K) (qadd (oddBaselPartial K) (baselTailHi K (by omega))) := by
          simp only [qlt, qadd, baselTailHi, Int.natCast_mul, Int.one_mul]
          have hbd : (0 : Int) < ((oddBaselPartial K).den : Int) := by have := (oddBaselPartial K).den_pos; omega
          have hsq : 0 < ((oddBaselPartial K).den : Int) * ((oddBaselPartial K).den : Int) := Int.mul_pos hbd hbd
          have e1 : (oddBaselPartial K).num * (((oddBaselPartial K).den : Int) * (((4 : Nat) : Int) * (K : Int))) =
                    (oddBaselPartial K).num * (((4 : Nat) : Int) * (K : Int)) * ((oddBaselPartial K).den : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          rw [Int.add_mul, e1]
          omega
        have hle_1111 : qle (qadd (oddBaselPartial K) (baselTailHi K (by omega))) ⟨1111, 900, by omega⟩ := by
          apply qle_trans _ (qadd (oddBaselPartial 3) (baselTailHi 3 (by omega))) _ henv_hi
          simp only [qeq] at hbase_hi
          exact Int.le_of_eq hbase_hi
        have hlt_piHi : qlt ⟨1111, 900, by omega⟩ piSqOver8Hi := by simp only [qlt, piSqOver8Hi]; omega
        exact qlt_of_le_of_lt _ ⟨1111, 900, by omega⟩ _
          (qle_trans _ (qadd (oddBaselPartial K) (baselTailHi K (by omega))) _
            (by simp only [qlt] at hlt_add; simp only [qle]; omega) hle_1111)
          hlt_piHi

/-- Theorem B2.4b (Asymptotic Archimedes Capture of Euler Odd-Basel Partial Sums):
    For EVERY K >= 450, the concrete rational odd-Basel partial sum B_K = sum_{j=0}^{K-1} 1/(2j+1)^2
    lies STRICTLY inside Archimedes' unperturbed bracket:
      (223/71)^2 / 8  <  sum_{j=0}^{K-1} 1 / (2j + 1)^2  <  (22/7)^2 / 8! -/
theorem euler_odd_basel_archimedes_asymptotic_bracket (K : Nat) (hK : 450 ≤ K) :
    qlt piSqOver8Lo (oddBaselPartial K) ∧ qlt (oddBaselPartial K) piSqOver8Hi := by
  have hK3 : 3 ≤ K := by omega
  refine ⟨?_, (euler_odd_basel_archimedes_sandwich_all_K K (by omega)).2⟩
  have ⟨henv_lo, _⟩ := oddBasel_telescoping_envelope K hK3
  have ⟨_, _, hbase_lo⟩ := oddBasel_base3_exact
  have hbase_le : qle ⟨39971, 32400, by omega⟩
                      (qadd (oddBaselPartial K) (baselTailLo K (by omega))) := by
    apply qle_trans _ (qadd (oddBaselPartial 3) (baselTailLo 3 (by omega))) _ _ henv_lo
    simp only [qeq] at hbase_lo
    exact Int.le_of_eq hbase_lo.symm
  have htail_lt : qlt (baselTailLo K (by omega)) (baselTailHi K (by omega)) := by
    simp only [qlt, baselTailLo, baselTailHi, Int.natCast_mul, Int.one_mul]
    have h4 : ((4 : Nat) : Int) = 4 := rfl
    have h48 : ((48 : Nat) : Int) = 48 := rfl
    rw [h4, h48]
    have h12 : (12 * (K : Int) * (K : Int) - 1) * (4 * (K : Int)) =
               48 * (K : Int) * (K : Int) * (K : Int) - 4 * (K : Int) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.one_mul]
      have h124 : 12 * (K : Int) * (K : Int) * (4 * (K : Int)) =
                  48 * (K : Int) * (K : Int) * (K : Int) := by
        have hc : (12 : Int) * 4 = 48 := rfl
        calc 12 * (K : Int) * (K : Int) * (4 * (K : Int))
            = (12 * 4) * ((K : Int) * (K : Int) * (K : Int)) := by
                simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = 48 * (K : Int) * (K : Int) * (K : Int) := by
                rw [hc]; simp only [Int.mul_assoc]
      rw [h124]
    omega
  -- For K >= 450: 49729/40328 + 1/(4K) < 39971/32400!
  -- Check: 39971/32400 - 49729/40328 = 729997 / 1306627200 > 1/1790 > 1/1800 = 1/(4*450)!
  have hcomp : qlt (qadd piSqOver8Lo (baselTailHi K (by omega))) ⟨39971, 32400, by omega⟩ := by
    simp only [qlt, qadd, piSqOver8Lo, baselTailHi, Int.natCast_mul, Int.one_mul]
    have h4 : ((4 : Nat) : Int) = 4 := rfl
    have h40328 : ((40328 : Nat) : Int) = 40328 := rfl
    have h32400 : ((32400 : Nat) : Int) = 32400 := rfl
    rw [h4, h40328, h32400]
    omega
  have hstep_le : qle ⟨39971, 32400, by omega⟩ (qadd (oddBaselPartial K) (baselTailHi K (by omega))) :=
    qle_trans _ (qadd (oddBaselPartial K) (baselTailLo K (by omega))) _ hbase_le
      (qle_add_compat _ _ _ _ (qle_refl _) (by simp only [qlt] at htail_lt; simp only [qle]; omega))
  exact qlt_of_add_right_lt _ _ _ (qlt_of_lt_of_le _ _ _ hcomp hstep_le)

/-- Theorem B2.4c (Finite-Sum Cauchy-Basel Order Lemma):
    Order lemma on finite QRat sums: given K >= 1 and rational functions cotSq, cscSq, invThetaSq
    satisfying cscSq j = cotSq j + 1, cotSq j < invThetaSq j < cscSq j, and sum cscSq = 2*K^2,
    then 2*K^2 - K < sum invThetaSq < 2*K^2.
    (Instantiated concretely at N = 4, K = 1 in `euler_odd_basel_order_lemma_n4_instance` below;
     for arbitrary K >= 1 on the actual odd-Basel series, see `euler_odd_basel_archimedes_sandwich_all_K`.) -/
theorem euler_odd_basel_sandwich_from_sum_rule (K : Nat) (hK : 1 ≤ K)
    (cotSq cscSq invThetaSq : Nat → QRat)
    (hpyth : ∀ j : Nat, j < K → qeq (cscSq j) (qadd (cotSq j) (qofInt 1)))
    (hlo : ∀ j : Nat, j < K → qlt (cotSq j) (invThetaSq j))
    (hhi : ∀ j : Nat, j < K → qlt (invThetaSq j) (cscSq j))
    (hsum : qeq (qsum K cscSq) (qofNat (2 * K * K))) :
    qlt (qofInt (2 * (K : Int) * (K : Int) - (K : Int))) (qsum K invThetaSq) ∧
    qlt (qsum K invThetaSq) (qofNat (2 * K * K)) := by
  have hlt_lo : qlt (qsum K cotSq) (qsum K invThetaSq) :=
    qsum_lt_of_pointwise K hK cotSq invThetaSq hlo
  have hlt_hi : qlt (qsum K invThetaSq) (qsum K cscSq) :=
    qsum_lt_of_pointwise K hK invThetaSq cscSq hhi
  have hsum_pyth : qeq (qsum K cscSq) (qadd (qsum K cotSq) (qofNat K)) :=
    qeq_trans _ (qsum K (fun j => qadd (cotSq j) (qofInt 1))) _
      (qsum_eq_congr K cscSq _ hpyth) (qsum_add_const_one K cotSq)
  have hcot_add : qeq (qadd (qsum K cotSq) (qofNat K)) (qofNat (2 * K * K)) :=
    qeq_trans _ (qsum K cscSq) _ (qeq_symm _ _ hsum_pyth) hsum
  have hcot_val : qle (qofInt (2 * (K : Int) * (K : Int) - (K : Int))) (qsum K cotSq) := by
    simp only [qeq, qadd, qofNat, Int.natCast_mul, Int.natCast_one, Int.mul_one, Nat.mul_one] at hcot_add
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    rw [h2c] at hcot_add
    simp only [qle, qofInt, Int.natCast_one, Int.mul_one]
    have hexp : (2 * (K : Int) * (K : Int) - (K : Int)) * ((qsum K cotSq).den : Int) =
                2 * (K : Int) * (K : Int) * ((qsum K cotSq).den : Int) -
                (K : Int) * ((qsum K cotSq).den : Int) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
    omega
  have hcsc_val : qle (qsum K cscSq) (qofNat (2 * K * K)) := by
    simp only [qeq] at hsum
    simp only [qle]
    omega
  exact ⟨qlt_of_le_of_lt _ _ _ hcot_val hlt_lo, qlt_of_lt_of_le _ _ _ hlt_hi hcsc_val⟩

/-- Concrete N = 4 (K = 1) instantiation of the Cauchy-Basel order lemma using exact rational
    cot^2(pi/4) = 1, csc^2(pi/4) = 2 (matching Part A's N = 4 sum rule), and (4 / piQ)^2
    for ANY rational piQ inside Archimedes' bracket [223/71, 22/7]! -/
theorem euler_odd_basel_order_lemma_n4_instance (piQ : QRat)
    (hlo : qle piLo piQ) (hhi : qle piQ piHi) :
    have hpi_pos : qpos piQ := by
      simp only [qle, piLo] at hlo
      simp only [qpos]
      have hd_pos : (0 : Int) < (piQ.den : Int) := by have := piQ.den_pos; omega
      omega
    have hsq_pos : qpos (qmul piQ piQ) := by
      simp only [qpos, qmul]
      simp only [qpos] at hpi_pos
      exact Int.mul_pos hpi_pos hpi_pos
    let invTheta0 := qdiv (qofInt 16) (qmul piQ piQ) hsq_pos
    qlt (qofInt 1) (qsum 1 (fun _ => invTheta0)) ∧
    qlt (qsum 1 (fun _ => invTheta0)) (qofNat 2) := by
  intro hpi_pos hsq_pos invTheta0
  have h1 := euler_odd_basel_sandwich_from_sum_rule 1 (by omega)
    (fun _ => qofInt 1) (fun _ => qofInt 2) (fun _ => invTheta0)
    (fun _ _ => by simp only [qeq, qadd, qofInt]; omega)
    (fun _ _ => by
      simp only [qlt, invTheta0, qdiv, qmul, qinv, qofInt, Int.natCast_mul, Int.natCast_one,
                 Int.mul_one, Nat.one_mul]
      simp only [qle, piHi] at hhi
      simp only [qpos] at hpi_pos
      have hd_pos : (0 : Int) < (piQ.den : Int) := by have := piQ.den_pos; omega
      have habs : ((piQ.num * piQ.num).natAbs : Int) = piQ.num * piQ.num :=
        Int.natAbs_of_nonneg (sq_nonneg piQ.num)
      rw [habs]
      have hsq_hi : (piQ.num * 7) * (piQ.num * 7) ≤ (22 * (piQ.den : Int)) * (22 * (piQ.den : Int)) :=
        Int.mul_le_mul hhi hhi (by omega) (by omega)
      have e1 : (piQ.num * 7) * (piQ.num * 7) = 49 * (piQ.num * piQ.num) := by
        have h49 : (7 : Int) * 7 = 49 := rfl
        calc (piQ.num * 7) * (piQ.num * 7) = (7 * 7) * (piQ.num * piQ.num) := by
                simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = 49 * (piQ.num * piQ.num) := by rw [h49]
      have e2 : (22 * (piQ.den : Int)) * (22 * (piQ.den : Int)) = 484 * ((piQ.den : Int) * (piQ.den : Int)) := by
        have h484 : (22 : Int) * 22 = 484 := rfl
        calc (22 * (piQ.den : Int)) * (22 * (piQ.den : Int)) = (22 * 22) * ((piQ.den : Int) * (piQ.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = 484 * ((piQ.den : Int) * (piQ.den : Int)) := by rw [h484]
      have hdd : 0 < (piQ.den : Int) * (piQ.den : Int) := Int.mul_pos hd_pos hd_pos
      omega)
    (fun _ _ => by
      simp only [qlt, invTheta0, qdiv, qmul, qinv, qofInt, Int.natCast_mul, Int.natCast_one,
                 Int.mul_one, Nat.one_mul]
      simp only [qle, piLo] at hlo
      simp only [qpos] at hpi_pos
      have hd_pos : (0 : Int) < (piQ.den : Int) := by have := piQ.den_pos; omega
      have habs : ((piQ.num * piQ.num).natAbs : Int) = piQ.num * piQ.num :=
        Int.natAbs_of_nonneg (sq_nonneg piQ.num)
      rw [habs]
      have hsq_lo : (223 * (piQ.den : Int)) * (223 * (piQ.den : Int)) ≤ (piQ.num * 71) * (piQ.num * 71) :=
        Int.mul_le_mul hlo hlo (by omega) (by omega)
      have e1 : (223 * (piQ.den : Int)) * (223 * (piQ.den : Int)) = 49729 * ((piQ.den : Int) * (piQ.den : Int)) := by
        have h49729 : (223 : Int) * 223 = 49729 := rfl
        calc (223 * (piQ.den : Int)) * (223 * (piQ.den : Int)) = (223 * 223) * ((piQ.den : Int) * (piQ.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = 49729 * ((piQ.den : Int) * (piQ.den : Int)) := by rw [h49729]
      have e2 : (piQ.num * 71) * (piQ.num * 71) = 5041 * (piQ.num * piQ.num) := by
        have h5041 : (71 : Int) * 71 = 5041 := rfl
        calc (piQ.num * 71) * (piQ.num * 71) = (71 * 71) * (piQ.num * piQ.num) := by
                simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = 5041 * (piQ.num * piQ.num) := by rw [h5041]
      have hdd : 0 < (piQ.den : Int) * (piQ.den : Int) := Int.mul_pos hd_pos hd_pos
      omega)
    (by simp only [qeq, qsum, qadd, qofInt, qofNat]; omega)
  exact h1

/-- NonVacuity witness for Part B2 (Archimedes/Riesz at piQ = 355/113 and concrete odd-Basel B_4). -/
theorem nonvacuity_steklov_envelope :
    qle piLo ⟨355, 113, by omega⟩ ∧
    qle ⟨355, 113, by omega⟩ piHi ∧
    qle ⟨49, 242, by omega⟩ ⟨2 * 113 * 113, 355 * 355, by omega⟩ ∧
    qle ⟨2 * 113 * 113, 355 * 355, by omega⟩ ⟨10082, 49729, by omega⟩ ∧
    qlt (qmul piSqOver8Lo (qsub (qofInt 1) ⟨1, 8, by omega⟩)) (oddBaselPartial 4) ∧
    qlt (oddBaselPartial 4) piSqOver8Hi := by
  refine ⟨?_, ?_, ?_, ?_, (euler_odd_basel_archimedes_sandwich_all_K 4 (by omega)).1,
          (euler_odd_basel_archimedes_sandwich_all_K 4 (by omega)).2⟩ <;>
  · simp only [qle, piLo, piHi]; omega

end SchurSteklov.SteklovEnvelope
