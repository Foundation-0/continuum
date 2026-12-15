/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

KahlerSchurPTKrein.GaussInt
Pure-Init Lean 4.36.0 exact Gaussian integers Z[i], finite Fin-indexed sums,
and arbitrary-dimension Z[i] matrix / Hermitian form algebra.
Axioms: [propext, Quot.sound] only (pure Init, zero Mathlib, zero Classical.choice).
-/
module

@[expose] public section

namespace KahlerSchurPTKrein

/-- Exact Gaussian integer a + b*i in Z[i]. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imagI : GaussInt := ⟨0, 1⟩
def ofInt (k : Int) : GaussInt := ⟨k, 0⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def smulInt (k : Int) (a : GaussInt) : GaussInt := ⟨k * a.re, k * a.im⟩
def normSq (a : GaussInt) : Int := a.re * a.re + a.im * a.im
def l1Norm (a : GaussInt) : Int := Int.ofNat (Int.natAbs a.re) + Int.ofNat (Int.natAbs a.im)

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩
instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

@[ext]
theorem ext {a b : GaussInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

theorem zero_re : (0 : GaussInt).re = 0 := rfl
theorem zero_im : (0 : GaussInt).im = 0 := rfl
theorem one_re : (1 : GaussInt).re = 1 := rfl
theorem one_im : (1 : GaussInt).im = 0 := rfl
theorem add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
theorem add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
theorem sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
theorem sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
theorem neg_re (a : GaussInt) : (-a).re = -a.re := rfl
theorem neg_im (a : GaussInt) : (-a).im = -a.im := rfl
theorem mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem conj_re (a : GaussInt) : (conj a).re = a.re := rfl
theorem conj_im (a : GaussInt) : (conj a).im = -a.im := rfl
theorem smulInt_re (k : Int) (a : GaussInt) : (smulInt k a).re = k * a.re := rfl
theorem smulInt_im (k : Int) (a : GaussInt) : (smulInt k a).im = k * a.im := rfl

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt => exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)
  | inr hge =>
    cases hge with
    | inl heq => rw [heq]; exact Int.le_refl 0
    | inr hgt => exact Int.le_of_lt (Int.mul_pos hgt hgt)

theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases Int.lt_or_lt_of_ne hx with
  | inl hlt => exact Int.mul_pos_of_neg_of_neg hlt hlt
  | inr hgt => exact Int.mul_pos hgt hgt

theorem normSq_nonneg (a : GaussInt) : 0 ≤ normSq a :=
  Int.add_nonneg (int_sq_nonneg a.re) (int_sq_nonneg a.im)

theorem normSq_eq_zero_iff (a : GaussInt) : normSq a = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have hre_nn : 0 ≤ a.re * a.re := int_sq_nonneg a.re
    have him_nn : 0 ≤ a.im * a.im := int_sq_nonneg a.im
    have hre0 : a.re * a.re = 0 := by omega
    have him0 : a.im * a.im = 0 := by omega
    have hr : a.re = 0 := by
      cases Int.mul_eq_zero.mp hre0 with
      | inl h1 => exact h1
      | inr h1 => exact h1
    have hi : a.im = 0 := by
      cases Int.mul_eq_zero.mp him0 with
      | inl h1 => exact h1
      | inr h1 => exact h1
    exact ext hr hi
  · intro h
    rw [h]
    rfl

theorem normSq_pos_of_ne_zero {a : GaussInt} (ha : a ≠ 0) : 0 < normSq a := by
  have hnn : 0 ≤ normSq a := normSq_nonneg a
  have hne : normSq a ≠ 0 := fun h0 => ha ((normSq_eq_zero_iff a).mp h0)
  omega

theorem normSq_conj (a : GaussInt) : normSq (conj a) = normSq a := by
  unfold normSq conj
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem normSq_neg (a : GaussInt) : normSq (-a) = normSq a := by
  unfold normSq
  simp only [neg_re, neg_im, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem normSq_mul (a b : GaussInt) : normSq (a * b) = normSq a * normSq b := by
  unfold normSq
  simp only [mul_re, mul_im, Int.sub_eq_add_neg, Int.mul_add,
    Int.mul_neg, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
  omega

theorem mul_eq_zero {a b : GaussInt} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hn : normSq (a * b) = 0 := (normSq_eq_zero_iff (a * b)).mpr h
  rw [normSq_mul] at hn
  cases Int.mul_eq_zero.mp hn with
  | inl ha => exact Or.inl ((normSq_eq_zero_iff a).mp ha)
  | inr hb => exact Or.inr ((normSq_eq_zero_iff b).mp hb)

theorem add_comm (a b : GaussInt) : a + b = b + a := by
  apply ext <;> simp only [add_re, add_im] <;> omega

theorem add_assoc (a b c : GaussInt) : (a + b) + c = a + (b + c) := by
  apply ext <;> simp only [add_re, add_im] <;> omega

theorem zero_add (a : GaussInt) : 0 + a = a := by
  apply ext <;> simp only [add_re, add_im, zero_re, zero_im, Int.zero_add]

theorem add_zero (a : GaussInt) : a + 0 = a := by
  apply ext <;> simp only [add_re, add_im, zero_re, zero_im, Int.add_zero]

theorem add_neg_self (a : GaussInt) : a + (-a) = 0 := by
  apply ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> omega

theorem sub_eq_add_neg (a b : GaussInt) : a - b = a + (-b) := by
  apply ext <;> simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im] <;> omega

theorem sub_self (a : GaussInt) : a - a = 0 := by
  apply ext <;> simp only [sub_re, sub_im, zero_re, zero_im] <;> omega

theorem neg_zero : -(0 : GaussInt) = 0 := rfl

theorem neg_neg (a : GaussInt) : -(-a) = a := by
  apply ext <;> simp only [neg_re, neg_im, Int.neg_neg]

theorem neg_add (a b : GaussInt) : -(a + b) = (-a) + (-b) := by
  apply ext <;> simp only [neg_re, neg_im, add_re, add_im] <;> omega

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  apply ext <;> simp only [mul_re, mul_im, Int.mul_comm] <;> omega

theorem mul_assoc (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  apply ext <;> simp only [mul_re, mul_im, Int.sub_eq_add_neg, Int.mul_add,
    Int.mul_neg, Int.mul_comm, Int.mul_left_comm] <;> omega

theorem zero_mul (a : GaussInt) : 0 * a = 0 := by
  apply ext <;> simp only [mul_re, mul_im, zero_re, zero_im, Int.zero_mul, Int.sub_self, Int.add_zero]

theorem mul_zero (a : GaussInt) : a * 0 = 0 := by
  rw [mul_comm]; exact zero_mul a

theorem one_mul (a : GaussInt) : 1 * a = a := by
  apply ext <;> simp only [mul_re, mul_im, one_re, one_im, Int.one_mul, Int.zero_mul,
    Int.sub_zero, Int.add_zero]

theorem mul_one (a : GaussInt) : a * 1 = a := by
  rw [mul_comm]; exact one_mul a

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  apply ext <;> simp only [mul_re, mul_im, add_re, add_im, Int.sub_eq_add_neg,
    Int.mul_add, Int.neg_add] <;> omega

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : GaussInt) : a * (-b) = -(a * b) := by
  apply ext <;> simp only [mul_re, mul_im, neg_re, neg_im, Int.mul_neg] <;> omega

theorem neg_mul (a b : GaussInt) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : GaussInt) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : GaussInt) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem conj_zero : conj 0 = 0 := rfl
theorem conj_one : conj 1 = 1 := rfl
theorem conj_ofInt (k : Int) : conj (ofInt k) = ofInt k := by
  apply ext <;> simp only [conj_re, conj_im, ofInt, Int.neg_zero]

theorem conj_conj (a : GaussInt) : conj (conj a) = a := by
  apply ext <;> simp only [conj_re, conj_im, Int.neg_neg]

theorem conj_add (a b : GaussInt) : conj (a + b) = conj a + conj b := by
  apply ext <;> simp only [conj_re, conj_im, add_re, add_im] <;> omega

theorem conj_neg (a : GaussInt) : conj (-a) = -(conj a) := by
  apply ext <;> simp only [conj_re, conj_im, neg_re, neg_im]

theorem conj_sub (a b : GaussInt) : conj (a - b) = conj a - conj b := by
  apply ext <;> simp only [conj_re, conj_im, sub_re, sub_im] <;> omega

theorem conj_mul (a b : GaussInt) : conj (a * b) = conj a * conj b := by
  apply ext <;> simp only [conj_re, conj_im, mul_re, mul_im, Int.mul_neg, Int.neg_mul,
    Int.neg_neg] <;> omega

theorem conj_smulInt (k : Int) (a : GaussInt) : conj (smulInt k a) = smulInt k (conj a) := by
  apply ext <;> simp only [conj_re, conj_im, smulInt_re, smulInt_im, Int.mul_neg]

theorem conj_mul_self (a : GaussInt) : conj a * a = ofInt (normSq a) := by
  apply ext
  · simp only [mul_re, conj_re, conj_im, ofInt, normSq, Int.neg_mul]
    omega
  · simp only [mul_im, conj_re, conj_im, ofInt, Int.mul_neg, Int.mul_comm]
    omega

theorem mul_conj_self (a : GaussInt) : a * conj a = ofInt (normSq a) := by
  rw [mul_comm]; exact conj_mul_self a

theorem smulInt_eq_ofInt_mul (k : Int) (a : GaussInt) : smulInt k a = ofInt k * a := by
  apply ext <;> simp only [smulInt_re, smulInt_im, mul_re, mul_im, ofInt, Int.zero_mul,
    Int.sub_zero, Int.add_zero]

theorem smulInt_add (k : Int) (a b : GaussInt) : smulInt k (a + b) = smulInt k a + smulInt k b := by
  apply ext <;> simp only [smulInt_re, smulInt_im, add_re, add_im, Int.mul_add]

theorem smulInt_sub (k : Int) (a b : GaussInt) : smulInt k (a - b) = smulInt k a - smulInt k b := by
  apply ext <;> simp only [smulInt_re, smulInt_im, sub_re, sub_im, Int.mul_sub]

theorem smulInt_mul_left (k : Int) (a b : GaussInt) : smulInt k (a * b) = smulInt k a * b := by
  rw [smulInt_eq_ofInt_mul, smulInt_eq_ofInt_mul, mul_assoc]

theorem smulInt_mul_right (k : Int) (a b : GaussInt) : smulInt k (a * b) = a * smulInt k b := by
  rw [smulInt_eq_ofInt_mul, smulInt_eq_ofInt_mul, ← mul_assoc, mul_comm (ofInt k) a, mul_assoc]

theorem smulInt_smulInt (k1 k2 : Int) (a : GaussInt) :
    smulInt k1 (smulInt k2 a) = smulInt (k1 * k2) a := by
  apply ext <;> simp only [smulInt_re, smulInt_im, Int.mul_assoc]

theorem smulInt_cancel_left {k : Int} (hk : k ≠ 0) {a b : GaussInt}
    (h : smulInt k a = smulInt k b) : a = b := by
  have hre : k * a.re = k * b.re := congrArg GaussInt.re h
  have him : k * a.im = k * b.im := congrArg GaussInt.im h
  exact ext (Int.eq_of_mul_eq_mul_left hk hre) (Int.eq_of_mul_eq_mul_left hk him)

theorem im_eq_zero_of_conj_eq {a : GaussInt} (h : conj a = a) : a.im = 0 := by
  have him : -a.im = a.im := congrArg GaussInt.im h
  omega

theorem conj_eq_zero_iff (a : GaussInt) : conj a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hre : (conj a).re = (0 : GaussInt).re := congrArg GaussInt.re h
    have him : (conj a).im = (0 : GaussInt).im := congrArg GaussInt.im h
    simp only [conj_re, conj_im, zero_re, zero_im] at hre him
    exact ext (by simp only [zero_re]; exact hre) (by simp only [zero_im]; omega)
  · intro h; rw [h]; rfl

end GaussInt

/-! ### Finite sums over `Fin n` for `Int` and `GaussInt` -/

def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def finSumG : {n : Nat} → (Fin n → GaussInt) → GaussInt
  | 0, _ => 0
  | n + 1, f => finSumG (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumInt_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h _]

theorem finSumInt_zero {n : Nat} : finSumInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumInt, ih, Int.add_zero]

theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSumInt_sub {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => simp only [finSumInt, Int.mul_zero]
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction n with
  | zero => simp only [finSumInt, Int.zero_mul]
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSumInt_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumInt f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSumInt]
    exact Int.add_nonneg (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h _)

theorem finSumInt_eq_zero_iff_of_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    finSumInt f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [finSumInt]
    have hnn1 : 0 ≤ finSumInt (fun i : Fin k => f i.castSucc) :=
      finSumInt_nonneg _ (fun i => h i.castSucc)
    have hnn2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := h ⟨k, Nat.lt_succ_self k⟩
    constructor
    · intro hsum i
      have h1 : finSumInt (fun i : Fin k => f i.castSucc) = 0 := by omega
      have h2 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      have hall := (ih (fun i => f i.castSucc) (fun i => h i.castSucc)).mp h1
      by_cases hik : i.val < k
      · have heq : i = (⟨i.val, hik⟩ : Fin k).castSucc := Fin.ext rfl
        rw [heq]; exact hall ⟨i.val, hik⟩
      · have hilt := i.isLt
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by omega)
        rw [heq]; exact h2
    · intro hall
      have h1 : finSumInt (fun i : Fin k => f i.castSucc) = 0 :=
        (ih (fun i => f i.castSucc) (fun i => h i.castSucc)).mpr (fun i => hall i.castSucc)
      rw [h1, hall ⟨k, Nat.lt_succ_self k⟩]; rfl

theorem finSumInt_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumInt (fun i => finSumInt (fun j => f i j)) =
      finSumInt (fun j => finSumInt (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumInt]
    symm
    exact finSumInt_zero
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSumInt_add]

theorem finSumInt_single {n : Nat} (j : Fin n) (v : Int) :
    finSumInt (fun i : Fin n => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSumInt]
    have hjlt := j.isLt
    by_cases hjk : j.val < k
    · have hj_ne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq; have hval : k = j.val := congrArg Fin.val heq; omega
      simp only [hj_ne, ite_false, Int.add_zero]
      let j' : Fin k := ⟨j.val, hjk⟩
      have hcongr : (fun i : Fin k => if i.castSucc = j then v else 0) =
          (fun i : Fin k => if i = j' then v else 0) := by
        funext i
        by_cases h : i = j'
        · subst h
          have heq : Fin.castSucc j' = j := Fin.ext rfl
          simp only [heq, ite_true]
        · have hne : Fin.castSucc i ≠ j := by
            intro heq
            apply h
            have hval : (Fin.castSucc i).val = j.val := congrArg Fin.val heq
            exact Fin.ext hval
          simp only [hne, h, ite_false]
      rw [hcongr]
      exact ih j'
    · have hj_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j :=
        Fin.ext (show k = j.val by omega)
      simp only [hj_eq, ite_true]
      have hzero : finSumInt (fun i : Fin k => if i.castSucc = j then v else 0) = 0 :=
        Eq.trans
          (finSumInt_congr _ (fun _ => 0) fun i => by
            have hilt := i.isLt
            have hne : i.castSucc ≠ j := by
              intro heq; have hval : i.val = j.val := congrArg Fin.val heq; omega
            simp only [hne, ite_false])
          finSumInt_zero
      rw [hzero, Int.zero_add]

theorem finSumG_congr {n : Nat} (f g : Fin n → GaussInt) (h : ∀ i, f i = g i) :
    finSumG f = finSumG g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumG]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h _]

theorem finSumG_zero {n : Nat} : finSumG (fun _ : Fin n => (0 : GaussInt)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumG, ih, GaussInt.add_zero]

theorem finSumG_re {n : Nat} (f : Fin n → GaussInt) :
    (finSumG f).re = finSumInt (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumG, finSumInt, GaussInt.add_re]
    rw [ih (fun i => f i.castSucc)]

theorem finSumG_im {n : Nat} (f : Fin n → GaussInt) :
    (finSumG f).im = finSumInt (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumG, finSumInt, GaussInt.add_im]
    rw [ih (fun i => f i.castSucc)]

theorem finSumG_add {n : Nat} (f g : Fin n → GaussInt) :
    finSumG (fun i => f i + g i) = finSumG f + finSumG g := by
  apply GaussInt.ext
  · simp only [finSumG_re, GaussInt.add_re, finSumInt_add]
  · simp only [finSumG_im, GaussInt.add_im, finSumInt_add]

theorem finSumG_sub {n : Nat} (f g : Fin n → GaussInt) :
    finSumG (fun i => f i - g i) = finSumG f - finSumG g := by
  apply GaussInt.ext
  · simp only [finSumG_re, GaussInt.sub_re, finSumInt_sub]
  · simp only [finSumG_im, GaussInt.sub_im, finSumInt_sub]

theorem finSumG_neg {n : Nat} (f : Fin n → GaussInt) :
    finSumG (fun i => -(f i)) = -(finSumG f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumG]
    rw [ih (fun i => f i.castSucc), GaussInt.neg_add]

theorem finSumG_conj {n : Nat} (f : Fin n → GaussInt) :
    GaussInt.conj (finSumG f) = finSumG (fun i => GaussInt.conj (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumG, GaussInt.conj_add]
    rw [ih (fun i => f i.castSucc)]

theorem finSumG_mul_left {n : Nat} (c : GaussInt) (f : Fin n → GaussInt) :
    finSumG (fun i => c * f i) = c * finSumG f := by
  induction n with
  | zero => simp only [finSumG, GaussInt.mul_zero]
  | succ k ih =>
    simp only [finSumG]
    rw [ih (fun i => f i.castSucc), GaussInt.mul_add]

theorem finSumG_mul_right {n : Nat} (f : Fin n → GaussInt) (c : GaussInt) :
    finSumG (fun i => f i * c) = finSumG f * c := by
  induction n with
  | zero => simp only [finSumG, GaussInt.zero_mul]
  | succ k ih =>
    simp only [finSumG]
    rw [ih (fun i => f i.castSucc), GaussInt.add_mul]

theorem finSumG_smulInt {n : Nat} (c : Int) (f : Fin n → GaussInt) :
    finSumG (fun i => GaussInt.smulInt c (f i)) = GaussInt.smulInt c (finSumG f) := by
  simp only [GaussInt.smulInt_eq_ofInt_mul, finSumG_mul_left]

theorem finSumG_comm {m n : Nat} (f : Fin m → Fin n → GaussInt) :
    finSumG (fun i => finSumG (fun j => f i j)) =
      finSumG (fun j => finSumG (fun i => f i j)) := by
  apply GaussInt.ext
  · simp only [finSumG_re]; exact finSumInt_comm (fun i j => (f i j).re)
  · simp only [finSumG_im]; exact finSumInt_comm (fun i j => (f i j).im)

theorem finSumG_single {n : Nat} (j : Fin n) (v : GaussInt) :
    finSumG (fun i : Fin n => if i = j then v else 0) = v := by
  apply GaussInt.ext
  · rw [finSumG_re]
    exact Eq.trans
      (finSumInt_congr _ (fun i => if i = j then v.re else 0) fun i => by split <;> rfl)
      (finSumInt_single j v.re)
  · rw [finSumG_im]
    exact Eq.trans
      (finSumInt_congr _ (fun i => if i = j then v.im else 0) fun i => by split <;> rfl)
      (finSumInt_single j v.im)

/-! ### Arbitrary-dimension Gaussian integer matrix & Hermitian form algebra -/

abbrev GMat (m n : Nat) := Fin m → Fin n → GaussInt
abbrev GVec (n : Nat) := Fin n → GaussInt

def gMatZero (m n : Nat) : GMat m n := fun _ _ => 0

def gMatId (n : Nat) : GMat n n := fun i j => if i = j then 1 else 0

def gMatAdd {m n : Nat} (A B : GMat m n) : GMat m n := fun i j => A i j + B i j

def gMatSub {m n : Nat} (A B : GMat m n) : GMat m n := fun i j => A i j - B i j

def gMatSmulInt {m n : Nat} (k : Int) (A : GMat m n) : GMat m n :=
  fun i j => GaussInt.smulInt k (A i j)

def gMatMul {m k n : Nat} (A : GMat m k) (B : GMat k n) : GMat m n :=
  fun i j => finSumG (fun t => A i t * B t j)

def gConjTrans {m n : Nat} (A : GMat m n) : GMat n m :=
  fun i j => GaussInt.conj (A j i)

def gMatVecMul {m n : Nat} (A : GMat m n) (v : GVec n) : GVec m :=
  fun i => finSumG (fun j => A i j * v j)

def gVecAdd {n : Nat} (u v : GVec n) : GVec n := fun i => u i + v i
def gVecSub {n : Nat} (u v : GVec n) : GVec n := fun i => u i - v i
def gVecNeg {n : Nat} (u : GVec n) : GVec n := fun i => -(u i)
def gVecSmul {n : Nat} (c : GaussInt) (u : GVec n) : GVec n := fun i => c * u i
def gVecSmulInt {n : Nat} (k : Int) (u : GVec n) : GVec n := fun i => GaussInt.smulInt k (u i)

/-- Standard Hermitian inner product <u, v> = sum_i conj(u_i) * v_i. -/
def gInner {n : Nat} (u v : GVec n) : GaussInt :=
  finSumG (fun i => GaussInt.conj (u i) * v i)

/-- Hermitian quadratic form Q_G(v) = sum_{i,j} conj(v_i) * G_{ij} * v_j = <v, G v>. -/
def gQuadForm {n : Nat} (G : GMat n n) (v : GVec n) : GaussInt :=
  gInner v (gMatVecMul G v)

def gQuadFormRe {n : Nat} (G : GMat n n) (v : GVec n) : Int :=
  (gQuadForm G v).re

def IsHermitian {n : Nat} (G : GMat n n) : Prop :=
  gConjTrans G = G

/-- Hermitian and positive semidefinite on GAUSSIAN-INTEGER test vectors:
    `0 ≤ Re(v* G v)` for every `v ∈ ℤ[i]ⁿ`. This is the notion used throughout the bundle;
    the extension to all `v ∈ ℂⁿ` (by homogeneity and density) is not formalized. -/
def IsHermIntPSD {n : Nat} (G : GMat n n) : Prop :=
  IsHermitian G ∧ ∀ v : GVec n, 0 ≤ gQuadFormRe G v

theorem gMatMul_assoc {m k p n : Nat} (A : GMat m k) (B : GMat k p) (C : GMat p n) :
    gMatMul (gMatMul A B) C = gMatMul A (gMatMul B C) := by
  funext i j
  simp only [gMatMul]
  calc finSumG (fun t => finSumG (fun s => A i s * B s t) * C t j)
      = finSumG (fun t => finSumG (fun s => A i s * B s t * C t j)) :=
          finSumG_congr _ _ (fun t => (finSumG_mul_right _ _).symm)
    _ = finSumG (fun s => finSumG (fun t => A i s * B s t * C t j)) := finSumG_comm _
    _ = finSumG (fun s => A i s * finSumG (fun t => B s t * C t j)) := by
          apply finSumG_congr; intro s
          rw [← finSumG_mul_left]
          exact finSumG_congr _ _ (fun t => GaussInt.mul_assoc (A i s) (B s t) (C t j))

theorem gMatMul_id_left {m n : Nat} (A : GMat m n) : gMatMul (gMatId m) A = A := by
  funext i j
  simp only [gMatMul, gMatId]
  exact Eq.trans
    (finSumG_congr _ (fun t : Fin m => if t = i then A i j else 0) fun t => by
      by_cases h : i = t
      · subst h; simp only [ite_true, GaussInt.one_mul]
      · have h' : t ≠ i := fun heq => h heq.symm
        simp only [h, h', ite_false, GaussInt.zero_mul])
    (finSumG_single i (A i j))

theorem gMatMul_id_right {m n : Nat} (A : GMat m n) : gMatMul A (gMatId n) = A := by
  funext i j
  simp only [gMatMul, gMatId]
  exact Eq.trans
    (finSumG_congr _ (fun t : Fin n => if t = j then A i j else 0) fun t => by
      by_cases h : t = j
      · subst h; simp only [ite_true, GaussInt.mul_one]
      · simp only [h, ite_false, GaussInt.mul_zero])
    (finSumG_single j (A i j))

theorem gConjTrans_conjTrans {m n : Nat} (A : GMat m n) :
    gConjTrans (gConjTrans A) = A := by
  funext i j
  exact GaussInt.conj_conj (A i j)

theorem gConjTrans_mul {m k n : Nat} (A : GMat m k) (B : GMat k n) :
    gConjTrans (gMatMul A B) = gMatMul (gConjTrans B) (gConjTrans A) := by
  funext i j
  simp only [gConjTrans, gMatMul]
  rw [finSumG_conj]
  apply finSumG_congr; intro t
  rw [GaussInt.conj_mul, GaussInt.mul_comm]

theorem gConjTrans_add {m n : Nat} (A B : GMat m n) :
    gConjTrans (gMatAdd A B) = gMatAdd (gConjTrans A) (gConjTrans B) := by
  funext i j
  exact GaussInt.conj_add (A j i) (B j i)

theorem gConjTrans_sub {m n : Nat} (A B : GMat m n) :
    gConjTrans (gMatSub A B) = gMatSub (gConjTrans A) (gConjTrans B) := by
  funext i j
  exact GaussInt.conj_sub (A j i) (B j i)

theorem gConjTrans_smulInt {m n : Nat} (k : Int) (A : GMat m n) :
    gConjTrans (gMatSmulInt k A) = gMatSmulInt k (gConjTrans A) := by
  funext i j
  exact GaussInt.conj_smulInt k (A j i)

theorem gConjTrans_id (n : Nat) : gConjTrans (gMatId n) = gMatId n := by
  funext i j
  simp only [gConjTrans, gMatId]
  by_cases h : j = i
  · subst h; simp only [ite_true]; rfl
  · have h' : i ≠ j := fun heq => h heq.symm
    simp only [h, h', ite_false]; rfl

theorem gMatMul_add_left {m k n : Nat} (A : GMat m k) (B C : GMat k n) :
    gMatMul A (gMatAdd B C) = gMatAdd (gMatMul A B) (gMatMul A C) := by
  funext i j
  simp only [gMatMul, gMatAdd]
  rw [← finSumG_add]
  apply finSumG_congr; intro t; exact GaussInt.mul_add (A i t) (B t j) (C t j)

theorem gMatMul_sub_left {m k n : Nat} (A : GMat m k) (B C : GMat k n) :
    gMatMul A (gMatSub B C) = gMatSub (gMatMul A B) (gMatMul A C) := by
  funext i j
  simp only [gMatMul, gMatSub]
  rw [← finSumG_sub]
  apply finSumG_congr; intro t; exact GaussInt.mul_sub (A i t) (B t j) (C t j)

theorem gMatMul_add_right {m k n : Nat} (A B : GMat m k) (C : GMat k n) :
    gMatMul (gMatAdd A B) C = gMatAdd (gMatMul A C) (gMatMul B C) := by
  funext i j
  simp only [gMatMul, gMatAdd]
  rw [← finSumG_add]
  apply finSumG_congr; intro t; exact GaussInt.add_mul (A i t) (B i t) (C t j)

theorem gMatMul_sub_right {m k n : Nat} (A B : GMat m k) (C : GMat k n) :
    gMatMul (gMatSub A B) C = gMatSub (gMatMul A C) (gMatMul B C) := by
  funext i j
  simp only [gMatMul, gMatSub]
  rw [← finSumG_sub]
  apply finSumG_congr; intro t; exact GaussInt.sub_mul (A i t) (B i t) (C t j)

theorem gMatMul_smulInt_left {m k n : Nat} (c : Int) (A : GMat m k) (B : GMat k n) :
    gMatMul (gMatSmulInt c A) B = gMatSmulInt c (gMatMul A B) := by
  funext i j
  simp only [gMatMul, gMatSmulInt]
  rw [← finSumG_smulInt]
  apply finSumG_congr; intro t; exact (GaussInt.smulInt_mul_left c (A i t) (B t j)).symm

theorem gMatMul_smulInt_right {m k n : Nat} (c : Int) (A : GMat m k) (B : GMat k n) :
    gMatMul A (gMatSmulInt c B) = gMatSmulInt c (gMatMul A B) := by
  funext i j
  simp only [gMatMul, gMatSmulInt]
  rw [← finSumG_smulInt]
  apply finSumG_congr; intro t; exact (GaussInt.smulInt_mul_right c (A i t) (B t j)).symm

theorem gMatVecMul_mul {m k n : Nat} (A : GMat m k) (B : GMat k n) (v : GVec n) :
    gMatVecMul (gMatMul A B) v = gMatVecMul A (gMatVecMul B v) := by
  funext i
  simp only [gMatVecMul, gMatMul]
  calc finSumG (fun j => finSumG (fun t => A i t * B t j) * v j)
      = finSumG (fun j => finSumG (fun t => A i t * B t j * v j)) :=
          finSumG_congr _ _ (fun j => (finSumG_mul_right _ _).symm)
    _ = finSumG (fun t => finSumG (fun j => A i t * B t j * v j)) := finSumG_comm _
    _ = finSumG (fun t => A i t * finSumG (fun j => B t j * v j)) := by
          apply finSumG_congr; intro t
          rw [← finSumG_mul_left]
          exact finSumG_congr _ _ (fun j => GaussInt.mul_assoc (A i t) (B t j) (v j))

theorem gMatVecMul_id {n : Nat} (v : GVec n) : gMatVecMul (gMatId n) v = v := by
  funext i
  simp only [gMatVecMul, gMatId]
  exact Eq.trans
    (finSumG_congr _ (fun j : Fin n => if j = i then v i else 0) fun j => by
      by_cases h : i = j
      · subst h; simp only [ite_true, GaussInt.one_mul]
      · have h' : j ≠ i := fun heq => h heq.symm
        simp only [h, h', ite_false, GaussInt.zero_mul])
    (finSumG_single i (v i))

theorem gMatVecMul_add {m n : Nat} (A : GMat m n) (u v : GVec n) :
    gMatVecMul A (gVecAdd u v) = gVecAdd (gMatVecMul A u) (gMatVecMul A v) := by
  funext i
  simp only [gMatVecMul, gVecAdd]
  rw [← finSumG_add]
  apply finSumG_congr; intro j; exact GaussInt.mul_add (A i j) (u j) (v j)

theorem gMatVecMul_neg {m n : Nat} (A : GMat m n) (v : GVec n) :
    gMatVecMul A (gVecNeg v) = gVecNeg (gMatVecMul A v) := by
  funext i
  simp only [gMatVecMul, gVecNeg]
  rw [← finSumG_neg]
  apply finSumG_congr; intro j; exact GaussInt.mul_neg (A i j) (v j)

theorem gMatVecMul_smulInt {m n : Nat} (k : Int) (A : GMat m n) (v : GVec n) :
    gMatVecMul A (gVecSmulInt k v) = gVecSmulInt k (gMatVecMul A v) := by
  funext i
  simp only [gMatVecMul, gVecSmulInt]
  rw [← finSumG_smulInt]
  apply finSumG_congr; intro j; exact (GaussInt.smulInt_mul_right k (A i j) (v j)).symm

theorem gMatVecMul_matAdd {m n : Nat} (A B : GMat m n) (v : GVec n) :
    gMatVecMul (gMatAdd A B) v = gVecAdd (gMatVecMul A v) (gMatVecMul B v) := by
  funext i
  simp only [gMatVecMul, gMatAdd, gVecAdd]
  rw [← finSumG_add]
  apply finSumG_congr; intro j; exact GaussInt.add_mul (A i j) (B i j) (v j)

theorem gMatVecMul_matSub {m n : Nat} (A B : GMat m n) (v : GVec n) :
    gMatVecMul (gMatSub A B) v = gVecSub (gMatVecMul A v) (gMatVecMul B v) := by
  funext i
  simp only [gMatVecMul, gMatSub, gVecSub]
  rw [← finSumG_sub]
  apply finSumG_congr; intro j; exact GaussInt.sub_mul (A i j) (B i j) (v j)

theorem gMatVecMul_matSmulInt {m n : Nat} (k : Int) (A : GMat m n) (v : GVec n) :
    gMatVecMul (gMatSmulInt k A) v = gVecSmulInt k (gMatVecMul A v) := by
  funext i
  simp only [gMatVecMul, gMatSmulInt, gVecSmulInt]
  rw [← finSumG_smulInt]
  apply finSumG_congr; intro j; exact (GaussInt.smulInt_mul_left k (A i j) (v j)).symm

theorem gInner_conj_symm {n : Nat} (u v : GVec n) :
    GaussInt.conj (gInner u v) = gInner v u := by
  simp only [gInner]
  rw [finSumG_conj]
  apply finSumG_congr; intro i
  rw [GaussInt.conj_mul, GaussInt.conj_conj, GaussInt.mul_comm]

theorem gInner_add_left {n : Nat} (u1 u2 v : GVec n) :
    gInner (gVecAdd u1 u2) v = gInner u1 v + gInner u2 v := by
  simp only [gInner, gVecAdd]
  rw [← finSumG_add]
  apply finSumG_congr; intro i
  rw [GaussInt.conj_add, GaussInt.add_mul]

theorem gInner_add_right {n : Nat} (u v1 v2 : GVec n) :
    gInner u (gVecAdd v1 v2) = gInner u v1 + gInner u v2 := by
  simp only [gInner, gVecAdd]
  rw [← finSumG_add]
  apply finSumG_congr; intro i
  rw [GaussInt.mul_add]

theorem gInner_sub_right {n : Nat} (u v1 v2 : GVec n) :
    gInner u (gVecSub v1 v2) = gInner u v1 - gInner u v2 := by
  simp only [gInner, gVecSub]
  rw [← finSumG_sub]
  apply finSumG_congr; intro i
  rw [GaussInt.mul_sub]

theorem gInner_neg_left {n : Nat} (u v : GVec n) :
    gInner (gVecNeg u) v = -(gInner u v) := by
  simp only [gInner, gVecNeg]
  rw [← finSumG_neg]
  apply finSumG_congr; intro i
  rw [GaussInt.conj_neg, GaussInt.neg_mul]

theorem gInner_neg_right {n : Nat} (u v : GVec n) :
    gInner u (gVecNeg v) = -(gInner u v) := by
  simp only [gInner, gVecNeg]
  rw [← finSumG_neg]
  apply finSumG_congr; intro i
  rw [GaussInt.mul_neg]

theorem gInner_smul_left {n : Nat} (c : GaussInt) (u v : GVec n) :
    gInner (gVecSmul c u) v = GaussInt.conj c * gInner u v := by
  simp only [gInner, gVecSmul]
  rw [← finSumG_mul_left]
  apply finSumG_congr; intro i
  rw [GaussInt.conj_mul, GaussInt.mul_assoc]

theorem gInner_smul_right {n : Nat} (c : GaussInt) (u v : GVec n) :
    gInner u (gVecSmul c v) = c * gInner u v := by
  simp only [gInner, gVecSmul]
  rw [← finSumG_mul_left]
  apply finSumG_congr; intro i
  rw [← GaussInt.mul_assoc, GaussInt.mul_comm (GaussInt.conj (u i)) c, GaussInt.mul_assoc]

theorem gInner_smulInt_left {n : Nat} (k : Int) (u v : GVec n) :
    gInner (gVecSmulInt k u) v = GaussInt.smulInt k (gInner u v) := by
  simp only [gInner, gVecSmulInt]
  rw [← finSumG_smulInt]
  apply finSumG_congr; intro i
  rw [GaussInt.conj_smulInt, GaussInt.smulInt_mul_left]

theorem gInner_smulInt_right {n : Nat} (k : Int) (u v : GVec n) :
    gInner u (gVecSmulInt k v) = GaussInt.smulInt k (gInner u v) := by
  simp only [gInner, gVecSmulInt]
  rw [← finSumG_smulInt]
  apply finSumG_congr; intro i
  rw [GaussInt.smulInt_mul_right]

theorem gInner_matVecMul_left {m n : Nat} (A : GMat m n) (u : GVec n) (v : GVec m) :
    gInner (gMatVecMul A u) v = gInner u (gMatVecMul (gConjTrans A) v) := by
  simp only [gInner, gMatVecMul, gConjTrans]
  calc finSumG (fun i => GaussInt.conj (finSumG (fun j => A i j * u j)) * v i)
      = finSumG (fun i => finSumG (fun j => GaussInt.conj (u j) * (GaussInt.conj (A i j) * v i))) := by
          apply finSumG_congr; intro i
          rw [finSumG_conj, ← finSumG_mul_right]
          apply finSumG_congr; intro j
          rw [GaussInt.conj_mul, GaussInt.mul_comm (GaussInt.conj (A i j)) (GaussInt.conj (u j)),
            GaussInt.mul_assoc]
    _ = finSumG (fun j => finSumG (fun i => GaussInt.conj (u j) * (GaussInt.conj (A i j) * v i))) :=
          finSumG_comm _
    _ = finSumG (fun j => GaussInt.conj (u j) * finSumG (fun i => GaussInt.conj (A i j) * v i)) :=
          finSumG_congr _ _ (fun j => finSumG_mul_left _ _)

theorem gInner_self_re {n : Nat} (v : GVec n) :
    (gInner v v).re = finSumInt (fun i => GaussInt.normSq (v i)) := by
  simp only [gInner, finSumG_re]
  apply finSumInt_congr; intro i
  rw [GaussInt.conj_mul_self]; rfl

theorem gInner_self_im {n : Nat} (v : GVec n) : (gInner v v).im = 0 := by
  apply GaussInt.im_eq_zero_of_conj_eq
  exact gInner_conj_symm v v

theorem gInner_self_nonneg {n : Nat} (v : GVec n) : 0 ≤ (gInner v v).re := by
  rw [gInner_self_re]
  exact finSumInt_nonneg _ (fun i => GaussInt.normSq_nonneg (v i))

theorem gInner_self_eq_zero_iff {n : Nat} (v : GVec n) :
    gInner v v = 0 ↔ ∀ i, v i = 0 := by
  constructor
  · intro h i
    have hre : (gInner v v).re = 0 := congrArg GaussInt.re h
    rw [gInner_self_re] at hre
    have hns := (finSumInt_eq_zero_iff_of_nonneg _ (fun j => GaussInt.normSq_nonneg (v j))).mp hre i
    exact (GaussInt.normSq_eq_zero_iff (v i)).mp hns
  · intro hall
    apply GaussInt.ext
    · rw [gInner_self_re]
      exact (finSumInt_eq_zero_iff_of_nonneg _ (fun j => GaussInt.normSq_nonneg (v j))).mpr
        (fun j => (GaussInt.normSq_eq_zero_iff (v j)).mpr (hall j))
    · exact gInner_self_im v

/-- Hermitian quadratic form of a Hermitian matrix is always real (imaginary part is 0). -/
theorem hermQuadForm_im_zero {n : Nat} (G : GMat n n) (hG : IsHermitian G) (v : GVec n) :
    (gQuadForm G v).im = 0 := by
  apply GaussInt.im_eq_zero_of_conj_eq
  unfold gQuadForm
  rw [gInner_conj_symm, gInner_matVecMul_left, hG]

theorem gQuadForm_conj_congruence {m n : Nat} (G : GMat m m) (B : GMat m n) (x : GVec n) :
    gQuadForm (gMatMul (gConjTrans B) (gMatMul G B)) x = gQuadForm G (gMatVecMul B x) := by
  unfold gQuadForm
  rw [gMatVecMul_mul, gMatVecMul_mul, ← gInner_matVecMul_left]

end KahlerSchurPTKrein

end
