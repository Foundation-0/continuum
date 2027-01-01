import Init

/-!
# AuditGapClosure: Formal Closure of the Remaining Audit Gaps in `navier-stokes-certificate-audit`

Standalone Lean 4.37.1 formalisation (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms).

Closes the three primary unformalised trust gaps catalogued in
`tristanbuckmaster/navier-stokes-certificate-audit`:
- **(A) `cuBLAS P4` Strassen-Free Closure (`ASSUMPTIONS.md:26`, `Assumptions.md:90`, `CUDA.md §(c)-(d)`):**
  Algorithm-agnostic a-posteriori residual enclosure, exact `Checked` / `CheckedSigned` bridge,
  ball-input & bilinear-form perturbation transfer, Ozaki / split-mantissa exact-integer & CRT
  accumulation closure, and explicit `2×2` Strassen + complex-3M adversarial counterexamples.
- **(B) `N27` 65,536-Row Pass Bound & Inductive Block-Elimination / Tree Schur-Complement Soundness
  (`ASSUMPTIONS.md:37`, `Assumptions.md:182 N27(f)`, `LIMITS.md:10,24`, `elimination/numeric.py:98`,
  `elimination/factor.py:148,170,938`):**
  Unconditional 65,536-row clamp eliminating OOB `row_exp` reads, H200 unclamped overflow witness,
  exact Schur-complement quadratic-form identity, Buckmaster Lemma 3 row-sum perturbation inequality,
  pivot-invertibility margin guard + Schur ball radius inflation + Sylvester sign preservation,
  `m`-front inductive tree elimination telescoping (general in the front count),
  and minimal `2×2` counterexample + universal unboundedness theorem when the pivot guard is removed.
- **(C) Zimmermann Adversarial ULP Gate (`ASSUMPTIONS.md:22,29-30`, `Assumptions.md:43-44,167`,
  `CUDA.md §(b)`, Gladman/Innocente/Mather/Ozaki/Zimmermann Aug 2026 Table 3):**
  Exact Muller ULP-to-relative-error & computable ball-radius conversion, pair-arithmetic runtime
  reference gate, kernel-verified budget clearance for all 9 active `nsorbit` CUDA fp64 elementary
  functions (`exp`, `log`, `sin`, `cos`, `tan`, `acos`, `atan2`, `pow`, `hypot`), and formal rejection
  guards for finite glibc 2.44 `sinh` and CUDA fp64 Bessel errors, and LLVM 22.1.8
  `pow` returning `-Inf` (which violates `NonNegOrInf`).
- **(D) Interlocking Master Theorem (`end_to_end_audit_gap_closure`).**
-/

namespace AuditGapClosure

/-! ## Section 0: Exact Rational Arithmetic (`Q`) over `Init` `Int` -/

/-- Exact unreduced rational number `num / den` with strictly positive integer denominator. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Q

def zero : Q := ⟨0, 1, by omega⟩
def one : Q := ⟨1, 1, by omega⟩
def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, by omega⟩
def mkPos (n d : Int) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

def beq (a b : Q) : Bool := decide (a.num * b.den = b.num * a.den)
def ble (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def blt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q :=
  if 0 ≤ a.num then a else neg a

def inv (a : Q) (h : a.num ≠ 0) : Q :=
  if hp : 0 < a.num then
    ⟨a.den, a.num, hp⟩
  else
    ⟨-a.den, -a.num, by omega⟩

def div (a b : Q) (hb : b.num ≠ 0) : Q := mul a (inv b hb)

def sq (a : Q) : Q := mul a a

/-- Exact IEEE-754 binary64 unit roundoff `u = 2^-53`. -/
def u_f64 : Q := ⟨1, (2 : Int) ^ 53, by decide⟩

/-- Exact IEEE-754 binary64 smallest positive subnormal `eta = 2^-1074`. -/
def eta_f64 : Q := ⟨1, (2 : Int) ^ 1074, Int.pow_pos (by omega)⟩

/-! ### Core `Int` helper lemmas for `Q` -/

private theorem int_mul_le_cancel_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  have h0 : 0 ≤ (y - x) * c := by
    rw [Int.sub_mul]
    omega
  have h1 : 0 ≤ y - x := by
    by_cases hxy : y - x < 0
    · have hneg : (y - x) * c < 0 := Int.mul_neg_of_neg_of_pos hxy hc
      omega
    · omega
  omega

private theorem int_mul_lt_cancel_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  have h0 : 0 < (y - x) * c := by
    rw [Int.sub_mul]
    omega
  have h1 : 0 < y - x := by
    by_cases hxy : y - x ≤ 0
    · have hnp : (y - x) * c ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hxy (by omega)
      omega
    · omega
  omega

private theorem int_mul_eq_cancel_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 := int_mul_le_cancel_pos hc (Int.le_of_eq h)
  have h2 := int_mul_le_cancel_pos hc (Int.le_of_eq h.symm)
  omega

/-! ### Equivalence and order laws -/

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  apply int_mul_eq_cancel_pos b.den_pos
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
    _ = (b.num * a.den) * c.den := by rw [h1]
    _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
    _ = (c.num * b.den) * a.den := by rw [h2]
    _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := Int.le_of_eq h

theorem le_of_lt {a b : Q} (h : lt a b) : le a b := Int.le_of_lt h

theorem le_antisymm_eqv {a b : Q} (h1 : le a b) (h2 : le b a) : eqv a b := by
  unfold le eqv at *; omega

theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  apply int_mul_le_cancel_pos b.den_pos
  have m1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := c.den_pos; omega)
  have m2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := a.den_pos; omega)
  have e1 : a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
  have e3 : (c.num * b.den) * a.den = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  omega

theorem lt_of_lt_of_le {a b c : Q} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold lt le at *
  apply int_mul_lt_cancel_pos b.den_pos
  have m1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right h1 c.den_pos
  have m2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := a.den_pos; omega)
  have e1 : a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
  have e3 : (c.num * b.den) * a.den = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  omega

theorem lt_of_le_of_lt {a b c : Q} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold lt le at *
  apply int_mul_lt_cancel_pos b.den_pos
  have m1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := c.den_pos; omega)
  have m2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Int.mul_lt_mul_of_pos_right h2 a.den_pos
  have e1 : a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
  have e3 : (c.num * b.den) * a.den = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  omega

theorem lt_trans {a b c : Q} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_irrefl (a : Q) : ¬ lt a a := by
  unfold lt; omega

theorem not_le_of_lt {a b : Q} (h : lt a b) : ¬ le b a := by
  unfold lt le at *; omega

theorem le_zero_iff (a : Q) : le a zero ↔ a.num ≤ 0 := by
  unfold le zero; simp

theorem zero_le_iff (a : Q) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero; simp

theorem zero_lt_iff (a : Q) : lt zero a ↔ 0 < a.num := by
  unfold lt zero; simp

theorem lt_zero_iff (a : Q) : lt a zero ↔ a.num < 0 := by
  unfold lt zero; simp

theorem eqv_zero_iff (a : Q) : eqv a zero ↔ a.num = 0 := by
  unfold eqv zero; simp

theorem ble_iff (a b : Q) : ble a b = true ↔ le a b := by
  unfold ble le; simp

theorem blt_iff (a b : Q) : blt a b = true ↔ lt a b := by
  unfold blt lt; simp

theorem blt_false_iff (a b : Q) : blt a b = false ↔ le b a := by
  unfold blt le; simp

/-! ### Algebraic laws (`eqv`-respecting ring + field operations) -/

theorem add_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv add at *; simp only
  grind

theorem neg_congr {a b : Q} (h : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *; simp only; grind

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  unfold eqv mul at *; simp only; grind

theorem abs_congr {a b : Q} (h : eqv a b) : eqv (abs a) (abs b) := by
  unfold eqv abs neg at *
  have ha := a.den_pos
  have hb := b.den_pos
  by_cases h1 : 0 ≤ a.num <;> by_cases h2 : 0 ≤ b.num
  · simp [h1, h2]; exact h
  · exfalso
    have hn : b.num < 0 := by omega
    have hmul1 : 0 ≤ a.num * b.den := Int.mul_nonneg h1 (by omega)
    have hmul2 : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos hn ha
    omega
  · exfalso
    have hn : a.num < 0 := by omega
    have hmul1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos hn hb
    have hmul2 : 0 ≤ b.num * a.den := Int.mul_nonneg h2 (by omega)
    omega
  · simp [h1, h2]; grind

theorem add_comm (a b : Q) : eqv (add a b) (add b a) := by
  unfold eqv add; simp only; grind

theorem add_assoc (a b c : Q) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add; simp only; grind

theorem add_zero (a : Q) : eqv (add a zero) a := by
  unfold eqv add zero; simp only; grind

theorem zero_add (a : Q) : eqv (add zero a) a := by
  unfold eqv add zero; simp only; grind

theorem add_neg_cancel (a : Q) : eqv (add a (neg a)) zero := by
  unfold eqv add neg zero; simp only; grind

theorem sub_self (a : Q) : eqv (sub a a) zero := add_neg_cancel a

theorem sub_add_cancel (a b : Q) : eqv (add (sub a b) b) a := by
  simp only [eqv, sub, add, neg]; grind

theorem mul_comm (a b : Q) : eqv (mul a b) (mul b a) := by
  unfold eqv mul; simp only; grind

theorem mul_assoc (a b c : Q) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eqv mul; simp only; grind

theorem mul_one (a : Q) : eqv (mul a one) a := by
  unfold eqv mul one; simp only; grind

theorem one_mul (a : Q) : eqv (mul one a) a := by
  unfold eqv mul one; simp only; grind

theorem mul_zero (a : Q) : eqv (mul a zero) zero := by
  unfold eqv mul zero; simp only; grind

theorem zero_mul (a : Q) : eqv (mul zero a) zero := by
  unfold eqv mul zero; simp only; grind

theorem left_distrib (a b c : Q) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eqv mul add; simp only; grind

theorem right_distrib (a b c : Q) : eqv (mul (add a b) c) (add (mul a c) (mul b c)) := by
  unfold eqv mul add; simp only; grind

theorem left_distrib_sub (a b c : Q) : eqv (mul a (sub b c)) (sub (mul a b) (mul a c)) := by
  simp only [eqv, mul, sub, add, neg]; grind

theorem right_distrib_sub (a b c : Q) : eqv (mul (sub a b) c) (sub (mul a c) (mul b c)) := by
  simp only [eqv, mul, sub, add, neg]; grind

theorem neg_neg (a : Q) : eqv (neg (neg a)) a := by
  simp only [eqv, neg]; grind

theorem neg_sub (a b : Q) : eqv (neg (sub a b)) (sub b a) := by
  simp only [eqv, sub, add, neg]; grind

theorem ofInt_add (m n : Int) : eqv (add (ofInt m) (ofInt n)) (ofInt (m + n)) := by
  unfold eqv add ofInt; simp only; grind

theorem ofInt_mul (m n : Int) : eqv (mul (ofInt m) (ofInt n)) (ofInt (m * n)) := by
  unfold eqv mul ofInt; simp only; grind

/-! ### Order & Absolute Value Laws -/

theorem add_le_add {a1 a2 b1 b2 : Q} (ha : le a1 a2) (hb : le b1 b2) :
    le (add a1 b1) (add a2 b2) := by
  unfold le add at *; simp only
  have h1 : a1.num * a2.den * (b1.den * b2.den) ≤ a2.num * a1.den * (b1.den * b2.den) :=
    Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt (Int.mul_pos b1.den_pos b2.den_pos))
  have h2 : b1.num * b2.den * (a1.den * a2.den) ≤ b2.num * b1.den * (a1.den * a2.den) :=
    Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt (Int.mul_pos a1.den_pos a2.den_pos))
  have e1 : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
      a1.num * a2.den * (b1.den * b2.den) + b1.num * b2.den * (a1.den * a2.den) := by grind
  have e2 : (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) =
      a2.num * a1.den * (b1.den * b2.den) + b2.num * b1.den * (a1.den * a2.den) := by grind
  omega

theorem sub_le_sub_of_le {a b c d : Q} (h1 : le a b) (h2 : le d c) : le (sub a c) (sub b d) := by
  apply add_le_add h1
  simp only [le, neg] at h2 ⊢
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem add_lt_add_of_lt_of_le {a1 a2 b1 b2 : Q} (ha : lt a1 a2) (hb : le b1 b2) :
    lt (add a1 b1) (add a2 b2) := by
  unfold lt le add at *; simp only
  have h1 : a1.num * a2.den * (b1.den * b2.den) < a2.num * a1.den * (b1.den * b2.den) :=
    Int.mul_lt_mul_of_pos_right ha (Int.mul_pos b1.den_pos b2.den_pos)
  have h2 : b1.num * b2.den * (a1.den * a2.den) ≤ b2.num * b1.den * (a1.den * a2.den) :=
    Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt (Int.mul_pos a1.den_pos a2.den_pos))
  have e1 : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
      a1.num * a2.den * (b1.den * b2.den) + b1.num * b2.den * (a1.den * a2.den) := by grind
  have e2 : (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) =
      a2.num * a1.den * (b1.den * b2.den) + b2.num * b1.den * (a1.den * a2.den) := by grind
  omega

theorem mul_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [zero_le_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  rw [zero_lt_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : le zero c) (h : le a b) :
    le (mul c a) (mul c b) := by
  rw [zero_le_iff] at hc
  unfold le mul at *; simp only
  have h1 : (a.num * b.den) * (c.num * c.den) ≤ (b.num * a.den) * (c.num * c.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg hc (Int.le_of_lt c.den_pos))
  have e1 : c.num * a.num * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by grind
  have e2 : c.num * b.num * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by grind
  omega

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : le zero c) (h : le a b) :
    le (mul a c) (mul b c) := by
  exact le_trans (le_of_eqv (mul_comm a c))
    (le_trans (mul_le_mul_of_nonneg_left hc h) (le_of_eqv (mul_comm c b)))

theorem mul_le_mul {a1 a2 b1 b2 : Q}
    (ha : le a1 a2) (hb : le b1 b2) (hb1 : le zero b1) (ha2 : le zero a2) :
    le (mul a1 b1) (mul a2 b2) :=
  le_trans (mul_le_mul_of_nonneg_right hb1 ha) (mul_le_mul_of_nonneg_left ha2 hb)

theorem sq_nonneg (a : Q) : le zero (sq a) := by
  rw [zero_le_iff]
  unfold sq mul; simp only
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a.num := by omega
    have hmul : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg hn hn
    have heq : (-a.num) * (-a.num) = a.num * a.num := by grind
    omega

theorem abs_nonneg (a : Q) : le zero (abs a) := by
  rw [zero_le_iff]
  by_cases h : 0 ≤ a.num
  · simp only [abs, h, ↓reduceIte]
  · simp only [abs, neg, h, ↓reduceIte]; omega

theorem abs_zero : eqv (abs zero) zero := by
  simp only [eqv, abs, zero]; decide

theorem abs_neg (a : Q) : eqv (abs (neg a)) (abs a) := by
  simp only [eqv, abs, neg]
  by_cases h : 0 ≤ a.num
  · by_cases h0 : a.num = 0
    · simp [h0]
    · have hn : ¬ (0 ≤ -a.num) := by omega
      simp only [h, hn, ↓reduceIte]; grind
  · have hp : 0 ≤ -a.num := by omega
    simp only [h, hp, ↓reduceIte]

theorem abs_sub_comm (a b : Q) : eqv (abs (sub a b)) (abs (sub b a)) :=
  eqv_trans (eqv_symm (abs_neg (sub a b))) (abs_congr (neg_sub a b))

theorem abs_of_nonneg {a : Q} (h : le zero a) : abs a = a := by
  rw [zero_le_iff] at h
  unfold abs; simp [h]

theorem le_abs_self (a : Q) : le a (abs a) := by
  unfold le abs neg
  by_cases h : 0 ≤ a.num
  · simp [h]
  · simp [h]
    have hn : a.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt a.den_pos)
    have hp : 0 ≤ -a.num * a.den := Int.mul_nonneg (by omega) (Int.le_of_lt a.den_pos)
    omega

theorem neg_le_abs_self (a : Q) : le (neg a) (abs a) := by
  exact le_trans (le_abs_self (neg a)) (le_of_eqv (abs_neg a))

theorem abs_le_iff {a r : Q} : le (abs a) r ↔ le (neg r) a ∧ le a r := by
  simp only [le, abs, neg]
  by_cases h : 0 ≤ a.num
  · simp only [h, ↓reduceIte]
    constructor
    · intro hr
      refine ⟨?_, hr⟩
      have h1 : 0 ≤ a.num * r.den := Int.mul_nonneg h (Int.le_of_lt r.den_pos)
      have h2 : 0 ≤ r.num * a.den := Int.le_trans h1 hr
      rw [Int.neg_mul]; omega
    · intro ⟨_, hr⟩; exact hr
  · simp only [h, ↓reduceIte]
    constructor
    · intro hr
      rw [Int.neg_mul] at hr
      refine ⟨by rw [Int.neg_mul]; omega, ?_⟩
      have h1 : a.num * r.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt r.den_pos)
      omega
    · intro ⟨hl, _⟩
      rw [Int.neg_mul] at hl ⊢
      omega

theorem abs_add_le (a b : Q) : le (abs (add a b)) (add (abs a) (abs b)) := by
  rw [abs_le_iff]
  constructor
  · have h3 : le (neg (add (abs a) (abs b))) (add (neg (abs a)) (neg (abs b))) := by
      simp only [le, add, neg]; grind
    have h4 : le (neg (abs a)) a := by
      have hna := neg_le_abs_self a
      simp only [le, neg] at hna ⊢; rw [Int.neg_mul] at hna ⊢; omega
    have h5 : le (neg (abs b)) b := by
      have hnb := neg_le_abs_self b
      simp only [le, neg] at hnb ⊢; rw [Int.neg_mul] at hnb ⊢; omega
    exact le_trans h3 (add_le_add h4 h5)
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub_le (a b c : Q) : le (abs (sub a c)) (add (abs (sub a b)) (abs (sub b c))) := by
  have heq : eqv (sub a c) (add (sub a b) (sub b c)) := by
    simp only [eqv, sub, add, neg]; grind
  exact le_trans (le_of_eqv (abs_congr heq)) (abs_add_le (sub a b) (sub b c))

theorem abs_mul (a b : Q) : eqv (abs (mul a b)) (mul (abs a) (abs b)) := by
  unfold eqv abs mul neg
  by_cases ha : 0 ≤ a.num <;> by_cases hb : 0 ≤ b.num
  · have hm : 0 ≤ a.num * b.num := Int.mul_nonneg ha hb
    simp [ha, hb, hm]
  · by_cases ha0 : a.num = 0
    · simp [ha0]
    · have hm : ¬ (0 ≤ a.num * b.num) := by
        have := Int.mul_neg_of_pos_of_neg (by omega : 0 < a.num) (by omega : b.num < 0)
        omega
      simp [ha, hb, hm]; grind
  · by_cases hb0 : b.num = 0
    · simp [hb0]
    · have hm : ¬ (0 ≤ a.num * b.num) := by
        have := Int.mul_neg_of_neg_of_pos (by omega : a.num < 0) (by omega : 0 < b.num)
        omega
      simp [ha, hb, hm]; grind
  · have hm : 0 ≤ a.num * b.num := by
      have := Int.mul_nonneg (by omega : 0 ≤ -a.num) (by omega : 0 ≤ -b.num)
      have he : (-a.num) * (-b.num) = a.num * b.num := by grind
      omega
    simp [ha, hb, hm]; grind

theorem abs_eq_zero_iff {a : Q} : eqv (abs a) zero ↔ eqv a zero := by
  unfold eqv abs neg zero
  by_cases h : 0 ≤ a.num <;> simp [h] <;> omega

theorem reverse_triangle (a b : Q) : le (sub (abs a) (abs b)) (abs (sub a b)) := by
  have h1 : le (abs a) (add (abs (sub a b)) (abs b)) := by
    have heq : eqv a (add (sub a b) b) := eqv_symm (sub_add_cancel a b)
    exact le_trans (le_of_eqv (abs_congr heq)) (abs_add_le (sub a b) b)
  have h2 := add_le_add h1 (le_refl (neg (abs b)))
  have e1 : eqv (sub (abs a) (abs b)) (add (abs a) (neg (abs b))) := eqv_refl _
  have e2 : eqv (add (add (abs (sub a b)) (abs b)) (neg (abs b))) (abs (sub a b)) := by
    unfold eqv add neg; simp only; grind
  exact le_trans (le_of_eqv e1) (le_trans h2 (le_of_eqv e2))

theorem two_mul_abs_mul_le_sq_add_sq (x y : Q) :
    le (mul (ofInt 2) (abs (mul x y))) (add (sq x) (sq y)) := by
  have hsq : le zero (sq (sub (abs x) (abs y))) := sq_nonneg _
  have hexp : eqv (sq (sub (abs x) (abs y)))
      (sub (add (sq x) (sq y)) (mul (ofInt 2) (abs (mul x y)))) := by
    have hax : eqv (sq (abs x)) (sq x) := by
      unfold eqv sq abs mul neg; by_cases hx : 0 ≤ x.num <;> simp [hx] <;> grind
    have hay : eqv (sq (abs y)) (sq y) := by
      unfold eqv sq abs mul neg; by_cases hy : 0 ≤ y.num <;> simp [hy] <;> grind
    have hxy := abs_mul x y
    simp only [eqv, sq, sub, add, neg, mul, ofInt] at hax hay hxy ⊢
    grind
  have hsub : le zero (sub (add (sq x) (sq y)) (mul (ofInt 2) (abs (mul x y)))) :=
    le_trans hsq (le_of_eqv hexp)
  have hadd := add_le_add hsub (le_refl (mul (ofInt 2) (abs (mul x y))))
  have e1 : eqv (mul (ofInt 2) (abs (mul x y))) (add zero (mul (ofInt 2) (abs (mul x y)))) :=
    eqv_symm (zero_add _)
  have e2 : eqv (add (sub (add (sq x) (sq y)) (mul (ofInt 2) (abs (mul x y))))
      (mul (ofInt 2) (abs (mul x y)))) (add (sq x) (sq y)) := sub_add_cancel _ _
  exact le_trans (le_of_eqv e1) (le_trans hadd (le_of_eqv e2))

/-! ### Inverse & Division Laws -/

theorem mul_inv_cancel (a : Q) (h : a.num ≠ 0) : eqv (mul a (inv a h)) one := by
  unfold eqv mul inv one
  by_cases hp : 0 < a.num <;> simp [hp] <;> grind

theorem inv_mul_cancel (a : Q) (h : a.num ≠ 0) : eqv (mul (inv a h) a) one :=
  eqv_trans (mul_comm _ _) (mul_inv_cancel a h)

theorem inv_pos {a : Q} (h : lt zero a) : lt zero (inv a (by rw [zero_lt_iff] at h; omega)) := by
  rw [zero_lt_iff] at h
  unfold lt inv zero
  simp [h, a.den_pos]

theorem abs_num_ne_zero {a : Q} (h : a.num ≠ 0) : (abs a).num ≠ 0 := by
  by_cases hp : 0 ≤ a.num
  · simp only [abs, hp, ↓reduceIte]; exact h
  · simp only [abs, neg, hp, ↓reduceIte]; omega

theorem abs_inv (a : Q) (h : a.num ≠ 0) :
    eqv (abs (inv a h)) (inv (abs a) (abs_num_ne_zero h)) := by
  simp only [eqv, abs, inv, neg]
  by_cases hp : 0 < a.num
  · have hge : 0 ≤ a.num := by omega
    have hd : 0 ≤ a.den := Int.le_of_lt a.den_pos
    simp only [hp, hge, hd, ↓reduceDIte, ↓reduceIte]
  · have hlt : a.num < 0 := by omega
    have hnge : ¬ (0 ≤ a.num) := by omega
    have hnd : ¬ (0 ≤ -a.den) := by have := a.den_pos; omega
    have hnp : 0 < -a.num := by omega
    simp only [hp, hnge, hnd, hnp, ↓reduceDIte, ↓reduceIte]; grind

theorem inv_antitone {a b : Q} (ha : lt zero a) (hab : le a b) :
    let ha' : a.num ≠ 0 := by rw [zero_lt_iff] at ha; omega
    let hb' : b.num ≠ 0 := by
      have hb : lt zero b := lt_of_lt_of_le ha hab
      rw [zero_lt_iff] at hb; omega
    le (inv b hb') (inv a ha') := by
  have ha0 : 0 < a.num := (zero_lt_iff a).1 ha
  have hb : lt zero b := lt_of_lt_of_le ha hab
  have hb0 : 0 < b.num := (zero_lt_iff b).1 hb
  dsimp only
  simp only [le, inv] at hab ⊢
  simp only [ha0, hb0, ↓reduceDIte]
  grind

/-- Exact bilinear perturbation bound for products `a * b - a0 * b0`. -/
theorem mul_perturb_bound {a a0 b b0 ra rb : Q}
    (ha : le (abs (sub a a0)) ra) (hb : le (abs (sub b b0)) rb) :
    le (abs (sub (mul a b) (mul a0 b0)))
       (add (add (mul ra (abs b0)) (mul (abs a0) rb)) (mul ra rb)) := by
  have hid : eqv (sub (mul a b) (mul a0 b0))
      (add (add (mul (sub a a0) b0) (mul a0 (sub b b0))) (mul (sub a a0) (sub b b0))) := by
    simp only [eqv, sub, add, neg, mul]; grind
  have h1 : le (abs (sub (mul a b) (mul a0 b0)))
      (add (add (abs (mul (sub a a0) b0)) (abs (mul a0 (sub b b0))))
           (abs (mul (sub a a0) (sub b b0)))) := by
    refine le_trans (le_of_eqv (abs_congr hid)) ?_
    refine le_trans (abs_add_le _ _) ?_
    exact add_le_add (abs_add_le _ _) (le_refl _)
  have hra0 : le zero ra := le_trans (abs_nonneg _) ha
  have hrb0 : le zero rb := le_trans (abs_nonneg _) hb
  have t1 : le (abs (mul (sub a a0) b0)) (mul ra (abs b0)) :=
    le_trans (le_of_eqv (abs_mul _ _)) (mul_le_mul_of_nonneg_right (abs_nonneg b0) ha)
  have t2 : le (abs (mul a0 (sub b b0))) (mul (abs a0) rb) :=
    le_trans (le_of_eqv (abs_mul _ _)) (mul_le_mul_of_nonneg_left (abs_nonneg a0) hb)
  have t3 : le (abs (mul (sub a a0) (sub b b0))) (mul ra rb) :=
    le_trans (le_of_eqv (abs_mul _ _)) (mul_le_mul ha hb (abs_nonneg _) hra0)
  exact le_trans h1 (add_le_add (add_le_add t1 t2) t3)

/-- Pivot-invertibility margin guard implies invertibility, lower bound, inverse perturbation bound,
    and exact sign preservation (critical for Sylvester inertia `n_- = b`). -/
theorem pivot_margin_guard_sound {p p0 rp : Q}
    (henc : le (abs (sub p p0)) rp)
    (hguard : lt zero (sub (abs p0) rp)) :
    (p.num ≠ 0) ∧
    (p0.num ≠ 0) ∧
    le (sub (abs p0) rp) (abs p) ∧
    ((lt zero p0 → lt zero p) ∧ (lt p0 zero → lt p zero)) := by
  have hlow : le (sub (abs p0) rp) (abs p) := by
    have hrev := reverse_triangle p0 p
    have hsym := le_trans (le_of_eqv (abs_sub_comm p0 p)) henc
    have hstep := le_trans hrev hsym
    have hsub := add_le_add hstep (le_refl (abs p))
    have hsub2 : le (sub (abs p0) (abs (sub p0 p))) (abs p) := by
      have e1 : eqv (sub (abs p0) (abs p)) (sub (abs p0) (abs p)) := eqv_refl _
      unfold le sub add neg at hrev ⊢
      have := p0.den_pos; have := p.den_pos; have := (abs p0).den_pos; have := (abs p).den_pos
      have := (abs (sub p0 p)).den_pos
      -- direct add/sub rearrangement
      have he : eqv (sub (abs p0) (abs (sub p0 p)))
          (add (abs p) (sub (sub (abs p0) (abs p)) (abs (sub p0 p)))) := by
        simp only [eqv, sub, add, neg]; grind
      have hle0 : le (sub (sub (abs p0) (abs p)) (abs (sub p0 p))) zero := by
        have := sub_le_sub_of_le hrev (le_refl (abs (sub p0 p)))
        exact le_trans this (le_of_eqv (sub_self _))
      have hadd := add_le_add (le_refl (abs p)) hle0
      exact le_trans (le_of_eqv he) (le_trans hadd (le_of_eqv (add_zero _)))
    exact le_trans (sub_le_sub_of_le (le_refl (abs p0)) hsym) hsub2
  have hp_abs_pos : lt zero (abs p) := lt_of_lt_of_le hguard hlow
  have hp_ne : p.num ≠ 0 := by
    intro hz
    have h0 : eqv (abs p) zero := abs_eq_zero_iff.2 ((eqv_zero_iff p).2 hz)
    have hlt := lt_of_lt_of_le hp_abs_pos (le_of_eqv h0)
    exact lt_irrefl zero hlt
  have hrp0 : le zero rp := le_trans (abs_nonneg _) henc
  have hp0_abs_pos : lt zero (abs p0) := by
    have h1 := add_lt_add_of_lt_of_le hguard hrp0
    have e1 : eqv (add zero zero) zero := add_zero zero
    have e2 : eqv (add (sub (abs p0) rp) rp) (abs p0) := sub_add_cancel _ _
    exact lt_of_le_of_lt (le_of_eqv (eqv_symm e1)) (lt_of_lt_of_le h1 (le_of_eqv e2))
  have hp0_ne : p0.num ≠ 0 := by
    intro hz
    have h0 : eqv (abs p0) zero := abs_eq_zero_iff.2 ((eqv_zero_iff p0).2 hz)
    exact lt_irrefl zero (lt_of_lt_of_le hp0_abs_pos (le_of_eqv h0))
  refine ⟨hp_ne, hp0_ne, hlow, ?_, ?_⟩
  · intro hp0_pos
    have hpos : abs p0 = p0 := abs_of_nonneg (le_of_lt hp0_pos)
    have hdist : le (neg rp) (sub p p0) := (abs_le_iff.1 henc).1
    have hshift := add_le_add hdist (le_refl p0)
    have he1 : eqv (add (neg rp) p0) (sub (abs p0) rp) := by
      rw [hpos]; exact add_comm (neg rp) p0
    have he2 : eqv (add (sub p p0) p0) p := sub_add_cancel p p0
    exact lt_of_lt_of_le hguard (le_trans (le_of_eqv (eqv_symm he1)) (le_trans hshift (le_of_eqv he2)))
  · intro hp0_neg
    have hneg : abs p0 = neg p0 := by
      unfold abs; have : ¬ (0 ≤ p0.num) := by rw [lt_zero_iff] at hp0_neg; omega
      simp [this]
    have hdist : le (sub p p0) rp := (abs_le_iff.1 henc).2
    have hshift := add_le_add hdist (le_refl p0)
    have he2 : eqv (add (sub p p0) p0) p := sub_add_cancel p p0
    have hneg_lt : lt (add rp p0) zero := by
      have h1 := add_lt_add_of_lt_of_le hguard (le_refl (add rp p0))
      have eL : eqv (add rp p0) (add zero (add rp p0)) := eqv_symm (zero_add _)
      have eR : eqv (add (sub (abs p0) rp) (add rp p0)) zero := by
        rw [hneg]; simp only [eqv, sub, add, neg, zero]; grind
      exact lt_of_le_of_lt (le_of_eqv eL) (lt_of_lt_of_le h1 (le_of_eqv eR))
    exact lt_of_le_of_lt (le_trans (le_of_eqv (eqv_symm he2)) hshift) hneg_lt

/-- Exact inverse perturbation bound under the pivot margin guard. -/
theorem inv_perturb_bound {p p0 rp : Q}
    (henc : le (abs (sub p p0)) rp)
    (hguard : lt zero (sub (abs p0) rp))
    (hp : p.num ≠ 0) (hp0 : p0.num ≠ 0) :
    let m := sub (abs p0) rp
    have hm_ne : m.num ≠ 0 := by
      have hm_pos : 0 < m.num := (zero_lt_iff m).1 hguard
      omega
    have hap0_ne : (abs p0).num ≠ 0 := abs_num_ne_zero hp0
    have hden_ne : (mul (abs p0) m).num ≠ 0 := by
      unfold mul; simp only; exact Int.mul_ne_zero hap0_ne hm_ne
    le (abs (sub (inv p hp) (inv p0 hp0))) (div rp (mul (abs p0) m) hden_ne) := by
  have hsound := pivot_margin_guard_sound henc hguard
  have hlow : le (sub (abs p0) rp) (abs p) := hsound.2.2.1
  have hap_pos : lt zero (abs p) := lt_of_lt_of_le hguard hlow
  have hrp0 : le zero rp := le_trans (abs_nonneg _) henc
  have hap0_pos : lt zero (abs p0) := by
    have h1 := add_lt_add_of_lt_of_le hguard hrp0
    have e1 : eqv zero (add zero zero) := eqv_symm (add_zero zero)
    have e2 : eqv (add (sub (abs p0) rp) rp) (abs p0) := sub_add_cancel _ _
    exact lt_of_le_of_lt (le_of_eqv e1) (lt_of_lt_of_le h1 (le_of_eqv e2))
  dsimp only
  -- Exact identity: p⁻¹ - p0⁻¹ = (p0 - p) * (p⁻¹ * p0⁻¹)
  have hid : eqv (sub (inv p hp) (inv p0 hp0))
      (mul (sub p0 p) (mul (inv p hp) (inv p0 hp0))) := by
    have h1 := mul_inv_cancel p hp
    have h2 := mul_inv_cancel p0 hp0
    simp only [eqv, sub, add, neg, mul, inv, one] at h1 h2 ⊢
    by_cases hpp : 0 < p.num <;> by_cases hp0p : 0 < p0.num <;>
      simp only [hpp, hp0p, ↓reduceDIte] at h1 h2 ⊢ <;> grind
  have habs_eq : eqv (abs (sub (inv p hp) (inv p0 hp0)))
      (mul (abs (sub p p0)) (mul (abs (inv p hp)) (abs (inv p0 hp0)))) := by
    refine eqv_trans (abs_congr hid) ?_
    refine eqv_trans (abs_mul _ _) ?_
    exact mul_congr (abs_sub_comm p0 p) (abs_mul _ _)
  have hap_ne : (abs p).num ≠ 0 := by rw [zero_lt_iff] at hap_pos; omega
  have hap0_ne : (abs p0).num ≠ 0 := by rw [zero_lt_iff] at hap0_pos; omega
  have hm_ne : (sub (abs p0) rp).num ≠ 0 := by rw [zero_lt_iff] at hguard; omega
  have hprod_le : le (mul (abs p0) (sub (abs p0) rp)) (mul (abs p) (abs p0)) := by
    exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt hap0_pos) hlow) (le_of_eqv (mul_comm _ _))
  have hprod_pos : lt zero (mul (abs p0) (sub (abs p0) rp)) := mul_pos hap0_pos hguard
  have hinv_le : le (mul (abs (inv p hp)) (abs (inv p0 hp0)))
      (inv (mul (abs p0) (sub (abs p0) rp)) (by unfold mul; simp only; exact Int.mul_ne_zero hap0_ne hm_ne)) := by
    have h1 := inv_antitone hprod_pos hprod_le
    have h2 : eqv (mul (abs (inv p hp)) (abs (inv p0 hp0)))
        (inv (mul (abs p) (abs p0)) (by unfold mul; simp only; exact Int.mul_ne_zero hap_ne hap0_ne)) := by
      have ha1 := abs_inv p hp
      have ha2 := abs_inv p0 hp0
      have h3 : eqv (mul (inv (abs p) hap_ne) (inv (abs p0) hap0_ne))
          (inv (mul (abs p) (abs p0)) (by unfold mul; simp only; exact Int.mul_ne_zero hap_ne hap0_ne)) := by
        have hp1 : 0 < (abs p).num := (zero_lt_iff _).1 hap_pos
        have hp2 : 0 < (abs p0).num := (zero_lt_iff _).1 hap0_pos
        have hp12 : 0 < (abs p).num * (abs p0).num := Int.mul_pos hp1 hp2
        simp only [eqv, mul, inv, hp1, hp2, hp12, ↓reduceDIte]
      exact eqv_trans (mul_congr ha1 ha2) h3
    exact le_trans (le_of_eqv h2) h1
  have hinv_nonneg : le zero (mul (abs (inv p hp)) (abs (inv p0 hp0))) :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact le_trans (le_of_eqv habs_eq) (mul_le_mul henc hinv_le hinv_nonneg hrp0)

/-! ### Finite Sums over `Fin n` -/

def sumFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => zero
  | n + 1, f => add (sumFin (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, eqv (f i) (g i)) :
    eqv (sumFin f) (sumFin g) := by
  induction n with
  | zero => exact eqv_refl zero
  | succ n ih =>
    simp only [sumFin]
    exact add_congr (ih fun i => h i.castSucc) (h (Fin.last n))

theorem sumFin_add {n : Nat} (f g : Fin n → Q) :
    eqv (sumFin (fun i => add (f i) (g i))) (add (sumFin f) (sumFin g)) := by
  induction n with
  | zero => exact eqv_symm (add_zero zero)
  | succ n ih =>
    simp only [sumFin]
    have h1 := add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc))
                         (eqv_refl (add (f (Fin.last n)) (g (Fin.last n))))
    have h2 : eqv (add (add (sumFin fun i : Fin n => f i.castSucc) (sumFin fun i : Fin n => g i.castSucc))
        (add (f (Fin.last n)) (g (Fin.last n))))
        (add (add (sumFin fun i : Fin n => f i.castSucc) (f (Fin.last n)))
             (add (sumFin fun i : Fin n => g i.castSucc) (g (Fin.last n)))) := by
      simp only [eqv, add]; grind
    exact eqv_trans h1 h2

theorem sumFin_sub {n : Nat} (f g : Fin n → Q) :
    eqv (sumFin (fun i => sub (f i) (g i))) (sub (sumFin f) (sumFin g)) := by
  induction n with
  | zero => simp only [eqv, sumFin, sub, add, neg, zero]; decide
  | succ n ih =>
    simp only [sumFin]
    have h1 := add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc))
                         (eqv_refl (sub (f (Fin.last n)) (g (Fin.last n))))
    have h2 : eqv (add (sub (sumFin fun i : Fin n => f i.castSucc) (sumFin fun i : Fin n => g i.castSucc))
        (sub (f (Fin.last n)) (g (Fin.last n))))
        (sub (add (sumFin fun i : Fin n => f i.castSucc) (f (Fin.last n)))
             (add (sumFin fun i : Fin n => g i.castSucc) (g (Fin.last n)))) := by
      simp only [eqv, sub, add, neg]; grind
    exact eqv_trans h1 h2

theorem sumFin_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    eqv (sumFin (fun i => mul c (f i))) (mul c (sumFin f)) := by
  induction n with
  | zero => exact eqv_symm (mul_zero c)
  | succ n ih =>
    simp only [sumFin]
    exact eqv_trans (add_congr (ih (fun i => f i.castSucc)) (eqv_refl _)) (eqv_symm (left_distrib _ _ _))

theorem sumFin_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    eqv (sumFin (fun i => mul (f i) c)) (mul (sumFin f) c) := by
  induction n with
  | zero => exact eqv_symm (zero_mul c)
  | succ n ih =>
    simp only [sumFin]
    exact eqv_trans (add_congr (ih (fun i => f i.castSucc)) (eqv_refl _)) (eqv_symm (right_distrib _ _ _))

theorem sumFin_le {n : Nat} {f g : Fin n → Q} (h : ∀ i, le (f i) (g i)) :
    le (sumFin f) (sumFin g) := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih =>
    simp only [sumFin]
    exact add_le_add (ih fun i => h i.castSucc) (h (Fin.last n))

theorem sumFin_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, le zero (f i)) :
    le zero (sumFin f) := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih =>
    simp only [sumFin]
    exact le_trans (le_of_eqv (eqv_symm (add_zero zero))) (add_le_add (ih fun i => h i.castSucc) (h (Fin.last n)))

theorem abs_sumFin_le {n : Nat} (f : Fin n → Q) :
    le (abs (sumFin f)) (sumFin (fun i => abs (f i))) := by
  induction n with
  | zero => exact le_of_eqv abs_zero
  | succ n ih =>
    simp only [sumFin]
    exact le_trans (abs_add_le _ _) (add_le_add (ih (fun i => f i.castSucc)) (le_refl _))

theorem sumFin_swap {m n : Nat} (F : Fin m → Fin n → Q) :
    eqv (sumFin (fun i => sumFin (fun j => F i j)))
        (sumFin (fun j => sumFin (fun i => F i j))) := by
  induction m with
  | zero =>
    simp only [sumFin]
    induction n with
    | zero => exact eqv_refl zero
    | succ n ihn =>
      simp only [sumFin]
      exact eqv_symm (eqv_trans (add_congr (eqv_symm (ihn (fun i j => F i j.castSucc))) (eqv_refl zero)) (add_zero zero))
  | succ m ihm =>
    simp only [sumFin]
    have h1 := add_congr (ihm (fun i j => F i.castSucc j)) (eqv_refl (sumFin fun j => F (Fin.last m) j))
    exact eqv_trans h1 (eqv_symm (sumFin_add _ _))

theorem sumFin_ofInt {n : Nat} (f : Fin n → Int) :
    eqv (sumFin (fun i => ofInt (f i))) (ofInt (sumFinInt f)) := by
  induction n with
  | zero => exact eqv_refl zero
  | succ n ih =>
    simp only [sumFin, sumFinInt]
    exact eqv_trans (add_congr (ih (fun i => f i.castSucc)) (eqv_refl _)) (ofInt_add _ _)

theorem sumFin_abs_eq_zero_imp {n : Nat} {f : Fin n → Q}
    (h : eqv (sumFin (fun i => abs (f i))) zero) : eqv (sumFin f) zero := by
  have hle : le (abs (sumFin f)) zero := le_trans (abs_sumFin_le f) (le_of_eqv h)
  have hge : le zero (abs (sumFin f)) := abs_nonneg _
  exact abs_eq_zero_iff.1 (le_antisymm_eqv hle hge)

end Q

/-! ## Section 1: Mirror of `buckmaster-audit` Core Structures (`ExtVal`, `RealBallQ`, `BallMatQ`, `CheckedQ`) -/

/-- Extended floating-point value matching `Float64Val` in `Audit/Common/Assumptions.lean`. -/
inductive ExtVal where
  | finite (v : Q)
  | posInf
  | negInf
  | nan

def ExtVal.IsFin : ExtVal → Prop
  | .finite _ => True
  | _ => False

/-- Non-negative or `+∞` (excluding `-∞`), matching `NonNegOrInf` in `Audit/Common/Assumptions.lean`
    and `Audit/Common/Ball.lean:15-16`. -/
def NonNegOrInf : ExtVal → Prop
  | .finite v => Q.le Q.zero v
  | .posInf => True
  | .negInf => False
  | .nan => True

/-- Real ball `(hi, lo, rad)` matching `RealBall` in `Audit/Common/Ball.lean:6`. -/
structure RealBallQ where
  hi : Q
  lo : Q
  rad : Q

def RealBallQ.mid (b : RealBallQ) : Q := Q.add b.hi b.lo

/-- Exact ball enclosure `|x - (hi + lo)| ≤ rad` with `0 ≤ rad`, matching `Encloses.finite` in `Ball.lean:51`. -/
def RealBallQ.Encloses (b : RealBallQ) (x : Q) : Prop :=
  Q.le Q.zero b.rad ∧ Q.le (Q.abs (Q.sub x b.mid)) b.rad

/-- Small low word `|lo| ≤ 2 u |hi|`, matching `SmallLow` in `Audit/Common/Ball.lean:38`. -/
def RealBallQ.SmallLow (b : RealBallQ) : Prop :=
  Q.le (Q.abs b.lo) (Q.mul (Q.mul (Q.ofInt 2) Q.u_f64) (Q.abs b.hi))

/-- Point-centered ball `(c, 0, r)` has `SmallLow` automatically. -/
theorem RealBallQ.smallLow_of_zero_lo (c r : Q) : (RealBallQ.mk c Q.zero r).SmallLow := by
  unfold RealBallQ.SmallLow
  have h1 : Q.eqv (Q.abs Q.zero) Q.zero := Q.abs_zero
  have h2 : Q.le Q.zero (Q.mul (Q.mul (Q.ofInt 2) Q.u_f64) (Q.abs c)) :=
    Q.mul_nonneg (Q.mul_nonneg (by unfold Q.le Q.zero Q.ofInt; decide)
                               (by unfold Q.le Q.zero Q.u_f64; decide)) (Q.abs_nonneg c)
  exact Q.le_trans (Q.le_of_eqv h1) h2

abbrev MatQ (m n : Nat) := Fin m → Fin n → Q
abbrev BallMatQ (m n : Nat) := Fin m → Fin n → RealBallQ

def EnclosesMatQ {m n : Nat} (B : BallMatQ m n) (X : MatQ m n) : Prop :=
  ∀ i j, (B i j).Encloses (X i j)

def matMul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) : MatQ m n :=
  fun i j => Q.sumFin (fun p => Q.mul (A i p) (B p j))

def absMatMul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) : MatQ m n :=
  fun i j => Q.sumFin (fun p => Q.abs (Q.mul (A i p) (B p j)))

/-- Exact mirror of `Common.Checked` from `Audit/Common/CheckedProduct.lean:45-53` for finite values. -/
structure CheckedQ {J : Nat} (x y : Fin J → Q) (loss : Q) (r : Q) : Prop where
  error : Q.le (Q.abs (Q.sub r (Q.sumFin (fun k => Q.mul (x k) (y k)))))
    (Q.add (Q.mul (Q.mul (Q.add (Q.ofNat J) (Q.mkPos 1 20 (by decide))) Q.u_f64)
                  (Q.sumFin (fun k => Q.abs (Q.mul (x k) (y k)))))
           loss)
  zero : Q.eqv (Q.sumFin (fun k => Q.abs (Q.mul (x k) (y k)))) Q.zero → Q.eqv r Q.zero

/-- Exact mirror of `Common.CheckedSigned` from `Audit/Common/CheckedProduct.lean:64-66`
    (needed on the Gram diagonal at `holds/enclosures.py:741`). -/
structure CheckedSignedQ {J : Nat} (x y : Fin J → Q) (loss : Q) (r : Q) : Prop where
  checked : CheckedQ x y loss r
  nonneg : (∀ k, Q.le Q.zero (Q.mul (x k) (y k))) → Q.le Q.zero r


/-! ## Section 2 (Pillar A): Algorithm-Agnostic `cuBLAS P4` Strassen-Free Closure -/

/-- Construct a ball matrix from any black-box midpoint `C_hat` and residual matrix `R`. -/
def mkBallMat {m n : Nat} (C_hat R : MatQ m n) : BallMatQ m n :=
  fun i j => ⟨C_hat i j, Q.zero, R i j⟩

/-- **Theorem A1a (Algorithm-Agnostic `cuBLAS P4` Enclosure):**
    Given ANY completely unconstrained matrix-product oracle `oracle` (even Strassen-like, Winograd,
    3M, or adversarial!) paired with an explicit a-posteriori residual enclosure certificate
    `|matMul A B i j - oracle A B i j| ≤ R i j`, the output ball matrix encloses `matMul A B`
    unconditionally, with zero assumptions on `oracle`'s internal algorithm. -/
theorem cublas_p4_algorithm_agnostic_enclosure {m k n : Nat}
    (oracle : MatQ m k → MatQ k n → MatQ m n)
    (A : MatQ m k) (B : MatQ k n) (R : MatQ m n)
    (hR_nonneg : ∀ i j, Q.le Q.zero (R i j))
    (hR_cert : ∀ i j, Q.le (Q.abs (Q.sub (matMul A B i j) (oracle A B i j))) (R i j)) :
    EnclosesMatQ (mkBallMat (oracle A B) R) (matMul A B) ∧
    (∀ i j, (mkBallMat (oracle A B) R i j).SmallLow) := by
  refine ⟨fun i j => ⟨hR_nonneg i j, ?_⟩, fun i j => RealBallQ.smallLow_of_zero_lo _ _⟩
  have hmid : Q.eqv (RealBallQ.mid (mkBallMat (oracle A B) R i j)) (oracle A B i j) :=
    Q.add_zero (oracle A B i j)
  have hsub : Q.eqv (Q.sub (matMul A B i j) (RealBallQ.mid (mkBallMat (oracle A B) R i j)))
      (Q.sub (matMul A B i j) (oracle A B i j)) :=
    Q.sub_congr (Q.eqv_refl _) hmid
  exact Q.le_trans (Q.le_of_eqv (Q.abs_congr hsub)) (hR_cert i j)

/-- **Theorem A1b (Exact `CheckedQ` Bridge):**
    If the a-posteriori residual certificate `R i j` lies inside Buckmaster's `(k + 1/20) u S + loss`
    envelope and vanishes when `S = 0`, then `oracle A B i j` satisfies `CheckedQ` without ANY
    assumption on how `oracle` computed its output. -/
theorem cublas_p4_bridges_checked {m k n : Nat}
    (oracle : MatQ m k → MatQ k n → MatQ m n)
    (A : MatQ m k) (B : MatQ k n) (R : MatQ m n) (loss : Q)
    (hR_cert : ∀ i j, Q.le (Q.abs (Q.sub (matMul A B i j) (oracle A B i j))) (R i j))
    (hR_env : ∀ i j, Q.le (R i j)
      (Q.add (Q.mul (Q.mul (Q.add (Q.ofNat k) (Q.mkPos 1 20 (by decide))) Q.u_f64)
                    (absMatMul A B i j))
             loss))
    (hR_zero : ∀ i j, Q.eqv (absMatMul A B i j) Q.zero → Q.eqv (R i j) Q.zero) :
    ∀ i j, CheckedQ (fun p => A i p) (fun p => B p j) loss (oracle A B i j) := by
  intro i j
  constructor
  · have hsym := Q.abs_sub_comm (oracle A B i j) (matMul A B i j)
    exact Q.le_trans (Q.le_of_eqv hsym) (Q.le_trans (hR_cert i j) (hR_env i j))
  · intro hS0
    have hsum0 : Q.eqv (matMul A B i j) Q.zero := Q.sumFin_abs_eq_zero_imp hS0
    have hR0 : Q.eqv (R i j) Q.zero := hR_zero i j hS0
    have habs0 : Q.le (Q.abs (Q.sub (matMul A B i j) (oracle A B i j))) Q.zero :=
      Q.le_trans (hR_cert i j) (Q.le_of_eqv hR0)
    have hsub0 : Q.eqv (Q.sub (matMul A B i j) (oracle A B i j)) Q.zero :=
      Q.abs_eq_zero_iff.1 (Q.le_antisymm_eqv habs0 (Q.abs_nonneg _))
    have hCeq : Q.eqv (oracle A B i j) (matMul A B i j) := by
      simp only [Q.eqv, Q.sub, Q.add, Q.neg, Q.zero] at hsub0 ⊢; grind
    exact Q.eqv_trans hCeq hsum0

/-- **Theorem A1c (`holds/enclosures.py:741` Gram-Diagonal Non-Negativity `CheckedSignedQ`):**
    On a Gram diagonal `B p i = A i p` where every product term is a square `≥ 0`, if the
    certified residual satisfies `R i i ≤ matMul A B i i`, then `oracle A B i i ≥ 0`
    unconditionally (closing the `CheckedSigned` sign gap without assuming no Strassen). -/
theorem cublas_p4_gram_diag_nonneg {m k : Nat}
    (oracle : MatQ m k → MatQ k m → MatQ m m)
    (A : MatQ m k) (R : MatQ m m) (loss : Q)
    (hR_cert : ∀ i j, Q.le (Q.abs (Q.sub (matMul A (fun p q => A q p) i j)
                                        (oracle A (fun p q => A q p) i j))) (R i j))
    (hR_env : ∀ i j, Q.le (R i j)
      (Q.add (Q.mul (Q.mul (Q.add (Q.ofNat k) (Q.mkPos 1 20 (by decide))) Q.u_f64)
                    (absMatMul A (fun p q => A q p) i j))
             loss))
    (hR_zero : ∀ i j, Q.eqv (absMatMul A (fun p q => A q p) i j) Q.zero → Q.eqv (R i j) Q.zero)
    (hR_diag : ∀ i, Q.le (R i i) (matMul A (fun p q => A q p) i i)) :
    ∀ i, CheckedSignedQ (fun p => A i p) (fun p => A i p) loss (oracle A (fun p q => A q p) i i) := by
  intro i
  refine ⟨cublas_p4_bridges_checked oracle A (fun p q => A q p) R loss hR_cert hR_env hR_zero i i, ?_⟩
  intro _
  have herr := hR_cert i i
  have hle : Q.le (Q.sub (matMul A (fun p q => A q p) i i) (oracle A (fun p q => A q p) i i)) (R i i) :=
    (Q.abs_le_iff.1 herr).2
  have h1 := Q.le_trans hle (hR_diag i)
  -- M - C ≤ M  ==>  0 ≤ C
  have hadd := Q.add_le_add h1 (Q.le_refl (oracle A (fun p q => A q p) i i))
  have eL : Q.eqv (matMul A (fun p q => A q p) i i)
      (Q.add (Q.sub (matMul A (fun p q => A q p) i i) (oracle A (fun p q => A q p) i i))
             (oracle A (fun p q => A q p) i i)) :=
    Q.eqv_symm (Q.sub_add_cancel _ _)
  have h2 := Q.le_trans (Q.le_of_eqv eL) hadd
  have h3 := Q.add_le_add h2 (Q.le_refl (Q.neg (matMul A (fun p q => A q p) i i)))
  have e0 : Q.eqv Q.zero (Q.add (matMul A (fun p q => A q p) i i)
      (Q.neg (matMul A (fun p q => A q p) i i))) := Q.eqv_symm (Q.add_neg_cancel _)
  have eC : Q.eqv (Q.add (Q.add (matMul A (fun p q => A q p) i i) (oracle A (fun p q => A q p) i i))
      (Q.neg (matMul A (fun p q => A q p) i i))) (oracle A (fun p q => A q p) i i) := by
    unfold Q.eqv Q.add Q.neg; simp only; grind
  exact Q.le_trans (Q.le_of_eqv e0) (Q.le_trans h3 (Q.le_of_eqv eC))

/-- **Theorem A1d (Full Ball-Input & Downstream Bilinear-Form Transfer):**
    When the factors themselves are enclosed in input ball matrices `BA ∋ A_true` and `BB ∋ B_true`,
    evaluating ANY black-box `oracle` on midpoints `(A_mid, B_mid)` with residual certificate `R_res`
    produces a certified enclosure of `matMul A_true B_true` AND transfers directly to any downstream
    bilinear form `x^T (A_true * B_true) y`. -/
def totalMatMulRad {m k n : Nat} (BA : BallMatQ m k) (BB : BallMatQ k n) (R_res : MatQ m n) : MatQ m n :=
  fun i j =>
    Q.add (R_res i j)
      (Q.sumFin fun p =>
        Q.add (Q.add (Q.mul (BA i p).rad (Q.abs (BB p j).mid))
                     (Q.mul (Q.abs (BA i p).mid) (BB p j).rad))
              (Q.mul (BA i p).rad (BB p j).rad))

def bilinearForm {m n : Nat} (x : Fin m → Q) (M : MatQ m n) (y : Fin n → Q) : Q :=
  Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.mul (x i) (M i j)) (y j)

theorem cublas_p4_ball_input_and_bilinear_transfer {m k n : Nat}
    (oracle : MatQ m k → MatQ k n → MatQ m n)
    (BA : BallMatQ m k) (BB : BallMatQ k n)
    (A_true : MatQ m k) (B_true : MatQ k n)
    (R_res : MatQ m n)
    (hA : EnclosesMatQ BA A_true) (hB : EnclosesMatQ BB B_true)
    (hR_nonneg : ∀ i j, Q.le Q.zero (R_res i j))
    (hR_cert : ∀ i j, Q.le (Q.abs (Q.sub (matMul (fun a p => (BA a p).mid) (fun p b => (BB p b).mid) i j)
                                        (oracle (fun a p => (BA a p).mid) (fun p b => (BB p b).mid) i j)))
                          (R_res i j)) :
    let A_mid : MatQ m k := fun i p => (BA i p).mid
    let B_mid : MatQ k n := fun p j => (BB p j).mid
    let C_hat := oracle A_mid B_mid
    let R_tot := totalMatMulRad BA BB R_res
    EnclosesMatQ (mkBallMat C_hat R_tot) (matMul A_true B_true) ∧
    (∀ (x : Fin m → Q) (y : Fin n → Q),
      Q.le (Q.abs (Q.sub (bilinearForm x (matMul A_true B_true) y) (bilinearForm x C_hat y)))
           (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.mul (Q.abs (x i)) (R_tot i j)) (Q.abs (y j)))) := by
  intro A_mid B_mid C_hat R_tot
  have hEnc : EnclosesMatQ (mkBallMat C_hat R_tot) (matMul A_true B_true) := by
    intro i j
    have hsum_nonneg : Q.le Q.zero (Q.sumFin fun p =>
        Q.add (Q.add (Q.mul (BA i p).rad (Q.abs (BB p j).mid))
                     (Q.mul (Q.abs (BA i p).mid) (BB p j).rad))
              (Q.mul (BA i p).rad (BB p j).rad)) := by
      apply Q.sumFin_nonneg; intro p
      have h1 := Q.mul_nonneg (hA i p).1 (Q.abs_nonneg (BB p j).mid)
      have h2 := Q.mul_nonneg (Q.abs_nonneg (BA i p).mid) (hB p j).1
      have h3 := Q.mul_nonneg (hA i p).1 (hB p j).1
      have h12 := Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero))) (Q.add_le_add h1 h2)
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero))) (Q.add_le_add h12 h3)
    refine ⟨Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero))) (Q.add_le_add (hR_nonneg i j) hsum_nonneg), ?_⟩
    have hmid_eq : Q.eqv (RealBallQ.mid (mkBallMat C_hat R_tot i j)) (C_hat i j) := Q.add_zero _
    have htri := Q.le_trans (Q.le_of_eqv (Q.abs_congr (Q.sub_congr (Q.eqv_refl _) hmid_eq)))
      (Q.abs_sub_le (matMul A_true B_true i j) (matMul A_mid B_mid i j) (C_hat i j))
    have hdiff : Q.le (Q.abs (Q.sub (matMul A_true B_true i j) (matMul A_mid B_mid i j)))
        (Q.sumFin fun p =>
          Q.add (Q.add (Q.mul (BA i p).rad (Q.abs (BB p j).mid))
                       (Q.mul (Q.abs (BA i p).mid) (BB p j).rad))
                (Q.mul (BA i p).rad (BB p j).rad)) := by
      have hsub := Q.sumFin_sub (fun p => Q.mul (A_true i p) (B_true p j))
                                (fun p => Q.mul (A_mid i p) (B_mid p j))
      refine Q.le_trans (Q.le_of_eqv (Q.abs_congr (Q.eqv_symm hsub))) ?_
      refine Q.le_trans (Q.abs_sumFin_le _) ?_
      apply Q.sumFin_le; intro p
      exact Q.mul_perturb_bound (hA i p).2 (hB p j).2
    have hcomm := Q.le_of_eqv (Q.add_comm
      (Q.sumFin fun p =>
        Q.add (Q.add (Q.mul (BA i p).rad (Q.abs (BB p j).mid))
                     (Q.mul (Q.abs (BA i p).mid) (BB p j).rad))
              (Q.mul (BA i p).rad (BB p j).rad))
      (R_res i j))
    exact Q.le_trans htri (Q.le_trans (Q.add_le_add hdiff (hR_cert i j)) hcomm)
  refine ⟨hEnc, fun x y => ?_⟩
  have hsub1 : Q.eqv (Q.sub (bilinearForm x (matMul A_true B_true) y) (bilinearForm x C_hat y))
      (Q.sumFin fun i => Q.sumFin fun j =>
        Q.mul (Q.mul (x i) (Q.sub (matMul A_true B_true i j) (C_hat i j))) (y j)) := by
    unfold bilinearForm
    refine Q.eqv_trans (Q.eqv_symm (Q.sumFin_sub _ _)) ?_
    apply Q.sumFin_congr; intro i
    refine Q.eqv_trans (Q.eqv_symm (Q.sumFin_sub _ _)) ?_
    apply Q.sumFin_congr; intro j
    simp only [Q.eqv, Q.mul, Q.sub, Q.add, Q.neg]; grind
  refine Q.le_trans (Q.le_of_eqv (Q.abs_congr hsub1)) ?_
  refine Q.le_trans (Q.abs_sumFin_le _) ?_
  apply Q.sumFin_le; intro i
  refine Q.le_trans (Q.abs_sumFin_le _) ?_
  apply Q.sumFin_le; intro j
  have habs_m : Q.eqv (Q.abs (Q.mul (Q.mul (x i) (Q.sub (matMul A_true B_true i j) (C_hat i j))) (y j)))
      (Q.mul (Q.mul (Q.abs (x i)) (Q.abs (Q.sub (matMul A_true B_true i j) (C_hat i j)))) (Q.abs (y j))) :=
    Q.eqv_trans (Q.abs_mul _ _) (Q.mul_congr (Q.abs_mul _ _) (Q.eqv_refl _))
  have hrij : Q.le (Q.abs (Q.sub (matMul A_true B_true i j) (C_hat i j))) (R_tot i j) := by
    have hmid_eq : Q.eqv (RealBallQ.mid (mkBallMat C_hat R_tot i j)) (C_hat i j) := Q.add_zero _
    exact Q.le_trans (Q.le_of_eqv (Q.abs_congr (Q.sub_congr (Q.eqv_refl _) (Q.eqv_symm hmid_eq)))) (hEnc i j).2
  exact Q.le_trans (Q.le_of_eqv habs_m)
    (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg _)
      (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hrij))

/-- **Theorem A2a (Ozaki / Split-Mantissa Exact Integer Accumulation Closure):**
    If `A` and `B` are represented as finite sums of integer-valued mantissa slices scaled by
    exact dyadic/rational powers `scaleA s, scaleB t`, and each slice product `P_int s t` is
    computed in exact integer arithmetic (e.g. Triton int8→int32 + CRT), the reconstructed matrix
    equals `matMul A B` **EXACTLY** (`residual = 0`), eliminating `P4` completely. -/
def ozakiReconstruct {m k n SA SB : Nat}
    (As : Fin SA → Fin m → Fin k → Int) (scaleA : Fin SA → Q)
    (Bs : Fin SB → Fin k → Fin n → Int) (scaleB : Fin SB → Q) : MatQ m n :=
  fun i j =>
    Q.sumFin fun s : Fin SA =>
      Q.sumFin fun t : Fin SB =>
        Q.mul (Q.ofInt (Q.sumFinInt fun p : Fin k => As s i p * Bs t p j))
              (Q.mul (scaleA s) (scaleB t))

theorem ozaki_split_mantissa_exact_closure {m k n SA SB : Nat}
    (A : MatQ m k) (B : MatQ k n)
    (As : Fin SA → Fin m → Fin k → Int) (scaleA : Fin SA → Q)
    (Bs : Fin SB → Fin k → Fin n → Int) (scaleB : Fin SB → Q)
    (hA : ∀ i p, Q.eqv (A i p) (Q.sumFin fun s : Fin SA => Q.mul (Q.ofInt (As s i p)) (scaleA s)))
    (hB : ∀ p j, Q.eqv (B p j) (Q.sumFin fun t : Fin SB => Q.mul (Q.ofInt (Bs t p j)) (scaleB t))) :
    ∀ i j, Q.eqv (ozakiReconstruct As scaleA Bs scaleB i j) (matMul A B i j) := by
  intro i j
  -- Rewrite matMul A B i j by expanding A i p and B p j
  have h1 : Q.eqv (matMul A B i j)
      (Q.sumFin fun p : Fin k =>
        Q.sumFin fun s : Fin SA =>
          Q.sumFin fun t : Fin SB =>
            Q.mul (Q.ofInt (As s i p * Bs t p j)) (Q.mul (scaleA s) (scaleB t))) := by
    unfold matMul
    apply Q.sumFin_congr; intro p
    have hab := Q.mul_congr (hA i p) (hB p j)
    refine Q.eqv_trans hab ?_
    refine Q.eqv_trans (Q.eqv_symm (Q.sumFin_mul_right _ _)) ?_
    apply Q.sumFin_congr; intro s
    refine Q.eqv_trans (Q.eqv_symm (Q.sumFin_mul_left _ _)) ?_
    apply Q.sumFin_congr; intro t
    have hmul : Q.eqv (Q.mul (Q.mul (Q.ofInt (As s i p)) (scaleA s))
                             (Q.mul (Q.ofInt (Bs t p j)) (scaleB t)))
                      (Q.mul (Q.mul (Q.ofInt (As s i p)) (Q.ofInt (Bs t p j)))
                             (Q.mul (scaleA s) (scaleB t))) := by
      unfold Q.eqv Q.mul; simp only; grind
    exact Q.eqv_trans hmul (Q.mul_congr (Q.ofInt_mul _ _) (Q.eqv_refl _))
  -- Swap sums: (p, s, t) -> (s, p, t) -> (s, t, p)
  have hswap1 := Q.sumFin_swap (fun p s =>
    Q.sumFin fun t : Fin SB => Q.mul (Q.ofInt (As s i p * Bs t p j)) (Q.mul (scaleA s) (scaleB t)))
  have h2 : Q.eqv (matMul A B i j)
      (Q.sumFin fun s : Fin SA =>
        Q.sumFin fun t : Fin SB =>
          Q.sumFin fun p : Fin k =>
            Q.mul (Q.ofInt (As s i p * Bs t p j)) (Q.mul (scaleA s) (scaleB t))) := by
    refine Q.eqv_trans (Q.eqv_trans h1 hswap1) ?_
    apply Q.sumFin_congr; intro s
    exact Q.sumFin_swap (fun p t => Q.mul (Q.ofInt (As s i p * Bs t p j)) (Q.mul (scaleA s) (scaleB t)))
  -- Collapse inner p-sum into exact integer sum `sumFinInt`
  refine Q.eqv_symm (Q.eqv_trans h2 ?_)
  unfold ozakiReconstruct
  apply Q.sumFin_congr; intro s
  apply Q.sumFin_congr; intro t
  refine Q.eqv_trans (Q.sumFin_mul_right _ _) ?_
  exact Q.mul_congr (Q.sumFin_ofInt fun p => As s i p * Bs t p j) (Q.eqv_refl _)

/-- **Theorem A2b (CRT Exact Centered Integer Reconstruction Soundness - `arith/residue_product.py`):**
    If an exact integer dot product `Z` lies strictly in the balanced range `(-M/2, M/2]` and a
    CRT reconstruction `Z_hat` in `(-M/2, M/2]` is congruent to `Z` modulo `M > 0`, then `Z_hat = Z`. -/
theorem crt_exact_reconstruction {M Z Z_hat : Int} (hM : 0 < M)
    (hZ : -M < 2 * Z ∧ 2 * Z ≤ M)
    (hZhat : -M < 2 * Z_hat ∧ 2 * Z_hat ≤ M)
    (hmod : ∃ q : Int, Z_hat - Z = q * M) :
    Z_hat = Z := by
  obtain ⟨q, hq⟩ := hmod
  have hdiff : -M < Z_hat - Z ∧ Z_hat - Z < M := by omega
  rw [hq] at hdiff
  have hq0 : q = 0 := by
    by_cases hp : 1 ≤ q
    · have := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt hM)
      omega
    · by_cases hn : q ≤ -1
      · have := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hM)
        omega
      · omega
  subst hq0
  omega

/-- **Theorem A2c (Truncated Ozaki/CRT Split + Tail Enclosure):**
    When the factors have mantissa-truncation remainders `|A - A_split| ≤ E_A` and `|B - B_split| ≤ E_B`
    (mirroring `FactorNear.x_rest` in `ProductOfIntegers.lean:68`), the exact integer-slice product
    encloses `matMul A B` with explicit tail radius. -/
theorem ozaki_truncated_tail_enclosure {m k n SA SB : Nat}
    (A : MatQ m k) (B : MatQ k n)
    (As : Fin SA → Fin m → Fin k → Int) (scaleA : Fin SA → Q)
    (Bs : Fin SB → Fin k → Fin n → Int) (scaleB : Fin SB → Q)
    (EA : MatQ m k) (EB : MatQ k n)
    (hEA : ∀ i p, Q.le (Q.abs (Q.sub (A i p)
        (Q.sumFin fun s : Fin SA => Q.mul (Q.ofInt (As s i p)) (scaleA s)))) (EA i p))
    (hEB : ∀ p j, Q.le (Q.abs (Q.sub (B p j)
        (Q.sumFin fun t : Fin SB => Q.mul (Q.ofInt (Bs t p j)) (scaleB t)))) (EB p j)) :
    let A_sp : MatQ m k := fun i p => Q.sumFin fun s : Fin SA => Q.mul (Q.ofInt (As s i p)) (scaleA s)
    let B_sp : MatQ k n := fun p j => Q.sumFin fun t : Fin SB => Q.mul (Q.ofInt (Bs t p j)) (scaleB t)
    let C_oz := ozakiReconstruct As scaleA Bs scaleB
    ∀ i j, Q.le (Q.abs (Q.sub (matMul A B i j) (C_oz i j)))
      (Q.sumFin fun p =>
        Q.add (Q.add (Q.mul (EA i p) (Q.abs (B_sp p j)))
                     (Q.mul (Q.abs (A_sp i p)) (EB p j)))
              (Q.mul (EA i p) (EB p j))) := by
  intro A_sp B_sp C_oz i j
  have hOz : Q.eqv (C_oz i j) (matMul A_sp B_sp i j) :=
    ozaki_split_mantissa_exact_closure A_sp B_sp As scaleA Bs scaleB
      (fun _ _ => Q.eqv_refl _) (fun _ _ => Q.eqv_refl _) i j
  have hsub : Q.eqv (Q.sub (matMul A B i j) (C_oz i j))
      (Q.sumFin fun p => Q.sub (Q.mul (A i p) (B p j)) (Q.mul (A_sp i p) (B_sp p j))) :=
    Q.eqv_trans (Q.sub_congr (Q.eqv_refl _) hOz) (Q.eqv_symm (Q.sumFin_sub _ _))
  refine Q.le_trans (Q.le_of_eqv (Q.abs_congr hsub)) ?_
  refine Q.le_trans (Q.abs_sumFin_le _) ?_
  apply Q.sumFin_le; intro p
  exact Q.mul_perturb_bound (hEA i p) (hEB p j)

/-- **Theorem A3a (Adversarial Strassen Cross-Block Mixing Counterexample Violates `P4`/`CheckedQ`):**
    On `A = [[2^60, 0], [0, 1]]`, `B = [[1, 0], [0, 1]]`, entry `(1,1)` has exact sum `1` and `S = 1`.
    A Strassen-like algorithm leaking `u * 2^60 = 2^7 = 128` from block `(0,0)` into `(1,1)` produces
    `C_hat(1,1) = 129`, violating Buckmaster's `CheckedQ` bound `(2 + 1/20) u * 1 = (41/20) * 2^-53`. -/
theorem strassen_counterexample_violates_P4_checked :
    let x : Fin 2 → Q := fun k => if k.val = 0 then Q.zero else Q.one
    let y : Fin 2 → Q := fun k => if k.val = 0 then Q.zero else Q.one
    let c_strassen : Q := Q.ofInt 129 -- exact = 1, leaked Strassen cross-term = u * 2^60 = 128
    ¬ CheckedQ x y Q.zero c_strassen := by
  intro x y c_strassen hchk
  have herr := hchk.error
  have hlt : Q.lt (Q.add (Q.mul (Q.mul (Q.add (Q.ofNat 2) (Q.mkPos 1 20 (by decide))) Q.u_f64)
                                (Q.sumFin fun k => Q.abs (Q.mul (x k) (y k))))
                         Q.zero)
                  (Q.abs (Q.sub c_strassen (Q.sumFin fun k => Q.mul (x k) (y k)))) := by
    simp only [Q.lt, Q.add, Q.mul, Q.abs, Q.sub, Q.neg, Q.sumFin, Q.ofNat, Q.ofInt, Q.mkPos, Q.u_f64, Q.zero, Q.one, x, y, c_strassen]
    decide
  exact Q.not_le_of_lt hlt herr

/-- **Theorem A3b (Complex 3M Counterexample from `Assumptions.md:106` Violates `CheckedQ`):**
    For `n = 1, a = 1 + 0i, b = 1 + 2^-60 i`, the imaginary part has `2` real products `1*2^-60 + 0*1`,
    so `exact = S = 2^-60`, while 3M computes `RN(1 + 2^-60) - 1 = 0`, violating `CheckedQ`! -/
theorem complex_3m_counterexample_violates_P4_checked :
    let eps : Q := Q.mkPos 1 ((2 : Int) ^ 60) (by decide)
    let x : Fin 2 → Q := fun k => if k.val = 0 then Q.one else Q.zero
    let y : Fin 2 → Q := fun k => if k.val = 0 then eps else Q.one
    ¬ CheckedQ x y Q.zero Q.zero := by
  intro eps x y hchk
  have herr := hchk.error
  have hlt : Q.lt (Q.add (Q.mul (Q.mul (Q.add (Q.ofNat 2) (Q.mkPos 1 20 (by decide))) Q.u_f64)
                                (Q.sumFin fun k => Q.abs (Q.mul (x k) (y k))))
                         Q.zero)
                  (Q.abs (Q.sub Q.zero (Q.sumFin fun k => Q.mul (x k) (y k)))) := by
    simp only [Q.lt, Q.add, Q.mul, Q.abs, Q.sub, Q.neg, Q.sumFin, Q.ofNat, Q.mkPos, Q.u_f64, Q.zero, Q.one, eps, x, y]
    decide
  exact Q.not_le_of_lt hlt herr


/-! ## Section 3 (Pillar B): `N27` 65,536-Row Pass Bound & Inductive Tree Schur-Complement Soundness -/

/-- Exact fixed allocation length of `self.row_exp` in `elimination/factor.py:148`. -/
def ROW_EXP_CAP : Nat := 65536

/-- Clamped pass row size fixing `elimination/numeric.py:98` (`min(pass_rows_raw, 65536)`). -/
def clampedPassRows (raw : Nat) : Nat := Nat.min (Nat.max 1 raw) ROW_EXP_CAP

/-- Pass range `[a, c)` for pass `ps` over `m` rows with chunk size `rows`. -/
def passStart (ps rows : Nat) : Nat := ps * rows
def passEnd (ps rows m : Nat) : Nat := Nat.min ((ps + 1) * rows) m

/-- **Theorem B1a (Unconditional `N27(f)` 65,536-Row Pass-Bound Closure):**
    Clamping `pass_rows_x` to `ROW_EXP_CAP = 65536` guarantees EVERY pass slice `[a, c)` has
    `c - a ≤ 65536`, so EVERY row index `i < c - a` is strictly inside `row_exp[0..65535]`,
    and every row `0 ≤ r < m` is covered by a unique pass `p < (m + rows - 1) / rows`. -/
theorem n27_clamped_pass_in_bounds (raw m ps : Nat) :
    let rows := clampedPassRows raw
    let a := passStart ps rows
    let c := passEnd ps rows m
    1 ≤ rows ∧
    rows ≤ ROW_EXP_CAP ∧
    c - a ≤ ROW_EXP_CAP ∧
    (∀ i : Nat, i < c - a → i < ROW_EXP_CAP) ∧
    (∀ r : Nat, r < m →
      let p := r / rows
      passStart p rows ≤ r ∧ r < passEnd p rows m ∧ p < (m + rows - 1) / rows) := by
  intro rows a c
  have h1 : 1 ≤ rows := by
    simp only [rows, clampedPassRows, ROW_EXP_CAP, Nat.min_def, Nat.max_def]
    split <;> split <;> omega
  have h2 : rows ≤ ROW_EXP_CAP := by
    simp only [rows, clampedPassRows, ROW_EXP_CAP, Nat.min_def, Nat.max_def]
    split <;> split <;> omega
  have h3 : c - a ≤ ROW_EXP_CAP := by
    simp only [c, a, passStart, passEnd, Nat.min_def]
    have hstep : (ps + 1) * rows - ps * rows = rows := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    split <;> omega
  refine ⟨h1, h2, h3, fun i hi => by omega, fun r hr => ?_⟩
  dsimp only [passStart, passEnd]
  have hpos : 0 < rows := by omega
  have hdiv : r / rows * rows ≤ r := Nat.div_mul_le_self r rows
  have hlt : r < (r / rows + 1) * rows := by
    have hmod := Nat.mod_lt r hpos
    have hdm := Nat.div_add_mod r rows
    rw [Nat.add_mul, Nat.one_mul]
    have : rows * (r / rows) = r / rows * rows := Nat.mul_comm _ _
    omega
  have hp_lt : r / rows < (m + rows - 1) / rows := by
    have hsub : r + 1 ≤ m := by omega
    have hle : r / rows * rows + rows ≤ m + rows - 1 := by omega
    have h1' : (r / rows + 1) * rows ≤ m + rows - 1 := by
      rw [Nat.add_mul, Nat.one_mul]; exact hle
    have h2' : r / rows + 1 ≤ (m + rows - 1) / rows :=
      (Nat.le_div_iff_mul_le hpos).2 h1'
    omega
  exact ⟨hdiv, Nat.lt_min.2 ⟨hlt, hr⟩, hp_lt⟩

/-- **Theorem B1b (H200 Unclamped `N27(f)` Overflow Witness):**
    Without the 65,536 clamp at `elimination/numeric.py:98`, on an H200 with `spare = 140e9` bytes,
    real `channels = 25`, `width = 8192`, `pass_rows_x = ⌊0.15 * spare / (25 * 8192)⌋ = 102539 > 65536`! -/
theorem n27_unclamped_h200_overflow_witness :
    let spare : Nat := 140000000000
    let channels : Nat := 25
    let width : Nat := 8192
    let pass_rows_unclamped : Nat := (15 * spare) / (100 * channels * width)
    pass_rows_unclamped = 102539 ∧ ROW_EXP_CAP < pass_rows_unclamped := by
  decide

/-- **Theorem B1c (Buckmaster `LIMITS.md` / `numeric.md:33-36` Unclamped Sufficient Data Bounds):**
    Formally verifies the exact integer sufficiency criteria from `Audit/elimination/numeric.md:33-36`:
    if `m ≤ 65536` OR (`k ≥ 5723` and `mem_rows_x ≤ 12e9`, real) OR (`k ≥ 2862` and `mem_rows_x ≤ 12e9`, complex),
    then `min (mem_rows_x / (32 * (cx + 1) * k)) m ≤ 65536`. -/
theorem n27_sufficient_unclamped_conditions (m k mem_rows_x : Nat) (cx : Bool)
    (h : m ≤ ROW_EXP_CAP ∨
         (cx = false ∧ 5723 ≤ k ∧ mem_rows_x ≤ 12000000000) ∨
         (cx = true ∧ 2862 ≤ k ∧ mem_rows_x ≤ 12000000000)) :
    Nat.min (mem_rows_x / (32 * ((if cx then 1 else 0) + 1) * k)) m ≤ ROW_EXP_CAP := by
  rcases h with hm | ⟨hcx, hk, hmem⟩ | ⟨hcx, hk, hmem⟩
  · exact Nat.le_trans (Nat.min_le_right _ _) hm
  · subst hcx
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Nat.le_trans (Nat.min_le_left _ _) ?_
    have hden : 32 * (0 + 1) * k ≥ 32 * 5723 := by omega
    have hdiv : mem_rows_x / (32 * (0 + 1) * k) ≤ 12000000000 / (32 * 5723) := by
      have hpos : 0 < 32 * 5723 := by decide
      calc mem_rows_x / (32 * (0 + 1) * k)
          ≤ 12000000000 / (32 * (0 + 1) * k) := Nat.div_le_div_right hmem
        _ ≤ 12000000000 / (32 * 5723) := Nat.div_le_div_left hden hpos
    have hnum : 12000000000 / (32 * 5723) ≤ ROW_EXP_CAP := by decide
    omega
  · subst hcx
    simp only [↓reduceIte]
    refine Nat.le_trans (Nat.min_le_left _ _) ?_
    have hden : 32 * (1 + 1) * k ≥ 64 * 2862 := by omega
    have hdiv : mem_rows_x / (32 * (1 + 1) * k) ≤ 12000000000 / (64 * 2862) := by
      have hpos : 0 < 64 * 2862 := by decide
      calc mem_rows_x / (32 * (1 + 1) * k)
          ≤ 12000000000 / (32 * (1 + 1) * k) := Nat.div_le_div_right hmem
        _ ≤ 12000000000 / (64 * 2862) := Nat.div_le_div_left hden hpos
    have hnum : 12000000000 / (64 * 2862) ≤ ROW_EXP_CAP := by decide
    omega

/-- **Theorem B2a (Exact Algebraic Schur-Complement Completing-the-Square Identity):**
    For any nonzero pivot `p`, off-diagonal column `b : Fin r → Q`, trailing matrix `D : MatQ r r`,
    and vector `(x0, y)`, the partitioned quadratic form decomposes EXACTLY as
    `p * (x0 + p⁻¹ * (b^T y))^2 + y^T (D - p⁻¹ * b b^T) y`. -/
def quadForm {n : Nat} (M : MatQ n n) (x : Fin n → Q) : Q :=
  bilinearForm x M x

def dotQ {n : Nat} (u v : Fin n → Q) : Q :=
  Q.sumFin fun i => Q.mul (u i) (v i)

def schurMat {r : Nat} (p : Q) (hp : p.num ≠ 0) (b : Fin r → Q) (D : MatQ r r) : MatQ r r :=
  fun i j => Q.sub (D i j) (Q.mul (Q.mul (b i) (b j)) (Q.inv p hp))

theorem schur_completing_square_exact {r : Nat} (p : Q) (hp : p.num ≠ 0)
    (b : Fin r → Q) (D : MatQ r r) (x0 : Q) (y : Fin r → Q) :
    let byDot := dotQ b y
    let lhs := Q.add (Q.add (Q.mul p (Q.sq x0)) (Q.mul (Q.mul (Q.ofInt 2) x0) byDot)) (quadForm D y)
    let rhs := Q.add (Q.mul p (Q.sq (Q.add x0 (Q.mul (Q.inv p hp) byDot))))
                     (quadForm (schurMat p hp b D) y)
    Q.eqv lhs rhs := by
  intro byDot lhs rhs
  -- First show quadForm (b_i b_j p⁻¹) y ≈ p⁻¹ * byDot^2
  have hrank1 : Q.eqv (quadForm (fun i j => Q.mul (Q.mul (b i) (b j)) (Q.inv p hp)) y)
                      (Q.mul (Q.inv p hp) (Q.sq byDot)) := by
    simp only [quadForm, bilinearForm, Q.sq, byDot, dotQ]
    have hstep1 : Q.eqv
        (Q.sumFin fun i => Q.sumFin fun j =>
          Q.mul (Q.mul (y i) (Q.mul (Q.mul (b i) (b j)) (Q.inv p hp))) (y j))
        (Q.sumFin fun i =>
          Q.mul (Q.mul (Q.inv p hp) (Q.mul (b i) (y i)))
                (Q.sumFin fun j => Q.mul (b j) (y j))) := by
      apply Q.sumFin_congr; intro i
      refine Q.eqv_trans ?_ (Q.sumFin_mul_left _ _)
      apply Q.sumFin_congr; intro j
      simp only [Q.eqv, Q.mul]; grind
    refine Q.eqv_trans hstep1 ?_
    refine Q.eqv_trans (Q.sumFin_mul_right _ _) ?_
    refine Q.eqv_trans (Q.mul_congr (Q.sumFin_mul_left _ _) (Q.eqv_refl _)) ?_
    exact Q.mul_assoc _ _ _
  -- Next show quadForm (D - rank1) y ≈ quadForm D y - quadForm rank1 y
  have hschur_split : Q.eqv (quadForm (schurMat p hp b D) y)
      (Q.sub (quadForm D y) (Q.mul (Q.inv p hp) (Q.sq byDot))) := by
    have hs : Q.eqv (quadForm (schurMat p hp b D) y)
        (Q.sub (quadForm D y) (quadForm (fun i j => Q.mul (Q.mul (b i) (b j)) (Q.inv p hp)) y)) := by
      simp only [quadForm, bilinearForm, schurMat]
      refine Q.eqv_trans ?_ (Q.sumFin_sub _ _)
      apply Q.sumFin_congr; intro i
      refine Q.eqv_trans ?_ (Q.sumFin_sub _ _)
      apply Q.sumFin_congr; intro j
      simp only [Q.eqv, Q.mul, Q.sub, Q.add, Q.neg]; grind
    exact Q.eqv_trans hs (Q.sub_congr (Q.eqv_refl _) hrank1)
  -- Finally expand p * (x0 + p⁻¹ * byDot)^2 - p⁻¹ * byDot^2 = p*x0^2 + 2*x0*byDot
  have hpinv := Q.mul_inv_cancel p hp
  have hcomb : Q.eqv
      (Q.add (Q.mul p (Q.sq (Q.add x0 (Q.mul (Q.inv p hp) byDot))))
             (Q.sub (quadForm D y) (Q.mul (Q.inv p hp) (Q.sq byDot))))
      lhs := by
    simp only [lhs, Q.eqv, Q.add, Q.sub, Q.neg, Q.mul, Q.sq, Q.ofInt, Q.one] at hpinv ⊢
    grind
  exact Q.eqv_symm (Q.eqv_trans (Q.add_congr (Q.eqv_refl _) hschur_split) hcomb)

/-- **Theorem B2b (Buckmaster `Audit/elimination/factor.md:35-42` Lemma 3 - Row-Sum Perturbation Bound):**
    For any symmetric error matrix `E` with row sums `∑_j |E i j| ≤ loss i`,
    `|x^T E x| ≤ ∑_i loss i * x_i^2`. -/
theorem buckmaster_lemma3_rowsum_perturbation {n : Nat}
    (E : MatQ n n) (loss : Fin n → Q)
    (hsym : ∀ i j, Q.eqv (E i j) (E j i))
    (hrow : ∀ i, Q.le (Q.sumFin fun j => Q.abs (E i j)) (loss i))
    (x : Fin n → Q) :
    Q.le (Q.abs (quadForm E x)) (Q.sumFin fun i => Q.mul (loss i) (Q.sq (x i))) := by
  -- 2 * |x^T E x| ≤ 2 * ∑_i ∑_j |E i j| * |x_i x_j| ≤ ∑_i ∑_j |E i j| * (x_i^2 + x_j^2) = 2 * ∑_i (∑_j |E i j|) x_i^2
  have h1 : Q.le (Q.abs (quadForm E x))
      (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.abs (Q.mul (x i) (x j)))) := by
    unfold quadForm bilinearForm
    refine Q.le_trans (Q.abs_sumFin_le _) ?_
    apply Q.sumFin_le; intro i
    refine Q.le_trans (Q.abs_sumFin_le _) ?_
    apply Q.sumFin_le; intro j
    have heq : Q.eqv (Q.abs (Q.mul (Q.mul (x i) (E i j)) (x j)))
                     (Q.mul (Q.abs (E i j)) (Q.abs (Q.mul (x i) (x j)))) := by
      have hreorder : Q.eqv (Q.mul (Q.mul (x i) (E i j)) (x j)) (Q.mul (E i j) (Q.mul (x i) (x j))) := by
        unfold Q.eqv Q.mul; simp only; grind
      exact Q.eqv_trans (Q.abs_congr hreorder) (Q.abs_mul _ _)
    exact Q.le_of_eqv heq
  have h2 : Q.le (Q.mul (Q.ofInt 2) (Q.abs (quadForm E x)))
      (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.add (Q.sq (x i)) (Q.sq (x j)))) := by
    have hmul := Q.mul_le_mul_of_nonneg_left (c := Q.ofInt 2) (by simp only [Q.le, Q.zero, Q.ofInt]; decide) h1
    refine Q.le_trans hmul ?_
    have hdist : Q.eqv
        (Q.mul (Q.ofInt 2) (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.abs (Q.mul (x i) (x j)))))
        (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.mul (Q.ofInt 2) (Q.abs (Q.mul (x i) (x j))))) := by
      refine Q.eqv_trans (Q.eqv_symm (Q.sumFin_mul_left _ _)) ?_
      apply Q.sumFin_congr; intro i
      refine Q.eqv_trans (Q.eqv_symm (Q.sumFin_mul_left _ _)) ?_
      apply Q.sumFin_congr; intro j
      unfold Q.eqv Q.mul; simp only; grind
    refine Q.le_trans (Q.le_of_eqv hdist) ?_
    apply Q.sumFin_le; intro i
    apply Q.sumFin_le; intro j
    exact Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (Q.two_mul_abs_mul_le_sq_add_sq (x i) (x j))
  have h3 : Q.eqv
      (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.add (Q.sq (x i)) (Q.sq (x j))))
      (Q.mul (Q.ofInt 2) (Q.sumFin fun i => Q.mul (Q.sumFin fun j => Q.abs (E i j)) (Q.sq (x i)))) := by
    have hsplit : Q.eqv
        (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.add (Q.sq (x i)) (Q.sq (x j))))
        (Q.add (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.sq (x i)))
               (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.sq (x j)))) := by
      refine Q.eqv_trans ?_ (Q.sumFin_add _ _)
      apply Q.sumFin_congr; intro i
      refine Q.eqv_trans ?_ (Q.sumFin_add _ _)
      apply Q.sumFin_congr; intro j
      exact Q.left_distrib _ _ _
    have hsecond : Q.eqv
        (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.sq (x j)))
        (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.sq (x i))) := by
      refine Q.eqv_trans (Q.sumFin_swap _) ?_
      apply Q.sumFin_congr; intro j
      apply Q.sumFin_congr; intro i
      exact Q.mul_congr (Q.abs_congr (hsym i j)) (Q.eqv_refl _)
    have hdouble : Q.eqv
        (Q.add (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.sq (x i)))
               (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.sq (x i))))
        (Q.mul (Q.ofInt 2) (Q.sumFin fun i => Q.mul (Q.sumFin fun j => Q.abs (E i j)) (Q.sq (x i)))) := by
      have hfactor : Q.eqv
          (Q.sumFin fun i => Q.sumFin fun j => Q.mul (Q.abs (E i j)) (Q.sq (x i)))
          (Q.sumFin fun i => Q.mul (Q.sumFin fun j => Q.abs (E i j)) (Q.sq (x i))) := by
        apply Q.sumFin_congr; intro i; exact Q.sumFin_mul_right _ _
      have haa : ∀ z : Q, Q.eqv (Q.add z z) (Q.mul (Q.ofInt 2) z) := by
        intro z; unfold Q.eqv Q.add Q.mul Q.ofInt; simp only; grind
      exact Q.eqv_trans (Q.add_congr hfactor hfactor) (haa _)
    exact Q.eqv_trans hsplit (Q.eqv_trans (Q.add_congr (Q.eqv_refl _) hsecond) hdouble)
  have h4 : Q.le (Q.mul (Q.ofInt 2) (Q.abs (quadForm E x)))
                 (Q.mul (Q.ofInt 2) (Q.sumFin fun i => Q.mul (loss i) (Q.sq (x i)))) := by
    refine Q.le_trans h2 (Q.le_trans (Q.le_of_eqv h3) ?_)
    apply Q.mul_le_mul_of_nonneg_left (by unfold Q.le Q.zero Q.ofInt; decide)
    apply Q.sumFin_le; intro i
    exact Q.mul_le_mul_of_nonneg_right (Q.sq_nonneg (x i)) (hrow i)
  -- Cancel factor of 2 > 0
  have h2pos : Q.lt Q.zero (Q.ofInt 2) := by unfold Q.lt Q.zero Q.ofInt; decide
  have h2ne : (Q.ofInt 2).num ≠ 0 := by unfold Q.ofInt; decide
  have hinv := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (Q.inv_pos h2pos)) h4
  have cancel : ∀ z : Q, Q.eqv (Q.mul (Q.inv (Q.ofInt 2) h2ne) (Q.mul (Q.ofInt 2) z)) z := by
    intro z
    exact Q.eqv_trans (Q.eqv_symm (Q.mul_assoc _ _ _))
      (Q.eqv_trans (Q.mul_congr (Q.inv_mul_cancel _ h2ne) (Q.eqv_refl z)) (Q.one_mul z))
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (cancel _))) (Q.le_trans hinv (Q.le_of_eqv (cancel _)))

/-- **Theorem B2c (Pivot-Guarded Schur-Complement Ball Enclosure & Sylvester Sign Preservation):**
    Given pivot ball `P_ball ∋ p`, off-diagonal vector balls `b_ball ∋ b`, and trailing block
    balls `D_ball ∋ D`, under the **Pivot-Invertibility Margin Guard** `0 < |P_ball.mid| - P_ball.rad`:
    1. `p ≠ 0` and `|p| ≥ m_p := |P_ball.mid| - P_ball.rad > 0`;
    2. Exact sign preservation (`sign(p) = sign(P_ball.mid)`);
    3. Every entry `S_ij = D_ij - b_i b_j / p` is enclosed in the explicit inflated Schur ball! -/
theorem n27_schur_ball_enclosure_and_sign {r : Nat}
    (P_ball : RealBallQ) (b_ball : Fin r → RealBallQ) (D_ball : BallMatQ r r)
    (p : Q) (b : Fin r → Q) (D : MatQ r r)
    (hP : P_ball.Encloses p)
    (hb : ∀ i, (b_ball i).Encloses (b i))
    (hD : EnclosesMatQ D_ball D)
    (hguard : Q.lt Q.zero (Q.sub (Q.abs P_ball.mid) P_ball.rad)) :
    let p0 := P_ball.mid
    let m_p := Q.sub (Q.abs p0) P_ball.rad
    have hsound := Q.pivot_margin_guard_sound hP.2 hguard
    have hp_ne : p.num ≠ 0 := hsound.1
    have hp0_ne : p0.num ≠ 0 := hsound.2.1
    have hm_ne : m_p.num ≠ 0 := by
      have hm_pos : 0 < m_p.num := (Q.zero_lt_iff m_p).1 hguard
      omega
    have hap0_ne : (Q.abs p0).num ≠ 0 := Q.abs_num_ne_zero hp0_ne
    have hden_ne : (Q.mul (Q.abs p0) m_p).num ≠ 0 := by
      unfold Q.mul; simp only; exact Int.mul_ne_zero hap0_ne hm_ne
    let S_mid : MatQ r r := schurMat p0 hp0_ne (fun i => (b_ball i).mid) (fun i j => (D_ball i j).mid)
    let R_S : MatQ r r := fun i j =>
      let rb_prod := Q.add (Q.add (Q.mul (b_ball i).rad (Q.abs (b_ball j).mid))
                                  (Q.mul (Q.abs (b_ball i).mid) (b_ball j).rad))
                           (Q.mul (b_ball i).rad (b_ball j).rad)
      let r_inv := Q.div P_ball.rad (Q.mul (Q.abs p0) m_p) hden_ne
      Q.add (D_ball i j).rad
        (Q.add (Q.add (Q.mul rb_prod (Q.abs (Q.inv p0 hp0_ne)))
                      (Q.mul (Q.abs (Q.mul (b_ball i).mid (b_ball j).mid)) r_inv))
               (Q.mul rb_prod r_inv))
    ((Q.lt Q.zero p0 → Q.lt Q.zero p) ∧ (Q.lt p0 Q.zero → Q.lt p Q.zero)) ∧
    EnclosesMatQ (mkBallMat S_mid R_S) (schurMat p hp_ne b D) := by
  intro p0 m_p hsound hp_ne hp0_ne hm_ne hap0_ne hden_ne S_mid R_S
  refine ⟨hsound.2.2.2, fun i j => ?_⟩
  have hinv_err := Q.inv_perturb_bound hP.2 hguard hp_ne hp0_ne
  have hprod_err := Q.mul_perturb_bound (hb i).2 (hb j).2
  have hterm_err := Q.mul_perturb_bound hprod_err hinv_err
  have hrb_nn : Q.le Q.zero (Q.add (Q.add (Q.mul (b_ball i).rad (Q.abs (b_ball j).mid))
                                          (Q.mul (Q.abs (b_ball i).mid) (b_ball j).rad))
                                   (Q.mul (b_ball i).rad (b_ball j).rad)) :=
    Q.le_trans (Q.abs_nonneg _) hprod_err
  have hrinv_nn : Q.le Q.zero (Q.div P_ball.rad (Q.mul (Q.abs p0) m_p) hden_ne) :=
    Q.le_trans (Q.abs_nonneg _) hinv_err
  have hR_nn : Q.le Q.zero (R_S i j) := by
    dsimp only [R_S]
    have ht_nn : Q.le Q.zero (Q.add (Q.add (Q.mul _ (Q.abs (Q.inv p0 hp0_ne)))
                                           (Q.mul (Q.abs (Q.mul (b_ball i).mid (b_ball j).mid)) _))
                                    (Q.mul _ _)) :=
      Q.le_trans (Q.abs_nonneg _) hterm_err
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero))) (Q.add_le_add (hD i j).1 ht_nn)
  refine ⟨hR_nn, ?_⟩
  have hmid_eq : Q.eqv (RealBallQ.mid (mkBallMat S_mid R_S i j)) (S_mid i j) := Q.add_zero _
  have hdiff_eq : Q.eqv (Q.sub (schurMat p hp_ne b D i j) (RealBallQ.mid (mkBallMat S_mid R_S i j)))
      (Q.sub (Q.sub (D i j) (D_ball i j).mid)
             (Q.sub (Q.mul (Q.mul (b i) (b j)) (Q.inv p hp_ne))
                    (Q.mul (Q.mul (b_ball i).mid (b_ball j).mid) (Q.inv p0 hp0_ne)))) := by
    refine Q.eqv_trans (Q.sub_congr (Q.eqv_refl _) hmid_eq) ?_
    simp only [schurMat, S_mid, Q.eqv, Q.sub, Q.add, Q.neg]; grind
  have habs_sub : ∀ u v : Q, Q.le (Q.abs (Q.sub u v)) (Q.add (Q.abs u) (Q.abs v)) := by
    intro u v
    exact Q.le_trans (Q.abs_add_le u (Q.neg v)) (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (Q.abs_neg v)))
  exact Q.le_trans (Q.le_of_eqv (Q.abs_congr hdiff_eq))
    (Q.le_trans (habs_sub _ _) (Q.add_le_add (hD i j).2 hterm_err))

/-- One eliminated front in an inductive tree-Schur elimination sequence
    (matching `Audit/elimination/numeric.md` Inequality (E) & `elimination/factor.md`). -/
structure ElimFrontStep where
  tau : Q          -- front diagonal shift `τ_f`
  loss : Q         -- pivot row-sum residual loss `λ_f`
  piv_sq : Q       -- `|y_p|^2 ≥ 0` on pivot block
  neg_sq : Q       -- `∑ |c_j(x)|^2 ≥ 0` for `n_f` negative directions
  n_neg : Nat      -- count `n_f` of negative pivots in this front
  F_in : Q         -- incoming quadratic form value at this front
  S_out : Q        -- outgoing Schur complement value passed to parent front

/-- Local soundness contract of one front step:
    1. Pivot-margin guard `λ_f < τ_f`,
    2. `piv_sq ≥ 0` and `neg_sq ≥ 0`,
    3. Front inequality `F_in + neg_sq ≥ (τ_f - λ_f) * piv_sq + S_out`. -/
def ElimFrontStep.Valid (st : ElimFrontStep) : Prop :=
  Q.lt st.loss st.tau ∧
  Q.le Q.zero st.piv_sq ∧
  Q.le Q.zero st.neg_sq ∧
  Q.le (Q.add (Q.mul (Q.sub st.tau st.loss) st.piv_sq) st.S_out) (Q.add st.F_in st.neg_sq)

/-- Sum of `Nat` over `Fin m`. -/
def sumFinNat : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFinNat (fun i : Fin m => f i.castSucc) + f (Fin.last m)

/-- **Theorem B2d (`m`-Front Inductive Tree Elimination Telescoping - Inequality (E) of `numeric.md:72`):**
    For an arbitrary chain/tree of `m` fronts (connecting leaves `leaf_f` and child complements via
    `F_in(f) = leaf(f) + S_out(f-1)`), the theorem proves by exact induction on `m` that:
    1. Every pivot retains strictly positive coercive weight `g_f = τ_f - λ_f > 0`;
    2. Total negative count `N_neg = ∑_{f < m} n_f` matches the exact sum of negative-square terms;
    3. Global Inequality (E) telescopes cleanly:
       `S_init + ∑_{f < m} leaf_f + ∑_{f < m} neg_sq_f ≥ ∑_{f < m} (τ_f - λ_f) * piv_sq_f + S_root`. -/
theorem n27_tree_elimination_inductive_soundness :
    ∀ (m : Nat) (steps : Fin m → ElimFrontStep) (leaf : Fin m → Q) (S_init S_root : Q),
      (∀ f, (steps f).Valid) →
      (∀ f : Fin m, Q.eqv (steps f).F_in
        (Q.add (leaf f) (if _h : f.val = 0 then S_init else (steps ⟨f.val - 1, by omega⟩).S_out))) →
      (if _h : m = 0 then Q.eqv S_root S_init else Q.eqv S_root (steps ⟨m - 1, by omega⟩).S_out) →
      (∀ f : Fin m, Q.lt Q.zero (Q.sub (steps f).tau (steps f).loss)) ∧
      Q.le (Q.add (Q.sumFin fun f => Q.mul (Q.sub (steps f).tau (steps f).loss) (steps f).piv_sq) S_root)
           (Q.add (Q.add S_init (Q.sumFin leaf)) (Q.sumFin fun f => (steps f).neg_sq)) := by
  intro m
  induction m with
  | zero =>
    intro steps leaf S_init S_root _ _ hroot
    refine ⟨fun f => f.elim0, ?_⟩
    simp only [↓reduceDIte] at hroot
    unfold Q.sumFin
    have eL : Q.eqv (Q.add Q.zero S_root) S_init := Q.eqv_trans (Q.zero_add S_root) hroot
    have eR : Q.eqv (Q.add (Q.add S_init Q.zero) Q.zero) S_init :=
      Q.eqv_trans (Q.add_zero _) (Q.add_zero _)
    exact Q.le_of_eqv (Q.eqv_trans eL (Q.eqv_symm eR))
  | succ m ih =>
    intro steps leaf S_init S_root hvalid hlink hroot
    have hpos : ∀ f : Fin (m + 1), Q.lt Q.zero (Q.sub (steps f).tau (steps f).loss) := by
      intro f
      have hlt := (hvalid f).1
      simp only [Q.lt, Q.sub, Q.add, Q.neg, Q.zero] at hlt ⊢; grind
    refine ⟨hpos, ?_⟩
    let prevSteps : Fin m → ElimFrontStep := fun i => steps i.castSucc
    let prevLeaf : Fin m → Q := fun i => leaf i.castSucc
    let S_prev : Q := if h : m = 0 then S_init else (steps ⟨m - 1, by omega⟩).S_out
    have hprev_valid : ∀ i : Fin m, (prevSteps i).Valid := fun i => hvalid i.castSucc
    have hprev_link : ∀ i : Fin m, Q.eqv (prevSteps i).F_in
        (Q.add (prevLeaf i) (if h : i.val = 0 then S_init else (prevSteps ⟨i.val - 1, by omega⟩).S_out)) := by
      intro i
      have hi := hlink i.castSucc
      by_cases h0 : i.val = 0
      · simpa [prevSteps, prevLeaf, h0] using hi
      · simpa [prevSteps, prevLeaf, h0] using hi
    have hprev_root : if h : m = 0 then Q.eqv S_prev S_init
        else Q.eqv S_prev (prevSteps ⟨m - 1, by omega⟩).S_out := by
      by_cases hm : m = 0
      · simp [S_prev, hm, Q.eqv_refl]
      · simp [S_prev, hm, prevSteps, Q.eqv_refl]
    have hIH := (ih prevSteps prevLeaf S_init S_prev hprev_valid hprev_link hprev_root).2
    -- Last front step `f = Fin.last m`
    have hlast_valid := (hvalid (Fin.last m)).2.2.2
    have hlast_link : Q.eqv (steps (Fin.last m)).F_in (Q.add (leaf (Fin.last m)) S_prev) := by
      have hl := hlink (Fin.last m)
      by_cases hm : m = 0
      · simpa [S_prev, hm, Fin.last] using hl
      · simpa [S_prev, hm, Fin.last] using hl
    have hroot_eq : Q.eqv S_root (steps (Fin.last m)).S_out := by
      simpa [Fin.last] using hroot
    -- Combine IH and last step:
    -- (sum_prev + S_prev) ≤ (S_init + leaf_prev) + neg_prev
    -- (g_last * piv_last + S_root) ≤ (leaf_last + S_prev) + neg_last
    have hlast' : Q.le (Q.add (Q.mul (Q.sub (steps (Fin.last m)).tau (steps (Fin.last m)).loss)
                                     (steps (Fin.last m)).piv_sq) S_root)
                       (Q.add (Q.add (leaf (Fin.last m)) S_prev) (steps (Fin.last m)).neg_sq) := by
      exact Q.le_trans (Q.le_of_eqv (Q.add_congr (Q.eqv_refl _) hroot_eq))
        (Q.le_trans hlast_valid (Q.le_of_eqv (Q.add_congr hlast_link (Q.eqv_refl _))))
    have hsum := Q.add_le_add hIH hlast'
    -- Cancel `S_prev` from both sides!
    have hcancel := Q.add_le_add hsum (Q.le_refl (Q.neg S_prev))
    simp only [Q.sumFin]
    have eL : Q.eqv
        (Q.add (Q.add (Q.sumFin fun i : Fin m =>
                  Q.mul (Q.sub (steps i.castSucc).tau (steps i.castSucc).loss) (steps i.castSucc).piv_sq)
                (Q.mul (Q.sub (steps (Fin.last m)).tau (steps (Fin.last m)).loss) (steps (Fin.last m)).piv_sq))
               S_root)
        (Q.add (Q.add (Q.add (Q.sumFin fun i : Fin m =>
                  Q.mul (Q.sub (prevSteps i).tau (prevSteps i).loss) (prevSteps i).piv_sq) S_prev)
                      (Q.add (Q.mul (Q.sub (steps (Fin.last m)).tau (steps (Fin.last m)).loss)
                                    (steps (Fin.last m)).piv_sq) S_root))
               (Q.neg S_prev)) := by
      unfold prevSteps Q.eqv Q.add Q.neg; simp only; grind
    have eR : Q.eqv
        (Q.add (Q.add (Q.add (Q.add S_init (Q.sumFin prevLeaf))
                             (Q.sumFin fun i : Fin m => (prevSteps i).neg_sq))
                      (Q.add (Q.add (leaf (Fin.last m)) S_prev) (steps (Fin.last m)).neg_sq))
               (Q.neg S_prev))
        (Q.add (Q.add S_init (Q.add (Q.sumFin fun i : Fin m => leaf i.castSucc) (leaf (Fin.last m))))
               (Q.add (Q.sumFin fun i : Fin m => (steps i.castSucc).neg_sq) (steps (Fin.last m)).neg_sq)) := by
      unfold prevSteps prevLeaf Q.eqv Q.add Q.neg; simp only; grind
    exact Q.le_trans (Q.le_of_eqv eL) (Q.le_trans hcancel (Q.le_of_eqv eR))

/-- **Theorem B2e (Coercivity Closure for Stage 13 `n_- ≤ b`, `c_0 = 3/50`):**
    Combines `n27_tree_elimination_inductive_soundness` with `N_neg ≤ b` (side-condition count `b = 48`)
    and root coercivity `S_root ≥ c_0 * norm_kept` to certify global coercivity. -/
theorem n27_coercivity_closure {m : Nat} (steps : Fin m → ElimFrontStep) (leaf : Fin m → Q)
    (S_init S_root norm_kept c0 : Q) (b_side : Nat)
    (hvalid : ∀ f, (steps f).Valid)
    (hlink : ∀ f : Fin m, Q.eqv (steps f).F_in
      (Q.add (leaf f) (if _h : f.val = 0 then S_init else (steps ⟨f.val - 1, by omega⟩).S_out)))
    (hroot : if _h : m = 0 then Q.eqv S_root S_init else Q.eqv S_root (steps ⟨m - 1, by omega⟩).S_out)
    (hside : sumFinNat (fun f => (steps f).n_neg) ≤ b_side)
    (hcoerc : Q.le (Q.mul c0 norm_kept) S_root) :
    sumFinNat (fun f => (steps f).n_neg) ≤ b_side ∧
    Q.le (Q.add (Q.sumFin fun f => Q.mul (Q.sub (steps f).tau (steps f).loss) (steps f).piv_sq)
                (Q.mul c0 norm_kept))
         (Q.add (Q.add S_init (Q.sumFin leaf)) (Q.sumFin fun f => (steps f).neg_sq)) := by
  have hind := (n27_tree_elimination_inductive_soundness m steps leaf S_init S_root hvalid hlink hroot).2
  exact ⟨hside, Q.le_trans (Q.add_le_add (Q.le_refl _) hcoerc) hind⟩

/-- **Theorem B3 (Minimal Counterexample + Universal Unboundedness When Pivot-Margin Guard Is Removed):**
    Consider `2×2` symmetric ball matrix with `P_ball = (1/10, 0, 1/5)`, `b = 1`, `D = 20`:
    - Pivot guard `|1/10| - 1/5 = -1/10 ≤ 0` FAILS;
    - Midpoint Schur complement is `S_mid = 20 - 1/(1/10) = 10 > 0` (claims PD, `n_- = 0`);
    - Yet:
      1. `p = 0 ∈ P_ball` (singular pivot!);
      2. `p = 1/1000 ∈ P_ball` gives `S(p) = -980 < 0` (inertia flips from `(2,0,0)` to `(1,1,0)`, `n_- = 1`!);
      3. **Universal unboundedness:** for ANY finite claimed radius `R ≥ 0`, there exists `p ∈ P_ball`
         with `p > 0` such that `|S(p) - S_mid| > R`! Thus NO finite radius is sound without the pivot guard! -/
theorem n27_pivot_guard_removed_counterexample :
    let P_ball : RealBallQ := ⟨Q.mkPos 1 10 (by decide), Q.zero, Q.mkPos 1 5 (by decide)⟩
    let S_mid : Q := Q.ofInt 10
    (¬ Q.lt Q.zero (Q.sub (Q.abs P_ball.mid) P_ball.rad)) ∧
    (P_ball.Encloses Q.zero) ∧
    (let p_flip : Q := Q.mkPos 1 1000 (by decide)
     P_ball.Encloses p_flip ∧
     Q.lt (Q.sub (Q.ofInt 20) (Q.inv p_flip (by decide))) Q.zero) ∧
    (∀ R : Q, Q.le Q.zero R →
      ∃ (p : Q) (hp : p.num ≠ 0),
        P_ball.Encloses p ∧ Q.lt R (Q.abs (Q.sub (Q.sub (Q.ofInt 20) (Q.inv p hp)) S_mid))) := by
  intro P_ball S_mid
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Guard fails: |1/10| - 1/5 = -1/10 ≤ 0
    simp only [P_ball, Q.lt, Q.sub, Q.add, Q.neg, Q.abs, RealBallQ.mid, Q.mkPos, Q.zero]; decide
  · -- Singularity witness p = 0 ∈ P_ball
    constructor
    · simp only [P_ball, Q.le, Q.zero, Q.mkPos]; decide
    · simp only [P_ball, Q.le, Q.abs, Q.sub, Q.add, Q.neg, RealBallQ.mid, Q.mkPos, Q.zero]; decide
  · -- Inertia-flip witness p = 1/1000 ∈ P_ball, S(p) = -980 < 0
    dsimp only
    refine ⟨⟨by simp only [P_ball, Q.le, Q.zero, Q.mkPos]; decide,
             by simp only [P_ball, Q.le, Q.abs, Q.sub, Q.add, Q.neg, RealBallQ.mid, Q.mkPos, Q.zero]; decide⟩,
            by simp only [Q.lt, Q.sub, Q.add, Q.neg, Q.inv, Q.ofInt, Q.mkPos, Q.zero]; decide⟩
  · -- Universal unboundedness: pick p = 1 / (R_int + 12) where R_int = max(0, R.num) + 1
    intro R hR0
    have hRn : 0 ≤ R.num := (Q.zero_le_iff R).1 hR0
    let K : Int := R.num + 12
    have hKpos : 0 < K := by omega
    let p : Q := Q.mkPos 1 K hKpos
    have hp : p.num ≠ 0 := by simp only [p, Q.mkPos]; omega
    refine ⟨p, hp, ?_, ?_⟩
    · -- p = 1/K ∈ (0, 1/10] ⊂ [-1/10, 3/10], so |p - 1/10| = 1/10 - 1/K ≤ 1/10 ≤ 1/5
      refine ⟨by simp only [P_ball, Q.le, Q.zero, Q.mkPos]; decide, ?_⟩
      simp only [P_ball, p, Q.le, Q.abs, Q.sub, Q.add, Q.neg, RealBallQ.mid, Q.mkPos, Q.zero]
      have hneg : 1 * 10 + -1 * K ≤ 0 := by omega
      have hnn : ¬ (0 ≤ 1 * 10 + -1 * K) := by omega
      simp only [Int.add_zero, Int.mul_one, Int.zero_mul, hnn, ↓reduceIte]
      omega
    · -- |20 - K - 10| = |10 - K| = K - 10 = R.num + 2 > R.num ≥ R.num / R.den = R
      have hRden : 1 ≤ R.den := by have := R.den_pos; omega
      have hle_num : R.num + 2 ≤ (R.num + 2) * R.den := by
        have := Int.mul_le_mul_of_nonneg_left hRden (by omega : 0 ≤ R.num + 2)
        omega
      simp only [S_mid, p, Q.lt, Q.abs, Q.sub, Q.add, Q.neg, Q.inv, Q.ofInt, Q.mkPos]
      have h1pos : (0 : Int) < 1 := by omega
      simp only [h1pos, ↓reduceDIte, Int.mul_one]
      have hdiff_neg : ¬ (0 ≤ 20 + -K + -10) := by omega
      simp only [hdiff_neg, ↓reduceIte]
      have hval : -(20 + -K + -10) = R.num + 2 := by omega
      rw [hval]
      omega


/-! ## Section 4 (Pillar C): Zimmermann Adversarial ULP Gate Theorem -/

/-- Math libraries benchmarked in `glibc244.pdf` Table 3 (binary64). -/
inductive MathLib where
  | cuda13_3
  | glibc2_44
  | llvm22_1_8
  | iml2026
  deriving DecidableEq

/-- All function rows in Table 3. -/
inductive ElemFn where
  | acos | acosh | asin | asinh | atan | atanh | cbrt | cos
  | cosh | erf | erfc | exp | exp10 | exp2 | expm1 | j0
  | j1 | lgamma | log | log10 | log1p | log2 | sin | sinh
  | sqrt | tan | tanh | tgamma | y0 | y1 | acospi | asinpi
  | atanpi | cospi | exp10m1 | exp2m1 | log10p1 | log2p1 | sinpi | tanpi
  | rsqrt | atan2 | atan2pi | hypot | pow | compoundn | pown | rootn
  deriving DecidableEq

/-- Largest known ULP error from Table 3. A blank cell is an omitted measurement. -/
inductive UlpBound where
  | finite (ulp : Q)
  | inf
  | omittedFromT0

private def ulpMillis (n : Int) : UlpBound :=
  .finite (Q.mkPos n 1000 (by decide))

private def ulpInteger (n : Int) : UlpBound :=
  .finite (Q.ofInt n)

private structure ZimmFp64Row where
  glibc : UlpBound
  cuda : UlpBound
  llvm : UlpBound
  iml : UlpBound

/-- Transcription of raw `glibc244.pdf`, Table 3 (binary64).
    Columns are GNU libc 2.44, CUDA 13.3.1, LLVM libc 22.1.8, and IML 2026.1.0.
    Table entries record black-box search results. -/
private def zimmFp64Row : ElemFn → ZimmFp64Row
  | .acos      => ⟨(ulpMillis 523), (ulpMillis 1530), (ulpMillis 500), (ulpMillis 531)⟩
  | .acosh     => ⟨(ulpMillis 500), (ulpMillis 2520), .omittedFromT0, (ulpMillis 509)⟩
  | .asin      => ⟨(ulpMillis 516), (ulpMillis 1990), (ulpMillis 500), (ulpMillis 531)⟩
  | .asinh     => ⟨(ulpMillis 500), (ulpMillis 2290), .omittedFromT0, (ulpMillis 507)⟩
  | .atan      => ⟨(ulpMillis 523), (ulpMillis 1770), (ulpMillis 1000), (ulpMillis 528)⟩
  | .atanh     => ⟨(ulpMillis 500), (ulpMillis 2500), .omittedFromT0, (ulpMillis 507)⟩
  | .cbrt      => ⟨(ulpMillis 3670), (ulpMillis 501), (ulpMillis 500), (ulpMillis 523)⟩
  | .cos       => ⟨(ulpMillis 516), (ulpMillis 1520), (ulpMillis 500), (ulpMillis 518)⟩
  | .cosh      => ⟨(ulpMillis 500), (ulpMillis 1400), .omittedFromT0, (ulpMillis 516)⟩
  | .erf       => ⟨(ulpMillis 500), (ulpMillis 1500), .omittedFromT0, (ulpMillis 538)⟩
  | .erfc      => ⟨(ulpMillis 500), (ulpMillis 4510), .omittedFromT0, (ulpMillis 827)⟩
  | .exp       => ⟨(ulpMillis 511), (ulpMillis 928), (ulpMillis 500), (ulpMillis 530)⟩
  | .exp10     => ⟨(ulpMillis 513), (ulpMillis 1110), (ulpMillis 500), (ulpMillis 538)⟩
  | .exp2      => ⟨(ulpMillis 511), (ulpMillis 948), (ulpMillis 500), (ulpMillis 535)⟩
  | .expm1     => ⟨(ulpMillis 913), (ulpMillis 1180), (ulpMillis 500), (ulpMillis 512)⟩
  | .j0        => ⟨(ulpInteger (451 * 10 ^ 12)), (ulpInteger (308 * 10 ^ 18)), .omittedFromT0, (ulpMillis 600)⟩
  | .j1        => ⟨(ulpInteger (447 * 10 ^ 12)), (ulpInteger (173 * 10 ^ 19)), .omittedFromT0, (ulpMillis 615)⟩
  | .lgamma    => ⟨(ulpMillis 500), (ulpInteger (511 * 10 ^ 13)), .omittedFromT0, (ulpMillis 515)⟩
  | .log       => ⟨(ulpMillis 520), (ulpMillis 564), (ulpMillis 500), (ulpMillis 518)⟩
  | .log10     => ⟨(ulpMillis 1620), (ulpMillis 1430), (ulpMillis 500), (ulpMillis 532)⟩
  | .log1p     => ⟨(ulpMillis 899), (ulpMillis 1500), (ulpMillis 500), (ulpMillis 521)⟩
  | .log2      => ⟨(ulpMillis 548), (ulpMillis 1310), (ulpMillis 500), (ulpMillis 509)⟩
  | .sin       => ⟨(ulpMillis 516), (ulpMillis 1520), (ulpMillis 500), (ulpMillis 518)⟩
  | .sinh      => ⟨(ulpInteger (194 * 10 ^ 17)), (ulpMillis 1510), .omittedFromT0, (ulpMillis 521)⟩
  | .sqrt      => ⟨(ulpMillis 500), (ulpMillis 500), (ulpMillis 500), (ulpMillis 500)⟩
  | .tan       => ⟨(ulpMillis 619), (ulpMillis 2090), (ulpMillis 500), (ulpMillis 550)⟩
  | .tanh      => ⟨(ulpMillis 500), (ulpMillis 1480), .omittedFromT0, (ulpMillis 556)⟩
  | .tgamma    => ⟨(ulpMillis 500), (ulpMillis 10100), .omittedFromT0, (ulpMillis 519)⟩
  | .y0        => ⟨(ulpInteger (593 * 10 ^ 13)), (ulpInteger (118 * 10 ^ 19)), .omittedFromT0, (ulpMillis 1140)⟩
  | .y1        => ⟨(ulpInteger (556 * 10 ^ 13)), (ulpInteger (117 * 10 ^ 19)), .omittedFromT0, (ulpMillis 1250)⟩
  | .acospi    => ⟨(ulpMillis 1510), .omittedFromT0, .omittedFromT0, (ulpMillis 541)⟩
  | .asinpi    => ⟨(ulpMillis 1500), .omittedFromT0, .omittedFromT0, (ulpMillis 521)⟩
  | .atanpi    => ⟨(ulpMillis 1510), .omittedFromT0, .omittedFromT0, (ulpMillis 942)⟩
  | .cospi     => ⟨(ulpMillis 1860), (ulpMillis 1520), .omittedFromT0, (ulpMillis 503)⟩
  | .exp10m1   => ⟨(ulpMillis 3540), .omittedFromT0, .omittedFromT0, .omittedFromT0⟩
  | .exp2m1    => ⟨(ulpMillis 1930), .omittedFromT0, .omittedFromT0, .omittedFromT0⟩
  | .log10p1   => ⟨(ulpMillis 1950), .omittedFromT0, .omittedFromT0, .omittedFromT0⟩
  | .log2p1    => ⟨(ulpMillis 1880), .omittedFromT0, .omittedFromT0, .omittedFromT0⟩
  | .sinpi     => ⟨(ulpMillis 1860), (ulpMillis 1520), .omittedFromT0, (ulpMillis 532)⟩
  | .tanpi     => ⟨(ulpMillis 2850), .omittedFromT0, .omittedFromT0, (ulpMillis 1000)⟩
  | .rsqrt     => ⟨(ulpMillis 1500), (ulpMillis 510), .omittedFromT0, (ulpMillis 501)⟩
  | .atan2     => ⟨(ulpMillis 524), (ulpMillis 1770), (ulpMillis 501), (ulpMillis 548)⟩
  | .atan2pi   => ⟨(ulpMillis 1490), .omittedFromT0, .omittedFromT0, (ulpMillis 528)⟩
  | .hypot     => ⟨(ulpMillis 792), (ulpMillis 1890), (ulpMillis 500), (ulpMillis 751)⟩
  | .pow       => ⟨(ulpMillis 523), (ulpMillis 1840), .inf, (ulpMillis 1730)⟩
  | .compoundn => ⟨(ulpMillis 712000), .omittedFromT0, .omittedFromT0, (ulpMillis 519)⟩
  | .pown      => ⟨(ulpMillis 508), .omittedFromT0, .omittedFromT0, .omittedFromT0⟩
  | .rootn     => ⟨(ulpMillis 1910), .omittedFromT0, .omittedFromT0, .omittedFromT0⟩

/-- Look up the exact Table 3 entry for a library and function. -/
def zimmFp64Ulp (lib : MathLib) (fn : ElemFn) : UlpBound :=
  let row := zimmFp64Row fn
  match lib with
  | .glibc2_44 => row.glibc
  | .cuda13_3 => row.cuda
  | .llvm22_1_8 => row.llvm
  | .iml2026 => row.iml

/-- Buckmaster `ASSUMPTIONS.md:22` relative-error budgets in multiples of `u = 2^-53`:
    `3.1u` for `exp`, `log` and `5.1u` for `sin`, `cos`, `tan`, `acos`, `atan2`, `pow`, `hypot`. -/
def buckmasterBudgetU : ElemFn → Q
  | .exp | .log => Q.mkPos 31 10 (by decide)
  | _           => Q.mkPos 51 10 (by decide)

/-- Buckmaster `CUDA.md:130-141` certified-run largest observed errors (2.3·10^13 values on H200/CUDA 13.0.1),
    in multiples of `u = 2^-53`. -/
def buckmasterCertRunMaxU : ElemFn → Option Q
  | .exp   => some (Q.mkPos 127 100 (by decide))
  | .log   => some (Q.mkPos 105 100 (by decide))
  | .sin   => some (Q.mkPos 196 100 (by decide))
  | .cos   => some (Q.mkPos 197 100 (by decide))
  | .tan   => some (Q.mkPos 228 100 (by decide))
  | .acos  => some (Q.mkPos 239 100 (by decide))
  | .atan2 => some (Q.mkPos 259 100 (by decide))
  | .pow   => some (Q.mkPos 200 100 (by decide))
  | .hypot => some (Q.mkPos 143 100 (by decide))
  | _      => none

/-- Allowlist of active `nsorbit` elementary functions entering certified bounds. -/
def isNsorbitActiveFn : ElemFn → Bool
  | .exp | .log | .sin | .cos | .tan | .acos | .atan2 | .pow | .hypot => true
  | _ => false

/-- Raw numeric ULP gate. A finite measurement must satisfy `2 * k < budgetU`. -/
def rawUlpGate (b : UlpBound) (budgetU : Q) : Bool :=
  match b with
  | .finite k => Q.blt (Q.mul (Q.ofInt 2) k) budgetU
  | .inf | .omittedFromT0 => false

/-- Zimmermann gate restricted to active `nsorbit` functions. -/
def zimmermannUlpGate (lib : MathLib) (fn : ElemFn) : Bool :=
  isNsorbitActiveFn fn && rawUlpGate (zimmFp64Ulp lib fn) (buckmasterBudgetU fn)

private def finiteUlpExceedsBudget (lib : MathLib) (fn : ElemFn) : Bool :=
  match zimmFp64Ulp lib fn with
  | .finite k => Q.blt (buckmasterBudgetU fn) (Q.mul (Q.ofInt 2) k)
  | .inf | .omittedFromT0 => false

/-- **Theorem C1 (Muller ULP-to-Relative-Error Soundness):**
    By Muller's ULP definition `ulp(y) ≤ 2 u |y|` (`Assumptions.md:11`), an error `|y_hat - y| ≤ k * ulp(y)`
    with `k ≥ 0` implies `|y_hat - y| ≤ (2 * k) * u * |y|`. -/
theorem ulp_to_rel_error_sound {y y_hat k ulp_y : Q}
    (hk : Q.le Q.zero k)
    (hulp : Q.le ulp_y (Q.mul (Q.mul (Q.ofInt 2) Q.u_f64) (Q.abs y)))
    (herr : Q.le (Q.abs (Q.sub y_hat y)) (Q.mul k ulp_y)) :
    Q.le (Q.abs (Q.sub y_hat y)) (Q.mul (Q.mul (Q.mul (Q.ofInt 2) k) Q.u_f64) (Q.abs y)) := by
  have h1 := Q.mul_le_mul_of_nonneg_left hk hulp
  have h2 : Q.eqv (Q.mul k (Q.mul (Q.mul (Q.ofInt 2) Q.u_f64) (Q.abs y)))
                  (Q.mul (Q.mul (Q.mul (Q.ofInt 2) k) Q.u_f64) (Q.abs y)) := by
    unfold Q.eqv Q.mul; simp only; grind
  exact Q.le_trans herr (Q.le_trans h1 (Q.le_of_eqv h2))

/-- **Theorem C2 (Relative-Error to Computable A-Posteriori Ball Enclosure):**
    If `|y_hat - y| ≤ δ * |y|` with `0 ≤ δ < 1`, then `y` is enclosed in `Ball(y_hat, (δ / (1 - δ)) * |y_hat|)`,
    converting relative error w.r.t. the unknown exact `|y|` into a computable ball radius in `|y_hat|`! -/
theorem elem_rel_error_to_ball_enclosure {y y_hat delta : Q}
    (hd0 : Q.le Q.zero delta)
    (hd1 : Q.lt delta Q.one)
    (herr : Q.le (Q.abs (Q.sub y_hat y)) (Q.mul delta (Q.abs y))) :
    let om := Q.sub Q.one delta
    have hom_pos : Q.lt Q.zero om := by
      simp only [om, Q.lt, Q.sub, Q.add, Q.neg, Q.zero, Q.one] at hd1 ⊢; grind
    have hom_ne : om.num ≠ 0 := by rw [Q.zero_lt_iff] at hom_pos; omega
    let rad := Q.mul (Q.div delta om hom_ne) (Q.abs y_hat)
    (RealBallQ.mk y_hat Q.zero rad).Encloses y := by
  intro om hom_pos hom_ne rad
  have hrad_nn : Q.le Q.zero rad :=
    Q.mul_nonneg (Q.mul_nonneg hd0 (Q.le_of_lt (Q.inv_pos hom_pos))) (Q.abs_nonneg _)
  refine ⟨hrad_nn, ?_⟩
  -- Reverse triangle: |y| - |y_hat| ≤ |y - y_hat| ≤ delta * |y|  ==>  (1 - delta) * |y| ≤ |y_hat|
  have hrev := Q.reverse_triangle y y_hat
  have hsym := Q.le_trans (Q.le_of_eqv (Q.abs_sub_comm y y_hat)) herr
  have hstep := Q.le_trans hrev hsym
  have hom_y : Q.le (Q.mul om (Q.abs y)) (Q.abs y_hat) := by
    have h1 := Q.add_le_add hstep (Q.le_refl (Q.sub (Q.abs y_hat) (Q.mul delta (Q.abs y))))
    have eL : Q.eqv (Q.mul om (Q.abs y))
        (Q.add (Q.sub (Q.abs y) (Q.abs y_hat)) (Q.sub (Q.abs y_hat) (Q.mul delta (Q.abs y)))) := by
      unfold om Q.eqv Q.mul Q.sub Q.add Q.neg Q.one; simp only; grind
    have eR : Q.eqv (Q.add (Q.mul delta (Q.abs y)) (Q.sub (Q.abs y_hat) (Q.mul delta (Q.abs y))))
        (Q.abs y_hat) := by
      unfold Q.eqv Q.sub Q.add Q.neg; simp only; grind
    exact Q.le_trans (Q.le_of_eqv eL) (Q.le_trans h1 (Q.le_of_eqv eR))
  -- Multiply both sides by (1 - delta)⁻¹ * delta ≥ 0
  have hscale := Q.mul_le_mul_of_nonneg_left
    (Q.mul_nonneg hd0 (Q.le_of_lt (Q.inv_pos hom_pos))) hom_y
  have hmid_eq : Q.eqv (RealBallQ.mid (RealBallQ.mk y_hat Q.zero rad)) y_hat := Q.add_zero _
  have hleft_eq : Q.eqv (Q.mul (Q.div delta om hom_ne) (Q.mul om (Q.abs y))) (Q.mul delta (Q.abs y)) := by
    have hc := Q.inv_mul_cancel om hom_ne
    simp only [Q.div, Q.eqv, Q.mul, Q.one] at hc ⊢; grind
  exact Q.le_trans (Q.le_of_eqv (Q.abs_congr (Q.sub_congr (Q.eqv_refl _) hmid_eq)))
    (Q.le_trans hsym (Q.le_trans (Q.le_of_eqv (Q.eqv_symm hleft_eq)) hscale))

/-- **Theorem C3 (Runtime 106-Bit Pair-Reference Gate Soundness - Closing Non-Exhaustive fp64 Tables):**
    Even though Zimmermann's binary64 table gives lower bounds (black-box search, not exhaustive),
    pairing ANY black-box library output `y_hat` with an IEEE-754 pair-arithmetic reference `y_ref`
    (`|y_ref - y_true| ≤ eps_ref`, matching `CUDA.md §(b)` `theoremE`/`theoremSC`) unconditionally
    encloses `y_true` whenever `|y_hat - y_ref| + eps_ref ≤ rad`. -/
theorem runtime_reference_gate_sound {y_true y_hat y_ref eps_ref rad : Q}
    (href : Q.le (Q.abs (Q.sub y_ref y_true)) eps_ref)
    (hcheck : Q.le (Q.add (Q.abs (Q.sub y_hat y_ref)) eps_ref) rad) :
    (RealBallQ.mk y_hat Q.zero rad).Encloses y_true := by
  have heps_nn : Q.le Q.zero eps_ref := Q.le_trans (Q.abs_nonneg _) href
  have hrad_nn : Q.le Q.zero rad :=
    Q.le_trans (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero)))
      (Q.add_le_add (Q.abs_nonneg _) heps_nn)) hcheck
  refine ⟨hrad_nn, ?_⟩
  have hmid_eq : Q.eqv (RealBallQ.mid (RealBallQ.mk y_hat Q.zero rad)) y_hat := Q.add_zero _
  have htri := Q.abs_sub_le y_hat y_ref y_true
  have hsym := Q.abs_sub_comm y_true y_hat
  exact Q.le_trans (Q.le_of_eqv (Q.abs_congr (Q.sub_congr (Q.eqv_refl _) hmid_eq)))
    (Q.le_trans (Q.le_of_eqv hsym) (Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.le_refl _) href) hcheck)))

/-- **Theorem C4 (All 9 Active `nsorbit` CUDA fp64 Functions Strictly Clear Buckmaster's ULP Budget):**
    The largest known Table 3 errors for CUDA 13.3.1 satisfy `2 * k_ulp < budget_u`.
    Independently, the certified-run maxima for CUDA 13.0.1 satisfy `obs_u < budget_u`. -/
theorem nsorbit_cuda_active_ledger_all_pass :
    let activeFns : List ElemFn := [.exp, .log, .sin, .cos, .tan, .acos, .atan2, .pow, .hypot]
    (∀ fn ∈ activeFns, zimmermannUlpGate .cuda13_3 fn = true) ∧
    (∀ fn ∈ activeFns, (buckmasterCertRunMaxU fn).any
      (fun obs => Q.blt obs (buckmasterBudgetU fn)) = true) := by
  decide

/-- **Theorem C5 (Adversarial Rejection Guards):**
    The finite glibc `sinh` and CUDA Bessel measurements exceed the budget. CUDA `pown`
    and `rootn` have blank cells. LLVM `pow` has infinite error and the reported `-Inf`
    result violates Buckmaster's `NonNegOrInf` sign contract. -/
theorem zimmermann_hazard_rejection_guards :
    (zimmermannUlpGate .glibc2_44 .sinh = false ∧
     rawUlpGate (zimmFp64Ulp .glibc2_44 .sinh) (buckmasterBudgetU .sinh) = false ∧
     finiteUlpExceedsBudget .glibc2_44 .sinh = true) ∧
    ((∀ fn ∈ ([.j0, .j1, .y0, .y1] : List ElemFn),
      rawUlpGate (zimmFp64Ulp .cuda13_3 fn) (buckmasterBudgetU fn) = false ∧
      finiteUlpExceedsBudget .cuda13_3 fn = true) ∧
     (zimmFp64Ulp .cuda13_3 .pown = .omittedFromT0 ∧
      rawUlpGate (zimmFp64Ulp .cuda13_3 .pown) (buckmasterBudgetU .pown) = false) ∧
     (zimmFp64Ulp .cuda13_3 .rootn = .omittedFromT0 ∧
      rawUlpGate (zimmFp64Ulp .cuda13_3 .rootn) (buckmasterBudgetU .rootn) = false)) ∧
    (zimmermannUlpGate .llvm22_1_8 .pow = false ∧
     rawUlpGate (zimmFp64Ulp .llvm22_1_8 .pow) (buckmasterBudgetU .pow) = false ∧
     zimmFp64Ulp .llvm22_1_8 .pow = .inf ∧
     ¬ NonNegOrInf .negInf) := by
  refine ⟨by decide, ⟨by decide, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩, ?_⟩
  exact ⟨by decide, by decide, rfl, fun h => h⟩


/-! ## Section 5 (Pillar D): Master Interlocking End-to-End Audit-Gap Closure Theorem -/

/-- **Master Theorem D (`end_to_end_audit_gap_closure`):**
    Simultaneously closes:
    - `P4` (cuBLAS Strassen-free enclosure for ANY black-box matrix oracle `oracle`),
    - `N27(f)` (unconditional `65,536`-row pass bound for all elimination passes),
    - `N27` Stage-13 inductive `m`-front tree Schur elimination & coercivity (`n_- ≤ b`, `g_f > 0`),
    - Zimmermann adversarial ULP gate (all 9 active CUDA fp64 functions cleared + runtime reference
      enclosure + all 3 library hazards rejected). -/
theorem end_to_end_audit_gap_closure
    {m k n fronts : Nat}
    -- Pillar A inputs: unconstrained matrix oracle + residual certificate
    (oracle : MatQ m k → MatQ k n → MatQ m n)
    (A : MatQ m k) (B : MatQ k n) (R_mat : MatQ m n)
    (hR_nn : ∀ i j, Q.le Q.zero (R_mat i j))
    (hR_cert : ∀ i j, Q.le (Q.abs (Q.sub (matMul A B i j) (oracle A B i j))) (R_mat i j))
    -- Pillar B inputs: pass-row clamp + m-front elimination tree + coercivity
    (raw_pass_rows m_rows ps : Nat)
    (steps : Fin fronts → ElimFrontStep) (leaf : Fin fronts → Q)
    (S_init S_root norm_kept c0 : Q) (b_side : Nat)
    (hvalid : ∀ f, (steps f).Valid)
    (hlink : ∀ f : Fin fronts, Q.eqv (steps f).F_in
      (Q.add (leaf f) (if _h : f.val = 0 then S_init else (steps ⟨f.val - 1, by omega⟩).S_out)))
    (hroot : if _h : fronts = 0 then Q.eqv S_root S_init else Q.eqv S_root (steps ⟨fronts - 1, by omega⟩).S_out)
    (hside : sumFinNat (fun f => (steps f).n_neg) ≤ b_side)
    (hcoerc : Q.le (Q.mul c0 norm_kept) S_root)
    -- Pillar C inputs: runtime reference elementary-function check
    (y_true y_hat y_ref eps_ref rad_elem : Q)
    (href : Q.le (Q.abs (Q.sub y_ref y_true)) eps_ref)
    (hcheck : Q.le (Q.add (Q.abs (Q.sub y_hat y_ref)) eps_ref) rad_elem) :
    -- (A) Strassen-free black-box matrix product enclosure
    EnclosesMatQ (mkBallMat (oracle A B) R_mat) (matMul A B) ∧
    -- (B1) Unconditional 65,536-row buffer safety
    (passEnd ps (clampedPassRows raw_pass_rows) m_rows - passStart ps (clampedPassRows raw_pass_rows) ≤ ROW_EXP_CAP) ∧
    -- (B2) Inductive tree Schur elimination coercivity & side-condition bound
    (sumFinNat (fun f => (steps f).n_neg) ≤ b_side ∧
     Q.le (Q.add (Q.sumFin fun f => Q.mul (Q.sub (steps f).tau (steps f).loss) (steps f).piv_sq)
                 (Q.mul c0 norm_kept))
          (Q.add (Q.add S_init (Q.sumFin leaf)) (Q.sumFin fun f => (steps f).neg_sq))) ∧
    -- (C) Zimmermann ULP gate cleared for active CUDA fp64 + hazards rejected + runtime ball enclosure
    ((RealBallQ.mk y_hat Q.zero rad_elem).Encloses y_true ∧
     zimmermannUlpGate .cuda13_3 .exp = true ∧
     zimmermannUlpGate .glibc2_44 .sinh = false ∧
     rawUlpGate (zimmFp64Ulp .cuda13_3 .j0) (buckmasterBudgetU .j0) = false ∧
     zimmermannUlpGate .llvm22_1_8 .pow = false) := by
  have hA := (cublas_p4_algorithm_agnostic_enclosure oracle A B R_mat hR_nn hR_cert).1
  have hB1 := (n27_clamped_pass_in_bounds raw_pass_rows m_rows ps).2.2.1
  have hB2 := n27_coercivity_closure steps leaf S_init S_root norm_kept c0 b_side
                hvalid hlink hroot hside hcoerc
  have hC1 := runtime_reference_gate_sound href hcheck
  have hChaz := zimmermann_hazard_rejection_guards
  have hCudaJ0 := (hChaz.2.1.1 .j0 (by decide)).1
  exact ⟨hA, hB1, hB2, hC1, by decide, hChaz.1.1, hCudaJ0, hChaz.2.2.1⟩

end AuditGapClosure

#print axioms AuditGapClosure.cublas_p4_algorithm_agnostic_enclosure
#print axioms AuditGapClosure.cublas_p4_bridges_checked
#print axioms AuditGapClosure.cublas_p4_gram_diag_nonneg
#print axioms AuditGapClosure.cublas_p4_ball_input_and_bilinear_transfer
#print axioms AuditGapClosure.ozaki_split_mantissa_exact_closure
#print axioms AuditGapClosure.crt_exact_reconstruction
#print axioms AuditGapClosure.ozaki_truncated_tail_enclosure
#print axioms AuditGapClosure.strassen_counterexample_violates_P4_checked
#print axioms AuditGapClosure.complex_3m_counterexample_violates_P4_checked
#print axioms AuditGapClosure.n27_clamped_pass_in_bounds
#print axioms AuditGapClosure.n27_unclamped_h200_overflow_witness
#print axioms AuditGapClosure.n27_sufficient_unclamped_conditions
#print axioms AuditGapClosure.schur_completing_square_exact
#print axioms AuditGapClosure.buckmaster_lemma3_rowsum_perturbation
#print axioms AuditGapClosure.n27_schur_ball_enclosure_and_sign
#print axioms AuditGapClosure.n27_tree_elimination_inductive_soundness
#print axioms AuditGapClosure.n27_coercivity_closure
#print axioms AuditGapClosure.n27_pivot_guard_removed_counterexample
#print axioms AuditGapClosure.ulp_to_rel_error_sound
#print axioms AuditGapClosure.elem_rel_error_to_ball_enclosure
#print axioms AuditGapClosure.runtime_reference_gate_sound
#print axioms AuditGapClosure.nsorbit_cuda_active_ledger_all_pass
#print axioms AuditGapClosure.zimmermann_hazard_rejection_guards
#print axioms AuditGapClosure.end_to_end_audit_gap_closure
