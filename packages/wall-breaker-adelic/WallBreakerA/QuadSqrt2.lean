-- SPDX-License-Identifier: Apache-2.0
-- Exact quadratic ring Z[sqrt(2)] and characteristic-0 sqrt(2) separation lemmas.
-- Pure Init Lean 4.36.0 (0 Mathlib, 0 Classical.choice, 0 sorry).

namespace WallBreakerA

/-- Exact element `a + b * sqrt(2)` of the quadratic integer ring `Z[sqrt(2)]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
deriving DecidableEq, Repr

/-- Embed an integer `n` as `n + 0 * sqrt(2)`. -/
def ZSqrt2.ofInt (n : Int) : ZSqrt2 :=
  { a := n, b := 0 }

/-- Zero element `0 + 0 * sqrt(2)`. -/
def ZSqrt2.zero : ZSqrt2 :=
  { a := 0, b := 0 }

/-- Multiplicative unit `1 + 0 * sqrt(2)`. -/
def ZSqrt2.one : ZSqrt2 :=
  { a := 1, b := 0 }

/-- Canonical generator `sqrt(2) = 0 + 1 * sqrt(2)`. -/
def ZSqrt2.sqrt2 : ZSqrt2 :=
  { a := 0, b := 1 }

/-- Addition in `Z[sqrt(2)]`. -/
def ZSqrt2.add (x y : ZSqrt2) : ZSqrt2 :=
  { a := x.a + y.a, b := x.b + y.b }

/-- Negation in `Z[sqrt(2)]`. -/
def ZSqrt2.neg (x : ZSqrt2) : ZSqrt2 :=
  { a := -x.a, b := -x.b }

/-- Subtraction in `Z[sqrt(2)]`. -/
def ZSqrt2.sub (x y : ZSqrt2) : ZSqrt2 :=
  { a := x.a - y.a, b := x.b - y.b }

/-- Multiplication in `Z[sqrt(2)]`: `(a + b*sqrt(2))*(c + d*sqrt(2)) = (ac + 2bd) + (ad + bc)*sqrt(2)`. -/
def ZSqrt2.mul (x y : ZSqrt2) : ZSqrt2 :=
  { a := x.a * y.a + 2 * (x.b * y.b), b := x.a * y.b + x.b * y.a }

/-- Integer scalar multiplication `k * (a + b*sqrt(2))`. -/
def ZSqrt2.smul (k : Int) (x : ZSqrt2) : ZSqrt2 :=
  { a := k * x.a, b := k * x.b }

/-- Algebraic norm `N(a + b*sqrt(2)) = a^2 - 2*b^2`. -/
def ZSqrt2.norm (x : ZSqrt2) : Int :=
  x.a * x.a - 2 * (x.b * x.b)

/-- Exact positivity witness in `R` for `a + b*sqrt(2) > 0` (via `sqrt(2) > 0`). -/
def ZSqrt2.posReal (x : ZSqrt2) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b ∧ (0 < x.a ∨ 0 < x.b)) ∨
  (0 < x.a ∧ x.b < 0 ∧ 2 * (x.b * x.b) < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < 2 * (x.b * x.b))

/-- `sqrt(2) * sqrt(2) = 2` in `Z[sqrt(2)]`. -/
theorem ZSqrt2.sqrt2_sq : ZSqrt2.mul ZSqrt2.sqrt2 ZSqrt2.sqrt2 = ZSqrt2.ofInt 2 := by
  rfl

/-- Strong descent helper: `a^2 = 2*b^2` in `Nat` forces `a = 0 ∧ b = 0`. -/
theorem sqrt2_irrational_nat_aux :
    ∀ n a b : Nat, a ≤ n → a * a = 2 * (b * b) → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b hle hsq
    have ha0 : a = 0 := by omega
    rw [ha0] at hsq
    have hb0 : b = 0 := by
      cases b with
      | zero => rfl
      | succ k =>
        have hpos : 0 < 2 * ((k + 1) * (k + 1)) := by
          have hk : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
          omega
        omega
    exact ⟨ha0, hb0⟩
  | succ m ih =>
    intro a b hle hsq
    cases a with
    | zero =>
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ k =>
          have hk : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
          omega
      exact ⟨rfl, hb0⟩
    | succ a' =>
      have ha_even : (a' + 1) % 2 = 0 := by
        have hmod : ((a' + 1) * (a' + 1)) % 2 = 0 := by
          rw [hsq]
          omega
        have hcases : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
        cases hcases with
        | inl h0 => exact h0
        | inr h1 =>
          have hodd : ((a' + 1) * (a' + 1)) % 2 = 1 := by
            rw [Nat.mul_mod, h1]
          omega
      let k := (a' + 1) / 2
      have ha_eq : a' + 1 = 2 * k := by omega
      have hb_sq : b * b = 2 * (k * k) := by
        have h1 : (2 * k) * (2 * k) = 2 * (b * b) := by
          rw [← ha_eq]
          exact hsq
        have h2 : (2 * k) * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
        omega
      have hb_even : b % 2 = 0 := by
        have hmod : (b * b) % 2 = 0 := by
          rw [hb_sq]
          omega
        have hcases : b % 2 = 0 ∨ b % 2 = 1 := by omega
        cases hcases with
        | inl h0 => exact h0
        | inr h1 =>
          have hodd : (b * b) % 2 = 1 := by
            rw [Nat.mul_mod, h1]
          omega
      let j := b / 2
      have hb_eq : b = 2 * j := by omega
      have hk_sq : k * k = 2 * (j * j) := by
        have h1 : (2 * j) * (2 * j) = 2 * (k * k) := by
          rw [← hb_eq]
          exact hb_sq
        have h2 : (2 * j) * (2 * j) = 4 * (j * j) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm j 2 j, ← Nat.mul_assoc]
        omega
      have hk_le : k ≤ m := by omega
      have hkj := ih k j hk_le hk_sq
      have hk0 : k = 0 := hkj.1
      omega

/-- Exact irrationality of `sqrt(2)` over `Nat`: `a^2 = 2*b^2` implies `a = 0 ∧ b = 0`. -/
theorem sqrt2_irrational_nat (a b : Nat) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 :=
  sqrt2_irrational_nat_aux a a b (Nat.le_refl a) h

/-- Exact irrationality of `sqrt(2)` over `Int`: `a^2 = 2*b^2` implies `a = 0 ∧ b = 0`. -/
theorem sqrt2_irrational_int (a b : Int) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    have ha : Int.ofNat (a.natAbs * a.natAbs) = a * a := Int.natAbs_mul_self
    have hb : Int.ofNat (b.natAbs * b.natAbs) = b * b := Int.natAbs_mul_self
    have h2 : Int.ofNat (a.natAbs * a.natAbs) = Int.ofNat (2 * (b.natAbs * b.natAbs)) := by
      change Int.ofNat (a.natAbs * a.natAbs) = Int.ofNat 2 * Int.ofNat (b.natAbs * b.natAbs)
      rw [ha, hb]
      exact h
    exact Int.ofNat.inj h2
  have h0 := sqrt2_irrational_nat a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp h0.1, Int.natAbs_eq_zero.mp h0.2⟩

/-- Norm vanishing in `Z[sqrt(2)]`: `N(x) = 0 ↔ x = 0`. -/
theorem ZSqrt2.norm_eq_zero_iff (x : ZSqrt2) : x.norm = 0 ↔ x = ZSqrt2.zero := by
  constructor
  · intro h
    have hsq : x.a * x.a = 2 * (x.b * x.b) := by
      unfold ZSqrt2.norm at h
      omega
    have h0 := sqrt2_irrational_int x.a x.b hsq
    cases x with
    | mk xa xb =>
      have ha : xa = 0 := h0.1
      have hb : xb = 0 := h0.2
      rw [ha, hb]
      rfl
  · intro h
    rw [h]
    rfl

/-- Any characteristic-0 commutative ring containing an element `s` with `s * s = 2`
    (such as `R`, `Q(sqrt(2))`, or `Z[sqrt(2)]`). -/
structure CharZeroSqrt2Ring where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  ofInt : Int → R
  s : R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ n, ofInt (-n) = neg (ofInt n)
  ofInt_mul : ∀ m n, ofInt (m * n) = mul (ofInt m) (ofInt n)
  ofInt_inj : ∀ m n, ofInt m = ofInt n → m = n
  s_sq : mul s s = ofInt 2

/-- Subtraction derived in `CharZeroSqrt2Ring`. -/
def CharZeroSqrt2Ring.sub (K : CharZeroSqrt2Ring) (x y : K.R) : K.R :=
  K.add x (K.neg y)

/-- Evaluate an exact `ZSqrt2` element inside any `CharZeroSqrt2Ring`. -/
def CharZeroSqrt2Ring.eval (K : CharZeroSqrt2Ring) (z : ZSqrt2) : K.R :=
  K.add (K.ofInt z.a) (K.mul (K.ofInt z.b) K.s)

/-- Right distributivity in `CharZeroSqrt2Ring`. -/
theorem CharZeroSqrt2Ring.right_distrib (K : CharZeroSqrt2Ring) (x y z : K.R) :
    K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
  rw [K.mul_comm (K.add x y) z, K.left_distrib, K.mul_comm z x, K.mul_comm z y]

/-- `x + 0 = x` in `CharZeroSqrt2Ring`. -/
theorem CharZeroSqrt2Ring.add_zero (K : CharZeroSqrt2Ring) (x : K.R) :
    K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

/-- `-x + x = 0` in `CharZeroSqrt2Ring`. -/
theorem CharZeroSqrt2Ring.neg_add (K : CharZeroSqrt2Ring) (x : K.R) :
    K.add (K.neg x) x = K.zero := by
  rw [K.add_comm, K.add_neg]

/-- `0 * x = 0` in `CharZeroSqrt2Ring`. -/
theorem CharZeroSqrt2Ring.zero_mul (K : CharZeroSqrt2Ring) (x : K.R) :
    K.mul K.zero x = K.zero := by
  have h1 : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
    rw [← K.right_distrib, K.zero_add]
  have h2 : K.add (K.add (K.mul K.zero x) (K.mul K.zero x)) (K.neg (K.mul K.zero x)) =
      K.add (K.mul K.zero x) (K.neg (K.mul K.zero x)) :=
    congrArg (fun t => K.add t (K.neg (K.mul K.zero x))) h1
  rw [K.add_assoc, K.add_neg, K.add_zero] at h2
  exact h2

/-- `(-x) * y = -(x * y)` in `CharZeroSqrt2Ring`. -/
theorem CharZeroSqrt2Ring.neg_mul (K : CharZeroSqrt2Ring) (x y : K.R) :
    K.mul (K.neg x) y = K.neg (K.mul x y) := by
  have hsum : K.add (K.mul x y) (K.mul (K.neg x) y) = K.zero := by
    rw [← K.right_distrib, K.add_neg, K.zero_mul]
  have h1 : K.add (K.neg (K.mul x y)) (K.add (K.mul x y) (K.mul (K.neg x) y)) =
      K.add (K.neg (K.mul x y)) K.zero :=
    congrArg (fun t => K.add (K.neg (K.mul x y)) t) hsum
  rw [← K.add_assoc, K.neg_add, K.zero_add, K.add_zero] at h1
  exact h1

/-- `x * (-y) = -(x * y)` in `CharZeroSqrt2Ring`. -/
theorem CharZeroSqrt2Ring.mul_neg (K : CharZeroSqrt2Ring) (x y : K.R) :
    K.mul x (K.neg y) = K.neg (K.mul x y) := by
  rw [K.mul_comm, K.neg_mul, K.mul_comm]

/-- `a + b*s = 0` in ANY characteristic-0 ring with `s^2 = 2` implies `a = 0 ∧ b = 0`. -/
theorem CharZeroSqrt2Ring.linear_indep (K : CharZeroSqrt2Ring) (a b : Int)
    (h : K.add (K.ofInt a) (K.mul (K.ofInt b) K.s) = K.zero) : a = 0 ∧ b = 0 := by
  have hneg : K.mul (K.ofInt b) K.s = K.neg (K.ofInt a) := by
    have h1 := congrArg (fun t => K.add (K.neg (K.ofInt a)) t) h
    rw [← K.add_assoc, K.neg_add, K.zero_add, K.add_zero] at h1
    exact h1
  have hneg' : K.mul (K.ofInt b) K.s = K.ofInt (-a) := by
    rw [hneg, ← K.ofInt_neg]
  have hsq_eq : K.mul (K.mul (K.ofInt b) K.s) (K.mul (K.ofInt b) K.s) =
      K.mul (K.ofInt (-a)) (K.ofInt (-a)) := by
    rw [hneg']
  have hlhs : K.mul (K.mul (K.ofInt b) K.s) (K.mul (K.ofInt b) K.s) =
      K.ofInt (2 * (b * b)) := by
    rw [K.mul_assoc (K.ofInt b) K.s (K.mul (K.ofInt b) K.s)]
    rw [← K.mul_assoc K.s (K.ofInt b) K.s]
    rw [K.mul_comm K.s (K.ofInt b)]
    rw [K.mul_assoc (K.ofInt b) K.s K.s]
    rw [K.s_sq]
    rw [← K.mul_assoc (K.ofInt b) (K.ofInt b) (K.ofInt 2)]
    rw [K.mul_comm (K.mul (K.ofInt b) (K.ofInt b)) (K.ofInt 2)]
    rw [← K.ofInt_mul, ← K.ofInt_mul]
  have hrhs : K.mul (K.ofInt (-a)) (K.ofInt (-a)) = K.ofInt (a * a) := by
    rw [← K.ofInt_mul]
    have hma : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [hma]
  rw [hlhs, hrhs] at hsq_eq
  have hint : 2 * (b * b) = a * a := K.ofInt_inj (2 * (b * b)) (a * a) hsq_eq
  exact sqrt2_irrational_int a b hint.symm

/-- Non-vanishing of `eval K z` in ANY `CharZeroSqrt2Ring` when `z ≠ 0`. -/
theorem CharZeroSqrt2Ring.eval_ne_zero (K : CharZeroSqrt2Ring) (z : ZSqrt2)
    (hne : z.a ≠ 0 ∨ z.b ≠ 0) : K.eval z ≠ K.zero := by
  intro h
  have h0 := K.linear_indep z.a z.b h
  cases hne with
  | inl ha => exact ha h0.1
  | inr hb => exact hb h0.2

/-- Helper constructor equality for `ZSqrt2`. -/
theorem ZSqrt2.mk_eq {a1 a2 b1 b2 : Int} (ha : a1 = a2) (hb : b1 = b2) :
    ZSqrt2.mk a1 b1 = ZSqrt2.mk a2 b2 := by
  rw [ha, hb]

/-- Concrete model: `ZSqrt2` itself forms a `CharZeroSqrt2Ring`. -/
def zsqrt2Ring : CharZeroSqrt2Ring where
  R := ZSqrt2
  zero := ZSqrt2.zero
  one := ZSqrt2.one
  add := ZSqrt2.add
  neg := ZSqrt2.neg
  mul := ZSqrt2.mul
  ofInt := ZSqrt2.ofInt
  s := ZSqrt2.sqrt2
  add_assoc := by
    intro x y z
    cases x; cases y; cases z
    unfold ZSqrt2.add
    exact ZSqrt2.mk_eq (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := by
    intro x y
    cases x; cases y
    unfold ZSqrt2.add
    exact ZSqrt2.mk_eq (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add := by
    intro x
    cases x
    unfold ZSqrt2.add ZSqrt2.zero
    exact ZSqrt2.mk_eq (Int.zero_add _) (Int.zero_add _)
  add_neg := by
    intro x
    cases x
    unfold ZSqrt2.add ZSqrt2.neg ZSqrt2.zero
    exact ZSqrt2.mk_eq (Int.add_right_neg _) (Int.add_right_neg _)
  mul_assoc := by
    intro x y z
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    cases z with | mk za zb =>
    unfold ZSqrt2.mul
    apply ZSqrt2.mk_eq
    · change (xa * ya + 2 * (xb * yb)) * za + 2 * ((xa * yb + xb * ya) * zb) =
          xa * (ya * za + 2 * (yb * zb)) + 2 * (xb * (ya * zb + yb * za))
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      rw [Int.mul_left_comm xa 2 (yb * zb)]
      omega
    · change (xa * ya + 2 * (xb * yb)) * zb + (xa * yb + xb * ya) * za =
          xa * (ya * zb + yb * za) + xb * (ya * za + 2 * (yb * zb))
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      rw [Int.mul_left_comm xb 2 (yb * zb)]
      omega
  mul_comm := by
    intro x y
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    unfold ZSqrt2.mul
    apply ZSqrt2.mk_eq
    · rw [Int.mul_comm xa ya, Int.mul_comm xb yb]
    · rw [Int.mul_comm xa yb, Int.mul_comm xb ya, Int.add_comm]
  one_mul := by
    intro x
    cases x with | mk xa xb =>
    unfold ZSqrt2.mul ZSqrt2.one
    apply ZSqrt2.mk_eq
    · rw [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
    · rw [Int.one_mul, Int.zero_mul, Int.add_zero]
  left_distrib := by
    intro x y z
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    cases z with | mk za zb =>
    unfold ZSqrt2.mul ZSqrt2.add
    apply ZSqrt2.mk_eq
    · change xa * (ya + za) + 2 * (xb * (yb + zb)) =
          (xa * ya + 2 * (xb * yb)) + (xa * za + 2 * (xb * zb))
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      omega
    · change xa * (yb + zb) + xb * (ya + za) =
          (xa * yb + xb * ya) + (xa * zb + xb * za)
      rw [Int.mul_add, Int.mul_add]
      omega
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := by
    intro m n
    unfold ZSqrt2.ofInt ZSqrt2.add
    rfl
  ofInt_neg := by
    intro n
    unfold ZSqrt2.ofInt ZSqrt2.neg
    rfl
  ofInt_mul := by
    intro m n
    unfold ZSqrt2.ofInt ZSqrt2.mul
    apply ZSqrt2.mk_eq
    · rw [Int.zero_mul, Int.mul_zero, Int.add_zero]
    · rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
  ofInt_inj := by
    intro m n h
    exact congrArg ZSqrt2.a h
  s_sq := rfl

end WallBreakerA
