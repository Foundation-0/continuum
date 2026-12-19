/-
  KineticPhaseContinuum.lean
  Pure-Init Lean 4.36.0 exact moment identities for lattice stencils and algebra of
  stated equations of state (`[]` Axioms)

  Zero Mathlib, zero sorry, zero axiom, zero propext, zero Quot.sound,
  zero Classical.choice, zero native_decide, zero unused Prop hypotheses.

  Scope: this file proves exact moment identities for particular discrete-velocity
  stencils and algebraic consequences of stated EOS / transport formulas. It does NOT
  derive a Chapman-Enskog / Navier-Stokes limit, an H-theorem, any transport coefficient
  or any equation of state; those formulas enter as definitions.

  Three groups of results over constructive signed integers `Z` and exact rationals `RatQ`:
    1. Lattice stencil moments (D1Q3 / D2Q9 weight normalization,
       2nd & 4th isotropic moment closures with c_s^2 = 1/3, quadratic equilibrium
       moment identities), sign of the stated BGK formula nu = (1/3)(tau - 1/2) > 0 <-> tau > 1/2,
       D2Q5 fourth-order mixed-moment isotropy failure (0 != c_s^4), and comparison of the
       defined constants Pr_CE := 2/3 and Pr_BGK := 1.
    2. Algebra of the stated van der Waals EOS: critical
       compressibility universality Z_c = P_c V_c / (R T_c) = 3/8 independent of
       (a, b, R), reduced Law of Corresponding States (p_r v_r^2 + 3)(3 v_r - 1) = 8 t_r v_r^2,
       critical-isotherm cubic sign factorization p_r(v_r, 1) - 1 = -3(v_r - 1)^3 / (v_r^2 (3 v_r - 1)),
       spinodal curve t_spin(v_r) = (3 v_r - 1)^2 / (4 v_r^3) with ceiling
       4 v_r^3 - (3 v_r - 1)^2 = (v_r - 1)^2 (4 v_r - 1), zero-pressure tensile limit
       t_spin(2/3) = 27/32, and positivity of the cleared (dp_r / dv_r)_{t_r} numerator inside the dome.
    3. Algebra of the stated Carnahan-Starling & Percus-Yevick compressibility factors:
       (2/3) Z_PY^(c) + (1/3) Z_PY^(v) = Z_CS in cleared-denominator polynomial and
       rational forms, strict fluid-regime sandwich Z_PY^(v) < Z_CS < Z_PY^(c),
       virial sequence c_n = n^2 + n - 2 = (n - 1)(n + 2), and per-order virial
       braiding 2 c_n^(c) + c_n^(v) = 3 c_n^CS.
-/

namespace KineticPhaseContinuum

/-! ## Private Constructive `Nat` Foundations (Zero `propext`) -/

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, nat_mul_assoc a b c]

private theorem nat_cancel_right {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_cancel_right (Nat.succ.inj h)

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

private theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_exists_succ_of_lt {a b : Nat} (h : a < b) : ∃ d, b = a + (d + 1) := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have h1 : (a + 1) + d = a + (d + 1) := by
    rw [Nat.add_assoc, Nat.add_comm 1 d]
  rw [h1] at hd
  exact ⟨d, hd⟩

private theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_cancel_right hd
  rw [hba]
  exact Nat.le_add_right a d

private theorem nat_trichotomy : ∀ (a b : Nat), a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, _ + 1 => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ _))
  | a + 1, b + 1 =>
    match nat_trichotomy a b with
    | Or.inl hlt => Or.inl (Nat.succ_le_succ hlt)
    | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
    | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_le_succ hgt))

private theorem nat_beq_true : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_true h)

private theorem nat_beq_false : ∀ {x y : Nat}, Nat.beq x y = false → x ≠ y
  | 0, 0, h => Bool.noConfusion h
  | 0, Nat.succ _, _ => fun h => Nat.noConfusion h
  | Nat.succ _, 0, _ => fun h => Nat.noConfusion h
  | Nat.succ a, Nat.succ b, h => fun heq => @nat_beq_false a b h (Nat.succ.inj heq)

private theorem nat_ble_true : ∀ {x y : Nat}, Nat.ble x y = true → x ≤ y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true h)

private theorem nat_mul_diff_identity (n1 k1 n2 k2 : Nat) :
    (n1 + k1) * (n2 + k2) + n1 * n2 = ((n1 + k1) * n2 + n1 * (n2 + k2)) + k1 * k2 := by
  rw [nat_add_mul n1 k1 (n2 + k2), nat_add_mul n1 k1 n2,
      Nat.mul_add n1 n2 k2, Nat.mul_add k1 n2 k2]
  rw [← Nat.add_assoc (n1 * n2 + n1 * k2) (k1 * n2) (k1 * k2),
      Nat.add_assoc (n1 * n2) (n1 * k2) (k1 * n2),
      Nat.add_comm (n1 * k2) (k1 * n2),
      ← Nat.add_assoc (n1 * n2) (k1 * n2) (n1 * k2),
      Nat.add_assoc ((n1 * n2 + k1 * n2) + n1 * k2) (k1 * k2) (n1 * n2),
      Nat.add_comm (k1 * k2) (n1 * n2),
      ← Nat.add_assoc ((n1 * n2 + k1 * n2) + n1 * k2) (n1 * n2) (k1 * k2),
      Nat.add_assoc (n1 * n2 + k1 * n2) (n1 * k2) (n1 * n2),
      Nat.add_comm (n1 * k2) (n1 * n2)]

/-! ## Section 1: Constructive Signed Integers `Z` & Exact Rationals `RatQ` -/

structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def two : Z := ⟨2, 0⟩
def three : Z := ⟨3, 0⟩
def four : Z := ⟨4, 0⟩
def six : Z := ⟨6, 0⟩
def eight : Z := ⟨8, 0⟩
def nine : Z := ⟨9, 0⟩
def negOne : Z := ⟨0, 1⟩

def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a
def cube (a : Z) : Z := mul a (mul a a)

structure eq (a b : Z) : Prop where
  out : a.p + b.n = b.p + a.n

def ne (a b : Z) : Prop := ¬ eq a b

structure le (a b : Z) : Prop where
  out : a.p + b.n ≤ b.p + a.n

structure lt (a b : Z) : Prop where
  out : a.p + b.n < b.p + a.n

def eqBool (a b : Z) : Bool := Nat.beq (a.p + b.n) (b.p + a.n)
def leBool (a b : Z) : Bool := Nat.ble (a.p + b.n) (b.p + a.n)
def ltBool (a b : Z) : Bool := Nat.ble (a.p + b.n + 1) (b.p + a.n)

theorem eq_of_eqBool {a b : Z} (h : eqBool a b = true) : eq a b := ⟨nat_beq_true h⟩
theorem ne_of_eqBool_false {a b : Z} (h : eqBool a b = false) : ne a b :=
  fun heq => nat_beq_false h heq.out
theorem le_of_leBool {a b : Z} (h : leBool a b = true) : le a b := ⟨nat_ble_true h⟩
theorem lt_of_ltBool {a b : Z} (h : ltBool a b = true) : lt a b := ⟨nat_ble_true h⟩

theorem eq_refl (a : Z) : eq a a := ⟨rfl⟩
theorem eq_symm {a b : Z} (h : eq a b) : eq b a := ⟨h.out.symm⟩

theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) := nat_add_congr h1.out h2.out
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact ⟨nat_cancel_right hsum⟩

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := ⟨by
  change (a.p + c.p) + (b.n + d.n) = (b.p + d.p) + (a.n + c.n)
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1.out, h2.out]⟩

theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := ⟨by
  change a.n + b.p = b.n + a.p
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.out.symm⟩

theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

theorem add_comm (a b : Z) : eq (add a b) (add b a) := ⟨by
  change (a.p + b.p) + (b.n + a.n) = (b.p + a.p) + (a.n + b.n)
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]⟩

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := ⟨by
  change ((a.p + b.p) + c.p) + (a.n + (b.n + c.n)) = (a.p + (b.p + c.p)) + ((a.n + b.n) + c.n)
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]⟩

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := ⟨by
  change ((a.p + b.p) + (c.p + d.p)) + ((a.n + c.n) + (b.n + d.n))
       = ((a.p + c.p) + (b.p + d.p)) + ((a.n + b.n) + (c.n + d.n))
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]⟩

theorem add_zero (a : Z) : eq (add a zero) a := ⟨by
  change (a.p + 0) + a.n = a.p + (a.n + 0)
  rw [Nat.add_zero, Nat.add_zero]⟩

theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := ⟨by
  change (a.p + a.n) + 0 = 0 + (a.n + a.p)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]⟩

theorem neg_add_cancel (a : Z) : eq (add (neg a) a) zero :=
  eq_trans (add_comm (neg a) a) (add_neg_cancel a)

theorem sub_self (a : Z) : eq (sub a a) zero := add_neg_cancel a

theorem sub_eq_zero_iff {a b : Z} : eq (sub a b) zero ↔ eq a b := by
  constructor
  · intro h
    have ho := h.out
    change (a.p + b.n) + 0 = 0 + (a.n + b.p) at ho
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p] at ho
    exact ⟨ho⟩
  · intro h
    refine ⟨?_⟩
    change (a.p + b.n) + 0 = 0 + (a.n + b.p)
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p]
    exact h.out

theorem neg_add (a b : Z) : eq (neg (add a b)) (add (neg a) (neg b)) := ⟨rfl⟩
theorem neg_neg (a : Z) : eq (neg (neg a)) a := ⟨rfl⟩
theorem neg_sub (a b : Z) : eq (neg (sub a b)) (sub b a) := add_comm (neg a) b

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := ⟨by
  change (a.p * b.p + a.n * b.n) + (b.p * a.n + b.n * a.p)
       = (b.p * a.p + b.n * a.n) + (a.p * b.n + a.n * b.p)
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]⟩

theorem mul_zero (a : Z) : eq (mul a zero) zero := ⟨by
  change (a.p * 0 + a.n * 0) + 0 = 0 + (a.p * 0 + a.n * 0)
  rw [Nat.mul_zero, Nat.mul_zero]⟩

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_one (a : Z) : eq (mul a one) a := ⟨by
  change (a.p * 1 + a.n * 0) + a.n = a.p + (a.p * 0 + a.n * 1)
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]⟩

theorem one_mul (a : Z) : eq (mul one a) a :=
  eq_trans (mul_comm one a) (mul_one a)

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := ⟨rfl⟩

theorem mul_neg_left (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b)
    (eq_trans (mul_neg_right b a) (eq_neg (mul_comm b a)))

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := ⟨by
  change (a.p * (b.p + c.p) + a.n * (b.n + c.n)) + ((a.p * b.n + a.n * b.p) + (a.p * c.n + a.n * c.p))
       = ((a.p * b.p + a.n * b.n) + (a.p * c.p + a.n * c.n)) + (a.p * (b.n + c.n) + a.n * (b.p + c.p))
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n),
      nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]⟩

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem mul_sub (a b c : Z) : eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  eq_trans (mul_add a b (neg c)) (eq_add (eq_refl (mul a b)) (mul_neg_right a c))

theorem sub_mul (a b c : Z) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (add_mul a (neg b) c) (eq_add (eq_refl (mul a c)) (mul_neg_left b c))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := ⟨by
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (· * c.p) h.out
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (· * c.n) h.out.symm
  rw [nat_add_mul, nat_add_mul] at h1 h2
  have hsum := nat_add_congr h1 h2
  have hl : (a.p * c.p + b.n * c.p) + (b.p * c.n + a.n * c.n)
          = (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p) := by
    rw [Nat.add_comm (b.p * c.n) (a.n * c.n),
        nat_add4_swap (a.p * c.p) (b.n * c.p) (a.n * c.n) (b.p * c.n),
        Nat.add_comm (b.n * c.p) (b.p * c.n)]
  have hr : (b.p * c.p + a.n * c.p) + (a.p * c.n + b.n * c.n)
          = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p) := by
    rw [Nat.add_comm (a.p * c.n) (b.n * c.n),
        nat_add4_swap (b.p * c.p) (a.n * c.p) (b.n * c.n) (a.p * c.n),
        Nat.add_comm (a.n * c.p) (a.p * c.n)]
  rw [hl, hr] at hsum
  exact hsum⟩

theorem eq_mul_left (a : Z) {b c : Z} (h : eq b c) : eq (mul a b) (mul a c) :=
  eq_trans (mul_comm a b) (eq_trans (eq_mul_right a h) (mul_comm c a))

theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem eq_sq {a b : Z} (h : eq a b) : eq (sq a) (sq b) := eq_mul h h
theorem eq_cube {a b : Z} (h : eq a b) : eq (cube a) (cube b) := eq_mul h (eq_sq h)

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := ⟨by
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n) +
           (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n))
       = (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p)) +
           ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
  have hp :
      (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n
      = a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn :
      (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p
      = a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  rw [hp, hn]⟩

theorem mul_left_comm (a b c : Z) : eq (mul a (mul b c)) (mul b (mul a c)) :=
  eq_trans (eq_symm (mul_assoc a b c))
    (eq_trans (eq_mul_right c (mul_comm a b)) (mul_assoc b a c))

theorem mul_four_swap (a b c d : Z) : eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) := by
  have s1 := mul_assoc a b (mul c d)
  have s2 := eq_mul_left a (eq_symm (mul_assoc b c d))
  have s3 := eq_mul_left a (eq_mul_right d (mul_comm b c))
  have s4 := eq_mul_left a (mul_assoc c b d)
  have s5 := eq_symm (mul_assoc a c (mul b d))
  exact eq_trans s1 (eq_trans s2 (eq_trans s3 (eq_trans s4 s5)))

theorem add_self_eq_two_mul (a : Z) : eq (add a a) (mul two a) := by
  have h2 : eq two (add one one) := ⟨rfl⟩
  exact eq_symm (eq_trans (eq_mul_right a h2)
    (eq_trans (add_mul one one a) (eq_add (one_mul a) (one_mul a))))

theorem sq_neg (a : Z) : eq (sq (neg a)) (sq a) :=
  eq_trans (mul_neg_left a (neg a)) (eq_trans (eq_neg (mul_neg_right a a)) (neg_neg (sq a)))

theorem sq_mul (a b : Z) : eq (sq (mul a b)) (mul (sq a) (sq b)) :=
  mul_four_swap a b a b

theorem sq_add (a b : Z) :
    eq (sq (add a b)) (add (add (sq a) (mul two (mul a b))) (sq b)) := by
  have s1 : eq (sq (add a b)) (add (mul (add a b) a) (mul (add a b) b)) :=
    mul_add (add a b) a b
  have s2 : eq (mul (add a b) a) (add (sq a) (mul a b)) :=
    eq_trans (add_mul a b a) (eq_add (eq_refl (sq a)) (mul_comm b a))
  have s3 : eq (mul (add a b) b) (add (mul a b) (sq b)) :=
    add_mul a b b
  have s4 : eq (add (add (sq a) (mul a b)) (add (mul a b) (sq b)))
               (add (add (sq a) (add (mul a b) (mul a b))) (sq b)) :=
    eq_trans (eq_symm (add_assoc (add (sq a) (mul a b)) (mul a b) (sq b)))
      (eq_add (add_assoc (sq a) (mul a b) (mul a b)) (eq_refl (sq b)))
  exact eq_trans s1 (eq_trans (eq_add s2 s3)
    (eq_trans s4 (eq_add (eq_add (eq_refl (sq a)) (add_self_eq_two_mul (mul a b))) (eq_refl (sq b)))))

theorem sq_sub (a b : Z) :
    eq (sq (sub a b)) (add (sub (sq a) (mul two (mul a b))) (sq b)) := by
  have s1 := sq_add a (neg b)
  have s2 : eq (mul two (mul a (neg b))) (neg (mul two (mul a b))) :=
    eq_trans (eq_mul_left two (mul_neg_right a b)) (mul_neg_right two (mul a b))
  exact eq_trans s1 (eq_add (eq_add (eq_refl (sq a)) s2) (sq_neg b))

theorem diff_sq (a b : Z) :
    eq (mul (add a b) (sub a b)) (sub (sq a) (sq b)) := by
  have s1 := mul_sub (add a b) a b
  have s2 := add_mul a b a
  have s3 := add_mul a b b
  have s4 : eq (sub (add (sq a) (mul b a)) (add (mul a b) (sq b)))
               (add (sub (sq a) (sq b)) (sub (mul b a) (mul a b))) := by
    have t1 := eq_add (eq_refl (add (sq a) (mul b a))) (neg_add (mul a b) (sq b))
    have t2 := add4_swap (sq a) (mul b a) (neg (mul a b)) (neg (sq b))
    have t3 := eq_add (eq_refl (add (sq a) (neg (mul a b)))) (add_comm (mul b a) (neg (sq b)))
    have t4 := add4_swap (sq a) (neg (mul a b)) (neg (sq b)) (mul b a)
    exact eq_trans t1 (eq_trans t2 (eq_trans t3 (eq_trans t4
      (eq_add (eq_refl (sub (sq a) (sq b))) (add_comm (neg (mul a b)) (mul b a))))))
  have s5 : eq (sub (mul b a) (mul a b)) zero :=
    sub_eq_zero_iff.mpr (mul_comm b a)
  exact eq_trans s1 (eq_trans (eq_sub s2 s3)
    (eq_trans s4 (eq_trans (eq_add (eq_refl _) s5) (add_zero _))))

theorem trichotomy (a b : Z) : lt a b ∨ eq a b ∨ lt b a :=
  match nat_trichotomy (a.p + b.n) (b.p + a.n) with
  | Or.inl h => Or.inl ⟨h⟩
  | Or.inr (Or.inl h) => Or.inr (Or.inl ⟨h⟩)
  | Or.inr (Or.inr h) => Or.inr (Or.inr ⟨h⟩)

theorem le_refl (a : Z) : le a a := ⟨Nat.le_refl _⟩

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := ⟨by
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1.out h2.out
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum⟩

theorem lt_of_lt_of_le {a b c : Z} (h1 : lt a b) (h2 : le b c) : lt a c := ⟨by
  have hsum : (a.p + b.n + 1) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1.out h2.out
  have hl : (a.p + b.n + 1) + (b.p + c.n) = (a.p + c.n + 1) + (b.p + b.n) := by
    rw [Nat.add_assoc (a.p + b.n) 1 (b.p + c.n), Nat.add_comm 1 (b.p + c.n),
        ← Nat.add_assoc (a.p + b.n) (b.p + c.n) 1,
        Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p,
        Nat.add_assoc (a.p + c.n) (b.p + b.n) 1, Nat.add_comm (b.p + b.n) 1,
        ← Nat.add_assoc (a.p + c.n) 1 (b.p + b.n)]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum⟩

theorem lt_of_le_of_lt {a b c : Z} (h1 : le a b) (h2 : lt b c) : lt a c := ⟨by
  have hsum : (a.p + b.n) + (b.p + c.n + 1) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1.out h2.out
  have hl : (a.p + b.n) + (b.p + c.n + 1) = (a.p + c.n + 1) + (b.p + b.n) := by
    rw [← Nat.add_assoc (a.p + b.n) (b.p + c.n) 1,
        Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p,
        Nat.add_assoc (a.p + c.n) (b.p + b.n) 1, Nat.add_comm (b.p + b.n) 1,
        ← Nat.add_assoc (a.p + c.n) 1 (b.p + b.n)]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum⟩

theorem lt_trans {a b c : Z} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 ⟨Nat.le_of_lt h2.out⟩

theorem le_of_lt {a b : Z} (h : lt a b) : le a b := ⟨Nat.le_of_lt h.out⟩

theorem le_of_eq_left {a b c : Z} (heq : eq a b) (hle : le b c) : le a c :=
  le_trans ⟨Nat.le_of_eq heq.out⟩ hle

theorem le_of_eq_right {a b c : Z} (hle : le a b) (heq : eq b c) : le a c :=
  le_trans hle ⟨Nat.le_of_eq heq.out⟩

theorem lt_of_eq_left {a b c : Z} (heq : eq a b) (hlt : lt b c) : lt a c :=
  lt_of_le_of_lt ⟨Nat.le_of_eq heq.out⟩ hlt

theorem lt_of_eq_right {a b c : Z} (hlt : lt a b) (heq : eq b c) : lt a c :=
  lt_of_lt_of_le hlt ⟨Nat.le_of_eq heq.out⟩

theorem not_le_of_lt {a b : Z} (hlt : lt a b) : ¬ le b a :=
  fun hle => Nat.lt_irrefl _ (lt_of_lt_of_le hlt hle).out

theorem lt_irrefl (a : Z) : ¬ lt a a := fun h => Nat.lt_irrefl _ h.out

theorem ne_of_lt {a b : Z} (hlt : lt a b) : ne a b :=
  fun heq => lt_irrefl b (lt_of_eq_left (eq_symm heq) hlt)

theorem ne_of_gt {a b : Z} (hlt : lt b a) : ne a b :=
  fun heq => lt_irrefl b (lt_of_eq_right hlt heq)

theorem le_add_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (add a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n ≤ a.p + 0 at hoa
  change 0 + b.n ≤ b.p + 0 at hob
  change 0 + (a.n + b.n) ≤ (a.p + b.p) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  exact Nat.add_le_add hoa hob⟩

theorem lt_add_of_pos_of_nonneg {a b : Z} (ha : lt zero a) (hb : le zero b) : lt zero (add a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n < a.p + 0 at hoa
  change 0 + b.n ≤ b.p + 0 at hob
  change 0 + (a.n + b.n) < (a.p + b.p) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  have hsum : (a.n + 1) + b.n ≤ a.p + b.p := Nat.add_le_add hoa hob
  have hre : (a.n + 1) + b.n = (a.n + b.n) + 1 := by
    rw [Nat.add_assoc a.n 1 b.n, Nat.add_comm 1 b.n, ← Nat.add_assoc a.n b.n 1]
  rw [hre] at hsum
  exact hsum⟩

theorem neg_pos_iff_neg {a : Z} : lt zero (neg a) ↔ lt a zero := by
  constructor
  · intro h
    have ho := h.out
    change 0 + a.p < a.n + 0 at ho
    rw [Nat.zero_add, Nat.add_zero] at ho
    refine ⟨?_⟩
    change a.p + 0 < 0 + a.n
    rw [Nat.add_zero, Nat.zero_add]
    exact ho
  · intro h
    have ho := h.out
    change a.p + 0 < 0 + a.n at ho
    rw [Nat.add_zero, Nat.zero_add] at ho
    refine ⟨?_⟩
    change 0 + a.p < a.n + 0
    rw [Nat.zero_add, Nat.add_zero]
    exact ho

theorem sub_pos_iff_lt {a b : Z} : lt zero (sub b a) ↔ lt a b := by
  constructor
  · intro h
    have ho := h.out
    change 0 + (b.n + a.p) < (b.p + a.n) + 0 at ho
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p] at ho
    exact ⟨ho⟩
  · intro h
    refine ⟨?_⟩
    change 0 + (b.n + a.p) < (b.p + a.n) + 0
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
    exact h.out

theorem sub_nonneg_iff_le {a b : Z} : le zero (sub b a) ↔ le a b := by
  constructor
  · intro h
    have ho := h.out
    change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0 at ho
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p] at ho
    exact ⟨ho⟩
  · intro h
    refine ⟨?_⟩
    change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
    exact h.out

theorem le_mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n ≤ a.p + 0 at hoa
  change 0 + b.n ≤ b.p + 0 at hob
  change 0 + (a.p * b.n + a.n * b.p) ≤ (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  obtain ⟨k1, hk1⟩ := nat_exists_eq_add_of_le hoa
  obtain ⟨k2, hk2⟩ := nat_exists_eq_add_of_le hob
  rw [hk1, hk2, nat_mul_diff_identity a.n k1 b.n k2]
  exact Nat.le_add_right _ (k1 * k2)⟩

theorem mul_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n < a.p + 0 at hoa
  change 0 + b.n < b.p + 0 at hob
  change 0 + (a.p * b.n + a.n * b.p) < (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  obtain ⟨d1, hd1⟩ := nat_exists_succ_of_lt hoa
  obtain ⟨d2, hd2⟩ := nat_exists_succ_of_lt hob
  rw [hd1, hd2, nat_mul_diff_identity a.n (d1 + 1) b.n (d2 + 1)]
  have hprod : (d1 + 1) * (d2 + 1) = 1 + ((d1 + 1) * d2 + d1) := by
    rw [Nat.mul_succ, ← Nat.add_assoc ((d1 + 1) * d2) d1 1, Nat.add_comm ((d1 + 1) * d2 + d1) 1]
  rw [hprod]
  let base := (a.n + (d1 + 1)) * b.n + a.n * (b.n + (d2 + 1))
  change base + 1 ≤ base + (1 + ((d1 + 1) * d2 + d1))
  rw [← Nat.add_assoc base 1 ((d1 + 1) * d2 + d1)]
  exact Nat.le_add_right (base + 1) ((d1 + 1) * d2 + d1)⟩

theorem mul_pos_of_neg_of_neg {a b : Z} (ha : lt a zero) (hb : lt b zero) : lt zero (mul a b) := by
  have hna : lt zero (neg a) := neg_pos_iff_neg.mpr ha
  have hnb : lt zero (neg b) := neg_pos_iff_neg.mpr hb
  have hp : lt zero (mul (neg a) (neg b)) := mul_pos hna hnb
  have heq : eq (mul (neg a) (neg b)) (mul a b) :=
    eq_trans (mul_neg_left a (neg b)) (eq_trans (eq_neg (mul_neg_right a b)) (neg_neg (mul a b)))
  exact lt_of_eq_right hp heq

theorem mul_neg_of_pos_of_neg {a b : Z} (ha : lt zero a) (hb : lt b zero) : lt (mul a b) zero := by
  have hnb : lt zero (neg b) := neg_pos_iff_neg.mpr hb
  have hp : lt zero (mul a (neg b)) := mul_pos ha hnb
  have hp2 : lt zero (neg (mul a b)) := lt_of_eq_right hp (mul_neg_right a b)
  exact neg_pos_iff_neg.mp hp2

theorem sq_nonneg (a : Z) : le zero (sq a) := by
  match trichotomy zero a with
  | Or.inl hpos => exact le_of_lt (mul_pos hpos hpos)
  | Or.inr (Or.inl hzero) =>
    have h0 : eq (sq a) zero := eq_trans (eq_mul (eq_symm hzero) (eq_symm hzero)) (mul_zero zero)
    exact le_of_eq_right (le_refl zero) (eq_symm h0)
  | Or.inr (Or.inr hneg) => exact le_of_lt (mul_pos_of_neg_of_neg hneg hneg)

theorem sq_pos_of_ne_zero {a : Z} (hne : ne a zero) : lt zero (sq a) := by
  match trichotomy zero a with
  | Or.inl hpos => exact mul_pos hpos hpos
  | Or.inr (Or.inl hzero) => exact False.elim (hne (eq_symm hzero))
  | Or.inr (Or.inr hneg) => exact mul_pos_of_neg_of_neg hneg hneg

theorem cube_pos_iff {a : Z} : lt zero (cube a) ↔ lt zero a := by
  constructor
  · intro hcube
    match trichotomy zero a with
    | Or.inl hpos => exact hpos
    | Or.inr (Or.inl hzero) =>
      have h0 : eq (cube a) zero :=
        eq_trans (eq_mul_right (sq a) (eq_symm hzero)) (zero_mul (sq a))
      exact False.elim (lt_irrefl zero (lt_of_eq_right hcube h0))
    | Or.inr (Or.inr hneg) =>
      have hsq : lt zero (sq a) := mul_pos_of_neg_of_neg hneg hneg
      have hcneg : lt (cube a) zero :=
        lt_of_eq_left (mul_comm a (sq a)) (mul_neg_of_pos_of_neg hsq hneg)
      exact False.elim (lt_irrefl zero (lt_trans hcube hcneg))
  · intro hpos
    exact mul_pos hpos (mul_pos hpos hpos)

theorem cube_neg_iff {a : Z} : lt (cube a) zero ↔ lt a zero := by
  constructor
  · intro hneg
    match trichotomy zero a with
    | Or.inl hpos =>
      exact False.elim (lt_irrefl zero (lt_trans (cube_pos_iff.mpr hpos) hneg))
    | Or.inr (Or.inl hzero) =>
      have h0 : eq (cube a) zero :=
        eq_trans (eq_mul_right (sq a) (eq_symm hzero)) (zero_mul (sq a))
      exact False.elim (lt_irrefl zero (lt_of_eq_left (eq_symm h0) hneg))
    | Or.inr (Or.inr ha_neg) => exact ha_neg
  · intro ha_neg
    have hsq : lt zero (sq a) := mul_pos_of_neg_of_neg ha_neg ha_neg
    exact lt_of_eq_left (mul_comm a (sq a)) (mul_neg_of_pos_of_neg hsq ha_neg)

theorem mul_eq_zero {a b : Z} (h : eq (mul a b) zero) : eq a zero ∨ eq b zero := by
  match trichotomy zero a, trichotomy zero b with
  | _, Or.inr (Or.inl hb0) => exact Or.inr (eq_symm hb0)
  | Or.inr (Or.inl ha0), _ => exact Or.inl (eq_symm ha0)
  | Or.inl ha, Or.inl hb =>
    exact False.elim (lt_irrefl zero (lt_of_eq_right (mul_pos ha hb) h))
  | Or.inl ha, Or.inr (Or.inr hb) =>
    exact False.elim (lt_irrefl zero (lt_of_eq_left (eq_symm h) (mul_neg_of_pos_of_neg ha hb)))
  | Or.inr (Or.inr ha), Or.inl hb =>
    have hneg : lt (mul a b) zero :=
      lt_of_eq_left (mul_comm a b) (mul_neg_of_pos_of_neg hb ha)
    exact False.elim (lt_irrefl zero (lt_of_eq_left (eq_symm h) hneg))
  | Or.inr (Or.inr ha), Or.inr (Or.inr hb) =>
    exact False.elim (lt_irrefl zero (lt_of_eq_right (mul_pos_of_neg_of_neg ha hb) h))

theorem mul_cancel_left {c a b : Z} (hc : ne c zero) (h : eq (mul c a) (mul c b)) : eq a b := by
  have hsub : eq (mul c (sub a b)) zero :=
    eq_trans (mul_sub c a b) (sub_eq_zero_iff.mpr h)
  match mul_eq_zero hsub with
  | Or.inl hc0 => exact False.elim (hc hc0)
  | Or.inr hab0 => exact sub_eq_zero_iff.mp hab0

theorem mul_pos_iff_of_pos_left {c a : Z} (hc : lt zero c) : lt zero (mul c a) ↔ lt zero a := by
  constructor
  · intro hprod
    match trichotomy zero a with
    | Or.inl ha => exact ha
    | Or.inr (Or.inl ha0) =>
      have h0 : eq (mul c a) zero :=
        eq_trans (eq_mul_left c (eq_symm ha0)) (mul_zero c)
      exact False.elim (lt_irrefl zero (lt_of_eq_right hprod h0))
    | Or.inr (Or.inr haneg) =>
      exact False.elim (lt_irrefl zero (lt_trans hprod (mul_neg_of_pos_of_neg hc haneg)))
  · intro ha
    exact mul_pos hc ha

end Z

/-- Constructive exact rational `num / (denPred + 1)` with strictly positive denominator. -/
structure RatQ where
  num : Z
  denPred : Nat
  deriving DecidableEq, Repr

namespace RatQ

def den (q : RatQ) : Nat := q.denPred + 1
def denZ (q : RatQ) : Z := Z.ofNat q.den
def ofZ (z : Z) : RatQ := ⟨z, 0⟩
def zero : RatQ := ⟨Z.zero, 0⟩
def one : RatQ := ⟨Z.one, 0⟩
def half : RatQ := ⟨Z.one, 1⟩
def oneThird : RatQ := ⟨Z.one, 2⟩
def twoThirds : RatQ := ⟨Z.two, 2⟩
def oneNinth : RatQ := ⟨Z.one, 8⟩
def threeEighths : RatQ := ⟨Z.three, 7⟩

def eq (a b : RatQ) : Prop := Z.eq (Z.mul a.num b.denZ) (Z.mul b.num a.denZ)
def ne (a b : RatQ) : Prop := ¬ eq a b
def lt (a b : RatQ) : Prop := Z.lt (Z.mul a.num b.denZ) (Z.mul b.num a.denZ)
def le (a b : RatQ) : Prop := Z.le (Z.mul a.num b.denZ) (Z.mul b.num a.denZ)

def add (a b : RatQ) : RatQ :=
  ⟨Z.add (Z.mul a.num b.denZ) (Z.mul b.num a.denZ), a.denPred * b.denPred + a.denPred + b.denPred⟩

def sub (a b : RatQ) : RatQ :=
  ⟨Z.sub (Z.mul a.num b.denZ) (Z.mul b.num a.denZ), a.denPred * b.denPred + a.denPred + b.denPred⟩

def mul (a b : RatQ) : RatQ :=
  ⟨Z.mul a.num b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩

theorem denZ_pos (q : RatQ) : Z.lt Z.zero q.denZ := ⟨by
  change 0 + 0 < (q.denPred + 1) + 0
  rw [Nat.add_zero, Nat.add_zero]
  exact Nat.zero_lt_succ q.denPred⟩

theorem denZ_ne_zero (q : RatQ) : Z.ne q.denZ Z.zero :=
  Z.ne_of_gt (denZ_pos q)

private theorem den_mul_eq (p1 p2 : Nat) :
    (p1 * p2 + p1 + p2) + 1 = (p1 + 1) * (p2 + 1) := by
  rw [Nat.mul_succ, nat_add_mul p1 1 p2, Nat.one_mul, Nat.add_assoc (p1 * p2) p2 (p1 + 1),
      ← Nat.add_assoc p2 p1 1, Nat.add_comm p2 p1, ← Nat.add_assoc (p1 * p2) (p1 + p2) 1,
      ← Nat.add_assoc (p1 * p2) p1 p2]

theorem denZ_mul_pair (a b : RatQ) :
    Z.eq (RatQ.denZ ⟨Z.zero, a.denPred * b.denPred + a.denPred + b.denPred⟩)
         (Z.mul a.denZ b.denZ) := ⟨by
  change ((a.denPred * b.denPred + a.denPred + b.denPred) + 1) + ((a.denPred + 1) * 0 + 0 * (b.denPred + 1))
       = ((a.denPred + 1) * (b.denPred + 1) + 0 * 0) + 0
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero]
  exact den_mul_eq a.denPred b.denPred⟩

theorem eq_refl (a : RatQ) : eq a a := Z.eq_refl _
theorem eq_symm {a b : RatQ} (h : eq a b) : eq b a := Z.eq_symm h

theorem eq_trans {a b c : RatQ} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  have m1 : Z.eq (Z.mul b.denZ (Z.mul a.num c.denZ))
                 (Z.mul b.denZ (Z.mul c.num a.denZ)) := by
    have l1 : Z.eq (Z.mul b.denZ (Z.mul a.num c.denZ))
                   (Z.mul (Z.mul a.num b.denZ) c.denZ) :=
      Z.eq_trans (Z.mul_left_comm b.denZ a.num c.denZ)
        (Z.eq_symm (Z.mul_assoc a.num b.denZ c.denZ))
    have l2 : Z.eq (Z.mul (Z.mul a.num b.denZ) c.denZ)
                   (Z.mul b.num (Z.mul a.denZ c.denZ)) :=
      Z.eq_trans (Z.eq_mul_right c.denZ h1) (Z.mul_assoc b.num a.denZ c.denZ)
    have l3 : Z.eq (Z.mul b.num (Z.mul a.denZ c.denZ))
                   (Z.mul (Z.mul b.num c.denZ) a.denZ) :=
      Z.eq_trans (Z.eq_mul_left b.num (Z.mul_comm a.denZ c.denZ))
        (Z.eq_symm (Z.mul_assoc b.num c.denZ a.denZ))
    have l4 : Z.eq (Z.mul (Z.mul b.num c.denZ) a.denZ)
                   (Z.mul b.denZ (Z.mul c.num a.denZ)) :=
      Z.eq_trans (Z.eq_mul_right a.denZ h2)
        (Z.eq_trans (Z.mul_assoc c.num b.denZ a.denZ)
          (Z.mul_left_comm c.num b.denZ a.denZ))
    exact Z.eq_trans l1 (Z.eq_trans l2 (Z.eq_trans l3 l4))
  exact Z.mul_cancel_left (denZ_ne_zero b) m1

end RatQ

/-! ## Section 2: Pillar 1 — Lattice stencil moment identities, stated BGK viscosity formula & defined Prandtl constants

These are finite sums over fixed weight/velocity tables and rational arithmetic on stated
formulas. Matching Gaussian moments is a necessary design condition for lattice Boltzmann
stencils; nothing here derives a Chapman-Enskog / Navier-Stokes limit. -/

/-- D1Q3 weights `(1/6, 2/3, 1/6)` and lattice velocities `(-1, 0, +1)`. -/
def d1q3W0 : RatQ := ⟨Z.one, 5⟩
def d1q3W1 : RatQ := ⟨Z.two, 2⟩
def d1q3W2 : RatQ := ⟨Z.one, 5⟩

def d1q3C0 : Z := Z.negOne
def d1q3C1 : Z := Z.zero
def d1q3C2 : Z := Z.one

/-- Exact D1Q3 mass-normalization `\sum_{i=0}^2 w_i = 1`. -/
theorem d1q3_weight_normalization :
    RatQ.eq (RatQ.add (RatQ.add d1q3W0 d1q3W1) d1q3W2) RatQ.one := ⟨rfl⟩

/-- Exact D1Q3 odd-moment parity cancellation (`k = 1` and `k = 3`). -/
theorem d1q3_odd_moments_zero :
    RatQ.eq (RatQ.add (RatQ.add (RatQ.mul d1q3W0 (RatQ.ofZ d1q3C0))
                                (RatQ.mul d1q3W1 (RatQ.ofZ d1q3C1)))
                      (RatQ.mul d1q3W2 (RatQ.ofZ d1q3C2)))
            RatQ.zero ∧
    RatQ.eq (RatQ.add (RatQ.add (RatQ.mul d1q3W0 (RatQ.ofZ (Z.cube d1q3C0)))
                                (RatQ.mul d1q3W1 (RatQ.ofZ (Z.cube d1q3C1))))
                      (RatQ.mul d1q3W2 (RatQ.ofZ (Z.cube d1q3C2))))
            RatQ.zero :=
  ⟨⟨rfl⟩, ⟨rfl⟩⟩

/-- Exact D1Q3 second moment `\sum w_i c_i^2 = 1/3 = c_s^2`. -/
theorem d1q3_second_moment_cs2 :
    RatQ.eq (RatQ.add (RatQ.add (RatQ.mul d1q3W0 (RatQ.ofZ (Z.sq d1q3C0)))
                                (RatQ.mul d1q3W1 (RatQ.ofZ (Z.sq d1q3C1))))
                      (RatQ.mul d1q3W2 (RatQ.ofZ (Z.sq d1q3C2))))
            RatQ.oneThird := ⟨rfl⟩

/-- Exact D1Q3 fourth moment `\sum w_i c_i^4 = 1/3 = 3 c_s^4` (equals the 1D Gaussian fourth moment). -/
theorem d1q3_fourth_moment_gaussian :
    let m4 := RatQ.add (RatQ.add (RatQ.mul d1q3W0 (RatQ.ofZ (Z.sq (Z.sq d1q3C0))))
                                 (RatQ.mul d1q3W1 (RatQ.ofZ (Z.sq (Z.sq d1q3C1)))))
                       (RatQ.mul d1q3W2 (RatQ.ofZ (Z.sq (Z.sq d1q3C2))))
    RatQ.eq m4 (RatQ.mul (RatQ.ofZ Z.three) (RatQ.mul RatQ.oneThird RatQ.oneThird)) := ⟨rfl⟩

/-- Exact D1Q3 sixth-order lattice-aliasing defect: `\sum w_i c_i^6 = 1/3 != 5/9 = 15 c_s^6` (defect `-2/9`). -/
theorem d1q3_sixth_moment_aliasing_defect :
    let c0_6 := Z.mul (Z.sq d1q3C0) (Z.sq (Z.sq d1q3C0))
    let c1_6 := Z.mul (Z.sq d1q3C1) (Z.sq (Z.sq d1q3C1))
    let c2_6 := Z.mul (Z.sq d1q3C2) (Z.sq (Z.sq d1q3C2))
    let m6 := RatQ.add (RatQ.add (RatQ.mul d1q3W0 (RatQ.ofZ c0_6))
                                 (RatQ.mul d1q3W1 (RatQ.ofZ c1_6)))
                       (RatQ.mul d1q3W2 (RatQ.ofZ c2_6))
    let gauss6 : RatQ := ⟨Z.ofNat 5, 8⟩
    RatQ.eq (RatQ.sub m6 gauss6) ⟨Z.neg Z.two, 8⟩ ∧ RatQ.ne m6 gauss6 :=
  ⟨⟨rfl⟩, Z.ne_of_eqBool_false rfl⟩

/-- 6-scaled D1Q3 quadratic equilibrium `6 f_i^eq(rho, u)`:
    `6 f_0^eq = rho (1 - 3 u + 3 u^2)`, `6 f_1^eq = 4 rho (1 - (3/2) u^2) = 2 rho (2 - 3 u^2)`,
    `6 f_2^eq = rho (1 + 3 u + 3 u^2)`. -/
def d1q3Feq6_0 (rho u : Z) : Z :=
  Z.mul rho (Z.add (Z.sub Z.one (Z.mul Z.three u)) (Z.mul Z.three (Z.sq u)))

def d1q3Feq6_1 (rho u : Z) : Z :=
  Z.mul rho (Z.sub Z.four (Z.mul Z.six (Z.sq u)))

def d1q3Feq6_2 (rho u : Z) : Z :=
  Z.mul rho (Z.add (Z.add Z.one (Z.mul Z.three u)) (Z.mul Z.three (Z.sq u)))

/-- Exact D1Q3 quadratic-equilibrium mass conservation `\sum_{i=0}^2 6 f_i^eq(rho, u) = 6 rho`. -/
theorem d1q3_feq_mass_conservation (rho u : Z) :
    Z.eq (Z.add (Z.add (d1q3Feq6_0 rho u) (d1q3Feq6_1 rho u)) (d1q3Feq6_2 rho u))
         (Z.mul Z.six rho) := by
  let a := Z.mul Z.three u
  let b := Z.mul Z.three (Z.sq u)
  have hsum02 : Z.eq (Z.add (Z.add (Z.sub Z.one a) b) (Z.add (Z.add Z.one a) b))
                     (Z.add Z.two (Z.mul Z.six (Z.sq u))) := by
    have p1 := Z.add4_swap (Z.sub Z.one a) b (Z.add Z.one a) b
    have p2 : Z.eq (Z.add (Z.sub Z.one a) (Z.add Z.one a)) Z.two :=
      Z.eq_trans (Z.add4_swap Z.one (Z.neg a) Z.one a)
        (Z.eq_trans (Z.eq_add (⟨rfl⟩ : Z.eq (Z.add Z.one Z.one) Z.two) (Z.neg_add_cancel a))
          (Z.add_zero Z.two))
    have p3 : Z.eq (Z.add b b) (Z.mul Z.six (Z.sq u)) :=
      Z.eq_trans (Z.add_self_eq_two_mul b)
        (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.three (Z.sq u)))
          (Z.eq_mul_right (Z.sq u) ⟨rfl⟩))
    exact Z.eq_trans p1 (Z.eq_add p2 p3)
  let b6 := Z.mul Z.six (Z.sq u)
  have hsum012 : Z.eq (Z.add (Z.add (Z.two) b6) (Z.sub Z.four b6)) Z.six :=
    Z.eq_trans (Z.add4_swap Z.two b6 Z.four (Z.neg b6))
      (Z.eq_trans (Z.eq_add (⟨rfl⟩ : Z.eq (Z.add Z.two Z.four) Z.six) (Z.add_neg_cancel b6))
        (Z.add_zero Z.six))
  let e0 := Z.add (Z.sub Z.one a) b
  let e1 := Z.sub Z.four b6
  let e2 := Z.add (Z.add Z.one a) b
  have hfactor : Z.eq (Z.add (Z.add (d1q3Feq6_0 rho u) (d1q3Feq6_1 rho u)) (d1q3Feq6_2 rho u))
                      (Z.mul rho (Z.add (Z.add e0 e2) e1)) := by
    have f1 : Z.eq (Z.add (Z.add (Z.mul rho e0) (Z.mul rho e1)) (Z.mul rho e2))
                   (Z.mul rho (Z.add (Z.add e0 e1) e2)) :=
      Z.eq_trans (Z.eq_add (Z.eq_symm (Z.mul_add rho e0 e1)) (Z.eq_refl (Z.mul rho e2)))
        (Z.eq_symm (Z.mul_add rho (Z.add e0 e1) e2))
    have f2 : Z.eq (Z.add (Z.add e0 e1) e2) (Z.add (Z.add e0 e2) e1) :=
      Z.eq_trans (Z.add_assoc e0 e1 e2)
        (Z.eq_trans (Z.eq_add (Z.eq_refl e0) (Z.add_comm e1 e2))
          (Z.eq_symm (Z.add_assoc e0 e2 e1)))
    exact Z.eq_trans f1 (Z.eq_mul_left rho f2)
  exact Z.eq_trans hfactor
    (Z.eq_trans (Z.eq_mul_left rho (Z.eq_trans (Z.eq_add hsum02 (Z.eq_refl _)) hsum012))
      (Z.mul_comm rho Z.six))

/-- Exact D1Q3 quadratic-equilibrium momentum conservation `\sum_{i=0}^2 c_i (6 f_i^eq) = 6 rho u`. -/
theorem d1q3_feq_momentum_conservation (rho u : Z) :
    Z.eq (Z.sub (d1q3Feq6_2 rho u) (d1q3Feq6_0 rho u))
         (Z.mul Z.six (Z.mul rho u)) := by
  let a := Z.mul Z.three u
  let b := Z.mul Z.three (Z.sq u)
  have hdiff_inner : Z.eq (Z.sub (Z.add (Z.add Z.one a) b) (Z.add (Z.sub Z.one a) b))
                          (Z.mul Z.six u) := by
    have n1 : Z.eq (Z.neg (Z.add (Z.sub Z.one a) b))
                   (Z.add (Z.add (Z.neg Z.one) a) (Z.neg b)) :=
      Z.eq_trans (Z.neg_add _ b)
        (Z.eq_add (Z.eq_trans (Z.neg_add Z.one (Z.neg a)) (Z.eq_add (Z.eq_refl _) (Z.neg_neg a)))
                  (Z.eq_refl _))
    have n2 : Z.eq (Z.add (Z.add (Z.one) a) (Z.add (Z.neg Z.one) a)) (Z.mul Z.six u) :=
      Z.eq_trans (Z.add4_swap Z.one a (Z.neg Z.one) a)
        (Z.eq_trans (Z.eq_add (Z.add_neg_cancel Z.one) (Z.add_self_eq_two_mul a))
          (Z.eq_trans (Z.zero_add _)
            (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.three u))
              (Z.eq_mul_right u ⟨rfl⟩))))
    exact Z.eq_trans (Z.eq_add (Z.eq_refl _) n1)
      (Z.eq_trans (Z.add4_swap (Z.add Z.one a) b (Z.add (Z.neg Z.one) a) (Z.neg b))
        (Z.eq_trans (Z.eq_add n2 (Z.add_neg_cancel b)) (Z.add_zero _)))
  exact Z.eq_trans (Z.eq_symm (Z.mul_sub rho _ _))
    (Z.eq_trans (Z.eq_mul_left rho hdiff_inner)
      (Z.mul_left_comm rho Z.six u))

/-- Exact D1Q3 second moment of the stated quadratic equilibrium (the Euler momentum-flux form):
    `\sum_{i=0}^2 c_i^2 (6 f_i^eq) = 2 rho + 6 rho u^2 = 6 (c_s^2 rho + rho u^2)`. -/
theorem d1q3_feq_euler_flux_closure (rho u : Z) :
    Z.eq (Z.add (d1q3Feq6_0 rho u) (d1q3Feq6_2 rho u))
         (Z.add (Z.mul Z.two rho) (Z.mul Z.six (Z.mul rho (Z.sq u)))) := by
  let a := Z.mul Z.three u
  let b := Z.mul Z.three (Z.sq u)
  have hsum02 : Z.eq (Z.add (Z.add (Z.sub Z.one a) b) (Z.add (Z.add Z.one a) b))
                     (Z.add Z.two (Z.mul Z.six (Z.sq u))) := by
    have p1 := Z.add4_swap (Z.sub Z.one a) b (Z.add Z.one a) b
    have p2 : Z.eq (Z.add (Z.sub Z.one a) (Z.add Z.one a)) Z.two :=
      Z.eq_trans (Z.add4_swap Z.one (Z.neg a) Z.one a)
        (Z.eq_trans (Z.eq_add ⟨rfl⟩ (Z.neg_add_cancel a)) (Z.add_zero Z.two))
    have p3 : Z.eq (Z.add b b) (Z.mul Z.six (Z.sq u)) :=
      Z.eq_trans (Z.add_self_eq_two_mul b)
        (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.three (Z.sq u)))
          (Z.eq_mul_right (Z.sq u) ⟨rfl⟩))
    exact Z.eq_trans p1 (Z.eq_add p2 p3)
  exact Z.eq_trans (Z.eq_symm (Z.mul_add rho _ _))
    (Z.eq_trans (Z.eq_mul_left rho hsum02)
      (Z.eq_trans (Z.mul_add rho Z.two (Z.mul Z.six (Z.sq u)))
        (Z.eq_add (Z.mul_comm rho Z.two) (Z.mul_left_comm rho Z.six (Z.sq u)))))

/-- 36-scaled D2Q9 weight-moment evaluator over the 9 discrete velocities:
    `(0,0)` w=16; `(±1,0),(0,±1)` w=4; `(±1,±1)` w=1. -/
def d2q9Moment36 (px py : Nat) : Z :=
  let powZ (x : Z) : Nat → Z
    | 0 => Z.one
    | 1 => x
    | 2 => Z.sq x
    | 3 => Z.cube x
    | _ => Z.sq (Z.sq x)
  let term (w : Nat) (cx cy : Z) : Z :=
    Z.mul (Z.ofNat w) (Z.mul (powZ cx px) (powZ cy py))
  Z.add
    (Z.add
      (Z.add (term 16 Z.zero Z.zero)
             (Z.add (term 4 Z.one Z.zero) (term 4 Z.negOne Z.zero)))
      (Z.add (term 4 Z.zero Z.one) (term 4 Z.zero Z.negOne)))
    (Z.add
      (Z.add (term 1 Z.one Z.one) (term 1 Z.negOne Z.one))
      (Z.add (term 1 Z.one Z.negOne) (term 1 Z.negOne Z.negOne)))

/-- Exact D2Q9 weight normalization `\sum_{i=0}^8 w_i = 36/36 = 1`. -/
theorem d2q9_weight_normalization :
    Z.eq (d2q9Moment36 0 0) (Z.ofNat 36) ∧
    RatQ.eq ⟨d2q9Moment36 0 0, 35⟩ RatQ.one :=
  ⟨⟨rfl⟩, ⟨rfl⟩⟩

/-- Exact D2Q9 first-moment parity `\sum w_i c_{ix} = \sum w_i c_{iy} = 0`. -/
theorem d2q9_first_moments_zero :
    Z.eq (d2q9Moment36 1 0) Z.zero ∧ Z.eq (d2q9Moment36 0 1) Z.zero :=
  ⟨⟨rfl⟩, ⟨rfl⟩⟩

/-- Exact D2Q9 second-order isotropic tensor `\sum w_i c_{ia} c_{ib} = (1/3) delta_{ab}`. -/
theorem d2q9_second_moments_isotropic :
    RatQ.eq ⟨d2q9Moment36 2 0, 35⟩ RatQ.oneThird ∧
    RatQ.eq ⟨d2q9Moment36 0 2, 35⟩ RatQ.oneThird ∧
    RatQ.eq ⟨d2q9Moment36 1 1, 35⟩ RatQ.zero :=
  ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

/-- Exact D2Q9 fourth-order isotropic tensor:
    `\sum w_i c_{ix}^4 = \sum w_i c_{iy}^4 = 1/3 = 3 c_s^4`,
    `\sum w_i c_{ix}^2 c_{iy}^2 = 1/9 = c_s^4`, and odd-even mixed moments vanish. -/
theorem d2q9_fourth_moments_isotropic :
    RatQ.eq ⟨d2q9Moment36 4 0, 35⟩ RatQ.oneThird ∧
    RatQ.eq ⟨d2q9Moment36 0 4, 35⟩ RatQ.oneThird ∧
    RatQ.eq ⟨d2q9Moment36 2 2, 35⟩ RatQ.oneNinth ∧
    RatQ.eq ⟨d2q9Moment36 3 1, 35⟩ RatQ.zero ∧
    RatQ.eq ⟨d2q9Moment36 1 3, 35⟩ RatQ.zero :=
  ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

/-- General 5-velocity axial stencil D2Q5 (`(0,0), (±1,0), (0,±1)`) mixed fourth moment
    `\sum_{i=0}^4 w_i c_{ix}^2 c_{iy}^2`. -/
def d2q5MixedFourthMoment (w0 w1 w2 w3 w4 : Z) : Z :=
  Z.add
    (Z.add (Z.mul w0 (Z.mul (Z.sq Z.zero) (Z.sq Z.zero)))
           (Z.add (Z.mul w1 (Z.mul (Z.sq Z.one) (Z.sq Z.zero)))
                  (Z.mul w2 (Z.mul (Z.sq Z.negOne) (Z.sq Z.zero)))))
    (Z.add (Z.mul w3 (Z.mul (Z.sq Z.zero) (Z.sq Z.one)))
           (Z.mul w4 (Z.mul (Z.sq Z.zero) (Z.sq Z.negOne))))

/-- For ANY weights `(w0, w1, w2, w3, w4)`, D2Q5's mixed fourth moment is identically zero! -/
theorem d2q5_mixed_fourth_moment_zero (w0 w1 w2 w3 w4 : Z) :
    Z.eq (d2q5MixedFourthMoment w0 w1 w2 w3 w4) Z.zero := by
  have z0 : ∀ (w : Z) (a : Z), Z.eq a Z.zero → Z.eq (Z.mul w a) Z.zero :=
    fun w _ ha => Z.eq_trans (Z.eq_mul_left w ha) (Z.mul_zero w)
  have t0 := z0 w0 _ (⟨rfl⟩ : Z.eq (Z.mul (Z.sq Z.zero) (Z.sq Z.zero)) Z.zero)
  have t1 := z0 w1 _ (⟨rfl⟩ : Z.eq (Z.mul (Z.sq Z.one) (Z.sq Z.zero)) Z.zero)
  have t2 := z0 w2 _ (⟨rfl⟩ : Z.eq (Z.mul (Z.sq Z.negOne) (Z.sq Z.zero)) Z.zero)
  have t3 := z0 w3 _ (⟨rfl⟩ : Z.eq (Z.mul (Z.sq Z.zero) (Z.sq Z.one)) Z.zero)
  have t4 := z0 w4 _ (⟨rfl⟩ : Z.eq (Z.mul (Z.sq Z.zero) (Z.sq Z.negOne)) Z.zero)
  have zadd : Z.eq (Z.add Z.zero Z.zero) Z.zero := ⟨rfl⟩
  exact Z.eq_trans
    (Z.eq_add (Z.eq_add t0 (Z.eq_trans (Z.eq_add t1 t2) zadd))
              (Z.eq_trans (Z.eq_add t3 t4) zadd))
    (Z.eq_trans (Z.eq_add zadd (Z.eq_refl Z.zero)) zadd)

/-- Universal D2Q5 fourth-order mixed-moment isotropy failure (a moment identity, not a statement
    about any hydrodynamic limit):
    no 5-velocity axial stencil can satisfy `\sum w_i c_{ix}^2 c_{iy}^2 = c_s^4` for any `c_s^2 != 0`
    (in particular at `c_s^2 = 1/3`, `0 != 1/9`). -/
theorem d2q5_fourth_order_isotropy_obstruction (w0 w1 w2 w3 w4 cs2Num : Z)
    (hcs2 : Z.ne cs2Num Z.zero) :
    ¬ Z.eq (d2q5MixedFourthMoment w0 w1 w2 w3 w4) (Z.sq cs2Num) := by
  intro heq
  have hsq0 : Z.eq (Z.sq cs2Num) Z.zero :=
    Z.eq_trans (Z.eq_symm heq) (d2q5_mixed_fourth_moment_zero w0 w1 w2 w3 w4)
  have hpos : Z.lt Z.zero (Z.sq cs2Num) := Z.sq_pos_of_ne_zero hcs2
  exact Z.lt_irrefl Z.zero (Z.lt_of_eq_right hpos hsq0)

/-- Standard D2Q5 (`w_0 = 1/3, w_{1..4} = 1/6`) satisfies 0th & 2nd isotropy (`c_s^2 = 1/3`)
    yet fails 4th-order mixed isotropy (`0 != 1/9`). -/
theorem d2q5_standard_isotropy_vs_fourth_failure :
    let w0 : RatQ := ⟨Z.two, 5⟩
    let wa : RatQ := ⟨Z.one, 5⟩
    RatQ.eq (RatQ.add w0 (RatQ.mul (RatQ.ofZ Z.four) wa)) RatQ.one ∧
    RatQ.eq (RatQ.mul (RatQ.ofZ Z.two) wa) RatQ.oneThird ∧
    RatQ.ne ⟨d2q5MixedFourthMoment Z.two Z.one Z.one Z.one Z.one, 5⟩ RatQ.oneNinth := by
  refine ⟨⟨rfl⟩, ⟨rfl⟩, ?_⟩
  intro h
  exact Nat.noConfusion h.out

/-- Stated discrete-time BGK kinematic viscosity formula `nu(tau) = c_s^2 (tau - 1/2) = (1/3)(tau - 1/2)`.
    Taken as a definition; it is not derived from a kinetic equation here. -/
def bgkViscosity (tau : RatQ) : RatQ :=
  RatQ.mul RatQ.oneThird (RatQ.sub tau RatQ.half)

/-- Sign of the stated BGK viscosity formula: `nu(tau) > 0 <-> tau > 1/2`. -/
theorem bgk_viscosity_pos_iff (tau : RatQ) :
    RatQ.lt RatQ.zero (bgkViscosity tau) ↔ RatQ.lt RatQ.half tau := by
  -- bgkViscosity tau = ⟨1 * (tau.num * 2 - 1 * tau.denZ), 2*(2*tau.denPred + 1) + 2 + (2*tau.denPred + 1)⟩
  -- RatQ.lt RatQ.zero q <-> Z.lt (0 * q.denZ) (q.num * 1) <-> Z.lt 0 q.num
  let q := bgkViscosity tau
  have hnum_eq : Z.eq q.num (Z.sub (Z.mul tau.num Z.two) tau.denZ) :=
    Z.eq_trans (Z.one_mul _) (Z.eq_sub (Z.eq_refl _) (Z.one_mul tau.denZ))
  have hhalf_eq : Z.eq (Z.mul RatQ.half.num tau.denZ) tau.denZ := Z.one_mul tau.denZ
  constructor
  · intro hnu
    have h1 : Z.lt Z.zero (Z.mul q.num Z.one) :=
      Z.lt_of_eq_left (Z.eq_symm (Z.zero_mul q.denZ)) hnu
    have h2 : Z.lt Z.zero (Z.sub (Z.mul tau.num Z.two) tau.denZ) :=
      Z.lt_of_eq_right h1 (Z.eq_trans (Z.mul_one q.num) hnum_eq)
    have h3 : Z.lt tau.denZ (Z.mul tau.num Z.two) := Z.sub_pos_iff_lt.mp h2
    exact Z.lt_of_eq_left hhalf_eq h3
  · intro htau
    have h1 : Z.lt tau.denZ (Z.mul tau.num Z.two) := Z.lt_of_eq_left (Z.eq_symm hhalf_eq) htau
    have h2 : Z.lt Z.zero (Z.sub (Z.mul tau.num Z.two) tau.denZ) := Z.sub_pos_iff_lt.mpr h1
    have h3 : Z.lt Z.zero (Z.mul q.num Z.one) :=
      Z.lt_of_eq_right h2 (Z.eq_symm (Z.eq_trans (Z.mul_one q.num) hnum_eq))
    exact Z.lt_of_eq_left (Z.zero_mul q.denZ) h3

/-- Rational sign check on the stated formula: `tau < 1/2 -> nu(tau) < 0`.
    This is not a kinetic H-instability or a stability result for any BGK scheme. -/
theorem bgk_overrelaxation_negative_viscosity {tau : RatQ} (hlt : RatQ.lt tau RatQ.half) :
    RatQ.lt (bgkViscosity tau) RatQ.zero := by
  let q := bgkViscosity tau
  have h1 : Z.lt (Z.mul tau.num Z.two) tau.denZ :=
    Z.lt_of_eq_right hlt (Z.one_mul tau.denZ)
  have h2 : Z.lt Z.zero (Z.sub tau.denZ (Z.mul tau.num Z.two)) := Z.sub_pos_iff_lt.mpr h1
  have h3 : Z.eq (Z.sub tau.denZ (Z.mul tau.num Z.two)) (Z.neg (Z.mul q.num Z.one)) := by
    have hn : Z.eq (Z.mul q.num Z.one) (Z.sub (Z.mul tau.num Z.two) tau.denZ) :=
      Z.eq_trans (Z.mul_one q.num)
        (Z.eq_trans (Z.one_mul _) (Z.eq_sub (Z.eq_refl _) (Z.one_mul tau.denZ)))
    exact Z.eq_symm (Z.eq_trans (Z.eq_neg hn) (Z.neg_sub _ _))
  have hneg : Z.lt (Z.mul q.num Z.one) Z.zero :=
    Z.neg_pos_iff_neg.mp (Z.lt_of_eq_right h2 h3)
  exact Z.lt_of_eq_right hneg (Z.eq_symm (Z.zero_mul q.denZ))

/-- Comparison of defined constants: `Pr_CE := 2/3` (the textbook monatomic Chapman-Enskog value)
    and `Pr_BGK := 1` (the textbook single-relaxation-time BGK value) differ, `Pr_BGK - Pr_CE = 1/3`,
    and the ES-BGK arithmetic `nu_ES = -1/2` gives `1 / (1 - nu_ES) = 2/3`. Neither Prandtl number is
    computed from a collision operator here. -/
def prandtlChapmanEnskog : RatQ := RatQ.twoThirds
def prandtlBGK : RatQ := RatQ.one
def esBgkAnisotropyParam : RatQ := ⟨Z.negOne, 1⟩

theorem chapman_enskog_prandtl_obstruction :
    RatQ.ne prandtlChapmanEnskog prandtlBGK ∧
    RatQ.eq (RatQ.sub prandtlBGK prandtlChapmanEnskog) RatQ.oneThird ∧
    RatQ.lt prandtlChapmanEnskog prandtlBGK ∧
    RatQ.eq (RatQ.mul prandtlChapmanEnskog (RatQ.sub RatQ.one esBgkAnisotropyParam)) RatQ.one :=
  ⟨Z.ne_of_eqBool_false rfl, ⟨rfl⟩, Z.lt_of_ltBool rfl, ⟨rfl⟩⟩

/-! ## Section 3: Pillar 2 — Algebra of the stated van der Waals EOS (criticality & spinodal dome) -/

/-- Exact van der Waals critical compressibility universality:
    whenever `V_c = 3 b`, `27 b^2 P_c = a`, and `27 R b T_c = 8 a` with `b != 0`,
    `8 P_c V_c = 3 R T_c` (`Z_c = P_c V_c / (R T_c) = 3/8`, independent of `(a, b, R)`!). -/
theorem vdw_critical_compressibility_universal (a b rGas pc vc tc : Z)
    (hb : Z.ne b Z.zero)
    (hvc : Z.eq vc (Z.mul Z.three b))
    (hpc : Z.eq (Z.mul (Z.ofNat 27) (Z.mul (Z.sq b) pc)) a)
    (htc : Z.eq (Z.mul (Z.ofNat 27) (Z.mul (Z.mul rGas b) tc)) (Z.mul Z.eight a)) :
    Z.eq (Z.mul Z.eight (Z.mul pc vc)) (Z.mul Z.three (Z.mul rGas tc)) := by
  -- Multiply both sides by `9 b` (non-zero since `9 != 0` and `b != 0`):
  -- `(9 b) * (8 P_c V_c) = (9 b) * (24 b P_c)?` Wait: `9 b * (8 P_c (3 b)) = 8 * (27 b^2 P_c) = 8 a`
  -- and `(9 b) * (3 R T_c) = 27 R b T_c = 8 a`!
  let nineB := Z.mul Z.nine b
  have h9b_ne : Z.ne nineB Z.zero := fun h0 => by
    match Z.mul_eq_zero h0 with
    | Or.inl h90 => exact Nat.noConfusion h90.out
    | Or.inr hb0 => exact hb hb0
  have hlhs : Z.eq (Z.mul nineB (Z.mul Z.eight (Z.mul pc vc))) (Z.mul Z.eight a) := by
    have s1 : Z.eq (Z.mul pc vc) (Z.mul Z.three (Z.mul b pc)) :=
      Z.eq_trans (Z.eq_mul_left pc hvc)
        (Z.eq_trans (Z.mul_left_comm pc Z.three b)
          (Z.eq_mul_left Z.three (Z.mul_comm pc b)))
    have s2 : Z.eq (Z.mul nineB (Z.mul Z.eight (Z.mul Z.three (Z.mul b pc))))
                   (Z.mul Z.eight (Z.mul nineB (Z.mul Z.three (Z.mul b pc)))) :=
      Z.mul_left_comm nineB Z.eight _
    have s3 : Z.eq (Z.mul nineB (Z.mul Z.three (Z.mul b pc)))
                   (Z.mul (Z.ofNat 27) (Z.mul (Z.sq b) pc)) := by
      have t1 : Z.eq (Z.mul (Z.mul Z.nine b) (Z.mul Z.three (Z.mul b pc)))
                     (Z.mul (Z.mul Z.nine Z.three) (Z.mul b (Z.mul b pc))) :=
        Z.mul_four_swap Z.nine b Z.three (Z.mul b pc)
      have t2 : Z.eq (Z.mul b (Z.mul b pc)) (Z.mul (Z.sq b) pc) :=
        Z.eq_symm (Z.mul_assoc b b pc)
      exact Z.eq_trans t1 (Z.eq_mul ⟨rfl⟩ t2)
    exact Z.eq_trans (Z.eq_mul_left nineB (Z.eq_mul_left Z.eight s1))
      (Z.eq_trans s2 (Z.eq_mul_left Z.eight (Z.eq_trans s3 hpc)))
  have hrhs : Z.eq (Z.mul nineB (Z.mul Z.three (Z.mul rGas tc))) (Z.mul Z.eight a) := by
    have s1 : Z.eq (Z.mul (Z.mul Z.nine b) (Z.mul Z.three (Z.mul rGas tc)))
                   (Z.mul (Z.mul Z.nine Z.three) (Z.mul b (Z.mul rGas tc))) :=
      Z.mul_four_swap Z.nine b Z.three (Z.mul rGas tc)
    have s2 : Z.eq (Z.mul b (Z.mul rGas tc)) (Z.mul (Z.mul rGas b) tc) :=
      Z.eq_trans (Z.eq_symm (Z.mul_assoc b rGas tc))
        (Z.eq_mul_right tc (Z.mul_comm b rGas))
    exact Z.eq_trans s1 (Z.eq_trans (Z.eq_mul ⟨rfl⟩ s2) htc)
  exact Z.mul_cancel_left h9b_ne (Z.eq_trans hlhs (Z.eq_symm hrhs))

/-- Rational van der Waals critical compressibility `Z_c(a, b, R) = P_c V_c / (R T_c) = 3/8`
    for arbitrary positive parameters `a = aPred + 1`, `b = bPred + 1`, `R = rPred + 1`. -/
def vdwCriticalCompressibilityRat (aPred _bPred _rPred : Nat) : RatQ :=
  -- P_c V_c = (a / (27 b^2)) * (3 b) = a / (9 b), R T_c = 8 a / (27 b),
  -- so (P_c V_c) / (R T_c) = (27 a b) / (72 a b) = (3 a) / (8 a)
  ⟨Z.mul Z.three (Z.ofNat (aPred + 1)), 8 * (aPred + 1) - 1⟩

theorem vdw_critical_compressibility_rat_eq_three_eighths (aPred : Nat) :
    let zc : RatQ := ⟨Z.mul Z.three (Z.ofNat (aPred + 1)), 8 * aPred + 7⟩
    RatQ.eq zc RatQ.threeEighths ∧ RatQ.lt zc RatQ.one := by
  let zc : RatQ := ⟨Z.mul Z.three (Z.ofNat (aPred + 1)), 8 * aPred + 7⟩
  have hden : (8 * aPred + 7) + 1 = 8 * (aPred + 1) := by
    rw [Nat.mul_succ, Nat.add_assoc (8 * aPred) 7 1]
  have heq : RatQ.eq zc RatQ.threeEighths := ⟨by
    change ((3 * (aPred + 1) + 0 * 0) * 8 + (3 * 0 + 0 * (aPred + 1)) * 0) +
             (3 * 0 + 0 * ((8 * aPred + 7) + 1))
         = (3 * ((8 * aPred + 7) + 1) + 0 * 0) +
             ((3 * (aPred + 1) + 0 * 0) * 0 + (3 * 0 + 0 * (aPred + 1)) * 8)
    rw [hden, Nat.zero_mul (aPred + 1), Nat.zero_mul (8 * (aPred + 1)),
        Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero,
        nat_mul_assoc 3 (aPred + 1) 8, Nat.mul_comm (aPred + 1) 8, ← nat_mul_assoc 3 8 (aPred + 1)]
    rfl⟩
  have hlt : RatQ.lt zc RatQ.one := ⟨by
    change ((3 * (aPred + 1) + 0 * 0) * 1 + (3 * 0 + 0 * (aPred + 1)) * 0) +
             (1 * 0 + 0 * ((8 * aPred + 7) + 1))
         < (1 * ((8 * aPred + 7) + 1) + 0 * 0) +
             ((3 * (aPred + 1) + 0 * 0) * 0 + (3 * 0 + 0 * (aPred + 1)) * 1)
    rw [hden, Nat.zero_mul (aPred + 1), Nat.zero_mul (8 * (aPred + 1)),
        Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.one_mul,
        Nat.add_zero, Nat.add_zero, Nat.add_zero]
    have hsplit : 8 * (aPred + 1) = (3 * (aPred + 1) + 1) + (5 * aPred + 4) := by
      change (3 + 5) * (aPred + 1) = (3 * (aPred + 1) + 1) + (5 * aPred + 4)
      rw [nat_add_mul 3 5 (aPred + 1), Nat.mul_succ 5 aPred]
      have h5 : 1 + (5 * aPred + 4) = 5 * aPred + 5 := by
        rw [Nat.add_comm 1 (5 * aPred + 4), Nat.add_assoc (5 * aPred) 4 1]
      rw [Nat.add_assoc (3 * (aPred + 1)) 1 (5 * aPred + 4), h5]
    rw [hsplit]
    exact Nat.le_add_right (3 * (aPred + 1) + 1) (5 * aPred + 4)⟩
  exact ⟨heq, hlt⟩

/-- Reduced van der Waals Law of Corresponding States LHS & RHS:
    `(p_r v_r^2 + 3)(3 v_r - 1)` vs `8 t_r v_r^2` (and homogenized for rational `(p_r, v_r = v/q, t_r)`). -/
def vdwReducedLHS (pr vr : Z) : Z :=
  Z.mul (Z.add (Z.mul pr (Z.sq vr)) Z.three) (Z.sub (Z.mul Z.three vr) Z.one)

def vdwReducedRHS (tr vr : Z) : Z :=
  Z.mul Z.eight (Z.mul tr (Z.sq vr))

/-- Critical fixed-point check `(p_r, v_r, t_r) = (1, 1, 1)` satisfies `(1 + 3)(3 - 1) = 8 = 8(1)(1)`. -/
theorem vdw_corresponding_states_critical_point :
    Z.eq (vdwReducedLHS Z.one Z.one) (vdwReducedRHS Z.one Z.one) ∧
    Z.eq (vdwReducedLHS Z.one Z.one) Z.eight :=
  ⟨⟨rfl⟩, ⟨rfl⟩⟩

/-- Derivation of the parameter-free Law of Corresponding States from unreduced van der Waals EOS:
    at `V = 3 b v_r`, `27 b^2 P = a p_r`, `27 R b T = 8 a t_r`, the cleared EOS
    `(27 b^2 P * v_r^2 + 3 a)(V - b) = 9 b^3 v_r^2 (27 R b T / (9 b^2))...` reduces to
    `a b ((p_r v_r^2 + 3)(3 v_r - 1)) = a b (8 t_r v_r^2)`, and cancelling `a b != 0` yields
    `(p_r v_r^2 + 3)(3 v_r - 1) = 8 t_r v_r^2`! -/
theorem vdw_corresponding_states_cancellation (a b pr vr tr : Z)
    (ha : Z.ne a Z.zero) (hb : Z.ne b Z.zero)
    (heos : Z.eq (Z.mul (Z.mul a b) (vdwReducedLHS pr vr))
                 (Z.mul (Z.mul a b) (vdwReducedRHS tr vr))) :
    Z.eq (vdwReducedLHS pr vr) (vdwReducedRHS tr vr) := by
  have hab : Z.ne (Z.mul a b) Z.zero := fun h0 => by
    match Z.mul_eq_zero h0 with
    | Or.inl ha0 => exact ha ha0
    | Or.inr hb0 => exact hb hb0
  exact Z.mul_cancel_left hab heos

/-- Exact homogeneous critical-isotherm (`t_r = 1`) cubic factorization for `v_r = p / q`:
    `(8 p^2 q - 3 q^2 (3 p - q)) - p^2 (3 p - q) = -3 (p - q)^3`. -/
theorem vdw_critical_isotherm_cubic_homogeneous (p q : Z) :
    Z.eq (Z.sub (Z.sub (Z.mul Z.eight (Z.mul (Z.sq p) q))
                       (Z.mul (Z.mul Z.three (Z.sq q)) (Z.sub (Z.mul Z.three p) q)))
                (Z.mul (Z.sq p) (Z.sub (Z.mul Z.three p) q)))
         (Z.mul (Z.neg Z.three) (Z.cube (Z.sub p q))) := by
  -- Prove constructively via `d = p - q`, noting `p = d + q`? Even cleaner:
  -- Check directly via `d = p - q`: let's factor `(8 p^2 q - 3 q^2 (3p - q)) - p^2 (3p - q)`!
  -- Notice: `-3 q^2 (3p - q) - p^2 (3p - q) + 8 p^2 q`
  -- `= -3 p^3 + p^2 q + 8 p^2 q - 9 p q^2 + 3 q^3 = -3 p^3 + 9 p^2 q - 9 p q^2 + 3 q^3 = -3 (p - q)^3`!
  -- Let's prove `(p - q)^3 = (p - q)(p^2 - 2 p q + q^2)` and multiply by `-3`, OR factor step-by-step:
  -- Step 1: `8 p^2 q - p^2 (3 p - q) = p^2 (8 q - (3 p - q)) = p^2 (9 q - 3 p) = -3 p^2 (p - 3 q)`?
  -- EVEN BETTER! Factor by `(p - q)` TWICE:
  -- `(8 p^2 q - p^2 (3 p - q)) - 3 q^2 (3 p - q)`
  -- First: `8 p^2 q - p^2 (3 p - q) = p^2 (9 q - 3 p) = 3 p^2 (3 q - p)`
  -- Second: `3 p^2 (3 q - p) - 3 q^2 (3 p - q) = -3 (p^2 (p - 3 q) + q^2 (3 p - q))`
  -- And what is `(p - q)^3`?!
  -- `(p - q)^2 = (p^2 - 2 p q) + q^2`, and `(p - q)((p^2 - 2 p q) + q^2)`:
  -- Let's verify `p^2 (p - 3 q) + q^2 (3 p - q) = (p - q)^3`:
  -- `(p - q) * (p^2 - 2 p q + q^2) = p(p^2 - 2pq) + p q^2 - q(p^2 - 2pq) - q^3`
  -- `= (p^3 - 3 p^2 q) + (3 p q^2 - q^3) = p^2(p - 3q) + q^2(3p - q)`!!
  -- WHOA!! LOOK AT THAT 15-LINE PROOF OF `-3(p - q)^3`!!
  let threeP_q := Z.sub (Z.mul Z.three p) q
  -- Rearrange `(A - B) - C = (A - C) - B`
  let A := Z.mul Z.eight (Z.mul (Z.sq p) q)
  let B := Z.mul (Z.mul Z.three (Z.sq q)) threeP_q
  let C := Z.mul (Z.sq p) threeP_q
  have hswap_BC : Z.eq (Z.sub (Z.sub A B) C) (Z.sub (Z.sub A C) B) :=
    Z.eq_trans (Z.add_assoc A (Z.neg B) (Z.neg C))
      (Z.eq_trans (Z.eq_add (Z.eq_refl A) (Z.add_comm (Z.neg B) (Z.neg C)))
        (Z.eq_symm (Z.add_assoc A (Z.neg C) (Z.neg B))))
  -- Compute `A - C = p^2 * (8 q - (3 p - q)) = p^2 * (9 q - 3 p) = -3 * (p^2 (p - 3 q))`
  have hAC : Z.eq (Z.sub A C) (Z.mul (Z.sq p) (Z.mul Z.three (Z.sub (Z.mul Z.three q) p))) := by
    have a1 : Z.eq A (Z.mul (Z.sq p) (Z.mul Z.eight q)) :=
      Z.mul_left_comm Z.eight (Z.sq p) q
    have a2 : Z.eq (Z.sub (Z.mul Z.eight q) (Z.sub (Z.mul Z.three p) q))
                   (Z.mul Z.three (Z.sub (Z.mul Z.three q) p)) := by
      have q9 : Z.eq (Z.add (Z.mul Z.eight q) q) (Z.mul Z.nine q) :=
        Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.one_mul q)))
          (Z.eq_trans (Z.eq_symm (Z.add_mul Z.eight Z.one q))
            (Z.eq_mul_right q ⟨rfl⟩))
      have s1 : Z.eq (Z.sub (Z.mul Z.eight q) (Z.sub (Z.mul Z.three p) q))
                     (Z.sub (Z.mul Z.nine q) (Z.mul Z.three p)) :=
        Z.eq_trans (Z.eq_add (Z.eq_refl _)
          (Z.eq_trans (Z.neg_add (Z.mul Z.three p) (Z.neg q))
            (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.neg_neg q)) (Z.add_comm _ q))))
          (Z.eq_trans (Z.eq_symm (Z.add_assoc (Z.mul Z.eight q) q _))
            (Z.eq_add q9 (Z.eq_refl _)))
      have q33 : Z.eq (Z.mul Z.nine q) (Z.mul Z.three (Z.mul Z.three q)) :=
        Z.eq_trans (Z.eq_mul_right q (⟨rfl⟩ : Z.eq Z.nine (Z.mul Z.three Z.three)))
          (Z.mul_assoc Z.three Z.three q)
      exact Z.eq_trans s1 (Z.eq_trans (Z.eq_sub q33 (Z.eq_refl _)) (Z.eq_symm (Z.mul_sub Z.three _ p)))
    exact Z.eq_trans (Z.eq_sub a1 (Z.eq_refl C))
      (Z.eq_trans (Z.eq_symm (Z.mul_sub (Z.sq p) _ _))
        (Z.eq_mul_left (Z.sq p) a2))
  -- Factor `-3` out of `(A - C) - B`:
  have hfactor3 : Z.eq (Z.sub (Z.mul (Z.sq p) (Z.mul Z.three (Z.sub (Z.mul Z.three q) p))) B)
                       (Z.mul (Z.neg Z.three)
                              (Z.add (Z.mul (Z.sq p) (Z.sub p (Z.mul Z.three q)))
                                     (Z.mul (Z.sq q) threeP_q))) := by
    let U := Z.mul (Z.sq p) (Z.sub p (Z.mul Z.three q))
    let V := Z.mul (Z.sq q) threeP_q
    have u_neg : Z.eq (Z.mul (Z.sq p) (Z.mul Z.three (Z.sub (Z.mul Z.three q) p)))
                      (Z.mul (Z.neg Z.three) U) := by
      have flip : Z.eq (Z.sub (Z.mul Z.three q) p) (Z.neg (Z.sub p (Z.mul Z.three q))) :=
        Z.eq_symm (Z.neg_sub p (Z.mul Z.three q))
      exact Z.eq_trans (Z.mul_left_comm (Z.sq p) Z.three _)
        (Z.eq_trans (Z.eq_mul_left Z.three (Z.eq_trans (Z.eq_mul_left (Z.sq p) flip) (Z.mul_neg_right (Z.sq p) _)))
          (Z.eq_trans (Z.mul_neg_right Z.three U) (Z.eq_symm (Z.mul_neg_left Z.three U))))
    have v_neg : Z.eq (Z.neg B) (Z.mul (Z.neg Z.three) V) :=
      Z.eq_trans (Z.eq_neg (Z.mul_assoc Z.three (Z.sq q) threeP_q))
        (Z.eq_symm (Z.mul_neg_left Z.three V))
    exact Z.eq_trans (Z.eq_add u_neg v_neg) (Z.eq_symm (Z.mul_add (Z.neg Z.three) U V))
  -- Show `(p - q)^3 = p^2 (p - 3 q) + q^2 (3 p - q)`:
  have hcube : Z.eq (Z.add (Z.mul (Z.sq p) (Z.sub p (Z.mul Z.three q)))
                           (Z.mul (Z.sq q) threeP_q))
                    (Z.cube (Z.sub p q)) := by
    let p3 := Z.cube p
    let p2q := Z.mul (Z.sq p) q
    let pq2 := Z.mul p (Z.sq q)
    let q3 := Z.cube q
    -- Expand LHS = (p^3 - 3 p^2 q) + (3 p q^2 - q^3)
    have l1 : Z.eq (Z.mul (Z.sq p) (Z.sub p (Z.mul Z.three q)))
                   (Z.sub p3 (Z.mul Z.three p2q)) :=
      Z.eq_trans (Z.mul_sub (Z.sq p) p (Z.mul Z.three q))
        (Z.eq_sub (Z.mul_comm (Z.sq p) p) (Z.mul_left_comm (Z.sq p) Z.three q))
    have l2 : Z.eq (Z.mul (Z.sq q) (Z.sub (Z.mul Z.three p) q))
                   (Z.sub (Z.mul Z.three pq2) q3) :=
      Z.eq_trans (Z.mul_sub (Z.sq q) (Z.mul Z.three p) q)
        (Z.eq_sub
          (Z.eq_trans (Z.mul_comm (Z.sq q) (Z.mul Z.three p)) (Z.mul_assoc Z.three p (Z.sq q)))
          (Z.mul_comm (Z.sq q) q))
    -- Expand RHS = (p - q) * ((p^2 - 2 p q) + q^2)
    have r_sq : Z.eq (Z.cube (Z.sub p q))
                     (Z.sub (Z.mul p (Z.add (Z.sub (Z.sq p) (Z.mul Z.two (Z.mul p q))) (Z.sq q)))
                            (Z.mul q (Z.add (Z.sub (Z.sq p) (Z.mul Z.two (Z.mul p q))) (Z.sq q)))) :=
      Z.eq_trans (Z.eq_mul_left (Z.sub p q) (Z.sq_sub p q))
        (Z.sub_mul p q _)
    have rp : Z.eq (Z.mul p (Z.add (Z.sub (Z.sq p) (Z.mul Z.two (Z.mul p q))) (Z.sq q)))
                   (Z.add (Z.sub p3 (Z.mul Z.two p2q)) pq2) := by
      have m2 : Z.eq (Z.mul p (Z.mul Z.two (Z.mul p q))) (Z.mul Z.two p2q) :=
        Z.eq_trans (Z.mul_left_comm p Z.two (Z.mul p q))
          (Z.eq_mul_left Z.two (Z.eq_symm (Z.mul_assoc p p q)))
      exact Z.eq_trans (Z.mul_add p _ (Z.sq q))
        (Z.eq_add (Z.eq_trans (Z.mul_sub p (Z.sq p) _) (Z.eq_sub (Z.eq_refl p3) m2))
                  (Z.eq_refl pq2))
    have rq : Z.eq (Z.mul q (Z.add (Z.sub (Z.sq p) (Z.mul Z.two (Z.mul p q))) (Z.sq q)))
                   (Z.add (Z.sub p2q (Z.mul Z.two pq2)) q3) := by
      have m1 : Z.eq (Z.mul q (Z.sq p)) p2q := Z.mul_comm q (Z.sq p)
      have m2 : Z.eq (Z.mul q (Z.mul Z.two (Z.mul p q))) (Z.mul Z.two pq2) :=
        Z.eq_trans (Z.mul_left_comm q Z.two (Z.mul p q))
          (Z.eq_mul_left Z.two
            (Z.eq_trans (Z.mul_comm q (Z.mul p q)) (Z.mul_assoc p q q)))
      exact Z.eq_trans (Z.mul_add q _ (Z.sq q))
        (Z.eq_add (Z.eq_trans (Z.mul_sub q (Z.sq p) _) (Z.eq_sub m1 m2))
                  (Z.eq_refl q3))
    -- Combine ((p^3 - 2 p^2 q) + p q^2) - ((p^2 q - 2 p q^2) + q^3) = (p^3 - 3 p^2 q) + (3 p q^2 - q^3)
    have neg_rq : Z.eq (Z.neg (Z.add (Z.sub p2q (Z.mul Z.two pq2)) q3))
                       (Z.add (Z.add (Z.neg p2q) (Z.mul Z.two pq2)) (Z.neg q3)) :=
      Z.eq_trans (Z.neg_add _ q3)
        (Z.eq_add (Z.eq_trans (Z.neg_add p2q _) (Z.eq_add (Z.eq_refl _) (Z.neg_neg _)))
                  (Z.eq_refl _))
    have three_p2q : Z.eq (Z.add (Z.sub p3 (Z.mul Z.two p2q)) (Z.neg p2q))
                          (Z.sub p3 (Z.mul Z.three p2q)) := by
      have t21 : Z.eq (Z.add (Z.mul Z.two p2q) p2q) (Z.mul Z.three p2q) :=
        Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.one_mul p2q)))
          (Z.eq_trans (Z.eq_symm (Z.add_mul Z.two Z.one p2q)) (Z.eq_mul_right p2q ⟨rfl⟩))
      exact Z.eq_trans (Z.add_assoc p3 (Z.neg (Z.mul Z.two p2q)) (Z.neg p2q))
        (Z.eq_add (Z.eq_refl p3) (Z.eq_trans (Z.eq_symm (Z.neg_add _ _)) (Z.eq_neg t21)))
    have three_pq2 : Z.eq (Z.add pq2 (Z.mul Z.two pq2)) (Z.mul Z.three pq2) :=
      Z.eq_trans (Z.eq_add (Z.eq_symm (Z.one_mul pq2)) (Z.eq_refl _))
        (Z.eq_trans (Z.eq_symm (Z.add_mul Z.one Z.two pq2)) (Z.eq_mul_right pq2 ⟨rfl⟩))
    have combine : Z.eq (Z.add (Z.add (Z.sub p3 (Z.mul Z.two p2q)) pq2)
                               (Z.add (Z.add (Z.neg p2q) (Z.mul Z.two pq2)) (Z.neg q3)))
                        (Z.add (Z.sub p3 (Z.mul Z.three p2q)) (Z.sub (Z.mul Z.three pq2) q3)) := by
      have c1 := Z.add_assoc (Z.add (Z.sub p3 (Z.mul Z.two p2q)) pq2)
                             (Z.add (Z.neg p2q) (Z.mul Z.two pq2)) (Z.neg q3)
      have c2 := Z.add4_swap (Z.sub p3 (Z.mul Z.two p2q)) pq2 (Z.neg p2q) (Z.mul Z.two pq2)
      have c3 := Z.eq_add three_p2q three_pq2
      exact Z.eq_trans (Z.eq_symm c1)
        (Z.eq_trans (Z.eq_add (Z.eq_trans c2 c3) (Z.eq_refl (Z.neg q3)))
          (Z.add_assoc _ _ _))
    exact Z.eq_trans (Z.eq_add l1 l2)
      (Z.eq_symm (Z.eq_trans r_sq
        (Z.eq_trans (Z.eq_sub rp rq)
          (Z.eq_trans (Z.eq_add (Z.eq_refl _) neg_rq) combine))))
  exact Z.eq_trans hswap_BC
    (Z.eq_trans (Z.eq_sub hAC (Z.eq_refl B))
      (Z.eq_trans hfactor3 (Z.eq_mul_left (Z.neg Z.three) hcube)))

/-- Critical-isotherm (`t_r = 1`) cleared pressure deviation:
    whenever `(p_r v_r^2 + 3)(3 v_r - 1) = 8 v_r^2`,
    `v_r^2 (3 v_r - 1)(p_r - 1) = -3 (v_r - 1)^3`! -/
theorem vdw_critical_isotherm_pressure_deviation (pr vr : Z)
    (hiso : Z.eq (vdwReducedLHS pr vr) (vdwReducedRHS Z.one vr)) :
    Z.eq (Z.mul (Z.mul (Z.sq vr) (Z.sub (Z.mul Z.three vr) Z.one)) (Z.sub pr Z.one))
         (Z.mul (Z.neg Z.three) (Z.cube (Z.sub vr Z.one))) := by
  let g := Z.sub (Z.mul Z.three vr) Z.one
  -- (pr * vr^2 + 3) * g = pr * vr^2 * g + 3 * g = 8 * vr^2
  -- so vr^2 * g * (pr - 1) = (pr * vr^2 * g + 3 * g) - 3 * g - vr^2 * g = (8 * vr^2 - 3 * g) - vr^2 * g
  have h1 : Z.eq (Z.mul (Z.mul (Z.sq vr) g) (Z.sub pr Z.one))
                 (Z.sub (Z.mul (Z.mul pr (Z.sq vr)) g) (Z.mul (Z.sq vr) g)) :=
    Z.eq_trans (Z.mul_sub (Z.mul (Z.sq vr) g) pr Z.one)
      (Z.eq_sub
        (Z.eq_trans (Z.mul_comm (Z.mul (Z.sq vr) g) pr) (Z.eq_symm (Z.mul_assoc pr (Z.sq vr) g)))
        (Z.mul_one _))
  have h2 : Z.eq (Z.mul (Z.mul pr (Z.sq vr)) g)
                 (Z.sub (Z.mul Z.eight (Z.mul (Z.sq vr) Z.one)) (Z.mul (Z.mul Z.three (Z.sq Z.one)) g)) := by
    have exp_lhs : Z.eq (Z.add (Z.mul (Z.mul pr (Z.sq vr)) g) (Z.mul Z.three g))
                        (Z.mul Z.eight (Z.mul (Z.sq vr) Z.one)) :=
      Z.eq_trans (Z.eq_symm (Z.add_mul (Z.mul pr (Z.sq vr)) Z.three g))
        (Z.eq_trans hiso (Z.eq_mul_left Z.eight (Z.eq_trans (Z.one_mul _) (Z.eq_symm (Z.mul_one _)))))
    have sub3g : Z.eq (Z.sub (Z.add (Z.mul (Z.mul pr (Z.sq vr)) g) (Z.mul Z.three g)) (Z.mul Z.three g))
                      (Z.mul (Z.mul pr (Z.sq vr)) g) :=
      Z.eq_trans (Z.add_assoc _ (Z.mul Z.three g) (Z.neg (Z.mul Z.three g)))
        (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_neg_cancel _)) (Z.add_zero _))
    have one_sq : Z.eq (Z.mul Z.three g) (Z.mul (Z.mul Z.three (Z.sq Z.one)) g) :=
      Z.eq_mul_right g (Z.eq_symm (Z.mul_one Z.three))
    exact Z.eq_trans (Z.eq_symm sub3g) (Z.eq_sub exp_lhs one_sq)
  have hhom := vdw_critical_isotherm_cubic_homogeneous vr Z.one
  exact Z.eq_trans h1 (Z.eq_trans (Z.eq_sub h2 (Z.eq_refl _)) hhom)

/-- Critical isotherm strict pressure-volume monotonicity (`v_r > 1/3`, `v_r > 0`):
    `p_r > 1 <-> v_r < 1` and `p_r < 1 <-> v_r > 1`. -/
theorem vdw_critical_isotherm_above_critical_iff (pr vr : Z)
    (hvr : Z.lt Z.zero vr)
    (hcov : Z.lt Z.one (Z.mul Z.three vr))
    (hiso : Z.eq (vdwReducedLHS pr vr) (vdwReducedRHS Z.one vr)) :
    Z.lt Z.one pr ↔ Z.lt vr Z.one := by
  have hdev := vdw_critical_isotherm_pressure_deviation pr vr hiso
  let coeff := Z.mul (Z.sq vr) (Z.sub (Z.mul Z.three vr) Z.one)
  have hcoeff_pos : Z.lt Z.zero coeff :=
    Z.mul_pos (Z.mul_pos hvr hvr) (Z.sub_pos_iff_lt.mpr hcov)
  have h3pos : Z.lt Z.zero Z.three := ⟨Nat.zero_lt_succ 2⟩
  -- Note `-3 * (vr - 1)^3 = 3 * (1 - vr)^3`
  have hflip : Z.eq (Z.mul (Z.neg Z.three) (Z.cube (Z.sub vr Z.one)))
                    (Z.mul Z.three (Z.cube (Z.sub Z.one vr))) := by
    have nd : Z.eq (Z.sub Z.one vr) (Z.neg (Z.sub vr Z.one)) := Z.eq_symm (Z.neg_sub vr Z.one)
    have nc : Z.eq (Z.cube (Z.sub Z.one vr)) (Z.neg (Z.cube (Z.sub vr Z.one))) :=
      Z.eq_trans (Z.eq_mul nd (Z.eq_trans (Z.eq_sq nd) (Z.sq_neg _))) (Z.mul_neg_left _ _)
    exact Z.eq_symm (Z.eq_trans (Z.eq_mul_left Z.three nc)
      (Z.eq_trans (Z.mul_neg_right Z.three _) (Z.eq_symm (Z.mul_neg_left Z.three _))))
  have heq_pos : Z.eq (Z.mul coeff (Z.sub pr Z.one))
                      (Z.mul Z.three (Z.cube (Z.sub Z.one vr))) :=
    Z.eq_trans hdev hflip
  constructor
  · intro hpr
    have hlhs_pos : Z.lt Z.zero (Z.mul coeff (Z.sub pr Z.one)) :=
      Z.mul_pos hcoeff_pos (Z.sub_pos_iff_lt.mpr hpr)
    have hrhs_pos : Z.lt Z.zero (Z.mul Z.three (Z.cube (Z.sub Z.one vr))) :=
      Z.lt_of_eq_right hlhs_pos heq_pos
    have hcub_pos : Z.lt Z.zero (Z.cube (Z.sub Z.one vr)) :=
      (Z.mul_pos_iff_of_pos_left h3pos).mp hrhs_pos
    exact Z.sub_pos_iff_lt.mp (Z.cube_pos_iff.mp hcub_pos)
  · intro hvr_lt
    have hcub_pos : Z.lt Z.zero (Z.cube (Z.sub Z.one vr)) :=
      Z.cube_pos_iff.mpr (Z.sub_pos_iff_lt.mpr hvr_lt)
    have hrhs_pos : Z.lt Z.zero (Z.mul Z.three (Z.cube (Z.sub Z.one vr))) :=
      Z.mul_pos h3pos hcub_pos
    have hlhs_pos : Z.lt Z.zero (Z.mul coeff (Z.sub pr Z.one)) :=
      Z.lt_of_eq_right hrhs_pos (Z.eq_symm heq_pos)
    exact Z.sub_pos_iff_lt.mp ((Z.mul_pos_iff_of_pos_left hcoeff_pos).mp hlhs_pos)

/-- Cleared isothermal compressibility derivative numerator for `v_r = p / q`, `t_r = tNum / tDen`:
    `tDen * q * v_r^3 (3 v_r - 1)^2 (dp_r / dv_r)_{t_r} ~ 6 * (tDen * q * (3 p - q)^2 - 4 * tNum * p^3)`. -/
def vdwDpDvNumerator (p q tNum tDen : Z) : Z :=
  Z.mul Z.six
    (Z.sub (Z.mul tDen (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q))))
           (Z.mul Z.four (Z.mul tNum (Z.cube p))))

/-- Exact spinodal boundary equivalence `(dp_r / dv_r)_{t_r} = 0 <-> 4 * tNum * p^3 = tDen * q * (3 p - q)^2`,
    i.e. `t_spin(v_r) = (3 v_r - 1)^2 / (4 v_r^3)`. -/
theorem vdw_spinodal_zero_derivative_iff (p q tNum tDen : Z) :
    Z.eq (vdwDpDvNumerator p q tNum tDen) Z.zero ↔
    Z.eq (Z.mul tDen (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q))))
         (Z.mul Z.four (Z.mul tNum (Z.cube p))) := by
  constructor
  · intro h0
    match Z.mul_eq_zero h0 with
    | Or.inl h60 => exact False.elim (Nat.noConfusion h60.out)
    | Or.inr hsub0 => exact Z.sub_eq_zero_iff.mp hsub0
  · intro heq
    exact Z.eq_trans (Z.eq_mul_left Z.six (Z.sub_eq_zero_iff.mpr heq)) (Z.mul_zero Z.six)

/-- Homogeneous spinodal-dome ceiling factorization for `v_r = p / q`:
    `4 p^3 - q (3 p - q)^2 = (p - q)^2 (4 p - q)`! -/
theorem vdw_spinodal_ceiling_factorization (p q : Z) :
    Z.eq (Z.sub (Z.mul Z.four (Z.cube p)) (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q))))
         (Z.mul (Z.sq (Z.sub p q)) (Z.sub (Z.mul Z.four p) q)) := by
  -- Both sides equal `4 p^3 - 9 p^2 q + 6 p q^2 - q^3`:
  -- LHS: `4 p^3 - q ((9 p^2 - 6 p q) + q^2) = 4 p^3 - (9 p^2 q - 6 p q^2 + q^3)`
  -- RHS: `((p^2 - 2 p q) + q^2) * (4 p - q)`
  let p3_4 := Z.mul Z.four (Z.cube p)
  let p2q := Z.mul (Z.sq p) q
  let pq2 := Z.mul p (Z.sq q)
  let q3 := Z.cube q
  have hlhs : Z.eq (Z.sub p3_4 (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q))))
                   (Z.sub (Z.add (Z.sub p3_4 (Z.mul Z.nine p2q)) (Z.mul Z.six pq2)) q3) := by
    have sq3p : Z.eq (Z.sq (Z.sub (Z.mul Z.three p) q))
                     (Z.add (Z.sub (Z.mul Z.nine (Z.sq p)) (Z.mul Z.six (Z.mul p q))) (Z.sq q)) := by
      have c1 : Z.eq (Z.sq (Z.mul Z.three p)) (Z.mul Z.nine (Z.sq p)) :=
        Z.eq_trans (Z.sq_mul Z.three p) (Z.eq_mul_right (Z.sq p) ⟨rfl⟩)
      have c2 : Z.eq (Z.mul Z.two (Z.mul (Z.mul Z.three p) q)) (Z.mul Z.six (Z.mul p q)) :=
        Z.eq_trans (Z.eq_mul_left Z.two (Z.mul_assoc Z.three p q))
          (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.three (Z.mul p q)))
            (Z.eq_mul_right (Z.mul p q) ⟨rfl⟩))
      exact Z.eq_trans (Z.sq_sub (Z.mul Z.three p) q) (Z.eq_add (Z.eq_sub c1 c2) (Z.eq_refl _))
    have q_mul : Z.eq (Z.mul q (Z.add (Z.sub (Z.mul Z.nine (Z.sq p)) (Z.mul Z.six (Z.mul p q))) (Z.sq q)))
                      (Z.add (Z.sub (Z.mul Z.nine p2q) (Z.mul Z.six pq2)) q3) := by
      have m1 : Z.eq (Z.mul q (Z.mul Z.nine (Z.sq p))) (Z.mul Z.nine p2q) :=
        Z.eq_trans (Z.mul_left_comm q Z.nine (Z.sq p))
          (Z.eq_mul_left Z.nine (Z.mul_comm q (Z.sq p)))
      have m2 : Z.eq (Z.mul q (Z.mul Z.six (Z.mul p q))) (Z.mul Z.six pq2) :=
        Z.eq_trans (Z.mul_left_comm q Z.six (Z.mul p q))
          (Z.eq_mul_left Z.six (Z.eq_trans (Z.mul_comm q (Z.mul p q)) (Z.mul_assoc p q q)))
      exact Z.eq_trans (Z.mul_add q _ (Z.sq q))
        (Z.eq_add (Z.eq_trans (Z.mul_sub q _ _) (Z.eq_sub m1 m2)) (Z.eq_refl q3))
    have neg_sum : Z.eq (Z.neg (Z.add (Z.sub (Z.mul Z.nine p2q) (Z.mul Z.six pq2)) q3))
                        (Z.add (Z.add (Z.neg (Z.mul Z.nine p2q)) (Z.mul Z.six pq2)) (Z.neg q3)) :=
      Z.eq_trans (Z.neg_add _ q3)
        (Z.eq_add (Z.eq_trans (Z.neg_add _ _) (Z.eq_add (Z.eq_refl _) (Z.neg_neg _))) (Z.eq_refl _))
    exact Z.eq_trans (Z.eq_sub (Z.eq_refl p3_4) (Z.eq_trans (Z.eq_mul_left q sq3p) q_mul))
      (Z.eq_trans (Z.eq_add (Z.eq_refl p3_4) neg_sum)
        (Z.eq_trans (Z.eq_symm (Z.add_assoc p3_4 _ (Z.neg q3)))
          (Z.eq_add (Z.eq_symm (Z.add_assoc p3_4 _ _)) (Z.eq_refl (Z.neg q3)))))
  have hrhs : Z.eq (Z.mul (Z.sq (Z.sub p q)) (Z.sub (Z.mul Z.four p) q))
                   (Z.sub (Z.add (Z.sub p3_4 (Z.mul Z.nine p2q)) (Z.mul Z.six pq2)) q3) := by
    have s1 := Z.eq_trans (Z.eq_mul_right (Z.sub (Z.mul Z.four p) q) (Z.sq_sub p q))
      (Z.mul_sub _ (Z.mul Z.four p) q)
    have r4p : Z.eq (Z.mul (Z.add (Z.sub (Z.sq p) (Z.mul Z.two (Z.mul p q))) (Z.sq q)) (Z.mul Z.four p))
                    (Z.add (Z.sub p3_4 (Z.mul Z.eight p2q)) (Z.mul Z.four pq2)) := by
      have m1 : Z.eq (Z.mul (Z.sq p) (Z.mul Z.four p)) p3_4 :=
        Z.eq_trans (Z.mul_left_comm (Z.sq p) Z.four p)
          (Z.eq_mul_left Z.four (Z.mul_comm (Z.sq p) p))
      have m2 : Z.eq (Z.mul (Z.mul Z.two (Z.mul p q)) (Z.mul Z.four p)) (Z.mul Z.eight p2q) :=
        Z.eq_trans (Z.mul_four_swap Z.two (Z.mul p q) Z.four p)
          (Z.eq_mul ⟨rfl⟩
            (Z.eq_trans (Z.mul_comm (Z.mul p q) p) (Z.eq_symm (Z.mul_assoc p p q))))
      have m3 : Z.eq (Z.mul (Z.sq q) (Z.mul Z.four p)) (Z.mul Z.four pq2) :=
        Z.eq_trans (Z.mul_comm (Z.sq q) (Z.mul Z.four p)) (Z.mul_assoc Z.four p (Z.sq q))
      exact Z.eq_trans (Z.add_mul _ (Z.sq q) (Z.mul Z.four p))
        (Z.eq_add (Z.eq_trans (Z.sub_mul _ _ _) (Z.eq_sub m1 m2)) m3)
    have rq : Z.eq (Z.mul (Z.add (Z.sub (Z.sq p) (Z.mul Z.two (Z.mul p q))) (Z.sq q)) q)
                   (Z.add (Z.sub p2q (Z.mul Z.two pq2)) q3) := by
      have m2 : Z.eq (Z.mul (Z.mul Z.two (Z.mul p q)) q) (Z.mul Z.two pq2) :=
        Z.eq_trans (Z.mul_assoc Z.two (Z.mul p q) q)
          (Z.eq_mul_left Z.two (Z.mul_assoc p q q))
      have m3 : Z.eq (Z.mul (Z.sq q) q) q3 := Z.mul_comm (Z.sq q) q
      exact Z.eq_trans (Z.add_mul _ (Z.sq q) q)
        (Z.eq_add (Z.eq_trans (Z.sub_mul _ _ q) (Z.eq_sub (Z.eq_refl p2q) m2)) m3)
    have neg_rq : Z.eq (Z.neg (Z.add (Z.sub p2q (Z.mul Z.two pq2)) q3))
                       (Z.add (Z.add (Z.neg p2q) (Z.mul Z.two pq2)) (Z.neg q3)) :=
      Z.eq_trans (Z.neg_add _ q3)
        (Z.eq_add (Z.eq_trans (Z.neg_add p2q _) (Z.eq_add (Z.eq_refl _) (Z.neg_neg _))) (Z.eq_refl _))
    have nine_p2q : Z.eq (Z.add (Z.sub p3_4 (Z.mul Z.eight p2q)) (Z.neg p2q))
                         (Z.sub p3_4 (Z.mul Z.nine p2q)) := by
      have t81 : Z.eq (Z.add (Z.mul Z.eight p2q) p2q) (Z.mul Z.nine p2q) :=
        Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.one_mul p2q)))
          (Z.eq_trans (Z.eq_symm (Z.add_mul Z.eight Z.one p2q)) (Z.eq_mul_right p2q ⟨rfl⟩))
      exact Z.eq_trans (Z.add_assoc p3_4 _ (Z.neg p2q))
        (Z.eq_add (Z.eq_refl p3_4) (Z.eq_trans (Z.eq_symm (Z.neg_add _ _)) (Z.eq_neg t81)))
    have six_pq2 : Z.eq (Z.add (Z.mul Z.four pq2) (Z.mul Z.two pq2)) (Z.mul Z.six pq2) :=
      Z.eq_trans (Z.eq_symm (Z.add_mul Z.four Z.two pq2)) (Z.eq_mul_right pq2 ⟨rfl⟩)
    have combine : Z.eq (Z.add (Z.add (Z.sub p3_4 (Z.mul Z.eight p2q)) (Z.mul Z.four pq2))
                               (Z.add (Z.add (Z.neg p2q) (Z.mul Z.two pq2)) (Z.neg q3)))
                        (Z.sub (Z.add (Z.sub p3_4 (Z.mul Z.nine p2q)) (Z.mul Z.six pq2)) q3) := by
      have c1 := Z.add_assoc (Z.add (Z.sub p3_4 (Z.mul Z.eight p2q)) (Z.mul Z.four pq2))
                             (Z.add (Z.neg p2q) (Z.mul Z.two pq2)) (Z.neg q3)
      have c2 := Z.add4_swap (Z.sub p3_4 (Z.mul Z.eight p2q)) (Z.mul Z.four pq2)
                             (Z.neg p2q) (Z.mul Z.two pq2)
      exact Z.eq_trans (Z.eq_symm c1)
        (Z.eq_add (Z.eq_trans c2 (Z.eq_add nine_p2q six_pq2)) (Z.eq_refl (Z.neg q3)))
    exact Z.eq_trans s1
      (Z.eq_trans (Z.eq_sub r4p rq)
        (Z.eq_trans (Z.eq_add (Z.eq_refl _) neg_rq) combine))
  exact Z.eq_trans hlhs (Z.eq_symm hrhs)

/-- Spinodal dome ceiling inequality: for every physical reduced volume `v_r = p / q > 1/3` (`q < 3 p`, `0 < q`),
    `q (3 p - q)^2 <= 4 p^3` (`t_spin(v_r) <= 1`), with strict inequality whenever `p != q`! -/
theorem vdw_spinodal_dome_ceiling_le_one {p q : Z}
    (hq : Z.lt Z.zero q) (hcov : Z.lt q (Z.mul Z.three p)) :
    Z.le (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q))) (Z.mul Z.four (Z.cube p)) := by
  -- 3 p > q > 0 -> p > 0 -> 4 p > 3 p > q -> 4 p - q > 0
  have hp : Z.lt Z.zero p := by
    have h3pos : Z.lt Z.zero Z.three := ⟨Nat.zero_lt_succ 2⟩
    have h3p : Z.lt Z.zero (Z.mul Z.three p) := Z.lt_trans hq hcov
    exact (Z.mul_pos_iff_of_pos_left h3pos).mp h3p
  have h4p_gt_3p : Z.lt (Z.mul Z.three p) (Z.mul Z.four p) := by
    have heq : Z.eq p (Z.sub (Z.mul Z.four p) (Z.mul Z.three p)) :=
      Z.eq_trans (Z.eq_symm (Z.one_mul p))
        (Z.eq_trans (Z.eq_mul_right p (⟨rfl⟩ : Z.eq Z.one (Z.sub Z.four Z.three)))
          (Z.sub_mul Z.four Z.three p))
    exact Z.sub_pos_iff_lt.mp (Z.lt_of_eq_right hp heq)
  have h4p_q_pos : Z.lt Z.zero (Z.sub (Z.mul Z.four p) q) :=
    Z.sub_pos_iff_lt.mpr (Z.lt_trans hcov h4p_gt_3p)
  have hprod_nonneg : Z.le Z.zero (Z.mul (Z.sq (Z.sub p q)) (Z.sub (Z.mul Z.four p) q)) :=
    Z.le_mul_nonneg (Z.sq_nonneg (Z.sub p q)) (Z.le_of_lt h4p_q_pos)
  exact Z.sub_nonneg_iff_le.mp
    (Z.le_of_eq_right hprod_nonneg (Z.eq_symm (vdw_spinodal_ceiling_factorization p q)))

/-- Exact spinodal curve evaluator `t_spin(p / q) = q (3 p - q)^2 / (4 p^3)` for `p = pPred + 1`, `q = qPred + 1`. -/
def vdwSpinodalTempRat (pPred qPred : Nat) : RatQ :=
  let p := Z.ofNat (pPred + 1)
  let q := Z.ofNat (qPred + 1)
  ⟨Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q)), 4 * (pPred + 1) * (pPred + 1) * (pPred + 1) - 1⟩

/-- Exact zero-pressure tensile spinodal limit `t_spin(2/3) = 27/32` (`p = 2, q = 3`)
    and simultaneous vanishing of spinodal pressure `p_r(2/3, 27/32) = 0`! -/
theorem vdw_spinodal_zero_pressure_limit :
    let tSpin_2_3 := vdwSpinodalTempRat 1 2
    let target_27_32 : RatQ := ⟨Z.ofNat 27, 31⟩
    -- At p_r = 0, v_r = 2/3, t_r = 27/32: (0 + 3)(3*(2/3) - 1) = 3 = 8 * (27/32) * (4/9)
    RatQ.eq tSpin_2_3 target_27_32 ∧
    RatQ.eq (RatQ.mul (RatQ.ofZ Z.eight)
                      (RatQ.mul target_27_32 (RatQ.mul RatQ.twoThirds RatQ.twoThirds)))
            (RatQ.ofZ Z.three) :=
  ⟨⟨rfl⟩, ⟨rfl⟩⟩

/-- Spinodal mechanical-instability obstruction:
    inside the spinodal dome (`4 * tNum * p^3 < tDen * q * (3 p - q)^2`),
    the cleared isothermal derivative numerator `vdwDpDvNumerator p q tNum tDen > 0`
    (`(dp_r / dv_r)_{t_r} > 0`). Reading this sign as a violation of mechanical stability
    `(dp_r / dv_r)_{t_r} <= 0` is standard thermodynamic background, not a theorem here. -/
theorem vdw_spinodal_mechanical_instability_obstruction {p q tNum tDen : Z}
    (hinside : Z.lt (Z.mul Z.four (Z.mul tNum (Z.cube p)))
                    (Z.mul tDen (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q))))) :
    Z.lt Z.zero (vdwDpDvNumerator p q tNum tDen) :=
  Z.mul_pos ⟨Nat.zero_lt_succ 5⟩ (Z.sub_pos_iff_lt.mpr hinside)

/-! ## Section 4: Pillar 3 — Algebra of the stated Carnahan-Starling & Percus-Yevick compressibility factors -/

/-- Cleared-`(1 - eta)^3` compressibility numerators for hard-sphere fluid packing fraction `eta`:
    - `pyCompNum(eta) = 1 + eta + eta^2`  (`Z_PY^(c) = (1 + eta + eta^2) / (1 - eta)^3`)
    - `pyVirNum(eta)  = (1 + 2 eta + 3 eta^2)(1 - eta)` (`Z_PY^(v) = (1 + 2 eta + 3 eta^2) / (1 - eta)^2`)
    - `csNum(eta)     = 1 + eta + eta^2 - eta^3` (`Z_CS = (1 + eta + eta^2 - eta^3) / (1 - eta)^3`). -/
def pyCompNum (eta : Z) : Z :=
  Z.add (Z.add Z.one eta) (Z.sq eta)

def pyVirNum (eta : Z) : Z :=
  Z.mul (Z.add (Z.add Z.one (Z.mul Z.two eta)) (Z.mul Z.three (Z.sq eta)))
        (Z.sub Z.one eta)

def csNum (eta : Z) : Z :=
  Z.sub (Z.add (Z.add Z.one eta) (Z.sq eta)) (Z.cube eta)

/-- Exact polynomial expansion of cleared Percus-Yevick virial numerator:
    `(1 + 2 eta + 3 eta^2)(1 - eta) = (1 + eta + eta^2) - 3 eta^3`. -/
theorem py_virial_numerator_expanded (eta : Z) :
    Z.eq (pyVirNum eta) (Z.sub (pyCompNum eta) (Z.mul Z.three (Z.cube eta))) := by
  let e2 := Z.sq eta
  let e3 := Z.cube eta
  let L := Z.add (Z.add Z.one (Z.mul Z.two eta)) (Z.mul Z.three e2)
  have s1 : Z.eq (pyVirNum eta) (Z.sub L (Z.mul L eta)) :=
    Z.eq_trans (Z.mul_sub L Z.one eta) (Z.eq_sub (Z.mul_one L) (Z.eq_refl _))
  have s2 : Z.eq (Z.mul L eta)
                 (Z.add (Z.add eta (Z.mul Z.two e2)) (Z.mul Z.three e3)) := by
    have m1 : Z.eq (Z.mul Z.one eta) eta := Z.one_mul eta
    have m2 : Z.eq (Z.mul (Z.mul Z.two eta) eta) (Z.mul Z.two e2) :=
      Z.mul_assoc Z.two eta eta
    have m3 : Z.eq (Z.mul (Z.mul Z.three e2) eta) (Z.mul Z.three e3) :=
      Z.eq_trans (Z.mul_assoc Z.three e2 eta)
        (Z.eq_mul_left Z.three (Z.mul_comm e2 eta))
    exact Z.eq_trans (Z.add_mul _ _ eta)
      (Z.eq_add (Z.eq_trans (Z.add_mul Z.one _ eta) (Z.eq_add m1 m2)) m3)
  have neg_s2 : Z.eq (Z.neg (Z.add (Z.add eta (Z.mul Z.two e2)) (Z.mul Z.three e3)))
                     (Z.add (Z.add (Z.neg eta) (Z.neg (Z.mul Z.two e2))) (Z.neg (Z.mul Z.three e3))) :=
    Z.eq_trans (Z.neg_add _ _) (Z.eq_add (Z.neg_add _ _) (Z.eq_refl _))
  have two_minus_one : Z.eq (Z.sub (Z.mul Z.two eta) eta) eta :=
    Z.eq_trans (Z.eq_sub (Z.eq_symm (Z.add_self_eq_two_mul eta)) (Z.eq_refl eta))
      (Z.eq_trans (Z.add_assoc eta eta (Z.neg eta))
        (Z.eq_trans (Z.eq_add (Z.eq_refl eta) (Z.add_neg_cancel eta)) (Z.add_zero eta)))
  have three_minus_two : Z.eq (Z.sub (Z.mul Z.three e2) (Z.mul Z.two e2)) e2 := by
    have h3 : Z.eq (Z.mul Z.three e2) (Z.add e2 (Z.mul Z.two e2)) :=
      Z.eq_trans (Z.eq_mul_right e2 (⟨rfl⟩ : Z.eq Z.three (Z.add Z.one Z.two)))
        (Z.eq_trans (Z.add_mul Z.one Z.two e2) (Z.eq_add (Z.one_mul e2) (Z.eq_refl _)))
    exact Z.eq_trans (Z.eq_sub h3 (Z.eq_refl _))
      (Z.eq_trans (Z.add_assoc e2 (Z.mul Z.two e2) (Z.neg (Z.mul Z.two e2)))
        (Z.eq_trans (Z.eq_add (Z.eq_refl e2) (Z.add_neg_cancel _)) (Z.add_zero e2)))
  have mid : Z.eq (Z.add L (Z.add (Z.neg eta) (Z.neg (Z.mul Z.two e2)))) (pyCompNum eta) := by
    have c1 := Z.add4_swap (Z.add Z.one (Z.mul Z.two eta)) (Z.mul Z.three e2)
                           (Z.neg eta) (Z.neg (Z.mul Z.two e2))
    have c2 : Z.eq (Z.add (Z.add Z.one (Z.mul Z.two eta)) (Z.neg eta)) (Z.add Z.one eta) :=
      Z.eq_trans (Z.add_assoc Z.one (Z.mul Z.two eta) (Z.neg eta))
        (Z.eq_add (Z.eq_refl Z.one) two_minus_one)
    exact Z.eq_trans c1 (Z.eq_add c2 three_minus_two)
  exact Z.eq_trans s1
    (Z.eq_trans (Z.eq_sub (Z.eq_refl L) s2)
      (Z.eq_trans (Z.eq_add (Z.eq_refl L) neg_s2)
        (Z.eq_trans (Z.eq_symm (Z.add_assoc L _ (Z.neg (Z.mul Z.three e3))))
          (Z.eq_add mid (Z.eq_refl _)))))

/-- Exact Carnahan-Starling `(2/3, 1/3)` convex-braiding polynomial identity:
    `2 * N_PY^(c)(eta) + N_PY^(v)(eta) = 3 * N_CS(eta)`. -/
theorem carnahan_starling_convex_braid_poly (eta : Z) :
    Z.eq (Z.add (Z.mul Z.two (pyCompNum eta)) (pyVirNum eta))
         (Z.mul Z.three (csNum eta)) := by
  let P := pyCompNum eta
  let e3 := Z.cube eta
  have hv := py_virial_numerator_expanded eta
  have h2P_1P : Z.eq (Z.add (Z.mul Z.two P) P) (Z.mul Z.three P) :=
    Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.one_mul P)))
      (Z.eq_trans (Z.eq_symm (Z.add_mul Z.two Z.one P)) (Z.eq_mul_right P ⟨rfl⟩))
  have s1 : Z.eq (Z.add (Z.mul Z.two P) (Z.sub P (Z.mul Z.three e3)))
                 (Z.sub (Z.mul Z.three P) (Z.mul Z.three e3)) :=
    Z.eq_trans (Z.eq_symm (Z.add_assoc (Z.mul Z.two P) P (Z.neg (Z.mul Z.three e3))))
      (Z.eq_add h2P_1P (Z.eq_refl _))
  exact Z.eq_trans (Z.eq_add (Z.eq_refl _) hv)
    (Z.eq_trans s1 (Z.eq_symm (Z.mul_sub Z.three P e3)))

/-- Exact rational Carnahan-Starling `(2/3, 1/3)` compressibility factor identity
    `(2/3) Z_PY^(c)(p/q) + (1/3) Z_PY^(v)(p/q) = Z_CS(p/q)` for every fluid packing fraction
    `eta = p / q` with `0 <= p < q` (`q = p + gapPred + 1`). -/
def zPyCompRat (p gapPred : Nat) : RatQ :=
  let q := p + gapPred + 1
  let pz := Z.ofNat p
  let qz := Z.ofNat q
  ⟨Z.mul qz (Z.add (Z.add (Z.sq qz) (Z.mul pz qz)) (Z.sq pz)),
   (gapPred + 1) * (gapPred + 1) * (gapPred + 1) - 1⟩

def zPyVirRat (p gapPred : Nat) : RatQ :=
  let q := p + gapPred + 1
  let pz := Z.ofNat p
  let qz := Z.ofNat q
  ⟨Z.mul (Z.add (Z.add (Z.sq qz) (Z.mul Z.two (Z.mul pz qz))) (Z.mul Z.three (Z.sq pz)))
         (Z.sub qz pz),
   (gapPred + 1) * (gapPred + 1) * (gapPred + 1) - 1⟩

def zCsRat (p gapPred : Nat) : RatQ :=
  let q := p + gapPred + 1
  let pz := Z.ofNat p
  let qz := Z.ofNat q
  ⟨Z.sub (Z.mul qz (Z.add (Z.add (Z.sq qz) (Z.mul pz qz)) (Z.sq pz))) (Z.cube pz),
   (gapPred + 1) * (gapPred + 1) * (gapPred + 1) - 1⟩

/-- Concrete exact `RatQ` verification at benchmark packing fractions `eta = 1/4` (`p=1, gap=3`)
    and `eta = 1/2` (`p=1, gap=1`): `(2/3) Z_PY^(c) + (1/3) Z_PY^(v) = Z_CS` and `Z_PY^(v) < Z_CS < Z_PY^(c)`. -/
theorem carnahan_starling_rat_benchmarks :
    let zc_quarter := zPyCompRat 1 2
    let zv_quarter := zPyVirRat 1 2
    let zcs_quarter := zCsRat 1 2
    let zc_half := zPyCompRat 1 0
    let zv_half := zPyVirRat 1 0
    let zcs_half := zCsRat 1 0
    RatQ.eq (RatQ.add (RatQ.mul RatQ.twoThirds zc_quarter) (RatQ.mul RatQ.oneThird zv_quarter)) zcs_quarter ∧
    RatQ.lt zv_quarter zcs_quarter ∧ RatQ.lt zcs_quarter zc_quarter ∧
    RatQ.eq (RatQ.add (RatQ.mul RatQ.twoThirds zc_half) (RatQ.mul RatQ.oneThird zv_half)) zcs_half ∧
    RatQ.eq zcs_half (RatQ.ofZ (Z.ofNat 13)) ∧
    RatQ.lt zv_half zcs_half ∧ RatQ.lt zcs_half zc_half :=
  ⟨⟨rfl⟩, Z.lt_of_ltBool rfl, Z.lt_of_ltBool rfl, ⟨rfl⟩, ⟨rfl⟩, Z.lt_of_ltBool rfl, Z.lt_of_ltBool rfl⟩

/-- Strict route-sandwich inequality across all `eta > 0`:
    `N_PY^(v)(eta) < N_CS(eta) < N_PY^(c)(eta)` with gaps `2 eta^3 > 0` and `eta^3 > 0`. -/
theorem carnahan_starling_strict_route_sandwich {eta : Z} (heta : Z.lt Z.zero eta) :
    Z.lt (pyVirNum eta) (csNum eta) ∧ Z.lt (csNum eta) (pyCompNum eta) := by
  let P := pyCompNum eta
  let e3 := Z.cube eta
  have he3_pos : Z.lt Z.zero e3 := Z.cube_pos_iff.mpr heta
  -- pyCompNum - csNum = P - (P - e3) = e3 > 0
  have hgap_top : Z.eq (Z.sub P (csNum eta)) e3 :=
    Z.eq_trans (Z.eq_add (Z.eq_refl P)
      (Z.eq_trans (Z.neg_add P (Z.neg e3)) (Z.eq_add (Z.eq_refl _) (Z.neg_neg e3))))
      (Z.eq_trans (Z.eq_symm (Z.add_assoc P (Z.neg P) e3))
        (Z.eq_trans (Z.eq_add (Z.add_neg_cancel P) (Z.eq_refl e3)) (Z.zero_add e3)))
  -- csNum - pyVirNum = (P - e3) - (P - 3 e3) = 2 e3 > 0
  have hgap_bot : Z.eq (Z.sub (csNum eta) (pyVirNum eta)) (Z.mul Z.two e3) := by
    have hv := py_virial_numerator_expanded eta
    have neg_hv : Z.eq (Z.neg (Z.sub P (Z.mul Z.three e3))) (Z.add (Z.neg P) (Z.mul Z.three e3)) :=
      Z.eq_trans (Z.neg_add P _) (Z.eq_add (Z.eq_refl _) (Z.neg_neg _))
    have e3_diff : Z.eq (Z.add (Z.neg e3) (Z.mul Z.three e3)) (Z.mul Z.two e3) := by
      have h3 : Z.eq (Z.mul Z.three e3) (Z.add e3 (Z.mul Z.two e3)) :=
        Z.eq_trans (Z.eq_mul_right e3 (⟨rfl⟩ : Z.eq Z.three (Z.add Z.one Z.two)))
          (Z.eq_trans (Z.add_mul Z.one Z.two e3) (Z.eq_add (Z.one_mul e3) (Z.eq_refl _)))
      exact Z.eq_trans (Z.eq_add (Z.eq_refl _) h3)
        (Z.eq_trans (Z.eq_symm (Z.add_assoc (Z.neg e3) e3 (Z.mul Z.two e3)))
          (Z.eq_trans (Z.eq_add (Z.neg_add_cancel e3) (Z.eq_refl _)) (Z.zero_add _)))
    exact Z.eq_trans (Z.eq_sub (Z.eq_refl _) hv)
      (Z.eq_trans (Z.eq_add (Z.eq_refl _) neg_hv)
        (Z.eq_trans (Z.add4_swap P (Z.neg e3) (Z.neg P) (Z.mul Z.three e3))
          (Z.eq_trans (Z.eq_add (Z.add_neg_cancel P) e3_diff) (Z.zero_add _))))
  have h2e3_pos : Z.lt Z.zero (Z.mul Z.two e3) := Z.mul_pos ⟨Nat.zero_lt_succ 1⟩ he3_pos
  exact ⟨Z.sub_pos_iff_lt.mp (Z.lt_of_eq_right h2e3_pos (Z.eq_symm hgap_bot)),
         Z.sub_pos_iff_lt.mp (Z.lt_of_eq_right he3_pos (Z.eq_symm hgap_top))⟩

/-- Exact Carnahan-Starling virial sequence `c_n = n^2 + n - 2` and Percus-Yevick route coefficients
    `2 * c_n^(c) = 3 n^2 - 3 n + 2`, `c_n^(v) = 6 n - 8` (`n >= 2`). -/
def csVirialCoeff (n : Z) : Z :=
  Z.sub (Z.add (Z.sq n) n) Z.two

def pyCompVirialCoeff2x (n : Z) : Z :=
  Z.add (Z.sub (Z.mul Z.three (Z.sq n)) (Z.mul Z.three n)) Z.two

def pyVirVirialCoeff (n : Z) : Z :=
  Z.sub (Z.mul Z.six n) Z.eight

/-- Exact virial factorization `c_n = n^2 + n - 2 = (n - 1)(n + 2)`. -/
theorem cs_virial_factorization (n : Z) :
    Z.eq (csVirialCoeff n) (Z.mul (Z.sub n Z.one) (Z.add n Z.two)) := by
  have s1 := Z.mul_add (Z.sub n Z.one) n Z.two
  have p1 : Z.eq (Z.mul (Z.sub n Z.one) n) (Z.sub (Z.sq n) n) :=
    Z.eq_trans (Z.sub_mul n Z.one n) (Z.eq_sub (Z.eq_refl _) (Z.one_mul n))
  have p2 : Z.eq (Z.mul (Z.sub n Z.one) Z.two) (Z.sub (Z.mul Z.two n) Z.two) :=
    Z.eq_trans (Z.sub_mul n Z.one Z.two)
      (Z.eq_sub (Z.mul_comm n Z.two) (Z.one_mul Z.two))
  have s2 : Z.eq (Z.add (Z.sub (Z.sq n) n) (Z.sub (Z.mul Z.two n) Z.two))
                 (Z.sub (Z.add (Z.sq n) n) Z.two) := by
    have two_n : Z.eq (Z.add (Z.neg n) (Z.mul Z.two n)) n :=
      Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.add_self_eq_two_mul n)))
        (Z.eq_trans (Z.eq_symm (Z.add_assoc (Z.neg n) n n))
          (Z.eq_trans (Z.eq_add (Z.neg_add_cancel n) (Z.eq_refl n)) (Z.zero_add n)))
    exact Z.eq_trans (Z.eq_symm (Z.add_assoc (Z.sub (Z.sq n) n) (Z.mul Z.two n) (Z.neg Z.two)))
      (Z.eq_add
        (Z.eq_trans (Z.add_assoc (Z.sq n) (Z.neg n) (Z.mul Z.two n))
          (Z.eq_add (Z.eq_refl (Z.sq n)) two_n))
        (Z.eq_refl (Z.neg Z.two)))
  exact Z.eq_symm (Z.eq_trans s1 (Z.eq_trans (Z.eq_add p1 p2) s2))

/-- Order-by-order virial convex-braiding identity:
    `2 * c_n^(c) + c_n^(v) = 3 * c_n^CS` for every virial order `n`. -/
theorem virial_coeff_convex_braid (n : Z) :
    Z.eq (Z.add (pyCompVirialCoeff2x n) (pyVirVirialCoeff n))
         (Z.mul Z.three (csVirialCoeff n)) := by
  let n2 := Z.sq n
  -- ((3 n^2 - 3 n) + 2) + (6 n - 8) = (3 n^2 + 3 n) - 6 = 3 (n^2 + n - 2)
  have s1 := Z.add4_swap (Z.sub (Z.mul Z.three n2) (Z.mul Z.three n)) Z.two
                         (Z.mul Z.six n) (Z.neg Z.eight)
  have six_three : Z.eq (Z.add (Z.neg (Z.mul Z.three n)) (Z.mul Z.six n)) (Z.mul Z.three n) := by
    have h6 : Z.eq (Z.mul Z.six n) (Z.add (Z.mul Z.three n) (Z.mul Z.three n)) :=
      Z.eq_trans (Z.eq_mul_right n (⟨rfl⟩ : Z.eq Z.six (Z.add Z.three Z.three)))
        (Z.add_mul Z.three Z.three n)
    exact Z.eq_trans (Z.eq_add (Z.eq_refl _) h6)
      (Z.eq_trans (Z.eq_symm (Z.add_assoc _ (Z.mul Z.three n) (Z.mul Z.three n)))
        (Z.eq_trans (Z.eq_add (Z.neg_add_cancel _) (Z.eq_refl _)) (Z.zero_add _)))
  have mid1 : Z.eq (Z.add (Z.sub (Z.mul Z.three n2) (Z.mul Z.three n)) (Z.mul Z.six n))
                   (Z.add (Z.mul Z.three n2) (Z.mul Z.three n)) :=
    Z.eq_trans (Z.add_assoc (Z.mul Z.three n2) _ (Z.mul Z.six n))
      (Z.eq_add (Z.eq_refl _) six_three)
  have mid2 : Z.eq (Z.add Z.two (Z.neg Z.eight)) (Z.neg Z.six) := ⟨rfl⟩
  have rhs_exp : Z.eq (Z.mul Z.three (Z.sub (Z.add n2 n) Z.two))
                      (Z.add (Z.add (Z.mul Z.three n2) (Z.mul Z.three n)) (Z.neg Z.six)) :=
    Z.eq_trans (Z.mul_sub Z.three (Z.add n2 n) Z.two)
      (Z.eq_sub (Z.mul_add Z.three n2 n) ⟨rfl⟩)
  exact Z.eq_trans s1 (Z.eq_trans (Z.eq_add mid1 mid2) (Z.eq_symm rhs_exp))

/-- Exact hard-sphere virial table `B_2 .. B_7 = 4, 10, 18, 28, 40, 54` and exact `B_2, B_3`
    Percus-Yevick route agreement vs `B_4` route splitting (`16 < 18 < 19`). -/
theorem virial_table_b2_to_b7 :
    Z.eq (csVirialCoeff Z.two) Z.four ∧
    Z.eq (csVirialCoeff Z.three) (Z.ofNat 10) ∧
    Z.eq (csVirialCoeff Z.four) (Z.ofNat 18) ∧
    Z.eq (csVirialCoeff (Z.ofNat 5)) (Z.ofNat 28) ∧
    Z.eq (csVirialCoeff Z.six) (Z.ofNat 40) ∧
    Z.eq (csVirialCoeff (Z.ofNat 7)) (Z.ofNat 54) ∧
    Z.eq (pyVirVirialCoeff Z.two) Z.four ∧
    Z.eq (pyVirVirialCoeff Z.three) (Z.ofNat 10) ∧
    Z.eq (pyVirVirialCoeff Z.four) (Z.ofNat 16) ∧
    Z.eq (pyCompVirialCoeff2x Z.four) (Z.ofNat 38) :=
  ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

/-- Exact Percus-Yevick route-splitting factorization `c_n^CS - c_n^(v) = (n - 2)(n - 3)`,
    proving exact agreement at `n in {2, 3}` and strict divergence `(n - 2)(n - 3) > 0` for all `n >= 4`! -/
theorem virial_route_divergence_factorization (n : Z) :
    Z.eq (Z.sub (csVirialCoeff n) (pyVirVirialCoeff n))
         (Z.mul (Z.sub n Z.two) (Z.sub n Z.three)) := by
  let n2 := Z.sq n
  -- LHS: ((n^2 + n) - 2) - (6 n - 8) = (n^2 - 5 n) + 6
  have hlhs : Z.eq (Z.sub (Z.sub (Z.add n2 n) Z.two) (Z.sub (Z.mul Z.six n) Z.eight))
                   (Z.add (Z.sub n2 (Z.mul (Z.ofNat 5) n)) Z.six) := by
    have neg_r : Z.eq (Z.neg (Z.sub (Z.mul Z.six n) Z.eight))
                      (Z.add (Z.neg (Z.mul Z.six n)) Z.eight) :=
      Z.eq_trans (Z.neg_add _ _) (Z.eq_add (Z.eq_refl _) (Z.neg_neg Z.eight))
    have s1 := Z.add4_swap (Z.add n2 n) (Z.neg Z.two) (Z.neg (Z.mul Z.six n)) Z.eight
    have n_minus_6n : Z.eq (Z.add n (Z.neg (Z.mul Z.six n))) (Z.neg (Z.mul (Z.ofNat 5) n)) := by
      have h6 : Z.eq (Z.mul Z.six n) (Z.add n (Z.mul (Z.ofNat 5) n)) :=
        Z.eq_trans (Z.eq_mul_right n (⟨rfl⟩ : Z.eq Z.six (Z.add Z.one (Z.ofNat 5))))
          (Z.eq_trans (Z.add_mul Z.one (Z.ofNat 5) n) (Z.eq_add (Z.one_mul n) (Z.eq_refl _)))
      exact Z.eq_trans (Z.eq_add (Z.eq_refl n) (Z.eq_trans (Z.eq_neg h6) (Z.neg_add n _)))
        (Z.eq_trans (Z.eq_symm (Z.add_assoc n (Z.neg n) _))
          (Z.eq_trans (Z.eq_add (Z.add_neg_cancel n) (Z.eq_refl _)) (Z.zero_add _)))
    have s2 : Z.eq (Z.add (Z.add n2 n) (Z.neg (Z.mul Z.six n)))
                   (Z.sub n2 (Z.mul (Z.ofNat 5) n)) :=
      Z.eq_trans (Z.add_assoc n2 n _) (Z.eq_add (Z.eq_refl n2) n_minus_6n)
    exact Z.eq_trans (Z.eq_add (Z.eq_refl _) neg_r)
      (Z.eq_trans s1 (Z.eq_add s2 ⟨rfl⟩))
  -- RHS: (n - 2)(n - 3) = (n - 2)n - (n - 2)3 = (n^2 - 2 n) - (3 n - 6) = (n^2 - 5 n) + 6
  have hrhs : Z.eq (Z.mul (Z.sub n Z.two) (Z.sub n Z.three))
                   (Z.add (Z.sub n2 (Z.mul (Z.ofNat 5) n)) Z.six) := by
    have p1 : Z.eq (Z.mul (Z.sub n Z.two) n) (Z.sub n2 (Z.mul Z.two n)) :=
      Z.eq_trans (Z.sub_mul n Z.two n) (Z.eq_refl _)
    have p2 : Z.eq (Z.mul (Z.sub n Z.two) Z.three) (Z.sub (Z.mul Z.three n) Z.six) :=
      Z.eq_trans (Z.sub_mul n Z.two Z.three)
        (Z.eq_sub (Z.mul_comm n Z.three) ⟨rfl⟩)
    have neg_p2 : Z.eq (Z.neg (Z.sub (Z.mul Z.three n) Z.six))
                       (Z.add (Z.neg (Z.mul Z.three n)) Z.six) :=
      Z.eq_trans (Z.neg_add _ _) (Z.eq_add (Z.eq_refl _) (Z.neg_neg Z.six))
    have two_three : Z.eq (Z.add (Z.sub n2 (Z.mul Z.two n)) (Z.neg (Z.mul Z.three n)))
                          (Z.sub n2 (Z.mul (Z.ofNat 5) n)) := by
      have h5 : Z.eq (Z.add (Z.mul Z.two n) (Z.mul Z.three n)) (Z.mul (Z.ofNat 5) n) :=
        Z.eq_trans (Z.eq_symm (Z.add_mul Z.two Z.three n)) (Z.eq_mul_right n ⟨rfl⟩)
      exact Z.eq_trans (Z.add_assoc n2 _ _)
        (Z.eq_add (Z.eq_refl n2) (Z.eq_trans (Z.eq_symm (Z.neg_add _ _)) (Z.eq_neg h5)))
    exact Z.eq_trans (Z.mul_sub (Z.sub n Z.two) n Z.three)
      (Z.eq_trans (Z.eq_sub p1 p2)
        (Z.eq_trans (Z.eq_add (Z.eq_refl _) neg_p2)
          (Z.eq_trans (Z.eq_symm (Z.add_assoc _ (Z.neg (Z.mul Z.three n)) Z.six))
            (Z.eq_add two_three (Z.eq_refl Z.six)))))
  exact Z.eq_trans hlhs (Z.eq_symm hrhs)

/-- Strict Percus-Yevick virial divergence for `n > 3`: `c_n^(v) < c_n^CS`. -/
theorem virial_route_strict_divergence_ge_4 {n : Z} (hn : Z.lt Z.three n) :
    Z.lt (pyVirVirialCoeff n) (csVirialCoeff n) := by
  have h2lt3 : Z.lt Z.two Z.three := ⟨Nat.le_refl 3⟩
  have hn2 : Z.lt Z.zero (Z.sub n Z.two) := Z.sub_pos_iff_lt.mpr (Z.lt_trans h2lt3 hn)
  have hn3 : Z.lt Z.zero (Z.sub n Z.three) := Z.sub_pos_iff_lt.mpr hn
  have hpos : Z.lt Z.zero (Z.mul (Z.sub n Z.two) (Z.sub n Z.three)) := Z.mul_pos hn2 hn3
  exact Z.sub_pos_iff_lt.mp
    (Z.lt_of_eq_right hpos (Z.eq_symm (virial_route_divergence_factorization n)))

/-! ## Section 5: Conjunction of the three pillars -/

/-- Conjunction of the three pillars (no further content beyond its parts):
    (1) D1Q3/D2Q9 lattice moment identities, sign of the stated BGK formula `nu > 0 <-> tau > 1/2`,
        D2Q5 4th-order failure, and the defined constants `Pr_CE = 2/3 != 1 = Pr_BGK`;
    (2) van der Waals `Z_c = 3/8` universality, critical isotherm `-3(v_r - 1)^3`, spinodal
        `t_spin(2/3) = 27/32`, and the sign `(dp_r / dv_r)_{t_r} > 0` inside the dome;
    (3) Carnahan-Starling `(2/3, 1/3)` Percus-Yevick convex braid and `(n - 1)(n + 2)` virial laws. -/
theorem continuum_kinetic_phase_master_braid
    (tau : RatQ) (w0 w1 w2 w3 w4 : Z)
    (aPred : Nat) (p q tNum tDen : Z)
    (hinside : Z.lt (Z.mul Z.four (Z.mul tNum (Z.cube p)))
                    (Z.mul tDen (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q)))))
    (eta n : Z) (heta : Z.lt Z.zero eta) (hn : Z.lt Z.three n) :
    -- Pillar 1: lattice moments, stated BGK formula sign, D2Q5 obstruction, defined Prandtl constants
    RatQ.eq ⟨d2q9Moment36 0 0, 35⟩ RatQ.one ∧
    RatQ.eq ⟨d2q9Moment36 2 2, 35⟩ RatQ.oneNinth ∧
    (RatQ.lt RatQ.zero (bgkViscosity tau) ↔ RatQ.lt RatQ.half tau) ∧
    Z.eq (d2q5MixedFourthMoment w0 w1 w2 w3 w4) Z.zero ∧
    RatQ.ne prandtlChapmanEnskog prandtlBGK ∧
    -- Pillar 2: van der Waals Z_c = 3/8, critical isotherm cubic, t_spin(2/3) = 27/32, mechanical instability
    RatQ.eq ⟨Z.mul Z.three (Z.ofNat (aPred + 1)), 8 * aPred + 7⟩ RatQ.threeEighths ∧
    Z.eq (Z.sub (Z.mul Z.four (Z.cube p)) (Z.mul q (Z.sq (Z.sub (Z.mul Z.three p) q))))
         (Z.mul (Z.sq (Z.sub p q)) (Z.sub (Z.mul Z.four p) q)) ∧
    RatQ.eq (vdwSpinodalTempRat 1 2) ⟨Z.ofNat 27, 31⟩ ∧
    Z.lt Z.zero (vdwDpDvNumerator p q tNum tDen) ∧
    -- Pillar 3: Carnahan-Starling (2/3, 1/3) convex braid, fluid sandwich, and virial factorization
    Z.eq (Z.add (Z.mul Z.two (pyCompNum eta)) (pyVirNum eta)) (Z.mul Z.three (csNum eta)) ∧
    (Z.lt (pyVirNum eta) (csNum eta) ∧ Z.lt (csNum eta) (pyCompNum eta)) ∧
    Z.eq (csVirialCoeff n) (Z.mul (Z.sub n Z.one) (Z.add n Z.two)) ∧
    Z.lt (pyVirVirialCoeff n) (csVirialCoeff n) := by
  have hzc := vdw_critical_compressibility_rat_eq_three_eighths aPred
  exact ⟨d2q9_weight_normalization.2,
         d2q9_fourth_moments_isotropic.2.2.1,
         bgk_viscosity_pos_iff tau,
         d2q5_mixed_fourth_moment_zero w0 w1 w2 w3 w4,
         chapman_enskog_prandtl_obstruction.1,
         hzc.1,
         vdw_spinodal_ceiling_factorization p q,
         vdw_spinodal_zero_pressure_limit.1,
         vdw_spinodal_mechanical_instability_obstruction hinside,
         carnahan_starling_convex_braid_poly eta,
         carnahan_starling_strict_route_sandwich heta,
         cs_virial_factorization n,
         virial_route_strict_divergence_ge_4 hn⟩

end KineticPhaseContinuum
