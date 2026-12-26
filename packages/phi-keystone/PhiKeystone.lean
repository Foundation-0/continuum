/-
Lean 4.36.0, Init alone.
Coordinates in the quotient by X² − mX − 1. The specialization m = 1
uses the same multiplication, ring instance and norm as the entire family.
-/
import Init

namespace PhiKeystone

/-- a + bμ, where μ² = 1 + mμ. -/
structure ZMu (m : Int) where
  a : Int
  b : Int
  deriving DecidableEq

abbrev ZPhi := ZMu 1

namespace ZMu
variable {m : Int}

instance : Add (ZMu m) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (ZMu m) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (ZMu m) := ⟨fun x y => x + -y⟩
instance : Mul (ZMu m) :=
  ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + m * x.b * y.b⟩⟩
instance : NatCast (ZMu m) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (ZMu m) := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat (ZMu m) n := ⟨⟨n, 0⟩⟩
instance : SMul Nat (ZMu m) := ⟨fun n x => (n : ZMu m) * x⟩
instance : SMul Int (ZMu m) := ⟨fun n x => (n : ZMu m) * x⟩

def pow (x : ZMu m) : Nat → ZMu m
  | 0 => 1
  | n + 1 => pow x n * x

instance : Pow (ZMu m) Nat := ⟨pow⟩

theorem ext {x y : ZMu m} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; rw [ha, hb]

theorem mul_coords (x y : ZMu m) : x * y =
    ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + m * x.b * y.b⟩ := rfl

theorem add_coords (x y : ZMu m) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl

theorem neg_coords (x : ZMu m) : -x = ⟨-x.a, -x.b⟩ := rfl

theorem mul_comm (x y : ZMu m) : x * y = y * x := by
  apply ext <;> simp only [mul_coords, Int.mul_comm, Int.mul_left_comm] <;> omega

/-- Full commutative ring laws, bundled with Lean's core interface. -/
instance commRing : Lean.Grind.CommRing (ZMu m) where
  add_zero x := by
    change (⟨x.a + 0, x.b + 0⟩ : ZMu m) = x
    simp
  add_comm x y := by simp only [add_coords, Int.add_comm]
  add_assoc x y z := by simp only [add_coords, Int.add_assoc]
  mul_assoc x y z := by
    apply ext <;>
      simp only [mul_coords, Int.mul_add, Int.mul_comm, Int.mul_left_comm] <;> omega
  mul_one x := by
    change x * (⟨1, 0⟩ : ZMu m) = x
    simp [mul_coords]
  one_mul x := by
    change (⟨1, 0⟩ : ZMu m) * x = x
    simp [mul_coords]
  right_distrib x y z := by
    apply ext <;> simp only [mul_coords, add_coords, Int.mul_add, Int.add_mul] <;> omega
  left_distrib x y z := by
    apply ext <;> simp only [mul_coords, add_coords, Int.mul_add] <;> omega
  zero_mul x := by
    change (⟨0, 0⟩ : ZMu m) * x = ⟨0, 0⟩
    simp [mul_coords]
  mul_zero x := by
    change x * (⟨0, 0⟩ : ZMu m) = ⟨0, 0⟩
    simp [mul_coords]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change (⟨(↑(n+1) : Int), 0⟩ : ZMu m) = ⟨(n : Int) + 1, 0 + 0⟩
    simp
  neg_add_cancel x := by
    change (⟨-x.a + x.a, -x.b + x.b⟩ : ZMu m) = ⟨0, 0⟩
    apply ext <;> simp only <;> omega
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i x := by
    change (⟨-i, 0⟩ : ZMu m) * x = ⟨-((⟨i, 0⟩ : ZMu m) * x).a, -((⟨i, 0⟩ : ZMu m) * x).b⟩
    simp [mul_coords, Int.neg_mul]
  intCast_neg i := by
    change (⟨-i, 0⟩ : ZMu m) = ⟨-i, -0⟩
    simp
  mul_comm := mul_comm

def norm (x : ZMu m) : Int := x.a^2 + m * x.a * x.b - x.b^2

theorem norm_mul (x y : ZMu m) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_coords, Int.pow_succ, Int.pow_zero, Int.mul_one,
    Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_left_comm, Int.mul_comm]
  omega

end ZMu

def μ (m : Int) : ZMu m := ⟨0, 1⟩
def φ : ZPhi := μ 1

theorem metallic_unit (m : Int) : μ m * (μ m - (m : ZMu m)) = 1 := by
  change (⟨0, 1⟩ : ZMu m) * ⟨0 + -m, 1 + -0⟩ = ⟨1, 0⟩
  apply ZMu.ext <;> simp [ZMu.mul_coords] <;> omega

/-- The coefficient of μ on the right is 1 − m, so even m = −1 is excluded. -/
theorem metallic_carry_iff (m : Int) :
    2 = μ m + (μ m - (m : ZMu m)) ^ 2 ↔ m = 1 := by
  constructor
  · intro h
    have hb := congrArg ZMu.b h
    let u : ZMu m := ⟨0 + -m, 1 + -0⟩
    change 0 = ((⟨0, 1⟩ : ZMu m) + (⟨1, 0⟩ : ZMu m) * u * u).b at hb
    simp [ZMu.mul_coords, ZMu.add_coords, u] at hb
    omega
  · intro h
    subst m
    rfl

theorem metallic_carry_cleared_iff (m : Int) :
    (μ m)^2 * 2 = (μ m)^3 + 1 ↔ m = 1 := by
  constructor
  · intro h
    have ha := congrArg ZMu.a h
    let u : ZMu m := ⟨0, 1⟩
    let e : ZMu m := ⟨1, 0⟩
    change (e * u * u * ⟨2, 0⟩).a = (e * u * u * u + e).a at ha
    simp [ZMu.mul_coords, ZMu.add_coords, u, e] at ha
    omega
  · intro h
    subst m
    rfl

namespace ZPhi

theorem mul_coords (x y : ZPhi) : x * y =
    ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩ := by
  simp [ZMu.mul_coords]

def N (x : ZPhi) := x.a^2 + x.a * x.b - x.b^2

theorem N_mul (x y : ZPhi) : N (x * y) = N x * N y := by
  simpa [ZMu.norm, N] using ZMu.norm_mul x y

theorem phi_norm : N φ = -1 := rfl
theorem phi_unit : φ * (φ - 1) = 1 := rfl
theorem phi_carry : 2 = φ + (φ - 1)^2 := rfl
theorem phi_carry_cleared : φ^2 * 2 = φ^3 + 1 := rfl

/-- Division by φ as the inverse ℤ-linear map. -/
theorem div_phi (x : ZPhi) : x * (φ - 1) = ⟨x.b - x.a, x.a⟩ := by
  change x * (⟨-1, 1⟩ : ZPhi) = _
  apply ZMu.ext <;> simp [mul_coords] <;> omega

theorem mul_div_phi (x : ZPhi) : x * φ * (φ - 1) = x := by
  rw [Lean.Grind.Semiring.mul_assoc, phi_unit, Lean.Grind.Semiring.mul_one]

theorem div_mul_phi (x : ZPhi) : x * (φ - 1) * φ = x := by
  rw [Lean.Grind.Semiring.mul_assoc, ZMu.mul_comm (φ - 1), phi_unit,
      Lean.Grind.Semiring.mul_one]

theorem norm_phi_pow (n : Nat) : N (φ^n) = (-1 : Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change N (φ^n * φ) = _
    rw [N_mul, ih, phi_norm, Int.pow_succ]

theorem ico_radius_sq : (1 : ZPhi)^2 + φ^2 = 2 + φ := rfl

end ZPhi

/-- Fibonacci numbers in ℤ, so that all determinant identities are signed. -/
def F : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => F n + F (n + 1)

theorem F_add (n : Nat) : F (n+2) = F n + F (n+1) := by rw [F]

theorem F_bounds (n : Nat) : 0 ≤ F n ∧ 0 < F (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [F_add n]
    constructor <;> omega

theorem F_ne_zero (n : Nat) (hn : 0 < n) : F n ≠ 0 := by
  cases n with
  | zero => omega
  | succ n => have := F_bounds n; omega

/-- Indexing by n + 1 avoids truncated subtraction at n = 0. -/
theorem phi_pow_succ (n : Nat) : φ^(n+1) = ⟨F n, F (n+1)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change φ^(n+1) * (⟨0, 1⟩ : ZPhi) = _
    rw [ih, F_add n]
    simp [ZPhi.mul_coords]

theorem phi_pow (n : Nat) (hn : 0 < n) : φ^n = ⟨F (n-1), F n⟩ := by
  cases n with
  | zero => omega
  | succ n => exact phi_pow_succ n

theorem cassini_succ (n : Nat) :
    F (n+2) * F n - F (n+1) ^ 2 = (-1 : Int)^(n+1) := by
  rw [← ZPhi.norm_phi_pow, phi_pow_succ, F_add, ZPhi.N, Int.add_mul,
      Int.mul_comm (F (n+1)) (F n)]
  simp [Int.pow_succ]

theorem cassini (n : Nat) (hn : 0 < n) :
    F (n+1) * F (n-1) - F n ^ 2 = (-1 : Int)^n := by
  cases n with
  | zero => omega
  | succ n => exact cassini_succ n

/-- One continued-fraction step. A full series/parallel cell takes two. -/
def r (k : Nat) : Rat := (F (k+2) : Rat) / (F (k+1) : Rat)

theorem r_zero : r 0 = 1 := by decide +kernel

theorem r_step (k : Nat) : r (k+1) = 1 + 1 / r k := by
  have h : F (k+2) ≠ 0 := F_ne_zero _ (by omega)
  simp only [r, ← Rat.divInt_eq_div]
  rw [Rat.div_def 1, Rat.one_mul, Rat.inv_divInt, ← Rat.divInt_self' h,
      Rat.divInt_add_divInt _ _ h h]
  rw [Int.mul_comm (F (k+1)) (F (k+2)), ← Int.mul_add, Rat.divInt_mul_left h,
      Int.add_comm, ← F_add]

/-- The difference has Cassini sign at index n + 1. -/
theorem ladder_difference (n : Nat) (hn : 0 < n) :
    (F (n+2) : Rat) / (F (n+1) : Rat) - (F (n+1) : Rat) / (F n : Rat)
      = (-1 : Rat)^(n+1) / ((F n : Rat) * (F (n+1) : Rat)) := by
  have hn' : F (n+1) ≠ 0 := F_ne_zero _ (by omega)
  rw [← Rat.divInt_eq_div, ← Rat.divInt_eq_div,
      Rat.divInt_sub_divInt _ _ hn' (F_ne_zero n hn)]
  have h := cassini_succ n
  rw [Int.pow_succ _ 1, Int.pow_succ _ 0, Int.pow_zero, Int.one_mul] at h
  rw [h, Int.mul_comm (F (n+1)), Rat.divInt_eq_div, Rat.intCast_mul,
      Rat.intCast_pow, Rat.intCast_neg, Rat.intCast_one]

theorem wrong_sign_at_one :
    (F 3 : Rat) / (F 2 : Rat) - (F 2 : Rat) / (F 1 : Rat)
      ≠ (-1 : Rat)^1 / ((F 1 : Rat) * (F 2 : Rat)) := by decide +kernel

/-- The series/parallel cell performs two continued-fraction steps. -/
theorem ladder_cell_step (k : Nat) :
    r (k+2) = 1 + r k / (1 + r k) := by
  have h : F (k+1) ≠ 0 := F_ne_zero _ (by omega)
  rw [r_step (k+1)]
  simp only [r, ← Rat.divInt_eq_div]
  rw [Rat.div_def 1, Rat.one_mul, Rat.inv_divInt]
  congr 1
  rw [← Rat.divInt_self' h, Rat.divInt_add_divInt _ _ h h,
      Int.mul_comm (F (k+2)) (F (k+1)), ← Int.mul_add, Rat.divInt_mul_left h,
      ← F_add, Rat.div_def, Rat.inv_divInt, Rat.divInt_mul_divInt,
      Int.mul_comm (F (k+2)), Rat.divInt_mul_left h]

theorem conjugate_product (x : ZPhi) :
    x * ⟨x.a + x.b, -x.b⟩ = ⟨ZPhi.N x, 0⟩ := by
  apply ZMu.ext <;> simp [ZPhi.mul_coords, ZPhi.N, Int.pow_succ, Int.mul_add,
    Int.mul_neg, Int.mul_comm] <;> omega

/-- Cleared form of (Fₖ₊₂ − φ Fₖ₊₁) φ^(k+1) = (−1)^(k+1). -/
theorem ladder_error (k : Nat) :
    φ^(k+1) * ⟨F (k+2), -F (k+1)⟩ = ⟨(-1 : Int)^(k+1), 0⟩ := by
  rw [← ZPhi.norm_phi_pow, ← conjugate_product, phi_pow_succ, F_add]

/-- At k = 1 the proposed strict error bound is attained. -/
theorem error_equality_at_one : (2 - φ) * φ^2 = 1 := rfl

theorem square_mod_five (t : Int) :
    (t*t) % 5 = 0 ∨ (t*t) % 5 = 1 ∨ (t*t) % 5 = 4 := by
  rw [Int.mul_emod]
  have h : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

/-- Completing the square modulo the discriminant. -/
theorem norm_mod_five (a b : Int) :
    (a^2 + a*b - b^2) % 5 = ((a - 2*b) * (a - 2*b)) % 5 := by
  have h : a^2 + a*b - b^2 = (a - 2*b) * (a - 2*b) + 5 * (a*b - b*b) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.two_mul,
      Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_comm b a]
    omega
  rw [h, Int.add_mul_emod_self_left]

theorem no_norm_two_or_three (a b : Int) :
    a^2 + a*b - b^2 ≠ 2 ∧ a^2 + a*b - b^2 ≠ -2 ∧
    a^2 + a*b - b^2 ≠ 3 ∧ a^2 + a*b - b^2 ≠ -3 := by
  have h := square_mod_five (a - 2*b)
  rw [← norm_mod_five] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! Additional checks in the same integral basis. -/

theorem phi_relation : φ^2 = 1 + φ := rfl

theorem phi_gap : (φ - 1)^2 = 2 - φ := rfl

theorem ico_signed (x y : ZPhi) (hx : x = 1 ∨ x = -1) (hy : y = φ ∨ y = -φ) :
    x^2 + y^2 + 0^2 = 2 + φ ∧
    y^2 + 0^2 + x^2 = 2 + φ ∧
    0^2 + x^2 + y^2 = 2 + φ := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- For the covering invariant y, the integral numerator is u = 2y. -/
theorem v120_doubled :
    (3 * φ - 2)^2 + (3 * φ - 2) = 11 ∧ (3 * φ - 2) = ⟨-2, 3⟩ :=
  ⟨rfl, rfl⟩

theorem v120_no_half (x : ZPhi) : 2 * x ≠ 3 * φ - 2 := by
  intro h
  have hb := congrArg ZMu.b h
  change ((⟨2, 0⟩ : ZPhi) * x).b = 3 at hb
  simp [ZPhi.mul_coords] at hb
  omega

theorem v120_no_integral_root (x : ZPhi) : 4 * x^2 + 2 * x ≠ 11 := by
  intro h
  have ha := congrArg ZMu.a h
  change ((⟨4, 0⟩ : ZPhi) * x^2 + (⟨2, 0⟩ : ZPhi) * x).a = 11 at ha
  simp [ZMu.add_coords, ZPhi.mul_coords] at ha
  omega

/-- The positive embedding sends this to √5. -/
def s5 : ZPhi := 2 * φ - 1

theorem ramified_five : s5^2 = 5 := rfl

/-- The five real odd couplings for N = 10, taken as input. -/
def c10 (k : Nat) : ZPhi :=
  match k % 5 with
  | 0 | 4 => 6 + 2 * s5
  | 1 | 3 => 6 - 2 * s5
  | _ => 1

/-- M = 5 specialization of the cleared cyclic Schur formula in
    SchurSteklov/PolyIdentity.lean. The five outputs are 150 times the row. -/
def schur10 (k : Nat) : ZPhi :=
  let term (i : Nat) := c10 i * c10 (i + 5 - k)
  (if k = 0 then 900 else 0) - (term 0 + term 1 + term 2 + term 3 + term 4)

theorem schur10_row :
    schur10 0 = 675 ∧ schur10 1 = ⟨-80, -40⟩ ∧ schur10 2 = ⟨-120, 40⟩ ∧
    schur10 3 = schur10 2 ∧ schur10 4 = schur10 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! The same quartic controls the axial fourth moment for every metallic member. -/

/-- q(μ) = μ⁴ − 3μ² + 1 = (μ² − 1)² − μ² = (m² − 1)μ². -/
theorem metallic_residual (m : Int) :
    (μ m)^4 - 3 * (μ m)^2 + 1 = ((m : ZMu m)^2 - 1) * (μ m)^2 := by
  let u : ZMu m := ⟨0, 1⟩
  let v : ZMu m := ⟨m, 0⟩
  let e : ZMu m := ⟨1, 0⟩
  let t := e * u * u
  change t * u * u + -(⟨3, 0⟩ * t) + e = (e * v * v + -e) * t
  apply ZMu.ext <;>
    simp [t, e, u, v, ZMu.mul_coords, ZMu.add_coords, ZMu.neg_coords,
      Int.mul_add, Int.mul_comm] <;> omega

/-- Subtracting the target moment and clearing the radius gives 2q(μ). -/
theorem metallic_fourth_residual (m : Int) :
    5 * (1 + (μ m)^4) - 3 * (1 + (μ m)^2)^2 =
      2 * ((μ m)^4 - 3 * (μ m)^2 + 1) := by
  let u : ZMu m := ⟨0, 1⟩
  let e : ZMu m := ⟨1, 0⟩
  let t := e * u * u
  let q := t * u * u
  change (⟨5, 0⟩ : ZMu m) * (e + q) + -(⟨3, 0⟩ * (e * (e + t) * (e + t))) =
    ⟨2, 0⟩ * (q + -(⟨3, 0⟩ * t) + e)
  apply ZMu.ext <;>
    simp [q, t, e, u, ZMu.mul_coords, ZMu.add_coords, ZMu.neg_coords,
      Int.mul_add, Int.mul_comm] <;> omega

/-- The mixed x²y² moment has the opposite residual. -/
theorem metallic_mixed_residual (m : Int) :
    5 * (μ m)^2 - (1 + (μ m)^2)^2 = -((μ m)^4 - 3 * (μ m)^2 + 1) := by
  let u : ZMu m := ⟨0, 1⟩
  let e : ZMu m := ⟨1, 0⟩
  let t := e * u * u
  change (⟨5, 0⟩ : ZMu m) * t + -(e * (e + t) * (e + t)) =
    -(t * u * u + -(⟨3, 0⟩ * t) + e)
  apply ZMu.ext <;>
    simp [t, e, u, ZMu.mul_coords, ZMu.add_coords, ZMu.neg_coords,
      Int.mul_add, Int.mul_comm] <;> omega

/-- Among positive metallic parameters the axial fourth moment singles out m = 1. -/
theorem metallic_fourth_iff (m : Int) (hm : 0 < m) :
    5 * (1 + (μ m)^4) = 3 * (1 + (μ m)^2)^2 ↔ m = 1 := by
  constructor
  · intro h
    have he := metallic_fourth_residual m
    rw [h, metallic_residual] at he
    have ha := congrArg ZMu.a he
    let w := 3 * (1 + (μ m)^2)^2
    let u : ZMu m := ⟨0, 1⟩
    let v : ZMu m := ⟨m, 0⟩
    let e : ZMu m := ⟨1, 0⟩
    change (w + -w).a = ((⟨2, 0⟩ : ZMu m) * ((e * v * v + -e) * (e * u * u))).a at ha
    simp [e, u, v, ZMu.mul_coords, ZMu.add_coords, ZMu.neg_coords] at ha
    have hz : (m - 1) * (m + 1) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      omega
    rcases Int.mul_eq_zero.mp hz with h | h <;> omega
  · intro h
    subst m
    rfl

theorem ico_mixed_fourth : 5 * φ^2 = (1 + φ^2)^2 := rfl

theorem ico_fourth : 5 * (1 + φ^4) = 3 * (1 + φ^2)^2 := rfl

theorem ico_sixth_defect : 7 * (1 + φ^6) - 3 * (1 + φ^2)^3 = ⟨-3, -4⟩ := rfl

theorem ico_sixth_fails : 7 * (1 + φ^6) ≠ 3 * (1 + φ^2)^3 := by decide

end PhiKeystone
