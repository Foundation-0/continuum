-- SPDX-License-Identifier: MIT
/-!
# Exact Ordered Algebraic Rings `Z[phi]` and `Z[phi, sqrt(2)]` (Pure `Init` Lean 4.36.0)

Constructs:
1. `ZPhi` = `Z + Z*phi` with `phi^2 = phi + 1` (representing `phi = (1 + sqrt(5))/2`),
   equipped with a decidable total ring order (`ZPhi.nonneg`) proved closed under `+` and `*`,
   total, and antisymmetric using ONLY `[propext, Quot.sound]`.
2. `ZPhiSqrt2` = `Z[phi] + Z[phi]*sqrt(2)` with `sqrt(2)^2 = 2`,
   equipped with a decidable total ring order (`ZPhiSqrt2.nonneg`) proved closed under `+` and `*`,
   total, and antisymmetric.
3. 4D vector dot products and squared norms over both rings.
-/

namespace LatticeIsotropy

/-! ## Elementary Integer Helpers (Pure `Init`, Zero `Classical.choice`) -/

private theorem int_sq_pos_of_ne_zero {t : Int} (ht : t ≠ 0) : 0 < t * t := by
  by_cases hpos : 0 < t
  · exact Int.mul_pos hpos hpos
  · have hneg : 0 < -t := by omega
    have : t * t = (-t) * (-t) := by simp [Int.neg_mul, Int.mul_neg]
    rw [this]; exact Int.mul_pos hneg hneg

private theorem int_sq_le_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab hb)

private theorem int_sq_lt_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hb : 0 < b := by omega
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) ha
  have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right hab hb
  omega

private theorem int_le_of_sq_le {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hsq : b * b < a * a := int_sq_lt_of_nonneg hb (by omega)
    omega

private theorem nat_mod5_sq_zero {m : Nat} (h : (m * m) % 5 = 0) : m % 5 = 0 := by
  have hmod : ((m % 5) * (m % 5)) % 5 = 0 := by
    rw [← Nat.mul_mod]; exact h
  have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · exact h0
  · rw [h1] at hmod; omega
  · rw [h2] at hmod; omega
  · rw [h3] at hmod; omega
  · rw [h4] at hmod; omega

private theorem int_five_mul_sq_ne_sq (a b : Int) (hb : b ≠ 0) : a * a ≠ 5 * (b * b) := by
  intro h
  have hnat : a.natAbs * a.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have h1 : (a * a).natAbs = (5 * (b * b)).natAbs := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    simpa using h1
  have hbpos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  suffices ∀ n : Nat, ∀ m : Nat, 0 < n → m * m ≠ 5 * (n * n) from
    this b.natAbs a.natAbs hbpos hnat
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih m hn hm
  have h5m2 : (m * m) % 5 = 0 := by rw [hm]; omega
  have h5m : m % 5 = 0 := nat_mod5_sq_zero h5m2
  have hmeq : m = 5 * (m / 5) := by omega
  have hm2 : m * m = 5 * (5 * ((m / 5) * (m / 5))) := by
    conv => lhs; rw [hmeq]
    ac_rfl
  have hn2 : n * n = 5 * ((m / 5) * (m / 5)) := by
    have : 5 * (5 * ((m / 5) * (m / 5))) = 5 * (n * n) := by rw [← hm2, hm]
    omega
  have h5n2 : (n * n) % 5 = 0 := by rw [hn2]; omega
  have h5n : n % 5 = 0 := nat_mod5_sq_zero h5n2
  have hneq : n = 5 * (n / 5) := by omega
  have hn2' : n * n = 5 * (5 * ((n / 5) * (n / 5))) := by
    conv => lhs; rw [hneq]
    ac_rfl
  have hrec : (m / 5) * (m / 5) = 5 * ((n / 5) * (n / 5)) := by
    have : 5 * (5 * ((n / 5) * (n / 5))) = 5 * ((m / 5) * (m / 5)) := by rw [← hn2', hn2]
    omega
  exact ih (n / 5) (by omega) (m / 5) (by omega) hrec

private theorem int_mul_pair_sq (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by ac_rfl

private theorem int_5mul_pair_sq (a b : Int) :
    (5 * (a * b)) * (5 * (a * b)) = (5 * (a * a)) * (5 * (b * b)) := by ac_rfl

/-! ## Exact Ordered Ring `ZPhi` = `Z[phi]` (`phi^2 = phi + 1`) -/

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def phiInv : ZPhi := ⟨-1, 1⟩
def phiSq : ZPhi := ⟨1, 1⟩
def phiInvSq : ZPhi := ⟨2, -1⟩
def sqrt5 : ZPhi := ⟨-1, 2⟩

def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def scale (k : Int) (x : ZPhi) : ZPhi := ⟨k * x.a, k * x.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Add ZPhi := ⟨add⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩

@[ext] theorem ext {x y : ZPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

@[simp] theorem zero_a : (0 : ZPhi).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZPhi).b = 0 := rfl
@[simp] theorem one_a : (1 : ZPhi).a = 1 := rfl
@[simp] theorem one_b : (1 : ZPhi).b = 0 := rfl
@[simp] theorem ofInt_a (n : Int) : (ofInt n).a = n := rfl
@[simp] theorem ofInt_b (n : Int) : (ofInt n).b = 0 := rfl
@[simp] theorem neg_a (x : ZPhi) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZPhi) : (-x).b = -x.b := rfl
@[simp] theorem add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : ZPhi) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZPhi) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem conj_a (x : ZPhi) : x.conj.a = x.a + x.b := rfl
@[simp] theorem conj_b (x : ZPhi) : x.conj.b = -x.b := rfl

theorem add_comm (x y : ZPhi) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : ZPhi) : x + y + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add (x : ZPhi) : 0 + x = x := by apply ext <;> simp
theorem add_zero (x : ZPhi) : x + 0 = x := by apply ext <;> simp
theorem add_neg_self (x : ZPhi) : x + (-x) = 0 := by apply ext <;> simp <;> omega
theorem neg_add_self (x : ZPhi) : (-x) + x = 0 := by rw [add_comm, add_neg_self]
theorem sub_eq_add_neg (x y : ZPhi) : x - y = x + (-y) := by apply ext <;> simp <;> omega
theorem neg_neg (x : ZPhi) : -(-x) = x := by apply ext <;> simp
theorem neg_add (x y : ZPhi) : -(x + y) = -x + -y := by apply ext <;> simp <;> omega
theorem neg_sub (x y : ZPhi) : -(x - y) = y - x := by apply ext <;> simp <;> omega
theorem sub_zero (x : ZPhi) : x - 0 = x := by apply ext <;> simp
theorem eq_of_sub_eq_zero {x y : ZPhi} (h : x - y = 0) : x = y := by
  have ha := congrArg ZPhi.a h; have hb := congrArg ZPhi.b h
  simp only [sub_a, sub_b, zero_a, zero_b] at ha hb
  apply ext <;> omega

theorem mul_comm (x y : ZPhi) : x * y = y * x := by
  apply ext <;> simp only [mul_a, mul_b]
  · ac_rfl
  · rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a, Int.mul_comm x.b y.b]; omega

theorem mul_assoc (x y z : ZPhi) : x * y * z = x * (y * z) := by
  apply ext <;> simp only [mul_a, mul_b, Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

theorem one_mul (x : ZPhi) : 1 * x = x := by apply ext <;> simp
theorem mul_one (x : ZPhi) : x * 1 = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZPhi) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero (x : ZPhi) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : ZPhi) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp only [mul_a, mul_b, add_a, add_b, Int.mul_add] <;> omega

theorem right_distrib (x y z : ZPhi) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : ZPhi) : (-x) * y = -(x * y) := by
  apply ext <;> simp only [mul_a, mul_b, neg_a, neg_b, Int.neg_mul] <;> omega

theorem mul_neg (x y : ZPhi) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem sub_mul (x y z : ZPhi) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_sub (x y z : ZPhi) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem two_mul (x : ZPhi) : ofInt 2 * x = x + x := by apply ext <;> simp <;> omega

instance : Std.Associative (α := ZPhi) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := ZPhi) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := ZPhi) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := ZPhi) (· * ·) := ⟨mul_comm⟩

theorem golden_identity : phi * phi = phi + 1 := by decide
theorem golden_unit : phi * phiInv = 1 := by decide
theorem sqrt5_sq : sqrt5 * sqrt5 = ofInt 5 := by decide

theorem conj_add (x y : ZPhi) : (x + y).conj = x.conj + y.conj := by
  apply ext <;> simp only [conj_a, conj_b, add_a, add_b] <;> omega

theorem conj_mul (x y : ZPhi) : (x * y).conj = x.conj * y.conj := by
  apply ext <;>
  simp only [conj_a, conj_b, mul_a, mul_b, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] <;>
  omega

theorem mul_conj (x : ZPhi) : x * x.conj = ofInt x.norm := by
  apply ext <;>
  simp only [norm, conj_a, conj_b, ofInt_a, ofInt_b, mul_a, mul_b, Int.mul_add, Int.mul_neg]
  · omega
  · rw [Int.mul_comm x.b x.a]; omega

theorem norm_mul (x y : ZPhi) : (x * y).norm = x.norm * y.norm := by
  have h : ofInt (x * y).norm = ofInt (x.norm * y.norm) := by
    calc ofInt (x * y).norm = (x * y) * (x * y).conj := (mul_conj (x * y)).symm
      _ = (x * y) * (x.conj * y.conj) := by rw [conj_mul]
      _ = (x * x.conj) * (y * y.conj) := by ac_rfl
      _ = ofInt x.norm * ofInt y.norm := by rw [mul_conj, mul_conj]
      _ = ofInt (x.norm * y.norm) := by apply ext <;> simp
  exact congrArg ZPhi.a h

/-- Embedding coordinates `2 * (a + b * phi) = X + Y * sqrt(5)`. -/
def X (u : ZPhi) : Int := 2 * u.a + u.b
def Y (u : ZPhi) : Int := u.b

theorem X_add (u v : ZPhi) : (u + v).X = u.X + v.X := by simp only [X, add_a, add_b]; omega
theorem Y_add (u v : ZPhi) : (u + v).Y = u.Y + v.Y := by simp only [Y, add_b]
theorem X_neg (u : ZPhi) : (-u).X = -u.X := by simp only [X, neg_a, neg_b]; omega
theorem Y_neg (u : ZPhi) : (-u).Y = -u.Y := by simp only [Y, neg_b]

theorem XY_mul (u v : ZPhi) :
    2 * (u * v).X = u.X * v.X + 5 * (u.Y * v.Y) ∧
    2 * (u * v).Y = u.X * v.Y + u.Y * v.X := by
  have e1 : u.a * (2 * v.a) = 2 * (u.a * v.a) := by ac_rfl
  have e2 : u.b * (2 * v.a) = 2 * (u.b * v.a) := by ac_rfl
  simp only [X, Y, mul_a, mul_b, Int.add_mul, Int.mul_add, Int.mul_assoc, e1, e2]
  constructor <;> omega

/-- Exact decidable nonnegativity predicate for `u = a + b*phi` in `R` (`phi = (1+sqrt(5))/2`). -/
def nonneg (u : ZPhi) : Prop :=
  (0 ≤ u.X ∧ 0 ≤ u.Y) ∨
  (0 ≤ u.X ∧ u.Y < 0 ∧ 5 * (u.Y * u.Y) ≤ u.X * u.X) ∨
  (u.X < 0 ∧ 0 ≤ u.Y ∧ u.X * u.X ≤ 5 * (u.Y * u.Y))

instance (u : ZPhi) : Decidable (nonneg u) := by unfold nonneg; infer_instance

def le (u v : ZPhi) : Prop := nonneg (v - u)
def lt (u v : ZPhi) : Prop := nonneg (v - u) ∧ u ≠ v

instance (u v : ZPhi) : Decidable (le u v) := by unfold le; infer_instance
instance (u v : ZPhi) : Decidable (lt u v) := by unfold lt; infer_instance

theorem nonneg_zero : nonneg 0 := by decide
theorem nonneg_one : nonneg 1 := by decide
theorem nonneg_phi : nonneg phi := by decide

theorem nonneg_antisymm {u : ZPhi} (h1 : nonneg u) (h2 : nonneg (-u)) : u = 0 := by
  have hsq : u.X * u.X = 5 * (u.Y * u.Y) → u.Y = 0 := by
    intro heq
    by_cases hy : u.Y = 0
    · exact hy
    · exfalso; exact int_five_mul_sq_ne_sq u.X u.Y hy heq
  have hXY : u.X = 0 ∧ u.Y = 0 := by
    unfold nonneg at h1 h2
    rw [X_neg, Y_neg] at h2
    have hs1 : (-u.X) * (-u.X) = u.X * u.X := by simp [Int.neg_mul, Int.mul_neg]
    have hs2 : (-u.Y) * (-u.Y) = u.Y * u.Y := by simp [Int.neg_mul, Int.mul_neg]
    rw [hs1, hs2] at h2
    rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1, hle1⟩ | ⟨hx1, hy1, hle1⟩ <;>
    rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hle2⟩ | ⟨hx2, hy2, hle2⟩
    · exact ⟨by omega, by omega⟩
    · have hx0 : u.X = 0 := by omega
      have hypos := int_sq_pos_of_ne_zero (by omega : u.Y ≠ 0)
      rw [hx0] at hle2; omega
    · have hy0 : u.Y = 0 := by omega
      have hxpos := int_sq_pos_of_ne_zero (by omega : u.X ≠ 0)
      rw [hy0] at hle2; omega
    · have hx0 : u.X = 0 := by omega
      have hypos := int_sq_pos_of_ne_zero (by omega : u.Y ≠ 0)
      rw [hx0] at hle1; omega
    · omega
    · have hy0 : u.Y = 0 := hsq (by omega); omega
    · have hy0 : u.Y = 0 := by omega
      have hxpos := int_sq_pos_of_ne_zero (by omega : u.X ≠ 0)
      rw [hy0] at hle1; omega
    · have hy0 : u.Y = 0 := hsq (by omega); omega
    · omega
  apply ext <;> simp only [X, Y] at hXY <;> simp <;> omega

theorem nonneg_total (u : ZPhi) : nonneg u ∨ nonneg (-u) := by
  unfold nonneg
  rw [X_neg, Y_neg]
  have hs1 : (-u.X) * (-u.X) = u.X * u.X := by simp [Int.neg_mul, Int.mul_neg]
  have hs2 : (-u.Y) * (-u.Y) = u.Y * u.Y := by simp [Int.neg_mul, Int.mul_neg]
  rw [hs1, hs2]
  by_cases hx : 0 ≤ u.X
  · by_cases hy : 0 ≤ u.Y
    · left; left; exact ⟨hx, hy⟩
    · by_cases h5 : 5 * (u.Y * u.Y) ≤ u.X * u.X
      · left; right; left; exact ⟨hx, by omega, h5⟩
      · by_cases hx0 : u.X = 0
        · right; left; exact ⟨by omega, by omega⟩
        · right; right; right; exact ⟨by omega, by omega, by omega⟩
  · by_cases hy : 0 ≤ u.Y
    · by_cases h5 : u.X * u.X ≤ 5 * (u.Y * u.Y)
      · left; right; right; exact ⟨by omega, hy, h5⟩
      · by_cases hy0 : u.Y = 0
        · right; left; exact ⟨by omega, by omega⟩
        · right; right; left; exact ⟨by omega, by omega, by omega⟩
    · right; left; exact ⟨by omega, by omega⟩

private theorem quad5_sub_ge {a b c d : Int}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hac : c ≤ a) (hbd : d ≤ b)
    (h1 : 5 * (b * b) ≤ a * a) (h2 : c * c ≤ 5 * (d * d)) :
    5 * ((b - d) * (b - d)) ≤ (a - c) * (a - c) := by
  let x := a - c
  let y := b - d
  change 5 * (y * y) ≤ x * x
  by_cases hgoal : 5 * (y * y) ≤ x * x
  · exact hgoal
  · exfalso
    have hx : 0 ≤ x := by omega
    have hy : 0 ≤ y := by omega
    have hlt : x * x < 5 * (y * y) := by omega
    have hexp1 : a * a = x * x + 2 * (x * c) + c * c := by
      have : a = x + c := by omega
      rw [this]; simp only [Int.add_mul, Int.mul_add, Int.mul_comm c x]; omega
    have hexp2 : b * b = y * y + 2 * (y * d) + d * d := by
      have : b = y + d := by omega
      rw [this]; simp only [Int.add_mul, Int.mul_add, Int.mul_comm d y]; omega
    have hxc : 5 * (y * d) < x * c := by omega
    have hsq_gt : (5 * (y * d)) * (5 * (y * d)) < (x * c) * (x * c) :=
      int_sq_lt_of_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg hy hd)) hxc
    rw [int_5mul_pair_sq, int_mul_pair_sq] at hsq_gt
    have hle1 : (x * x) * (c * c) ≤ (5 * (y * y)) * (c * c) :=
      Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) (Int.mul_nonneg hc hc)
    have hle2 : (5 * (y * y)) * (c * c) ≤ (5 * (y * y)) * (5 * (d * d)) :=
      Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega) (Int.mul_nonneg hy hy))
    omega

private theorem quad5_sub_le {a b c d : Int}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hac : a ≤ c) (hbd : b ≤ d)
    (h1 : 5 * (b * b) ≤ a * a) (h2 : c * c ≤ 5 * (d * d)) :
    (c - a) * (c - a) ≤ 5 * ((d - b) * (d - b)) := by
  let x := c - a
  let y := d - b
  change x * x ≤ 5 * (y * y)
  by_cases hgoal : x * x ≤ 5 * (y * y)
  · exact hgoal
  · exfalso
    have hx : 0 ≤ x := by omega
    have hy : 0 ≤ y := by omega
    have hgt : 5 * (y * y) < x * x := by omega
    have hexp1 : c * c = x * x + 2 * (x * a) + a * a := by
      have : c = x + a := by omega
      rw [this]; simp only [Int.add_mul, Int.mul_add, Int.mul_comm a x]; omega
    have hexp2 : d * d = y * y + 2 * (y * b) + b * b := by
      have : d = y + b := by omega
      rw [this]; simp only [Int.add_mul, Int.mul_add, Int.mul_comm b y]; omega
    have hxa : x * a < 5 * (y * b) := by omega
    have hsq_lt : (x * a) * (x * a) < (5 * (y * b)) * (5 * (y * b)) :=
      int_sq_lt_of_nonneg (Int.mul_nonneg hx ha) hxa
    rw [int_mul_pair_sq, int_5mul_pair_sq] at hsq_lt
    have hle1 : (5 * (y * y)) * (5 * (b * b)) ≤ (5 * (y * y)) * (a * a) :=
      Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (by omega) (Int.mul_nonneg hy hy))
    have hle2 : (5 * (y * y)) * (a * a) ≤ (x * x) * (a * a) :=
      Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hgt) (Int.mul_nonneg ha ha)
    omega

private def pairNonneg5 (x y : Int) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∨
  (0 ≤ x ∧ y < 0 ∧ 5 * (y * y) ≤ x * x) ∨
  (x < 0 ∧ 0 ≤ y ∧ x * x ≤ 5 * (y * y))

private theorem pairNonneg5_add {x1 y1 x2 y2 : Int}
    (h1 : pairNonneg5 x1 y1) (h2 : pairNonneg5 x2 y2) :
    pairNonneg5 (x1 + x2) (y1 + y2) := by
  have add_pp : ∀ {u v a b : Int}, pairNonneg5 u v → 0 ≤ a → 0 ≤ b → pairNonneg5 (u + a) (v + b) := by
    intro u v a b huv ha hb
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
    · left; exact ⟨by omega, by omega⟩
    · by_cases hvb : 0 ≤ v + b
      · left; exact ⟨by omega, hvb⟩
      · right; left; refine ⟨by omega, by omega, ?_⟩
        have h1 : (-(v + b)) * (-(v + b)) ≤ (-v) * (-v) := int_sq_le_of_nonneg (by omega) (by omega)
        have h2 : u * u ≤ (u + a) * (u + a) := int_sq_le_of_nonneg hu (by omega)
        have hs1 : (-(v + b)) * (-(v + b)) = (v + b) * (v + b) := by simp [Int.neg_mul, Int.mul_neg]
        have hs2 : (-v) * (-v) = v * v := by simp [Int.neg_mul, Int.mul_neg]
        omega
    · by_cases hua : 0 ≤ u + a
      · left; exact ⟨hua, by omega⟩
      · right; right; refine ⟨by omega, by omega, ?_⟩
        have h1 : (-(u + a)) * (-(u + a)) ≤ (-u) * (-u) := int_sq_le_of_nonneg (by omega) (by omega)
        have h2 : v * v ≤ (v + b) * (v + b) := int_sq_le_of_nonneg hv (by omega)
        have hs1 : (-(u + a)) * (-(u + a)) = (u + a) * (u + a) := by simp [Int.neg_mul, Int.mul_neg]
        have hs2 : (-u) * (-u) = u * u := by simp [Int.neg_mul, Int.mul_neg]
        omega
  have add_pm_pm : ∀ {a1 b1 a2 b2 : Int},
      0 ≤ a1 → b1 < 0 → 5 * (b1 * b1) ≤ a1 * a1 →
      0 ≤ a2 → b2 < 0 → 5 * (b2 * b2) ≤ a2 * a2 →
      pairNonneg5 (a1 + a2) (b1 + b2) := by
    intro a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2
    right; left; refine ⟨by omega, by omega, ?_⟩
    let c1 := -b1; let c2 := -b2
    have hc1 : 0 ≤ c1 := by omega
    have hc2 : 0 ≤ c2 := by omega
    have h1' : 5 * (c1 * c1) ≤ a1 * a1 := by
      have : c1 * c1 = b1 * b1 := by simp [c1, Int.neg_mul, Int.mul_neg]
      omega
    have h2' : 5 * (c2 * c2) ≤ a2 * a2 := by
      have : c2 * c2 = b2 * b2 := by simp [c2, Int.neg_mul, Int.mul_neg]
      omega
    have hprod : (5 * (c1 * c2)) * (5 * (c1 * c2)) ≤ (a1 * a2) * (a1 * a2) := by
      rw [int_5mul_pair_sq, int_mul_pair_sq]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_right h1' (Int.mul_nonneg (by omega) (Int.mul_nonneg hc2 hc2)))
        (Int.mul_le_mul_of_nonneg_left h2' (Int.mul_nonneg ha1 ha1))
    have hcross : 5 * (c1 * c2) ≤ a1 * a2 := int_le_of_sq_le (Int.mul_nonneg ha1 ha2) hprod
    have hexp1 : (a1 + a2) * (a1 + a2) = a1 * a1 + 2 * (a1 * a2) + a2 * a2 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_comm a2 a1]; omega
    have hexp2 : (b1 + b2) * (b1 + b2) = c1 * c1 + 2 * (c1 * c2) + c2 * c2 := by
      have : b1 + b2 = -(c1 + c2) := by omega
      rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      simp only [Int.add_mul, Int.mul_add, Int.mul_comm c2 c1]; omega
    omega
  have add_mp_mp : ∀ {a1 b1 a2 b2 : Int},
      a1 < 0 → 0 ≤ b1 → a1 * a1 ≤ 5 * (b1 * b1) →
      a2 < 0 → 0 ≤ b2 → a2 * a2 ≤ 5 * (b2 * b2) →
      pairNonneg5 (a1 + a2) (b1 + b2) := by
    intro a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2
    right; right; refine ⟨by omega, by omega, ?_⟩
    let c1 := -a1; let c2 := -a2
    have hc1 : 0 ≤ c1 := by omega
    have hc2 : 0 ≤ c2 := by omega
    have h1' : c1 * c1 ≤ 5 * (b1 * b1) := by
      have : c1 * c1 = a1 * a1 := by simp [c1, Int.neg_mul, Int.mul_neg]
      omega
    have h2' : c2 * c2 ≤ 5 * (b2 * b2) := by
      have : c2 * c2 = a2 * a2 := by simp [c2, Int.neg_mul, Int.mul_neg]
      omega
    have hprod : (c1 * c2) * (c1 * c2) ≤ (5 * (b1 * b2)) * (5 * (b1 * b2)) := by
      rw [int_mul_pair_sq, int_5mul_pair_sq]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_right h1' (Int.mul_nonneg hc2 hc2))
        (Int.mul_le_mul_of_nonneg_left h2' (Int.mul_nonneg (by omega) (Int.mul_nonneg hb1 hb1)))
    have hcross : c1 * c2 ≤ 5 * (b1 * b2) :=
      int_le_of_sq_le (Int.mul_nonneg (by omega) (Int.mul_nonneg hb1 hb2)) hprod
    have hexp1 : (a1 + a2) * (a1 + a2) = c1 * c1 + 2 * (c1 * c2) + c2 * c2 := by
      have : a1 + a2 = -(c1 + c2) := by omega
      rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      simp only [Int.add_mul, Int.mul_add, Int.mul_comm c2 c1]; omega
    have hexp2 : (b1 + b2) * (b1 + b2) = b1 * b1 + 2 * (b1 * b2) + b2 * b2 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_comm b2 b1]; omega
    omega
  have add_pm_mp : ∀ {a b c d : Int},
      0 ≤ a → b < 0 → 5 * (b * b) ≤ a * a →
      c < 0 → 0 ≤ d → c * c ≤ 5 * (d * d) →
      pairNonneg5 (a + c) (b + d) := by
    intro a b c d ha hb h1 hc hd h2
    let B := -b; let C := -c
    have hB : 0 ≤ B := by omega
    have hC : 0 ≤ C := by omega
    have h1' : 5 * (B * B) ≤ a * a := by
      have : B * B = b * b := by simp [B, Int.neg_mul, Int.mul_neg]
      omega
    have h2' : C * C ≤ 5 * (d * d) := by
      have : C * C = c * c := by simp [C, Int.neg_mul, Int.mul_neg]
      omega
    have heqX : a + c = a - C := by omega
    have heqY : b + d = d - B := by omega
    by_cases hX : 0 ≤ a + c
    · by_cases hY : 0 ≤ b + d
      · left; exact ⟨hX, hY⟩
      · right; left; refine ⟨hX, by omega, ?_⟩
        have hsub := quad5_sub_ge ha hB hC hd (by omega) (by omega) h1' h2'
        have hy : (b + d) * (b + d) = (B - d) * (B - d) := by
          have : b + d = -(B - d) := by omega
          rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [heqX, hy]; exact hsub
    · by_cases hY : 0 ≤ b + d
      · right; right; refine ⟨by omega, hY, ?_⟩
        have hsub := quad5_sub_le ha hB hC hd (by omega) (by omega) h1' h2'
        have hx : (a + c) * (a + c) = (C - a) * (C - a) := by
          have : a + c = -(C - a) := by omega
          rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [hx, heqY]; exact hsub
      · exfalso
        have hsq1 : a * a < C * C := int_sq_lt_of_nonneg ha (by omega)
        have hsq2 : d * d < B * B := int_sq_lt_of_nonneg hd (by omega)
        omega
  rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1, hle1⟩ | ⟨hx1, hy1, hle1⟩
  · rw [Int.add_comm x1 x2, Int.add_comm y1 y2]; exact add_pp h2 hx1 hy1
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hle2⟩ | ⟨hx2, hy2, hle2⟩
    · exact add_pp (Or.inr (Or.inl ⟨hx1, hy1, hle1⟩)) hx2 hy2
    · exact add_pm_pm hx1 hy1 hle1 hx2 hy2 hle2
    · exact add_pm_mp hx1 hy1 hle1 hx2 hy2 hle2
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hle2⟩ | ⟨hx2, hy2, hle2⟩
    · exact add_pp (Or.inr (Or.inr ⟨hx1, hy1, hle1⟩)) hx2 hy2
    · rw [Int.add_comm x1 x2, Int.add_comm y1 y2]
      exact add_pm_mp hx2 hy2 hle2 hx1 hy1 hle1
    · exact add_mp_mp hx1 hy1 hle1 hx2 hy2 hle2

private theorem pairNonneg5_mul {x1 y1 x2 y2 : Int}
    (h1 : pairNonneg5 x1 y1) (h2 : pairNonneg5 x2 y2) :
    pairNonneg5 (x1 * x2 + 5 * (y1 * y2)) (x1 * y2 + y1 * x2) := by
  let X3 := x1 * x2 + 5 * (y1 * y2)
  let Y3 := x1 * y2 + y1 * x2
  have hnorm : X3 * X3 - 5 * (Y3 * Y3) = (x1 * x1 - 5 * (y1 * y1)) * (x2 * x2 - 5 * (y2 * y2)) := by
    have e2 : (x1 * x2) * (5 * (y1 * y2)) = 5 * ((x1 * y2) * (y1 * x2)) := by ac_rfl
    have e3 : (5 * (y1 * y2)) * (5 * (y1 * y2)) = 25 * ((y1 * y1) * (y2 * y2)) := by
      have : (5 * (y1 * y2)) * (5 * (y1 * y2)) = (5 * 5) * ((y1 * y1) * (y2 * y2)) := by ac_rfl
      rw [this]; omega
    have hX3 : X3 * X3 = (x1 * x1) * (x2 * x2) + 10 * ((x1 * y2) * (y1 * x2)) + 25 * ((y1 * y1) * (y2 * y2)) := by
      have e1 : X3 * X3 = (x1 * x2) * (x1 * x2) + 2 * ((x1 * x2) * (5 * (y1 * y2))) + (5 * (y1 * y2)) * (5 * (y1 * y2)) := by
        simp only [X3, Int.add_mul, Int.mul_add, Int.mul_comm (5 * (y1 * y2)) (x1 * x2)]; omega
      rw [e1, int_mul_pair_sq, e2, e3]; omega
    have hY3 : Y3 * Y3 = (x1 * x1) * (y2 * y2) + 2 * ((x1 * y2) * (y1 * x2)) + (y1 * y1) * (x2 * x2) := by
      simp only [Y3, Int.add_mul, Int.mul_add, Int.mul_comm (y1 * x2) (x1 * y2), int_mul_pair_sq]; omega
    have a1 : (x1 * x1) * (5 * (y2 * y2)) = 5 * ((x1 * x1) * (y2 * y2)) := by ac_rfl
    have a2 : (5 * (y1 * y1)) * (x2 * x2) = 5 * ((y1 * y1) * (x2 * x2)) := by ac_rfl
    have a3 : (5 * (y1 * y1)) * (5 * (y2 * y2)) = 25 * ((y1 * y1) * (y2 * y2)) := by
      have : (5 * (y1 * y1)) * (5 * (y2 * y2)) = (5 * 5) * ((y1 * y1) * (y2 * y2)) := by ac_rfl
      rw [this]; omega
    have hR : (x1 * x1 - 5 * (y1 * y1)) * (x2 * x2 - 5 * (y2 * y2)) =
        (x1 * x1) * (x2 * x2) - 5 * ((x1 * x1) * (y2 * y2)) - 5 * ((y1 * y1) * (x2 * x2)) + 25 * ((y1 * y1) * (y2 * y2)) := by
      simp only [Int.sub_mul, Int.mul_sub, a1, a2, a3]; omega
    rw [hX3, hY3, hR]; omega
  have mul_nonneg_int : ∀ {k u v : Int}, 0 ≤ k → pairNonneg5 u v → pairNonneg5 (k * u) (k * v) := by
    intro k u v hk huv
    by_cases hk0 : k = 0
    · subst hk0; left; simp only [Int.zero_mul]; exact ⟨by decide, by decide⟩
    · have hkp : 0 < k := by omega
      have hsqk : 0 ≤ k * k := Int.mul_nonneg hk hk
      have h5kv : 5 * ((k * v) * (k * v)) = (k * k) * (5 * (v * v)) := by ac_rfl
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
      · left; exact ⟨Int.mul_nonneg hk hu, Int.mul_nonneg hk hv⟩
      · right; left; refine ⟨Int.mul_nonneg hk hu, Int.mul_neg_of_pos_of_neg hkp hv, ?_⟩
        rw [h5kv, int_mul_pair_sq]; exact Int.mul_le_mul_of_nonneg_left hle hsqk
      · right; right; refine ⟨Int.mul_neg_of_pos_of_neg hkp hu, Int.mul_nonneg hk hv, ?_⟩
        rw [h5kv, int_mul_pair_sq]; exact Int.mul_le_mul_of_nonneg_left hle hsqk
  have mul_sqrt5 : ∀ {u v : Int}, pairNonneg5 u v → pairNonneg5 (5 * v) u := by
    intro u v huv
    have h5v : (5 * v) * (5 * v) = 5 * (5 * (v * v)) := by ac_rfl
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
    · left; exact ⟨by omega, hu⟩
    · right; right; refine ⟨by omega, hu, ?_⟩; rw [h5v]; omega
    · right; left; refine ⟨by omega, hu, ?_⟩; rw [h5v]; omega
  have mul_pp_any : ∀ {a b u v : Int}, 0 ≤ a → 0 ≤ b → pairNonneg5 u v →
      pairNonneg5 (a * u + 5 * (b * v)) (a * v + b * u) := by
    intro a b u v ha hb huv
    have hsum := pairNonneg5_add (mul_nonneg_int ha huv) (mul_nonneg_int hb (mul_sqrt5 huv))
    have e1 : a * u + b * (5 * v) = a * u + 5 * (b * v) := by
      have : b * (5 * v) = 5 * (b * v) := by ac_rfl
      rw [this]
    rwa [e1] at hsum
  rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1, hle1⟩ | ⟨hx1, hy1, hle1⟩
  · exact mul_pp_any hx1 hy1 h2
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hle2⟩ | ⟨hx2, hy2, hle2⟩
    · have h := mul_pp_any hx2 hy2 (Or.inr (Or.inl ⟨hx1, hy1, hle1⟩))
      have e1 : x2 * x1 + 5 * (y2 * y1) = x1 * x2 + 5 * (y1 * y2) := by
        rw [Int.mul_comm x2 x1, Int.mul_comm y2 y1]
      have e2 : x2 * y1 + y2 * x1 = x1 * y2 + y1 * x2 := by
        rw [Int.mul_comm x2 y1, Int.mul_comm y2 x1, Int.add_comm]
      rwa [e1, e2] at h
    · have hX3 : 0 ≤ X3 := by
        have a1 : 0 ≤ x1 * x2 := Int.mul_nonneg hx1 hx2
        have a2 : 0 ≤ y1 * y2 := by
          have : y1 * y2 = (-y1) * (-y2) := by simp [Int.neg_mul, Int.mul_neg]
          rw [this]; exact Int.mul_nonneg (by omega) (by omega)
        omega
      have hY3 : Y3 ≤ 0 := by
        have a1 : x1 * y2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx1 (by omega)
        have a2 : y1 * x2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hx2
        omega
      have hposnorm : 0 ≤ X3 * X3 - 5 * (Y3 * Y3) := by
        rw [hnorm]; exact Int.mul_nonneg (by omega) (by omega)
      change pairNonneg5 X3 Y3
      by_cases hY0 : Y3 = 0
      · left; exact ⟨hX3, by omega⟩
      · right; left; exact ⟨hX3, by omega, by omega⟩
    · have hnegnorm : X3 * X3 - 5 * (Y3 * Y3) ≤ 0 := by
        rw [hnorm]; exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have a1 : 0 ≤ x1 * y2 := Int.mul_nonneg hx1 hy2
      have a2 : 0 < y1 * x2 := by
        have : y1 * x2 = (-y1) * (-x2) := by simp [Int.neg_mul, Int.mul_neg]
        rw [this]; exact Int.mul_pos (by omega) (by omega)
      change pairNonneg5 X3 Y3
      by_cases hX3 : 0 ≤ X3
      · left; exact ⟨hX3, by omega⟩
      · right; right; exact ⟨by omega, by omega, by omega⟩
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hle2⟩ | ⟨hx2, hy2, hle2⟩
    · have h := mul_pp_any hx2 hy2 (Or.inr (Or.inr ⟨hx1, hy1, hle1⟩))
      have e1 : x2 * x1 + 5 * (y2 * y1) = x1 * x2 + 5 * (y1 * y2) := by
        rw [Int.mul_comm x2 x1, Int.mul_comm y2 y1]
      have e2 : x2 * y1 + y2 * x1 = x1 * y2 + y1 * x2 := by
        rw [Int.mul_comm x2 y1, Int.mul_comm y2 x1, Int.add_comm]
      rwa [e1, e2] at h
    · have hnegnorm : X3 * X3 - 5 * (Y3 * Y3) ≤ 0 := by
        rw [hnorm]; exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      have a1 : 0 < x1 * y2 := by
        have : x1 * y2 = (-x1) * (-y2) := by simp [Int.neg_mul, Int.mul_neg]
        rw [this]; exact Int.mul_pos (by omega) (by omega)
      have a2 : 0 ≤ y1 * x2 := Int.mul_nonneg hy1 hx2
      change pairNonneg5 X3 Y3
      by_cases hX3 : 0 ≤ X3
      · left; exact ⟨hX3, by omega⟩
      · right; right; exact ⟨by omega, by omega, by omega⟩
    · have hX3 : 0 ≤ X3 := by
        have a1 : 0 < x1 * x2 := by
          have : x1 * x2 = (-x1) * (-x2) := by simp [Int.neg_mul, Int.mul_neg]
          rw [this]; exact Int.mul_pos (by omega) (by omega)
        have a2 : 0 ≤ y1 * y2 := Int.mul_nonneg hy1 hy2
        omega
      have hY3 : Y3 ≤ 0 := by
        have a1 : x1 * y2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hy2
        have a2 : y1 * x2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hy1 (by omega)
        omega
      have hposnorm : 0 ≤ X3 * X3 - 5 * (Y3 * Y3) := by
        rw [hnorm]
        have : (x1 * x1 - 5 * (y1 * y1)) * (x2 * x2 - 5 * (y2 * y2)) =
               (5 * (y1 * y1) - x1 * x1) * (5 * (y2 * y2) - x2 * x2) := by
          simp only [Int.sub_mul, Int.mul_sub]; omega
        rw [this]; exact Int.mul_nonneg (by omega) (by omega)
      change pairNonneg5 X3 Y3
      by_cases hY0 : Y3 = 0
      · left; exact ⟨hX3, by omega⟩
      · right; left; exact ⟨hX3, by omega, by omega⟩

theorem nonneg_add {u v : ZPhi} (hu : nonneg u) (hv : nonneg v) : nonneg (u + v) := by
  unfold nonneg at hu hv ⊢
  rw [X_add, Y_add]
  exact pairNonneg5_add hu hv

theorem nonneg_mul {u v : ZPhi} (hu : nonneg u) (hv : nonneg v) : nonneg (u * v) := by
  have hm := pairNonneg5_mul hu hv
  have ⟨hX, hY⟩ := XY_mul u v
  rw [← hX, ← hY] at hm
  unfold nonneg
  have e1 : (2 * (u * v).X) * (2 * (u * v).X) = 4 * ((u * v).X * (u * v).X) := by
    have : (2 * (u * v).X) * (2 * (u * v).X) = (2 * 2) * ((u * v).X * (u * v).X) := by ac_rfl
    rw [this]; omega
  have e2 : (2 * (u * v).Y) * (2 * (u * v).Y) = 4 * ((u * v).Y * (u * v).Y) := by
    have : (2 * (u * v).Y) * (2 * (u * v).Y) = (2 * 2) * ((u * v).Y * (u * v).Y) := by ac_rfl
    rw [this]; omega
  rcases hm with ⟨hx, hy⟩ | ⟨hx, hy, hle⟩ | ⟨hx, hy, hle⟩
  · left; exact ⟨by omega, by omega⟩
  · right; left; refine ⟨by omega, by omega, ?_⟩; omega
  · right; right; refine ⟨by omega, by omega, ?_⟩; omega

theorem nonneg_sq (u : ZPhi) : nonneg (u * u) := by
  rcases nonneg_total u with h | h
  · exact nonneg_mul h h
  · have : u * u = (-u) * (-u) := by rw [neg_mul, mul_neg, neg_neg]
    rw [this]; exact nonneg_mul h h

theorem mul_eq_zero {u v : ZPhi} (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · left; exact hu
  · right
    have h4n : 4 * u.norm = u.X * u.X - 5 * (u.Y * u.Y) := by
      have e1 : u.a * (2 * u.a) = 2 * (u.a * u.a) := by ac_rfl
      have e2 : u.b * (2 * u.a) = 2 * (u.a * u.b) := by ac_rfl
      simp only [norm, X, Y, Int.add_mul, Int.mul_add, Int.mul_assoc, e1, e2]; omega
    have hnu : u.norm ≠ 0 := by
      intro h0
      have hsq : u.X * u.X = 5 * (u.Y * u.Y) := by omega
      by_cases hy : u.Y = 0
      · have hx : u.X = 0 := by
          have : u.X * u.X = 0 := by rw [hsq, hy]; simp
          exact (Int.mul_eq_zero.mp this).elim id id
        apply hu; apply ext <;> simp only [X, Y] at hx hy <;> simp <;> omega
      · exact int_five_mul_sq_ne_sq u.X u.Y hy hsq
    have hcu : u.conj * u = ofInt u.norm := by
      have e1 : u.b * u.a = u.a * u.b := Int.mul_comm _ _
      apply ext <;> simp only [mul_a, mul_b, conj_a, conj_b, ofInt_a, ofInt_b, norm, Int.add_mul, Int.neg_mul, e1] <;> omega
    have hnv : ofInt u.norm * v = 0 := by
      calc ofInt u.norm * v = (u.conj * u) * v := by rw [hcu]
        _ = u.conj * (u * v) := mul_assoc _ _ _
        _ = u.conj * 0 := by rw [h]
        _ = 0 := mul_zero _
    have ha : u.norm * v.a = 0 := by
      have := congrArg ZPhi.a hnv; simp at this; exact this
    have hb : u.norm * v.b = 0 := by
      have := congrArg ZPhi.b hnv; simp at this; exact this
    exact ext ((Int.mul_eq_zero.mp ha).resolve_left hnu) ((Int.mul_eq_zero.mp hb).resolve_left hnu)

theorem le_refl (u : ZPhi) : le u u := by
  unfold le; rw [sub_eq_add_neg, add_neg_self]; exact nonneg_zero

theorem le_trans {u v w : ZPhi} (h1 : le u v) (h2 : le v w) : le u w := by
  unfold le at h1 h2 ⊢
  have : w - u = (w - v) + (v - u) := by apply ext <;> simp <;> omega
  rw [this]; exact nonneg_add h2 h1

theorem le_antisymm {u v : ZPhi} (h1 : le u v) (h2 : le v u) : u = v := by
  unfold le at h1 h2
  have hneg : u - v = -(v - u) := by apply ext <;> simp <;> omega
  rw [hneg] at h2
  have h0 : v - u = 0 := nonneg_antisymm h1 h2
  have ha := congrArg ZPhi.a h0; have hb := congrArg ZPhi.b h0
  simp at ha hb; apply ext <;> omega

theorem le_total (u v : ZPhi) : le u v ∨ le v u := by
  unfold le
  have hneg : u - v = -(v - u) := by apply ext <;> simp <;> omega
  rw [hneg]; exact nonneg_total (v - u)

theorem mul_le_mul_of_nonneg_left {a b c : ZPhi} (h : le a b) (hc : nonneg c) : le (c * a) (c * b) := by
  unfold le at h ⊢; rw [← mul_sub]; exact nonneg_mul hc h

theorem mul_le_mul_of_nonneg_right {a b c : ZPhi} (h : le a b) (hc : nonneg c) : le (a * c) (b * c) := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem sq_le_sq_of_nonneg {a b : ZPhi} (ha : nonneg a) (hab : le a b) : le (a * a) (b * b) := by
  have hb : nonneg b := by
    have : b = a + (b - a) := by apply ext <;> simp <;> omega
    rw [this]; exact nonneg_add ha hab
  exact le_trans (mul_le_mul_of_nonneg_left hab ha) (mul_le_mul_of_nonneg_right hab hb)

theorem sq_lt_sq_of_nonneg {a b : ZPhi} (ha : nonneg a) (hab : lt a b) : lt (a * a) (b * b) := by
  refine ⟨sq_le_sq_of_nonneg ha hab.1, ?_⟩
  intro heq
  have hdiff : (b - a) * (b + a) = 0 := by
    calc (b - a) * (b + a)
        = (b * b + b * a) - (a * b + a * a) := by rw [sub_mul, left_distrib, left_distrib]
      _ = (a * a + a * b) - (a * b + a * a) := by rw [← heq, mul_comm b a]
      _ = 0 := by apply ext <;> simp <;> omega
  rcases mul_eq_zero hdiff with hba | hbpa
  · apply hab.2
    have h1 := congrArg ZPhi.a hba; have h2 := congrArg ZPhi.b hba
    simp at h1 h2; apply ext <;> omega
  · have hb : nonneg b := by
      have : b = a + (b - a) := by apply ext <;> simp <;> omega
      rw [this]; exact nonneg_add ha hab.1
    have hna : -a = b := by
      have h1 := congrArg ZPhi.a hbpa; have h2 := congrArg ZPhi.b hbpa
      simp at h1 h2; apply ext <;> simp <;> omega
    have ha0 : a = 0 := nonneg_antisymm ha (by rw [hna]; exact hb)
    have hb0 : b = 0 := by rw [← hna, ha0]; decide
    exact hab.2 (ha0.trans hb0.symm)

theorem le_of_sq_le {a b : ZPhi} (hb : nonneg b) (h : le (a * a) (b * b)) : le a b := by
  rcases le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · subst heq; exact le_refl a
    · have hlt : lt (b * b) (a * a) := sq_lt_sq_of_nonneg hb ⟨hba, Ne.symm heq⟩
      exact False.elim (hlt.2 (le_antisymm h hlt.1).symm)

theorem two_mul_sq_ne_sq (u v : ZPhi) (hv : v ≠ 0) : u * u ≠ ofInt 2 * (v * v) := by
  intro heq
  suffices ∀ n : Nat, ∀ x y : ZPhi, x.a.natAbs + x.b.natAbs + y.a.natAbs + y.b.natAbs ≤ n →
      y ≠ 0 → x * x ≠ ofInt 2 * (y * y) from
    this (u.a.natAbs + u.b.natAbs + v.a.natAbs + v.b.natAbs) u v (Nat.le_refl _) hv heq
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih x y hbound hy hxy
  have h1 : x.a * x.a + x.b * x.b = 2 * (y.a * y.a + y.b * y.b) := by
    have := congrArg ZPhi.a hxy; simp at this; exact this
  have h2 : x.a * x.b + x.b * x.a + x.b * x.b = 2 * (y.a * y.b + y.b * y.a + y.b * y.b) := by
    have := congrArg ZPhi.b hxy; simp at this; exact this
  have mod2_sq : ∀ k : Int, (k * k) % 2 = 0 → k % 2 = 0 := by
    intro k hk
    have hm : ((k % 2) * (k % 2)) % 2 = 0 := by rw [← Int.mul_emod]; exact hk
    have hlt : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hlt with h0 | h1'
    · exact h0
    · rw [h1'] at hm; omega
  have hxb_even : x.b % 2 = 0 := by
    have : x.a * x.b = x.b * x.a := Int.mul_comm _ _
    exact mod2_sq x.b (by omega)
  have hxa_even : x.a % 2 = 0 := by
    have hxbeq : x.b = 2 * (x.b / 2) := by omega
    have hxb2 : x.b * x.b = 4 * ((x.b / 2) * (x.b / 2)) := by
      have : (2 * (x.b / 2)) * (2 * (x.b / 2)) = (2 * 2) * ((x.b / 2) * (x.b / 2)) := by ac_rfl
      conv => lhs; rw [hxbeq]
      rw [this]; omega
    exact mod2_sq x.a (by omega)
  let x' : ZPhi := ⟨x.a / 2, x.b / 2⟩
  have hxeq : x = ofInt 2 * x' := by apply ext <;> simp [x'] <;> omega
  have hy2 : y * y = ofInt 2 * (x' * x') := by
    have h4 : ofInt 2 * (ofInt 2 * (x' * x')) = ofInt 2 * (y * y) := by
      have hl : ofInt 2 * (ofInt 2 * (x' * x')) = (ofInt 2 * x') * (ofInt 2 * x') := by ac_rfl
      rw [hl, ← hxeq, hxy]
    have hdiff : ofInt 2 * (y * y - ofInt 2 * (x' * x')) = 0 := by
      rw [mul_sub, h4, sub_eq_add_neg, add_neg_self]
    have h0 := (mul_eq_zero hdiff).resolve_left (by decide)
    exact eq_of_sub_eq_zero h0
  have hx'ne : x' ≠ 0 := by
    intro hx0; rw [hx0, mul_zero, mul_zero] at hy2
    exact hy ((mul_eq_zero hy2).elim id id)
  have hlt_bound : y.a.natAbs + y.b.natAbs + x'.a.natAbs + x'.b.natAbs < n := by
    have hna1 : x'.a.natAbs * 2 = x.a.natAbs := by
      have : x.a = 2 * (x.a / 2) := by omega
      have hna := congrArg Int.natAbs this
      rw [Int.natAbs_mul] at hna
      change (x.a / 2).natAbs * 2 = x.a.natAbs; omega
    have hna2 : x'.b.natAbs * 2 = x.b.natAbs := by
      have : x.b = 2 * (x.b / 2) := by omega
      have hna := congrArg Int.natAbs this
      rw [Int.natAbs_mul] at hna
      change (x.b / 2).natAbs * 2 = x.b.natAbs; omega
    have hpos : 0 < x'.a.natAbs + x'.b.natAbs := by
      by_cases ha0 : x'.a = 0
      · by_cases hb0 : x'.b = 0
        · exfalso; exact hx'ne (ext ha0 hb0)
        · have := Int.natAbs_pos.mpr hb0; omega
      · have := Int.natAbs_pos.mpr ha0; omega
    omega
  exact ih (y.a.natAbs + y.b.natAbs + x'.a.natAbs + x'.b.natAbs) hlt_bound y x' (Nat.le_refl _) hx'ne hy2

end ZPhi

/-! ## Exact Ordered Ring `ZPhiSqrt2` = `Z[phi, sqrt(2)]` -/

structure ZPhiSqrt2 where
  u : ZPhi
  v : ZPhi
  deriving DecidableEq, Repr

namespace ZPhiSqrt2

def zero : ZPhiSqrt2 := ⟨0, 0⟩
def one : ZPhiSqrt2 := ⟨1, 0⟩
def phi : ZPhiSqrt2 := ⟨ZPhi.phi, 0⟩
def sqrt2 : ZPhiSqrt2 := ⟨0, 1⟩
def ofInt (n : Int) : ZPhiSqrt2 := ⟨ZPhi.ofInt n, 0⟩
def ofZPhi (x : ZPhi) : ZPhiSqrt2 := ⟨x, 0⟩
def neg (x : ZPhiSqrt2) : ZPhiSqrt2 := ⟨-x.u, -x.v⟩
def add (x y : ZPhiSqrt2) : ZPhiSqrt2 := ⟨x.u + y.u, x.v + y.v⟩
def sub (x y : ZPhiSqrt2) : ZPhiSqrt2 := ⟨x.u - y.u, x.v - y.v⟩
def mul (x y : ZPhiSqrt2) : ZPhiSqrt2 :=
  ⟨x.u * y.u + ZPhi.ofInt 2 * (x.v * y.v), x.u * y.v + x.v * y.u⟩

instance : Zero ZPhiSqrt2 := ⟨zero⟩
instance : One ZPhiSqrt2 := ⟨one⟩
instance : Neg ZPhiSqrt2 := ⟨neg⟩
instance : Add ZPhiSqrt2 := ⟨add⟩
instance : Sub ZPhiSqrt2 := ⟨sub⟩
instance : Mul ZPhiSqrt2 := ⟨mul⟩

@[ext] theorem ext {x y : ZPhiSqrt2} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; simp only at hu hv; subst hu; subst hv; rfl

@[simp] theorem zero_u : (0 : ZPhiSqrt2).u = 0 := rfl
@[simp] theorem zero_v : (0 : ZPhiSqrt2).v = 0 := rfl
@[simp] theorem one_u : (1 : ZPhiSqrt2).u = 1 := rfl
@[simp] theorem one_v : (1 : ZPhiSqrt2).v = 0 := rfl
@[simp] theorem ofInt_u (n : Int) : (ofInt n).u = ZPhi.ofInt n := rfl
@[simp] theorem ofInt_v (n : Int) : (ofInt n).v = 0 := rfl
@[simp] theorem neg_u (x : ZPhiSqrt2) : (-x).u = -x.u := rfl
@[simp] theorem neg_v (x : ZPhiSqrt2) : (-x).v = -x.v := rfl
@[simp] theorem add_u (x y : ZPhiSqrt2) : (x + y).u = x.u + y.u := rfl
@[simp] theorem add_v (x y : ZPhiSqrt2) : (x + y).v = x.v + y.v := rfl
@[simp] theorem sub_u (x y : ZPhiSqrt2) : (x - y).u = x.u - y.u := rfl
@[simp] theorem sub_v (x y : ZPhiSqrt2) : (x - y).v = x.v - y.v := rfl
@[simp] theorem mul_u (x y : ZPhiSqrt2) : (x * y).u = x.u * y.u + ZPhi.ofInt 2 * (x.v * y.v) := rfl
@[simp] theorem mul_v (x y : ZPhiSqrt2) : (x * y).v = x.u * y.v + x.v * y.u := rfl

theorem add_comm (x y : ZPhiSqrt2) : x + y = y + x := by apply ext <;> exact ZPhi.add_comm _ _
theorem add_assoc (x y z : ZPhiSqrt2) : x + y + z = x + (y + z) := by apply ext <;> exact ZPhi.add_assoc _ _ _
theorem zero_add (x : ZPhiSqrt2) : 0 + x = x := by apply ext <;> exact ZPhi.zero_add _
theorem add_zero (x : ZPhiSqrt2) : x + 0 = x := by apply ext <;> exact ZPhi.add_zero _
theorem neg_neg (x : ZPhiSqrt2) : -(-x) = x := by apply ext <;> exact ZPhi.neg_neg _
theorem neg_add (x y : ZPhiSqrt2) : -(x + y) = -x + -y := by apply ext <;> exact ZPhi.neg_add _ _
theorem add_neg_self (x : ZPhiSqrt2) : x + (-x) = 0 := by apply ext <;> exact ZPhi.add_neg_self _
theorem sub_eq_add_neg (x y : ZPhiSqrt2) : x - y = x + (-y) := by apply ext <;> exact ZPhi.sub_eq_add_neg _ _

theorem mul_comm (x y : ZPhiSqrt2) : x * y = y * x := by
  apply ext <;> simp only [mul_u, mul_v]
  · rw [ZPhi.mul_comm x.u y.u, ZPhi.mul_comm x.v y.v]
  · rw [ZPhi.mul_comm x.u y.v, ZPhi.mul_comm x.v y.u, ZPhi.add_comm]

theorem mul_assoc (x y z : ZPhiSqrt2) : x * y * z = x * (y * z) := by
  apply ext <;> simp only [mul_u, mul_v, ZPhi.left_distrib, ZPhi.right_distrib]
  · have e1 : x.u * y.u * z.u = x.u * (y.u * z.u) := by ac_rfl
    have e2 : ZPhi.ofInt 2 * (x.v * y.v) * z.u = ZPhi.ofInt 2 * (x.v * (y.v * z.u)) := by ac_rfl
    have e3 : ZPhi.ofInt 2 * (x.u * y.v * z.v) = x.u * (ZPhi.ofInt 2 * (y.v * z.v)) := by ac_rfl
    have e4 : ZPhi.ofInt 2 * (x.v * y.u * z.v) = ZPhi.ofInt 2 * (x.v * (y.u * z.v)) := by ac_rfl
    rw [e1, e2, e3, e4]; ac_rfl
  · have e1 : x.u * y.u * z.v = x.u * (y.u * z.v) := by ac_rfl
    have e2 : ZPhi.ofInt 2 * (x.v * y.v) * z.v = x.v * (ZPhi.ofInt 2 * (y.v * z.v)) := by ac_rfl
    have e3 : x.u * y.v * z.u = x.u * (y.v * z.u) := by ac_rfl
    have e4 : x.v * y.u * z.u = x.v * (y.u * z.u) := by ac_rfl
    rw [e1, e2, e3, e4]; ac_rfl

theorem left_distrib (x y z : ZPhiSqrt2) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp only [mul_u, mul_v, add_u, add_v, ZPhi.left_distrib] <;> ac_rfl

theorem right_distrib (x y z : ZPhiSqrt2) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : ZPhiSqrt2) : (-x) * y = -(x * y) := by
  apply ext <;> simp only [mul_u, mul_v, neg_u, neg_v, ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_add]

theorem mul_neg (x y : ZPhiSqrt2) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem sub_mul (x y z : ZPhiSqrt2) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_sub (x y z : ZPhiSqrt2) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem one_mul (x : ZPhiSqrt2) : 1 * x = x := by
  apply ext <;> simp only [mul_u, mul_v, one_u, one_v, ZPhi.one_mul, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.add_zero]

theorem mul_one (x : ZPhiSqrt2) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : ZPhiSqrt2) : 0 * x = 0 := by
  apply ext <;> simp only [mul_u, mul_v, zero_u, zero_v, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.add_zero]

theorem mul_zero (x : ZPhiSqrt2) : x * 0 = 0 := by rw [mul_comm, zero_mul]

instance : Std.Associative (α := ZPhiSqrt2) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := ZPhiSqrt2) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := ZPhiSqrt2) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := ZPhiSqrt2) (· * ·) := ⟨mul_comm⟩

/-- Exact decidable nonnegativity predicate for `u + v*sqrt(2)` over `ZPhi`. -/
def nonneg (x : ZPhiSqrt2) : Prop :=
  (ZPhi.nonneg x.u ∧ ZPhi.nonneg x.v) ∨
  (ZPhi.nonneg x.u ∧ ZPhi.lt x.v 0 ∧ ZPhi.le (ZPhi.ofInt 2 * (x.v * x.v)) (x.u * x.u)) ∨
  (ZPhi.lt x.u 0 ∧ ZPhi.nonneg x.v ∧ ZPhi.le (x.u * x.u) (ZPhi.ofInt 2 * (x.v * x.v)))

instance (x : ZPhiSqrt2) : Decidable (nonneg x) := by unfold nonneg; infer_instance

def le (x y : ZPhiSqrt2) : Prop := nonneg (y - x)

instance (x y : ZPhiSqrt2) : Decidable (le x y) := by unfold le; infer_instance

theorem nonneg_zero : nonneg 0 := by decide
theorem nonneg_one : nonneg 1 := by decide
theorem nonneg_sqrt2 : nonneg sqrt2 := by decide

private theorem zphi_nonneg_two : ZPhi.nonneg (ZPhi.ofInt 2) := by decide

private theorem zphi_neg_of_lt_zero {a : ZPhi} (h : ZPhi.lt a 0) : ZPhi.nonneg (-a) := by
  have h1 : ZPhi.nonneg (0 - a) := h.1
  have : (0 : ZPhi) - a = -a := by apply ZPhi.ext <;> simp
  rwa [this] at h1

private theorem zphi_neg_sq (a : ZPhi) : (-a) * (-a) = a * a := by
  rw [ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_neg]

private theorem zphi_lt_zero_of_not_nonneg {a : ZPhi} (h : ¬ ZPhi.nonneg a) : ZPhi.lt a 0 := by
  refine ⟨?_, ?_⟩
  · have : (0 : ZPhi) - a = -a := by apply ZPhi.ext <;> simp
    rw [this]; exact (ZPhi.nonneg_total a).resolve_left h
  · intro ha0; subst ha0; exact h ZPhi.nonneg_zero

private theorem zphi_not_nonneg_of_lt_zero {a : ZPhi} (h : ZPhi.lt a 0) : ¬ ZPhi.nonneg a := by
  intro ha; exact h.2 (ZPhi.nonneg_antisymm ha (zphi_neg_of_lt_zero h))

private theorem zphi_sq_add (p q : ZPhi) :
    (p + q) * (p + q) = p * p + ZPhi.ofInt 2 * (p * q) + q * q := by
  rw [ZPhi.left_distrib, ZPhi.right_distrib, ZPhi.right_distrib, ZPhi.two_mul, ZPhi.mul_comm q p]
  ac_rfl

private theorem quad2_sub_ge {a b c d : ZPhi}
    (_ha : ZPhi.nonneg a) (_hb : ZPhi.nonneg b) (_hc : ZPhi.nonneg c) (hd : ZPhi.nonneg d)
    (hac : ZPhi.le c a) (hbd : ZPhi.le d b)
    (h1 : ZPhi.le (ZPhi.ofInt 2 * (b * b)) (a * a))
    (h2 : ZPhi.le (c * c) (ZPhi.ofInt 2 * (d * d))) :
    ZPhi.le (ZPhi.ofInt 2 * ((b - d) * (b - d))) ((a - c) * (a - c)) := by
  let x := a - c
  let y := b - d
  change ZPhi.le (ZPhi.ofInt 2 * (y * y)) (x * x)
  have hx : ZPhi.nonneg x := hac
  have hy : ZPhi.nonneg y := hbd
  rcases ZPhi.le_total (ZPhi.ofInt 2 * (y * y)) (x * x) with hok | hbad
  · exact hok
  · by_cases heq : x * x = ZPhi.ofInt 2 * (y * y)
    · rw [heq]; exact ZPhi.le_refl _
    · exfalso
      have hlt : ZPhi.lt (x * x) (ZPhi.ofInt 2 * (y * y)) := ⟨hbad, heq⟩
      have haeq : a = x + c := by apply ZPhi.ext <;> simp [x] <;> omega
      have hbeq : b = y + d := by apply ZPhi.ext <;> simp [y] <;> omega
      have hident : ZPhi.ofInt 2 * (x * c - ZPhi.ofInt 2 * (y * d)) +
          ((x * x - ZPhi.ofInt 2 * (y * y)) + (c * c - ZPhi.ofInt 2 * (d * d))) =
          a * a - ZPhi.ofInt 2 * (b * b) := by
        rw [haeq, hbeq, zphi_sq_add x c, zphi_sq_add y d]
        simp only [ZPhi.left_distrib, ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.mul_neg]
        ac_rfl
      have hdiff_nn : ZPhi.nonneg (ZPhi.ofInt 2 * (x * c - ZPhi.ofInt 2 * (y * d)) +
          ((x * x - ZPhi.ofInt 2 * (y * y)) + (c * c - ZPhi.ofInt 2 * (d * d)))) := by
        rw [hident]; exact h1
      have hpos_sum : ZPhi.nonneg (ZPhi.ofInt 2 * (x * c - ZPhi.ofInt 2 * (y * d))) := by
        have hcomb := ZPhi.nonneg_add hdiff_nn (ZPhi.nonneg_add hlt.1 h2)
        have hsimp : (ZPhi.ofInt 2 * (x * c - ZPhi.ofInt 2 * (y * d)) +
            ((x * x - ZPhi.ofInt 2 * (y * y)) + (c * c - ZPhi.ofInt 2 * (d * d)))) +
            ((ZPhi.ofInt 2 * (y * y) - x * x) + (ZPhi.ofInt 2 * (d * d) - c * c)) =
            ZPhi.ofInt 2 * (x * c - ZPhi.ofInt 2 * (y * d)) := by
          apply ZPhi.ext <;> simp <;> omega
        rwa [hsimp] at hcomb
      have hne_xc : x * c ≠ ZPhi.ofInt 2 * (y * d) := by
        intro hEq
        have h0 : ZPhi.ofInt 2 * (x * c - ZPhi.ofInt 2 * (y * d)) = 0 := by
          rw [hEq, ZPhi.sub_eq_add_neg, ZPhi.add_neg_self, ZPhi.mul_zero]
        rw [h0, ZPhi.zero_add] at hdiff_nn
        have hneg_sum : -((x * x - ZPhi.ofInt 2 * (y * y)) + (c * c - ZPhi.ofInt 2 * (d * d))) =
            (ZPhi.ofInt 2 * (y * y) - x * x) + (ZPhi.ofInt 2 * (d * d) - c * c) := by
          apply ZPhi.ext <;> simp <;> omega
        have hsum0 := ZPhi.nonneg_antisymm hdiff_nn (by rw [hneg_sum]; exact ZPhi.nonneg_add hlt.1 h2)
        have h0' : (ZPhi.ofInt 2 * (y * y) - x * x) + (ZPhi.ofInt 2 * (d * d) - c * c) = 0 := by
          rw [← hneg_sum, hsum0]; decide
        have hneg_part : -(ZPhi.ofInt 2 * (y * y) - x * x) = ZPhi.ofInt 2 * (d * d) - c * c := by
          have h1a := congrArg ZPhi.a h0'; have h1b := congrArg ZPhi.b h0'
          simp at h1a h1b; apply ZPhi.ext <;> simp <;> omega
        have hxy0 := ZPhi.nonneg_antisymm hlt.1 (by rw [hneg_part]; exact h2)
        exact heq (ZPhi.eq_of_sub_eq_zero hxy0).symm
      have hxc_le : ZPhi.le (ZPhi.ofInt 2 * (y * d)) (x * c) := by
        unfold ZPhi.le
        rcases ZPhi.nonneg_total (x * c - ZPhi.ofInt 2 * (y * d)) with hok2 | hbad2
        · exact hok2
        · exfalso
          have h0 := ZPhi.nonneg_antisymm hpos_sum
            (by rw [← ZPhi.mul_neg]; exact ZPhi.nonneg_mul zphi_nonneg_two hbad2)
          have hsub0 := (ZPhi.mul_eq_zero h0).resolve_left (by decide)
          exact hne_xc (ZPhi.eq_of_sub_eq_zero hsub0)
      have hsq_lt := ZPhi.sq_lt_sq_of_nonneg (ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_mul hy hd)) ⟨hxc_le, Ne.symm hne_xc⟩
      have hL : (ZPhi.ofInt 2 * (y * d)) * (ZPhi.ofInt 2 * (y * d)) =
          (ZPhi.ofInt 2 * (y * y)) * (ZPhi.ofInt 2 * (d * d)) := by ac_rfl
      have hR : (x * c) * (x * c) = (x * x) * (c * c) := by ac_rfl
      have hle_prod : ZPhi.le ((x * x) * (c * c)) ((ZPhi.ofInt 2 * (y * y)) * (ZPhi.ofInt 2 * (d * d))) :=
        ZPhi.le_trans
          (ZPhi.mul_le_mul_of_nonneg_right hlt.1 (ZPhi.nonneg_sq c))
          (ZPhi.mul_le_mul_of_nonneg_left h2 (ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_sq y)))
      rw [hL, hR] at hsq_lt
      exact hsq_lt.2 (ZPhi.le_antisymm hsq_lt.1 hle_prod)

private theorem quad2_sub_le {a b c d : ZPhi}
    (ha : ZPhi.nonneg a) (_hb : ZPhi.nonneg b) (_hc : ZPhi.nonneg c) (_hd : ZPhi.nonneg d)
    (hac : ZPhi.le a c) (hbd : ZPhi.le b d)
    (h1 : ZPhi.le (ZPhi.ofInt 2 * (b * b)) (a * a))
    (h2 : ZPhi.le (c * c) (ZPhi.ofInt 2 * (d * d))) :
    ZPhi.le ((c - a) * (c - a)) (ZPhi.ofInt 2 * ((d - b) * (d - b))) := by
  let x := c - a
  let y := d - b
  change ZPhi.le (x * x) (ZPhi.ofInt 2 * (y * y))
  have hx : ZPhi.nonneg x := hac
  have hy : ZPhi.nonneg y := hbd
  rcases ZPhi.le_total (x * x) (ZPhi.ofInt 2 * (y * y)) with hok | hbad
  · exact hok
  · by_cases heq : ZPhi.ofInt 2 * (y * y) = x * x
    · rw [heq]; exact ZPhi.le_refl _
    · exfalso
      have hlt : ZPhi.lt (ZPhi.ofInt 2 * (y * y)) (x * x) := ⟨hbad, heq⟩
      have hceq : c = x + a := by apply ZPhi.ext <;> simp [x] <;> omega
      have hdeq : d = y + b := by apply ZPhi.ext <;> simp [y] <;> omega
      have hident : ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (y * b) - x * a) +
          ((ZPhi.ofInt 2 * (y * y) - x * x) + (ZPhi.ofInt 2 * (b * b) - a * a)) =
          ZPhi.ofInt 2 * (d * d) - c * c := by
        rw [hceq, hdeq, zphi_sq_add x a, zphi_sq_add y b]
        simp only [ZPhi.left_distrib, ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.mul_neg]
        ac_rfl
      have hdiff_nn : ZPhi.nonneg (ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (y * b) - x * a) +
          ((ZPhi.ofInt 2 * (y * y) - x * x) + (ZPhi.ofInt 2 * (b * b) - a * a))) := by
        rw [hident]; exact h2
      have hpos_sum : ZPhi.nonneg (ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (y * b) - x * a)) := by
        have hcomb := ZPhi.nonneg_add hdiff_nn (ZPhi.nonneg_add hlt.1 h1)
        have hsimp : (ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (y * b) - x * a) +
            ((ZPhi.ofInt 2 * (y * y) - x * x) + (ZPhi.ofInt 2 * (b * b) - a * a))) +
            ((x * x - ZPhi.ofInt 2 * (y * y)) + (a * a - ZPhi.ofInt 2 * (b * b))) =
            ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (y * b) - x * a) := by
          apply ZPhi.ext <;> simp <;> omega
        rwa [hsimp] at hcomb
      have hne_xa : x * a ≠ ZPhi.ofInt 2 * (y * b) := by
        intro hEq
        have h0 : ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (y * b) - x * a) = 0 := by
          rw [hEq, ZPhi.sub_eq_add_neg, ZPhi.add_neg_self, ZPhi.mul_zero]
        rw [h0, ZPhi.zero_add] at hdiff_nn
        have hneg_sum : -((ZPhi.ofInt 2 * (y * y) - x * x) + (ZPhi.ofInt 2 * (b * b) - a * a)) =
            (x * x - ZPhi.ofInt 2 * (y * y)) + (a * a - ZPhi.ofInt 2 * (b * b)) := by
          apply ZPhi.ext <;> simp <;> omega
        have hsum0 := ZPhi.nonneg_antisymm hdiff_nn (by rw [hneg_sum]; exact ZPhi.nonneg_add hlt.1 h1)
        have h0' : (x * x - ZPhi.ofInt 2 * (y * y)) + (a * a - ZPhi.ofInt 2 * (b * b)) = 0 := by
          rw [← hneg_sum, hsum0]; decide
        have hneg_part : -(x * x - ZPhi.ofInt 2 * (y * y)) = a * a - ZPhi.ofInt 2 * (b * b) := by
          have h1a := congrArg ZPhi.a h0'; have h1b := congrArg ZPhi.b h0'
          simp at h1a h1b; apply ZPhi.ext <;> simp <;> omega
        have hxy0 := ZPhi.nonneg_antisymm hlt.1 (by rw [hneg_part]; exact h1)
        exact heq (ZPhi.eq_of_sub_eq_zero hxy0).symm
      have hxa_le : ZPhi.le (x * a) (ZPhi.ofInt 2 * (y * b)) := by
        unfold ZPhi.le
        rcases ZPhi.nonneg_total (ZPhi.ofInt 2 * (y * b) - x * a) with hok2 | hbad2
        · exact hok2
        · exfalso
          have h0 := ZPhi.nonneg_antisymm hpos_sum
            (by rw [← ZPhi.mul_neg]; exact ZPhi.nonneg_mul zphi_nonneg_two hbad2)
          have hsub0 := (ZPhi.mul_eq_zero h0).resolve_left (by decide)
          exact hne_xa (ZPhi.eq_of_sub_eq_zero hsub0).symm
      have hsq_lt := ZPhi.sq_lt_sq_of_nonneg (ZPhi.nonneg_mul hx ha) ⟨hxa_le, hne_xa⟩
      have hL : (x * a) * (x * a) = (x * x) * (a * a) := by ac_rfl
      have hR : (ZPhi.ofInt 2 * (y * b)) * (ZPhi.ofInt 2 * (y * b)) =
          (ZPhi.ofInt 2 * (y * y)) * (ZPhi.ofInt 2 * (b * b)) := by ac_rfl
      have hle_prod : ZPhi.le ((ZPhi.ofInt 2 * (y * y)) * (ZPhi.ofInt 2 * (b * b))) ((x * x) * (a * a)) :=
        ZPhi.le_trans
          (ZPhi.mul_le_mul_of_nonneg_left h1 (ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_sq y)))
          (ZPhi.mul_le_mul_of_nonneg_right hlt.1 (ZPhi.nonneg_sq a))
      rw [hL, hR] at hsq_lt
      exact hsq_lt.2 (ZPhi.le_antisymm hsq_lt.1 hle_prod)

theorem nonneg_add {x y : ZPhiSqrt2} (hx : nonneg x) (hy : nonneg y) : nonneg (x + y) := by
  have add_pp : ∀ {z : ZPhiSqrt2} {a b : ZPhi}, nonneg z → ZPhi.nonneg a → ZPhi.nonneg b →
      nonneg ⟨z.u + a, z.v + b⟩ := by
    intro z a b hz ha hb
    rcases hz with ⟨hu, hv⟩ | ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
    · left; exact ⟨ZPhi.nonneg_add hu ha, ZPhi.nonneg_add hv hb⟩
    · by_cases hvb : ZPhi.nonneg (z.v + b)
      · left; exact ⟨ZPhi.nonneg_add hu ha, hvb⟩
      · right; left; refine ⟨ZPhi.nonneg_add hu ha, zphi_lt_zero_of_not_nonneg hvb, ?_⟩
        have hlt := zphi_lt_zero_of_not_nonneg hvb
        have h1 : ZPhi.le (-(z.v + b)) (-z.v) := by
          unfold ZPhi.le
          have : (-z.v) - (-(z.v + b)) = b := by apply ZPhi.ext <;> simp <;> omega
          rwa [this]
        have hsq1 : ZPhi.le ((z.v + b) * (z.v + b)) (z.v * z.v) := by
          rw [← zphi_neg_sq (z.v + b), ← zphi_neg_sq z.v]
          exact ZPhi.sq_le_sq_of_nonneg (zphi_neg_of_lt_zero hlt) h1
        have hsq2 : ZPhi.le (z.u * z.u) ((z.u + a) * (z.u + a)) := by
          have : ZPhi.le z.u (z.u + a) := by
            unfold ZPhi.le
            have e : (z.u + a) - z.u = a := by apply ZPhi.ext <;> simp <;> omega
            rwa [e]
          exact ZPhi.sq_le_sq_of_nonneg hu this
        exact ZPhi.le_trans (ZPhi.mul_le_mul_of_nonneg_left hsq1 zphi_nonneg_two) (ZPhi.le_trans hle hsq2)
    · by_cases hua : ZPhi.nonneg (z.u + a)
      · left; exact ⟨hua, ZPhi.nonneg_add hv hb⟩
      · right; right; refine ⟨zphi_lt_zero_of_not_nonneg hua, ZPhi.nonneg_add hv hb, ?_⟩
        have hlt := zphi_lt_zero_of_not_nonneg hua
        have h1 : ZPhi.le (-(z.u + a)) (-z.u) := by
          unfold ZPhi.le
          have : (-z.u) - (-(z.u + a)) = a := by apply ZPhi.ext <;> simp <;> omega
          rwa [this]
        have hsq1 : ZPhi.le ((z.u + a) * (z.u + a)) (z.u * z.u) := by
          rw [← zphi_neg_sq (z.u + a), ← zphi_neg_sq z.u]
          exact ZPhi.sq_le_sq_of_nonneg (zphi_neg_of_lt_zero hlt) h1
        have hsq2 : ZPhi.le (z.v * z.v) ((z.v + b) * (z.v + b)) := by
          have : ZPhi.le z.v (z.v + b) := by
            unfold ZPhi.le
            have e : (z.v + b) - z.v = b := by apply ZPhi.ext <;> simp <;> omega
            rwa [e]
          exact ZPhi.sq_le_sq_of_nonneg hv this
        exact ZPhi.le_trans hsq1 (ZPhi.le_trans hle (ZPhi.mul_le_mul_of_nonneg_left hsq2 zphi_nonneg_two))
  have add_pm_pm : ∀ {a1 b1 a2 b2 : ZPhi},
      ZPhi.nonneg a1 → ZPhi.lt b1 0 → ZPhi.le (ZPhi.ofInt 2 * (b1 * b1)) (a1 * a1) →
      ZPhi.nonneg a2 → ZPhi.lt b2 0 → ZPhi.le (ZPhi.ofInt 2 * (b2 * b2)) (a2 * a2) →
      nonneg ⟨a1 + a2, b1 + b2⟩ := by
    intro a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2
    let c1 := -b1; let c2 := -b2
    have hc1 : ZPhi.nonneg c1 := zphi_neg_of_lt_zero hb1
    have hc2 : ZPhi.nonneg c2 := zphi_neg_of_lt_zero hb2
    have hlt_sum : ZPhi.lt (b1 + b2) 0 := by
      refine ⟨?_, ?_⟩
      · have : (0 : ZPhi) - (b1 + b2) = c1 + c2 := by apply ZPhi.ext <;> simp [c1, c2] <;> omega
        rw [this]; exact ZPhi.nonneg_add hc1 hc2
      · intro h0
        have : -c1 = c2 := by
          have h1a := congrArg ZPhi.a h0; have h1b := congrArg ZPhi.b h0
          simp at h1a h1b; apply ZPhi.ext <;> simp [c1, c2] <;> omega
        have hc10 : c1 = 0 := ZPhi.nonneg_antisymm hc1 (by rw [this]; exact hc2)
        apply hb1.2
        have h1a := congrArg ZPhi.a hc10; have h1b := congrArg ZPhi.b hc10
        simp [c1] at h1a h1b; apply ZPhi.ext <;> simp <;> omega
    right; left; refine ⟨ZPhi.nonneg_add ha1 ha2, hlt_sum, ?_⟩
    have h1' : ZPhi.le (ZPhi.ofInt 2 * (c1 * c1)) (a1 * a1) := by rw [zphi_neg_sq]; exact h1
    have h2' : ZPhi.le (ZPhi.ofInt 2 * (c2 * c2)) (a2 * a2) := by rw [zphi_neg_sq]; exact h2
    have hsq_le : ZPhi.le ((ZPhi.ofInt 2 * (c1 * c2)) * (ZPhi.ofInt 2 * (c1 * c2))) ((a1 * a2) * (a1 * a2)) := by
      have hL : (ZPhi.ofInt 2 * (c1 * c2)) * (ZPhi.ofInt 2 * (c1 * c2)) =
          (ZPhi.ofInt 2 * (c1 * c1)) * (ZPhi.ofInt 2 * (c2 * c2)) := by ac_rfl
      have hR : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by ac_rfl
      rw [hL, hR]
      exact ZPhi.le_trans
        (ZPhi.mul_le_mul_of_nonneg_right h1' (ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_sq c2)))
        (ZPhi.mul_le_mul_of_nonneg_left h2' (ZPhi.nonneg_sq a1))
    have hcross : ZPhi.le (ZPhi.ofInt 2 * (c1 * c2)) (a1 * a2) :=
      ZPhi.le_of_sq_le (ZPhi.nonneg_mul ha1 ha2) hsq_le
    unfold ZPhi.le
    have hbeq : (b1 + b2) * (b1 + b2) = (c1 + c2) * (c1 + c2) := by
      have : b1 + b2 = -(c1 + c2) := by apply ZPhi.ext <;> simp [c1, c2] <;> omega
      rw [this, zphi_neg_sq]
    have hident : (a1 + a2) * (a1 + a2) - ZPhi.ofInt 2 * ((b1 + b2) * (b1 + b2)) =
        (a1 * a1 - ZPhi.ofInt 2 * (c1 * c1)) +
        (ZPhi.ofInt 2 * (a1 * a2 - ZPhi.ofInt 2 * (c1 * c2)) +
        (a2 * a2 - ZPhi.ofInt 2 * (c2 * c2))) := by
      rw [hbeq, zphi_sq_add a1 a2, zphi_sq_add c1 c2]
      simp only [ZPhi.left_distrib, ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.mul_neg]
      ac_rfl
    rw [hident]
    exact ZPhi.nonneg_add h1' (ZPhi.nonneg_add (ZPhi.nonneg_mul zphi_nonneg_two hcross) h2')
  have add_mp_mp : ∀ {a1 b1 a2 b2 : ZPhi},
      ZPhi.lt a1 0 → ZPhi.nonneg b1 → ZPhi.le (a1 * a1) (ZPhi.ofInt 2 * (b1 * b1)) →
      ZPhi.lt a2 0 → ZPhi.nonneg b2 → ZPhi.le (a2 * a2) (ZPhi.ofInt 2 * (b2 * b2)) →
      nonneg ⟨a1 + a2, b1 + b2⟩ := by
    intro a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2
    let c1 := -a1; let c2 := -a2
    have hc1 : ZPhi.nonneg c1 := zphi_neg_of_lt_zero ha1
    have hc2 : ZPhi.nonneg c2 := zphi_neg_of_lt_zero ha2
    have hlt_sum : ZPhi.lt (a1 + a2) 0 := by
      refine ⟨?_, ?_⟩
      · have : (0 : ZPhi) - (a1 + a2) = c1 + c2 := by apply ZPhi.ext <;> simp [c1, c2] <;> omega
        rw [this]; exact ZPhi.nonneg_add hc1 hc2
      · intro h0
        have : -c1 = c2 := by
          have h1a := congrArg ZPhi.a h0; have h1b := congrArg ZPhi.b h0
          simp at h1a h1b; apply ZPhi.ext <;> simp [c1, c2] <;> omega
        have hc10 : c1 = 0 := ZPhi.nonneg_antisymm hc1 (by rw [this]; exact hc2)
        apply ha1.2
        have h1a := congrArg ZPhi.a hc10; have h1b := congrArg ZPhi.b hc10
        simp [c1] at h1a h1b; apply ZPhi.ext <;> simp <;> omega
    right; right; refine ⟨hlt_sum, ZPhi.nonneg_add hb1 hb2, ?_⟩
    have h1' : ZPhi.le (c1 * c1) (ZPhi.ofInt 2 * (b1 * b1)) := by rw [zphi_neg_sq]; exact h1
    have h2' : ZPhi.le (c2 * c2) (ZPhi.ofInt 2 * (b2 * b2)) := by rw [zphi_neg_sq]; exact h2
    have hsq_le : ZPhi.le ((c1 * c2) * (c1 * c2)) ((ZPhi.ofInt 2 * (b1 * b2)) * (ZPhi.ofInt 2 * (b1 * b2))) := by
      have hL : (c1 * c2) * (c1 * c2) = (c1 * c1) * (c2 * c2) := by ac_rfl
      have hR : (ZPhi.ofInt 2 * (b1 * b2)) * (ZPhi.ofInt 2 * (b1 * b2)) =
          (ZPhi.ofInt 2 * (b1 * b1)) * (ZPhi.ofInt 2 * (b2 * b2)) := by ac_rfl
      rw [hL, hR]
      exact ZPhi.le_trans
        (ZPhi.mul_le_mul_of_nonneg_right h1' (ZPhi.nonneg_sq c2))
        (ZPhi.mul_le_mul_of_nonneg_left h2' (ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_sq b1)))
    have hcross : ZPhi.le (c1 * c2) (ZPhi.ofInt 2 * (b1 * b2)) :=
      ZPhi.le_of_sq_le (ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_mul hb1 hb2)) hsq_le
    unfold ZPhi.le
    have haeq : (a1 + a2) * (a1 + a2) = (c1 + c2) * (c1 + c2) := by
      have : a1 + a2 = -(c1 + c2) := by apply ZPhi.ext <;> simp [c1, c2] <;> omega
      rw [this, zphi_neg_sq]
    have hident : ZPhi.ofInt 2 * ((b1 + b2) * (b1 + b2)) - (a1 + a2) * (a1 + a2) =
        (ZPhi.ofInt 2 * (b1 * b1) - c1 * c1) +
        (ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (b1 * b2) - c1 * c2) +
        (ZPhi.ofInt 2 * (b2 * b2) - c2 * c2)) := by
      rw [haeq, zphi_sq_add b1 b2, zphi_sq_add c1 c2]
      simp only [ZPhi.left_distrib, ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.mul_neg]
      ac_rfl
    rw [hident]
    exact ZPhi.nonneg_add h1' (ZPhi.nonneg_add (ZPhi.nonneg_mul zphi_nonneg_two hcross) h2')
  have add_pm_mp : ∀ {a b c d : ZPhi},
      ZPhi.nonneg a → ZPhi.lt b 0 → ZPhi.le (ZPhi.ofInt 2 * (b * b)) (a * a) →
      ZPhi.lt c 0 → ZPhi.nonneg d → ZPhi.le (c * c) (ZPhi.ofInt 2 * (d * d)) →
      nonneg ⟨a + c, b + d⟩ := by
    intro a b c d ha hb h1 hc hd h2
    let B := -b; let C := -c
    have hB : ZPhi.nonneg B := zphi_neg_of_lt_zero hb
    have hC : ZPhi.nonneg C := zphi_neg_of_lt_zero hc
    have h1' : ZPhi.le (ZPhi.ofInt 2 * (B * B)) (a * a) := by rw [zphi_neg_sq]; exact h1
    have h2' : ZPhi.le (C * C) (ZPhi.ofInt 2 * (d * d)) := by rw [zphi_neg_sq]; exact h2
    have eX : a + c = a - C := by apply ZPhi.ext <;> simp [C] <;> omega
    have eY : b + d = d - B := by apply ZPhi.ext <;> simp [B] <;> omega
    by_cases hX : ZPhi.nonneg (a + c)
    · by_cases hY : ZPhi.nonneg (b + d)
      · left; exact ⟨hX, hY⟩
      · right; left; refine ⟨hX, zphi_lt_zero_of_not_nonneg hY, ?_⟩
        have hac : ZPhi.le C a := by unfold ZPhi.le; rwa [← eX]
        have hbd : ZPhi.le d B := by
          have hnn := zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hY)
          unfold ZPhi.le
          have : B - d = -(b + d) := by apply ZPhi.ext <;> simp [B] <;> omega
          rwa [this]
        have hsub := quad2_sub_ge ha hB hC hd hac hbd h1' h2'
        have hy : (b + d) * (b + d) = (B - d) * (B - d) := by
          have : b + d = -(B - d) := by apply ZPhi.ext <;> simp [B] <;> omega
          rw [this, zphi_neg_sq]
        rw [eX, hy]; exact hsub
    · by_cases hY : ZPhi.nonneg (b + d)
      · right; right; refine ⟨zphi_lt_zero_of_not_nonneg hX, hY, ?_⟩
        have hac : ZPhi.le a C := by
          have hnn := zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hX)
          unfold ZPhi.le
          have : C - a = -(a + c) := by apply ZPhi.ext <;> simp [C] <;> omega
          rwa [this]
        have hbd : ZPhi.le B d := by unfold ZPhi.le; rwa [← eY]
        have hsub := quad2_sub_le ha hB hC hd hac hbd h1' h2'
        have hx : (a + c) * (a + c) = (C - a) * (C - a) := by
          have : a + c = -(C - a) := by apply ZPhi.ext <;> simp [C] <;> omega
          rw [this, zphi_neg_sq]
        rw [hx, eY]; exact hsub
      · exfalso
        have hltX := zphi_lt_zero_of_not_nonneg hX
        have hltY := zphi_lt_zero_of_not_nonneg hY
        have haC : ZPhi.lt a C := by
          refine ⟨?_, ?_⟩
          · have : C - a = -(a + c) := by apply ZPhi.ext <;> simp [C] <;> omega
            rw [this]; exact zphi_neg_of_lt_zero hltX
          · intro hEq; apply hltX.2; rw [eX, hEq, ZPhi.sub_eq_add_neg, ZPhi.add_neg_self]
        have hdB : ZPhi.lt d B := by
          refine ⟨?_, ?_⟩
          · have : B - d = -(b + d) := by apply ZPhi.ext <;> simp [B] <;> omega
            rw [this]; exact zphi_neg_of_lt_zero hltY
          · intro hEq; apply hltY.2; rw [eY, hEq, ZPhi.sub_eq_add_neg, ZPhi.add_neg_self]
        have hsq1 := ZPhi.sq_lt_sq_of_nonneg ha haC
        have hsq2 := ZPhi.sq_lt_sq_of_nonneg hd hdB
        have hchain : ZPhi.le (ZPhi.ofInt 2 * (B * B)) (ZPhi.ofInt 2 * (d * d)) :=
          ZPhi.le_trans h1' (ZPhi.le_trans hsq1.1 h2')
        have hchain2 : ZPhi.le (ZPhi.ofInt 2 * (d * d)) (ZPhi.ofInt 2 * (B * B)) :=
          ZPhi.mul_le_mul_of_nonneg_left hsq2.1 zphi_nonneg_two
        have heq2 : ZPhi.ofInt 2 * (d * d) = ZPhi.ofInt 2 * (B * B) := ZPhi.le_antisymm hchain2 hchain
        have hdiff0 : ZPhi.ofInt 2 * (d * d - B * B) = 0 := by
          rw [ZPhi.mul_sub, heq2, ZPhi.sub_eq_add_neg, ZPhi.add_neg_self]
        have hdB0 := (ZPhi.mul_eq_zero hdiff0).resolve_left (by decide)
        exact hsq2.2 (ZPhi.eq_of_sub_eq_zero hdB0)
  cases x with | mk u1 v1 =>
  cases y with | mk u2 v2 =>
  rcases hx with ⟨hu1, hv1⟩ | ⟨hu1, hv1, hle1⟩ | ⟨hu1, hv1, hle1⟩
  · change nonneg ⟨u1 + u2, v1 + v2⟩
    rw [ZPhi.add_comm u1 u2, ZPhi.add_comm v1 v2]; exact add_pp hy hu1 hv1
  · rcases hy with ⟨hu2, hv2⟩ | ⟨hu2, hv2, hle2⟩ | ⟨hu2, hv2, hle2⟩
    · exact add_pp (Or.inr (Or.inl ⟨hu1, hv1, hle1⟩)) hu2 hv2
    · exact add_pm_pm hu1 hv1 hle1 hu2 hv2 hle2
    · exact add_pm_mp hu1 hv1 hle1 hu2 hv2 hle2
  · rcases hy with ⟨hu2, hv2⟩ | ⟨hu2, hv2, hle2⟩ | ⟨hu2, hv2, hle2⟩
    · exact add_pp (Or.inr (Or.inr ⟨hu1, hv1, hle1⟩)) hu2 hv2
    · change nonneg ⟨u1 + u2, v1 + v2⟩
      rw [ZPhi.add_comm u1 u2, ZPhi.add_comm v1 v2]; exact add_pm_mp hu2 hv2 hle2 hu1 hv1 hle1
    · exact add_mp_mp hu1 hv1 hle1 hu2 hv2 hle2

theorem nonneg_mul {x y : ZPhiSqrt2} (hx : nonneg x) (hy : nonneg y) : nonneg (x * y) := by
  have mul_nonneg_zphi : ∀ {k : ZPhi} {z : ZPhiSqrt2}, ZPhi.nonneg k → nonneg z → nonneg ⟨k * z.u, k * z.v⟩ := by
    intro k z hk hz
    by_cases hk0 : k = 0
    · subst hk0; left; simp only [ZPhi.zero_mul]; exact ⟨ZPhi.nonneg_zero, ZPhi.nonneg_zero⟩
    · have hksq : ZPhi.nonneg (k * k) := ZPhi.nonneg_sq k
      have mul_lt0 : ∀ {w : ZPhi}, ZPhi.lt w 0 → ZPhi.lt (k * w) 0 := by
        intro w hw
        refine ⟨?_, ?_⟩
        · have : (0 : ZPhi) - k * w = k * (-w) := by rw [ZPhi.sub_eq_add_neg, ZPhi.zero_add, ZPhi.mul_neg]
          rw [this]; exact ZPhi.nonneg_mul hk (zphi_neg_of_lt_zero hw)
        · intro h0; exact hw.2 ((ZPhi.mul_eq_zero h0).resolve_left hk0)
      have hsq_u : (k * z.u) * (k * z.u) = (k * k) * (z.u * z.u) := by ac_rfl
      have hsq_v : ZPhi.ofInt 2 * ((k * z.v) * (k * z.v)) = (k * k) * (ZPhi.ofInt 2 * (z.v * z.v)) := by ac_rfl
      rcases hz with ⟨hu, hv⟩ | ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
      · left; exact ⟨ZPhi.nonneg_mul hk hu, ZPhi.nonneg_mul hk hv⟩
      · right; left; refine ⟨ZPhi.nonneg_mul hk hu, mul_lt0 hv, ?_⟩
        rw [hsq_u, hsq_v]; exact ZPhi.mul_le_mul_of_nonneg_left hle hksq
      · right; right; refine ⟨mul_lt0 hu, ZPhi.nonneg_mul hk hv, ?_⟩
        rw [hsq_u, hsq_v]; exact ZPhi.mul_le_mul_of_nonneg_left hle hksq
  have mul_s2 : ∀ {z : ZPhiSqrt2}, nonneg z → nonneg ⟨ZPhi.ofInt 2 * z.v, z.u⟩ := by
    intro z hz
    have h2v : (ZPhi.ofInt 2 * z.v) * (ZPhi.ofInt 2 * z.v) = ZPhi.ofInt 2 * (ZPhi.ofInt 2 * (z.v * z.v)) := by ac_rfl
    have h2lt : ∀ {w : ZPhi}, ZPhi.lt w 0 → ZPhi.lt (ZPhi.ofInt 2 * w) 0 := by
      intro w hw
      refine ⟨?_, ?_⟩
      · have : (0 : ZPhi) - ZPhi.ofInt 2 * w = ZPhi.ofInt 2 * (-w) := by
          rw [ZPhi.sub_eq_add_neg, ZPhi.zero_add, ZPhi.mul_neg]
        rw [this]; exact ZPhi.nonneg_mul zphi_nonneg_two (zphi_neg_of_lt_zero hw)
      · intro h0; exact hw.2 ((ZPhi.mul_eq_zero h0).resolve_left (by decide))
    rcases hz with ⟨hu, hv⟩ | ⟨hu, hv, hle⟩ | ⟨hu, hv, hle⟩
    · left; exact ⟨ZPhi.nonneg_mul zphi_nonneg_two hv, hu⟩
    · right; right; refine ⟨h2lt hv, hu, ?_⟩
      rw [h2v]; exact ZPhi.mul_le_mul_of_nonneg_left hle zphi_nonneg_two
    · right; left; refine ⟨ZPhi.nonneg_mul zphi_nonneg_two hv, hu, ?_⟩
      rw [h2v]; exact ZPhi.mul_le_mul_of_nonneg_left hle zphi_nonneg_two
  have mul_pp_any : ∀ {a b : ZPhi} {z : ZPhiSqrt2}, ZPhi.nonneg a → ZPhi.nonneg b → nonneg z →
      nonneg (⟨a, b⟩ * z) := by
    intro a b z ha hb hz
    have hs := nonneg_add (mul_nonneg_zphi ha hz) (mul_nonneg_zphi hb (mul_s2 hz))
    have heq : (⟨a * z.u, a * z.v⟩ : ZPhiSqrt2) + ⟨b * (ZPhi.ofInt 2 * z.v), b * z.u⟩ = ⟨a, b⟩ * z := by
      apply ext
      · simp only [add_u, mul_u]; have : b * (ZPhi.ofInt 2 * z.v) = ZPhi.ofInt 2 * (b * z.v) := by ac_rfl
        rw [this]
      · rfl
    rwa [heq] at hs
  cases x with | mk u1 v1 =>
  cases y with | mk u2 v2 =>
  let U3 := u1 * u2 + ZPhi.ofInt 2 * (v1 * v2)
  let V3 := u1 * v2 + v1 * u2
  have hnorm : U3 * U3 - ZPhi.ofInt 2 * (V3 * V3) =
      (u1 * u1 - ZPhi.ofInt 2 * (v1 * v1)) * (u2 * u2 - ZPhi.ofInt 2 * (v2 * v2)) := by
    have hU3 : U3 * U3 = (u1 * u1) * (u2 * u2) +
        ZPhi.ofInt 2 * (ZPhi.ofInt 2 * ((u1 * v2) * (v1 * u2))) +
        (ZPhi.ofInt 2 * (v1 * v1)) * (ZPhi.ofInt 2 * (v2 * v2)) := by
      rw [show U3 = u1 * u2 + ZPhi.ofInt 2 * (v1 * v2) from rfl, zphi_sq_add]
      have e1 : (u1 * u2) * (u1 * u2) = (u1 * u1) * (u2 * u2) := by ac_rfl
      have e2 : ZPhi.ofInt 2 * (u1 * u2 * (ZPhi.ofInt 2 * (v1 * v2))) =
          ZPhi.ofInt 2 * (ZPhi.ofInt 2 * ((u1 * v2) * (v1 * u2))) := by ac_rfl
      have e3 : (ZPhi.ofInt 2 * (v1 * v2)) * (ZPhi.ofInt 2 * (v1 * v2)) =
          (ZPhi.ofInt 2 * (v1 * v1)) * (ZPhi.ofInt 2 * (v2 * v2)) := by ac_rfl
      rw [e1, e2, e3]
    have hV3 : ZPhi.ofInt 2 * (V3 * V3) =
        (u1 * u1) * (ZPhi.ofInt 2 * (v2 * v2)) +
        ZPhi.ofInt 2 * (ZPhi.ofInt 2 * ((u1 * v2) * (v1 * u2))) +
        (ZPhi.ofInt 2 * (v1 * v1)) * (u2 * u2) := by
      rw [show V3 = u1 * v2 + v1 * u2 from rfl, zphi_sq_add, ZPhi.left_distrib, ZPhi.left_distrib]
      have e1 : ZPhi.ofInt 2 * ((u1 * v2) * (u1 * v2)) = (u1 * u1) * (ZPhi.ofInt 2 * (v2 * v2)) := by ac_rfl
      have e3 : ZPhi.ofInt 2 * ((v1 * u2) * (v1 * u2)) = (ZPhi.ofInt 2 * (v1 * v1)) * (u2 * u2) := by ac_rfl
      rw [e1, e3]
    have hR : (u1 * u1 - ZPhi.ofInt 2 * (v1 * v1)) * (u2 * u2 - ZPhi.ofInt 2 * (v2 * v2)) =
        (u1 * u1) * (u2 * u2) - (u1 * u1) * (ZPhi.ofInt 2 * (v2 * v2)) -
        (ZPhi.ofInt 2 * (v1 * v1)) * (u2 * u2) + (ZPhi.ofInt 2 * (v1 * v1)) * (ZPhi.ofInt 2 * (v2 * v2)) := by
      rw [ZPhi.sub_mul, ZPhi.mul_sub, ZPhi.mul_sub]
      simp only [ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.neg_neg]
      ac_rfl
    rw [hU3, hV3, hR]
    apply ZPhi.ext <;> simp <;> omega
  rcases hx with ⟨hu1, hv1⟩ | ⟨hu1, hv1, hle1⟩ | ⟨hu1, hv1, hle1⟩
  · exact mul_pp_any hu1 hv1 hy
  · rcases hy with ⟨hu2, hv2⟩ | ⟨hu2, hv2, hle2⟩ | ⟨hu2, hv2, hle2⟩
    · rw [mul_comm]; exact mul_pp_any hu2 hv2 (Or.inr (Or.inl ⟨hu1, hv1, hle1⟩))
    · have hU3 : ZPhi.nonneg U3 := by
        have a2 : ZPhi.nonneg (v1 * v2) := by
          have : v1 * v2 = (-v1) * (-v2) := by rw [ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_neg]
          rw [this]; exact ZPhi.nonneg_mul (zphi_neg_of_lt_zero hv1) (zphi_neg_of_lt_zero hv2)
        exact ZPhi.nonneg_add (ZPhi.nonneg_mul hu1 hu2) (ZPhi.nonneg_mul zphi_nonneg_two a2)
      have hV3_neg : ZPhi.nonneg (-V3) := by
        have : -V3 = u1 * (-v2) + (-v1) * u2 := by
          simp only [V3, ZPhi.neg_add, ZPhi.mul_neg, ZPhi.neg_mul]
        rw [this]; exact ZPhi.nonneg_add (ZPhi.nonneg_mul hu1 (zphi_neg_of_lt_zero hv2)) (ZPhi.nonneg_mul (zphi_neg_of_lt_zero hv1) hu2)
      have hpos : ZPhi.le (ZPhi.ofInt 2 * (V3 * V3)) (U3 * U3) := by
        unfold ZPhi.le; rw [hnorm]; exact ZPhi.nonneg_mul hle1 hle2
      change nonneg ⟨U3, V3⟩
      by_cases hV0 : V3 = 0
      · left; exact ⟨hU3, by rw [hV0]; exact ZPhi.nonneg_zero⟩
      · right; left; refine ⟨hU3, ⟨?_, hV0⟩, hpos⟩
        rw [ZPhi.sub_eq_add_neg, ZPhi.zero_add]; exact hV3_neg
    · have hV3 : ZPhi.nonneg V3 := by
        have a2 : ZPhi.nonneg (v1 * u2) := by
          have : v1 * u2 = (-v1) * (-u2) := by rw [ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_neg]
          rw [this]; exact ZPhi.nonneg_mul (zphi_neg_of_lt_zero hv1) (zphi_neg_of_lt_zero hu2)
        exact ZPhi.nonneg_add (ZPhi.nonneg_mul hu1 hv2) a2
      have hneg : ZPhi.le (U3 * U3) (ZPhi.ofInt 2 * (V3 * V3)) := by
        unfold ZPhi.le
        rw [← ZPhi.neg_sub, hnorm, ← ZPhi.mul_neg, ZPhi.neg_sub]
        exact ZPhi.nonneg_mul hle1 hle2
      change nonneg ⟨U3, V3⟩
      by_cases hU3 : ZPhi.nonneg U3
      · left; exact ⟨hU3, hV3⟩
      · right; right; exact ⟨zphi_lt_zero_of_not_nonneg hU3, hV3, hneg⟩
  · rcases hy with ⟨hu2, hv2⟩ | ⟨hu2, hv2, hle2⟩ | ⟨hu2, hv2, hle2⟩
    · rw [mul_comm]; exact mul_pp_any hu2 hv2 (Or.inr (Or.inr ⟨hu1, hv1, hle1⟩))
    · have hV3 : ZPhi.nonneg V3 := by
        have a1 : ZPhi.nonneg (u1 * v2) := by
          have : u1 * v2 = (-u1) * (-v2) := by rw [ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_neg]
          rw [this]; exact ZPhi.nonneg_mul (zphi_neg_of_lt_zero hu1) (zphi_neg_of_lt_zero hv2)
        exact ZPhi.nonneg_add a1 (ZPhi.nonneg_mul hv1 hu2)
      have hneg : ZPhi.le (U3 * U3) (ZPhi.ofInt 2 * (V3 * V3)) := by
        unfold ZPhi.le
        rw [← ZPhi.neg_sub, hnorm, ← ZPhi.neg_mul, ZPhi.neg_sub]
        exact ZPhi.nonneg_mul hle1 hle2
      change nonneg ⟨U3, V3⟩
      by_cases hU3 : ZPhi.nonneg U3
      · left; exact ⟨hU3, hV3⟩
      · right; right; exact ⟨zphi_lt_zero_of_not_nonneg hU3, hV3, hneg⟩
    · have hU3 : ZPhi.nonneg U3 := by
        have a1 : ZPhi.nonneg (u1 * u2) := by
          have : u1 * u2 = (-u1) * (-u2) := by rw [ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_neg]
          rw [this]; exact ZPhi.nonneg_mul (zphi_neg_of_lt_zero hu1) (zphi_neg_of_lt_zero hu2)
        exact ZPhi.nonneg_add a1 (ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_mul hv1 hv2))
      have hV3_neg : ZPhi.nonneg (-V3) := by
        have : -V3 = (-u1) * v2 + v1 * (-u2) := by
          simp only [V3, ZPhi.neg_add, ZPhi.mul_neg, ZPhi.neg_mul]
        rw [this]; exact ZPhi.nonneg_add (ZPhi.nonneg_mul (zphi_neg_of_lt_zero hu1) hv2) (ZPhi.nonneg_mul hv1 (zphi_neg_of_lt_zero hu2))
      have hpos : ZPhi.le (ZPhi.ofInt 2 * (V3 * V3)) (U3 * U3) := by
        unfold ZPhi.le; rw [hnorm]
        have h2 : (u1 * u1 - ZPhi.ofInt 2 * (v1 * v1)) * (u2 * u2 - ZPhi.ofInt 2 * (v2 * v2)) =
            (ZPhi.ofInt 2 * (v1 * v1) - u1 * u1) * (ZPhi.ofInt 2 * (v2 * v2) - u2 * u2) := by
          rw [← ZPhi.neg_sub (u1 * u1), ← ZPhi.neg_sub (u2 * u2), ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_neg]
        rw [h2]; exact ZPhi.nonneg_mul hle1 hle2
      change nonneg ⟨U3, V3⟩
      by_cases hV0 : V3 = 0
      · left; exact ⟨hU3, by rw [hV0]; exact ZPhi.nonneg_zero⟩
      · right; left; refine ⟨hU3, ⟨?_, hV0⟩, hpos⟩
        rw [ZPhi.sub_eq_add_neg, ZPhi.zero_add]; exact hV3_neg

theorem nonneg_total (x : ZPhiSqrt2) : nonneg x ∨ nonneg (-x) := by
  cases x with | mk u v =>
  unfold nonneg; simp only [neg_u, neg_v, zphi_neg_sq]
  by_cases hu : ZPhi.nonneg u
  · by_cases hv : ZPhi.nonneg v
    · left; left; exact ⟨hu, hv⟩
    · rcases ZPhi.le_total (ZPhi.ofInt 2 * (v * v)) (u * u) with h2 | h2
      · left; right; left; exact ⟨hu, zphi_lt_zero_of_not_nonneg hv, h2⟩
      · by_cases hu0 : u = 0
        · right; left; exact ⟨by rw [hu0]; decide, zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hv)⟩
        · right; right; right
          refine ⟨⟨?_, ?_⟩, zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hv), h2⟩
          · rw [ZPhi.sub_eq_add_neg, ZPhi.zero_add, ZPhi.neg_neg]; exact hu
          · intro h0; apply hu0; rw [← ZPhi.neg_neg u, h0]; decide
  · by_cases hv : ZPhi.nonneg v
    · rcases ZPhi.le_total (u * u) (ZPhi.ofInt 2 * (v * v)) with h2 | h2
      · left; right; right; exact ⟨zphi_lt_zero_of_not_nonneg hu, hv, h2⟩
      · by_cases hv0 : v = 0
        · right; left; exact ⟨zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hu), by rw [hv0]; decide⟩
        · right; right; left
          refine ⟨zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hu), ⟨?_, ?_⟩, h2⟩
          · rw [ZPhi.sub_eq_add_neg, ZPhi.zero_add, ZPhi.neg_neg]; exact hv
          · intro h0; apply hv0; rw [← ZPhi.neg_neg v, h0]; decide
    · right; left; exact ⟨zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hu),
                          zphi_neg_of_lt_zero (zphi_lt_zero_of_not_nonneg hv)⟩

theorem nonneg_antisymm {x : ZPhiSqrt2} (h1 : nonneg x) (h2 : nonneg (-x)) : x = 0 := by
  cases x with | mk u v =>
  unfold nonneg at h1 h2; simp only [neg_u, neg_v, zphi_neg_sq] at h2
  have hneg_nn : ∀ {w : ZPhi}, ZPhi.lt (-w) 0 → ZPhi.nonneg w ∧ w ≠ 0 := by
    intro w hw
    have hn := zphi_neg_of_lt_zero hw
    rw [ZPhi.neg_neg] at hn
    exact ⟨hn, fun h0 => hw.2 (by rw [h0]; decide)⟩
  rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1, hle1⟩ | ⟨hu1, hv1, hle1⟩ <;>
  rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2, hle2⟩ | ⟨hu2, hv2, hle2⟩
  · exact ext (ZPhi.nonneg_antisymm hu1 hu2) (ZPhi.nonneg_antisymm hv1 hv2)
  · exfalso
    have hu0 : u = 0 := ZPhi.nonneg_antisymm hu1 hu2
    subst hu0; simp only [ZPhi.zero_mul] at hle2
    have h0 : ZPhi.ofInt 2 * (v * v) = 0 := ZPhi.le_antisymm hle2
      (by unfold ZPhi.le; rw [ZPhi.sub_zero]; exact ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_sq v))
    have hv0 : v = 0 := (ZPhi.mul_eq_zero ((ZPhi.mul_eq_zero h0).resolve_left (by decide))).elim id id
    exact (hneg_nn hv2).2 hv0
  · exfalso
    have hv0 : v = 0 := ZPhi.nonneg_antisymm hv1 hv2
    subst hv0; simp only [ZPhi.mul_zero] at hle2
    have h0 : u * u = 0 := ZPhi.le_antisymm hle2
      (by unfold ZPhi.le; rw [ZPhi.sub_zero]; exact ZPhi.nonneg_sq u)
    exact (hneg_nn hu2).2 ((ZPhi.mul_eq_zero h0).elim id id)
  · exfalso
    have hu0 : u = 0 := ZPhi.nonneg_antisymm hu1 hu2
    subst hu0; simp only [ZPhi.zero_mul] at hle1
    have h0 : ZPhi.ofInt 2 * (v * v) = 0 := ZPhi.le_antisymm hle1
      (by unfold ZPhi.le; rw [ZPhi.sub_zero]; exact ZPhi.nonneg_mul zphi_nonneg_two (ZPhi.nonneg_sq v))
    exact hv1.2 ((ZPhi.mul_eq_zero ((ZPhi.mul_eq_zero h0).resolve_left (by decide))).elim id id)
  · exfalso; exact zphi_not_nonneg_of_lt_zero hv1 (hneg_nn hv2).1
  · exfalso; exact ZPhi.two_mul_sq_ne_sq u v hv1.2 (ZPhi.le_antisymm hle2 hle1)
  · exfalso
    have hv0 : v = 0 := ZPhi.nonneg_antisymm hv1 hv2
    subst hv0; simp only [ZPhi.mul_zero] at hle1
    have h0 : u * u = 0 := ZPhi.le_antisymm hle1
      (by unfold ZPhi.le; rw [ZPhi.sub_zero]; exact ZPhi.nonneg_sq u)
    exact hu1.2 ((ZPhi.mul_eq_zero h0).elim id id)
  · exfalso; exact ZPhi.two_mul_sq_ne_sq u v (hneg_nn hv2).2 (ZPhi.le_antisymm hle1 hle2)
  · exfalso; exact zphi_not_nonneg_of_lt_zero hu1 (hneg_nn hu2).1

theorem le_total (x y : ZPhiSqrt2) : le x y ∨ le y x := by
  unfold le
  have : x - y = -(y - x) := by apply ext <;> apply ZPhi.ext <;> simp <;> omega
  rw [this]; exact nonneg_total (y - x)

def conj (x : ZPhiSqrt2) : ZPhiSqrt2 := ⟨x.u, -x.v⟩
def norm (x : ZPhiSqrt2) : ZPhi := x.u * x.u - ZPhi.ofInt 2 * (x.v * x.v)

theorem conj_add (x y : ZPhiSqrt2) : (x + y).conj = x.conj + y.conj := by
  apply ext
  · rfl
  · exact ZPhi.neg_add x.v y.v

theorem conj_mul (x y : ZPhiSqrt2) : (x * y).conj = x.conj * y.conj := by
  apply ext
  · simp only [conj, mul_u, ZPhi.neg_mul, ZPhi.mul_neg, ZPhi.neg_neg]
  · simp only [conj, mul_v, ZPhi.neg_add, ZPhi.mul_neg, ZPhi.neg_mul]

theorem mul_conj (x : ZPhiSqrt2) : x * x.conj = ofZPhi x.norm := by
  apply ext
  · simp only [conj, norm, ofZPhi, mul_u, ZPhi.mul_neg, ZPhi.sub_eq_add_neg]
  · simp only [conj, ofZPhi, mul_v, ZPhi.mul_neg, ZPhi.mul_comm x.v x.u, ZPhi.neg_add_self]

theorem norm_mul (x y : ZPhiSqrt2) : (x * y).norm = x.norm * y.norm := by
  have h : ofZPhi (x * y).norm = ofZPhi (x.norm * y.norm) := by
    calc ofZPhi (x * y).norm = (x * y) * (x * y).conj := (mul_conj (x * y)).symm
      _ = (x * y) * (x.conj * y.conj) := by rw [conj_mul]
      _ = (x * x.conj) * (y * y.conj) := by ac_rfl
      _ = ofZPhi x.norm * ofZPhi y.norm := by rw [mul_conj, mul_conj]
      _ = ofZPhi (x.norm * y.norm) := by
            apply ext
            · simp [ofZPhi, ZPhi.mul_zero, ZPhi.add_zero]
            · simp [ofZPhi, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.add_zero]
  exact congrArg ZPhiSqrt2.u h

theorem mul_eq_zero {a b : ZPhiSqrt2} (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · left; exact ha
  · right
    have hn : a.norm ≠ 0 := by
      intro hn0
      have heq : a.u * a.u = ZPhi.ofInt 2 * (a.v * a.v) := ZPhi.eq_of_sub_eq_zero hn0
      by_cases hav : a.v = 0
      · rw [hav, ZPhi.mul_zero, ZPhi.mul_zero] at heq
        exact ha (ext ((ZPhi.mul_eq_zero heq).elim id id) hav)
      · exact ZPhi.two_mul_sq_ne_sq a.u a.v hav heq
    have hca : a.conj * a = ofZPhi a.norm := by rw [mul_comm, mul_conj]
    have hnb : ofZPhi a.norm * b = 0 := by
      calc ofZPhi a.norm * b = (a.conj * a) * b := by rw [hca]
        _ = a.conj * (a * b) := mul_assoc _ _ _
        _ = a.conj * 0 := by rw [hab]
        _ = 0 := mul_zero _
    have hbu : a.norm * b.u = 0 := by
      have := congrArg ZPhiSqrt2.u hnb
      simp [ofZPhi, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.add_zero] at this
      exact this
    have hbv : a.norm * b.v = 0 := by
      have := congrArg ZPhiSqrt2.v hnb
      simp [ofZPhi, ZPhi.zero_mul, ZPhi.add_zero] at this
      exact this
    exact ext ((ZPhi.mul_eq_zero hbu).resolve_left hn) ((ZPhi.mul_eq_zero hbv).resolve_left hn)

theorem nonneg_sq (s : ZPhiSqrt2) : nonneg (s * s) := by
  rcases nonneg_total s with hsp | hsn
  · exact nonneg_mul hsp hsp
  · have : s * s = (-s) * (-s) := by rw [neg_mul, mul_neg, neg_neg]
    rw [this]; exact nonneg_mul hsn hsn

theorem nonneg_cancel_pos_sq {s x : ZPhiSqrt2} (hs : s ≠ 0) (h : nonneg ((s * s) * x)) : nonneg x := by
  rcases nonneg_total x with hok | hneg
  · exact hok
  · have hneg_prod : nonneg (-((s * s) * x)) := by
      rw [← mul_neg]; exact nonneg_mul (nonneg_sq s) hneg
    have h0 : (s * s) * x = 0 := nonneg_antisymm h hneg_prod
    have hs2ne : s * s ≠ 0 := fun hs20 => hs ((mul_eq_zero hs20).elim id id)
    have hx0 : x = 0 := (mul_eq_zero h0).resolve_left hs2ne
    rw [hx0]; exact nonneg_zero

end ZPhiSqrt2

/-! ## 4D Vectors over `ZPhi` and `ZPhiSqrt2` -/

structure Vec4ZPhi where
  x0 : ZPhi
  x1 : ZPhi
  x2 : ZPhi
  x3 : ZPhi
  deriving DecidableEq, Repr

namespace Vec4ZPhi

def add (u v : Vec4ZPhi) : Vec4ZPhi := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩
def sub (u v : Vec4ZPhi) : Vec4ZPhi := ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3⟩
def scale (c : ZPhi) (u : Vec4ZPhi) : Vec4ZPhi := ⟨c * u.x0, c * u.x1, c * u.x2, c * u.x3⟩
def dot (u v : Vec4ZPhi) : ZPhi := u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3
def normSq (u : Vec4ZPhi) : ZPhi := dot u u

def coord (u : Vec4ZPhi) : Fin 4 → ZPhi
  | ⟨0, _⟩ => u.x0
  | ⟨1, _⟩ => u.x1
  | ⟨2, _⟩ => u.x2
  | ⟨3, _⟩ => u.x3

end Vec4ZPhi

structure Vec4S2 where
  x0 : ZPhiSqrt2
  x1 : ZPhiSqrt2
  x2 : ZPhiSqrt2
  x3 : ZPhiSqrt2
  deriving DecidableEq, Repr

namespace Vec4S2

def add (u v : Vec4S2) : Vec4S2 := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩
def sub (u v : Vec4S2) : Vec4S2 := ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3⟩
def scale (c : ZPhiSqrt2) (u : Vec4S2) : Vec4S2 := ⟨c * u.x0, c * u.x1, c * u.x2, c * u.x3⟩
def dot (u v : Vec4S2) : ZPhiSqrt2 := u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3
def normSq (u : Vec4S2) : ZPhiSqrt2 := dot u u

instance : Add Vec4S2 := ⟨add⟩
instance : Sub Vec4S2 := ⟨sub⟩

@[simp] theorem add_x0 (u v : Vec4S2) : (u + v).x0 = u.x0 + v.x0 := rfl
@[simp] theorem add_x1 (u v : Vec4S2) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] theorem add_x2 (u v : Vec4S2) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp] theorem add_x3 (u v : Vec4S2) : (u + v).x3 = u.x3 + v.x3 := rfl

theorem dot_add_left (u v w : Vec4S2) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, add_x0, add_x1, add_x2, add_x3, ZPhiSqrt2.right_distrib]; ac_rfl

theorem dot_scale_left (c : ZPhiSqrt2) (u v : Vec4S2) : dot (scale c u) v = c * dot u v := by
  simp only [scale, dot, ZPhiSqrt2.left_distrib, ZPhiSqrt2.mul_assoc]

theorem dot_comm (u v : Vec4S2) : dot u v = dot v u := by
  simp only [dot, ZPhiSqrt2.mul_comm]

theorem dot_add_right (u v w : Vec4S2) : dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_scale_right (c : ZPhiSqrt2) (u v : Vec4S2) : dot u (scale c v) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

end Vec4S2

end LatticeIsotropy
