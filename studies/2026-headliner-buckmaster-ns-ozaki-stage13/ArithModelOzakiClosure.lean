import Std

/- uncompiled_source | Lean 4.34.1
   Divide the final integer inequality by (B^k * D)^2.
   Each total starts at index zero. -/
set_option autoImplicit false

namespace ArithModelOzakiClosure

def Within (x r : Int) : Prop := -r ≤ x ∧ x ≤ r

theorem withinMul {x y r s : Int} (hx : Within x r) (hy : Within y s) :
    Within (x * y) (r * s) := by
  unfold Within at *
  have p := Int.mul_nonneg (show 0 ≤ r + x by omega) (show 0 ≤ s + y by omega)
  have q := Int.mul_nonneg (show 0 ≤ r - x by omega) (show 0 ≤ s - y by omega)
  have u := Int.mul_nonneg (show 0 ≤ r + x by omega) (show 0 ≤ s - y by omega)
  have v := Int.mul_nonneg (show 0 ≤ r - x by omega) (show 0 ≤ s + y by omega)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at p q u v
  omega

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => total n f + f n

theorem totalCong (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem totalWithin (n : Nat) (f : Nat → Int) (r : Int)
    (h : ∀ i, i < n → Within (f i) r) : Within (total n f) ((n : Int) * r) := by
  induction n with
  | zero => simp [Within, total]
  | succ n ih =>
    have p := ih (fun i hi => h i (by omega))
    have q := h n (by omega)
    rw [total, show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega,
      Int.add_mul, Int.one_mul]
    unfold Within at *
    omega

theorem totalAdd (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem totalSub (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem totalLeft (n : Nat) (c : Int) (f : Nat → Int) :
    c * total n f = total n (fun i => c * f i) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, Int.mul_add, ih]

theorem totalRight (n : Nat) (c : Int) (f : Nat → Int) :
    total n f * c = total n (fun i => f i * c) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, Int.add_mul, ih]

theorem totalSwap (m n : Nat) (f : Nat → Nat → Int) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [total]
    induction n with
    | zero => rfl
    | succ n ih => rw [total, Int.add_zero]; exact ih
  | succ m ih =>
    simp only [total, ih]
    exact (totalAdd n (fun j => total m (fun i => f i j)) (f m)).symm

def wordSum (M : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => (wordSum M n f + f n % M) % M

theorem wordSumEq (M : Int) (n : Nat) (f : Nat → Int) :
    wordSum M n f = total n f % M := by
  induction n with
  | zero => simp [wordSum, total]
  | succ n ih =>
    rw [wordSum, total, ih]
    exact (Int.add_emod (total n f) (f n) M).symm

def centre (H z : Int) := (z + H) % (2 * H) - H

theorem recover {H z : Int} (lo : -H ≤ z) (hi : z < H) :
    centre H (z % (2 * H)) = z := by
  have e : (z % (2 * H) + H) % (2 * H) = (z + H) % (2 * H) := by
    rw [Int.add_emod (z % (2 * H)), Int.add_emod z, Int.emod_emod]
  unfold centre
  rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

abbrev Digits := Nat → Nat → Int

def decode (B : Int) (k : Nat) (x : Nat → Int) : Int :=
  total k (fun a => B ^ a * x a)

def Fits (B : Int) (n k : Nat) (x : Digits) : Prop :=
  ∀ i, i < n → ∀ a, a < k → Within (x i a) (B - 1)

theorem decodeBound (B : Int) (k : Nat) (x : Nat → Int)
    (h : ∀ a, a < k → Within (x a) (B - 1)) :
    Within (decode B k x) (B ^ k - 1) := by
  unfold decode
  induction k with
  | zero => simp [Within, total]
  | succ k ih =>
    have p := ih (fun a ha => h a (by omega))
    have t : Within (B ^ k) (B ^ k) := by unfold Within at *; omega
    have q := withinMul t (h k (by omega))
    rw [total, Int.pow_succ]
    rw [Int.mul_sub, Int.mul_one] at q
    unfold Within at *
    omega

def dot (n : Nat) (x y : Nat → Int) := total n (fun i => x i * y i)

def block (H : Int) (n : Nat) (x y : Digits) (a b : Nat) : Int :=
  centre H (wordSum (2 * H) n (fun i => x i a * y i b))

def product (B H : Int) (n k : Nat) (x y : Digits) : Int :=
  total k (fun a => total k (fun b => (B ^ a * B ^ b) * block H n x y a b))

theorem blockExact {B H : Int} {n k : Nat} {x y : Digits}
    (hx : Fits B n k x) (hy : Fits B n k y)
    (cap : (n : Int) * ((B - 1) * (B - 1)) < H)
    {a b : Nat} (ha : a < k) (hb : b < k) :
    block H n x y a b = total n (fun i => x i a * y i b) := by
  have t := totalWithin n (fun i => x i a * y i b) ((B - 1) * (B - 1))
    (fun i hi => withinMul (hx i hi a ha) (hy i hi b hb))
  unfold Within at t
  unfold block
  rw [wordSumEq]
  exact recover (by omega) (by omega)

theorem ozakiExact {B H : Int} {n k : Nat} {x y : Digits}
    (hx : Fits B n k x) (hy : Fits B n k y)
    (cap : (n : Int) * ((B - 1) * (B - 1)) < H) :
    product B H n k x y =
      dot n (fun i => decode B k (x i)) (fun i => decode B k (y i)) := by
  unfold product dot decode
  conv =>
    rhs
    simp only [totalRight]; simp only [totalLeft]
  rw [totalSwap n k (fun i a => total k (fun b => (B ^ a * x i a) * (B ^ b * y i b)))]
  refine totalCong k _ _ (fun a ha => ?_)
  rw [totalSwap n k (fun i b => (B ^ a * x i a) * (B ^ b * y i b))]
  refine totalCong k _ _ (fun b hb => ?_)
  rw [blockExact hx hy cap ha hb, totalLeft]
  refine totalCong n _ _ (fun i _ => ?_)
  simp only [Int.mul_assoc]
  rw [← Int.mul_assoc (B ^ b), Int.mul_comm (B ^ b) (x i a), Int.mul_assoc]

def errorNumerator (n k : Nat) (B D : Int) : Int :=
  (n : Int) * (D * (B ^ k * D) + ((B ^ k - 1) * D) * D)

theorem ozakiBound {B H D : Int} {n k : Nat} {x y : Digits}
    (hx : Fits B n k x) (hy : Fits B n k y)
    (cap : (n : Int) * ((B - 1) * (B - 1)) < H)
    (hd : 0 < D) (X Y : Nat → Int)
    (hY : ∀ i, i < n → Within (Y i) (B ^ k * D))
    (rx : ∀ i, i < n → Within (X i - decode B k (x i) * D) D)
    (ry : ∀ i, i < n → Within (Y i - decode B k (y i) * D) D) :
    Within (dot n X Y - product B H n k x y * (D * D)) (errorNumerator n k B D) := by
  rw [ozakiExact hx hy cap]
  unfold dot errorNumerator
  rw [totalRight, ← totalSub]
  refine totalWithin n _ _ (fun i hi => ?_)
  have p := withinMul (rx i hi) (hY i hi)
  have d : Within D D := by unfold Within; omega
  have q := withinMul (withinMul (decodeBound B k (x i) (hx i hi)) d) (ry i hi)
  let u := decode B k (x i)
  let v := decode B k (y i)
  have e : (u * D) * (v * D) = (u * v) * (D * D) := by
    simp only [Int.mul_assoc]
    rw [← Int.mul_assoc D, Int.mul_comm D v, Int.mul_assoc]
  change Within (X i * Y i - (u * v) * (D * D)) _
  change Within ((X i - u * D) * Y i) _ at p
  change Within (u * D * (Y i - v * D)) _ at q
  rw [Int.sub_mul] at p
  rw [Int.mul_sub, e] at q
  unfold Within at *
  omega

theorem wordGrid (M : Int) (k : Nat) (f : Nat → Nat → Int) :
    wordSum M k (fun a => wordSum M k (f a)) =
      total k (fun a => total k (f a)) % M := by
  suffices p : ∀ m, wordSum M m (fun a => wordSum M k (f a)) =
      wordSum M m (fun a => total k (f a)) by
    rw [p k, wordSumEq]
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [wordSum, wordSum, ih, wordSumEq M k, Int.emod_emod]

def wideProduct (B H L : Int) (n k : Nat) (x y : Digits) : Int :=
  centre L (wordSum (2 * L) k (fun a => wordSum (2 * L) k
    (fun b => (B ^ a * B ^ b) * block H n x y a b)))

theorem wideExact {B H L : Int} {n k : Nat} {x y : Digits}
    (hx : Fits B n k x) (hy : Fits B n k y)
    (cap : (n : Int) * ((B - 1) * (B - 1)) < H)
    (wide : (n : Int) * ((B ^ k - 1) * (B ^ k - 1)) < L) :
    wideProduct B H L n k x y = product B H n k x y := by
  have t : Within (product B H n k x y) ((n : Int) * ((B ^ k - 1) * (B ^ k - 1))) := by
    rw [ozakiExact hx hy cap]
    exact totalWithin n _ _ (fun i hi =>
      withinMul (decodeBound B k (x i) (hx i hi)) (decodeBound B k (y i) (hy i hi)))
  unfold wideProduct
  rw [wordGrid (2 * L) k (fun a b => (B ^ a * B ^ b) * block H n x y a b)]
  change centre L (product B H n k x y % (2 * L)) = product B H n k x y
  unfold Within at t
  exact recover (by omega) (by omega)

end ArithModelOzakiClosure
