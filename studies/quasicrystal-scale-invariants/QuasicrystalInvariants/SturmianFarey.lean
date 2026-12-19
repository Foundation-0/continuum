import QuasicrystalInvariants.Arithmetic

namespace Quasicrystal

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

abbrev F (n : Nat) := Int.ofNat (fib n)

theorem fib_step (n : Nat) : F (n+2) = F n + F (n+1) := rfl

-- Offset k gives the two indices n+k and n without truncated subtraction.
theorem docagne (n k : Nat) :
    F (n+k)*F (n+1) - F (n+k+1)*F n = (-1)^n*F k := by
  induction n with
  | zero =>
    rw [Nat.zero_add, ipow_zero, ione_mul, show F 1 = 1 from rfl,
      show F 0 = 0 from rfl, imul_one, imul_zero, isub_eq, show -(0:Int) = 0 from rfl,
      iadd_zero]
  | succ n ih =>
    rw [Nat.succ_add, fib_step n, fib_step (n+k), imul_add, iadd_mul, idiff_add,
      ipow_succ, imul_neg, imul_one, ineg_mul, ← ih, isub_eq, isub_eq, ineg_add,
      ineg_neg, iadd_comm]

theorem cassini (n : Nat) :
    F (n+2)*F n - F (n+1)^2 = (-1)^(n+1) := by
  have h := docagne n 1
  rw [show F 1 = 1 from rfl, imul_one] at h
  rw [isquare, ipow_succ, imul_neg, imul_one, ← h, isub_eq, isub_eq, ineg_add,
    ineg_neg, iadd_comm]

theorem fib_add (n r : Nat) : F (n+r+1) = F n*F r + F (n+1)*F (r+1) := by
  match r with
  | 0 => rw [show F 0 = 0 from rfl, show F (0+1) = 1 from rfl,
      imul_zero, izero_add, imul_one]
  | 1 => rw [show F 1 = 1 from rfl, show F (1+1) = 1 from rfl, imul_one, imul_one]; rfl
  | r+2 =>
    erw [fib_step (n+r+1), fib_add n r, fib_add n (r+1), iadd_four_swap,
      ← imul_add, ← imul_add]; rfl

theorem catalan (n k : Nat) :
    F (n+k+k)*F n - F (n+k)^2 = (-1)^(n+1)*F k^2 := by
  cases k with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, isquare, isquare, isub_self, show F 0 = 0 from rfl, imul_zero, imul_zero]
  | succ r =>
    have h := docagne n (r+1)
    let m := n+(r+1)
    change F m*F (n+1) - F (m+1)*F n = _ at h
    change F (m+r+1)*F n - F m^2 = _
    rw [isquare, fib_add m r, iadd_mul, imul_assoc (F m), imul_comm (F r) (F n),
      imul_assoc (F (m+1)), imul_comm (F (r+1)) (F n), ← imul_assoc (F (m+1)),
      show F m * F m = F m * (F n*F r + F (n+1)*F (r+1)) from
        congrArg (fun t => F m*t) (fib_add n r), imul_add, ← imul_assoc (F m) (F (n+1)),
      iadd_comm (F m*(F n*F r)), iadd_comm (F m*(F n*F r)), idiff_add, ← isub_mul,
      isquare, ipow_succ, imul_neg, imul_one, ← imul_assoc, ineg_mul, ← h,
      isub_eq, isub_eq, ineg_add, ineg_neg, iadd_comm]

theorem consecutive_bezout (n : Nat) :
    ∃ a b : Int, a*F n + b*F (n+1) = 1 := by
  let s := (-1:Int)^(n+1)
  refine ⟨s*F (n+2), -(s*F (n+1)), ?_⟩
  rw [ineg_mul, imul_assoc, imul_assoc, ← isub_eq, ← imul_sub, ← isquare,
    cassini]
  have unit (k : Nat) : (-1:Int)^k * (-1)^k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ipow_succ, imul_four_swap, ih]; rfl
  exact unit _

theorem unit_gap {x y : Int} (h : y-x = 1) : x < y := by
  change x+1 ≤ y
  rw [← h, isub_eq, iadd_comm y, ← iadd_assoc, iadd_neg_right, izero_add]
  exact ile_refl_af _

theorem farey_mediant (a b c d : Int) (_hb : b > 0) (_hd : d > 0) (h : b*c-a*d = 1) :
    a*(b+d) < (a+c)*b ∧ (a+c)*d < c*(b+d) ∧
    b*(a+c)-a*(b+d) = 1 ∧ (b+d)*c-(a+c)*d = 1 := by
  have l : b*(a+c)-a*(b+d) = 1 := by
    rw [imul_add, imul_add, imul_comm b a, iadd_comm (a*b), iadd_comm (a*b), idiff_add, h]
  have r : (b+d)*c-(a+c)*d = 1 := by
    rw [iadd_mul, iadd_mul, imul_comm d c, idiff_add, h]
  exact ⟨unit_gap (by rw [imul_comm (a+c), l]), unit_gap (by rw [imul_comm c, r]), l, r⟩

def substitute : List Nat → List Nat
  | [] => []
  | 0::xs => 1::substitute xs
  | _::xs => 1::0::substitute xs

def fibWord : Nat → List Nat
  | 0 => [1]
  | n+1 => substitute (fibWord n)

-- Pair cumulative counts k places apart to enumerate every k-factor.
def cumulative (s : Nat) : List Nat → List Nat
  | [] => [s]
  | x::xs => s::cumulative (s+x) xs

def balancedAt (sums : List Nat) (k : Nat) : Bool :=
  let counts := (sums.drop k).zipWith Nat.sub sums
  counts.foldl max 0 ≤ counts.foldl min k + 1

def balanced (w : List Nat) : Bool :=
  (List.range (w.length+1)).all (balancedAt (cumulative 0 w))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sturmian_balance :
    [5,6,7,8,9].map (fun n => (fibWord n).length) = [13,21,34,55,89] ∧
    [5,6,7,8,9].all (fun n => balanced (fibWord n)) = true := by decide +kernel

theorem imbalanced_word : balancedAt (cumulative 0 [1,1,0,0]) 2 = false := rfl

end Quasicrystal
