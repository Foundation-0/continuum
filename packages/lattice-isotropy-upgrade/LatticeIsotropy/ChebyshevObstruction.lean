-- SPDX-License-Identifier: MIT
import LatticeIsotropy.ZPhi

/-!
# Exact Chebyshev Monicity, Gauss-Lemma Non-Integrality, and Algebraic Obstructions

Pure `Init` Lean 4.36.0 (`[propext, Quot.sound]` ONLY; zero Mathlib, zero `Classical.choice`).

Proves (purely algebraically over `Int`, `Z[phi]`, and `Z[phi, sqrt(2)]`; the constructive
real `CReal` / `arccosCReal` / Niven bridge lives in `SchurLatticeUpgrade.LatticeUpgrade`):
1. Monic Chebyshev polynomials `chebC q` (`C_0 = 2, C_1 = t, C_{k+2} = t*C_{k+1} - C_k`)
   are monic of degree `q` for ALL `q >= 1`, and remain monic after subtracting any constant `s`.
2. General Gauss-Lemma / prime-content non-integrality theorem:
   for ANY `a, b, c : Int` with `a > 1` and `gcd(a, b, c) = 1`, NO monic polynomial `P in Z[t]`
   admits `m * P = (a t^2 + b t + c) * Q` for any `m > 0` and `Q in Z[t]`.
   Instantiated for the `V120` covering quadratic (`4y^2 + 2y - 11 = 0`) and `V600` packing
   quadratic (`4y^2 - 2y - 11 = 0`).
3. Direct mod-2 unit obstruction in `Z[phi]`: for ANY non-even `num : ZPhi` and ANY monic `P in Z[t]`
   of degree `d >= 1`, `evalClearedZPhi P num 2 != 0` — obstructing any monic Chebyshev identity
   for the cleared `V120` covering and `V600` packing double-angle numerators.
4. Direct mod-151 unit obstruction in `Z[phi, sqrt(2)]` via the exact ring homomorphism
   `phi |-> 28, sqrt(2) |-> 105 (mod 151)` (`22 * 103 ≡ 1 mod 151`): for ANY monic `P in Z[t]`
   of degree `d >= 1`, `evalClearedS2 P v720CovDoubleNum 151 != 0`, together with the annihilating
   primitive quartic `151*t^4 + 582*t^3 + 89*t^2 - 1822*t - 1759 = 0`.
-/

namespace LatticeIsotropy

/-! ## Integer Polynomials (`List Int`, ascending degree `[c_0, c_1, ..., c_d]`) -/

def polyCoeff (P : List Int) (k : Nat) : Int :=
  match P, k with
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: rest, k + 1 => polyCoeff rest k

def polySub : List Int → List Int → List Int
  | [], [] => []
  | a :: as, [] => a :: as
  | [], b :: bs => (-b) :: polySub [] bs
  | a :: as, b :: bs => (a - b) :: polySub as bs

def polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyShift (P : List Int) : List Int := 0 :: P

def polyScale (m : Int) (P : List Int) : List Int := P.map (fun c => m * c)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, Q => polyAdd (polyScale a Q) (polyShift (polyMul as Q))

/-- `IsMonic P d` means `P` has exact length `d + 1` and leading coefficient `polyCoeff P d = 1`. -/
def IsMonic (P : List Int) (d : Nat) : Prop :=
  P.length = d + 1 ∧ polyCoeff P d = 1

theorem polyCoeff_out_of_bounds {P : List Int} {k : Nat} (hk : P.length ≤ k) : polyCoeff P k = 0 := by
  induction P generalizing k with
  | nil => simp [polyCoeff]
  | cons c cs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [polyCoeff]
      exact ih (by simp at hk; omega)

theorem polySub_length (P Q : List Int) : (polySub P Q).length = max P.length Q.length := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => rfl
    | cons b bs ihq => simp [polySub, ihq]
  | cons a as ih =>
    cases Q with
    | nil => simp [polySub]
    | cons b bs => simp [polySub, ih]

theorem polyCoeff_polySub (P Q : List Int) (k : Nat) :
    polyCoeff (polySub P Q) k = polyCoeff P k - polyCoeff Q k := by
  induction P generalizing Q k with
  | nil =>
    induction Q generalizing k with
    | nil => simp [polySub, polyCoeff]
    | cons b bs ihq =>
      cases k with
      | zero => simp [polySub, polyCoeff]
      | succ k' => simp [polySub, polyCoeff, ihq]
  | cons a as ih =>
    cases Q with
    | nil =>
      cases k with
      | zero => simp [polySub, polyCoeff]
      | succ k' => simp [polySub, polyCoeff]
    | cons b bs =>
      cases k with
      | zero => simp [polySub, polyCoeff]
      | succ k' => simp [polySub, polyCoeff, ih]

theorem polyCoeff_polyAdd (P Q : List Int) (k : Nat) :
    polyCoeff (polyAdd P Q) k = polyCoeff P k + polyCoeff Q k := by
  induction P generalizing Q k with
  | nil => simp [polyAdd, polyCoeff]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b bs =>
      cases k with
      | zero => simp [polyAdd, polyCoeff]
      | succ k' => simp [polyAdd, polyCoeff, ih]

theorem polyCoeff_polyScale (m : Int) (P : List Int) (k : Nat) :
    polyCoeff (polyScale m P) k = m * polyCoeff P k := by
  induction P generalizing k with
  | nil => simp [polyScale, polyCoeff]
  | cons a as ih =>
    cases k with
    | zero => simp [polyScale, polyCoeff]
    | succ k' => simp only [polyScale, List.map_cons, polyCoeff]; exact ih k'

theorem polyCoeff_polyShift_succ (P : List Int) (k : Nat) :
    polyCoeff (polyShift P) (k + 1) = polyCoeff P k := rfl

theorem polyCoeff_polyShift_zero (P : List Int) :
    polyCoeff (polyShift P) 0 = 0 := rfl

/-! ## Monic Chebyshev Polynomials `C_q(t) = 2 * T_q(t / 2)` -/

def chebC : Nat → List Int
  | 0 => [2]
  | 1 => [0, 1]
  | n + 2 => polySub (polyShift (chebC (n + 1))) (chebC n)

theorem chebC_5_exact : chebC 5 = [0, 5, 0, -5, 0, 1] := by decide
theorem chebC_10_exact : chebC 10 = [-2, 0, 25, 0, -50, 0, 35, 0, -10, 0, 1] := by decide

theorem chebC_length : ∀ n : Nat, (chebC n).length = n + 1 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp only [chebC, polySub_length, polyShift, List.length_cons]
    have h1 := ih (k + 1) (by omega)
    have h0 := ih k (by omega)
    omega

theorem chebC_monic : ∀ q : Nat, 1 ≤ q → IsMonic (chebC q) q := by
  intro q hq
  refine ⟨chebC_length q, ?_⟩
  cases q with
  | zero => omega
  | succ m =>
    induction m with
    | zero => decide
    | succ k ih =>
      simp only [chebC, polyCoeff_polySub, polyCoeff_polyShift_succ]
      have h0 : polyCoeff (chebC k) (k + 2) = 0 := by
        apply polyCoeff_out_of_bounds
        rw [chebC_length]; omega
      rw [h0, ih (by omega)]
      omega

theorem chebC_sub_const_monic (q : Nat) (hq : 1 ≤ q) (s : Int) :
    IsMonic (polySub (chebC q) [s]) q := by
  have hm := chebC_monic q hq
  constructor
  · rw [polySub_length, hm.1]; simp
  · rw [polyCoeff_polySub, hm.2]
    have hs : polyCoeff [s] q = 0 := by
      cases q with
      | zero => omega
      | succ k => simp [polyCoeff]
    rw [hs]; omega

/-! ## General Gauss-Lemma Non-Integrality for Primitive Non-Monic Quadratics -/

/-- Sum `∑_{j=0}^{k} f j` over `Int`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_dvd {p : Int} {n : Nat} {f : Nat → Int}
    (h : ∀ j, j < n → p ∣ f j) : p ∣ sumInt n f := by
  induction n with
  | zero => exact ⟨0, by simp [sumInt]⟩
  | succ k ih =>
    simp only [sumInt]
    exact Int.dvd_add (ih (fun j hj => h j (by omega))) (h k (by omega))

theorem polyCoeff_polyMul (P Q : List Int) (k : Nat) :
    polyCoeff (polyMul P Q) k = sumInt (k + 1) (fun i => polyCoeff P i * polyCoeff Q (k - i)) := by
  induction P generalizing k with
  | nil =>
    simp only [polyMul, polyCoeff]
    suffices ∀ m : Nat, sumInt m (fun i => (0 : Int) * polyCoeff Q (k - i)) = 0 from (this (k + 1)).symm
    intro m; induction m with
    | zero => rfl
    | succ r ihr =>
      change sumInt r (fun i => (0 : Int) * polyCoeff Q (k - i)) + (0 : Int) * polyCoeff Q (k - r) = 0
      rw [Int.zero_mul, Int.add_zero]; exact ihr
  | cons a as ih =>
    simp only [polyMul, polyCoeff_polyAdd, polyCoeff_polyScale]
    cases k with
    | zero => simp [polyShift, polyCoeff, sumInt]
    | succ k' =>
      rw [polyCoeff_polyShift_succ, ih k']
      have hshift : ∀ m : Nat, sumInt (m + 1) (fun i => polyCoeff (a :: as) i * polyCoeff Q (k' + 1 - i)) =
          a * polyCoeff Q (k' + 1) + sumInt m (fun i => polyCoeff as i * polyCoeff Q (k' - i)) := by
        intro m
        induction m with
        | zero => simp [sumInt, polyCoeff]
        | succ r ihr =>
          change sumInt (r + 1) (fun i => polyCoeff (a :: as) i * polyCoeff Q (k' + 1 - i)) +
                 polyCoeff (a :: as) (r + 1) * polyCoeff Q (k' + 1 - (r + 1)) =
                 a * polyCoeff Q (k' + 1) + (sumInt r (fun i => polyCoeff as i * polyCoeff Q (k' - i)) +
                 polyCoeff as r * polyCoeff Q (k' - r))
          rw [ihr]
          have hsub : k' + 1 - (r + 1) = k' - r := by omega
          simp only [polyCoeff, hsub]; omega
      rw [hshift (k' + 1)]

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

private theorem exists_prime_factor {m : Nat} (hm : 2 ≤ m) :
    ∃ p : Nat, IsPrimeNat p ∧ p ∣ m := by
  refine Nat.strongRecOn m (fun n ih hn => ?_) hm
  -- Search smallest divisor d >= 2 of n via bounded recursion
  suffices ∀ k : Nat, 2 ≤ k → (∀ d, 2 ≤ d → d < k → n % d ≠ 0) → k ≤ n →
      ∃ p : Nat, IsPrimeNat p ∧ p ∣ n from
    this 2 (by omega) (fun d hd1 hd2 => by omega) hn
  intro k hk hno hle
  -- Induct on n - k
  have aux : ∀ r : Nat, ∀ k : Nat, 2 ≤ k → k + r = n → (∀ d, 2 ≤ d → d < k → n % d ≠ 0) →
      ∃ p : Nat, IsPrimeNat p ∧ p ∣ n := by
    intro r
    induction r with
    | zero =>
      intro k hk hkr hno
      refine ⟨n, ⟨by omega, fun d hd1 hd2 => hno d hd1 (by omega)⟩, Nat.dvd_refl n⟩
    | succ r' ihr =>
      intro k hk hkr hno
      by_cases hdiv : n % k = 0
      · refine ⟨k, ⟨hk, ?_⟩, Nat.dvd_of_mod_eq_zero hdiv⟩
        intro d hd1 hd2 hkd
        have hd_dvd_k : d ∣ k := Nat.dvd_of_mod_eq_zero hkd
        have hk_dvd_n : k ∣ n := Nat.dvd_of_mod_eq_zero hdiv
        have hd_dvd_n : d ∣ n := Nat.dvd_trans hd_dvd_k hk_dvd_n
        exact hno d hd1 hd2 (Nat.mod_eq_zero_of_dvd hd_dvd_n)
      · exact ihr (k + 1) (by omega) (by omega) (fun d hd1 hd2 => by
          by_cases hdk : d = k
          · subst hdk; exact hdiv
          · exact hno d hd1 (by omega))
  exact aux (n - k) k hk (by omega) hno

private theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · left; exact ha
  · right
    -- Strong induction on positive x < p with p | x * b: if x = 1 then p | b;
    -- if 1 < x < p, divide p = q * x + r with 0 < r < x (since p is prime!), so p | r * b, descent!
    suffices ∀ x : Nat, 0 < x → x < p → p ∣ x * b → p ∣ b by
      have hrem_pos : 0 < a % p := by
        by_cases h0 : a % p = 0
        · exfalso; exact ha (Nat.dvd_of_mod_eq_zero h0)
        · omega
      have hrem_lt : a % p < p := Nat.mod_lt a (by have := hp.1; omega)
      have hrem_dvd : p ∣ (a % p) * b := by
        have hdiv : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
        have hmul : a * b = p * ((a / p) * b) + (a % p) * b := by
          conv => lhs; rw [hdiv]
          rw [Nat.add_mul, Nat.mul_assoc]
        rcases h with ⟨k, hk⟩
        have hsub : (a % p) * b = p * (k - (a / p) * b) := by
          rw [Nat.mul_sub]
          have hle : p * ((a / p) * b) ≤ p * k := by omega
          omega
        exact ⟨k - (a / p) * b, hsub⟩
      exact this (a % p) hrem_pos hrem_lt hrem_dvd
    intro x
    refine Nat.strongRecOn x ?_
    intro x ih hxpos hxlt hxb
    by_cases hx1 : x = 1
    · subst hx1; simpa using hxb
    · have hr_pos : 0 < p % x := by
        by_cases h0 : p % x = 0
        · exfalso; exact hp.2 x (by omega) hxlt h0
        · omega
      have hr_lt : p % x < x := Nat.mod_lt p hxpos
      have hdiv : p = x * (p / x) + p % x := (Nat.div_add_mod p x).symm
      have hrb : p ∣ (p % x) * b := by
        rcases hxb with ⟨k, hk⟩
        have hmul : p * b = x * (p / x) * b + (p % x) * b := by
          conv => lhs; rw [hdiv]
          rw [Nat.add_mul]
        have hterm : x * (p / x) * b = p * (k * (p / x)) := by
          calc x * (p / x) * b = (x * b) * (p / x) := by ac_rfl
            _ = (p * k) * (p / x) := by rw [hk]
            _ = p * (k * (p / x)) := Nat.mul_assoc _ _ _
        have hsub : (p % x) * b = p * (b - k * (p / x)) := by
          rw [Nat.mul_sub]; omega
        exact ⟨b - k * (p / x), hsub⟩
      exact ih (p % x) hr_lt hr_pos (by omega) hrb

theorem prime_dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrimeNat p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases prime_dvd_mul_nat hp hnat with ha | hb
  · left; exact Int.ofNat_dvd_left.mpr ha
  · right; exact Int.ofNat_dvd_left.mpr hb

/-- Constructive decidable characterization of divisibility in `Int` (zero `Classical.choice`). -/
private theorem intDvd_iff_emod (p : Nat) (x : Int) : (p : Int) ∣ x ↔ x % (p : Int) = 0 :=
  Int.dvd_iff_emod_eq_zero

/-- Constructive search for the least `i < n` with `f i % p != 0`. -/
private def findFirstNotDvd (p : Nat) (f : Nat → Int) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
    match findFirstNotDvd p f m with
    | some i => some i
    | none => if f m % (p : Int) = 0 then none else some m

private theorem findFirstNotDvd_some (p : Nat) (f : Nat → Int) :
    ∀ n i, findFirstNotDvd p f n = some i →
      i < n ∧ ¬ ((p : Int) ∣ f i) ∧ ∀ j, j < i → (p : Int) ∣ f j := by
  intro n
  induction n with
  | zero => intro i h; cases h
  | succ m ih =>
    intro i h
    unfold findFirstNotDvd at h
    cases hprev : findFirstNotDvd p f m with
    | some k =>
      rw [hprev] at h
      have hki : k = i := Option.some.inj h
      subst hki
      rcases ih k hprev with ⟨hklt, hnd, hmin⟩
      exact ⟨by omega, hnd, hmin⟩
    | none =>
      rw [hprev] at h
      by_cases hm : f m % (p : Int) = 0
      · simp only [hm, ite_true] at h; cases h
      · simp only [hm, ite_false] at h
        have hmi : m = i := Option.some.inj h
        subst hmi
        have hall : ∀ n', findFirstNotDvd p f n' = none → ∀ j, j < n' → (p : Int) ∣ f j := by
          intro n'; induction n' with
          | zero => intro _ j hj; omega
          | succ r ihr =>
            intro hr j hj
            unfold findFirstNotDvd at hr
            cases hp' : findFirstNotDvd p f r with
            | some _ => rw [hp'] at hr; cases hr
            | none =>
              rw [hp'] at hr
              by_cases hrem : f r % (p : Int) = 0
              · by_cases hjr : j = r
                · subst hjr; exact (intDvd_iff_emod p (f j)).mpr hrem
                · exact ihr hp' j (by omega)
              · simp only [hrem, ite_false] at hr; cases hr
        exact ⟨by omega, fun hd => hm ((intDvd_iff_emod p (f m)).mp hd), hall m hprev⟩

private theorem findFirstNotDvd_none (p : Nat) (f : Nat → Int) :
    ∀ n, findFirstNotDvd p f n = none → ∀ j, j < n → (p : Int) ∣ f j := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro h j hj
    unfold findFirstNotDvd at h
    cases hprev : findFirstNotDvd p f m with
    | some _ => rw [hprev] at h; cases h
    | none =>
      rw [hprev] at h
      by_cases hm : f m % (p : Int) = 0
      · by_cases hjm : j = m
        · subst hjm; exact (intDvd_iff_emod p (f j)).mpr hm
        · exact ih hprev j (by omega)
      · simp only [hm, ite_false] at h; cases h

/-- Constructive search for the largest `j < n` with `polyCoeff Q j != 0`. -/
private def findMaxNz (Q : List Int) : Nat → Option Nat
  | 0 => none
  | m + 1 => if polyCoeff Q m = 0 then findMaxNz Q m else some m

private theorem findMaxNz_some (Q : List Int) :
    ∀ n j0, findMaxNz Q n = some j0 →
      j0 < n ∧ polyCoeff Q j0 ≠ 0 ∧ ∀ r, j0 < r → r < n → polyCoeff Q r = 0 := by
  intro n
  induction n with
  | zero => intro j0 h; cases h
  | succ m ih =>
    intro j0 h
    unfold findMaxNz at h
    by_cases hm : polyCoeff Q m = 0
    · simp only [hm, ite_true] at h
      rcases ih j0 h with ⟨hjlt, hjnz, hjmax⟩
      refine ⟨by omega, hjnz, fun r hr1 hr2 => ?_⟩
      by_cases hrm : r = m
      · subst hrm; exact hm
      · exact hjmax r hr1 (by omega)
    · simp only [hm, ite_false] at h
      have hmj : m = j0 := Option.some.inj h
      subst hmj
      exact ⟨by omega, hm, fun r hr1 hr2 => False.elim (by omega)⟩

private theorem findMaxNz_none (Q : List Int) :
    ∀ n, findMaxNz Q n = none → ∀ j, j < n → polyCoeff Q j = 0 := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro h j hj
    unfold findMaxNz at h
    by_cases hm : polyCoeff Q m = 0
    · simp only [hm, ite_true] at h
      by_cases hjm : j = m
      · subst hjm; exact hm
      · exact ih h j (by omega)
    · simp only [hm, ite_false] at h; cases h

/-- Helper: find least index `i < n` where `¬ ((p : Int) ∣ f i)` constructively (zero `Classical.choice`). -/
private theorem exists_least_not_dvd {p : Nat} {f : Nat → Int} {n : Nat}
    (h : ∃ i, i < n ∧ ¬ ((p : Int) ∣ f i)) :
    ∃ i, i < n ∧ ¬ ((p : Int) ∣ f i) ∧ ∀ j, j < i → (p : Int) ∣ f j := by
  cases hres : findFirstNotDvd p f n with
  | some i => exact ⟨i, findFirstNotDvd_some p f n i hres⟩
  | none =>
    rcases h with ⟨k, hk, hnd⟩
    exact False.elim (hnd (findFirstNotDvd_none p f n hres k hk))

/-- Gauss's Prime Content Lemma for integer polynomials:
    if a prime `p` divides every coefficient of `F * Q` and does NOT divide every coefficient of `F`,
    then `p` divides every coefficient of `Q`. -/
private theorem nat_lt_of_lt_succ_ne (a b : Nat) (h1 : a < b + 1) (h2 : b ≠ a) : a < b := by omega
private theorem nat_add_sub_lt (a b r : Nat) (hr : r < a + b + 1) (h1 : ¬ (r < a)) (h2 : r ≠ a) :
    a + b - r < b := by omega

theorem gauss_prime_content {p : Nat} (hp : IsPrimeNat p) (F Q : List Int)
    (hFQ : ∀ k, (p : Int) ∣ polyCoeff (polyMul F Q) k)
    (hF : ∃ i, i < F.length ∧ ¬ ((p : Int) ∣ polyCoeff F i)) :
    ∀ j, (p : Int) ∣ polyCoeff Q j := by
  rcases exists_least_not_dvd hF with ⟨i0, _, hi0_nd, hi0_min⟩
  clear hF
  intro j
  cases hQ : findFirstNotDvd p (polyCoeff Q) Q.length with
  | some j0 =>
    exfalso
    rcases findFirstNotDvd_some p (polyCoeff Q) Q.length j0 hQ with ⟨_, hj0_nd, hj0_min⟩
    have hcoeff := hFQ (i0 + j0)
    rw [polyCoeff_polyMul] at hcoeff
    have hsplit : ∀ n : Nat, i0 < n →
        (∀ r, r < n → r ≠ i0 → (p : Int) ∣ polyCoeff F r * polyCoeff Q (i0 + j0 - r)) →
        ∃ S : Int, (p : Int) ∣ S ∧
          sumInt n (fun r => polyCoeff F r * polyCoeff Q (i0 + j0 - r)) =
          S + polyCoeff F i0 * polyCoeff Q j0 := by
      intro n
      induction n with
      | zero => intro hi; exact False.elim (Nat.not_lt_zero i0 hi)
      | succ m ihm =>
        intro hi hrest
        by_cases hmeq : m = i0
        · subst hmeq
          have hS : (p : Int) ∣ sumInt m (fun r => polyCoeff F r * polyCoeff Q (m + j0 - r)) :=
            sumInt_dvd (fun r hr => hrest r (Nat.lt_succ_of_lt hr) (Nat.ne_of_lt hr))
          refine ⟨sumInt m (fun r => polyCoeff F r * polyCoeff Q (m + j0 - r)), hS, ?_⟩
          simp only [sumInt, Nat.add_sub_cancel_left]
        · rcases ihm (nat_lt_of_lt_succ_ne i0 m hi hmeq) (fun r hr hne => hrest r (Nat.lt_succ_of_lt hr) hne) with ⟨S, hSp, hSeq⟩
          have hm_dvd := hrest m (Nat.lt_succ_self m) hmeq
          refine ⟨S + polyCoeff F m * polyCoeff Q (i0 + j0 - m), Int.dvd_add hSp hm_dvd, ?_⟩
          simp only [sumInt]; rw [hSeq]; exact Int.add_right_comm _ _ _
    have hall_other : ∀ r, r < i0 + j0 + 1 → r ≠ i0 →
        (p : Int) ∣ polyCoeff F r * polyCoeff Q (i0 + j0 - r) := by
      intro r hr hne
      by_cases hlt : r < i0
      · exact Int.dvd_trans (hi0_min r hlt) (Int.dvd_mul_right _ _)
      · exact Int.dvd_trans (hj0_min (i0 + j0 - r) (nat_add_sub_lt i0 j0 r hr hlt hne)) (Int.dvd_mul_left _ _)
    have hi0_lt : i0 < i0 + j0 + 1 := Nat.lt_succ_of_le (Nat.le_add_right i0 j0)
    rcases hsplit (i0 + j0 + 1) hi0_lt hall_other with ⟨S, hSp, hSeq⟩
    rw [hSeq] at hcoeff
    have hterm : (p : Int) ∣ polyCoeff F i0 * polyCoeff Q j0 := by
      have hsub : polyCoeff F i0 * polyCoeff Q j0 = (S + polyCoeff F i0 * polyCoeff Q j0) - S := by
        rw [Int.add_comm, Int.add_sub_cancel]
      rw [hsub]; exact Int.dvd_sub hcoeff hSp
    rcases prime_dvd_mul_int hp hterm with h1 | h2
    · exact hi0_nd h1
    · exact hj0_nd h2
  | none =>
    by_cases hj : j < Q.length
    · exact findFirstNotDvd_none p (polyCoeff Q) Q.length hQ j hj
    · rw [polyCoeff_out_of_bounds (Nat.le_of_not_lt hj)]; exact Int.dvd_zero _

/-- Leading-coefficient helper for `polyMul [c, b, a] Q`:
    if `Q` is zero past `degQ`, then `polyMul [c, b, a] Q` is zero past `degQ + 2`,
    and at `degQ + 2` its coefficient is `a * polyCoeff Q degQ`. -/
theorem polyCoeff_mul_quad (a b c : Int) (Q : List Int) (k : Nat) :
    polyCoeff (polyMul [c, b, a] Q) (k + 2) =
      c * polyCoeff Q (k + 2) + b * polyCoeff Q (k + 1) + a * polyCoeff Q k := by
  simp only [polyMul, polyCoeff_polyAdd, polyCoeff_polyScale, polyCoeff_polyShift_succ]
  have h0 : polyCoeff (polyShift []) k = 0 := by cases k <;> rfl
  rw [h0]; omega

/-- General Pure-`Init` Non-Integrality Theorem (Gauss-Lemma Obstruction):
    For ANY primitive non-monic quadratic `a t^2 + b t + c` (`a > 1`, no prime divides all of `a, b, c`),
    NO monic polynomial `P in Z[t]` of degree `d >= 1` satisfies `m * P = (a t^2 + b t + c) * Q`
    for any `m >= 1` and `Q in Z[t]`. -/
theorem non_monic_primitive_quad_no_monic_multiple
    (a b c : Int) (ha : 1 < a)
    (hprim : ∀ p : Nat, IsPrimeNat p → ¬ ((p : Int) ∣ c ∧ (p : Int) ∣ b ∧ (p : Int) ∣ a))
    (P : List Int) (d : Nat) (hmonic : IsMonic P d)
    (m : Nat) (hm : 0 < m) (Q : List Int) :
    polyScale (m : Int) P ≠ polyMul [c, b, a] Q := by
  -- Strong induction on m to strip all prime factors using Gauss's Lemma!
  revert Q
  refine Nat.strongRecOn m (fun m ih hm Q heq => ?_) hm
  by_cases hm1 : m = 1
  · subst hm1
    have hP_eq : ∀ k, polyCoeff P k = polyCoeff (polyMul [c, b, a] Q) k := by
      intro k
      have hk := congrArg (fun L => polyCoeff L k) heq
      rw [polyCoeff_polyScale] at hk
      have h1m : ((1 : Nat) : Int) * polyCoeff P k = polyCoeff P k := Int.one_mul _
      rw [h1m] at hk; exact hk
    cases hmax : findMaxNz Q Q.length with
    | none =>
      have hQ0 : ∀ j, polyCoeff Q j = 0 := by
        intro j
        by_cases hj : j < Q.length
        · exact findMaxNz_none Q Q.length hmax j hj
        · exact polyCoeff_out_of_bounds (by omega)
      have h1 := hP_eq d
      rw [hmonic.2, polyCoeff_polyMul] at h1
      have hs0 : ∀ n, sumInt n (fun i => polyCoeff [c, b, a] i * polyCoeff Q (d - i)) = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ r ihr =>
          change sumInt r (fun i => polyCoeff [c, b, a] i * polyCoeff Q (d - i)) +
                 polyCoeff [c, b, a] r * polyCoeff Q (d - r) = 0
          rw [hQ0, Int.mul_zero, Int.add_zero]; exact ihr
      rw [hs0] at h1; exact False.elim (by omega)
    | some j0 =>
      rcases findMaxNz_some Q Q.length j0 hmax with ⟨_, hj0_nz, hj0_max⟩
      have hQ_gt : ∀ r, j0 < r → polyCoeff Q r = 0 := by
        intro r hr
        by_cases hlt : r < Q.length
        · exact hj0_max r hr hlt
        · exact polyCoeff_out_of_bounds (by omega)
      have htop := hP_eq (j0 + 2)
      rw [polyCoeff_mul_quad, hQ_gt (j0 + 2) (by omega), hQ_gt (j0 + 1) (by omega)] at htop
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add] at htop
      have hanz : a * polyCoeff Q j0 ≠ 0 := by
        intro h0
        rcases Int.mul_eq_zero.mp h0 with ha0 | hq0
        · exact False.elim (by omega)
        · exact hj0_nz hq0
      have hj0_le : j0 + 2 ≤ d := by
        by_cases hle : j0 + 2 ≤ d
        · exact hle
        · exfalso
          have hp0 : polyCoeff P (j0 + 2) = 0 := polyCoeff_out_of_bounds (by rw [hmonic.1]; omega)
          rw [hp0] at htop; exact hanz htop.symm
      have hd_le : d ≤ j0 + 2 := by
        by_cases hle : d ≤ j0 + 2
        · exact hle
        · exfalso
          have hdm : d = (d - 2) + 2 := by omega
          have hd_eq := hP_eq d
          rw [hmonic.2, hdm, polyCoeff_mul_quad,
              hQ_gt ((d - 2) + 2) (by omega), hQ_gt ((d - 2) + 1) (by omega),
              hQ_gt (d - 2) (by omega)] at hd_eq
          simp only [Int.mul_zero, Int.add_zero] at hd_eq
          exact False.elim (by omega)
      have hdeq : j0 + 2 = d := by omega
      rw [hdeq, hmonic.2] at htop
      have hnat1 : 1 = a.natAbs * (polyCoeff Q j0).natAbs := by
        have h1 := congrArg Int.natAbs htop
        rw [Int.natAbs_mul] at h1; exact h1
      have hge2 : 2 ≤ a.natAbs := by omega
      have hqpos : 1 ≤ (polyCoeff Q j0).natAbs := Int.natAbs_pos.mpr hj0_nz
      have hprod_ge : 2 ≤ a.natAbs * (polyCoeff Q j0).natAbs := by
        have : 2 * 1 ≤ a.natAbs * (polyCoeff Q j0).natAbs := Nat.mul_le_mul hge2 hqpos
        omega
      exact False.elim (by omega)
  · -- m >= 2: pick a prime factor p of m, apply Gauss's Lemma to divide Q by p, and descend!
    rcases exists_prime_factor (by omega : 2 ≤ m) with ⟨p, hp, hpm⟩
    have hFQ : ∀ k, (p : Int) ∣ polyCoeff (polyMul [c, b, a] Q) k := by
      intro k
      have hk := congrArg (fun L => polyCoeff L k) heq
      rw [polyCoeff_polyScale] at hk
      rw [← hk]
      exact Int.dvd_trans (Int.ofNat_dvd.mpr hpm) (Int.dvd_mul_right _ _)
    have hF_nd : ∃ i, i < ([c, b, a] : List Int).length ∧ ¬ ((p : Int) ∣ polyCoeff [c, b, a] i) := by
      if hc : c % (p : Int) = 0 then
        if hb : b % (p : Int) = 0 then
          if ha' : a % (p : Int) = 0 then
            exact False.elim (hprim p hp ⟨(intDvd_iff_emod p c).mpr hc,
                                          (intDvd_iff_emod p b).mpr hb,
                                          (intDvd_iff_emod p a).mpr ha'⟩)
          else exact ⟨2, show 2 < 3 from by decide, fun hd => ha' ((intDvd_iff_emod p a).mp hd)⟩
        else exact ⟨1, show 1 < 3 from by decide, fun hd => hb ((intDvd_iff_emod p b).mp hd)⟩
      else exact ⟨0, show 0 < 3 from by decide, fun hd => hc ((intDvd_iff_emod p c).mp hd)⟩
    have hQdvd : ∀ j, (p : Int) ∣ polyCoeff Q j := gauss_prime_content hp [c, b, a] Q hFQ hF_nd
    let Q' : List Int := Q.map (fun x => x / (p : Int))
    have hQeq : Q = polyScale (p : Int) Q' := by
      have haux : ∀ L : List Int, (∀ j, (p : Int) ∣ polyCoeff L j) →
          L = polyScale (p : Int) (L.map (fun x => x / (p : Int))) := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons x xs ihL =>
          intro hL
          simp only [polyScale, List.map_cons, List.map_map]
          have hx : (p : Int) ∣ x := hL 0
          have hxeq : x = (p : Int) * (x / (p : Int)) := (Int.mul_ediv_cancel' hx).symm
          have hxs := ihL (fun j => hL (j + 1))
          simp only [polyScale, List.map_map] at hxs
          rw [← hxeq, ← hxs]
      exact haux Q hQdvd
    -- Cancel p from (m / p) * p * P = [c, b, a] * (p * Q')
    clear hF_nd hQdvd hFQ
    rcases hpm with ⟨m', hm'⟩
    have hm'_pos : 0 < m' := by
      cases m' with
      | zero => rw [Nat.mul_zero] at hm'; exact False.elim (by omega)
      | succ k => exact Nat.zero_lt_succ k
    have hm'_lt : m' < m := by
      have hp2 := hp.1
      have h2m : 2 * m' ≤ p * m' := Nat.mul_le_mul_right m' hp2
      clear hprim hp
      omega
    have hmul_scale : polyMul [c, b, a] (polyScale (p : Int) Q') =
        polyScale (p : Int) (polyMul [c, b, a] Q') := by
      -- Prove elementwise via List length + polyCoeff? Simpler: direct induction on first list!
      have aux : ∀ A B : List Int, polyMul A (polyScale (p : Int) B) = polyScale (p : Int) (polyMul A B) := by
        intro A B
        induction A with
        | nil => rfl
        | cons x xs ihA =>
          simp only [polyMul, ihA]
          have hsc : ∀ k : Int, ∀ L : List Int, polyScale k (polyScale (p : Int) L) = polyScale (p : Int) (polyScale k L) := by
            intro k L; induction L with
            | nil => rfl
            | cons y ys ihL =>
              simp only [polyScale, List.map_cons]; congr 1; ac_rfl
          have hsh : ∀ L : List Int, polyShift (polyScale (p : Int) L) = polyScale (p : Int) (polyShift L) := by
            intro L; simp [polyShift, polyScale]
          have hadd : ∀ U V : List Int, polyAdd (polyScale (p : Int) U) (polyScale (p : Int) V) =
              polyScale (p : Int) (polyAdd U V) := by
            intro U
            induction U with
            | nil => intro V; simp [polyScale, polyAdd]
            | cons u us ihU =>
              intro V; cases V with
              | nil => simp [polyScale, polyAdd]
              | cons v vs =>
                simp only [polyScale, polyAdd, List.map_cons]
                congr 1; rw [Int.mul_add]; exact ihU vs
          rw [hsc, hsh, hadd]
      exact aux [c, b, a] Q'
    have hscale_m : polyScale (m : Int) P = polyScale (p : Int) (polyScale (m' : Int) P) := by
      rw [hm', Int.natCast_mul]
      have aux : ∀ L : List Int, polyScale ((p : Int) * (m' : Int)) L = polyScale (p : Int) (polyScale (m' : Int) L) := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ihL => simp only [polyScale, List.map_cons]; congr 1; exact Int.mul_assoc _ _ _
      exact aux P
    rw [hscale_m, hQeq, hmul_scale] at heq
    have hp_ne : (p : Int) ≠ 0 := by have h2 := hp.1; clear hprim hp; omega
    have hcancel : ∀ U V : List Int, polyScale (p : Int) U = polyScale (p : Int) V → U = V := by
      intro U
      induction U with
      | nil => intro V h; cases V <;> simp [polyScale] at h ⊢
      | cons u us ihU =>
        intro V h; cases V with
        | nil => simp [polyScale] at h
        | cons v vs =>
          simp only [polyScale, List.map_cons, List.cons.injEq] at h
          have huv : u = v := by
            have h0 : (p : Int) * (u - v) = 0 := by
              rw [Int.mul_sub, h.1, Int.sub_self]
            have hsub0 : u - v = 0 := (Int.mul_eq_zero.mp h0).resolve_left hp_ne
            exact Int.sub_eq_zero.mp hsub0
          rw [huv, ihU vs h.2]
    exact ih m' hm'_lt hm'_pos Q' (hcancel _ _ heq)

/-- Instantiation for `V120` covering minimal polynomial `4y^2 + 2y - 11 = 0`. -/
theorem v120_quad_4_2_neg11_non_integral (P : List Int) (d : Nat) (hmonic : IsMonic P d)
    (m : Nat) (hm : 0 < m) (Q : List Int) :
    polyScale (m : Int) P ≠ polyMul [-11, 2, 4] Q := by
  apply non_monic_primitive_quad_no_monic_multiple 4 2 (-11) (by omega) ?_ P d hmonic m hm Q
  intro p hp ⟨hc, hb, _⟩
  -- p | 2 => p = 2, but 2 ∤ -11!
  have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hb)
  have hpeq : p = 2 := by have := hp.1; omega
  subst hpeq
  rcases hc with ⟨k, hk⟩
  omega

/-- Instantiation for `V600` packing minimal polynomial `4y^2 - 2y - 11 = 0`. -/
theorem v600_quad_4_neg2_neg11_non_integral (P : List Int) (d : Nat) (hmonic : IsMonic P d)
    (m : Nat) (hm : 0 < m) (Q : List Int) :
    polyScale (m : Int) P ≠ polyMul [-11, -2, 4] Q := by
  apply non_monic_primitive_quad_no_monic_multiple 4 (-2) (-11) (by omega) ?_ P d hmonic m hm Q
  intro p hp ⟨hc, hb, _⟩
  have hb2 : (p : Int) ∣ (2 : Int) := by
    rcases hb with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hb2)
  have hpeq : p = 2 := by have := hp.1; omega
  subst hpeq
  rcases hc with ⟨k, hk⟩
  omega

/-! ## Direct Cleared Evaluation & Mod-2 Unit Obstruction in `Z[phi]` (`V120` & `V600`) -/

def zphiPow (x : ZPhi) : Nat → ZPhi
  | 0 => 1
  | n + 1 => x * zphiPow x n

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * intPow x n

/-- Cleared evaluation of `P` (degree `d = P.length - 1`) at `num / den` in `ZPhi`:
    `evalClearedZPhi P num den = sum_{k=0}^{d} c_k * den^(d - k) * num^k`. -/
def evalClearedZPhiAux : List Int → Nat → ZPhi → Int → ZPhi
  | [], _, _, _ => 0
  | c :: cs, k, num, den =>
    ZPhi.ofInt (c * intPow den cs.length) * zphiPow num k +
    evalClearedZPhiAux cs (k + 1) num den

def evalClearedZPhi (P : List Int) (num : ZPhi) (den : Int) : ZPhi :=
  evalClearedZPhiAux P 0 num den

/-- Exact evaluation of `P in Z[t]` at `x in ZPhi` (`den = 1`). -/
def evalZPhi (P : List Int) (x : ZPhi) : ZPhi :=
  evalClearedZPhi P x 1

/-- Evenness ideal `2 * Z[phi]`. -/
def zphiEven (x : ZPhi) : Prop := x.a % 2 = 0 ∧ x.b % 2 = 0

private theorem zphiEven_zero : zphiEven 0 := ⟨by decide, by decide⟩

private theorem zphiEven_add {x y : ZPhi} (hx : zphiEven x) (hy : zphiEven y) : zphiEven (x + y) := by
  exact ⟨by simp only [ZPhi.add_a]; have := hx.1; have := hy.1; omega,
         by simp only [ZPhi.add_b]; have := hx.2; have := hy.2; omega⟩

private theorem zphiEven_mul_left (c x : ZPhi) (hc : zphiEven c) : zphiEven (c * x) := by
  have ha : c.a = 2 * (c.a / 2) := by have := hc.1; omega
  have hb : c.b = 2 * (c.b / 2) := by have := hc.2; omega
  constructor
  · simp only [ZPhi.mul_a]
    have e1 : c.a * x.a = 2 * ((c.a / 2) * x.a) := (congrArg (· * x.a) ha).trans (Int.mul_assoc _ _ _)
    have e2 : c.b * x.b = 2 * ((c.b / 2) * x.b) := (congrArg (· * x.b) hb).trans (Int.mul_assoc _ _ _)
    omega
  · simp only [ZPhi.mul_b]
    have e1 : c.a * x.b = 2 * ((c.a / 2) * x.b) := (congrArg (· * x.b) ha).trans (Int.mul_assoc _ _ _)
    have e2 : c.b * x.a = 2 * ((c.b / 2) * x.a) := (congrArg (· * x.a) hb).trans (Int.mul_assoc _ _ _)
    have e3 : c.b * x.b = 2 * ((c.b / 2) * x.b) := (congrArg (· * x.b) hb).trans (Int.mul_assoc _ _ _)
    omega

private theorem zphiEven_ofInt_even {n : Int} (hn : n % 2 = 0) : zphiEven (ZPhi.ofInt n) :=
  ⟨hn, by simp⟩

private theorem intPow_two_even {r : Nat} (hr : 1 ≤ r) : intPow 2 r % 2 = 0 := by
  cases r with
  | zero => omega
  | succ k => simp only [intPow]; omega

/-- Primality of the ideal `(2)` in `Z[phi]` (`Z[phi]/(2) ≅ F_4` is a field!). -/
private theorem zphiEven_mul_iff_or {x y : ZPhi} (h : zphiEven (x * y)) :
    zphiEven x ∨ zphiEven y := by
  have h1 : ((x.a % 2) * (y.a % 2) + (x.b % 2) * (y.b % 2)) % 2 = 0 := by
    have ha := h.1
    simp only [ZPhi.mul_a] at ha
    have e : (x.a * y.a + x.b * y.b) % 2 = ((x.a % 2) * (y.a % 2) + (x.b % 2) * (y.b % 2)) % 2 := by
      rw [Int.add_emod, Int.mul_emod, Int.mul_emod x.b y.b, ← Int.add_emod]
    omega
  have h2 : ((x.a % 2) * (y.b % 2) + (x.b % 2) * (y.a % 2) + (x.b % 2) * (y.b % 2)) % 2 = 0 := by
    have hb := h.2
    simp only [ZPhi.mul_b] at hb
    have e : (x.a * y.b + x.b * y.a + x.b * y.b) % 2 =
        ((x.a % 2) * (y.b % 2) + (x.b % 2) * (y.a % 2) + (x.b % 2) * (y.b % 2)) % 2 := by
      have p1 : (x.a * y.b + x.b * y.a) % 2 = ((x.a % 2) * (y.b % 2) + (x.b % 2) * (y.a % 2)) % 2 := by
        rw [Int.add_emod, Int.mul_emod, Int.mul_emod x.b y.a, ← Int.add_emod]
      rw [Int.add_emod, p1, Int.mul_emod x.b y.b, ← Int.add_emod]
    omega
  have hxa : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
  have hxb : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
  have hya : y.a % 2 = 0 ∨ y.a % 2 = 1 := by omega
  have hyb : y.b % 2 = 0 ∨ y.b % 2 = 1 := by omega
  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb <;>
  rcases hya with hya | hya <;> rcases hyb with hyb | hyb
  · left; exact ⟨hxa, hxb⟩
  · left; exact ⟨hxa, hxb⟩
  · left; exact ⟨hxa, hxb⟩
  · left; exact ⟨hxa, hxb⟩
  · right; exact ⟨hya, hyb⟩
  · rw [hxa, hxb, hya, hyb] at h1; exact False.elim (by omega)
  · rw [hxa, hxb, hya, hyb] at h2; exact False.elim (by omega)
  · rw [hxa, hxb, hya, hyb] at h1; exact False.elim (by omega)
  · right; exact ⟨hya, hyb⟩
  · rw [hxa, hxb, hya, hyb] at h2; exact False.elim (by omega)
  · rw [hxa, hxb, hya, hyb] at h1; exact False.elim (by omega)
  · rw [hxa, hxb, hya, hyb] at h1 h2; exact False.elim (by omega)
  · right; exact ⟨hya, hyb⟩
  · rw [hxa, hxb, hya, hyb] at h1; exact False.elim (by omega)
  · rw [hxa, hxb, hya, hyb] at h1 h2; exact False.elim (by omega)
  · rw [hxa, hxb, hya, hyb] at h2; exact False.elim (by omega)

private theorem not_zphiEven_pow {num : ZPhi} (h : ¬ zphiEven num) : ∀ n : Nat, ¬ zphiEven (zphiPow num n)
  | 0 => by intro h0; have := h0.1; simp [zphiPow] at this
  | k + 1 => fun he => (zphiEven_mul_iff_or he).elim h (not_zphiEven_pow h k)

/-- Universal Mod-2 Unit Obstruction in `Z[phi]`:
    if `num : ZPhi` is NOT divisible by `2` in `Z[phi]`, then NO monic integer polynomial `P in Z[t]`
    of any degree `d >= 1` vanishes at `num / 2`! -/
theorem zphi_half_non_even_no_monic_root (num : ZPhi) (hodd : ¬ zphiEven num)
    (P : List Int) (d : Nat) (hmonic : IsMonic P d) :
    evalClearedZPhi P num 2 ≠ 0 := by
  -- Show evalClearedZPhiAux P k num 2 = even_part + num^(k + d) (since last coeff is 1 and all earlier terms have 2 | 2^len)!
  suffices ∀ (L : List Int) (k m : Nat), L.length = m + 1 → polyCoeff L m = 1 →
      ∃ E : ZPhi, zphiEven E ∧ evalClearedZPhiAux L k num 2 = E + zphiPow num (k + m) by
    rcases this P 0 d hmonic.1 hmonic.2 with ⟨E, hE, heq⟩
    intro h0
    unfold evalClearedZPhi at h0
    rw [heq, Nat.zero_add] at h0
    have hpow_even : zphiEven (zphiPow num d) := by
      have : zphiPow num d = -E := by
        have ha := congrArg ZPhi.a h0; have hb := congrArg ZPhi.b h0
        simp at ha hb; apply ZPhi.ext <;> simp <;> omega
      rw [this]
      exact ⟨by simp; have := hE.1; omega, by simp; have := hE.2; omega⟩
    exact not_zphiEven_pow hodd d hpow_even
  intro L
  induction L with
  | nil => intro k m hlen _; simp only [List.length_nil] at hlen; exact False.elim (Nat.noConfusion hlen)
  | cons c cs ih =>
    intro k m hlen hlc
    cases m with
    | zero =>
      have hcs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega
      subst hcs
      have hc1 : c = 1 := hlc
      subst hc1
      refine ⟨0, zphiEven_zero, ?_⟩
      simp only [evalClearedZPhiAux, List.length_nil, intPow, Int.mul_one, ZPhi.zero_add, ZPhi.add_zero,
                 show ZPhi.ofInt 1 = 1 from rfl, ZPhi.one_mul, Nat.add_zero]
    | succ m' =>
      have hlen' : cs.length = m' + 1 := by simp only [List.length_cons] at hlen; omega
      rcases ih (k + 1) m' hlen' hlc with ⟨E, hE, heq⟩
      have hterm_even : zphiEven (ZPhi.ofInt (c * intPow 2 cs.length) * zphiPow num k) := by
        apply zphiEven_mul_left
        apply zphiEven_ofInt_even
        have h2 := intPow_two_even (by omega : 1 ≤ cs.length)
        rw [Int.mul_emod, h2]; simp
      refine ⟨ZPhi.ofInt (c * intPow 2 cs.length) * zphiPow num k + E, zphiEven_add hterm_even hE, ?_⟩
      simp only [evalClearedZPhiAux]
      rw [heq, show k + 1 + m' = k + (m' + 1) by omega, ZPhi.add_assoc]

/-- Exact `V120` covering angle `pi`-defect: `y = 2*cos(2*theta_cov) = (3*phi - 2)/2`
    cannot satisfy `C_q(y) = s` for ANY `q >= 1` and ANY integer `s` (in particular `s = ±2`). -/
def v120CovDoubleNum : ZPhi := ⟨-2, 3⟩

theorem v120_covering_chebyshev_obstruction (q : Nat) (hq : 1 ≤ q) (s : Int) :
    evalClearedZPhi (polySub (chebC q) [s]) v120CovDoubleNum 2 ≠ 0 := by
  apply zphi_half_non_even_no_monic_root v120CovDoubleNum ?_ _ q (chebC_sub_const_monic q hq s)
  intro h; have := h.2; simp [v120CovDoubleNum] at this

/-- Exact `V600` packing angle `pi`-defect: `y = 2*cos(2*theta_pack(V600)) = (3*phi - 1)/2`
    cannot satisfy `C_q(y) = s` for ANY `q >= 1` and ANY integer `s`. -/
def v600PackDoubleNum : ZPhi := ⟨-1, 3⟩

theorem v600_packing_chebyshev_obstruction (q : Nat) (hq : 1 ≤ q) (s : Int) :
    evalClearedZPhi (polySub (chebC q) [s]) v600PackDoubleNum 2 ≠ 0 := by
  apply zphi_half_non_even_no_monic_root v600PackDoubleNum ?_ _ q (chebC_sub_const_monic q hq s)
  intro h; have := h.1; simp [v600PackDoubleNum] at this

/-! ## Direct Mod-151 Unit Obstruction in `Z[phi, sqrt(2)]` (`V720` Covering `pi`-Defect) -/

def s2Pow (x : ZPhiSqrt2) : Nat → ZPhiSqrt2
  | 0 => 1
  | n + 1 => x * s2Pow x n

def evalClearedS2Aux : List Int → Nat → ZPhiSqrt2 → Int → ZPhiSqrt2
  | [], _, _, _ => 0
  | c :: cs, k, num, den =>
    ZPhiSqrt2.ofInt (c * intPow den cs.length) * s2Pow num k +
    evalClearedS2Aux cs (k + 1) num den

def evalClearedS2 (P : List Int) (num : ZPhiSqrt2) (den : Int) : ZPhiSqrt2 :=
  evalClearedS2Aux P 0 num den

/-- Exact ring homomorphism `Z[phi, sqrt(2)] -> Z / 151 Z`:
    `phi |-> 28` (`28^2 ≡ 28 + 1 mod 151`) and `sqrt(2) |-> 105` (`105^2 ≡ 2 mod 151`). -/
def psi151Int (x : ZPhiSqrt2) : Int :=
  (x.u.a + 28 * x.u.b + (x.v.a + 28 * x.v.b) * 105) % 151

private theorem psi151_add (x y : ZPhiSqrt2) :
    psi151Int (x + y) = (psi151Int x + psi151Int y) % 151 := by
  simp only [psi151Int, ZPhiSqrt2.add_u, ZPhiSqrt2.add_v, ZPhi.add_a, ZPhi.add_b]
  rw [← Int.add_emod]
  congr 1; omega

private theorem psi151_mul (x y : ZPhiSqrt2) :
    psi151Int (x * y) = (psi151Int x * psi151Int y) % 151 := by
  simp only [psi151Int]
  rw [← Int.mul_emod]
  -- Show difference of raw expressions is divisible by 151 (using 28^2 - 28 - 1 = 5*151 and 105^2 - 2 = 73*151)!
  let A1 := x.u.a + 28 * x.u.b
  let B1 := x.v.a + 28 * x.v.b
  let A2 := y.u.a + 28 * y.u.b
  let B2 := y.v.a + 28 * y.v.b
  have hphi : ∀ p q : ZPhi, (p * q).a + 28 * (p * q).b =
      (p.a + 28 * p.b) * (q.a + 28 * q.b) - 151 * (5 * (p.b * q.b)) := by
    intro p q
    simp only [ZPhi.mul_a, ZPhi.mul_b, Int.add_mul, Int.mul_add]
    have e1 : p.a * (28 * q.b) = 28 * (p.a * q.b) := by ac_rfl
    have e2 : 28 * p.b * q.a = 28 * (p.b * q.a) := by ac_rfl
    have e3 : 28 * p.b * (28 * q.b) = 784 * (p.b * q.b) := by
      have : 28 * p.b * (28 * q.b) = (28 * 28) * (p.b * q.b) := by ac_rfl
      rw [this]; omega
    rw [e1, e2, e3]; omega
  have hraw : (x * y).u.a + 28 * (x * y).u.b + ((x * y).v.a + 28 * (x * y).v.b) * 105 =
      (A1 + B1 * 105) * (A2 + B2 * 105) -
      151 * (5 * (x.u.b * y.u.b) + 10 * (x.v.b * y.v.b) + 73 * (B1 * B2) +
             525 * (x.u.b * y.v.b + x.v.b * y.u.b)) := by
    simp only [ZPhiSqrt2.mul_u, ZPhiSqrt2.mul_v, ZPhi.add_a, ZPhi.add_b,
               ZPhi.mul_a, ZPhi.mul_b, ZPhi.ofInt_a, ZPhi.ofInt_b]
    have hu1 := hphi x.u y.u
    have hv1 := hphi x.v y.v
    have huv := hphi x.u y.v
    have hvu := hphi x.v y.u
    simp only [ZPhi.mul_a, ZPhi.mul_b] at hu1 hv1 huv hvu
    have hexp_gen : ∀ a1 b1 a2 b2 : Int, (a1 + b1 * 105) * (a2 + b2 * 105) =
        a1 * a2 + 11025 * (b1 * b2) + (a1 * b2 + b1 * a2) * 105 := by
      intro a1 b1 a2 b2
      simp only [Int.add_mul, Int.mul_add]
      have e1 : a1 * (b2 * 105) = a1 * b2 * 105 := by ac_rfl
      have e2 : b1 * 105 * a2 = b1 * a2 * 105 := by ac_rfl
      have e3 : b1 * 105 * (b2 * 105) = 11025 * (b1 * b2) := by
        have : b1 * 105 * (b2 * 105) = (105 * 105) * (b1 * b2) := by ac_rfl
        rw [this]; omega
      rw [e1, e2, e3]; omega
    have hexp := hexp_gen (x.u.a + 28 * x.u.b) (x.v.a + 28 * x.v.b) (y.u.a + 28 * y.u.b) (y.v.a + 28 * y.v.b)
    dsimp only [A1, B1, A2, B2]; omega
  rw [hraw]
  dsimp only [A1, B1, A2, B2]; omega

private theorem psi151_ofInt (n : Int) : psi151Int (ZPhiSqrt2.ofInt n) = n % 151 := by
  simp [psi151Int]

private theorem psi151_zero : psi151Int 0 = 0 := by decide

private theorem psi151_pow_22_ne_zero (x : ZPhiSqrt2) (hx : psi151Int x = 22) :
    ∀ n : Nat, psi151Int (s2Pow x n) ≠ 0 := by
  suffices ∀ n : Nat, (psi151Int (s2Pow x n) * intPow 103 n) % 151 = 1 by
    intro n h0
    have h1 := this n
    rw [h0, Int.zero_mul] at h1; omega
  intro n
  induction n with
  | zero => simp [s2Pow, intPow, psi151Int]
  | succ k ih =>
    simp only [s2Pow, intPow]
    rw [psi151_mul, hx]
    have h1 : (22 * psi151Int (s2Pow x k)) % 151 * (103 * intPow 103 k) % 151 =
        ((22 * 103) * (psi151Int (s2Pow x k) * intPow 103 k)) % 151 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      congr 1; ac_rfl
    rw [h1, Int.mul_emod, ih]
    decide

/-- Numerator `151 * y720 = -206 + 121*phi + (57 + 86*phi)*sqrt(2)` in `Z[phi, sqrt(2)]`,
    where `y720 = 2 * cos(2 * theta_cov(V720))`. -/
def v720CovDoubleNum : ZPhiSqrt2 := ⟨⟨-206, 121⟩, ⟨57, 86⟩⟩

theorem v720_psi151_witness : psi151Int v720CovDoubleNum = 22 := by decide

/-- Exact mod-151 monic-polynomial obstruction in `Z[phi, sqrt(2)]`:
    NO monic polynomial `P in Z[t]` of ANY degree `d >= 1` vanishes at `v720CovDoubleNum / 151`
    (the cleared double-angle cosine numerator for the `V720` chamber covering witness). -/
theorem v720_covering_no_monic_root (P : List Int) (d : Nat) (hmonic : IsMonic P d) :
    evalClearedS2 P v720CovDoubleNum 151 ≠ 0 := by
  suffices ∀ (L : List Int) (k m : Nat), L.length = m + 1 → polyCoeff L m = 1 →
      psi151Int (evalClearedS2Aux L k v720CovDoubleNum 151) = psi151Int (s2Pow v720CovDoubleNum (k + m)) by
    intro h0
    have h1 := this P 0 d hmonic.1 hmonic.2
    unfold evalClearedS2 at h0
    rw [h0, psi151_zero, Nat.zero_add] at h1
    exact psi151_pow_22_ne_zero v720CovDoubleNum v720_psi151_witness d h1.symm
  intro L
  induction L with
  | nil => intro k m hlen _; simp only [List.length_nil] at hlen; exact False.elim (Nat.noConfusion hlen)
  | cons c cs ih =>
    intro k m hlen hlc
    cases m with
    | zero =>
      have hcs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega
      subst hcs
      have hc1 : c = 1 := hlc
      subst hc1
      simp only [evalClearedS2Aux, List.length_nil, intPow, Int.mul_one, ZPhiSqrt2.add_zero,
                 show ZPhiSqrt2.ofInt 1 = 1 from rfl, ZPhiSqrt2.one_mul, Nat.add_zero]
    | succ m' =>
      have hlen' : cs.length = m' + 1 := by simp only [List.length_cons] at hlen; omega
      have hih := ih (k + 1) m' hlen' hlc
      simp only [evalClearedS2Aux]
      rw [psi151_add, psi151_mul, psi151_ofInt, hih]
      have hdiv : (c * intPow 151 cs.length) % 151 = 0 := by
        cases hcs : cs.length with
        | zero => omega
        | succ r =>
          simp only [intPow]
          have : c * (151 * intPow 151 r) = 151 * (c * intPow 151 r) := by ac_rfl
          rw [this]; omega
      rw [hdiv, Int.zero_mul, Int.zero_emod, Int.zero_add,
          show k + 1 + m' = k + (m' + 1) by omega]
      -- psi151Int x % 151 = psi151Int x
      simp only [psi151Int, Int.emod_emod]

theorem v720_covering_chebyshev_obstruction (q : Nat) (hq : 1 ≤ q) (s : Int) :
    evalClearedS2 (polySub (chebC q) [s]) v720CovDoubleNum 151 ≠ 0 :=
  v720_covering_no_monic_root _ q (chebC_sub_const_monic q hq s)

/-- Verification that `v720CovDoubleNum / 151` is annihilated by the primitive quartic
    `151*t^4 + 582*t^3 + 89*t^2 - 1822*t - 1759 = 0` (irreducibility is not claimed here). -/
theorem v720_cov_double_annihilating_quartic :
    evalClearedS2 [-1759, -1822, 89, 582, 151] v720CovDoubleNum 151 = 0 := by decide

end LatticeIsotropy
