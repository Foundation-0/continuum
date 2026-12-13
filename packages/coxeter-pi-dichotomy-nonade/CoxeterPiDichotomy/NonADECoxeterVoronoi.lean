-- SPDX-License-Identifier: MIT
/-
CoxeterPiDichotomy/NonADECoxeterVoronoi.lean
Pure-Init Lean 4.36.0 (permitted axioms: [propext, Quot.sound]; zero Classical.choice,
zero sorryAx, zero ofReduceBool/ofReduceNat, zero Mathlib).

Constructive, branch-free global Weyl-chamber Voronoi covering optimality proofs on `CReal`
for ALL non-ADE irreducible finite Coxeter root shells:
  1. `B_2 = C_2`: exact identity `(4 - 2 sqrt 2) M^2 - (x_1^2 + x_2^2) >= 0`
     (attained at `(1, sqrt 2 - 1)` giving `4 cos^2(theta_cov) = 2 + sqrt 2`, `theta_cov = pi/8`).
  2. `B_3 = C_3`: exact identity `6 M^2 - 4(x_1^2 + 2 x_2^2) >= 0`
     (attained at diagonal `(1, 1, 1)/sqrt 3` giving `4 cos^2(theta_cov) = 8/3`).
  3. `B_n = C_n` (`n >= 4`): exact identity `2 n M^2 - 4(x_1^2 + (n - 1) x_2^2) >= 0`,
     combined with `n = 3` for ALL `n >= 3` via `sumSqList` on arbitrary length-`n` chamber vectors,
     attained at diagonal `(1, ..., 1)/sqrt n` giving `4 cos^2(theta_cov) = 8/n`.
  4. `F_4` (`48` normalized roots on `S^3`): exact 6-term Positivstellensatz identity
     `8(3 - 2 sqrt 2) M^2 - (x_1^2 + x_2^2 + x_3^2 + x_4^2) >= 0` on the fundamental
     `F_4` Weyl chamber (`x_1 >= x_2 + x_3 + x_4`, `x_2 >= x_3 >= x_4 >= 0`), proving
     global optimality at `y = (1, sqrt 2 - 1, sqrt 2 - 1, 3 - 2 sqrt 2)` with
     `cos(theta_cov) = (2 + sqrt 2)/4` and `4 cos^2(theta_cov) = (3 + 2 sqrt 2)/2`.
  5. `H_3` (`30` normalized roots on `S^2` = icosidodecahedron): exact Schwarz-cone identity
     `(2 + phi) x_1^2 - phi^2(x_1^2 + x_2^2 + x_3^2) >= 0` on the fundamental `H_3` chamber
     spanned by `(1, 0, 0)`, `(phi^2, 1, 0)`, `(phi, 0, 1)`, proving global optimality at the
     pentagonal face center `P = (phi, 0, 1) / sqrt(2 + phi)` with
     `4 cos^2(theta_cov) = (8 + 4 phi)/5` and `4 cos^2(2 theta_cov) = 4/5`.
-/

import TrigCReal.SqrtCReal
import CoxeterPiDichotomy.NonADECoxeterGeo

namespace CoxeterPiDichotomy.NonADECoxeterVoronoi

open TrigCReal
open PiDichotomy.Chebyshev
open CoxeterPiDichotomy.NonADECoxeterGeo

/-! ### Part 0: Elementary Constructive `CReal` Nonnegativity & `RatQ` Helpers -/

theorem ratQ_ofInt_le {a b : Int} (h : a ≤ b) : RatQ.ofInt a ≤ RatQ.ofInt b := by
  change a * (1 : Int) ≤ b * (1 : Int)
  omega

theorem ratQ_ofInt_lt {a b : Int} (h : a < b) : RatQ.ofInt a < RatQ.ofInt b := by
  change a * (1 : Int) < b * (1 : Int)
  omega

theorem creal_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) ha (CReal.le_refl 0) hb
  rw [CReal.zero_mul] at h
  exact h

theorem creal_add_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a + b := by
  have h := creal_add_le_add ha hb
  rw [CReal.add_zero] at h
  exact h

theorem creal_sq_nonneg_of_nonneg {a : CReal} (ha : (0 : CReal) ≤ a) :
    (0 : CReal) ≤ a * a :=
  creal_mul_nonneg ha ha

theorem creal_ofRat_nonneg {q : RatQ} (hq : (0 : RatQ) ≤ q) :
    (0 : CReal) ≤ CReal.ofRat q :=
  CReal.ofRat_le_ofRat.mpr hq

theorem creal_nat_nonneg (n : Nat) : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt (n : Int)) := by
  apply CReal.ofRat_le_ofRat.mpr
  change RatQ.ofInt 0 ≤ RatQ.ofInt (n : Int)
  exact ratQ_ofInt_le (Int.natCast_nonneg n)

theorem creal_le_of_sub_nonneg {a b : CReal} (h : (0 : CReal) ≤ b - a) : a ≤ b :=
  creal_sub_nonneg_iff.mp h

theorem creal_sub_nonneg_of_le {a b : CReal} (h : a ≤ b) : (0 : CReal) ≤ b - a :=
  creal_sub_nonneg_iff.mpr h

theorem sqrt2CReal_ge_one : (1 : CReal) ≤ sqrt2CReal := by
  apply creal_le_of_sq_le_of_nonneg (creal_ofRat_nonneg (by decide)) sqrt2CReal_nonneg
  rw [sqrt2CReal_sq, ← CReal.ofRat_mul]
  change CReal.ofRat ((1 : RatQ) * 1) ≤ CReal.ofRat 2
  exact CReal.ofRat_le_ofRat.mpr (by decide : (1 : RatQ) * 1 ≤ 2)

theorem sqrt2CReal_le_three_halves : sqrt2CReal ≤ CReal.ofRat ((3 : RatQ) / 2) := by
  apply creal_le_of_sq_le_of_nonneg sqrt2CReal_nonneg (creal_ofRat_nonneg (by decide))
  rw [sqrt2CReal_sq]
  change CReal.ofRat 2 ≤ CReal.ofRat ((3 : RatQ) / 2) * CReal.ofRat ((3 : RatQ) / 2)
  rw [← CReal.ofRat_mul]
  exact CReal.ofRat_le_ofRat.mpr (by decide : (2 : RatQ) ≤ ((3 : RatQ) / 2) * ((3 : RatQ) / 2))

theorem sqrt2CReal_ge_four_thirds : CReal.ofRat ((4 : RatQ) / 3) ≤ sqrt2CReal := by
  apply creal_le_of_sq_le_of_nonneg (creal_ofRat_nonneg (by decide)) sqrt2CReal_nonneg
  rw [sqrt2CReal_sq]
  change CReal.ofRat ((4 : RatQ) / 3) * CReal.ofRat ((4 : RatQ) / 3) ≤ CReal.ofRat 2
  rw [← CReal.ofRat_mul]
  exact CReal.ofRat_le_ofRat.mpr (by decide : ((4 : RatQ) / 3) * ((4 : RatQ) / 3) ≤ 2)

theorem creal_two_sub_sqrt2_nonneg : (0 : CReal) ≤ (2 : CReal) - sqrt2CReal := by
  apply creal_sub_nonneg_of_le
  exact CReal.le_trans sqrt2CReal_le_three_halves (CReal.ofRat_le_ofRat.mpr (by decide))

theorem creal_sqrt2_sub_one_nonneg : (0 : CReal) ≤ sqrt2CReal - 1 :=
  creal_sub_nonneg_of_le sqrt2CReal_ge_one

theorem creal_three_sub_two_sqrt2_nonneg : (0 : CReal) ≤ (3 : CReal) - 2 * sqrt2CReal := by
  apply creal_sub_nonneg_of_le
  have h1 := creal_mul_le_mul_of_nonneg
    (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 2)) (CReal.le_refl (2 : CReal))
    sqrt2CReal_nonneg sqrt2CReal_le_three_halves
  have h2 : (2 : CReal) * CReal.ofRat ((3 : RatQ) / 2) = 3 := by
    change CReal.ofRat 2 * CReal.ofRat ((3 : RatQ) / 2) = CReal.ofRat 3
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  exact CReal.le_trans h1 (by rw [h2]; exact CReal.le_refl 3)

theorem creal_three_sqrt2_sub_four_nonneg : (0 : CReal) ≤ (3 : CReal) * sqrt2CReal - 4 := by
  apply creal_sub_nonneg_of_le
  have h1 := creal_mul_le_mul_of_nonneg
    (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 3)) (CReal.le_refl (3 : CReal))
    (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ (4 : RatQ) / 3)) sqrt2CReal_ge_four_thirds
  have h2 : (3 : CReal) * CReal.ofRat ((4 : RatQ) / 3) = 4 := by
    change CReal.ofRat 3 * CReal.ofRat ((4 : RatQ) / 3) = CReal.ofRat 4
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  exact CReal.le_trans (by rw [← h2]; exact CReal.le_refl _) h1

theorem creal_four_sub_sqrt2_nonneg : (0 : CReal) ≤ (4 : CReal) - sqrt2CReal := by
  apply creal_sub_nonneg_of_le
  exact CReal.le_trans sqrt2CReal_le_three_halves (CReal.ofRat_le_ofRat.mpr (by decide))

theorem creal_five_sub_sqrt2_nonneg : (0 : CReal) ≤ (5 : CReal) - sqrt2CReal := by
  apply creal_sub_nonneg_of_le
  exact CReal.le_trans sqrt2CReal_le_three_halves (CReal.ofRat_le_ofRat.mpr (by decide))

/-! ### Part 0b: Fast Pure-`Init` Verified Commutative-Ring Normalizer for `CReal` -/

def crealOfInt : Int → CReal
  | Int.ofNat n   => OfNat.ofNat n
  | Int.negSucc n => -(OfNat.ofNat (n + 1))

theorem crealOfInt_eq_ofRat (k : Int) : crealOfInt k = CReal.ofRat (RatQ.ofInt k) := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    simp only [crealOfInt]
    change -(CReal.ofRat (RatQ.ofInt ((n + 1 : Nat) : Int))) = CReal.ofRat (RatQ.ofInt (Int.negSucc n))
    rw [← CReal.ofRat_neg]
    apply congrArg CReal.ofRat
    rw [← RatQ.ofInt_neg]
    apply congrArg RatQ.ofInt
    omega

inductive CPoly where
  | const (k : Int)
  | var (i : Nat)
  | add (p q : CPoly)
  | sub (p q : CPoly)
  | neg (p : CPoly)
  | mul (p q : CPoly)

def CPoly.eval (env : Nat → CReal) : CPoly → CReal
  | .const k => crealOfInt k
  | .var i   => env i
  | .add p q => p.eval env + q.eval env
  | .sub p q => p.eval env - q.eval env
  | .neg p   => -(p.eval env)
  | .mul p q => p.eval env * q.eval env

private def insertVar (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs => if Nat.ble v x then v :: x :: xs else x :: insertVar v xs

private def mergeVars : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeVars xs ys)

private def evalMonom (env : Nat → CReal) : List Nat → CReal
  | [] => 1
  | x :: xs => env x * evalMonom env xs

private theorem evalMonom_insertVar (env : Nat → CReal) (v : Nat) (xs : List Nat) :
    evalMonom env (insertVar v xs) = env v * evalMonom env xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertVar]
    cases Nat.ble v x
    · simp only [Bool.false_eq_true, ↓reduceIte, evalMonom, ih, CReal.mul_left_comm]
    · simp only [↓reduceIte, evalMonom]

private theorem evalMonom_mergeVars (env : Nat → CReal) (xs ys : List Nat) :
    evalMonom env (mergeVars xs ys) = evalMonom env xs * evalMonom env ys := by
  induction xs with
  | nil => simp [mergeVars, evalMonom, CReal.one_mul]
  | cons x xs ih =>
    simp only [mergeVars, evalMonom, evalMonom_insertVar, ih, CReal.mul_assoc]

private def monomCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if Nat.blt x y then .lt
    else if Nat.beq x y then monomCmp xs ys
    else .gt

private theorem monomCmp_eq_imp {xs ys : List Nat} (h : monomCmp xs ys = .eq) : xs = ys := by
  match xs, ys with
  | [], [] => rfl
  | [], _ :: _ => simp [monomCmp] at h
  | _ :: _, [] => simp [monomCmp] at h
  | x :: xs, y :: ys =>
    simp only [monomCmp] at h
    cases hlt : Nat.blt x y
    · rw [hlt] at h
      cases heq : Nat.beq x y
      · rw [heq] at h; simp at h
      · rw [heq] at h; simp at h
        have hxy : x = y := Nat.eq_of_beq_eq_true heq
        rw [hxy, monomCmp_eq_imp h]
    · rw [hlt] at h; simp at h

private def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

private theorem isZeroInt_iff (c : Int) : isZeroInt c = true ↔ c = 0 := by
  match c with
  | Int.ofNat 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | Int.ofNat (_ + 1) => exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h (fun h' => Nat.noConfusion h')⟩
  | Int.negSucc _ => exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h⟩

private def evalNF (env : Nat → CReal) : List (List Nat × Int) → CReal
  | [] => 0
  | (m, c) :: rest => crealOfInt c * evalMonom env m + evalNF env rest

private def addTermNF (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => if isZeroInt c then [] else [(m, c)]
  | (m', c') :: rest =>
    match monomCmp m m' with
    | .lt => if isZeroInt c then (m', c') :: rest else (m, c) :: (m', c') :: rest
    | .eq =>
      let s := c + c'
      if isZeroInt s then rest else (m', s) :: rest
    | .gt => (m', c') :: addTermNF m c rest

private def addNF : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], ys => ys
  | (m, c) :: xs, ys => addNF xs (addTermNF m c ys)

private def negNF : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => (m, -c) :: negNF rest

private def mulTermNF (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => addTermNF (mergeVars m m') (c * c') (mulTermNF m c rest)

private def mulNF : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: xs, ys => addNF (mulTermNF m c ys) (mulNF xs ys)

private def CPoly.toNF : CPoly → List (List Nat × Int)
  | .const k => if isZeroInt k then [] else [([], k)]
  | .var i   => [([i], 1)]
  | .add p q => addNF p.toNF q.toNF
  | .sub p q => addNF p.toNF (negNF q.toNF)
  | .neg p   => negNF p.toNF
  | .mul p q => mulNF p.toNF q.toNF

private def stripSqrt2Monom : List Nat → Int → (List Nat × Int)
  | 0 :: 0 :: rest, c => stripSqrt2Monom rest (2 * c)
  | m, c => (m, c)

private def reduceSqrt2NF : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest =>
    let r := stripSqrt2Monom m c
    addTermNF r.1 r.2 (reduceSqrt2NF rest)

private def addPhiMonom : List Nat → Int → List (List Nat × Int) → List (List Nat × Int)
  | 0 :: 0 :: rest, c, acc => addPhiMonom (0 :: rest) c (addPhiMonom rest c acc)
  | m, c, acc => addTermNF m c acc

private def reducePhiNF : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => addPhiMonom m c (reducePhiNF rest)

private theorem crealOfInt_add (a b : Int) :
    crealOfInt (a + b) = crealOfInt a + crealOfInt b := by
  rw [crealOfInt_eq_ofRat, crealOfInt_eq_ofRat, crealOfInt_eq_ofRat, ← CReal.ofRat_add]
  exact congrArg CReal.ofRat (RatQ.ofInt_add a b)

private theorem crealOfInt_neg (a : Int) :
    crealOfInt (-a) = -(crealOfInt a) := by
  rw [crealOfInt_eq_ofRat, crealOfInt_eq_ofRat, ← CReal.ofRat_neg]
  exact congrArg CReal.ofRat (RatQ.ofInt_neg a)

private theorem crealOfInt_mul (a b : Int) :
    crealOfInt (a * b) = crealOfInt a * crealOfInt b := by
  rw [crealOfInt_eq_ofRat, crealOfInt_eq_ofRat, crealOfInt_eq_ofRat, ← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (RatQ.ofInt_mul a b)

private theorem evalNF_addTermNF (env : Nat → CReal) (m : List Nat) (c : Int)
    (l : List (List Nat × Int)) :
    evalNF env (addTermNF m c l) = crealOfInt c * evalMonom env m + evalNF env l := by
  induction l with
  | nil =>
    simp only [addTermNF, evalNF, CReal.add_zero]
    cases hc : isZeroInt c
    · simp only [Bool.false_eq_true, ↓reduceIte, evalNF, CReal.add_zero]
    · have h0 : c = 0 := (isZeroInt_iff c).mp hc
      subst h0
      simp only [↓reduceIte, evalNF, crealOfInt, CReal.zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    simp only [addTermNF]
    cases hcmp : monomCmp m m' with
    | lt =>
      cases hc : isZeroInt c
      · simp only [Bool.false_eq_true, ↓reduceIte, evalNF]
      · have h0 : c = 0 := (isZeroInt_iff c).mp hc
        subst h0
        simp only [↓reduceIte, crealOfInt, CReal.zero_mul, CReal.zero_add]
    | eq =>
      have hm : m = m' := monomCmp_eq_imp hcmp
      subst hm
      cases hs : isZeroInt (c + c')
      · simp only [Bool.false_eq_true, ↓reduceIte, evalNF]
        rw [crealOfInt_add, CReal.add_mul, CReal.add_assoc]
      · have h0 : c + c' = 0 := (isZeroInt_iff (c + c')).mp hs
        simp only [↓reduceIte, evalNF]
        rw [← CReal.add_assoc, ← CReal.add_mul, ← crealOfInt_add, h0]
        simp only [crealOfInt, CReal.zero_mul, CReal.zero_add]
    | gt =>
      simp only [evalNF, ih, CReal.add_left_comm]

private theorem evalNF_addNF (env : Nat → CReal) (xs ys : List (List Nat × Int)) :
    evalNF env (addNF xs ys) = evalNF env xs + evalNF env ys := by
  induction xs generalizing ys with
  | nil => simp [addNF, evalNF, CReal.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [addNF, evalNF, ih, evalNF_addTermNF, CReal.add_assoc, CReal.add_left_comm]

private theorem evalNF_negNF (env : Nat → CReal) (xs : List (List Nat × Int)) :
    evalNF env (negNF xs) = -(evalNF env xs) := by
  induction xs with
  | nil => simp [negNF, evalNF, CReal.neg_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [negNF, evalNF, ih, crealOfInt_neg, CReal.neg_mul, CReal.neg_add]

private theorem evalNF_mulTermNF (env : Nat → CReal) (m : List Nat) (c : Int)
    (ys : List (List Nat × Int)) :
    evalNF env (mulTermNF m c ys) = (crealOfInt c * evalMonom env m) * evalNF env ys := by
  induction ys with
  | nil => simp [mulTermNF, evalNF, CReal.mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    simp only [mulTermNF, evalNF_addTermNF, evalNF, ih, evalMonom_mergeVars, crealOfInt_mul,
      CReal.mul_add]
    congr 1
    calc (crealOfInt c * crealOfInt c') * (evalMonom env m * evalMonom env m')
        = crealOfInt c * (crealOfInt c' * (evalMonom env m * evalMonom env m')) := CReal.mul_assoc _ _ _
      _ = crealOfInt c * (evalMonom env m * (crealOfInt c' * evalMonom env m')) := by
          rw [CReal.mul_left_comm (crealOfInt c') (evalMonom env m)]
      _ = (crealOfInt c * evalMonom env m) * (crealOfInt c' * evalMonom env m') := (CReal.mul_assoc _ _ _).symm

private theorem evalNF_mulNF (env : Nat → CReal) (xs ys : List (List Nat × Int)) :
    evalNF env (mulNF xs ys) = evalNF env xs * evalNF env ys := by
  induction xs with
  | nil => simp [mulNF, evalNF, CReal.zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulNF, evalNF_addNF, evalNF_mulTermNF, evalNF, ih, CReal.add_mul]

private theorem CPoly.eval_toNF (env : Nat → CReal) (p : CPoly) :
    evalNF env p.toNF = p.eval env := by
  induction p with
  | const k =>
    simp only [CPoly.toNF, CPoly.eval]
    cases hk : isZeroInt k
    · simp only [Bool.false_eq_true, ↓reduceIte, evalNF, evalMonom, CReal.mul_one, CReal.add_zero]
    · have h0 : k = 0 := (isZeroInt_iff k).mp hk
      subst h0
      simp only [↓reduceIte, evalNF, crealOfInt]
  | var i =>
    simp only [CPoly.toNF, CPoly.eval, evalNF, evalMonom, crealOfInt, CReal.mul_one, CReal.add_zero, CReal.one_mul]
  | add p q ihp ihq => simp only [CPoly.toNF, CPoly.eval, evalNF_addNF, ihp, ihq]
  | sub p q ihp ihq =>
    simp only [CPoly.toNF, CPoly.eval, evalNF_addNF, evalNF_negNF, ihp, ihq, CReal.sub_eq_add_neg]
  | neg p ihp => simp only [CPoly.toNF, CPoly.eval, evalNF_negNF, ihp]
  | mul p q ihp ihq => simp only [CPoly.toNF, CPoly.eval, evalNF_mulNF, ihp, ihq]

private theorem eval_stripSqrt2Monom (env : Nat → CReal) (hs : env 0 = sqrt2CReal) :
    ∀ (m : List Nat) (c : Int),
      let r := stripSqrt2Monom m c
      crealOfInt r.2 * evalMonom env r.1 = crealOfInt c * evalMonom env m
  | 0 :: 0 :: rest, c => by
    have ih := eval_stripSqrt2Monom env hs rest (2 * c)
    simp only [stripSqrt2Monom]
    rw [ih, crealOfInt_mul]
    simp only [evalMonom, hs]
    calc crealOfInt 2 * crealOfInt c * evalMonom env rest
        = crealOfInt c * ((2 : CReal) * evalMonom env rest) := by
          rw [CReal.mul_comm (crealOfInt 2), CReal.mul_assoc]; rfl
      _ = crealOfInt c * ((sqrt2CReal * sqrt2CReal) * evalMonom env rest) := by rw [sqrt2CReal_sq]
      _ = crealOfInt c * (sqrt2CReal * (sqrt2CReal * evalMonom env rest)) := by rw [CReal.mul_assoc]
  | [], _ => rfl
  | [0], _ => rfl
  | 0 :: (k + 1) :: _, _ => rfl
  | (k + 1) :: _, _ => rfl

private theorem evalNF_reduceSqrt2NF (env : Nat → CReal) (hs : env 0 = sqrt2CReal)
    (l : List (List Nat × Int)) :
    evalNF env (reduceSqrt2NF l) = evalNF env l := by
  induction l with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [reduceSqrt2NF, evalNF_addTermNF, ih, evalNF]
    rw [eval_stripSqrt2Monom env hs m c]

private theorem eval_addPhiMonom (env : Nat → CReal) (hp : env 0 = phiCReal) :
    ∀ (m : List Nat) (c : Int) (acc : List (List Nat × Int)),
      evalNF env (addPhiMonom m c acc) = crealOfInt c * evalMonom env m + evalNF env acc
  | 0 :: 0 :: rest, c, acc => by
    simp only [addPhiMonom]
    rw [eval_addPhiMonom env hp (0 :: rest) c, eval_addPhiMonom env hp rest c]
    simp only [evalMonom, hp, ← CReal.add_assoc, ← CReal.mul_add]
    congr 1
    calc crealOfInt c * (phiCReal * evalMonom env rest + evalMonom env rest)
        = crealOfInt c * ((phiCReal + 1) * evalMonom env rest) := by
          rw [CReal.add_mul, CReal.one_mul]
      _ = crealOfInt c * ((phiCReal * phiCReal) * evalMonom env rest) := by rw [phiCReal_sq]
      _ = crealOfInt c * (phiCReal * (phiCReal * evalMonom env rest)) := by rw [CReal.mul_assoc]
  | [], c, acc => evalNF_addTermNF env [] c acc
  | [0], c, acc => evalNF_addTermNF env [0] c acc
  | 0 :: (k + 1) :: rest, c, acc => evalNF_addTermNF env (0 :: (k + 1) :: rest) c acc
  | (k + 1) :: rest, c, acc => evalNF_addTermNF env ((k + 1) :: rest) c acc

private theorem evalNF_reducePhiNF (env : Nat → CReal) (hp : env 0 = phiCReal)
    (l : List (List Nat × Int)) :
    evalNF env (reducePhiNF l) = evalNF env l := by
  induction l with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [reducePhiNF, eval_addPhiMonom env hp, ih, evalNF]

theorem cpoly_eq_of_toNF (env : Nat → CReal) (p q : CPoly) (h : p.toNF = q.toNF) :
    p.eval env = q.eval env := by
  rw [← p.eval_toNF env, ← q.eval_toNF env, h]

theorem cpoly_eq_sqrt2 (env : Nat → CReal) (hs : env 0 = sqrt2CReal) (p q : CPoly)
    (h : reduceSqrt2NF (CPoly.sub p q).toNF = []) :
    p.eval env = q.eval env := by
  have h0 : (CPoly.sub p q).eval env = 0 := by
    rw [← (CPoly.sub p q).eval_toNF env, ← evalNF_reduceSqrt2NF env hs, h]; rfl
  simp only [CPoly.eval] at h0
  calc p.eval env = (p.eval env - q.eval env) + q.eval env := (CReal.sub_add_cancel _ _).symm
    _ = 0 + q.eval env := by rw [h0]
    _ = q.eval env := CReal.zero_add _

theorem cpoly_eq_phi (env : Nat → CReal) (hp : env 0 = phiCReal) (p q : CPoly)
    (h : reducePhiNF (CPoly.sub p q).toNF = []) :
    p.eval env = q.eval env := by
  have h0 : (CPoly.sub p q).eval env = 0 := by
    rw [← (CPoly.sub p q).eval_toNF env, ← evalNF_reducePhiNF env hp, h]; rfl
  simp only [CPoly.eval] at h0
  calc p.eval env = (p.eval env - q.eval env) + q.eval env := (CReal.sub_add_cancel _ _).symm
    _ = 0 + q.eval env := by rw [h0]
    _ = q.eval env := CReal.zero_add _

/-! ### Part 0c: Closed Top-Level Polynomial Identity Certificates (Fast Kernel Reduction) -/

private def b2LhsP : CPoly :=
  let s := CPoly.var 0; let p1 := CPoly.var 1; let p2 := CPoly.var 2; let pM := CPoly.var 3
  CPoly.sub (CPoly.mul (CPoly.sub (.const 4) (CPoly.mul (.const 2) s)) (CPoly.mul pM pM))
    (CPoly.add (CPoly.mul p1 p1) (CPoly.mul p2 p2))

private def b2RhsP : CPoly :=
  let s := CPoly.var 0; let p1 := CPoly.var 1; let p2 := CPoly.var 2; let pM := CPoly.var 3
  let pa1 := CPoly.sub pM p1
  let pa2 := CPoly.sub (CPoly.mul s pM) (CPoly.add p1 p2)
  let pv := CPoly.sub p1 p2
  CPoly.add
    (CPoly.add (CPoly.mul (CPoly.mul (CPoly.sub (.const 2) s) pM) pa1)
               (CPoly.mul (CPoly.mul (CPoly.sub s (.const 1)) pM) pa2))
    (CPoly.add (CPoly.mul pa1 pv) (CPoly.mul pa2 p2))

private theorem b2_poly_cert : reduceSqrt2NF (CPoly.sub b2LhsP b2RhsP).toNF = [] := rfl

private def b3LhsP : CPoly :=
  let p1 := CPoly.var 1; let p2 := CPoly.var 2; let pM := CPoly.var 3
  CPoly.sub (CPoly.mul (.const 6) (CPoly.mul pM pM))
    (CPoly.mul (.const 4) (CPoly.add (CPoly.mul p1 p1) (CPoly.mul (.const 2) (CPoly.mul p2 p2))))

private def b3RhsP : CPoly :=
  let s := CPoly.var 0; let p1 := CPoly.var 1; let p2 := CPoly.var 2; let pM := CPoly.var 3
  let pu := CPoly.sub (CPoly.mul s pM) (CPoly.add p1 p2)
  let pv := CPoly.sub p1 p2
  let pw := CPoly.sub pM p1
  CPoly.add
    (CPoly.add (CPoly.mul (.const 3) (CPoly.mul pu pu))
               (CPoly.mul (.const 12) (CPoly.mul p2 pu)))
    (CPoly.mul pv (CPoly.add
      (CPoly.add (CPoly.mul (CPoly.sub (.const 4) s) p2)
                 (CPoly.mul (CPoly.sub (.const 5) s) pu))
      (CPoly.mul (CPoly.add (.const 2) s) pw)))

private theorem b3_poly_cert : reduceSqrt2NF (CPoly.sub b3LhsP b3RhsP).toNF = [] := rfl

private def bge4LhsP : CPoly :=
  let p1 := CPoly.var 1; let p2 := CPoly.var 2; let pM := CPoly.var 3; let pn := CPoly.var 4
  CPoly.sub
    (CPoly.mul (CPoly.mul (.const 2) pn) (CPoly.mul pM pM))
    (CPoly.mul (.const 4) (CPoly.add (CPoly.mul p1 p1)
      (CPoly.mul (CPoly.sub pn (.const 1)) (CPoly.mul p2 p2))))

private def bge4RhsP : CPoly :=
  let s := CPoly.var 0; let p1 := CPoly.var 1; let p2 := CPoly.var 2; let pM := CPoly.var 3; let pn := CPoly.var 4
  let pu := CPoly.sub (CPoly.mul s pM) (CPoly.add p1 p2)
  let pv := CPoly.sub p1 p2
  CPoly.add
    (CPoly.mul (CPoly.mul pn pu) (CPoly.add (CPoly.mul s pM) (CPoly.add p1 p2)))
    (CPoly.mul pv (CPoly.add
      (CPoly.mul (CPoly.sub pn (.const 4)) p1)
      (CPoly.mul (CPoly.sub (CPoly.mul (.const 3) pn) (.const 4)) p2)))

private theorem bge4_poly_cert : reduceSqrt2NF (CPoly.sub bge4LhsP bge4RhsP).toNF = [] := rfl

private def f4LhsP : CPoly :=
  let s := CPoly.var 0; let pc1 := CPoly.var 1; let pc2 := CPoly.var 2
  let pc3 := CPoly.var 3; let pc4 := CPoly.var 4; let pM := CPoly.var 5
  let px4 := pc4
  let px3 := CPoly.add pc3 pc4
  let px2 := CPoly.add pc2 px3
  let px1 := CPoly.add pc1 (CPoly.add (CPoly.add px2 px3) px4)
  CPoly.sub
    (CPoly.mul (CPoly.mul (.const 8) (CPoly.sub (.const 3) (CPoly.mul (.const 2) s)))
      (CPoly.mul pM pM))
    (CPoly.add (CPoly.add (CPoly.add (CPoly.mul px1 px1) (CPoly.mul px2 px2))
      (CPoly.mul px3 px3)) (CPoly.mul px4 px4))

private def f4RhsP : CPoly :=
  let s := CPoly.var 0; let pc1 := CPoly.var 1; let pc2 := CPoly.var 2
  let pc3 := CPoly.var 3; let pc4 := CPoly.var 4; let pM := CPoly.var 5
  let px4 := pc4
  let px3 := CPoly.add pc3 pc4
  let px2 := CPoly.add pc2 px3
  let px1 := CPoly.add pc1 (CPoly.add (CPoly.add px2 px3) px4)
  let pa1 := CPoly.sub pM px1
  let pa2 := CPoly.sub (CPoly.mul s pM) (CPoly.add px1 px2)
  let t1 := CPoly.mul (CPoly.mul (CPoly.sub (.const 3) (CPoly.mul (.const 2) s)) pM)
    (CPoly.add (CPoly.mul (.const 4) pa1) pc1)
  let t2 := CPoly.mul (CPoly.mul (CPoly.sub (CPoly.mul (.const 3) s) (.const 4)) pM)
    (CPoly.add (CPoly.mul (.const 2) pa2) pc2)
  let t3 := CPoly.mul pa1 (CPoly.add pc1 (CPoly.mul (.const 4) pc4))
  let t4 := CPoly.mul pa2 (CPoly.add pc2 (CPoly.mul (.const 2) pc3))
  let t5 := CPoly.mul pc1 pc4
  let t6 := CPoly.mul pc2 pc3
  CPoly.add (CPoly.add (CPoly.add t1 t2) (CPoly.add t3 t4)) (CPoly.add t5 t6)

private theorem f4_poly_cert : reduceSqrt2NF (CPoly.sub f4LhsP f4RhsP).toNF = [] := rfl

private def f4AttFactorLhsP : CPoly :=
  let s := CPoly.var 0; let pr := CPoly.var 1; let p16 := CPoly.var 2
  let e2 := CPoly.mul pr (CPoly.sub s (.const 1))
  let e4 := CPoly.mul pr (CPoly.sub (.const 3) (CPoly.mul (.const 2) s))
  CPoly.mul p16 (CPoly.add (CPoly.add (CPoly.add (CPoly.mul pr pr)
    (CPoly.mul e2 e2)) (CPoly.mul e2 e2)) (CPoly.mul e4 e4))

private def f4AttFactorRhsP : CPoly :=
  let s := CPoly.var 0; let pr := CPoly.var 1; let p16 := CPoly.var 2
  CPoly.mul (CPoly.mul p16 (CPoly.mul pr pr)) (CPoly.sub (.const 24) (CPoly.mul (.const 16) s))

private theorem f4_att_factor_cert : reduceSqrt2NF (CPoly.sub f4AttFactorLhsP f4AttFactorRhsP).toNF = [] := rfl

private def f4AttProdLhsP : CPoly :=
  let s := CPoly.var 0
  CPoly.mul (CPoly.mul (CPoly.add (.const 2) s) (CPoly.add (.const 2) s))
    (CPoly.sub (.const 24) (CPoly.mul (.const 16) s))

private theorem f4_att_prod_cert : reduceSqrt2NF (CPoly.sub f4AttProdLhsP (.const 16)).toNF = [] := rfl

private def f4AttSqLhsP : CPoly :=
  let s := CPoly.var 0
  CPoly.mul (CPoly.add (.const 2) s) (CPoly.add (.const 2) s)

private def f4AttSqRhsP : CPoly :=
  let s := CPoly.var 0
  CPoly.mul (.const 2) (CPoly.add (.const 3) (CPoly.mul (.const 2) s))

private theorem f4_att_sq_cert : reduceSqrt2NF (CPoly.sub f4AttSqLhsP f4AttSqRhsP).toNF = [] := rfl

private def h3LhsP : CPoly :=
  let p := CPoly.var 0; let p0 := CPoly.var 1; let p1 := CPoly.var 2; let p2 := CPoly.var 3
  let px1 := CPoly.add (CPoly.add p0 (CPoly.mul (CPoly.mul p p) p1)) (CPoly.mul p p2)
  CPoly.sub
    (CPoly.mul (CPoly.add (.const 2) p) (CPoly.mul px1 px1))
    (CPoly.mul (CPoly.mul p p)
      (CPoly.add (CPoly.add (CPoly.mul px1 px1) (CPoly.mul p1 p1)) (CPoly.mul p2 p2)))

private def h3RhsP : CPoly :=
  let p := CPoly.var 0; let p0 := CPoly.var 1; let p1 := CPoly.var 2; let p2 := CPoly.var 3
  CPoly.add
    (CPoly.add (CPoly.mul p0 p0)
               (CPoly.mul (CPoly.add (CPoly.mul (.const 2) p) (.const 1)) (CPoly.mul p1 p1)))
    (CPoly.add
      (CPoly.add (CPoly.mul (CPoly.mul (.const 2) (CPoly.mul p p)) (CPoly.mul p0 p1))
                 (CPoly.mul (CPoly.mul (.const 2) p) (CPoly.mul p0 p2)))
      (CPoly.mul (CPoly.mul (.const 2) (CPoly.mul (CPoly.mul p p) p)) (CPoly.mul p1 p2)))

private theorem h3_poly_cert : reducePhiNF (CPoly.sub h3LhsP h3RhsP).toNF = [] := rfl

private def h3Pent1LhsP : CPoly :=
  let p := CPoly.var 0
  CPoly.mul (.const 5) (CPoly.mul (.const 4) (CPoly.mul p p))

private def h3Pent1RhsP : CPoly :=
  let p := CPoly.var 0
  CPoly.mul (CPoly.add (.const 2) p) (CPoly.add (.const 8) (CPoly.mul (.const 4) p))

private theorem h3_pent1_cert : reducePhiNF (CPoly.sub h3Pent1LhsP h3Pent1RhsP).toNF = [] := rfl

private def h3Pent2LhsP : CPoly :=
  let p := CPoly.var 0
  CPoly.mul (CPoly.sub (CPoly.add (.const 8) (CPoly.mul (.const 4) p)) (.const 10))
    (CPoly.sub (CPoly.add (.const 8) (CPoly.mul (.const 4) p)) (.const 10))

private theorem h3_pent2_cert : reducePhiNF (CPoly.sub h3Pent2LhsP (.const 20)).toNF = [] := rfl

/-! ### Part 1: `B_n = C_n` (`n >= 2`) Constructive Global Weyl-Chamber Voronoi Optimality -/

theorem B_2_voronoi_chamber_optimal_creal {x1 x2 M : CReal}
    (hx2 : (0 : CReal) ≤ x2) (h12 : x2 ≤ x1)
    (hM1 : x1 ≤ M) (hM2 : x1 + x2 ≤ sqrt2CReal * M) :
    x1 * x1 + x2 * x2 ≤ ((4 : CReal) - 2 * sqrt2CReal) * (M * M) := by
  have hM : (0 : CReal) ≤ M := CReal.le_trans (CReal.le_trans hx2 h12) hM1
  have ha1 : (0 : CReal) ≤ M - x1 := creal_sub_nonneg_of_le hM1
  have ha2 : (0 : CReal) ≤ sqrt2CReal * M - (x1 + x2) := creal_sub_nonneg_of_le hM2
  have hv : (0 : CReal) ≤ x1 - x2 := creal_sub_nonneg_of_le h12
  let env : Nat → CReal
    | 0 => sqrt2CReal | 1 => x1 | 2 => x2 | 3 => M | _ => 0
  have hid := cpoly_eq_sqrt2 env rfl b2LhsP b2RhsP b2_poly_cert
  simp only [b2LhsP, b2RhsP, CPoly.eval, crealOfInt, env] at hid
  apply creal_le_of_sub_nonneg
  rw [hid]
  exact creal_add_nonneg
    (creal_add_nonneg
      (creal_mul_nonneg (creal_mul_nonneg creal_two_sub_sqrt2_nonneg hM) ha1)
      (creal_mul_nonneg (creal_mul_nonneg creal_sqrt2_sub_one_nonneg hM) ha2))
    (creal_add_nonneg (creal_mul_nonneg ha1 hv) (creal_mul_nonneg ha2 hx2))

theorem B_3_voronoi_chamber_core_creal {x1 x2 M : CReal}
    (hx2 : (0 : CReal) ≤ x2) (h12 : x2 ≤ x1)
    (hM1 : x1 ≤ M) (hM2 : x1 + x2 ≤ sqrt2CReal * M) :
    (4 : CReal) * (x1 * x1 + 2 * (x2 * x2)) ≤ (6 : CReal) * (M * M) := by
  have hu : (0 : CReal) ≤ sqrt2CReal * M - (x1 + x2) := creal_sub_nonneg_of_le hM2
  have hv : (0 : CReal) ≤ x1 - x2 := creal_sub_nonneg_of_le h12
  have hw : (0 : CReal) ≤ M - x1 := creal_sub_nonneg_of_le hM1
  let env : Nat → CReal
    | 0 => sqrt2CReal | 1 => x1 | 2 => x2 | 3 => M | _ => 0
  have hid := cpoly_eq_sqrt2 env rfl b3LhsP b3RhsP b3_poly_cert
  simp only [b3LhsP, b3RhsP, CPoly.eval, crealOfInt, env] at hid
  apply creal_le_of_sub_nonneg
  rw [hid]
  exact creal_add_nonneg
    (creal_add_nonneg
      (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) (creal_sq_nonneg_of_nonneg hu))
      (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) (creal_mul_nonneg hx2 hu)))
    (creal_mul_nonneg hv
      (creal_add_nonneg
        (creal_add_nonneg
          (creal_mul_nonneg creal_four_sub_sqrt2_nonneg hx2)
          (creal_mul_nonneg creal_five_sub_sqrt2_nonneg hu))
        (creal_mul_nonneg (creal_add_nonneg (creal_ofRat_nonneg (by decide)) sqrt2CReal_nonneg) hw)))

theorem B_ge4_voronoi_chamber_core_creal (n : Nat) (hn : n ≥ 4) {x1 x2 M : CReal}
    (hx2 : (0 : CReal) ≤ x2) (h12 : x2 ≤ x1) (hM2 : x1 + x2 ≤ sqrt2CReal * M) :
    (4 : CReal) * (x1 * x1 + CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) * (x2 * x2)) ≤
      (2 : CReal) * CReal.ofRat (RatQ.ofInt (n : Int)) * (M * M) := by
  have hx1 : (0 : CReal) ≤ x1 := CReal.le_trans hx2 h12
  have hu : (0 : CReal) ≤ sqrt2CReal * M - (x1 + x2) := creal_sub_nonneg_of_le hM2
  have hv : (0 : CReal) ≤ x1 - x2 := creal_sub_nonneg_of_le h12
  have hsum : (0 : CReal) ≤ sqrt2CReal * M + (x1 + x2) :=
    creal_add_nonneg (CReal.le_trans (creal_add_nonneg hx1 hx2) hM2) (creal_add_nonneg hx1 hx2)
  let cn := CReal.ofRat (RatQ.ofInt (n : Int))
  have hcn_nonneg : (0 : CReal) ≤ cn := creal_nat_nonneg n
  have hn4_nonneg : (0 : CReal) ≤ cn - 4 := by
    have hq : RatQ.ofInt ((n : Int) - 4) = RatQ.ofInt (n : Int) - 4 := by
      rw [RatQ.ofInt_sub]; rfl
    have heq : cn - 4 = CReal.ofRat (RatQ.ofInt ((n : Int) - 4)) := by
      change CReal.ofRat (RatQ.ofInt (n : Int)) - CReal.ofRat 4 = _
      rw [← CReal.ofRat_sub, ← hq]
    rw [heq]
    apply CReal.ofRat_le_ofRat.mpr
    change RatQ.ofInt 0 ≤ RatQ.ofInt ((n : Int) - 4)
    exact ratQ_ofInt_le (by omega)
  have h3n4_nonneg : (0 : CReal) ≤ 3 * cn - 4 := by
    have heq : (3 : CReal) * cn - 4 = CReal.ofRat (RatQ.ofInt (3 * (n : Int) - 4)) := by
      change CReal.ofRat 3 * CReal.ofRat (RatQ.ofInt (n : Int)) - CReal.ofRat 4 = _
      rw [← CReal.ofRat_mul, ← CReal.ofRat_sub]
      apply congrArg CReal.ofRat
      change RatQ.ofInt 3 * RatQ.ofInt (n : Int) - RatQ.ofInt 4 = RatQ.ofInt (3 * (n : Int) - 4)
      rw [← RatQ.ofInt_mul, ← RatQ.ofInt_sub]
    rw [heq]
    apply CReal.ofRat_le_ofRat.mpr
    change RatQ.ofInt 0 ≤ RatQ.ofInt (3 * (n : Int) - 4)
    exact ratQ_ofInt_le (by omega)
  have hnm1 : CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) = cn - 1 := by
    change CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) = CReal.ofRat (RatQ.ofInt (n : Int)) - CReal.ofRat 1
    rw [← CReal.ofRat_sub]
    exact congrArg CReal.ofRat (RatQ.ofInt_sub (n : Int) 1)
  let env : Nat → CReal
    | 0 => sqrt2CReal | 1 => x1 | 2 => x2 | 3 => M | 4 => cn | _ => 0
  have hid := cpoly_eq_sqrt2 env rfl bge4LhsP bge4RhsP bge4_poly_cert
  simp only [bge4LhsP, bge4RhsP, CPoly.eval, crealOfInt, env] at hid
  rw [hnm1]
  apply creal_le_of_sub_nonneg
  rw [hid]
  exact creal_add_nonneg
    (creal_mul_nonneg (creal_mul_nonneg hcn_nonneg hu) hsum)
    (creal_mul_nonneg hv
      (creal_add_nonneg (creal_mul_nonneg hn4_nonneg hx1) (creal_mul_nonneg h3n4_nonneg hx2)))

def sumSqList : List CReal → CReal
  | [] => 0
  | x :: xs => x * x + sumSqList xs

theorem sumSqList_le_len_mul_sq (bound : CReal) (hb : (0 : CReal) ≤ bound) :
    ∀ xs : List CReal, (∀ y ∈ xs, (0 : CReal) ≤ y ∧ y ≤ bound) →
      sumSqList xs ≤ CReal.ofRat (RatQ.ofInt (xs.length : Int)) * (bound * bound)
  | [], _ => by
    simp only [sumSqList, List.length_nil]
    change (0 : CReal) ≤ (0 : CReal) * (bound * bound)
    rw [CReal.zero_mul]; exact CReal.le_refl 0
  | x :: xs, hall => by
    have hx := hall x (List.Mem.head _)
    have hxs := sumSqList_le_len_mul_sq bound hb xs (fun y hy => hall y (List.Mem.tail _ hy))
    have hxsq : x * x ≤ bound * bound := creal_mul_le_mul_of_nonneg hx.1 hx.2 hx.1 hx.2
    have hstep := creal_add_le_add hxsq hxs
    simp only [sumSqList, List.length_cons]
    have hcast : CReal.ofRat (RatQ.ofInt (((xs.length + 1 : Nat) : Int))) =
        1 + CReal.ofRat (RatQ.ofInt (xs.length : Int)) := by
      have hi : ((xs.length + 1 : Nat) : Int) = 1 + (xs.length : Int) := by omega
      rw [hi, ← crealOfInt_eq_ofRat, crealOfInt_add, crealOfInt_eq_ofRat]
      rfl
    rw [hcast, CReal.add_mul, CReal.one_mul]
    exact hstep

theorem B_n_voronoi_chamber_optimal_creal (n : Nat) (hn : n ≥ 3)
    (x1 x2 M : CReal) (rest : List CReal)
    (hlen : rest.length + 2 = n)
    (hx2 : (0 : CReal) ≤ x2) (h12 : x2 ≤ x1)
    (hrest : ∀ y ∈ rest, (0 : CReal) ≤ y ∧ y ≤ x2)
    (hunit : sumSqList (x1 :: x2 :: rest) = 1)
    (hM1 : x1 ≤ M) (hM2 : x1 + x2 ≤ sqrt2CReal * M) :
    (8 : CReal) ≤ CReal.ofRat (RatQ.ofInt (n : Int)) * ((4 : CReal) * (M * M)) := by
  have htail := sumSqList_le_len_mul_sq x2 hx2 rest hrest
  have hsum_le : (1 : CReal) ≤ x1 * x1 + CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) * (x2 * x2) := by
    rw [← hunit]
    simp only [sumSqList]
    have h1 := creal_add_le_add (CReal.le_refl (x1 * x1)) (creal_add_le_add (CReal.le_refl (x2 * x2)) htail)
    have hcoef : (x2 * x2) + CReal.ofRat (RatQ.ofInt (rest.length : Int)) * (x2 * x2) =
        CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) * (x2 * x2) := by
      have hi : (1 : Int) + (rest.length : Int) = (n : Int) - 1 := by omega
      have hc : CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) = 1 + CReal.ofRat (RatQ.ofInt (rest.length : Int)) := by
        rw [← hi, ← crealOfInt_eq_ofRat, crealOfInt_add, crealOfInt_eq_ofRat]; rfl
      rw [hc, CReal.add_mul, CReal.one_mul]
    rw [hcoef] at h1
    exact h1
  have h4le : (4 : CReal) ≤ (4 : CReal) * (x1 * x1 + CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) * (x2 * x2)) := by
    have h := creal_mul_le_mul_of_nonneg
      (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 4)) (CReal.le_refl (4 : CReal))
      (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 1)) hsum_le
    have h41 : (4 : CReal) = CReal.ofRat 4 * CReal.ofRat 1 := by
      change CReal.ofRat 4 = CReal.ofRat 4 * CReal.ofRat 1
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    exact CReal.le_trans (by rw [← h41]; exact CReal.le_refl 4) h
  have hcore : (4 : CReal) * (x1 * x1 + CReal.ofRat (RatQ.ofInt ((n : Int) - 1)) * (x2 * x2)) ≤
      (2 : CReal) * CReal.ofRat (RatQ.ofInt (n : Int)) * (M * M) := by
    by_cases h3 : n = 3
    · subst h3
      have hsub : CReal.ofRat (RatQ.ofInt (((3 : Nat) : Int) - 1)) = 2 :=
        congrArg CReal.ofRat (by decide)
      have h23 : (2 : CReal) * CReal.ofRat (RatQ.ofInt ((3 : Nat) : Int)) = 6 := by
        change CReal.ofRat 2 * CReal.ofRat 3 = CReal.ofRat 6
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [hsub, h23]
      exact B_3_voronoi_chamber_core_creal hx2 h12 hM1 hM2
    · exact B_ge4_voronoi_chamber_core_creal n (by omega) hx2 h12 hM2
  have h4_le_2n : (4 : CReal) ≤ (2 : CReal) * CReal.ofRat (RatQ.ofInt (n : Int)) * (M * M) :=
    CReal.le_trans h4le hcore
  have h8_le := creal_mul_le_mul_of_nonneg
    (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 2)) (CReal.le_refl (2 : CReal))
    (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 4)) h4_le_2n
  have hL : (2 : CReal) * 4 = 8 := by
    change CReal.ofRat 2 * CReal.ofRat 4 = CReal.ofRat 8
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have hR : (2 : CReal) * ((2 : CReal) * CReal.ofRat (RatQ.ofInt (n : Int)) * (M * M)) =
      CReal.ofRat (RatQ.ofInt (n : Int)) * ((4 : CReal) * (M * M)) := by
    let env : Nat → CReal | 0 => CReal.ofRat (RatQ.ofInt (n : Int)) | 1 => M | _ => 0
    have heq := cpoly_eq_of_toNF env
      (CPoly.mul (.const 2) (CPoly.mul (CPoly.mul (.const 2) (.var 0)) (CPoly.mul (.var 1) (.var 1))))
      (CPoly.mul (.var 0) (CPoly.mul (.const 4) (CPoly.mul (.var 1) (.var 1)))) rfl
    simp only [CPoly.eval, crealOfInt, env] at heq
    exact heq
  exact CReal.le_trans (by rw [← hL]; exact CReal.le_refl _) (CReal.le_trans h8_le (by rw [hR]; exact CReal.le_refl _))

theorem B_n_diagonal_attained_creal (n : Nat) (hn : n ≥ 3) :
    ∃ x M : CReal,
      (0 : CReal) ≤ x ∧ (0 : CReal) ≤ M ∧
      CReal.ofRat (RatQ.ofInt (n : Int)) * (x * x) = 1 ∧
      x ≤ M ∧
      x + x = sqrt2CReal * M ∧
      CReal.ofRat (RatQ.ofInt (n : Int)) * ((4 : CReal) * (M * M)) = 8 := by
  have hn_pos : (0 : RatQ) < RatQ.ofInt (n : Int) := by
    change RatQ.ofInt 0 < RatQ.ofInt (n : Int)
    exact ratQ_ofInt_lt (by omega)
  have hn_ne : RatQ.ofInt (n : Int) ≠ 0 := RatQ.ofInt_ne_zero (by omega)
  have hr1 : (0 : RatQ) ≤ (1 : RatQ) / RatQ.ofInt (n : Int) :=
    RatQ.div_nonneg (by decide) hn_pos
  have hr2 : (0 : RatQ) ≤ (2 : RatQ) / RatQ.ofInt (n : Int) :=
    RatQ.div_nonneg (by decide) hn_pos
  refine ⟨sqrtCReal ((1 : RatQ) / RatQ.ofInt (n : Int)) hr1,
          sqrtCReal ((2 : RatQ) / RatQ.ofInt (n : Int)) hr2,
          sqrtCReal_nonneg _ hr1, sqrtCReal_nonneg _ hr2, ?_, ?_, ?_, ?_⟩
  · rw [sqrtCReal_sq, ← CReal.ofRat_mul]
    apply congrArg CReal.ofRat
    rw [RatQ.mul_comm, RatQ.div_mul_cancel _ hn_ne]; rfl
  · apply sqrtCReal_mono hr1 hr2
    exact RatQ.div_le_div_of_nonneg_right (by decide : (1 : RatQ) ≤ 2) hn_pos
  · apply creal_eq_of_sq_eq_of_nonneg
      (creal_add_nonneg (sqrtCReal_nonneg _ hr1) (sqrtCReal_nonneg _ hr1))
      (creal_mul_nonneg sqrt2CReal_nonneg (sqrtCReal_nonneg _ hr2))
    have hL : (sqrtCReal ((1 : RatQ) / RatQ.ofInt (n : Int)) hr1 +
               sqrtCReal ((1 : RatQ) / RatQ.ofInt (n : Int)) hr1) *
              (sqrtCReal ((1 : RatQ) / RatQ.ofInt (n : Int)) hr1 +
               sqrtCReal ((1 : RatQ) / RatQ.ofInt (n : Int)) hr1) =
              (4 : CReal) * (sqrtCReal ((1 : RatQ) / RatQ.ofInt (n : Int)) hr1 *
                             sqrtCReal ((1 : RatQ) / RatQ.ofInt (n : Int)) hr1) := by
      let env : Nat → CReal | 0 => sqrtCReal _ hr1 | _ => 0
      have heq := cpoly_eq_of_toNF env
        (CPoly.mul (CPoly.add (.var 0) (.var 0)) (CPoly.add (.var 0) (.var 0)))
        (CPoly.mul (.const 4) (CPoly.mul (.var 0) (.var 0))) rfl
      simp only [CPoly.eval, crealOfInt, env] at heq
      exact heq
    have hR : (sqrt2CReal * sqrtCReal ((2 : RatQ) / RatQ.ofInt (n : Int)) hr2) *
              (sqrt2CReal * sqrtCReal ((2 : RatQ) / RatQ.ofInt (n : Int)) hr2) =
              (sqrt2CReal * sqrt2CReal) *
              (sqrtCReal ((2 : RatQ) / RatQ.ofInt (n : Int)) hr2 *
               sqrtCReal ((2 : RatQ) / RatQ.ofInt (n : Int)) hr2) := by
      let env : Nat → CReal | 0 => sqrt2CReal | 1 => sqrtCReal _ hr2 | _ => 0
      have heq := cpoly_eq_of_toNF env
        (CPoly.mul (CPoly.mul (.var 0) (.var 1)) (CPoly.mul (.var 0) (.var 1)))
        (CPoly.mul (CPoly.mul (.var 0) (.var 0)) (CPoly.mul (.var 1) (.var 1))) rfl
      simp only [CPoly.eval, env] at heq
      exact heq
    rw [hL, hR, sqrt2CReal_sq, sqrtCReal_sq, sqrtCReal_sq]
    change CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / RatQ.ofInt (n : Int)) =
           CReal.ofRat 2 * CReal.ofRat ((2 : RatQ) / RatQ.ofInt (n : Int))
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    apply congrArg CReal.ofRat
    rw [← RatQ.mul_div_assoc, ← RatQ.mul_div_assoc]
    congr 1
  · rw [sqrtCReal_sq]
    change CReal.ofRat (RatQ.ofInt (n : Int)) *
      (CReal.ofRat 4 * CReal.ofRat ((2 : RatQ) / RatQ.ofInt (n : Int))) = CReal.ofRat 8
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    apply congrArg CReal.ofRat
    rw [← RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofInt (n : Int)), RatQ.div_mul_cancel _ hn_ne]
    decide

/-! ### Part 2: `F_4` (`48` Normalized Roots on `S^3`) Constructive Global Voronoi Optimality -/

theorem F4_voronoi_chamber_optimal_creal {x1 x2 x3 x4 M : CReal}
    (hx4 : (0 : CReal) ≤ x4) (h34 : x4 ≤ x3) (h23 : x3 ≤ x2)
    (hch : x2 + x3 + x4 ≤ x1)
    (hM1 : x1 ≤ M) (hM2 : x1 + x2 ≤ sqrt2CReal * M) :
    x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 ≤
      (8 : CReal) * ((3 : CReal) - 2 * sqrt2CReal) * (M * M) := by
  have hc4 : (0 : CReal) ≤ x4 := hx4
  have hc3 : (0 : CReal) ≤ x3 - x4 := creal_sub_nonneg_of_le h34
  have hc2 : (0 : CReal) ≤ x2 - x3 := creal_sub_nonneg_of_le h23
  have hc1 : (0 : CReal) ≤ x1 - (x2 + x3 + x4) := creal_sub_nonneg_of_le hch
  have hx3 : (0 : CReal) ≤ x3 := CReal.le_trans hx4 h34
  have hx2 : (0 : CReal) ≤ x2 := CReal.le_trans hx3 h23
  have hx1 : (0 : CReal) ≤ x1 := CReal.le_trans (creal_add_nonneg (creal_add_nonneg hx2 hx3) hx4) hch
  have hM : (0 : CReal) ≤ M := CReal.le_trans hx1 hM1
  have ha1 : (0 : CReal) ≤ M - x1 := creal_sub_nonneg_of_le hM1
  have ha2 : (0 : CReal) ≤ sqrt2CReal * M - (x1 + x2) := creal_sub_nonneg_of_le hM2
  let c1 := x1 - (x2 + x3 + x4)
  let c2 := x2 - x3
  let c3 := x3 - x4
  let c4 := x4
  have hx3_eq : x3 = c3 + c4 := (CReal.sub_add_cancel x3 x4).symm
  have hx2_eq : x2 = c2 + (c3 + c4) := by
    calc x2 = c2 + x3 := (CReal.sub_add_cancel x2 x3).symm
      _ = c2 + (c3 + c4) := by rw [hx3_eq]
  have hx1_eq : x1 = c1 + (c2 + (c3 + c4) + (c3 + c4) + c4) := by
    calc x1 = c1 + (x2 + x3 + x4) := (CReal.sub_add_cancel x1 (x2 + x3 + x4)).symm
      _ = c1 + (c2 + (c3 + c4) + (c3 + c4) + c4) := by rw [hx2_eq, hx3_eq]
  let env : Nat → CReal
    | 0 => sqrt2CReal | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => M | _ => 0
  have hid := cpoly_eq_sqrt2 env rfl f4LhsP f4RhsP f4_poly_cert
  simp only [f4LhsP, f4RhsP, CPoly.eval, crealOfInt, env] at hid
  rw [← hx1_eq, ← hx2_eq, ← hx3_eq] at hid
  apply creal_le_of_sub_nonneg
  rw [hid]
  exact creal_add_nonneg
    (creal_add_nonneg
      (creal_add_nonneg
        (creal_mul_nonneg (creal_mul_nonneg creal_three_sub_two_sqrt2_nonneg hM)
          (creal_add_nonneg (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) ha1) hc1))
        (creal_mul_nonneg (creal_mul_nonneg creal_three_sqrt2_sub_four_nonneg hM)
          (creal_add_nonneg (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) ha2) hc2)))
      (creal_add_nonneg
        (creal_mul_nonneg ha1 (creal_add_nonneg hc1 (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) hc4)))
        (creal_mul_nonneg ha2 (creal_add_nonneg hc2 (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) hc3)))))
    (creal_add_nonneg (creal_mul_nonneg hc1 hc4) (creal_mul_nonneg hc2 hc3))

theorem F4_deep_hole_attained_creal :
    let r : CReal := CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal)
    let x1 : CReal := r
    let x2 : CReal := r * (sqrt2CReal - 1)
    let x3 : CReal := r * (sqrt2CReal - 1)
    let x4 : CReal := r * ((3 : CReal) - 2 * sqrt2CReal)
    (0 : CReal) ≤ x4 ∧ x4 ≤ x3 ∧ x3 ≤ x2 ∧ x2 + x3 + x4 = x1 ∧
    x1 + x2 = sqrt2CReal * r ∧
    x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = 1 ∧
    (4 : CReal) * (r * r) = CReal.ofRat ((1 : RatQ) / 2) * ((3 : CReal) + 2 * sqrt2CReal) := by
  let r : CReal := CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal)
  have hr : (0 : CReal) ≤ r :=
    creal_mul_nonneg (creal_ofRat_nonneg (by decide))
      (creal_add_nonneg (creal_ofRat_nonneg (by decide)) sqrt2CReal_nonneg)
  refine ⟨creal_mul_nonneg hr creal_three_sub_two_sqrt2_nonneg, ?_, CReal.le_refl _, ?_, ?_, ?_, ?_⟩
  · apply creal_le_of_sub_nonneg
    have heq : r * (sqrt2CReal - 1) - r * ((3 : CReal) - 2 * sqrt2CReal) =
        r * ((3 : CReal) * sqrt2CReal - 4) := by
      let env : Nat → CReal | 0 => sqrt2CReal | 1 => r | _ => 0
      have h := cpoly_eq_of_toNF env
        (CPoly.sub (CPoly.mul (.var 1) (CPoly.sub (.var 0) (.const 1)))
          (CPoly.mul (.var 1) (CPoly.sub (.const 3) (CPoly.mul (.const 2) (.var 0)))))
        (CPoly.mul (.var 1) (CPoly.sub (CPoly.mul (.const 3) (.var 0)) (.const 4))) rfl
      simp only [CPoly.eval, crealOfInt, env] at h; exact h
    rw [heq]
    exact creal_mul_nonneg hr creal_three_sqrt2_sub_four_nonneg
  · let env : Nat → CReal | 0 => sqrt2CReal | 1 => r | _ => 0
    have h := cpoly_eq_of_toNF env
      (CPoly.add (CPoly.add (CPoly.mul (.var 1) (CPoly.sub (.var 0) (.const 1)))
        (CPoly.mul (.var 1) (CPoly.sub (.var 0) (.const 1))))
        (CPoly.mul (.var 1) (CPoly.sub (.const 3) (CPoly.mul (.const 2) (.var 0)))))
      (.var 1) rfl
    simp only [CPoly.eval, crealOfInt, env] at h; exact h
  · let env : Nat → CReal | 0 => sqrt2CReal | 1 => r | _ => 0
    have h := cpoly_eq_of_toNF env
      (CPoly.add (.var 1) (CPoly.mul (.var 1) (CPoly.sub (.var 0) (.const 1))))
      (CPoly.mul (.var 0) (.var 1)) rfl
    simp only [CPoly.eval, crealOfInt, env] at h; exact h
  · apply creal_eq_of_mul_eq_mul_left (c := 16) (by decide)
    have h4r : CReal.ofRat 4 * r = (2 : CReal) + sqrt2CReal := by
      change CReal.ofRat 4 * (CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal)) = _
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
      have h1 : (4 : RatQ) * ((1 : RatQ) / 4) = 1 := by decide
      rw [h1]; exact CReal.one_mul _
    have h16 : CReal.ofRat 16 * (r * r) = ((2 : CReal) + sqrt2CReal) * ((2 : CReal) + sqrt2CReal) := by
      have h16_eq : CReal.ofRat 16 = CReal.ofRat 4 * CReal.ofRat 4 := by
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [h16_eq, ← h4r]
      let env : Nat → CReal | 0 => CReal.ofRat 4 | 1 => r | _ => 0
      have h := cpoly_eq_of_toNF env
        (CPoly.mul (CPoly.mul (.var 0) (.var 0)) (CPoly.mul (.var 1) (.var 1)))
        (CPoly.mul (CPoly.mul (.var 0) (.var 1)) (CPoly.mul (.var 0) (.var 1))) rfl
      simp only [CPoly.eval, env] at h; exact h
    have hfactor : CReal.ofRat 16 *
        (r * r + r * (sqrt2CReal - 1) * (r * (sqrt2CReal - 1)) +
         r * (sqrt2CReal - 1) * (r * (sqrt2CReal - 1)) +
         r * ((3 : CReal) - 2 * sqrt2CReal) * (r * ((3 : CReal) - 2 * sqrt2CReal))) =
        (CReal.ofRat 16 * (r * r)) * ((24 : CReal) - 16 * sqrt2CReal) := by
      let env : Nat → CReal | 0 => sqrt2CReal | 1 => r | 2 => CReal.ofRat 16 | _ => 0
      have h := cpoly_eq_sqrt2 env rfl f4AttFactorLhsP f4AttFactorRhsP f4_att_factor_cert
      simp only [f4AttFactorLhsP, f4AttFactorRhsP, CPoly.eval, crealOfInt, env] at h; exact h
    rw [hfactor, h16, CReal.mul_one]
    change ((2 : CReal) + sqrt2CReal) * ((2 : CReal) + sqrt2CReal) * ((24 : CReal) - 16 * sqrt2CReal) = 16
    let env : Nat → CReal | 0 => sqrt2CReal | _ => 0
    have h := cpoly_eq_sqrt2 env rfl f4AttProdLhsP (.const 16) f4_att_prod_cert
    simp only [f4AttProdLhsP, CPoly.eval, crealOfInt, env] at h; exact h
  · apply creal_eq_of_mul_eq_mul_left (c := 4) (by decide)
    have h4r : CReal.ofRat 4 * r = (2 : CReal) + sqrt2CReal := by
      change CReal.ofRat 4 * (CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal)) = _
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
      have h1 : (4 : RatQ) * ((1 : RatQ) / 4) = 1 := by decide
      rw [h1]; exact CReal.one_mul _
    have hL : CReal.ofRat 4 * ((4 : CReal) * (r * r)) = ((2 : CReal) + sqrt2CReal) * ((2 : CReal) + sqrt2CReal) := by
      rw [← h4r]
      let env : Nat → CReal | 0 => CReal.ofRat 4 | 1 => r | _ => 0
      have h := cpoly_eq_of_toNF env
        (CPoly.mul (.var 0) (CPoly.mul (.var 0) (CPoly.mul (.var 1) (.var 1))))
        (CPoly.mul (CPoly.mul (.var 0) (.var 1)) (CPoly.mul (.var 0) (.var 1))) rfl
      simp only [CPoly.eval, env] at h; exact h
    have hR : CReal.ofRat 4 * (CReal.ofRat ((1 : RatQ) / 2) * ((3 : CReal) + 2 * sqrt2CReal)) =
        (2 : CReal) * ((3 : CReal) + 2 * sqrt2CReal) := by
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
      have h2 : (4 : RatQ) * ((1 : RatQ) / 2) = 2 := by decide
      rw [h2]; rfl
    rw [hL, hR]
    let env : Nat → CReal | 0 => sqrt2CReal | _ => 0
    have h := cpoly_eq_sqrt2 env rfl f4AttSqLhsP f4AttSqRhsP f4_att_sq_cert
    simp only [f4AttSqLhsP, f4AttSqRhsP, CPoly.eval, crealOfInt, env] at h; exact h

/-! ### Part 3: `H_3` (`30` Normalized Roots on `S^2` = Icosidodecahedron) Global Voronoi Optimality -/

theorem H3_voronoi_chamber_optimal_creal {c0 c1 c2 : CReal}
    (hc0 : (0 : CReal) ≤ c0) (hc1 : (0 : CReal) ≤ c1) (hc2 : (0 : CReal) ≤ c2) :
    let x1 : CReal := c0 + (phiCReal * phiCReal) * c1 + phiCReal * c2
    let x2 : CReal := c1
    let x3 : CReal := c2
    (phiCReal * phiCReal) * (x1 * x1 + x2 * x2 + x3 * x3) ≤
      ((2 : CReal) + phiCReal) * (x1 * x1) := by
  let env : Nat → CReal
    | 0 => phiCReal | 1 => c0 | 2 => c1 | 3 => c2 | _ => 0
  have hid := cpoly_eq_phi env rfl h3LhsP h3RhsP h3_poly_cert
  simp only [h3LhsP, h3RhsP, CPoly.eval, crealOfInt, env] at hid
  apply creal_le_of_sub_nonneg
  rw [hid]
  have hp2 : (0 : CReal) ≤ phiCReal * phiCReal := creal_sq_nonneg_of_nonneg phiCReal_nonneg
  have hp3 : (0 : CReal) ≤ (phiCReal * phiCReal) * phiCReal := creal_mul_nonneg hp2 phiCReal_nonneg
  exact creal_add_nonneg
    (creal_add_nonneg (creal_sq_nonneg_of_nonneg hc0)
      (creal_mul_nonneg
        (creal_add_nonneg (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) phiCReal_nonneg)
          (creal_ofRat_nonneg (by decide)))
        (creal_sq_nonneg_of_nonneg hc1)))
    (creal_add_nonneg
      (creal_add_nonneg
        (creal_mul_nonneg (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) hp2) (creal_mul_nonneg hc0 hc1))
        (creal_mul_nonneg (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) phiCReal_nonneg) (creal_mul_nonneg hc0 hc2)))
      (creal_mul_nonneg (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) hp3) (creal_mul_nonneg hc1 hc2)))

theorem H3_pent_deep_hole_identities_creal :
    (5 : CReal) * ((4 : CReal) * (phiCReal * phiCReal)) =
      ((2 : CReal) + phiCReal) * ((8 : CReal) + 4 * phiCReal) ∧
    (((8 : CReal) + 4 * phiCReal) - 10) * (((8 : CReal) + 4 * phiCReal) - 10) = 20 := by
  let env : Nat → CReal | 0 => phiCReal | _ => 0
  constructor
  · have h := cpoly_eq_phi env rfl h3Pent1LhsP h3Pent1RhsP h3_pent1_cert
    simp only [h3Pent1LhsP, h3Pent1RhsP, CPoly.eval, crealOfInt, env] at h; exact h
  · have h := cpoly_eq_phi env rfl h3Pent2LhsP (.const 20) h3_pent2_cert
    simp only [h3Pent2LhsP, CPoly.eval, crealOfInt, env] at h; exact h

/-! ### Part 4: Unit-Sphere Covering Lower Bounds & Exact Attainment Corollaries -/

private def b2UnitLhsP : CPoly :=
  let s := CPoly.var 0
  CPoly.mul (CPoly.add (.const 2) s) (CPoly.sub (.const 4) (CPoly.mul (.const 2) s))

private theorem b2_unit_cert : reduceSqrt2NF (CPoly.sub b2UnitLhsP (.const 4)).toNF = [] := rfl

private def b2AttFacLhsP : CPoly :=
  let s := CPoly.var 0; let pr := CPoly.var 1
  let e2 := CPoly.mul pr (CPoly.sub s (.const 1))
  CPoly.mul (.const 4) (CPoly.add (CPoly.mul pr pr) (CPoly.mul e2 e2))

private def b2AttFacRhsP : CPoly :=
  let s := CPoly.var 0; let pr := CPoly.var 1
  CPoly.mul (CPoly.mul (.const 4) (CPoly.mul pr pr)) (CPoly.sub (.const 4) (CPoly.mul (.const 2) s))

private theorem b2_att_fac_cert : reduceSqrt2NF (CPoly.sub b2AttFacLhsP b2AttFacRhsP).toNF = [] := rfl

private def f4UnitLhsP : CPoly :=
  let s := CPoly.var 0
  CPoly.mul (CPoly.add (.const 3) (CPoly.mul (.const 2) s))
    (CPoly.mul (.const 8) (CPoly.sub (.const 3) (CPoly.mul (.const 2) s)))

private theorem f4_unit_cert : reduceSqrt2NF (CPoly.sub f4UnitLhsP (.const 8)).toNF = [] := rfl

private def h3UnitLhsP : CPoly :=
  let p := CPoly.var 0
  CPoly.mul (CPoly.sub (.const 3) p) (CPoly.add (.const 2) p)

private theorem h3_unit_cert : reducePhiNF (CPoly.sub h3UnitLhsP (.const 5)).toNF = [] := rfl

private def h3UnitRhsP : CPoly :=
  let p := CPoly.var 0
  CPoly.mul (CPoly.mul (.const 4) (CPoly.sub (.const 3) p)) (CPoly.mul p p)

private def h3UnitTargetP : CPoly :=
  let p := CPoly.var 0
  CPoly.add (.const 8) (CPoly.mul (.const 4) p)

private theorem h3_unit_rhs_cert : reducePhiNF (CPoly.sub h3UnitRhsP h3UnitTargetP).toNF = [] := rfl

private def h3TriNormLhsP : CPoly :=
  let p := CPoly.var 0
  CPoly.add (CPoly.mul (CPoly.mul p p) (CPoly.mul p p)) (.const 1)

private def h3TriNormRhsP : CPoly :=
  let p := CPoly.var 0
  CPoly.mul (.const 3) (CPoly.mul p p)

private theorem h3_tri_norm_cert : reducePhiNF (CPoly.sub h3TriNormLhsP h3TriNormRhsP).toNF = [] := rfl

/-- Unit-sphere `B_2` covering lower bound & exact bisector attainment:
    for every unit vector `(x_1, x_2)` in the `B_2` Weyl chamber, `4 M^2 >= 2 + sqrt 2`,
    and equality is attained constructively at `(r, r (sqrt 2 - 1))` with `4 r^2 = 2 + sqrt 2`. -/
theorem B_2_unit_sphere_covering_creal :
    (∀ x1 x2 M : CReal, (0 : CReal) ≤ x2 → x2 ≤ x1 → x1 * x1 + x2 * x2 = 1 →
      x1 ≤ M → x1 + x2 ≤ sqrt2CReal * M →
      (2 : CReal) + sqrt2CReal ≤ (4 : CReal) * (M * M)) ∧
    (∃ r : CReal, (0 : CReal) ≤ r ∧
      (0 : CReal) ≤ r * (sqrt2CReal - 1) ∧
      r * (sqrt2CReal - 1) ≤ r ∧
      r + r * (sqrt2CReal - 1) = sqrt2CReal * r ∧
      r * r + (r * (sqrt2CReal - 1)) * (r * (sqrt2CReal - 1)) = 1 ∧
      (4 : CReal) * (r * r) = (2 : CReal) + sqrt2CReal) := by
  have h2ps_nn : (0 : CReal) ≤ (2 : CReal) + sqrt2CReal :=
    creal_add_nonneg (creal_ofRat_nonneg (by decide)) sqrt2CReal_nonneg
  constructor
  · intro x1 x2 M hx2 h12 hunit hM1 hM2
    have hopt := B_2_voronoi_chamber_optimal_creal hx2 h12 hM1 hM2
    rw [hunit] at hopt
    have hmul := creal_mul_le_mul_of_nonneg h2ps_nn (CReal.le_refl _)
      (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 1)) hopt
    change ((2 : CReal) + sqrt2CReal) * 1 ≤ ((2 : CReal) + sqrt2CReal) * (((4 : CReal) - 2 * sqrt2CReal) * (M * M)) at hmul
    have hprod : ((2 : CReal) + sqrt2CReal) * ((4 : CReal) - 2 * sqrt2CReal) = 4 := by
      let env : Nat → CReal | 0 => sqrt2CReal | _ => 0
      have h := cpoly_eq_sqrt2 env rfl b2UnitLhsP (.const 4) b2_unit_cert
      simp only [b2UnitLhsP, CPoly.eval, crealOfInt, env] at h; exact h
    rw [CReal.mul_one, ← CReal.mul_assoc, hprod] at hmul
    exact hmul
  · let u : CReal := CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal)
    have hu : (0 : CReal) ≤ u :=
      creal_mul_nonneg (creal_ofRat_nonneg (by decide)) h2ps_nn
    let r : CReal := sqrtOfCReal u
    have hr : (0 : CReal) ≤ r := sqrtOfCReal_nonneg u
    have h4rr : (4 : CReal) * (r * r) = (2 : CReal) + sqrt2CReal := by
      rw [sqrtOfCReal_sq hu]
      change CReal.ofRat 4 * (CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal)) = _
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
      have h1 : (4 : RatQ) * ((1 : RatQ) / 4) = 1 := by decide
      rw [h1]; exact CReal.one_mul _
    refine ⟨r, hr, creal_mul_nonneg hr creal_sqrt2_sub_one_nonneg, ?_, ?_, ?_, h4rr⟩
    · apply creal_le_of_sub_nonneg
      have heq : r - r * (sqrt2CReal - 1) = r * ((2 : CReal) - sqrt2CReal) := by
        let env : Nat → CReal | 0 => sqrt2CReal | 1 => r | _ => 0
        have h := cpoly_eq_of_toNF env
          (CPoly.sub (.var 1) (CPoly.mul (.var 1) (CPoly.sub (.var 0) (.const 1))))
          (CPoly.mul (.var 1) (CPoly.sub (.const 2) (.var 0))) rfl
        simp only [CPoly.eval, crealOfInt, env] at h; exact h
      rw [heq]; exact creal_mul_nonneg hr creal_two_sub_sqrt2_nonneg
    · let env : Nat → CReal | 0 => sqrt2CReal | 1 => r | _ => 0
      have h := cpoly_eq_of_toNF env
        (CPoly.add (.var 1) (CPoly.mul (.var 1) (CPoly.sub (.var 0) (.const 1))))
        (CPoly.mul (.var 0) (.var 1)) rfl
      simp only [CPoly.eval, crealOfInt, env] at h; exact h
    · apply creal_eq_of_mul_eq_mul_left (c := 4) (by decide)
      have hfac : CReal.ofRat 4 * (r * r + (r * (sqrt2CReal - 1)) * (r * (sqrt2CReal - 1))) =
          ((4 : CReal) * (r * r)) * ((4 : CReal) - 2 * sqrt2CReal) := by
        let env : Nat → CReal | 0 => sqrt2CReal | 1 => r | _ => 0
        have h := cpoly_eq_sqrt2 env rfl b2AttFacLhsP b2AttFacRhsP b2_att_fac_cert
        simp only [b2AttFacLhsP, b2AttFacRhsP, CPoly.eval, crealOfInt, env] at h; exact h
      rw [hfac, h4rr, CReal.mul_one]
      let env : Nat → CReal | 0 => sqrt2CReal | _ => 0
      have h := cpoly_eq_sqrt2 env rfl b2UnitLhsP (.const 4) b2_unit_cert
      simp only [b2UnitLhsP, CPoly.eval, crealOfInt, env] at h; exact h

/-- Unit-sphere `F_4` chamber orbit verification + exact covering lower bound:
    In the `F_4` Weyl chamber (`x_1 >= x_2 + x_3 + x_4`, `x_2 >= x_3 >= x_4 >= 0`):
    1. Every axis root dot `x_i <= x_1 <= M`, every half-integer root dot `(x_1+x_2+x_3+x_4)/2 <= x_1 <= M`,
       and every diagonal root dot `(x_i + x_j) <= x_1 + x_2 <= sqrt 2 * M`.
    2. For every unit vector (`x_1^2 + x_2^2 + x_3^2 + x_4^2 = 1`),
       `4 M^2 >= (3 + 2 sqrt 2) / 2` (cleared: `(3 + 2 sqrt 2) <= 8 M^2`). -/
theorem F4_unit_sphere_covering_lb_creal {x1 x2 x3 x4 M : CReal}
    (hx4 : (0 : CReal) ≤ x4) (h34 : x4 ≤ x3) (h23 : x3 ≤ x2)
    (hch : x2 + x3 + x4 ≤ x1)
    (hunit : x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = 1)
    (hM1 : x1 ≤ M) (hM2 : x1 + x2 ≤ sqrt2CReal * M) :
    (x1 + x2 + x3 + x4 ≤ (2 : CReal) * M) ∧
    ((3 : CReal) + 2 * sqrt2CReal ≤ (8 : CReal) * (M * M)) := by
  constructor
  · have hsum : x1 + x2 + x3 + x4 ≤ x1 + x1 := by
      have ha : x1 + (x2 + x3 + x4) ≤ x1 + x1 := creal_add_le_add (CReal.le_refl x1) hch
      have hre : x1 + x2 + x3 + x4 = x1 + (x2 + x3 + x4) := by
        rw [CReal.add_assoc, CReal.add_assoc, CReal.add_assoc]
      rw [hre]; exact ha
    have h2m : x1 + x1 ≤ (2 : CReal) * M := by
      have h2 : (2 : CReal) * M = M + M := by
        have h11 : (2 : CReal) = 1 + 1 := by
          change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
          rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
        rw [h11, CReal.add_mul, CReal.one_mul]
      rw [h2]; exact creal_add_le_add hM1 hM1
    exact CReal.le_trans hsum h2m
  · have hopt := F4_voronoi_chamber_optimal_creal hx4 h34 h23 hch hM1 hM2
    rw [hunit] at hopt
    have h3p2s : (0 : CReal) ≤ (3 : CReal) + 2 * sqrt2CReal :=
      creal_add_nonneg (creal_ofRat_nonneg (by decide))
        (creal_mul_nonneg (creal_ofRat_nonneg (by decide)) sqrt2CReal_nonneg)
    have hmul := creal_mul_le_mul_of_nonneg h3p2s (CReal.le_refl _)
      (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 1)) hopt
    change ((3 : CReal) + 2 * sqrt2CReal) * 1 ≤
      ((3 : CReal) + 2 * sqrt2CReal) * ((8 : CReal) * ((3 : CReal) - 2 * sqrt2CReal) * (M * M)) at hmul
    have hprod : ((3 : CReal) + 2 * sqrt2CReal) * ((8 : CReal) * ((3 : CReal) - 2 * sqrt2CReal)) = 8 := by
      let env : Nat → CReal | 0 => sqrt2CReal | _ => 0
      have h := cpoly_eq_sqrt2 env rfl f4UnitLhsP (.const 8) f4_unit_cert
      simp only [f4UnitLhsP, CPoly.eval, crealOfInt, env] at h; exact h
    rw [CReal.mul_one, ← CReal.mul_assoc, hprod] at hmul
    exact hmul

/-- Unit-sphere `H_3` Schwarz-cone covering lower bound + exact triangular shallow-hole ratio:
    1. For EVERY unit vector `x = c_0 (1,0,0) + c_1 (phi^2, 1, 0) + c_2 (phi, 0, 1)` (`c_i >= 0`)
       in the fundamental `H_3` chamber, `5 * (4 x_1^2) >= 8 + 4 phi`, i.e.,
       `4 cos^2(theta) >= (8 + 4 phi) / 5 = 4 cos^2(theta_pent)`.
    2. At the pentagonal ray (`c_0 = c_1 = 0`), `5 * (4 x_1^2) = (8 + 4 phi) * ||x||^2` (exact deep hole).
    3. At the triangular ray (`c_0 = c_2 = 0`), `3 * (4 x_1^2) = (4 + 4 phi) * ||x||^2` (exact shallow hole). -/
theorem H3_unit_sphere_covering_creal :
    (∀ c0 c1 c2 : CReal, (0 : CReal) ≤ c0 → (0 : CReal) ≤ c1 → (0 : CReal) ≤ c2 →
      let x1 : CReal := c0 + (phiCReal * phiCReal) * c1 + phiCReal * c2
      x1 * x1 + c1 * c1 + c2 * c2 = 1 →
      (8 : CReal) + 4 * phiCReal ≤ (5 : CReal) * ((4 : CReal) * (x1 * x1))) ∧
    ((3 : CReal) * ((4 : CReal) * ((phiCReal * phiCReal) * (phiCReal * phiCReal))) =
      ((4 : CReal) + 4 * phiCReal) * ((phiCReal * phiCReal) * (phiCReal * phiCReal) + 1)) := by
  constructor
  · intro c0 c1 c2 hc0 hc1 hc2 x1 hunit
    have hopt := H3_voronoi_chamber_optimal_creal hc0 hc1 hc2
    change (phiCReal * phiCReal) * (x1 * x1 + c1 * c1 + c2 * c2) ≤ ((2 : CReal) + phiCReal) * (x1 * x1) at hopt
    rw [hunit, CReal.mul_one] at hopt
    have h3mp : (0 : CReal) ≤ (3 : CReal) - phiCReal :=
      creal_sub_nonneg_of_le (CReal.le_trans phiCReal_le_two (CReal.ofRat_le_ofRat.mpr (by decide)))
    have h43mp : (0 : CReal) ≤ (4 : CReal) * ((3 : CReal) - phiCReal) :=
      creal_mul_nonneg (creal_ofRat_nonneg (by decide)) h3mp
    have hmul := creal_mul_le_mul_of_nonneg h43mp (CReal.le_refl _)
      (creal_sq_nonneg_of_nonneg phiCReal_nonneg) hopt
    have hL : (4 : CReal) * ((3 : CReal) - phiCReal) * (phiCReal * phiCReal) = (8 : CReal) + 4 * phiCReal := by
      let env : Nat → CReal | 0 => phiCReal | _ => 0
      have h := cpoly_eq_phi env rfl h3UnitRhsP h3UnitTargetP h3_unit_rhs_cert
      simp only [h3UnitRhsP, h3UnitTargetP, CPoly.eval, crealOfInt, env] at h; exact h
    have hR : (4 : CReal) * ((3 : CReal) - phiCReal) * (((2 : CReal) + phiCReal) * (x1 * x1)) =
        (5 : CReal) * ((4 : CReal) * (x1 * x1)) := by
      have h5 : ((3 : CReal) - phiCReal) * ((2 : CReal) + phiCReal) = 5 := by
        let env : Nat → CReal | 0 => phiCReal | _ => 0
        have h := cpoly_eq_phi env rfl h3UnitLhsP (.const 5) h3_unit_cert
        simp only [h3UnitLhsP, CPoly.eval, crealOfInt, env] at h; exact h
      calc (4 : CReal) * ((3 : CReal) - phiCReal) * (((2 : CReal) + phiCReal) * (x1 * x1))
          = (4 : CReal) * ((((3 : CReal) - phiCReal) * ((2 : CReal) + phiCReal)) * (x1 * x1)) := by
            rw [CReal.mul_assoc 4, ← CReal.mul_assoc ((3 : CReal) - phiCReal)]
        _ = (4 : CReal) * ((5 : CReal) * (x1 * x1)) := by rw [h5]
        _ = (5 : CReal) * ((4 : CReal) * (x1 * x1)) := CReal.mul_left_comm 4 5 (x1 * x1)
    rw [hL, hR] at hmul
    exact hmul
  · have hnorm : (phiCReal * phiCReal) * (phiCReal * phiCReal) + 1 =
        (3 : CReal) * (phiCReal * phiCReal) := by
      let env : Nat → CReal | 0 => phiCReal | _ => 0
      have h := cpoly_eq_phi env rfl h3TriNormLhsP h3TriNormRhsP h3_tri_norm_cert
      simp only [h3TriNormLhsP, h3TriNormRhsP, CPoly.eval, crealOfInt, env] at h; exact h
    rw [hnorm]
    have h4p : (4 : CReal) * (phiCReal * phiCReal) = (4 : CReal) + 4 * phiCReal := by
      rw [phiCReal_sq, CReal.mul_add, CReal.mul_one, CReal.add_comm]
    calc (3 : CReal) * ((4 : CReal) * ((phiCReal * phiCReal) * (phiCReal * phiCReal)))
        = (3 : CReal) * (((4 : CReal) * (phiCReal * phiCReal)) * (phiCReal * phiCReal)) := by
          rw [CReal.mul_assoc 4]
      _ = (3 : CReal) * (((4 : CReal) + 4 * phiCReal) * (phiCReal * phiCReal)) := by rw [h4p]
      _ = ((4 : CReal) + 4 * phiCReal) * ((3 : CReal) * (phiCReal * phiCReal)) :=
          CReal.mul_left_comm 3 _ _

end CoxeterPiDichotomy.NonADECoxeterVoronoi
