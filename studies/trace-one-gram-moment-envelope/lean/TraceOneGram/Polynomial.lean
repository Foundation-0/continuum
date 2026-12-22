-- SPDX-License-Identifier: Apache-2.0
import TraceOneGram.Arithmetic

/-! A small polynomial checker. Each variable adds a list of coefficients,
in increasing degree. Evaluation uses Horner's rule. The kernel checks that
every coefficient of the difference reduces to zero. -/
namespace TraceOneGram.Poly
open Arith

structure Ops (α : Type) where
  const : Int → α
  add : α → α → α
  mul : α → α → α
  zero : α → Bool

structure Sound {α : Type} (r : Ops α) where
  val : α → Int
  ofConst : ∀ i, val (r.const i) = i
  ofAdd : ∀ x y, val (r.add x y) = val x + val y
  ofMul : ∀ x y, val (r.mul x y) = val x * val y
  ofZero : ∀ x, r.zero x = true → val x = 0

def base : Ops Int :=
  ⟨id, (· + ·), (· * ·), fun i => decide (i = 0)⟩

def integers : Sound base :=
  ⟨id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => of_decide_eq_true⟩

variable {α : Type} (r : Ops α) (s : Sound r) (v : Int)

variable {r} in
def eval : List α → Int
  | [] => 0
  | x :: xs => s.val x + v * eval xs

def plus : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => r.add x y :: plus xs ys

def scale (a : α) : List α → List α
  | [] => []
  | x :: xs => r.mul a x :: scale a xs

def times : List α → List α → List α
  | [], _ => []
  | [x], ys => scale r x ys
  | x :: y :: xs, ys => plus r (scale r x ys) (r.const 0 :: times (y :: xs) ys)

def check : List α → Bool
  | [] => true
  | x :: xs => r.zero x && check xs

def tower : Ops (List α) := ⟨fun i => [r.const i], plus r, times r, check r⟩

variable {r}

theorem evalPlus (xs ys : List α) :
    eval s v (plus r xs ys) = eval s v xs + eval s v ys := by
  induction xs generalizing ys with
  | nil => exact (izero_add _).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (iadd_zero _).symm
    | cons y ys =>
      rw [plus, eval, eval, eval, s.ofAdd, ih, imul_add, iadd_four_swap]

theorem evalScale (a : α) (ys : List α) :
    eval s v (scale r a ys) = s.val a * eval s v ys := by
  induction ys with
  | nil => exact (imul_zero _).symm
  | cons y ys ih =>
    rw [scale, eval, eval, s.ofMul, ih, imul_add (s.val a),
      ← imul_assoc v, imul_comm v, imul_assoc]

theorem evalTimes (xs ys : List α) :
    eval s v (times r xs ys) = eval s v xs * eval s v ys := by
  induction xs with
  | nil => exact (izero_mul _).symm
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [times, evalScale, eval, eval, imul_zero, iadd_zero]
    | cons y xs =>
      rw [times, evalPlus, evalScale, eval, s.ofConst, izero_add, ih,
        eval.eq_2 s v x (y :: xs), iadd_mul, imul_assoc]

theorem evalZero (xs : List α) (h : check r xs = true) : eval s v xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [check] at h
    cases e : r.zero x with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      rw [eval, s.ofZero x e, ih h, imul_zero, iadd_zero]

def extend : Sound (tower r) :=
  ⟨eval s v,
   fun i => by change s.val (r.const i) + v*0 = i; rw [s.ofConst, imul_zero, iadd_zero],
   evalPlus s v, evalTimes s v, evalZero s v⟩

def Rep (x : Int) (p : α) := s.val p = x

variable {s v} {x y : Int} {p q : α}

theorem lift (h : Rep s x p) : Rep (extend s v) x [p] := by
  change s.val p + v*0 = x
  rw [imul_zero, iadd_zero]; exact h

theorem here (s : Sound r) (v : Int) :
    Rep (extend s v) v [r.const 0, r.const 1] := by
  change s.val (r.const 0) + v * (s.val (r.const 1) + v*0) = v
  rw [s.ofConst, s.ofConst, imul_zero, iadd_zero, imul_one, izero_add]

theorem num (s : Sound r) (x : Int) : Rep s x (r.const x) := s.ofConst x

theorem add (a : Rep s x p) (b : Rep s y q) : Rep s (x+y) (r.add p q) :=
  (s.ofAdd p q).trans (congr (congrArg (· + ·) (show s.val p = x from a)) b)

theorem mul (a : Rep s x p) (b : Rep s y q) : Rep s (x*y) (r.mul p q) :=
  (s.ofMul p q).trans (congr (congrArg (· * ·) (show s.val p = x from a)) b)

theorem neg (a : Rep s x p) : Rep s (-x) (r.mul (r.const (-1)) p) := by
  have h := mul (num s (-1)) a
  rw [ineg_mul, ione_mul] at h
  exact h

theorem sub (a : Rep s x p) (b : Rep s y q) :
    Rep s (x-y) (r.add p (r.mul (r.const (-1)) q)) := add a (neg b)

theorem sq (a : Rep s x p) : Rep s (x^2) (r.mul p p) := by
  rw [square]; exact mul a a

theorem cb (a : Rep s x p) : Rep s (x^3) (r.mul (r.mul p p) p) := by
  rw [cube]; exact mul (sq a) a

theorem bi (a : Rep s x p) : Rep s (x^4) (r.mul (r.mul p p) (r.mul p p)) := by
  rw [fourth]; exact mul (sq a) (sq a)

theorem certify (s : Sound r) {p : α} (a : Rep s (x-y) p) (h : r.zero p = true) :
    x = y := subZero (Eq.trans (Eq.symm a) (s.ofZero p h))

macro "coefficients" : tactic =>
  `(tactic| repeat' first
    | with_reducible apply add
    | with_reducible apply sub
    | with_reducible apply mul
    | with_reducible apply neg
    | with_reducible apply sq
    | with_reducible apply cb
    | with_reducible apply bi
    | exact here _ _
    | exact lift (here _ _)
    | exact lift (lift (here _ _))
    | exact lift (lift (lift (here _ _)))
    | exact num _ _)

macro "poly" "[" a:ident "," b:ident "," c:ident "," d:ident "]" : tactic =>
  `(tactic| (apply certify (extend (extend (extend (extend integers $a) $b) $c) $d)
             · coefficients
             · decide +kernel))

macro "poly" "[" a:ident "," b:ident "," c:ident "]" : tactic =>
  `(tactic| (apply certify (extend (extend (extend integers $a) $b) $c)
             · coefficients
             · decide +kernel))

macro "poly" "[" a:ident "," b:ident "]" : tactic =>
  `(tactic| (apply certify (extend (extend integers $a) $b)
             · coefficients
             · decide +kernel))

macro "poly" "[" a:ident "]" : tactic =>
  `(tactic| (apply certify (extend integers $a)
             · coefficients
             · decide +kernel))

end TraceOneGram.Poly
