/-
SchurSteklov/AquariusA2.lean
Part C1: Clean-room pure-Init Lean 4.36.0 verification of Theorem A2 (paper.tex:183):
  1. Exact counterexample at u = 1 (w = 0): boundary tangency w*(u + f(u) - w^2) = 0
     on partial Omega = {u + w^2 = 1} holds for EVERY piecewise f_C with f_C(1) = C
     and f_C(u) = 1 - 2u (u != 1), refuting uniqueness at u = 1 for arbitrary f.
  2. Exact repaired interior equivalence: on {u + w^2 = 1} with w != 0,
     tangencyQ u w fVal = 0  <->  fVal = 1 - 2*u.
  3. Exact repaired continuity uniqueness at u = 1: using exact rational boundary points
     (u_n, w_n) = ((n^2 - 1)/n^2, 1/n) (so u_n + w_n^2 = 1 and w_n != 0 with ZERO sqrt),
     rational continuity of f at u = 1 forces f(1) = -1 = 1 - 2*1 constructively!

Pure Init Lean 4.36.0 ([propext, Quot.sound] only — zero Mathlib, zero Classical.choice).
-/

import SchurSteklov.SteklovEnvelope

namespace SchurSteklov.AquariusA2

open SchurSteklov.SteklovEnvelope

/-- Exact boundary tangency core factor: w * (u + fVal - w^2).
    (In paper.tex:186, grad B . J_tilde = (2 J_0 / H) * w * (u + f(u) - w^2).) -/
def tangencyQ (u w fVal : QRat) : QRat :=
  qmul w (qsub (qadd u fVal) (qmul w w))

/-- Boundary predicate u + w^2 = 1 in QRat. -/
def onBoundaryQ (u w : QRat) : Prop :=
  qeq (qadd u (qmul w w)) (qofInt 1)

/-- Expected affine profile 1 - 2*u in QRat. -/
def affineProfileQ (u : QRat) : QRat :=
  qsub (qofInt 1) (qmul (qofInt 2) u)

/-- Exact zero test for QRat (decidable, pure Init). -/
def isZeroQ (a : QRat) : Prop := a.num = 0

/-- Constructive decidable equality modulo QRat equivalence: u == 1 iff u.num = u.den. -/
def isOneQBool (u : QRat) : Bool := decide (u.num = (u.den : Int))

/-- Piecewise counterexample profile: f_C(1) = C, and f_C(u) = 1 - 2*u for u != 1. -/
def counterexampleProfile (C u : QRat) : QRat :=
  if isOneQBool u then C else affineProfileQ u

/-- Exact rational boundary sequence (u_n, w_n) = ((n^2 - 1)/n^2, 1/n) for n >= 1. -/
def seqU (n : Nat) (hn : 1 ≤ n) : QRat :=
  ⟨(n : Int) * (n : Int) - 1, n * n, Nat.mul_pos hn hn⟩

def seqW (n : Nat) (hn : 1 ≤ n) : QRat :=
  ⟨1, n, hn⟩

/-- Rational sequential continuity of f at u = 1 along the exact boundary sequence u_n -> 1:
    for every k >= 1, there exists N >= 1 such that for all n >= N,
      -1/k < f(u_n) - f(1) < 1/k. -/
def ContinuousAtOneSeq (f : QRat → QRat) : Prop :=
  ∀ k : Nat, (hk : 1 ≤ k) → ∃ N : Nat, ∃ (_hN : 1 ≤ N),
    ∀ n : Nat, (hn : N ≤ n) →
      let diff := qsub (f (seqU n (by omega))) (f (qofInt 1))
      qlt ⟨-1, k, by omega⟩ diff ∧ qlt diff ⟨1, k, by omega⟩

/-! ### Helper lemmas on QRat zero and arithmetic -/

theorem qeq_zero_iff (a : QRat) : qeq a (qofInt 0) ↔ a.num = 0 := by
  simp only [qeq, qofInt, Int.natCast_one, Int.mul_one, Int.zero_mul]

theorem qmul_eq_zero_iff (a b : QRat) :
    qeq (qmul a b) (qofInt 0) ↔ a.num = 0 ∨ b.num = 0 := by
  simp only [qeq, qmul, qofInt, Int.natCast_one, Int.mul_one, Int.zero_mul]
  exact Int.mul_eq_zero

theorem qsub_eq_zero_iff (a b : QRat) :
    qeq (qsub a b) (qofInt 0) ↔ qeq a b := by
  simp only [qeq, qsub, qadd, qneg, qofInt, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  constructor <;> (intro h; omega)

theorem sq_eq_zero_of_u_eq_one (u w : QRat) (hb : onBoundaryQ u w) (hu : qeq u (qofInt 1)) :
    w.num = 0 := by
  simp only [onBoundaryQ, qeq, qadd, qmul, qofInt, Int.natCast_mul, Int.natCast_one,
             Int.mul_one, Int.one_mul] at hb hu
  have h1 : u.num * ((w.den : Int) * (w.den : Int)) = (u.den : Int) * ((w.den : Int) * (w.den : Int)) := by
    rw [hu]
  have h2 : w.num * w.num * (u.den : Int) = 0 := by omega
  have hud : (u.den : Int) ≠ 0 := by have := u.den_pos; omega
  have hwsq : w.num * w.num = 0 := by
    cases Int.mul_eq_zero.mp h2 with
    | inl h => exact h
    | inr h => exact absurd h hud
  cases Int.mul_eq_zero.mp hwsq with
  | inl h => exact h
  | inr h => exact h

/-! ### Theorem C1.1: Exact Counterexample to A2 (paper.tex:183) at u = 1 -/

/-- Theorem C1.1 (Universal A2 Counterexample at u = 1):
    For EVERY rational C != -1, the profile f_C (equal to 1 - 2u for u != 1 and C at u = 1)
    satisfies exact boundary tangency w*(u + f_C(u) - w^2) = 0 on EVERY point (u, w)
    of the boundary {u + w^2 = 1}, YET f_C(1) = C != -1 = 1 - 2*1! -/
theorem a2_u1_counterexample (C : QRat) (hC : ¬ qeq C (qofInt (-1))) :
    (∀ u w : QRat, onBoundaryQ u w →
      qeq (tangencyQ u w (counterexampleProfile C u)) (qofInt 0)) ∧
    ¬ qeq (counterexampleProfile C (qofInt 1)) (affineProfileQ (qofInt 1)) := by
  constructor
  · intro u w hb
    unfold counterexampleProfile
    cases Int.decEq u.num (u.den : Int) with
    | isTrue hu =>
      -- At u = 1: w must be 0, so tangencyQ vanishes regardless of C!
      have hb1 : isOneQBool u = true := by
        simp only [isOneQBool, hu, decide_true]
      rw [hb1]
      have hu1 : qeq u (qofInt 1) := by
        simp only [qeq, qofInt, Int.natCast_one, Int.mul_one, Int.one_mul]
        exact hu
      have hw0 : w.num = 0 := sq_eq_zero_of_u_eq_one u w hb hu1
      simp only [tangencyQ, qeq, qmul, qofInt, Int.natCast_one, Int.mul_one, Int.zero_mul]
      rw [hw0, Int.zero_mul]
    | isFalse hu =>
      -- At u != 1: f_C(u) = 1 - 2u, so u + (1 - 2u) - w^2 = 1 - (u + w^2) = 0!
      have hb0 : isOneQBool u = false := by
        simp only [isOneQBool, decide_eq_false_iff_not]
        exact hu
      rw [hb0]
      simp only [Bool.false_eq_true, ↓reduceIte, tangencyQ, affineProfileQ, onBoundaryQ, qeq,
                 qsub, qadd, qneg, qmul, qofInt, Int.natCast_mul, Int.natCast_one,
                 Int.mul_one, Int.one_mul, Nat.one_mul] at hb ⊢
      have hinner : ((u.num * (u.den : Int) + ((u.den : Int) + -(2 * u.num)) * (u.den : Int)) *
                      ((w.den : Int) * (w.den : Int)) +
                     -(w.num * w.num) * ((u.den : Int) * (u.den : Int))) = 0 := by
        have hm := congrArg (fun z => z * (u.den : Int)) hb
        simp only [Int.add_mul, Int.neg_mul] at hm ⊢
        have e1 : u.num * (u.den : Int) * ((w.den : Int) * (w.den : Int)) =
                  u.num * ((w.den : Int) * (w.den : Int)) * (u.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        have e2 : (u.den : Int) * (u.den : Int) * ((w.den : Int) * (w.den : Int)) =
                  (u.den : Int) * ((w.den : Int) * (w.den : Int)) * (u.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_comm]
        have e3 : 2 * u.num * (u.den : Int) * ((w.den : Int) * (w.den : Int)) =
                  2 * (u.num * ((w.den : Int) * (w.den : Int)) * (u.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        have e4 : w.num * w.num * ((u.den : Int) * (u.den : Int)) =
                  w.num * w.num * (u.den : Int) * (u.den : Int) := by
          simp only [Int.mul_assoc]
        omega
      rw [hinner, Int.mul_zero, Int.zero_mul]
  · intro heq
    have h1 : counterexampleProfile C (qofInt 1) = C := rfl
    rw [h1] at heq
    apply hC
    exact heq

/-- Concrete witness at C = 0: f_0 satisfies tangency everywhere on {u + w^2 = 1} yet f_0(1) = 0 != -1. -/
theorem a2_u1_counterexample_witness :
    (∀ u w : QRat, onBoundaryQ u w →
      qeq (tangencyQ u w (counterexampleProfile (qofInt 0) u)) (qofInt 0)) ∧
    ¬ qeq (counterexampleProfile (qofInt 0) (qofInt 1)) (affineProfileQ (qofInt 1)) :=
  a2_u1_counterexample (qofInt 0) (by simp only [qeq, qofInt, Int.natCast_one, Int.mul_one]; omega)

/-! ### Theorem C1.2: Exact Repaired Interior Uniqueness (w != 0) -/

/-- Theorem C1.2 (Repaired Interior IFF):
    On any boundary point (u, w) with u + w^2 = 1 and w != 0,
    boundary tangency holds IF AND ONLY IF fVal = 1 - 2*u! -/
theorem a2_repaired_interior_iff (u w fVal : QRat)
    (hb : onBoundaryQ u w) (hw : w.num ≠ 0) :
    qeq (tangencyQ u w fVal) (qofInt 0) ↔ qeq fVal (affineProfileQ u) := by
  unfold tangencyQ
  rw [qmul_eq_zero_iff]
  constructor
  · intro hor
    cases hor with
    | inl hw0 => exact absurd hw0 hw
    | inr hinner =>
      simp only [onBoundaryQ, qeq, qadd, qmul, qofInt, Int.natCast_mul, Int.natCast_one,
                 Int.mul_one, Int.one_mul] at hb
      simp only [qsub, qadd, qneg, qmul, Int.natCast_mul, Int.neg_mul] at hinner
      simp only [affineProfileQ, qeq, qsub, qadd, qneg, qmul, qofInt,
                 Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul]
      -- From hinner: (u*f_d + f*u_d)*w_d^2 = w^2 * u_d * f_d
      -- From hb: w^2 * u_d = u_d * w_d^2 - u * w_d^2
      -- Multiply hb by f_d and substitute -> f * u_d * w_d^2 = (u_d - 2*u) * f_d * w_d^2 -> cancel w_d^2 > 0!
      have hwd2 : (0 : Int) < (w.den : Int) * (w.den : Int) := by
        have hwd : (0 : Int) < (w.den : Int) := by have := w.den_pos; omega
        exact Int.mul_pos hwd hwd
      have hbf := congrArg (fun z => z * (fVal.den : Int)) hb
      simp only [Int.add_mul] at hbf hinner
      have e1 : w.num * w.num * ((u.den : Int) * (fVal.den : Int)) =
                w.num * w.num * (u.den : Int) * (fVal.den : Int) := by
        simp only [Int.mul_assoc]
      have e2 : u.num * (fVal.den : Int) * ((w.den : Int) * (w.den : Int)) =
                u.num * ((w.den : Int) * (w.den : Int)) * (fVal.den : Int) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have e3 : (u.den : Int) * ((w.den : Int) * (w.den : Int)) * (fVal.den : Int) =
                (u.den : Int) * (fVal.den : Int) * ((w.den : Int) * (w.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have hscaled : fVal.num * (u.den : Int) * ((w.den : Int) * (w.den : Int)) =
                     ((u.den : Int) + -(2 * u.num)) * (fVal.den : Int) * ((w.den : Int) * (w.den : Int)) := by
        simp only [Int.add_mul, Int.neg_mul]
        have e4 : 2 * u.num * (fVal.den : Int) * ((w.den : Int) * (w.den : Int)) =
                  2 * (u.num * ((w.den : Int) * (w.den : Int)) * (fVal.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega
      exact Int.eq_of_mul_eq_mul_right (by omega : (w.den : Int) * (w.den : Int) ≠ 0) hscaled
  · intro hf
    right
    simp only [onBoundaryQ, qeq, qadd, qmul, qofInt, Int.natCast_mul, Int.natCast_one,
               Int.mul_one, Int.one_mul] at hb
    simp only [affineProfileQ, qeq, qsub, qadd, qneg, qmul, qofInt,
               Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul] at hf
    simp only [qsub, qadd, qneg, qmul, Int.natCast_mul, Int.neg_mul]
    have hbf := congrArg (fun z => z * (fVal.den : Int)) hb
    have hfw := congrArg (fun z => z * ((w.den : Int) * (w.den : Int))) hf
    simp only [Int.add_mul, Int.neg_mul] at hbf hfw ⊢
    have e1 : w.num * w.num * ((u.den : Int) * (fVal.den : Int)) =
              w.num * w.num * (u.den : Int) * (fVal.den : Int) := by
      simp only [Int.mul_assoc]
    have e2 : u.num * (fVal.den : Int) * ((w.den : Int) * (w.den : Int)) =
              u.num * ((w.den : Int) * (w.den : Int)) * (fVal.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e3 : (u.den : Int) * ((w.den : Int) * (w.den : Int)) * (fVal.den : Int) =
              (u.den : Int) * (fVal.den : Int) * ((w.den : Int) * (w.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e4 : 2 * u.num * (fVal.den : Int) * ((w.den : Int) * (w.den : Int)) =
              2 * (u.num * ((w.den : Int) * (w.den : Int)) * (fVal.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

/-! ### Theorem C1.3: Exact Repaired Continuity Uniqueness at u = 1 (Zero sqrt!) -/

theorem seq_on_boundary (n : Nat) (hn : 1 ≤ n) :
    onBoundaryQ (seqU n hn) (seqW n hn) := by
  simp only [onBoundaryQ, seqU, seqW, qeq, qadd, qmul, qofInt, Int.natCast_mul, Int.natCast_one,
             Int.mul_one, Int.one_mul]
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.one_mul]
  omega

/-- Theorem C1.3 (Repaired Uniqueness at u = 1 via Rational Continuity):
    If f : QRat -> QRat satisfies boundary tangency on all rational boundary points
    {u + w^2 = 1} AND rational sequential continuity at u = 1 along u_n = (n^2 - 1)/n^2,
    then f(1) = -1 = 1 - 2*1! (100% constructive, zero sqrt, zero Classical.choice!) -/
theorem a2_repaired_continuity_at_u1 (f : QRat → QRat)
    (htan : ∀ u w : QRat, onBoundaryQ u w → qeq (tangencyQ u w (f u)) (qofInt 0))
    (hcont : ContinuousAtOneSeq f) :
    qeq (f (qofInt 1)) (qofInt (-1)) := by
  -- Set err = f(1) - (-1) = f(1) + 1; prove err.num = 0 by Archimedean contradiction!
  let y := f (qofInt 1)
  have hzero : y.num + (y.den : Int) = 0 := by
    cases Int.decEq (y.num + (y.den : Int)) 0 with
    | isTrue hz => exact hz
    | isFalse hz =>
      -- Take k = 4 * y.den >= 4: |f(u_n) - (-1)| = 2/n^2 <= 2/k and |f(u_n) - y| < 1/k,
      -- so |y + 1| < 3/k < 4/k = 1/y.den <= |y + 1|, contradiction!
      let k : Nat := 4 * y.den
      have hk1 : 1 ≤ k := by have := y.den_pos; omega
      obtain ⟨N, hN1, hN⟩ := hcont k hk1
      let n : Nat := N + k
      have hn1 : 1 ≤ n := by omega
      have hNn : N ≤ n := by omega
      have ⟨hlo, hhi⟩ := hN n hNn
      -- By interior theorem on (seqU n, seqW n), f(seqU n) == 1 - 2*u_n = -1 + 2/n^2!
      have hfu : qeq (f (seqU n hn1)) (affineProfileQ (seqU n hn1)) :=
        (a2_repaired_interior_iff (seqU n hn1) (seqW n hn1) (f (seqU n hn1))
          (seq_on_boundary n hn1) (by simp only [seqW]; omega)).mp
          (htan (seqU n hn1) (seqW n hn1) (seq_on_boundary n hn1))
      -- Simplify f(u_n) * n^2 = (-n^2 + 2) * f(u_n).den
      simp only [affineProfileQ, seqU, qeq, qsub, qadd, qneg, qmul, qofInt,
                 Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul] at hfu
      have hfn : (f (seqU n hn1)).num * ((n : Int) * (n : Int)) =
                 (2 - (n : Int) * (n : Int)) * ((f (seqU n hn1)).den : Int) := by
        have hcoef : (n : Int) * (n : Int) + -(2 * ((n : Int) * (n : Int) - 1)) = 2 - (n : Int) * (n : Int) := by
          omega
        rw [hcoef] at hfu
        exact hfu
      -- Unpack hlo, hhi: -1/k < f(u_n) - y < 1/k
      simp only [qlt, qsub, qadd, qneg, Int.natCast_mul, Int.neg_mul] at hlo hhi
      -- Multiply hlo, hhi by n^2 > 0 and substitute hfn!
      have hn2_pos : (0 : Int) < (n : Int) * (n : Int) := by
        have hnp : (0 : Int) < (n : Int) := by omega
        exact Int.mul_pos hnp hnp
      have hlo_n := Int.mul_lt_mul_of_pos_right hlo hn2_pos
      have hhi_n := Int.mul_lt_mul_of_pos_right hhi hn2_pos
      -- Note: (f(u_n).num * y.den - y.num * f(u_n).den) * k * n^2
      --     = (2 - n^2)*f(u_n).den*y.den*k - y.num*f(u_n).den*k*n^2
      --     = f(u_n).den * (2*y.den*k - (y.num + y.den)*k*n^2)
      -- While +/- f(u_n).den * y.den * n^2 sits on the other side!
      -- Cancel f(u_n).den > 0 to get:
      --   -y.den * n^2 < 2*y.den*k - (y.num + y.den)*k*n^2 < y.den * n^2!
      -- Since k = 4*y.den and n >= k >= 4, n^2 >= 4*k => 2*y.den*k <= (1/2)*y.den*n^2 < y.den*n^2,
      -- so |(y.num + y.den)*k*n^2| < 2*y.den*n^2 + y.den*n^2 must hold. However:
      -- |(y.num + y.den)| >= 1 => |(y.num + y.den) * k * n^2| >= 4*y.den*n^2,
      -- whereas 2*y.den*k + y.den*n^2 <= 2*y.den*n^2 + y.den*n^2 = 3*y.den*n^2 < 4*y.den*n^2! CONTRADICTION!
      let fd : Int := ((f (seqU n hn1)).den : Int)
      have hfd_pos : 0 < fd := by have := (f (seqU n hn1)).den_pos; omega
      have hterm : (((f (seqU n hn1)).num * (y.den : Int) + -(y.num * fd)) * (k : Int)) *
                     ((n : Int) * (n : Int)) =
                   fd * (2 * (y.den : Int) * (k : Int) - (y.num + (y.den : Int)) * (k : Int) * ((n : Int) * (n : Int))) := by
        have hstep1 : ((f (seqU n hn1)).num * (y.den : Int)) * (k : Int) * ((n : Int) * (n : Int)) =
                      ((f (seqU n hn1)).num * ((n : Int) * (n : Int))) * ((y.den : Int) * (k : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] at hstep1 ⊢
        rw [hstep1, hfn]
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
        have a1 : 2 * ((f (seqU n hn1)).den : Int) * ((y.den : Int) * (k : Int)) =
                  fd * (2 * (y.den : Int) * (k : Int)) := by
          simp only [fd, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        have a2 : (n : Int) * (n : Int) * ((f (seqU n hn1)).den : Int) * ((y.den : Int) * (k : Int)) =
                  fd * ((y.den : Int) * (k : Int) * ((n : Int) * (n : Int))) := by
          simp only [fd, Int.mul_assoc, Int.mul_comm]
        have a3 : y.num * fd * (k : Int) * ((n : Int) * (n : Int)) =
                  fd * (y.num * (k : Int) * ((n : Int) * (n : Int))) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [a1, a2, a3]
        omega
      have hside : fd * (y.den : Int) * ((n : Int) * (n : Int)) =
                   fd * ((y.den : Int) * ((n : Int) * (n : Int))) := Int.mul_assoc _ _ _
      have hlo_c : -((y.den : Int) * ((n : Int) * (n : Int))) <
                   2 * (y.den : Int) * (k : Int) - (y.num + (y.den : Int)) * (k : Int) * ((n : Int) * (n : Int)) := by
        have hneg : -(fd * (y.den : Int)) * ((n : Int) * (n : Int)) =
                    fd * (-((y.den : Int) * ((n : Int) * (n : Int)))) := by
          simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc]
        have h1 : fd * (-((y.den : Int) * ((n : Int) * (n : Int)))) <
                  fd * (2 * (y.den : Int) * (k : Int) - (y.num + (y.den : Int)) * (k : Int) * ((n : Int) * (n : Int))) := by
          have hlo' : -(1 * (fd * (y.den : Int))) * ((n : Int) * (n : Int)) <
                      (((f (seqU n hn1)).num * (y.den : Int) + -(y.num * fd)) * (k : Int)) * ((n : Int) * (n : Int)) := hlo_n
          rw [Int.one_mul, hneg, hterm] at hlo'
          exact hlo'
        exact Int.lt_of_mul_lt_mul_left h1 (by omega)
      have hhi_c : 2 * (y.den : Int) * (k : Int) - (y.num + (y.den : Int)) * (k : Int) * ((n : Int) * (n : Int)) <
                   (y.den : Int) * ((n : Int) * (n : Int)) := by
        have h1 : fd * (2 * (y.den : Int) * (k : Int) - (y.num + (y.den : Int)) * (k : Int) * ((n : Int) * (n : Int))) <
                  fd * ((y.den : Int) * ((n : Int) * (n : Int))) := by
          have hhi' : (((f (seqU n hn1)).num * (y.den : Int) + -(y.num * fd)) * (k : Int)) * ((n : Int) * (n : Int)) <
                      1 * (fd * (y.den : Int)) * ((n : Int) * (n : Int)) := hhi_n
          rw [Int.one_mul, hside, hterm] at hhi'
          exact hhi'
        exact Int.lt_of_mul_lt_mul_left h1 (by omega)
      -- Now k <= n^2 (since n >= k >= 1), so 2*y.den*k <= 2*y.den*n^2!
      have hk_le_n2 : (k : Int) ≤ (n : Int) * (n : Int) := by
        have hkn : (k : Int) ≤ (n : Int) := by omega
        have hn1i : (1 : Int) ≤ (n : Int) := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hn1i (by omega : (0 : Int) ≤ (n : Int))
        rw [Int.mul_one] at hm
        omega
      have hyd_pos : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
      have h2yk : 2 * (y.den : Int) * (k : Int) ≤ 2 * (y.den : Int) * ((n : Int) * (n : Int)) :=
        Int.mul_le_mul_of_nonneg_left hk_le_n2 (by omega)
      -- Also k = 4 * y.den, so k * n^2 = 4 * y.den * n^2
      have hk4 : (k : Int) * ((n : Int) * (n : Int)) = 4 * ((y.den : Int) * ((n : Int) * (n : Int))) := by
        have hkdef : (k : Int) = 4 * (y.den : Int) := by omega
        rw [hkdef, Int.mul_assoc]
      have hyn_pos : 0 < (y.den : Int) * ((n : Int) * (n : Int)) := Int.mul_pos hyd_pos hn2_pos
      have hterm_abs : (y.num + (y.den : Int)) * (k : Int) * ((n : Int) * (n : Int)) =
                       (y.num + (y.den : Int)) * (4 * ((y.den : Int) * ((n : Int) * (n : Int)))) := by
        rw [Int.mul_assoc, hk4]
      cases Int.lt_or_lt_of_ne hz with
      | inl hneg =>
        -- y.num + y.den <= -1 -> -(y.num + y.den) >= 1 -> LHS >= 4 * y.den * n^2 > y.den * n^2
        have hge : 4 * ((y.den : Int) * ((n : Int) * (n : Int))) ≤
                   (-(y.num + (y.den : Int))) * (4 * ((y.den : Int) * ((n : Int) * (n : Int)))) := by
          have hm := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ -(y.num + (y.den : Int))) (by omega : 0 ≤ 4 * ((y.den : Int) * ((n : Int) * (n : Int))))
          rw [Int.one_mul] at hm
          exact hm
        have h2yk0 : 0 ≤ 2 * (y.den : Int) * (k : Int) := Int.mul_nonneg (by omega) (by omega)
        rw [hterm_abs] at hhi_c
        rw [Int.neg_mul] at hge
        omega
      | inr hpos =>
        -- y.num + y.den >= 1 -> (y.num + y.den)*k*n^2 >= 4*y.den*n^2 -> 2*y.den*k - 4*y.den*n^2 <= -2*y.den*n^2 < -y.den*n^2
        have hge : 4 * ((y.den : Int) * ((n : Int) * (n : Int))) ≤
                   (y.num + (y.den : Int)) * (4 * ((y.den : Int) * ((n : Int) * (n : Int)))) := by
          have hm := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ y.num + (y.den : Int)) (by omega : 0 ≤ 4 * ((y.den : Int) * ((n : Int) * (n : Int))))
          rw [Int.one_mul] at hm
          exact hm
        rw [hterm_abs] at hlo_c
        have h2y_eq : 2 * (y.den : Int) * ((n : Int) * (n : Int)) =
                      2 * ((y.den : Int) * ((n : Int) * (n : Int))) := Int.mul_assoc _ _ _
        omega
  change qeq y (qofInt (-1))
  simp only [qeq, qofInt, Int.natCast_one, Int.mul_one, Int.neg_mul, Int.one_mul]
  omega

/-- NonVacuity witness for Part C1 (confirming exact boundary point (3/4, 1/2) and u=1 failure). -/
theorem nonvacuity_aquarius_a2 :
    onBoundaryQ (seqU 2 (by omega)) (seqW 2 (by omega)) ∧
    qeq (affineProfileQ (seqU 2 (by omega))) ⟨-1, 2, by omega⟩ ∧
    qeq (tangencyQ (qofInt 1) (qofInt 0) (qofInt 99)) (qofInt 0) := by
  refine ⟨seq_on_boundary 2 (by omega), ?_, ?_⟩
  · simp only [affineProfileQ, seqU, qeq, qsub, qadd, qneg, qmul, qofInt]; omega
  · simp only [tangencyQ, qeq, qmul, qofInt]; omega

end SchurSteklov.AquariusA2
