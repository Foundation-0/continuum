/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

KahlerSchurPTKrein.SingularAssociator
Part A (2): Exact Q(i) field (`RatQI`), abstract `StarCommRing`, singular
range-included Hermitian Schur congruence & PSD persistence, universal all-(nA, nC, nD)
Banachiewicz-Schur defect & closed-form singular Schur associator identity,
`DarkCrossZero` vanishing theorem, and explicit 4x4 Z[i]/Q(i) dark-mode
Berry-curvature leakage witness (Delta g = 0, Delta Omega_01 = -2 != 0).
Scope: the singular congruence theorems are stated over Z[i] (`GMat`) and need an
integral reflexive D^+; `RatQI` is used through the generic `StarCommRing`
identities, and the closed-form associator is instantiated at `RatQI` explicitly
(`ratqi_singular_schur_associator_closed_form`, which depends on the
`SimpleStarField RatQI` instance). No PSD notion is defined over Q(i).
Pure-Init Lean 4.36.0 ([propext, Quot.sound] only).
-/
module

public import KahlerSchurPTKrein.GaussInt
public import KahlerSchurPTKrein.KahlerSchur

@[expose] public section

namespace KahlerSchurPTKrein.SingularAssociator

open KahlerSchurPTKrein
open KahlerSchurPTKrein.KahlerSchur

/-! ### Abstract Commutative *-Ring and Exact Field Q(i) (`RatQI`) -/

/-- Commutative ring with an involutive anti-automorphism (conjugation). -/
class StarCommRing (F : Type) where
  zero : F
  one : F
  add : F → F → F
  sub : F → F → F
  neg : F → F
  mul : F → F → F
  conj : F → F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq : ∀ a b, sub a b = add a (neg b)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  conj_conj : ∀ a, conj (conj a) = a
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_one : conj one = one

/-- Constructive field extending `StarCommRing` (for Q(i)). -/
class SimpleStarField (F : Type) extends StarCommRing F where
  inv : F → F
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

instance : StarCommRing GaussInt where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  neg := (-·)
  mul := (· * ·)
  conj := GaussInt.conj
  add_comm := GaussInt.add_comm
  add_assoc := GaussInt.add_assoc
  zero_add := GaussInt.zero_add
  add_zero := GaussInt.add_zero
  add_neg := GaussInt.add_neg_self
  sub_eq := GaussInt.sub_eq_add_neg
  mul_comm := GaussInt.mul_comm
  mul_assoc := GaussInt.mul_assoc
  one_mul := GaussInt.one_mul
  mul_one := GaussInt.mul_one
  zero_mul := GaussInt.zero_mul
  mul_zero := GaussInt.mul_zero
  mul_add := GaussInt.mul_add
  add_mul := GaussInt.add_mul
  conj_conj := GaussInt.conj_conj
  conj_add := GaussInt.conj_add
  conj_mul := GaussInt.conj_mul
  conj_one := GaussInt.conj_one

/-! ### Constructive Exact Field Q(i) (`RatQI`) via Quotient (zero Classical.choice) -/

structure RatQIRaw where
  num : GaussInt
  den : Int
  denPos : 0 < den

def ratQIEquiv (a b : RatQIRaw) : Prop :=
  GaussInt.smulInt b.den a.num = GaussInt.smulInt a.den b.num

theorem ratQIEquiv_refl (a : RatQIRaw) : ratQIEquiv a a := rfl

theorem ratQIEquiv_symm {a b : RatQIRaw} (h : ratQIEquiv a b) : ratQIEquiv b a := h.symm

theorem ratQIEquiv_trans {a b c : RatQIRaw} (h1 : ratQIEquiv a b) (h2 : ratQIEquiv b c) :
    ratQIEquiv a c := by
  unfold ratQIEquiv at *
  have hbne : b.den ≠ 0 := Int.ne_of_gt b.denPos
  apply GaussInt.smulInt_cancel_left hbne
  calc GaussInt.smulInt b.den (GaussInt.smulInt c.den a.num)
      = GaussInt.smulInt c.den (GaussInt.smulInt b.den a.num) := by
          rw [GaussInt.smulInt_smulInt, GaussInt.smulInt_smulInt, Int.mul_comm]
    _ = GaussInt.smulInt c.den (GaussInt.smulInt a.den b.num) := by rw [h1]
    _ = GaussInt.smulInt a.den (GaussInt.smulInt c.den b.num) := by
          rw [GaussInt.smulInt_smulInt, GaussInt.smulInt_smulInt, Int.mul_comm]
    _ = GaussInt.smulInt a.den (GaussInt.smulInt b.den c.num) := by rw [h2]
    _ = GaussInt.smulInt b.den (GaussInt.smulInt a.den c.num) := by
          rw [GaussInt.smulInt_smulInt, GaussInt.smulInt_smulInt, Int.mul_comm]

instance ratQISetoid : Setoid RatQIRaw where
  r := ratQIEquiv
  iseqv := ⟨ratQIEquiv_refl, ratQIEquiv_symm, ratQIEquiv_trans⟩

/-- Exact Gaussian rational field Q(i) = Quot(Z[i] x Z_{>0}). -/
def RatQI : Type := Quotient ratQISetoid

namespace RatQI

def mk (num : GaussInt) (den : Int) (hden : 0 < den) : RatQI :=
  Quotient.mk ratQISetoid ⟨num, den, hden⟩

def ofGaussInt (a : GaussInt) : RatQI := mk a 1 (by omega)
def zero : RatQI := ofGaussInt 0
def one : RatQI := ofGaussInt 1

def rawAdd (a b : RatQIRaw) : RatQIRaw :=
  ⟨GaussInt.smulInt b.den a.num + GaussInt.smulInt a.den b.num,
   a.den * b.den, Int.mul_pos a.denPos b.denPos⟩

def rawNeg (a : RatQIRaw) : RatQIRaw := ⟨-(a.num), a.den, a.denPos⟩

def rawMul (a b : RatQIRaw) : RatQIRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.denPos b.denPos⟩

def rawConj (a : RatQIRaw) : RatQIRaw := ⟨GaussInt.conj a.num, a.den, a.denPos⟩

def rawInv (a : RatQIRaw) : RatQIRaw :=
  if h : a.num = 0 then ⟨0, 1, by omega⟩
  else ⟨GaussInt.smulInt a.den (GaussInt.conj a.num),
        GaussInt.normSq a.num, GaussInt.normSq_pos_of_ne_zero h⟩

theorem rawAdd_resp {a1 a2 b1 b2 : RatQIRaw}
    (ha : ratQIEquiv a1 a2) (hb : ratQIEquiv b1 b2) :
    ratQIEquiv (rawAdd a1 b1) (rawAdd a2 b2) := by
  unfold ratQIEquiv rawAdd at *
  simp only [GaussInt.smulInt_add, GaussInt.smulInt_smulInt]
  have h1 : GaussInt.smulInt (a2.den * b2.den * b1.den) a1.num =
      GaussInt.smulInt (a1.den * b1.den * b2.den) a2.num := by
    have : GaussInt.smulInt (b1.den * b2.den) (GaussInt.smulInt a2.den a1.num) =
           GaussInt.smulInt (b1.den * b2.den) (GaussInt.smulInt a1.den a2.num) :=
      congrArg (GaussInt.smulInt (b1.den * b2.den)) ha
    simp only [GaussInt.smulInt_smulInt] at this
    have hc1 : b1.den * b2.den * a2.den = a2.den * b2.den * b1.den := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have hc2 : b1.den * b2.den * a1.den = a1.den * b1.den * b2.den := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [hc1, hc2] at this; exact this
  have h2 : GaussInt.smulInt (a2.den * b2.den * a1.den) b1.num =
      GaussInt.smulInt (a1.den * b1.den * a2.den) b2.num := by
    have : GaussInt.smulInt (a1.den * a2.den) (GaussInt.smulInt b2.den b1.num) =
           GaussInt.smulInt (a1.den * a2.den) (GaussInt.smulInt b1.den b2.num) :=
      congrArg (GaussInt.smulInt (a1.den * a2.den)) hb
    simp only [GaussInt.smulInt_smulInt] at this
    have hc1 : a1.den * a2.den * b2.den = a2.den * b2.den * a1.den := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have hc2 : a1.den * a2.den * b1.den = a1.den * b1.den * a2.den := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [hc1, hc2] at this; exact this
  rw [h1, h2]

theorem rawNeg_resp {a b : RatQIRaw} (h : ratQIEquiv a b) :
    ratQIEquiv (rawNeg a) (rawNeg b) := by
  unfold ratQIEquiv rawNeg at *
  apply GaussInt.ext
  · have hre := congrArg GaussInt.re h
    simp only [GaussInt.smulInt_re, GaussInt.neg_re, Int.mul_neg] at *; omega
  · have him := congrArg GaussInt.im h
    simp only [GaussInt.smulInt_im, GaussInt.neg_im, Int.mul_neg] at *; omega

theorem smulInt_zero (k : Int) : GaussInt.smulInt k 0 = 0 := by
  apply GaussInt.ext <;>
    simp only [GaussInt.smulInt_re, GaussInt.smulInt_im, GaussInt.zero_re, GaussInt.zero_im,
      Int.mul_zero]

theorem rawMul_resp {a1 a2 b1 b2 : RatQIRaw}
    (ha : ratQIEquiv a1 a2) (hb : ratQIEquiv b1 b2) :
    ratQIEquiv (rawMul a1 b1) (rawMul a2 b2) := by
  unfold ratQIEquiv rawMul at *
  calc GaussInt.smulInt (a2.den * b2.den) (a1.num * b1.num)
      = GaussInt.smulInt a2.den a1.num * GaussInt.smulInt b2.den b1.num := by
          rw [← GaussInt.smulInt_smulInt, GaussInt.smulInt_mul_right, GaussInt.smulInt_mul_left]
    _ = GaussInt.smulInt a1.den a2.num * GaussInt.smulInt b1.den b2.num := by rw [ha, hb]
    _ = GaussInt.smulInt (a1.den * b1.den) (a2.num * b2.num) := by
          rw [← GaussInt.smulInt_smulInt, GaussInt.smulInt_mul_right, GaussInt.smulInt_mul_left]

theorem rawConj_resp {a b : RatQIRaw} (h : ratQIEquiv a b) :
    ratQIEquiv (rawConj a) (rawConj b) := by
  unfold ratQIEquiv rawConj at *
  rw [← GaussInt.conj_smulInt, ← GaussInt.conj_smulInt, h]

theorem rawInv_resp {a b : RatQIRaw} (h : ratQIEquiv a b) :
    ratQIEquiv (rawInv a) (rawInv b) := by
  unfold rawInv
  have hzero_iff : a.num = 0 ↔ b.num = 0 := by
    constructor
    · intro ha0
      have : GaussInt.smulInt a.den b.num = GaussInt.smulInt a.den 0 := by
        rw [← h, ha0, smulInt_zero, smulInt_zero]
      exact GaussInt.smulInt_cancel_left (Int.ne_of_gt a.denPos) this
    · intro hb0
      have : GaussInt.smulInt b.den a.num = GaussInt.smulInt b.den 0 := by
        rw [h, hb0, smulInt_zero, smulInt_zero]
      exact GaussInt.smulInt_cancel_left (Int.ne_of_gt b.denPos) this
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := hzero_iff.mp ha0
    simp only [ha0, hb0, dite_true]; rfl
  · have hb0 : b.num ≠ 0 := fun hb => ha0 (hzero_iff.mpr hb)
    simp only [ha0, hb0, dite_false]
    unfold ratQIEquiv at *
    have hmul : GaussInt.conj a.num * GaussInt.conj b.num * GaussInt.smulInt b.den a.num =
        GaussInt.conj a.num * GaussInt.conj b.num * GaussInt.smulInt a.den b.num :=
      congrArg (fun z => GaussInt.conj a.num * GaussInt.conj b.num * z) h
    have hlhs : GaussInt.conj a.num * GaussInt.conj b.num * GaussInt.smulInt b.den a.num =
        GaussInt.smulInt (GaussInt.normSq a.num) (GaussInt.smulInt b.den (GaussInt.conj b.num)) := by
      rw [← GaussInt.smulInt_mul_right]
      have : GaussInt.conj a.num * GaussInt.conj b.num * a.num =
          GaussInt.conj a.num * a.num * GaussInt.conj b.num := by
        rw [GaussInt.mul_assoc, GaussInt.mul_comm (GaussInt.conj b.num) a.num, ← GaussInt.mul_assoc]
      rw [this, GaussInt.conj_mul_self, ← GaussInt.smulInt_eq_ofInt_mul,
        GaussInt.smulInt_smulInt, GaussInt.smulInt_smulInt, Int.mul_comm]
    have hrhs : GaussInt.conj a.num * GaussInt.conj b.num * GaussInt.smulInt a.den b.num =
        GaussInt.smulInt (GaussInt.normSq b.num) (GaussInt.smulInt a.den (GaussInt.conj a.num)) := by
      rw [← GaussInt.smulInt_mul_right]
      have : GaussInt.conj a.num * GaussInt.conj b.num * b.num =
          GaussInt.conj b.num * b.num * GaussInt.conj a.num := by
        rw [GaussInt.mul_assoc, GaussInt.mul_comm (GaussInt.conj a.num) (GaussInt.conj b.num * b.num)]
      rw [this, GaussInt.conj_mul_self, ← GaussInt.smulInt_eq_ofInt_mul,
        GaussInt.smulInt_smulInt, GaussInt.smulInt_smulInt, Int.mul_comm]
    rw [hlhs, hrhs] at hmul
    exact hmul.symm

def add : RatQI → RatQI → RatQI :=
  Quotient.lift₂ (fun a b => Quotient.mk ratQISetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_resp ha hb))

def neg : RatQI → RatQI :=
  Quotient.lift (fun a => Quotient.mk ratQISetoid (rawNeg a))
    (fun _ _ h => Quotient.sound (rawNeg_resp h))

def sub (a b : RatQI) : RatQI := add a (neg b)

def mul : RatQI → RatQI → RatQI :=
  Quotient.lift₂ (fun a b => Quotient.mk ratQISetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_resp ha hb))

def conj : RatQI → RatQI :=
  Quotient.lift (fun a => Quotient.mk ratQISetoid (rawConj a))
    (fun _ _ h => Quotient.sound (rawConj_resp h))

def inv : RatQI → RatQI :=
  Quotient.lift (fun a => Quotient.mk ratQISetoid (rawInv a))
    (fun _ _ h => Quotient.sound (rawInv_resp h))

theorem add_comm (a b : RatQI) : add a b = add b a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawAdd
  simp only [GaussInt.smulInt_add, GaussInt.smulInt_smulInt, GaussInt.add_comm]
  have h1 : y.den * x.den * y.den = x.den * y.den * y.den := by simp only [Int.mul_comm]
  have h2 : y.den * x.den * x.den = x.den * y.den * x.den := by simp only [Int.mul_comm]
  rw [h1, h2]

theorem add_assoc (a b c : RatQI) : add (add a b) c = add a (add b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawAdd
  simp only [GaussInt.smulInt_add, GaussInt.smulInt_smulInt, GaussInt.add_assoc]
  have e1 : x.den * (y.den * z.den) * (z.den * y.den) = x.den * y.den * z.den * (y.den * z.den) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have e2 : x.den * (y.den * z.den) * (z.den * x.den) = x.den * y.den * z.den * (x.den * z.den) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have e3 : x.den * (y.den * z.den) * (x.den * y.den) = x.den * y.den * z.den * (x.den * y.den) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, e3]

theorem zero_add (a : RatQI) : add zero a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawAdd
  apply GaussInt.ext <;>
    simp only [GaussInt.smulInt_re, GaussInt.smulInt_im, GaussInt.add_re, GaussInt.add_im,
      GaussInt.zero_re, GaussInt.zero_im, Int.mul_zero, Int.zero_add, Int.one_mul]

theorem add_zero (a : RatQI) : add a zero = a := by
  rw [add_comm]; exact zero_add a

theorem add_neg (a : RatQI) : add a (neg a) = zero := by
  refine Quotient.inductionOn a (fun x => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawAdd rawNeg
  apply GaussInt.ext <;>
    simp only [GaussInt.smulInt_re, GaussInt.smulInt_im, GaussInt.add_re, GaussInt.add_im,
      GaussInt.neg_re, GaussInt.neg_im, GaussInt.zero_re, GaussInt.zero_im,
      Int.mul_neg, Int.mul_zero, Int.one_mul] <;> omega

theorem mul_comm (a b : RatQI) : mul a b = mul b a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawMul; dsimp only
  rw [GaussInt.mul_comm x.num y.num, Int.mul_comm x.den y.den]

theorem mul_assoc (a b c : RatQI) : mul (mul a b) c = mul a (mul b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawMul; dsimp only
  rw [GaussInt.mul_assoc, Int.mul_assoc]

theorem one_mul (a : RatQI) : mul one a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawMul; dsimp only
  rw [GaussInt.one_mul, Int.one_mul]

theorem mul_one (a : RatQI) : mul a one = a := by
  rw [mul_comm]; exact one_mul a

theorem zero_mul (a : RatQI) : mul zero a = zero := by
  refine Quotient.inductionOn a (fun x => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawMul; dsimp only
  rw [GaussInt.zero_mul, smulInt_zero, smulInt_zero]

theorem mul_zero (a : RatQI) : mul a zero = zero := by
  rw [mul_comm]; exact zero_mul a

theorem mul_add (a b c : RatQI) : mul a (add b c) = add (mul a b) (mul a c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawMul rawAdd; dsimp only
  rw [GaussInt.mul_add, GaussInt.smulInt_add, GaussInt.smulInt_add,
    ← GaussInt.smulInt_mul_right, ← GaussInt.smulInt_mul_right,
    GaussInt.smulInt_smulInt, GaussInt.smulInt_smulInt,
    GaussInt.smulInt_smulInt, GaussInt.smulInt_smulInt]
  have e1 : x.den * y.den * (x.den * z.den) * z.den = x.den * (y.den * z.den) * (x.den * z.den) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have e2 : x.den * y.den * (x.den * z.den) * y.den = x.den * (y.den * z.den) * (x.den * y.den) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2]

theorem add_mul (a b c : RatQI) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem conj_conj (a : RatQI) : conj (conj a) = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawConj; rw [GaussInt.conj_conj]

theorem conj_add (a b : RatQI) : conj (add a b) = add (conj a) (conj b) := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawConj rawAdd
  rw [GaussInt.conj_add, GaussInt.conj_smulInt, GaussInt.conj_smulInt]

theorem conj_mul (a b : RatQI) : conj (mul a b) = mul (conj a) (conj b) := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound (show ratQIEquiv _ _ from ?_))
  unfold ratQIEquiv rawConj rawMul
  rw [GaussInt.conj_mul]

theorem conj_one : conj one = one := rfl

theorem one_ne_zero : one ≠ zero := by
  intro h
  have heq : ratQIEquiv ⟨1, 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h
  have hre := congrArg GaussInt.re heq
  simp only [GaussInt.smulInt_re, GaussInt.one_re, GaussInt.zero_re] at hre
  omega

theorem mul_inv_cancel (a : RatQI) (ha : a ≠ zero) : mul a (inv a) = one := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound (show ratQIEquiv _ _ from ?_)) ha
  have hxne : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    show ratQIEquiv _ _
    unfold ratQIEquiv
    rw [h0, smulInt_zero, smulInt_zero]
  unfold rawInv
  simp only [hxne, dite_false]
  unfold ratQIEquiv rawMul
  rw [← GaussInt.smulInt_mul_right, GaussInt.mul_conj_self, GaussInt.smulInt_smulInt, Int.one_mul]
  apply GaussInt.ext <;>
    simp only [GaussInt.smulInt_re, GaussInt.smulInt_im, GaussInt.ofInt,
      GaussInt.one_re, GaussInt.one_im, Int.mul_one, Int.mul_zero]

end RatQI

instance : SimpleStarField RatQI where
  zero := RatQI.zero
  one := RatQI.one
  add := RatQI.add
  sub := RatQI.sub
  neg := RatQI.neg
  mul := RatQI.mul
  conj := RatQI.conj
  inv := RatQI.inv
  add_comm := RatQI.add_comm
  add_assoc := RatQI.add_assoc
  zero_add := RatQI.zero_add
  add_zero := RatQI.add_zero
  add_neg := RatQI.add_neg
  sub_eq := fun _ _ => rfl
  mul_comm := RatQI.mul_comm
  mul_assoc := RatQI.mul_assoc
  one_mul := RatQI.one_mul
  mul_one := RatQI.mul_one
  zero_mul := RatQI.zero_mul
  mul_zero := RatQI.mul_zero
  mul_add := RatQI.mul_add
  add_mul := RatQI.add_mul
  conj_conj := RatQI.conj_conj
  conj_add := RatQI.conj_add
  conj_mul := RatQI.conj_mul
  conj_one := RatQI.conj_one
  one_ne_zero := RatQI.one_ne_zero
  mul_inv_cancel := RatQI.mul_inv_cancel

/-! ### Generic Matrix Algebra over any `StarCommRing F` -/

section GenericMatrix

variable {F : Type} [R : StarCommRing F]

theorem neg_eq_zero_of_add_eq {a b : F} (h : R.add a b = R.zero) : R.neg a = b := by
  calc R.neg a = R.add (R.neg a) R.zero := (R.add_zero _).symm
    _ = R.add (R.neg a) (R.add a b) := by rw [h]
    _ = R.add (R.add (R.neg a) a) b := (R.add_assoc _ _ _).symm
    _ = R.add (R.add a (R.neg a)) b := by rw [R.add_comm (R.neg a) a]
    _ = R.add R.zero b := by rw [R.add_neg]
    _ = b := R.zero_add _

theorem ring_neg_zero : R.neg R.zero = R.zero :=
  neg_eq_zero_of_add_eq (R.zero_add R.zero)

theorem ring_neg_neg (a : F) : R.neg (R.neg a) = a :=
  neg_eq_zero_of_add_eq (by rw [R.add_comm]; exact R.add_neg a)

theorem ring_neg_add (a b : F) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply neg_eq_zero_of_add_eq
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
          rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a),
            R.add_assoc (R.neg a) b, ← R.add_assoc a]
    _ = R.add R.zero R.zero := by rw [R.add_neg, R.add_neg]
    _ = R.zero := R.zero_add _

theorem ring_mul_neg (a b : F) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  symm
  apply neg_eq_zero_of_add_eq
  rw [← R.mul_add, R.add_neg, R.mul_zero]

theorem ring_neg_mul (a b : F) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

theorem ring_sub_self (a : F) : R.sub a a = R.zero := by
  rw [R.sub_eq, R.add_neg]

theorem ring_mul_sub (a b c : F) : R.mul a (R.sub b c) = R.sub (R.mul a b) (R.mul a c) := by
  rw [R.sub_eq, R.sub_eq, R.mul_add, ring_mul_neg]

theorem ring_sub_mul (a b c : F) : R.mul (R.sub a b) c = R.sub (R.mul a c) (R.mul b c) := by
  rw [R.sub_eq, R.sub_eq, R.add_mul, ring_neg_mul]

def finSumF : {n : Nat} → (Fin n → F) → F
  | 0, _ => R.zero
  | n + 1, f => R.add (finSumF (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSumF_congr {n : Nat} (f g : Fin n → F) (h : ∀ i, f i = g i) :
    finSumF f = finSumF g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumF]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h _]

theorem finSumF_zero {n : Nat} : finSumF (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumF, ih, R.add_zero]

theorem finSumF_add {n : Nat} (f g : Fin n → F) :
    finSumF (fun i => R.add (f i) (g i)) = R.add (finSumF f) (finSumF g) := by
  induction n with
  | zero => simp only [finSumF, R.add_zero]
  | succ k ih =>
    simp only [finSumF]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [R.add_assoc, ← R.add_assoc (finSumF (fun i : Fin k => g i.castSucc)),
      R.add_comm (finSumF (fun i : Fin k => g i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩),
      R.add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← R.add_assoc]

theorem finSumF_neg {n : Nat} (f : Fin n → F) :
    finSumF (fun i => R.neg (f i)) = R.neg (finSumF f) := by
  induction n with
  | zero => exact ring_neg_zero.symm
  | succ k ih =>
    simp only [finSumF]
    rw [ih (fun i => f i.castSucc), ring_neg_add]

theorem finSumF_sub {n : Nat} (f g : Fin n → F) :
    finSumF (fun i => R.sub (f i) (g i)) = R.sub (finSumF f) (finSumF g) := by
  exact Eq.trans
    (finSumF_congr _ (fun i => R.add (f i) (R.neg (g i))) (fun i => R.sub_eq _ _))
    (by rw [finSumF_add, finSumF_neg, R.sub_eq])

theorem finSumF_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSumF (fun i => R.mul c (f i)) = R.mul c (finSumF f) := by
  induction n with
  | zero => simp only [finSumF, R.mul_zero]
  | succ k ih =>
    simp only [finSumF]
    rw [ih (fun i => f i.castSucc), R.mul_add]

theorem finSumF_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSumF (fun i => R.mul (f i) c) = R.mul (finSumF f) c := by
  induction n with
  | zero => simp only [finSumF, R.zero_mul]
  | succ k ih =>
    simp only [finSumF]
    rw [ih (fun i => f i.castSucc), R.add_mul]

theorem finSumF_comm {m n : Nat} (f : Fin m → Fin n → F) :
    finSumF (fun i => finSumF (fun j => f i j)) =
      finSumF (fun j => finSumF (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumF]
    symm; exact finSumF_zero
  | succ k ih =>
    simp only [finSumF]
    rw [ih (fun i j => f i.castSucc j), ← finSumF_add]

theorem finSumF_single {n : Nat} (j : Fin n) (v : F) :
    finSumF (fun i : Fin n => if i = j then v else R.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSumF]
    have hjlt := j.isLt
    by_cases hjk : j.val < k
    · have hj_ne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq; have hval : k = j.val := congrArg Fin.val heq; omega
      simp only [hj_ne, ite_false, R.add_zero]
      let j' : Fin k := ⟨j.val, hjk⟩
      have hcongr : (fun i : Fin k => if i.castSucc = j then v else R.zero) =
          (fun i : Fin k => if i = j' then v else R.zero) := by
        funext i
        by_cases h : i = j'
        · subst h
          have heq : Fin.castSucc j' = j := Fin.ext rfl
          simp only [heq, ite_true]
        · have hne : Fin.castSucc i ≠ j := by
            intro heq; apply h
            have hval : (Fin.castSucc i).val = j.val := congrArg Fin.val heq
            exact Fin.ext hval
          simp only [hne, h, ite_false]
      rw [hcongr]; exact ih j'
    · have hj_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j :=
        Fin.ext (show k = j.val by omega)
      simp only [hj_eq, ite_true]
      have hzero : finSumF (fun i : Fin k => if i.castSucc = j then v else R.zero) = R.zero :=
        Eq.trans
          (finSumF_congr _ (fun _ => R.zero) fun i => by
            have hilt := i.isLt
            have hne : i.castSucc ≠ j := by
              intro heq; have hval : i.val = j.val := congrArg Fin.val heq; omega
            simp only [hne, ite_false])
          finSumF_zero
      rw [hzero, R.zero_add]

abbrev Mat (F : Type) (m n : Nat) := Fin m → Fin n → F

def matZero (F : Type) [StarCommRing F] (m n : Nat) : Mat F m n := fun _ _ => StarCommRing.zero
def matId (F : Type) [StarCommRing F] (n : Nat) : Mat F n n :=
  fun i j => if i = j then StarCommRing.one else StarCommRing.zero
def matAdd {m n : Nat} (A B : Mat F m n) : Mat F m n := fun i j => R.add (A i j) (B i j)
def matSub {m n : Nat} (A B : Mat F m n) : Mat F m n := fun i j => R.sub (A i j) (B i j)
def matNeg {m n : Nat} (A : Mat F m n) : Mat F m n := fun i j => R.neg (A i j)
def matMul {m k n : Nat} (A : Mat F m k) (B : Mat F k n) : Mat F m n :=
  fun i j => finSumF (fun t => R.mul (A i t) (B t j))

theorem matAdd_comm {m n : Nat} (A B : Mat F m n) : matAdd A B = matAdd B A := by
  funext i j; exact R.add_comm _ _

theorem matAdd_assoc {m n : Nat} (A B C : Mat F m n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact R.add_assoc _ _ _

theorem matZero_add {m n : Nat} (A : Mat F m n) : matAdd (matZero F m n) A = A := by
  funext i j; exact R.zero_add _

theorem matAdd_zero {m n : Nat} (A : Mat F m n) : matAdd A (matZero F m n) = A := by
  funext i j; exact R.add_zero _

theorem matSub_self {m n : Nat} (A : Mat F m n) : matSub A A = matZero F m n := by
  funext i j; exact ring_sub_self _

theorem matSub_eq_add_neg {m n : Nat} (A B : Mat F m n) : matSub A B = matAdd A (matNeg B) := by
  funext i j; exact R.sub_eq _ _

theorem matMul_assoc {m k p n : Nat} (A : Mat F m k) (B : Mat F k p) (C : Mat F p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSumF (fun t => R.mul (finSumF (fun s => R.mul (A i s) (B s t))) (C t j))
      = finSumF (fun t => finSumF (fun s => R.mul (R.mul (A i s) (B s t)) (C t j))) :=
          finSumF_congr _ _ (fun t => (finSumF_mul_right _ _).symm)
    _ = finSumF (fun s => finSumF (fun t => R.mul (R.mul (A i s) (B s t)) (C t j))) :=
          finSumF_comm _
    _ = finSumF (fun s => R.mul (A i s) (finSumF (fun t => R.mul (B s t) (C t j)))) := by
          apply finSumF_congr; intro s
          rw [← finSumF_mul_left]
          exact finSumF_congr _ _ (fun t => R.mul_assoc _ _ _)

theorem matMul_id_left {m n : Nat} (A : Mat F m n) : matMul (matId F m) A = A := by
  funext i j
  simp only [matMul, matId]
  exact Eq.trans
    (finSumF_congr _ (fun t : Fin m => if t = i then A i j else R.zero) fun t => by
      by_cases h : i = t
      · subst h; simp only [ite_true, R.one_mul]
      · have h' : t ≠ i := fun heq => h heq.symm
        simp only [h, h', ite_false, R.zero_mul])
    (finSumF_single i (A i j))

theorem matMul_id_right {m n : Nat} (A : Mat F m n) : matMul A (matId F n) = A := by
  funext i j
  simp only [matMul, matId]
  exact Eq.trans
    (finSumF_congr _ (fun t : Fin n => if t = j then A i j else R.zero) fun t => by
      by_cases h : t = j
      · subst h; simp only [ite_true, R.mul_one]
      · simp only [h, ite_false, R.mul_zero])
    (finSumF_single j (A i j))

theorem matMul_zero_left {m k n : Nat} (B : Mat F k n) :
    matMul (matZero F m k) B = matZero F m n := by
  funext i j
  simp only [matMul, matZero]
  exact Eq.trans (finSumF_congr _ (fun _ => R.zero) (fun t => R.zero_mul _)) finSumF_zero

theorem matMul_zero_right {m k n : Nat} (A : Mat F m k) :
    matMul A (matZero F k n) = matZero F m n := by
  funext i j
  simp only [matMul, matZero]
  exact Eq.trans (finSumF_congr _ (fun _ => R.zero) (fun t => R.mul_zero _)) finSumF_zero

theorem matMul_add_left {m k n : Nat} (A : Mat F m k) (B C : Mat F k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matAdd]
  rw [← finSumF_add]; apply finSumF_congr; intro t; exact R.mul_add _ _ _

theorem matMul_add_right {m k n : Nat} (A B : Mat F m k) (C : Mat F k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matAdd]
  rw [← finSumF_add]; apply finSumF_congr; intro t; exact R.add_mul _ _ _

theorem matMul_sub_left {m k n : Nat} (A : Mat F m k) (B C : Mat F k n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matSub]
  rw [← finSumF_sub]; apply finSumF_congr; intro t; exact ring_mul_sub _ _ _

theorem matMul_sub_right {m k n : Nat} (A B : Mat F m k) (C : Mat F k n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matSub]
  rw [← finSumF_sub]; apply finSumF_congr; intro t; exact ring_sub_mul _ _ _

theorem matMul_neg_left {m k n : Nat} (A : Mat F m k) (B : Mat F k n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; simp only [matMul, matNeg]
  rw [← finSumF_neg]; apply finSumF_congr; intro t; exact ring_neg_mul _ _

theorem matMul_neg_right {m k n : Nat} (A : Mat F m k) (B : Mat F k n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; simp only [matMul, matNeg]
  rw [← finSumF_neg]; apply finSumF_congr; intro t; exact ring_mul_neg _ _

/-! ### Part A.6: Universal All-(nA, nC, nD) 3-Block Singular Schur Associator -/

structure Block2Mat (F : Type) (nC nD : Nat) where
  TL : Mat F nC nC
  TR : Mat F nC nD
  BL : Mat F nD nC
  BR : Mat F nD nD

structure RowBlock2 (F : Type) (nA nC nD : Nat) where
  L : Mat F nA nC
  R : Mat F nA nD

structure ColBlock2 (F : Type) (nC nD nA : Nat) where
  T : Mat F nC nA
  B : Mat F nD nA

structure Block3Mat (F : Type) (nA nC nD : Nat) where
  AA : Mat F nA nA
  AC : Mat F nA nC
  AD : Mat F nA nD
  CA : Mat F nC nA
  CC : Mat F nC nC
  CD : Mat F nC nD
  DA : Mat F nD nA
  DC : Mat F nD nC
  DD : Mat F nD nD

def block2Mul {nC nD : Nat} (X Y : Block2Mat F nC nD) : Block2Mat F nC nD where
  TL := matAdd (matMul X.TL Y.TL) (matMul X.TR Y.BL)
  TR := matAdd (matMul X.TL Y.TR) (matMul X.TR Y.BR)
  BL := matAdd (matMul X.BL Y.TL) (matMul X.BR Y.BL)
  BR := matAdd (matMul X.BL Y.TR) (matMul X.BR Y.BR)

def block2Sub {nC nD : Nat} (X Y : Block2Mat F nC nD) : Block2Mat F nC nD where
  TL := matSub X.TL Y.TL
  TR := matSub X.TR Y.TR
  BL := matSub X.BL Y.BL
  BR := matSub X.BR Y.BR

def rowBlock2Mul {nA nC nD : Nat} (X : RowBlock2 F nA nC nD) (Y : Block2Mat F nC nD) :
    RowBlock2 F nA nC nD where
  L := matAdd (matMul X.L Y.TL) (matMul X.R Y.BL)
  R := matAdd (matMul X.L Y.TR) (matMul X.R Y.BR)

def colBlock2Mul {nC nD nA : Nat} (X : Block2Mat F nC nD) (Y : ColBlock2 F nC nD nA) :
    ColBlock2 F nC nD nA where
  T := matAdd (matMul X.TL Y.T) (matMul X.TR Y.B)
  B := matAdd (matMul X.BL Y.T) (matMul X.BR Y.B)

def rowColMul {nA nC nD : Nat} (X : RowBlock2 F nA nC nD) (Y : ColBlock2 F nC nD nA) :
    Mat F nA nA :=
  matAdd (matMul X.L Y.T) (matMul X.R Y.B)

theorem ring_add_four (a b c d : F) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
    R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

theorem ring_five (x c d e : F) :
    R.add x (R.add c (R.add d e)) = R.add d (R.add x (R.add c e)) := by
  rw [← R.add_assoc c d e, R.add_comm c d, R.add_assoc d c e,
    ← R.add_assoc x d, R.add_comm x d, R.add_assoc]

theorem matAdd_sub_comm {m n : Nat} (A B C D : Mat F m n) :
    matAdd (matSub A B) (matSub C D) = matSub (matAdd A C) (matAdd B D) := by
  funext i j; simp only [matAdd, matSub]
  rw [R.sub_eq, R.sub_eq, R.sub_eq, ring_neg_add]
  exact ring_add_four _ _ _ _

theorem rowBlock2Mul_assoc {nA nC nD : Nat} (X : RowBlock2 F nA nC nD)
    (Y Z : Block2Mat F nC nD) :
    rowBlock2Mul (rowBlock2Mul X Y) Z = rowBlock2Mul X (block2Mul Y Z) := by
  unfold rowBlock2Mul block2Mul
  congr 1 <;> (
    rw [matMul_add_right, matMul_add_right, matMul_add_left, matMul_add_left]
    simp only [matMul_assoc]
    funext i j; simp only [matAdd]; exact ring_add_four _ _ _ _)

theorem rowColMul_block2_left {nA nC nD : Nat} (X : RowBlock2 F nA nC nD)
    (Y : Block2Mat F nC nD) (Z : ColBlock2 F nC nD nA) :
    rowColMul (rowBlock2Mul X Y) Z = rowColMul X (colBlock2Mul Y Z) := by
  unfold rowColMul rowBlock2Mul colBlock2Mul
  rw [matMul_add_right, matMul_add_right, matMul_add_left, matMul_add_left]
  simp only [matMul_assoc]
  funext i j; simp only [matAdd]; exact ring_add_four _ _ _ _

theorem block2Mul_assoc {nC nD : Nat} (A B C : Block2Mat F nC nD) :
    block2Mul (block2Mul A B) C = block2Mul A (block2Mul B C) := by
  unfold block2Mul
  congr 1 <;> (
    rw [matMul_add_right, matMul_add_right, matMul_add_left, matMul_add_left]
    simp only [matMul_assoc]
    funext i j; simp only [matAdd]; exact ring_add_four _ _ _ _)

theorem colBlock2Mul_assoc {nC nD nA : Nat} (A B : Block2Mat F nC nD)
    (C : ColBlock2 F nC nD nA) :
    colBlock2Mul A (colBlock2Mul B C) = colBlock2Mul (block2Mul A B) C := by
  unfold colBlock2Mul block2Mul
  congr 1 <;> (
    rw [matMul_add_right, matMul_add_right, matMul_add_left, matMul_add_left]
    simp only [matMul_assoc]
    funext i j; simp only [matAdd]; exact (ring_add_four _ _ _ _).symm)

theorem rowColMul_block2Sub {nA nC nD : Nat} (X : RowBlock2 F nA nC nD)
    (Y1 Y2 : Block2Mat F nC nD) (Z : ColBlock2 F nC nD nA) :
    rowColMul (rowBlock2Mul X (block2Sub Y1 Y2)) Z =
      matSub (rowColMul (rowBlock2Mul X Y1) Z) (rowColMul (rowBlock2Mul X Y2) Z) := by
  unfold rowColMul rowBlock2Mul block2Sub; dsimp only
  rw [matMul_sub_left, matMul_sub_left, matMul_sub_left, matMul_sub_left,
    matAdd_sub_comm, matAdd_sub_comm, matMul_sub_right, matMul_sub_right, matAdd_sub_comm]

/-- Combined hidden block M_BB = [[CC, CD], [DC, DD]]. -/
def blockBB {nA nC nD : Nat} (M : Block3Mat F nA nC nD) : Block2Mat F nC nD :=
  ⟨M.CC, M.CD, M.DC, M.DD⟩

def blockAB {nA nC nD : Nat} (M : Block3Mat F nA nC nD) : RowBlock2 F nA nC nD :=
  ⟨M.AC, M.AD⟩

def blockBA {nA nC nD : Nat} (M : Block3Mat F nA nC nD) : ColBlock2 F nC nD nA :=
  ⟨M.CA, M.DA⟩

/-- Intermediate Schur complement C' = CC - CD * D^+ * DC. -/
def schurC {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Mat F nC nC :=
  matSub M.CC (matMul M.CD (matMul Dp M.DC))

/-- Nested generalized Schur complement ((M / D) / C). -/
def nestedSchur {nA nC nD : Nat} (M : Block3Mat F nA nC nD)
    (Dp : Mat F nD nD) (Cpp : Mat F nC nC) : Mat F nA nA :=
  let Ap := matSub M.AA (matMul M.AD (matMul Dp M.DA))
  let BACp := matSub M.AC (matMul M.AD (matMul Dp M.DC))
  let BCAp := matSub M.CA (matMul M.CD (matMul Dp M.DA))
  matSub Ap (matMul BACp (matMul Cpp BCAp))

/-- Joint generalized Schur complement M / (C | D). -/
def jointSchur {nA nC nD : Nat} (M : Block3Mat F nA nC nD)
    (BBp : Block2Mat F nC nD) : Mat F nA nA :=
  matSub M.AA (rowColMul (rowBlock2Mul (blockAB M) BBp) (blockBA M))

/-- The Generalized Schur Associator Omega(M; D, C) = ((M / D) / C) - (M / (C | D)). -/
def schurAssociator {nA nC nD : Nat} (M : Block3Mat F nA nC nD)
    (Dp : Mat F nD nD) (Cpp : Mat F nC nC) (BBp : Block2Mat F nC nD) : Mat F nA nA :=
  matSub (nestedSchur M Dp Cpp) (jointSchur M BBp)

/-- Banachiewicz-Schur block inverse X_BS. -/
def banachiewiczInv {nA nC nD : Nat} (M : Block3Mat F nA nC nD)
    (Dp : Mat F nD nD) (Cpp : Mat F nC nC) : Block2Mat F nC nD where
  TL := Cpp
  TR := matNeg (matMul Cpp (matMul M.CD Dp))
  BL := matNeg (matMul Dp (matMul M.DC Cpp))
  BR := matAdd Dp (matMul Dp (matMul M.DC (matMul Cpp (matMul M.CD Dp))))

/-- Unit upper/lower triangular L, L^-1, R, R^-1 factors. -/
def triL {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Block2Mat F nC nD :=
  ⟨matId F nC, matNeg (matMul M.CD Dp), matZero F nD nC, matId F nD⟩

def triLInv {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Block2Mat F nC nD :=
  ⟨matId F nC, matMul M.CD Dp, matZero F nD nC, matId F nD⟩

def triR {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Block2Mat F nC nD :=
  ⟨matId F nC, matZero F nC nD, matNeg (matMul Dp M.DC), matId F nD⟩

def triRInv {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Block2Mat F nC nD :=
  ⟨matId F nC, matZero F nC nD, matMul Dp M.DC, matId F nD⟩

/-- Right & left dark-mode cross-coupling matrices U = M_CD (I - D^+ M_DD) and V = (I - M_DD D^+) M_DC. -/
def darkCrossU {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Mat F nC nD :=
  matMul M.CD (matSub (matId F nD) (matMul Dp M.DD))

def darkCrossV {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Mat F nD nC :=
  matMul (matSub (matId F nD) (matMul M.DD Dp)) M.DC

def DarkCrossZero {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) : Prop :=
  darkCrossU M Dp = matZero F nC nD ∧ darkCrossV M Dp = matZero F nD nC

theorem triLInv_mul_triL {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) :
    block2Mul (triLInv M Dp) (triL M Dp) =
      ⟨matId F nC, matZero F nC nD, matZero F nD nC, matId F nD⟩ := by
  unfold block2Mul triLInv triL
  congr 1
  · rw [matMul_id_left, matMul_zero_right, matAdd_zero]
  · rw [matMul_id_left, matMul_id_right]
    funext i j; simp only [matAdd, matNeg, matZero]; rw [R.add_comm]; exact R.add_neg _
  · rw [matMul_zero_left, matMul_id_left, matAdd_zero]
  · rw [matMul_zero_left, matMul_id_left, matZero_add]

theorem triR_mul_triRInv {nA nC nD : Nat} (M : Block3Mat F nA nC nD) (Dp : Mat F nD nD) :
    block2Mul (triR M Dp) (triRInv M Dp) =
      ⟨matId F nC, matZero F nC nD, matZero F nD nC, matId F nD⟩ := by
  unfold block2Mul triR triRInv
  congr 1
  · rw [matMul_id_left, matMul_zero_left, matAdd_zero]
  · rw [matMul_zero_right, matMul_zero_left, matAdd_zero]
  · rw [matMul_id_right, matMul_id_left]
    funext i j; simp only [matAdd, matNeg, matZero]; rw [R.add_comm]; exact R.add_neg _
  · rw [matMul_zero_right, matMul_id_left, matZero_add]

/-- Exact algebraic identity: nested elimination ((M/D)/C) ALWAYS equals M_AA - M_AB X_BS M_BA. -/
theorem nested_schur_eq_banachiewicz {nA nC nD : Nat} (M : Block3Mat F nA nC nD)
    (Dp : Mat F nD nD) (Cpp : Mat F nC nC) :
    nestedSchur M Dp Cpp =
      matSub M.AA (rowColMul (rowBlock2Mul (blockAB M) (banachiewiczInv M Dp Cpp)) (blockBA M)) := by
  unfold nestedSchur rowColMul rowBlock2Mul blockAB blockBA banachiewiczInv; dsimp only
  funext i j
  simp only [matSub, matAdd]
  -- Expand (M.AC - M.AD Dp M.DC) Cpp (M.CA - M.CD Dp M.DA)
  have hexp :
      matMul (matSub M.AC (matMul M.AD (matMul Dp M.DC)))
        (matMul Cpp (matSub M.CA (matMul M.CD (matMul Dp M.DA)))) =
      matAdd
        (matMul (matAdd (matMul M.AC Cpp) (matNeg (matMul M.AD (matMul Dp (matMul M.DC Cpp))))) M.CA)
        (matMul (matAdd (matNeg (matMul M.AC (matMul Cpp (matMul M.CD Dp))))
                        (matMul M.AD (matMul Dp (matMul M.DC (matMul Cpp (matMul M.CD Dp)))))) M.DA) := by
    simp only [matSub_eq_add_neg, matMul_add_right, matMul_add_left,
      matMul_neg_left, matMul_neg_right, matMul_assoc]
    funext r c
    simp only [matAdd, matNeg]
    rw [ring_neg_add, ring_neg_neg]
  have hrow :
      matAdd
        (matMul (matAdd (matMul M.AC Cpp) (matMul M.AD (matNeg (matMul Dp (matMul M.DC Cpp))))) M.CA)
        (matMul (matAdd (matMul M.AC (matNeg (matMul Cpp (matMul M.CD Dp))))
                        (matMul M.AD (matAdd Dp (matMul Dp (matMul M.DC (matMul Cpp (matMul M.CD Dp))))))) M.DA) =
      matAdd (matMul M.AD (matMul Dp M.DA))
        (matMul (matSub M.AC (matMul M.AD (matMul Dp M.DC)))
          (matMul Cpp (matSub M.CA (matMul M.CD (matMul Dp M.DA))))) := by
    simp only [hexp, matMul_neg_right, matMul_neg_left, matMul_add_left,
      matMul_add_right, matMul_assoc]
    funext r c; simp only [matAdd]
    exact ring_five _ _ _ _
  have hrow_ij := congrFun (congrFun hrow i) j
  simp only [matAdd] at hrow_ij
  rw [hrow_ij, R.sub_eq, R.sub_eq, R.sub_eq, ring_neg_add, R.add_assoc]

/-- Exact universal Banachiewicz-Schur Block Defect Identity:
    L * (M_BB - M_BB * X_BS * M_BB) * R = [[0, Q_C * U], [V * P_C, -V * (C')^+ * U]]. -/
theorem banachiewicz_schur_defect_identity {nA nC nD : Nat} (M : Block3Mat F nA nC nD)
    (Dp : Mat F nD nD) (Cpp : Mat F nC nC)
    (hD1 : matMul M.DD (matMul Dp M.DD) = M.DD)
    (hD2 : matMul Dp (matMul M.DD Dp) = Dp)
    (hC1 : matMul (schurC M Dp) (matMul Cpp (schurC M Dp)) = schurC M Dp) :
    let L := triL M Dp
    let Rm := triR M Dp
    let MBB := blockBB M
    let XBS := banachiewiczInv M Dp Cpp
    let U := darkCrossU M Dp
    let V := darkCrossV M Dp
    let Cp := schurC M Dp
    let QC := matSub (matId F nC) (matMul Cp Cpp)
    let PC := matSub (matId F nC) (matMul Cpp Cp)
    block2Mul L (block2Mul (block2Sub MBB (block2Mul MBB (block2Mul XBS MBB))) Rm) =
      ⟨matZero F nC nC, matMul QC U, matMul V PC, matNeg (matMul V (matMul Cpp U))⟩ := by
  intro L Rm MBB XBS U V Cp QC PC
  -- Step 1: L * MBB * Rm = [[Cp, U], [V, M.DD]]
  have hLMR : block2Mul (block2Mul L MBB) Rm = ⟨Cp, U, V, M.DD⟩ := by
    unfold block2Mul L Rm MBB triL triR blockBB Cp U V schurC darkCrossU darkCrossV; dsimp only
    congr 1
    · -- TL: (CC - CD Dp DC) + (CD - CD Dp DD)(-Dp DC) = CC - CD Dp DC
      simp only [matMul_id_left, matMul_id_right, matMul_neg_left, matMul_neg_right,
        matMul_add_right, matMul_assoc]
      rw [← matMul_assoc M.DD Dp M.DC, ← matMul_assoc Dp (matMul M.DD Dp) M.DC, hD2]
      funext i j; simp only [matAdd, matSub, matNeg]
      rw [R.sub_eq, R.add_neg, ring_neg_zero, R.add_zero]
    · -- TR: (CD - CD Dp DD) = U
      simp only [matMul_id_left, matMul_id_right, matMul_zero_right, matMul_neg_left,
        matMul_neg_right, matMul_add_left, matZero_add, matSub_eq_add_neg, matMul_assoc]
    · -- BL: (DC - DD Dp DC) = V
      simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_neg_right,
        matMul_neg_left, matMul_add_right, matZero_add, matSub_eq_add_neg, matMul_assoc]
    · -- BR: M.DD
      simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
        matZero_add]
  -- Step 2: XBS = Rm * diag(Cpp, Dp) * L
  let diagInv : Block2Mat F nC nD := ⟨Cpp, matZero F nC nD, matZero F nD nC, Dp⟩
  have hXBS : XBS = block2Mul Rm (block2Mul diagInv L) := by
    unfold XBS banachiewiczInv block2Mul Rm diagInv L triR triL; dsimp only
    congr 1
    · simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matAdd_zero]
    · simp only [matMul_id_left, matMul_zero_left, matAdd_zero, matMul_neg_right]
    · simp only [matMul_id_right, matMul_zero_right, matAdd_zero, matMul_neg_left, matMul_assoc]
    · simp only [matMul_id_left, matMul_id_right, matMul_zero_left,
        matAdd_zero, matMul_neg_left, matMul_neg_right, matMul_assoc]
      funext i j; simp only [matAdd, matNeg, matZero]
      rw [ring_neg_neg, ring_neg_zero, R.zero_add, R.add_comm]
  -- Step 3: Dp * V = 0 and U * Dp = 0
  have hDpV : matMul Dp V = matZero F nD nC := by
    unfold V darkCrossV
    rw [← matMul_assoc, matMul_sub_left, matMul_id_right, hD2,
      matSub_self, matMul_zero_left]
  have hUDp : matMul U Dp = matZero F nC nD := by
    unfold U darkCrossU
    rw [matMul_assoc, matMul_sub_right, matMul_id_left, matMul_assoc, hD2,
      matSub_self, matMul_zero_right]
  -- Step 4: L * (MBB * XBS * MBB) * Rm = (L * MBB * Rm) * diagInv * (L * MBB * Rm)
  have hLsubR : block2Mul L (block2Mul (block2Sub MBB (block2Mul MBB (block2Mul XBS MBB))) Rm) =
      block2Sub (block2Mul (block2Mul L MBB) Rm)
                (block2Mul (block2Mul (block2Mul L MBB) Rm)
                           (block2Mul diagInv (block2Mul (block2Mul L MBB) Rm))) := by
    have hprod : block2Mul (block2Mul L (block2Mul MBB (block2Mul XBS MBB))) Rm =
        block2Mul (block2Mul (block2Mul L MBB) Rm)
                  (block2Mul diagInv (block2Mul (block2Mul L MBB) Rm)) := by
      rw [hXBS]
      simp only [block2Mul_assoc]
    have hdist : ∀ A B : Block2Mat F nC nD,
        block2Mul L (block2Mul (block2Sub A B) Rm) =
          block2Sub (block2Mul (block2Mul L A) Rm) (block2Mul (block2Mul L B) Rm) := by
      intro A B
      rw [block2Mul_assoc L A Rm, block2Mul_assoc L B Rm]
      unfold block2Mul block2Sub; dsimp only
      congr 1 <;>
        rw [matMul_sub_right, matMul_sub_right, matMul_sub_right, matMul_sub_right,
          matAdd_sub_comm, matAdd_sub_comm, matMul_sub_left, matMul_sub_left, matAdd_sub_comm]
    rw [hdist, hprod]
  rw [hLsubR, hLMR]
  unfold block2Mul block2Sub diagInv QC PC; dsimp only
  congr 1
  · -- TL: Cp - (Cp Cpp Cp + U Dp V) = 0
    rw [matMul_zero_left, matAdd_zero, matMul_zero_left, matZero_add,
      ← matMul_assoc U Dp V, hUDp, matMul_zero_left, matAdd_zero, hC1, matSub_self]
  · -- TR: U - (Cp Cpp U + U Dp M_DD) = (I - Cp Cpp) U
    rw [matMul_zero_left, matAdd_zero, matMul_zero_left, matZero_add,
      ← matMul_assoc U Dp M.DD, hUDp, matMul_zero_left, matAdd_zero,
      matMul_sub_right, matMul_id_left, matMul_assoc]
  · -- BL: V - (V Cpp Cp + M_DD Dp V) = V (I - Cpp Cp)
    rw [matMul_zero_left, matAdd_zero, matMul_zero_left, matZero_add,
      hDpV, matMul_zero_right, matAdd_zero,
      matMul_sub_left, matMul_id_right]
  · -- BR: M_DD - (V Cpp U + M_DD Dp M_DD) = - V Cpp U
    rw [matMul_zero_left, matAdd_zero, matMul_zero_left, matZero_add, hD1]
    funext i j; simp only [matSub, matAdd, matNeg]
    rw [R.sub_eq, ring_neg_add, ← R.add_assoc, R.add_comm (M.DD i j) (R.neg _),
      R.add_assoc, R.add_neg, R.add_zero]

/-- Universal All-(nA, nC, nD) Closed-Form Singular Schur Associator Formula. -/
theorem singular_schur_associator_closed_form {nA nC nD : Nat} (M : Block3Mat F nA nC nD)
    (Dp : Mat F nD nD) (Cpp : Mat F nC nC) (BBp : Block2Mat F nC nD)
    (Y : RowBlock2 F nA nC nD) (Z : ColBlock2 F nC nD nA)
    (hD1 : matMul M.DD (matMul Dp M.DD) = M.DD)
    (hD2 : matMul Dp (matMul M.DD Dp) = Dp)
    (hC1 : matMul (schurC M Dp) (matMul Cpp (schurC M Dp)) = schurC M Dp)
    (hBB1 : block2Mul (blockBB M) (block2Mul BBp (blockBB M)) = blockBB M)
    (hRangeL : blockAB M = rowBlock2Mul Y (blockBB M))
    (hRangeR : blockBA M = colBlock2Mul (blockBB M) Z) :
    let Yt := rowBlock2Mul Y (triLInv M Dp)
    let Zt := colBlock2Mul (triRInv M Dp) Z
    let U := darkCrossU M Dp
    let V := darkCrossV M Dp
    let Cp := schurC M Dp
    let QC := matSub (matId F nC) (matMul Cp Cpp)
    let PC := matSub (matId F nC) (matMul Cpp Cp)
    schurAssociator M Dp Cpp BBp =
      matSub
        (matAdd (matMul Yt.L (matMul (matMul QC U) Zt.B))
                (matMul Yt.R (matMul (matMul V PC) Zt.T)))
        (matMul Yt.R (matMul (matMul V (matMul Cpp U)) Zt.B)) := by
  intro Yt Zt U V Cp QC PC
  unfold schurAssociator jointSchur
  rw [nested_schur_eq_banachiewicz]
  -- (A - X1) - (A - X2) = X2 - X1
  have hsub_cancel : ∀ A X1 X2 : Mat F nA nA,
      matSub (matSub A X1) (matSub A X2) = matSub X2 X1 := by
    intro A X1 X2; funext i j; simp only [matSub]
    rw [R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, ring_neg_add, ring_neg_neg,
      ring_add_four (A i j) (R.neg (X1 i j)) (R.neg (A i j)) (X2 i j),
      R.add_neg, R.zero_add, R.add_comm]
  rw [hsub_cancel]
  -- Rewrite using range inclusion: M_AB = Y * M_BB, M_BA = M_BB * Z
  have hterm1 : rowColMul (rowBlock2Mul (blockAB M) BBp) (blockBA M) =
      rowColMul (rowBlock2Mul Y (blockBB M)) Z := by
    rw [hRangeL, hRangeR, rowBlock2Mul_assoc, ← rowColMul_block2_left, rowBlock2Mul_assoc,
      block2Mul_assoc, hBB1]
  have hterm2 : rowColMul (rowBlock2Mul (blockAB M) (banachiewiczInv M Dp Cpp)) (blockBA M) =
      rowColMul (rowBlock2Mul Y (block2Mul (blockBB M) (block2Mul (banachiewiczInv M Dp Cpp) (blockBB M)))) Z := by
    rw [hRangeL, hRangeR, rowBlock2Mul_assoc, ← rowColMul_block2_left, rowBlock2Mul_assoc,
      block2Mul_assoc]
  rw [hterm1, hterm2, ← rowColMul_block2Sub]
  -- Insert L^{-1} L on the left and R R^{-1} on the right!
  let Δ := block2Sub (blockBB M) (block2Mul (blockBB M) (block2Mul (banachiewiczInv M Dp Cpp) (blockBB M)))
  have hIdL : rowBlock2Mul Y Δ = rowBlock2Mul (rowBlock2Mul Yt (triL M Dp)) Δ := by
    show rowBlock2Mul Y Δ = rowBlock2Mul (rowBlock2Mul (rowBlock2Mul Y (triLInv M Dp)) (triL M Dp)) Δ
    rw [rowBlock2Mul_assoc Y (triLInv M Dp) (triL M Dp), triLInv_mul_triL]
    have hid : rowBlock2Mul Y ⟨matId F nC, matZero F nC nD, matZero F nD nC, matId F nD⟩ = Y := by
      unfold rowBlock2Mul; cases Y; dsimp only; congr 1
      · rw [matMul_id_right, matMul_zero_right, matAdd_zero]
      · rw [matMul_zero_right, matMul_id_right, matZero_add]
    rw [hid]
  have hIdR : colBlock2Mul (triR M Dp) Zt = Z := by
    show colBlock2Mul (triR M Dp) (colBlock2Mul (triRInv M Dp) Z) = Z
    rw [colBlock2Mul_assoc, triR_mul_triRInv]
    unfold colBlock2Mul; cases Z; dsimp only; congr 1
    · rw [matMul_id_left, matMul_zero_left, matAdd_zero]
    · rw [matMul_zero_left, matMul_id_left, matZero_add]
  change rowColMul (rowBlock2Mul Y Δ) Z = _
  rw [hIdL, ← hIdR, ← rowColMul_block2_left, rowBlock2Mul_assoc, rowBlock2Mul_assoc]
  have hdef := banachiewicz_schur_defect_identity M Dp Cpp hD1 hD2 hC1
  change rowColMul (rowBlock2Mul Yt (block2Mul (triL M Dp) (block2Mul Δ (triR M Dp)))) Zt = _
  rw [hdef]
  unfold rowColMul rowBlock2Mul; dsimp only
  rw [matMul_zero_right, matZero_add, matMul_neg_right, matMul_add_right, matMul_neg_left]
  simp only [matMul_assoc]
  funext i j; simp only [matAdd, matSub, matNeg]
  rw [R.sub_eq, R.add_assoc]
  exact (R.add_assoc _ _ _).symm.trans (by
    rw [R.add_comm (matMul Yt.R (matMul V (matMul PC Zt.T)) i j), R.add_assoc])

/-- Universal Vanishing Theorem: whenever `DarkCrossZero` (U = 0 and V = 0) and
    range inclusion hold, the generalized Schur associator vanishes identically across
    all dimensions (nA, nC, nD) and all StarCommRings (including Z[i] and Q(i)). -/
theorem singular_schur_associator_zero_of_no_dark_cross {nA nC nD : Nat}
    (M : Block3Mat F nA nC nD)
    (Dp : Mat F nD nD) (Cpp : Mat F nC nC) (BBp : Block2Mat F nC nD)
    (Y : RowBlock2 F nA nC nD) (Z : ColBlock2 F nC nD nA)
    (hD1 : matMul M.DD (matMul Dp M.DD) = M.DD)
    (hD2 : matMul Dp (matMul M.DD Dp) = Dp)
    (hC1 : matMul (schurC M Dp) (matMul Cpp (schurC M Dp)) = schurC M Dp)
    (hBB1 : block2Mul (blockBB M) (block2Mul BBp (blockBB M)) = blockBB M)
    (hRangeL : blockAB M = rowBlock2Mul Y (blockBB M))
    (hRangeR : blockBA M = colBlock2Mul (blockBB M) Z)
    (hNoCross : DarkCrossZero M Dp) :
    schurAssociator M Dp Cpp BBp = matZero F nA nA := by
  rw [singular_schur_associator_closed_form M Dp Cpp BBp Y Z hD1 hD2 hC1 hBB1 hRangeL hRangeR]
  rcases hNoCross with ⟨hU, hV⟩
  rw [hU, hV]
  simp only [matMul_zero_right, matMul_zero_left, matAdd_zero, matSub_self]

end GenericMatrix

/-- The closed-form singular Schur associator instantiated at the constructive exact field
    `RatQI` = Q(i), via its `SimpleStarField` instance (so the instance and its field axioms,
    including `RatQI.mul_inv_cancel`, are exercised by `#print axioms` on this theorem). -/
theorem ratqi_singular_schur_associator_closed_form {nA nC nD : Nat}
    (M : Block3Mat RatQI nA nC nD)
    (Dp : Mat RatQI nD nD) (Cpp : Mat RatQI nC nC) (BBp : Block2Mat RatQI nC nD)
    (Y : RowBlock2 RatQI nA nC nD) (Z : ColBlock2 RatQI nC nD nA)
    (hD1 : matMul M.DD (matMul Dp M.DD) = M.DD)
    (hD2 : matMul Dp (matMul M.DD Dp) = Dp)
    (hC1 : matMul (schurC M Dp) (matMul Cpp (schurC M Dp)) = schurC M Dp)
    (hBB1 : block2Mul (blockBB M) (block2Mul BBp (blockBB M)) = blockBB M)
    (hRangeL : blockAB M = rowBlock2Mul Y (blockBB M))
    (hRangeR : blockBA M = colBlock2Mul (blockBB M) Z) :
    let Yt := rowBlock2Mul Y (triLInv M Dp)
    let Zt := colBlock2Mul (triRInv M Dp) Z
    let U := darkCrossU M Dp
    let V := darkCrossV M Dp
    let Cp := schurC M Dp
    let QC := matSub (matId RatQI nC) (matMul Cp Cpp)
    let PC := matSub (matId RatQI nC) (matMul Cpp Cp)
    schurAssociator M Dp Cpp BBp =
      matSub
        (matAdd (matMul Yt.L (matMul (matMul QC U) Zt.B))
                (matMul Yt.R (matMul (matMul V PC) Zt.T)))
        (matMul Yt.R (matMul (matMul V (matMul Cpp U)) Zt.B)) :=
  singular_schur_associator_closed_form M Dp Cpp BBp Y Z hD1 hD2 hC1 hBB1 hRangeL hRangeR

/-! ### Part A.7: Singular Range-Included Hermitian Schur Congruence & PSD Persistence (Z[i]) -/

/-- Singular range-included Hermitian Schur complement S = A - B * D^+ * B*. -/
def singularSchurComp {m k : Nat} (G : BlockHermMat m k) (Dp : GMat k k) : GMat m m :=
  gMatSub G.A (gMatMul G.B (gMatMul Dp (gConjTrans G.B)))

/-- Exact congruence identity for singular range-included Hermitian block G:
    when D* = D, (D^+)* = D^+, and D D^+ B* = B*,
    Q_G(x, y) = Q_S(x) + Q_D(y + D^+ B* x). -/
theorem singular_herm_schur_congruence {m k : Nat} (G : BlockHermMat m k) (Dp : GMat k k)
    (hD : IsHermitian G.D) (hDp : IsHermitian Dp)
    (hRange : gMatMul G.D (gMatMul Dp (gConjTrans G.B)) = gConjTrans G.B)
    (x : GVec m) (y : GVec k) :
    blockQuadForm G x y =
      gQuadForm (singularSchurComp G Dp) x +
      gQuadForm G.D (gVecAdd y (gMatVecMul Dp (gMatVecMul (gConjTrans G.B) x))) := by
  let u : GVec k := gMatVecMul Dp (gMatVecMul (gConjTrans G.B) x)
  have hDu : gMatVecMul G.D u = gMatVecMul (gConjTrans G.B) x := by
    show gMatVecMul G.D (gMatVecMul Dp (gMatVecMul (gConjTrans G.B) x)) = _
    rw [← gMatVecMul_mul Dp, ← gMatVecMul_mul G.D, hRange]
  have hRangeL : gMatMul G.B (gMatMul Dp G.D) = G.B := by
    have hct := congrArg gConjTrans hRange
    rw [gConjTrans_conjTrans, gConjTrans_mul, gConjTrans_mul, gConjTrans_conjTrans, hDp, hD,
      gMatMul_assoc] at hct
    exact hct
  have h1 : gQuadForm G.D (gVecAdd y u) =
      gQuadForm G.D y +
      gInner y (gMatVecMul (gConjTrans G.B) x) +
      gInner x (gMatVecMul G.B y) +
      gQuadForm (darkModeCorrection G.B Dp) x := by
    unfold gQuadForm
    rw [gMatVecMul_add, gInner_add_left, gInner_add_right, gInner_add_right, hDu]
    have t21 : gInner u (gMatVecMul G.D y) = gInner x (gMatVecMul G.B y) := by
      show gInner (gMatVecMul Dp (gMatVecMul (gConjTrans G.B) x)) (gMatVecMul G.D y) = _
      rw [gInner_matVecMul_left, hDp, gInner_matVecMul_left, gConjTrans_conjTrans,
        ← gMatVecMul_mul Dp, ← gMatVecMul_mul G.B, hRangeL]
    have t22 : gInner u (gMatVecMul (gConjTrans G.B) x) =
        gInner x (gMatVecMul (darkModeCorrection G.B Dp) x) := by
      show gInner (gMatVecMul Dp (gMatVecMul (gConjTrans G.B) x)) (gMatVecMul (gConjTrans G.B) x) = _
      rw [gInner_matVecMul_left, hDp, gInner_matVecMul_left, gConjTrans_conjTrans]
      unfold darkModeCorrection
      rw [gMatVecMul_mul, gMatVecMul_mul]
    rw [t21, t22]
    apply GaussInt.ext <;> simp only [GaussInt.add_re, GaussInt.add_im] <;> omega
  have hS : gQuadForm (singularSchurComp G Dp) x =
      gQuadForm G.A x - gQuadForm (darkModeCorrection G.B Dp) x := by
    unfold gQuadForm singularSchurComp darkModeCorrection
    rw [gMatVecMul_matSub, gInner_sub_right]
  rw [h1, hS]
  unfold blockQuadForm
  apply GaussInt.ext <;>
    simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.sub_re, GaussInt.sub_im] <;> omega

/-- Singular PSD Persistence & Dark-Mode PSD Correction:
    under range inclusion D D^+ B* = B* and reflexive Hermitian D^+ (D^+ D D^+ = D^+),
    (1) G PSD <-> S PSD (when D PSD), and (2) B D^+ B* is Hermitian PSD. -/
theorem singular_herm_schur_psd_and_dark_correction {m k : Nat} (G : BlockHermMat m k)
    (Dp : GMat k k) (hG : IsBlockHermitian G) (hDp : IsHermitian Dp)
    (hDpsd : IsHermIntPSD G.D)
    (hDpRefl : gMatMul Dp (gMatMul G.D Dp) = Dp)
    (hRange : gMatMul G.D (gMatMul Dp (gConjTrans G.B)) = gConjTrans G.B) :
    (IsBlockHermIntPSD G ↔ IsHermIntPSD (singularSchurComp G Dp)) ∧
    IsHermIntPSD (darkModeCorrection G.B Dp) := by
  have hSherm : IsHermitian (singularSchurComp G Dp) := by
    unfold IsHermitian singularSchurComp
    rw [gConjTrans_sub, hG.1, gConjTrans_mul, gConjTrans_mul, gConjTrans_conjTrans,
      hDp, gMatMul_assoc]
  refine ⟨⟨?_, ?_⟩, ⟨darkModeCorrection_hermitian G.B Dp hDp, ?_⟩⟩
  · intro hBlockPSD
    refine ⟨hSherm, ?_⟩
    intro x
    let y : GVec k := gVecNeg (gMatVecMul Dp (gMatVecMul (gConjTrans G.B) x))
    have hq := hBlockPSD.2 x y
    unfold blockQuadFormRe at hq
    rw [singular_herm_schur_congruence G Dp hG.2 hDp hRange x y] at hq
    have hy0 : gVecAdd y (gMatVecMul Dp (gMatVecMul (gConjTrans G.B) x)) = fun _ => 0 := by
      funext i; simp only [gVecAdd, gVecNeg, y]
      rw [GaussInt.add_comm, GaussInt.add_neg_self]
    rw [hy0] at hq
    have hD0 : gQuadForm G.D (fun _ => 0) = 0 := by
      unfold gQuadForm gInner gMatVecMul
      exact Eq.trans
        (finSumG_congr _ (fun _ => 0) (fun i => by simp only [GaussInt.conj_zero, GaussInt.zero_mul]))
        finSumG_zero
    rw [hD0, GaussInt.add_zero] at hq
    exact hq
  · intro hSpsd
    refine ⟨hG, ?_⟩
    intro x y
    unfold blockQuadFormRe
    rw [singular_herm_schur_congruence G Dp hG.2 hDp hRange x y, GaussInt.add_re]
    exact Int.add_nonneg (hSpsd.2 x) (hDpsd.2 _)
  · intro x
    let w : GVec k := gMatVecMul (gConjTrans G.B) x
    have hstep : gQuadForm (darkModeCorrection G.B Dp) x = gQuadForm G.D (gMatVecMul Dp w) := by
      symm
      unfold gQuadForm darkModeCorrection
      rw [gInner_matVecMul_left, hDp, ← gMatVecMul_mul G.D, ← gMatVecMul_mul Dp,
        hDpRefl, gInner_matVecMul_left, gConjTrans_conjTrans,
        gMatVecMul_mul, gMatVecMul_mul]
    unfold gQuadFormRe
    rw [hstep]
    exact hDpsd.2 (gMatVecMul Dp w)

/-! ### Part A.8: Explicit 4x4 Z[i] Krein Witness with Strictly Nonzero Dark-Mode Berry Leakage -/

/-- Explicit 4x4 Hermitian Krein block matrix over Z[i] (nA=2, nC=1, nD=1):
    M_AA = 2*I_2, b_C = (1, 0)^T, b_D = (0, i)^T, M_CC = 0, M_DD = 0, M_CD = 1, M_DC = 1.
    Nested elimination gives A (since D^+ = 0 and (C')^+ = 0),
    whereas joint elimination via invertible M_BB = sigma_x subtracts b_C b_D* + b_D b_C* = [[0,-i],[i,0]]. -/
def berryWitnessM : Block3Mat GaussInt 2 1 1 where
  AA := fun i j => if i = j then ⟨2, 0⟩ else 0
  AC := fun i _ => if i = 0 then 1 else 0
  AD := fun i _ => if i = 1 then GaussInt.imagI else 0
  CA := fun _ j => if j = 0 then 1 else 0
  CC := fun _ _ => 0
  CD := fun _ _ => 1
  DA := fun _ j => if j = 1 then -(GaussInt.imagI) else 0
  DC := fun _ _ => 1
  DD := fun _ _ => 0

def berryWitnessBBInv : Block2Mat GaussInt 1 1 where
  TL := fun _ _ => 0
  TR := fun _ _ => 1
  BL := fun _ _ => 1
  BR := fun _ _ => 0

/-- Verified 4x4 Z[i] Hermitian Krein Dark-Mode Berry-Curvature Leakage Witness:
    M_BB = sigma_x is exactly invertible, M_DD = 0 is singular with r_cross = 1,
    real metric defect Delta g = 0, and Berry-curvature leakage Delta Omega_01 = -2 != 0.
    Prior art (novelty N1, not N2): this is an instance of the classical failure of the
    generalized-Schur quotient formula when ker M_DD is not contained in ker M_CD
    (Ostrowski's quotient formula; Crabtree-Haynsworth 1969; Carlson-Haynsworth-Markham 1974;
    Yongge Tian 2004-2010). For PSD M the inclusion holds automatically (Albert 1969), which
    is why shorted operators (Anderson-Trapp 1975) never show it. The witness does not use
    the Krein signature: any Hermitian M with U != 0 would serve. -/
theorem dark_mode_berry_leakage_witness_4x4 :
    let assoc := schurAssociator berryWitnessM (fun _ _ => 0) (fun _ _ => 0) berryWitnessBBInv
    (block2Mul (blockBB berryWitnessM) berryWitnessBBInv =
      ⟨matId GaussInt 1, matZero GaussInt 1 1, matZero GaussInt 1 1, matId GaussInt 1⟩) ∧
    (assoc 0 0 = 0 ∧ assoc 1 1 = 0 ∧ assoc 0 1 = ⟨0, -1⟩ ∧ assoc 1 0 = ⟨0, 1⟩) ∧
    (metricRe assoc 0 0 = 0 ∧ metricRe assoc 0 1 = 0 ∧ metricRe assoc 1 1 = 0) ∧
    (berryOmega assoc 0 1 = -2 ∧ berryOmega assoc 1 0 = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold block2Mul blockBB berryWitnessM berryWitnessBBInv; dsimp only
    congr 1 <;> (funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
  · decide
  · decide
  · decide

end KahlerSchurPTKrein.SingularAssociator

end
