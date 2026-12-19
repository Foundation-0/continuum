/-
SchurSteklov/TaylorJet7A12.lean
Part C2: Pure-Init Lean 4.36.0 Order-7 Formal Jet Ring and First-Principles
Differential-Integral Picard-Iteration Derivation of Theorem A12(a):
  1. Complete commutative ring laws for Ser7 = Z[alpha]/(alpha^8) and exact cleared
     reciprocal square root (1 - X) * (16 + 8*X + 6*X^2 + 5*X^3)^2 = 256.
  2. Formal calculus abstraction `DiffIntRing R` (derivative D, definite integral I,
     initial evaluation ev0, Leibniz rule, and Fundamental Theorem of Calculus I & II),
     plus polymorphic order-7 jet ring `Jet7 R` and derived `jinvSqrt` satisfying
     (1 - X) * (jinvSqrt X)^2 = 1.
  3. Coupled A12(a) ODE Picard operator `a12PicardStep` and 7-step solver `solveA12Ode7`
     in `Jet7 R` where inverse speed v^{-1} = alpha * jinvSqrt(2 * alpha^2 * Delta E_int),
     momentum p, displacement q, and bath modes (X_r, Y_r) are ALL derived by composing
     elementary jet operations and formal integration I (ZERO pre-computed inputs!).
  4. First-principles derived theorems:
     - Exact fixed-point theorem `a12a_ode_fixed_point_7jet` (contractivity in alpha-order).
     - Exact derivation of P_mu = Delta E_int^{(2)} from the coupled bath+particle ODE.
     - Exact derivation of dp = [0,0,0,0,0, F * I(P_mu)] and
       D(dq.c6) = j * ((mu + F*s)*P_mu + F*I(P_mu)) (Theorem A12(a) leading return formula).
     - Exact quartic invariance through alpha^6 and quartic entry -k4*q_2^3 ONLY at alpha^7.
     - Exact cubic parity-breaking obstruction -k3*q_2^2 at alpha^5.
     - Exact derivation of the unshifted bath coordinate ODE D(X_r + b_r*q) = omega_r*Y_r*v^{-1}
       and the variational d/d_ell|_{ell=0} tangent identity with integrated chi and L_g.
  5. Concrete non-vacuous instantiation of `DiffIntRing` on formal rational power series
     `QSeries = Nat -> QRed` (canonical reduced rationals), running `solveA12Ode7` on
     j(s) = 1 + 2s + 3s^2 with two bath modes and k4 = 7 vs 19.

Pure Init Lean 4.36.0 ([propext, Quot.sound] only — zero Mathlib, zero Classical.choice).
-/

import SchurSteklov.PolyIdentity

namespace SchurSteklov.TaylorJet7A12

open SchurSteklov.PolyIdentity

/-! ### Part C2.1: Integer Order-7 Jet Ring Ser7 = Z[alpha]/(alpha^8) -/

/-- Order-7 truncated Taylor jet in Z[alpha]/(alpha^8):
    c0 + c1*a + c2*a^2 + c3*a^3 + c4*a^4 + c5*a^5 + c6*a^6 + c7*a^7. -/
structure Ser7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int

theorem Ser7.ext {a b : Ser7}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) :
    a = b := by
  cases a; cases b
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

def szero : Ser7 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def sone : Ser7 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def salpha : Ser7 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def sconst (c : Int) : Ser7 := ⟨c, 0, 0, 0, 0, 0, 0, 0⟩

def sadd (a b : Ser7) : Ser7 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

def sneg (a : Ser7) : Ser7 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def ssub (a b : Ser7) : Ser7 := sadd a (sneg b)

def sscale (k : Int) (a : Ser7) : Ser7 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3,
   k * a.c4, k * a.c5, k * a.c6, k * a.c7⟩

def smul (a b : Ser7) : Ser7 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0,
   a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0,
   a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 + a.c6 * b.c0,
   a.c0 * b.c7 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0⟩

def sshift2 (a : Ser7) : Ser7 :=
  ⟨0, 0, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5⟩

def invSqrt16 (X : Ser7) : Ser7 :=
  let X2 := smul X X
  let X3 := smul X2 X
  sadd (sadd (sconst 16) (sscale 8 X)) (sadd (sscale 6 X2) (sscale 5 X3))

theorem sadd_comm (a b : Ser7) : sadd a b = sadd b a := by
  apply Ser7.ext <;> simp only [sadd, Int.add_comm]

theorem sadd_assoc (a b c : Ser7) : sadd (sadd a b) c = sadd a (sadd b c) := by
  apply Ser7.ext <;> simp only [sadd, Int.add_assoc]

theorem szero_add (a : Ser7) : sadd szero a = a := by
  apply Ser7.ext <;> simp only [sadd, szero, Int.zero_add]

theorem sadd_sneg (a : Ser7) : sadd a (sneg a) = szero := by
  apply Ser7.ext <;> (simp only [sadd, sneg, szero]; omega)

theorem smul_comm (a b : Ser7) : smul a b = smul b a := by
  apply Ser7.ext <;>
  · simp only [smul, Int.mul_comm]
    try omega

theorem smul_assoc (a b c : Ser7) : smul (smul a b) c = smul a (smul b c) := by
  apply Ser7.ext <;>
  · simp only [smul, Int.mul_add, Int.add_mul, Int.mul_assoc]
    try omega

theorem sone_mul (a : Ser7) : smul sone a = a := by
  apply Ser7.ext <;>
  · simp only [smul, sone, Int.one_mul, Int.zero_mul, Int.add_zero]

theorem smul_sone (a : Ser7) : smul a sone = a := by
  rw [smul_comm, sone_mul]

theorem smul_szero (a : Ser7) : smul a szero = szero := by
  apply Ser7.ext <;> simp only [smul, szero, Int.mul_zero, Int.add_zero]

theorem szero_smul (a : Ser7) : smul szero a = szero := by
  rw [smul_comm, smul_szero]

theorem smul_sadd_distrib (a b c : Ser7) :
    smul a (sadd b c) = sadd (smul a b) (smul a c) := by
  apply Ser7.ext <;>
  · simp only [smul, sadd, Int.mul_add]
    try omega

theorem sadd_smul_distrib (a b c : Ser7) :
    smul (sadd a b) c = sadd (smul a c) (smul b c) := by
  rw [smul_comm, smul_sadd_distrib, smul_comm c a, smul_comm c b]

theorem sscale_eq_smul (k : Int) (a : Ser7) : sscale k a = smul (sconst k) a := by
  apply Ser7.ext <;> simp only [sscale, smul, sconst, Int.zero_mul, Int.add_zero]

theorem sscale_smul_left (k : Int) (a b : Ser7) :
    smul (sscale k a) b = sscale k (smul a b) := by
  rw [sscale_eq_smul, sscale_eq_smul, smul_assoc]

theorem sscale_smul_right (k : Int) (a b : Ser7) :
    smul a (sscale k b) = sscale k (smul a b) := by
  rw [smul_comm, sscale_smul_left, smul_comm]

theorem sconst_eq_sscale (k : Int) : sconst k = sscale k sone := by
  apply Ser7.ext <;> simp only [sconst, sscale, sone, Int.mul_one, Int.mul_zero]

theorem nilpotent4_of_c0_c1_zero (x2 x3 x4 x5 x6 x7 : Int) :
    let X : Ser7 := ⟨0, 0, x2, x3, x4, x5, x6, x7⟩
    smul (smul X X) (smul X X) = szero := by
  apply Ser7.ext <;>
  · simp only [smul, szero, Int.zero_mul, Int.mul_zero, Int.add_zero]

theorem inv_sqrt_1_minus_of_nilp4 (X : Ser7) (hX4 : smul (smul X X) (smul X X) = szero) :
    smul (ssub sone X) (smul (invSqrt16 X) (invSqrt16 X)) = sconst 256 := by
  let X2 := smul X X
  let X3 := smul X2 X
  have hX4' : smul X3 X = szero := by
    show smul (smul (smul X X) X) X = szero
    rw [smul_assoc]; exact hX4
  have hX5 : smul X3 X2 = szero := by
    show smul X3 (smul X X) = szero
    rw [← smul_assoc, hX4', szero_smul]
  have hX6 : smul X3 X3 = szero := by
    show smul X3 (smul X2 X) = szero
    rw [← smul_assoc, hX5, szero_smul]
  have hY2 : smul (invSqrt16 X) (invSqrt16 X) =
      sscale 256 (sadd (sadd sone X) (sadd X2 X3)) := by
    have hA : invSqrt16 X = sadd (sadd (sscale 16 sone) (sscale 8 X))
                                 (sadd (sscale 6 X2) (sscale 5 X3)) := by
      simp only [invSqrt16, sconst_eq_sscale]; rfl
    rw [hA]
    simp only [smul_sadd_distrib, sadd_smul_distrib, sscale_smul_left, sscale_smul_right,
               sone_mul, smul_sone]
    have hX_X : smul X X = X2 := rfl
    have hX2_X : smul X2 X = X3 := rfl
    have hX_X2 : smul X X2 = X3 := by rw [smul_comm]
    have hX_X3 : smul X X3 = szero := by rw [smul_comm]; exact hX4'
    have hX2_X2 : smul X2 X2 = szero := hX4
    have hX2_X3 : smul X2 X3 = szero := by rw [smul_comm]; exact hX5
    rw [hX_X, hX2_X, hX_X2, hX_X3, hX2_X2, hX2_X3, hX4', hX5, hX6]
    apply Ser7.ext <;> (simp only [sadd, sscale, sone, szero, Int.mul_zero]; omega)
  rw [hY2, sscale_smul_right, sconst_eq_sscale]
  apply congrArg (sscale 256)
  have htel : smul (ssub sone X) (sadd (sadd sone X) (sadd X2 X3)) = ssub sone (smul X3 X) := by
    have hX_X : smul X X = X2 := rfl
    have hX_X2 : smul X X2 = X3 := by rw [smul_comm]
    have hX_X3 : smul X X3 = smul X3 X := smul_comm _ _
    have hneg_mul : ∀ u v : Ser7, smul (sneg u) v = sneg (smul u v) := by
      intro u v
      apply Ser7.ext <;> (simp only [smul, sneg, Int.neg_mul]; try omega)
    simp only [ssub, sadd_smul_distrib, smul_sadd_distrib, sone_mul, smul_sone, hneg_mul]
    rw [hX_X, hX_X2, hX_X3]
    apply Ser7.ext <;> (simp only [sadd, sneg]; omega)
  rw [htel, hX4']
  apply Ser7.ext <;> (simp only [ssub, sadd, sneg, szero]; omega)

theorem inv_sqrt_1_minus_ser7_exact (x2 x3 x4 x5 x6 x7 : Int) :
    let X : Ser7 := ⟨0, 0, x2, x3, x4, x5, x6, x7⟩
    let Y := invSqrt16 X
    smul (ssub sone X) (smul Y Y) = sconst 256 :=
  inv_sqrt_1_minus_of_nilp4 ⟨0, 0, x2, x3, x4, x5, x6, x7⟩
    (nilpotent4_of_c0_c1_zero x2 x3 x4 x5 x6 x7)

/-! ### Part C2.2: Formal Differential-Integral Ring (`DiffIntRing`) & Polymorphic `Jet7 R` -/

/-- Formal differential-integral commutative ring over a Q-algebra (with 1/2),
    providing derivative D, definite integral I (from 0 to s), initial evaluation ev0,
    Leibniz rule, and Fundamental Theorem of Calculus I & II. -/
structure DiffIntRing (R : Type) where
  ring : CRing R
  half : R → R
  half_add_self : ∀ x : R, ring.add (half x) (half x) = x
  half_mul : ∀ x y : R, ring.mul (half x) y = half (ring.mul x y)
  D : R → R
  I : R → R
  ev0 : R → R
  D_add : ∀ a b : R, D (ring.add a b) = ring.add (D a) (D b)
  D_neg : ∀ a : R, D (ring.neg a) = ring.neg (D a)
  D_mul : ∀ a b : R, D (ring.mul a b) = ring.add (ring.mul (D a) b) (ring.mul a (D b))
  D_one : D ring.one = ring.zero
  D_zero : D ring.zero = ring.zero
  I_add : ∀ a b : R, I (ring.add a b) = ring.add (I a) (I b)
  I_neg : ∀ a : R, I (ring.neg a) = ring.neg (I a)
  I_zero : I ring.zero = ring.zero
  ev0_add : ∀ a b : R, ev0 (ring.add a b) = ring.add (ev0 a) (ev0 b)
  ev0_neg : ∀ a : R, ev0 (ring.neg a) = ring.neg (ev0 a)
  ev0_mul : ∀ a b : R, ev0 (ring.mul a b) = ring.mul (ev0 a) (ev0 b)
  ev0_zero : ev0 ring.zero = ring.zero
  ev0_one : ev0 ring.one = ring.one
  ev0_I : ∀ a : R, ev0 (I a) = ring.zero
  D_I : ∀ a : R, D (I a) = a
  I_D : ∀ a : R, I (D a) = rsub ring a (ev0 a)

/-- Predicate: element c is a constant in `DiffIntRing R` (D c = 0 and ev0 c = c). -/
def IsConst {R : Type} (A : DiffIntRing R) (c : R) : Prop :=
  A.D c = A.ring.zero ∧ A.ev0 c = c

theorem half_zero {R : Type} (A : DiffIntRing R) : A.half A.ring.zero = A.ring.zero := by
  have h1 : A.ring.mul (A.half A.ring.zero) A.ring.zero = A.half (A.ring.mul A.ring.zero A.ring.zero) :=
    A.half_mul A.ring.zero A.ring.zero
  rw [mul_zero, mul_zero] at h1
  exact h1.symm

theorem half_add {R : Type} (A : DiffIntRing R) (x y : R) :
    A.half (A.ring.add x y) = A.ring.add (A.half x) (A.half y) := by
  have h1 := A.half_mul A.ring.one (A.ring.add x y)
  have h2 := A.half_mul A.ring.one x
  have h3 := A.half_mul A.ring.one y
  rw [A.ring.one_mul] at h1 h2 h3
  rw [← h1, ← h2, ← h3, A.ring.left_distrib]

theorem half_neg {R : Type} (A : DiffIntRing R) (x : R) :
    A.half (A.ring.neg x) = A.ring.neg (A.half x) := by
  have h1 := A.half_mul A.ring.one (A.ring.neg x)
  have h2 := A.half_mul A.ring.one x
  rw [A.ring.one_mul] at h1 h2
  rw [← h1, ← h2, mul_neg]

theorem D_half {R : Type} (A : DiffIntRing R) (x : R) :
    A.D (A.half x) = A.half (A.D x) := by
  have h1 : A.ring.mul (A.half A.ring.one) x = A.half x := by
    rw [A.half_mul, A.ring.one_mul]
  have hDhalf1 : A.D (A.half A.ring.one) = A.ring.zero := by
    have h2 : A.ring.add (A.D (A.half A.ring.one)) (A.D (A.half A.ring.one)) = A.ring.zero := by
      rw [← A.D_add, A.half_add_self, A.D_one]
    have h3 := congrArg A.half h2
    rw [half_zero, half_add] at h3
    have h4 : A.ring.add (A.half (A.D (A.half A.ring.one))) (A.half (A.D (A.half A.ring.one))) =
              A.D (A.half A.ring.one) := A.half_add_self _
    rw [h4] at h3
    exact h3
  rw [← h1, A.D_mul, hDhalf1, zero_mul, A.ring.zero_add, A.half_mul, A.ring.one_mul]

theorem ev0_half {R : Type} (A : DiffIntRing R) (x : R) :
    A.ev0 (A.half x) = A.half (A.ev0 x) := by
  have h1 : A.ring.mul (A.half A.ring.one) x = A.half x := by
    rw [A.half_mul, A.ring.one_mul]
  have hev1 : A.ev0 (A.half A.ring.one) = A.half A.ring.one := by
    have h2 : A.ring.add (A.ev0 (A.half A.ring.one)) (A.ev0 (A.half A.ring.one)) = A.ring.one := by
      rw [← A.ev0_add, A.half_add_self, A.ev0_one]
    have h3 := congrArg A.half h2
    rw [half_add, A.half_add_self] at h3
    exact h3
  rw [← h1, A.ev0_mul, hev1, A.half_mul, A.ring.one_mul]

theorem D_rsub {R : Type} (A : DiffIntRing R) (a b : R) :
    A.D (rsub A.ring a b) = rsub A.ring (A.D a) (A.D b) := by
  simp only [rsub]; rw [A.D_add, A.D_neg]

theorem I_rsub {R : Type} (A : DiffIntRing R) (a b : R) :
    A.I (rsub A.ring a b) = rsub A.ring (A.I a) (A.I b) := by
  simp only [rsub]; rw [A.I_add, A.I_neg]

theorem D_const_mul {R : Type} (A : DiffIntRing R) (c f : R) (hc : IsConst A c) :
    A.D (A.ring.mul c f) = A.ring.mul c (A.D f) := by
  rw [A.D_mul, hc.1, zero_mul, A.ring.zero_add]

/-- Pulling a constant out of formal integration I(c * f) = c * I(f), PROVED from FTC + Leibniz! -/
theorem I_const_mul {R : Type} (A : DiffIntRing R) (c f : R) (hc : IsConst A c) :
    A.I (A.ring.mul c f) = A.ring.mul c (A.I f) := by
  have hD : A.D (A.ring.mul c (A.I f)) = A.ring.mul c f := by
    rw [D_const_mul A c (A.I f) hc, A.D_I]
  have hftc := A.I_D (A.ring.mul c (A.I f))
  rw [hD, A.ev0_mul, A.ev0_I, mul_zero] at hftc
  simp only [rsub, neg_zero, add_zero] at hftc
  exact hftc

theorem eq_zero_of_D_zero_ev0_zero {R : Type} (A : DiffIntRing R) (a : R)
    (hD : A.D a = A.ring.zero) (hev : A.ev0 a = A.ring.zero) : a = A.ring.zero := by
  have h := A.I_D a
  rw [hD, A.I_zero, hev] at h
  simp only [rsub, neg_zero, add_zero] at h
  exact h.symm

theorem eq_I_of_D_eq_ev0_zero {R : Type} (A : DiffIntRing R) (a f : R)
    (hD : A.D a = f) (hev : A.ev0 a = A.ring.zero) : a = A.I f := by
  have h := A.I_D a
  rw [hD, hev] at h
  simp only [rsub, neg_zero, add_zero] at h
  exact h.symm

/-- Polymorphic order-7 truncated Taylor jet in R[alpha]/(alpha^8). -/
structure Jet7 (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R

theorem Jet7.ext {R : Type} {a b : Jet7 R}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) :
    a = b := by
  cases a; cases b
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

def jzero {R : Type} (C : CRing R) : Jet7 R :=
  ⟨C.zero, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero⟩

def jone {R : Type} (C : CRing R) : Jet7 R :=
  ⟨C.one, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero⟩

def jalpha {R : Type} (C : CRing R) : Jet7 R :=
  ⟨C.zero, C.one, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero⟩

def jconst {R : Type} (C : CRing R) (x : R) : Jet7 R :=
  ⟨x, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero, C.zero⟩

def jadd {R : Type} (C : CRing R) (a b : Jet7 R) : Jet7 R :=
  ⟨C.add a.c0 b.c0, C.add a.c1 b.c1, C.add a.c2 b.c2, C.add a.c3 b.c3,
   C.add a.c4 b.c4, C.add a.c5 b.c5, C.add a.c6 b.c6, C.add a.c7 b.c7⟩

def jneg {R : Type} (C : CRing R) (a : Jet7 R) : Jet7 R :=
  ⟨C.neg a.c0, C.neg a.c1, C.neg a.c2, C.neg a.c3,
   C.neg a.c4, C.neg a.c5, C.neg a.c6, C.neg a.c7⟩

def jsub {R : Type} (C : CRing R) (a b : Jet7 R) : Jet7 R :=
  jadd C a (jneg C b)

def jscale {R : Type} (C : CRing R) (k : R) (a : Jet7 R) : Jet7 R :=
  ⟨C.mul k a.c0, C.mul k a.c1, C.mul k a.c2, C.mul k a.c3,
   C.mul k a.c4, C.mul k a.c5, C.mul k a.c6, C.mul k a.c7⟩

def jhalf {R : Type} (A : DiffIntRing R) (a : Jet7 R) : Jet7 R :=
  ⟨A.half a.c0, A.half a.c1, A.half a.c2, A.half a.c3,
   A.half a.c4, A.half a.c5, A.half a.c6, A.half a.c7⟩

def jmul {R : Type} (C : CRing R) (a b : Jet7 R) : Jet7 R :=
  let m := C.mul
  let p := C.add
  ⟨m a.c0 b.c0,
   p (m a.c0 b.c1) (m a.c1 b.c0),
   p (p (m a.c0 b.c2) (m a.c1 b.c1)) (m a.c2 b.c0),
   p (p (p (m a.c0 b.c3) (m a.c1 b.c2)) (m a.c2 b.c1)) (m a.c3 b.c0),
   p (p (p (p (m a.c0 b.c4) (m a.c1 b.c3)) (m a.c2 b.c2)) (m a.c3 b.c1)) (m a.c4 b.c0),
   p (p (p (p (p (m a.c0 b.c5) (m a.c1 b.c4)) (m a.c2 b.c3)) (m a.c3 b.c2)) (m a.c4 b.c1)) (m a.c5 b.c0),
   p (p (p (p (p (p (m a.c0 b.c6) (m a.c1 b.c5)) (m a.c2 b.c4)) (m a.c3 b.c3)) (m a.c4 b.c2)) (m a.c5 b.c1)) (m a.c6 b.c0),
   p (p (p (p (p (p (p (m a.c0 b.c7) (m a.c1 b.c6)) (m a.c2 b.c5)) (m a.c3 b.c4)) (m a.c4 b.c3)) (m a.c5 b.c2)) (m a.c6 b.c1)) (m a.c7 b.c0)⟩

def jshift1 {R : Type} (C : CRing R) (a : Jet7 R) : Jet7 R :=
  ⟨C.zero, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6⟩

def jshift2 {R : Type} (C : CRing R) (a : Jet7 R) : Jet7 R :=
  ⟨C.zero, C.zero, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5⟩

/-- Term-by-term formal integration in `Jet7 R` with initial condition `init`. -/
def jint {R : Type} (A : DiffIntRing R) (rhs init : Jet7 R) : Jet7 R :=
  jadd A.ring init ⟨A.I rhs.c0, A.I rhs.c1, A.I rhs.c2, A.I rhs.c3,
                    A.I rhs.c4, A.I rhs.c5, A.I rhs.c6, A.I rhs.c7⟩

/-- Term-by-term formal differentiation in `Jet7 R`. -/
def jderiv {R : Type} (A : DiffIntRing R) (a : Jet7 R) : Jet7 R :=
  ⟨A.D a.c0, A.D a.c1, A.D a.c2, A.D a.c3, A.D a.c4, A.D a.c5, A.D a.c6, A.D a.c7⟩

/-- Derived order-7 reciprocal square root (1 - X)^{-1/2} = 1 + (1/2) X + (3/8) X^2 + (5/16) X^3
    in `Jet7 R` for any DiffIntRing R (computed via iterated `half` and `jmul`). -/
def jinvSqrt {R : Type} (A : DiffIntRing R) (X : Jet7 R) : Jet7 R :=
  let X2 := jmul A.ring X X
  let X3 := jmul A.ring X2 X
  let c12 := jhalf A X
  let c38 := jhalf A (jhalf A (jhalf A (jscale A.ring (ofNat A.ring 3) X2)))
  let c516 := jhalf A (jhalf A (jhalf A (jhalf A (jscale A.ring (ofNat A.ring 5) X3))))
  jadd A.ring (jadd A.ring (jone A.ring) c12) (jadd A.ring c38 c516)

/-- When X starts at order alpha^4 (c0=c1=c2=c3=0), X^2 = 0 in Jet7, so
    jinvSqrt A X = 1 + (1/2) X AND (1 - X) * (jinvSqrt A X)^2 = 1 identically! -/
theorem jinvSqrt_of_order4 {R : Type} (A : DiffIntRing R) (X : Jet7 R)
    (h0 : X.c0 = A.ring.zero) (h1 : X.c1 = A.ring.zero)
    (h2 : X.c2 = A.ring.zero) (h3 : X.c3 = A.ring.zero) :
    jinvSqrt A X = ⟨A.ring.one, A.ring.zero, A.ring.zero, A.ring.zero,
                    A.half X.c4, A.half X.c5, A.half X.c6, A.half X.c7⟩ ∧
    jmul A.ring (jsub A.ring (jone A.ring) X) (jmul A.ring (jinvSqrt A X) (jinvSqrt A X)) = jone A.ring := by
  have hX2 : jmul A.ring X X = jzero A.ring := by
    apply Jet7.ext <;>
    · simp only [jmul, jzero, h0, h1, h2, h3, zero_mul, mul_zero, A.ring.zero_add]
  have hX3 : jmul A.ring (jzero A.ring) X = jzero A.ring := by
    apply Jet7.ext <;> simp only [jmul, jzero, zero_mul, A.ring.zero_add]
  have hval : jinvSqrt A X = ⟨A.ring.one, A.ring.zero, A.ring.zero, A.ring.zero,
                              A.half X.c4, A.half X.c5, A.half X.c6, A.half X.c7⟩ := by
    unfold jinvSqrt
    dsimp only
    rw [hX2, hX3]
    apply Jet7.ext <;>
    · simp only [jadd, jone, jzero, jhalf, jscale, h0, h1, h2, h3, mul_zero,
                 half_zero, A.ring.zero_add, add_zero]
  refine ⟨hval, ?_⟩
  rw [hval]
  apply Jet7.ext
  · simp only [jmul, jsub, jadd, jneg, jone, h0, neg_zero, add_zero, A.ring.one_mul]
  · simp only [jmul, jsub, jadd, jneg, jone, h0, h1, neg_zero, add_zero, A.ring.zero_add,
               zero_mul, mul_zero]
  · simp only [jmul, jsub, jadd, jneg, jone, h0, h1, h2, neg_zero, add_zero, A.ring.zero_add,
               zero_mul, mul_zero]
  · simp only [jmul, jsub, jadd, jneg, jone, h0, h1, h2, h3, neg_zero, add_zero, A.ring.zero_add,
               zero_mul, mul_zero]
  · simp only [jmul, jsub, jadd, jneg, jone, h0, h1, h2, h3, neg_zero, add_zero, A.ring.zero_add,
               zero_mul, mul_zero, A.ring.one_mul, mul_one]
    rw [A.half_add_self, A.ring.add_neg]
  · simp only [jmul, jsub, jadd, jneg, jone, h0, h1, h2, h3, neg_zero, add_zero, A.ring.zero_add,
               zero_mul, mul_zero, A.ring.one_mul, mul_one]
    rw [A.half_add_self, A.ring.add_neg]
  · simp only [jmul, jsub, jadd, jneg, jone, h0, h1, h2, h3, neg_zero, add_zero, A.ring.zero_add,
               zero_mul, mul_zero, A.ring.one_mul, mul_one]
    rw [A.half_add_self, A.ring.add_neg]
  · simp only [jmul, jsub, jadd, jneg, jone, h0, h1, h2, h3, neg_zero, add_zero, A.ring.zero_add,
               zero_mul, mul_zero, A.ring.one_mul, mul_one]
    rw [A.half_add_self, A.ring.add_neg]

/-! ### Part C2.3: Coupled A12(a) ODE Picard-Iteration Solver & Exact Fixed-Point Theorem -/

/-- One harmonic bath oscillator mode (omega, b, X0, Y0) in `DiffIntRing R`. -/
structure BathMode (R : Type) where
  om : R
  b : R
  X0 : R
  Y0 : R

/-- Full parameter bundle for the coupled A12(a) ODE system. -/
structure A12Params (R : Type) where
  j : R
  mu : R
  k2 : R
  k3 : R
  k4 : R
  modes : List (BathMode R)

/-- Dynamical state of the coupled A12(a) ODE in `Jet7 R`. -/
structure A12State (R : Type) where
  q : Jet7 R
  p : Jet7 R
  Xs : List (Jet7 R)
  Ys : List (Jet7 R)

/-- Helper: sum of a list of `Jet7 R` elements. -/
def jlistSum {R : Type} (C : CRing R) : List (Jet7 R) → Jet7 R
  | [] => jzero C
  | x :: xs => jadd C x (jlistSum C xs)

/-- Helper: sum of a list of `R` elements. -/
def rlistSum {R : Type} (C : CRing R) : List R → R
  | [] => C.zero
  | x :: xs => C.add x (rlistSum C xs)

/-- Total linear forcing constant F = sum_r b_r * X_{r,0}. -/
def totalForcing {R : Type} (C : CRing R) (modes : List (BathMode R)) : R :=
  rlistSum C (modes.map (fun m => C.mul m.b m.X0))

/-- Initial state (q=0, p=alpha*mu, X_r=X_{r,0}, Y_r=Y_{r,0}) in `Jet7 R`. -/
def a12InitState {R : Type} (C : CRing R) (P : A12Params R) : A12State R :=
  { q := jzero C
    p := jscale C P.mu (jalpha C)
    Xs := P.modes.map (fun m => jconst C m.X0)
    Ys := P.modes.map (fun m => jconst C m.Y0) }

/-- Compute 2 * Delta E_int (through order alpha^5, exact for 2*alpha^2*Delta E_int in Jet7!)
    directly from (q, p, Xs, Ys):
      2 * Delta E_int = j*p^2 + k2*q^2 + sum_r (X_r^2 + Y_r^2 - X_{r,0}^2 - Y_{r,0}^2).
    (Note: q^3 starts at alpha^6 and q^4 starts at alpha^8, so alpha^2*q^3 = alpha^2*q^4 = 0 in Jet7.) -/
def computeTwoDeltaE {R : Type} (C : CRing R) (P : A12Params R) (st : A12State R) : Jet7 R :=
  let jp2 := jmul C (jconst C P.j) (jmul C st.p st.p)
  let k2q2 := jscale C P.k2 (jmul C st.q st.q)
  let bathTerms : List (Jet7 R) :=
    (P.modes.zip (st.Xs.zip st.Ys)).map (fun (m, (X, Y)) =>
      let eCur := jadd C (jmul C X X) (jmul C Y Y)
      let e0 := jconst C (C.add (C.mul m.X0 m.X0) (C.mul m.Y0 m.Y0))
      jsub C eCur e0)
  jadd C (jadd C jp2 k2q2) (jlistSum C bathTerms)

/-- Derived inverse speed v^{-1} in `Jet7 R`:
    affine -> alpha; full -> alpha * jinvSqrt(2 * alpha^2 * Delta E_int). -/
def computeVInv {R : Type} (A : DiffIntRing R) (affine : Bool) (P : A12Params R) (st : A12State R) : Jet7 R :=
  if affine then jalpha A.ring
  else jshift1 A.ring (jinvSqrt A (jshift2 A.ring (computeTwoDeltaE A.ring P st)))

/-- Derived force in `Jet7 R`: sum_r b_r*X_r - k2*q - (if affine then 0 else k3*q^2 + k4*q^3). -/
def computeForce {R : Type} (C : CRing R) (affine : Bool) (P : A12Params R) (st : A12State R) : Jet7 R :=
  let bathForce := jlistSum C ((P.modes.zip st.Xs).map (fun (m, X) => jscale C m.b X))
  let linForce := jsub C bathForce (jscale C P.k2 st.q)
  if affine then linForce
  else
    let q2 := jmul C st.q st.q
    let q3 := jmul C q2 st.q
    jsub C linForce (jadd C (jscale C P.k3 q2) (jscale C P.k4 q3))

/-- ONE exact coupled Picard-iteration step for the A12(a) ODE system in `Jet7 R`. -/
def a12PicardStep {R : Type} (A : DiffIntRing R) (affine : Bool) (P : A12Params R)
    (st : A12State R) : A12State R :=
  let vInv := computeVInv A affine P st
  let qRhs := jmul A.ring (jmul A.ring (jconst A.ring P.j) st.p) vInv
  let pRhs := jmul A.ring (computeForce A.ring affine P st) vInv
  let nextXs := (P.modes.zip st.Ys).map (fun (m, Y) =>
    let xRhs := jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv)) (jscale A.ring m.b qRhs)
    jint A xRhs (jconst A.ring m.X0))
  let nextYs := (P.modes.zip st.Xs).map (fun (m, X) =>
    let yRhs := jscale A.ring (A.ring.neg m.om) (jmul A.ring X vInv)
    jint A yRhs (jconst A.ring m.Y0))
  { q := jint A qRhs (jzero A.ring)
    p := jint A pRhs (jscale A.ring P.mu (jalpha A.ring))
    Xs := nextXs
    Ys := nextYs }

/-- Iterate a function n times. -/
def iterN {T : Type} : Nat → (T → T) → T → T
  | 0, _, x => x
  | n + 1, f, x => f (iterN n f x)

/-- First-principles 7-step Picard solver for the coupled A12(a) ODE in `Jet7 R`
    (exact fixed point through order alpha^7 by strict contractivity). -/
def solveA12Ode7 {R : Type} (A : DiffIntRing R) (affine : Bool) (P : A12Params R) : A12State R :=
  iterN 7 (a12PicardStep A affine P) (a12InitState A.ring P)

/-! ### Part C2.4: Contractivity, Exact Fixed Point, & First-Principles A12(a) Derivation -/

/-- Agreement of two `Jet7 R` elements through order k (i.e. on c0..c_k). -/
def JetEqUpTo {R : Type} (k : Nat) (a b : Jet7 R) : Prop :=
  (0 ≤ k → a.c0 = b.c0) ∧
  (1 ≤ k → a.c1 = b.c1) ∧
  (2 ≤ k → a.c2 = b.c2) ∧
  (3 ≤ k → a.c3 = b.c3) ∧
  (4 ≤ k → a.c4 = b.c4) ∧
  (5 ≤ k → a.c5 = b.c5) ∧
  (6 ≤ k → a.c6 = b.c6) ∧
  (7 ≤ k → a.c7 = b.c7)

/-- Agreement of two `A12State R` elements through order k (with matching list lengths). -/
def StateEqUpTo {R : Type} (k : Nat) (s1 s2 : A12State R) : Prop :=
  JetEqUpTo k s1.q s2.q ∧
  JetEqUpTo k s1.p s2.p ∧
  s1.Xs.length = s2.Xs.length ∧
  s1.Ys.length = s2.Ys.length ∧
  (∀ pair, pair ∈ s1.Xs.zip s2.Xs → JetEqUpTo k pair.1 pair.2) ∧
  (∀ pair, pair ∈ s1.Ys.zip s2.Ys → JetEqUpTo k pair.1 pair.2)

theorem jetEq_full {R : Type} {a b : Jet7 R} (h : JetEqUpTo 7 a b) : a = b :=
  Jet7.ext (h.1 (by decide)) (h.2.1 (by decide)) (h.2.2.1 (by decide)) (h.2.2.2.1 (by decide))
           (h.2.2.2.2.1 (by decide)) (h.2.2.2.2.2.1 (by decide)) (h.2.2.2.2.2.2.1 (by decide))
           (h.2.2.2.2.2.2.2 (by decide))

theorem list_eq_of_zip_eq {T : Type} : ∀ (l1 l2 : List T),
    l1.length = l2.length → (∀ p, p ∈ l1.zip l2 → p.1 = p.2) → l1 = l2
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hzip => by
    have hxy : x = y := hzip (x, y) (List.Mem.head _)
    have hxs : xs = ys := list_eq_of_zip_eq xs ys (by simp only [List.length_cons] at hlen; omega)
      (fun p hp => hzip p (List.Mem.tail _ hp))
    rw [hxy, hxs]

theorem stateEq_full {R : Type} {s1 s2 : A12State R} (h : StateEqUpTo 7 s1 s2) : s1 = s2 := by
  cases s1; cases s2
  obtain ⟨hq, hp, hxl, hyl, hx, hy⟩ := h
  simp only at hq hp hxl hyl hx hy
  have hq' := jetEq_full hq
  have hp' := jetEq_full hp
  have hx' := list_eq_of_zip_eq _ _ hxl (fun p hp => jetEq_full (hx p hp))
  have hy' := list_eq_of_zip_eq _ _ hyl (fun p hp => jetEq_full (hy p hp))
  rw [hq', hp', hx', hy']

/-- All-constants assumption on the physical parameters of A12(a):
    mu, k2, k3, k4 and every mode's (om, b, X0, Y0) have D = 0 and ev0 = id. -/
def ParamsConst {R : Type} (A : DiffIntRing R) (P : A12Params R) : Prop :=
  IsConst A P.mu ∧ IsConst A P.k2 ∧ IsConst A P.k3 ∧ IsConst A P.k4 ∧
  ∀ m, m ∈ P.modes → IsConst A m.om ∧ IsConst A m.b ∧ IsConst A m.X0 ∧ IsConst A m.Y0

theorem jetEq_add {R : Type} (C : CRing R) (k : Nat) {a1 a2 b1 b2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) (hb : JetEqUpTo k b1 b2) :
    JetEqUpTo k (jadd C a1 b1) (jadd C a2 b2) := by
  refine ⟨fun h => by simp only [jadd, ha.1 h, hb.1 h],
          fun h => by simp only [jadd, ha.2.1 h, hb.2.1 h],
          fun h => by simp only [jadd, ha.2.2.1 h, hb.2.2.1 h],
          fun h => by simp only [jadd, ha.2.2.2.1 h, hb.2.2.2.1 h],
          fun h => by simp only [jadd, ha.2.2.2.2.1 h, hb.2.2.2.2.1 h],
          fun h => by simp only [jadd, ha.2.2.2.2.2.1 h, hb.2.2.2.2.2.1 h],
          fun h => by simp only [jadd, ha.2.2.2.2.2.2.1 h, hb.2.2.2.2.2.2.1 h],
          fun h => by simp only [jadd, ha.2.2.2.2.2.2.2 h, hb.2.2.2.2.2.2.2 h]⟩

theorem jetEq_sub {R : Type} (C : CRing R) (k : Nat) {a1 a2 b1 b2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) (hb : JetEqUpTo k b1 b2) :
    JetEqUpTo k (jsub C a1 b1) (jsub C a2 b2) := by
  refine jetEq_add C k ha ?_
  refine ⟨fun h => by simp only [jneg, hb.1 h],
          fun h => by simp only [jneg, hb.2.1 h],
          fun h => by simp only [jneg, hb.2.2.1 h],
          fun h => by simp only [jneg, hb.2.2.2.1 h],
          fun h => by simp only [jneg, hb.2.2.2.2.1 h],
          fun h => by simp only [jneg, hb.2.2.2.2.2.1 h],
          fun h => by simp only [jneg, hb.2.2.2.2.2.2.1 h],
          fun h => by simp only [jneg, hb.2.2.2.2.2.2.2 h]⟩

theorem jetEq_scale {R : Type} (C : CRing R) (k : Nat) (c : R) {a1 a2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) : JetEqUpTo k (jscale C c a1) (jscale C c a2) := by
  refine ⟨fun h => by simp only [jscale, ha.1 h],
          fun h => by simp only [jscale, ha.2.1 h],
          fun h => by simp only [jscale, ha.2.2.1 h],
          fun h => by simp only [jscale, ha.2.2.2.1 h],
          fun h => by simp only [jscale, ha.2.2.2.2.1 h],
          fun h => by simp only [jscale, ha.2.2.2.2.2.1 h],
          fun h => by simp only [jscale, ha.2.2.2.2.2.2.1 h],
          fun h => by simp only [jscale, ha.2.2.2.2.2.2.2 h]⟩

theorem jetEq_half {R : Type} (A : DiffIntRing R) (k : Nat) {a1 a2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) : JetEqUpTo k (jhalf A a1) (jhalf A a2) := by
  refine ⟨fun h => by simp only [jhalf, ha.1 h],
          fun h => by simp only [jhalf, ha.2.1 h],
          fun h => by simp only [jhalf, ha.2.2.1 h],
          fun h => by simp only [jhalf, ha.2.2.2.1 h],
          fun h => by simp only [jhalf, ha.2.2.2.2.1 h],
          fun h => by simp only [jhalf, ha.2.2.2.2.2.1 h],
          fun h => by simp only [jhalf, ha.2.2.2.2.2.2.1 h],
          fun h => by simp only [jhalf, ha.2.2.2.2.2.2.2 h]⟩

theorem jetEq_int {R : Type} (A : DiffIntRing R) (k : Nat) {r1 r2 init : Jet7 R}
    (hr : JetEqUpTo k r1 r2) : JetEqUpTo k (jint A r1 init) (jint A r2 init) := by
  apply jetEq_add A.ring k ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                             fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun h => by simp only [hr.1 h],
          fun h => by simp only [hr.2.1 h],
          fun h => by simp only [hr.2.2.1 h],
          fun h => by simp only [hr.2.2.2.1 h],
          fun h => by simp only [hr.2.2.2.2.1 h],
          fun h => by simp only [hr.2.2.2.2.2.1 h],
          fun h => by simp only [hr.2.2.2.2.2.2.1 h],
          fun h => by simp only [hr.2.2.2.2.2.2.2 h]⟩

theorem jetEq_mul {R : Type} (C : CRing R) (k : Nat) {a1 a2 b1 b2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) (hb : JetEqUpTo k b1 b2) :
    JetEqUpTo k (jmul C a1 b1) (jmul C a2 b2) := by
  refine ⟨fun h => by simp only [jmul, ha.1 h, hb.1 h],
          fun h => by simp only [jmul, ha.1 (by omega), ha.2.1 h, hb.1 (by omega), hb.2.1 h],
          fun h => by simp only [jmul, ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 h,
                                 hb.1 (by omega), hb.2.1 (by omega), hb.2.2.1 h],
          fun h => by simp only [jmul, ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega),
                                 ha.2.2.2.1 h, hb.1 (by omega), hb.2.1 (by omega), hb.2.2.1 (by omega),
                                 hb.2.2.2.1 h],
          fun h => by simp only [jmul, ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega),
                                 ha.2.2.2.1 (by omega), ha.2.2.2.2.1 h,
                                 hb.1 (by omega), hb.2.1 (by omega), hb.2.2.1 (by omega),
                                 hb.2.2.2.1 (by omega), hb.2.2.2.2.1 h],
          fun h => by simp only [jmul, ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega),
                                 ha.2.2.2.1 (by omega), ha.2.2.2.2.1 (by omega), ha.2.2.2.2.2.1 h,
                                 hb.1 (by omega), hb.2.1 (by omega), hb.2.2.1 (by omega),
                                 hb.2.2.2.1 (by omega), hb.2.2.2.2.1 (by omega), hb.2.2.2.2.2.1 h],
          fun h => by simp only [jmul, ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega),
                                 ha.2.2.2.1 (by omega), ha.2.2.2.2.1 (by omega), ha.2.2.2.2.2.1 (by omega),
                                 ha.2.2.2.2.2.2.1 h,
                                 hb.1 (by omega), hb.2.1 (by omega), hb.2.2.1 (by omega),
                                 hb.2.2.2.1 (by omega), hb.2.2.2.2.1 (by omega), hb.2.2.2.2.2.1 (by omega),
                                 hb.2.2.2.2.2.2.1 h],
          fun h => by simp only [jmul, ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega),
                                 ha.2.2.2.1 (by omega), ha.2.2.2.2.1 (by omega), ha.2.2.2.2.2.1 (by omega),
                                 ha.2.2.2.2.2.2.1 (by omega), ha.2.2.2.2.2.2.2 h,
                                 hb.1 (by omega), hb.2.1 (by omega), hb.2.2.1 (by omega),
                                 hb.2.2.2.1 (by omega), hb.2.2.2.2.1 (by omega), hb.2.2.2.2.2.1 (by omega),
                                 hb.2.2.2.2.2.2.1 (by omega), hb.2.2.2.2.2.2.2 h]⟩

/-- Multiplication by any jet with c0 = 0 strictly raises agreement order from k to k + 1! -/
theorem jetEq_mul_shift {R : Type} (C : CRing R) (k : Nat) {a1 a2 b1 b2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) (hb : JetEqUpTo (k + 1) b1 b2)
    (hb0 : b1.c0 = C.zero) :
    JetEqUpTo (k + 1) (jmul C a1 b1) (jmul C a2 b2) := by
  have hb20 : b2.c0 = C.zero := by rw [← hb.1 (by omega), hb0]
  refine ⟨fun _ => by simp only [jmul, hb0, hb20, mul_zero],
          fun h => by simp only [jmul, hb0, hb20, mul_zero, add_zero, ha.1 (by omega), hb.2.1 h],
          fun h => by simp only [jmul, hb0, hb20, mul_zero, add_zero,
                                 ha.1 (by omega), ha.2.1 (by omega), hb.2.1 (by omega), hb.2.2.1 h],
          fun h => by simp only [jmul, hb0, hb20, mul_zero, add_zero,
                                 ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega),
                                 hb.2.1 (by omega), hb.2.2.1 (by omega), hb.2.2.2.1 h],
          fun h => by simp only [jmul, hb0, hb20, mul_zero, add_zero,
                                 ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega), ha.2.2.2.1 (by omega),
                                 hb.2.1 (by omega), hb.2.2.1 (by omega), hb.2.2.2.1 (by omega), hb.2.2.2.2.1 h],
          fun h => by simp only [jmul, hb0, hb20, mul_zero, add_zero,
                                 ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega), ha.2.2.2.1 (by omega),
                                 ha.2.2.2.2.1 (by omega),
                                 hb.2.1 (by omega), hb.2.2.1 (by omega), hb.2.2.2.1 (by omega),
                                 hb.2.2.2.2.1 (by omega), hb.2.2.2.2.2.1 h],
          fun h => by simp only [jmul, hb0, hb20, mul_zero, add_zero,
                                 ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega), ha.2.2.2.1 (by omega),
                                 ha.2.2.2.2.1 (by omega), ha.2.2.2.2.2.1 (by omega),
                                 hb.2.1 (by omega), hb.2.2.1 (by omega), hb.2.2.2.1 (by omega),
                                 hb.2.2.2.2.1 (by omega), hb.2.2.2.2.2.1 (by omega), hb.2.2.2.2.2.2.1 h],
          fun h => by simp only [jmul, hb0, hb20, mul_zero, add_zero,
                                 ha.1 (by omega), ha.2.1 (by omega), ha.2.2.1 (by omega), ha.2.2.2.1 (by omega),
                                 ha.2.2.2.2.1 (by omega), ha.2.2.2.2.2.1 (by omega), ha.2.2.2.2.2.2.1 (by omega),
                                 hb.2.1 (by omega), hb.2.2.1 (by omega), hb.2.2.2.1 (by omega),
                                 hb.2.2.2.2.1 (by omega), hb.2.2.2.2.2.1 (by omega), hb.2.2.2.2.2.2.1 (by omega),
                                 hb.2.2.2.2.2.2.2 h]⟩

theorem jetEq_shift1 {R : Type} (C : CRing R) (k : Nat) {a1 a2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) : JetEqUpTo (k + 1) (jshift1 C a1) (jshift1 C a2) := by
  refine ⟨fun _ => rfl,
          fun _ => ha.1 (by omega),
          fun h => ha.2.1 (by omega),
          fun h => ha.2.2.1 (by omega),
          fun h => ha.2.2.2.1 (by omega),
          fun h => ha.2.2.2.2.1 (by omega),
          fun h => ha.2.2.2.2.2.1 (by omega),
          fun h => ha.2.2.2.2.2.2.1 (by omega)⟩

theorem jetEq_shift2 {R : Type} (C : CRing R) (k : Nat) {a1 a2 : Jet7 R}
    (ha : JetEqUpTo k a1 a2) : JetEqUpTo (k + 2) (jshift2 C a1) (jshift2 C a2) := by
  refine ⟨fun _ => rfl,
          fun _ => rfl,
          fun _ => ha.1 (by omega),
          fun h => ha.2.1 (by omega),
          fun h => ha.2.2.1 (by omega),
          fun h => ha.2.2.2.1 (by omega),
          fun h => ha.2.2.2.2.1 (by omega),
          fun h => ha.2.2.2.2.2.1 (by omega)⟩

theorem jetEq_mono {R : Type} {k1 k2 : Nat} (hle : k1 ≤ k2) {a b : Jet7 R}
    (h : JetEqUpTo k2 a b) : JetEqUpTo k1 a b :=
  ⟨fun h0 => h.1 (by omega), fun h1 => h.2.1 (by omega), fun h2 => h.2.2.1 (by omega),
   fun h3 => h.2.2.2.1 (by omega), fun h4 => h.2.2.2.2.1 (by omega),
   fun h5 => h.2.2.2.2.2.1 (by omega), fun h6 => h.2.2.2.2.2.2.1 (by omega),
   fun h7 => h.2.2.2.2.2.2.2 (by omega)⟩

theorem jetEq_jlistSum {R : Type} (C : CRing R) (k : Nat) :
    ∀ (l1 l2 : List (Jet7 R)), l1.length = l2.length →
      (∀ p, p ∈ l1.zip l2 → JetEqUpTo k p.1 p.2) →
      JetEqUpTo k (jlistSum C l1) (jlistSum C l2)
  | [], [], _, _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                     fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | x :: xs, y :: ys, hlen, hzip => by
    simp only [jlistSum]
    exact jetEq_add C k (hzip (x, y) (List.Mem.head _))
      (jetEq_jlistSum C k xs ys (by simp only [List.length_cons] at hlen; omega)
        (fun p hp => hzip p (List.Mem.tail _ hp)))

/-- Strict contractivity of `a12PicardStep`: if two valid states (matching `P.modes.length`)
    agree through order k, their Picard images agree through order k + 1! -/
theorem a12PicardStep_contractive {R : Type} (A : DiffIntRing R) (affine : Bool)
    (P : A12Params R) (k : Nat) (s1 s2 : A12State R)
    (hl1x : s1.Xs.length = P.modes.length) (hl1y : s1.Ys.length = P.modes.length)
    (heq : StateEqUpTo k s1 s2) :
    StateEqUpTo (k + 1) (a12PicardStep A affine P s1) (a12PicardStep A affine P s2) := by
  let C := A.ring
  obtain ⟨hq, hp, hxl, hyl, hxs, hys⟩ := heq
  have hl2x : s2.Xs.length = P.modes.length := by omega
  have hl2y : s2.Ys.length = P.modes.length := by omega
  -- 1. computeVInv agrees through order k + 1 (in fact k + 3!) and has c0 = 0
  have hv_eq : JetEqUpTo (k + 1) (computeVInv A affine P s1) (computeVInv A affine P s2) := by
    cases affine with
    | true =>
      simp only [computeVInv, ↓reduceIte]
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
             fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    | false =>
      simp only [computeVInv, Bool.false_eq_true, ↓reduceIte]
      have hdE : JetEqUpTo k (computeTwoDeltaE C P s1) (computeTwoDeltaE C P s2) := by
        unfold computeTwoDeltaE
        apply jetEq_add C k
        · apply jetEq_add C k
          · exact jetEq_mul C k ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                                  fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                    (jetEq_mul C k hp hp)
          · exact jetEq_scale C k P.k2 (jetEq_mul C k hq hq)
        · -- List sum of bath energy terms
          have hmap : ∀ (ms : List (BathMode R)) (x1 x2 y1 y2 : List (Jet7 R)),
              x1.length = ms.length → x2.length = ms.length →
              y1.length = ms.length → y2.length = ms.length →
              (∀ p, p ∈ x1.zip x2 → JetEqUpTo k p.1 p.2) →
              (∀ p, p ∈ y1.zip y2 → JetEqUpTo k p.1 p.2) →
              JetEqUpTo k
                (jlistSum C ((ms.zip (x1.zip y1)).map (fun (m, (X, Y)) =>
                  jsub C (jadd C (jmul C X X) (jmul C Y Y))
                         (jconst C (C.add (C.mul m.X0 m.X0) (C.mul m.Y0 m.Y0))))))
                (jlistSum C ((ms.zip (x2.zip y2)).map (fun (m, (X, Y)) =>
                  jsub C (jadd C (jmul C X X) (jmul C Y Y))
                         (jconst C (C.add (C.mul m.X0 m.X0) (C.mul m.Y0 m.Y0)))))) := by
            intro ms
            induction ms with
            | nil =>
              intro x1 x2 y1 y2 _ _ _ _ _ _
              simp only [List.zip_nil_left, List.map_nil, jlistSum]
              exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                     fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
            | cons m ms ih =>
              intro x1 x2 y1 y2 hx1 hx2 hy1 hy2 hzx hzy
              cases x1 with | nil => simp only [List.length_nil, List.length_cons] at hx1; exact False.elim (by omega) | cons a1 as1 =>
              cases x2 with | nil => simp only [List.length_nil, List.length_cons] at hx2; exact False.elim (by omega) | cons a2 as2 =>
              cases y1 with | nil => simp only [List.length_nil, List.length_cons] at hy1; exact False.elim (by omega) | cons b1 bs1 =>
              cases y2 with | nil => simp only [List.length_nil, List.length_cons] at hy2; exact False.elim (by omega) | cons b2 bs2 =>
              simp only [List.zip_cons_cons, List.map_cons, jlistSum]
              apply jetEq_add C k
              · apply jetEq_sub C k
                · exact jetEq_add C k
                    (jetEq_mul C k (hzx (a1, a2) (List.Mem.head _)) (hzx (a1, a2) (List.Mem.head _)))
                    (jetEq_mul C k (hzy (b1, b2) (List.Mem.head _)) (hzy (b1, b2) (List.Mem.head _)))
                · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                         fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
              · exact ih as1 as2 bs1 bs2
                  (by simp only [List.length_cons] at hx1; omega)
                  (by simp only [List.length_cons] at hx2; omega)
                  (by simp only [List.length_cons] at hy1; omega)
                  (by simp only [List.length_cons] at hy2; omega)
                  (fun p hp => hzx p (List.Mem.tail _ hp))
                  (fun p hp => hzy p (List.Mem.tail _ hp))
          exact hmap P.modes s1.Xs s2.Xs s1.Ys s2.Ys hl1x hl2x hl1y hl2y hxs hys
      have hsh2 : JetEqUpTo (k + 2) (jshift2 C (computeTwoDeltaE C P s1))
                                     (jshift2 C (computeTwoDeltaE C P s2)) :=
        jetEq_shift2 C k hdE
      have hinv : JetEqUpTo (k + 2) (jinvSqrt A (jshift2 C (computeTwoDeltaE C P s1)))
                                     (jinvSqrt A (jshift2 C (computeTwoDeltaE C P s2))) := by
        unfold jinvSqrt
        have hX2 := jetEq_mul C (k + 2) hsh2 hsh2
        have hX3 := jetEq_mul C (k + 2) hX2 hsh2
        apply jetEq_add C (k + 2)
        · exact jetEq_add C (k + 2)
            ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
             fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
            (jetEq_half A (k + 2) hsh2)
        · exact jetEq_add C (k + 2)
            (jetEq_half A (k + 2) (jetEq_half A (k + 2) (jetEq_half A (k + 2) (jetEq_scale C (k + 2) _ hX2))))
            (jetEq_half A (k + 2) (jetEq_half A (k + 2) (jetEq_half A (k + 2) (jetEq_half A (k + 2) (jetEq_scale C (k + 2) _ hX3)))))
      exact jetEq_mono (by omega : k + 1 ≤ k + 2 + 1) (jetEq_shift1 C (k + 2) hinv)
  have hv0 : (computeVInv A affine P s1).c0 = C.zero := by
    cases affine <;> rfl
  -- 2. qRhs agrees through k + 1
  have hqRhs : JetEqUpTo (k + 1)
      (jmul C (jmul C (jconst C P.j) s1.p) (computeVInv A affine P s1))
      (jmul C (jmul C (jconst C P.j) s2.p) (computeVInv A affine P s2)) :=
    jetEq_mul_shift C k
      (jetEq_mul C k ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hp)
      hv_eq hv0
  -- 3. force agrees through k -> pRhs agrees through k + 1
  have hforce : JetEqUpTo k (computeForce C affine P s1) (computeForce C affine P s2) := by
    unfold computeForce
    have hbf : JetEqUpTo k
        (jlistSum C ((P.modes.zip s1.Xs).map (fun (m, X) => jscale C m.b X)))
        (jlistSum C ((P.modes.zip s2.Xs).map (fun (m, X) => jscale C m.b X))) := by
      have hmap : ∀ (ms : List (BathMode R)) (x1 x2 : List (Jet7 R)),
          x1.length = ms.length → x2.length = ms.length →
          (∀ p, p ∈ x1.zip x2 → JetEqUpTo k p.1 p.2) →
          JetEqUpTo k (jlistSum C ((ms.zip x1).map (fun (m, X) => jscale C m.b X)))
                      (jlistSum C ((ms.zip x2).map (fun (m, X) => jscale C m.b X))) := by
        intro ms
        induction ms with
        | nil =>
          intro x1 x2 _ _ _
          simp only [List.zip_nil_left, List.map_nil, jlistSum]
          exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                 fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        | cons m ms ih =>
          intro x1 x2 hx1 hx2 hzx
          cases x1 with | nil => simp only [List.length_nil, List.length_cons] at hx1; exact False.elim (by omega) | cons a1 as1 =>
          cases x2 with | nil => simp only [List.length_nil, List.length_cons] at hx2; exact False.elim (by omega) | cons a2 as2 =>
          simp only [List.zip_cons_cons, List.map_cons, jlistSum]
          exact jetEq_add C k (jetEq_scale C k m.b (hzx (a1, a2) (List.Mem.head _)))
            (ih as1 as2 (by simp only [List.length_cons] at hx1; omega)
              (by simp only [List.length_cons] at hx2; omega)
              (fun p hp => hzx p (List.Mem.tail _ hp)))
      exact hmap P.modes s1.Xs s2.Xs hl1x hl2x hxs
    have hlin := jetEq_sub C k hbf (jetEq_scale C k P.k2 hq)
    cases affine with
    | true => exact hlin
    | false =>
      have hq2 := jetEq_mul C k hq hq
      have hq3 := jetEq_mul C k hq2 hq
      exact jetEq_sub C k hlin (jetEq_add C k (jetEq_scale C k P.k3 hq2) (jetEq_scale C k P.k4 hq3))
  have hpRhs : JetEqUpTo (k + 1)
      (jmul C (computeForce C affine P s1) (computeVInv A affine P s1))
      (jmul C (computeForce C affine P s2) (computeVInv A affine P s2)) :=
    jetEq_mul_shift C k hforce hv_eq hv0
  -- 4. Assemble StateEqUpTo (k + 1)
  refine ⟨jetEq_int A (k + 1) hqRhs, jetEq_int A (k + 1) hpRhs, ?_, ?_, ?_, ?_⟩
  · simp only [a12PicardStep, List.length_map, List.length_zip, hl1y, hl2y, Nat.min_self]
  · simp only [a12PicardStep, List.length_map, List.length_zip, hl1x, hl2x, Nat.min_self]
  · simp only [a12PicardStep]
    have hnextX : ∀ (ms : List (BathMode R)) (y1 y2 : List (Jet7 R)),
        y1.length = ms.length → y2.length = ms.length →
        (∀ p, p ∈ y1.zip y2 → JetEqUpTo k p.1 p.2) →
        ∀ p, p ∈ ((ms.zip y1).map (fun (m, Y) =>
            jint A (jsub C (jscale C m.om (jmul C Y (computeVInv A affine P s1)))
                           (jscale C m.b (jmul C (jmul C (jconst C P.j) s1.p) (computeVInv A affine P s1))))
                   (jconst C m.X0))).zip
          ((ms.zip y2).map (fun (m, Y) =>
            jint A (jsub C (jscale C m.om (jmul C Y (computeVInv A affine P s2)))
                           (jscale C m.b (jmul C (jmul C (jconst C P.j) s2.p) (computeVInv A affine P s2))))
                   (jconst C m.X0))) →
        JetEqUpTo (k + 1) p.1 p.2 := by
      intro ms
      induction ms with
      | nil => intro y1 y2 _ _ _ p hp; simp only [List.zip_nil_left, List.map_nil] at hp; cases hp
      | cons m ms ih =>
        intro y1 y2 hy1 hy2 hzy p hp
        cases y1 with | nil => simp only [List.length_nil, List.length_cons] at hy1; exact False.elim (by omega) | cons b1 bs1 =>
        cases y2 with | nil => simp only [List.length_nil, List.length_cons] at hy2; exact False.elim (by omega) | cons b2 bs2 =>
        simp only [List.zip_cons_cons, List.map_cons] at hp
        cases hp with
        | head =>
          apply jetEq_int A (k + 1)
          apply jetEq_sub C (k + 1)
          · exact jetEq_scale C (k + 1) m.om (jetEq_mul_shift C k (hzy (b1, b2) (List.Mem.head _)) hv_eq hv0)
          · exact jetEq_scale C (k + 1) m.b hqRhs
        | tail _ htail =>
          exact ih bs1 bs2 (by simp only [List.length_cons] at hy1; omega)
            (by simp only [List.length_cons] at hy2; omega)
            (fun q hq' => hzy q (List.Mem.tail _ hq')) p htail
    exact hnextX P.modes s1.Ys s2.Ys hl1y hl2y hys
  · simp only [a12PicardStep]
    have hnextY : ∀ (ms : List (BathMode R)) (x1 x2 : List (Jet7 R)),
        x1.length = ms.length → x2.length = ms.length →
        (∀ p, p ∈ x1.zip x2 → JetEqUpTo k p.1 p.2) →
        ∀ p, p ∈ ((ms.zip x1).map (fun (m, X) =>
            jint A (jscale C (C.neg m.om) (jmul C X (computeVInv A affine P s1))) (jconst C m.Y0))).zip
          ((ms.zip x2).map (fun (m, X) =>
            jint A (jscale C (C.neg m.om) (jmul C X (computeVInv A affine P s2))) (jconst C m.Y0))) →
        JetEqUpTo (k + 1) p.1 p.2 := by
      intro ms
      induction ms with
      | nil => intro x1 x2 _ _ _ p hp; simp only [List.zip_nil_left, List.map_nil] at hp; cases hp
      | cons m ms ih =>
        intro x1 x2 hx1 hx2 hzx p hp
        cases x1 with | nil => simp only [List.length_nil, List.length_cons] at hx1; exact False.elim (by omega) | cons a1 as1 =>
        cases x2 with | nil => simp only [List.length_nil, List.length_cons] at hx2; exact False.elim (by omega) | cons a2 as2 =>
        simp only [List.zip_cons_cons, List.map_cons] at hp
        cases hp with
        | head =>
          apply jetEq_int A (k + 1)
          exact jetEq_scale C (k + 1) (C.neg m.om) (jetEq_mul_shift C k (hzx (a1, a2) (List.Mem.head _)) hv_eq hv0)
        | tail _ htail =>
          exact ih as1 as2 (by simp only [List.length_cons] at hx1; omega)
            (by simp only [List.length_cons] at hx2; omega)
            (fun q hq' => hzx q (List.Mem.tail _ hq')) p htail
    exact hnextY P.modes s1.Xs s2.Xs hl1x hl2x hxs

theorem a12PicardStep_preserves_lengths {R : Type} (A : DiffIntRing R) (affine : Bool)
    (P : A12Params R) (st : A12State R)
    (hlx : st.Xs.length = P.modes.length) (hly : st.Ys.length = P.modes.length) :
    (a12PicardStep A affine P st).Xs.length = P.modes.length ∧
    (a12PicardStep A affine P st).Ys.length = P.modes.length := by
  simp only [a12PicardStep, List.length_map, List.length_zip, hlx, hly, Nat.min_self, and_self]

theorem iterN_lengths {R : Type} (A : DiffIntRing R) (affine : Bool) (P : A12Params R) (n : Nat) :
    (iterN n (a12PicardStep A affine P) (a12InitState A.ring P)).Xs.length = P.modes.length ∧
    (iterN n (a12PicardStep A affine P) (a12InitState A.ring P)).Ys.length = P.modes.length := by
  induction n with
  | zero => simp only [iterN, a12InitState, List.length_map, and_self]
  | succ n ih => exact a12PicardStep_preserves_lengths A affine P _ ih.1 ih.2

/-- Base step (order 0): the first Picard iterate agrees with the initial state at order alpha^0. -/
theorem a12PicardStep_init_eq0 {R : Type} (A : DiffIntRing R) (affine : Bool) (P : A12Params R) :
    StateEqUpTo 0 (a12PicardStep A affine P (a12InitState A.ring P)) (a12InitState A.ring P) := by
  have hv0 : (computeVInv A affine P (a12InitState A.ring P)).c0 = A.ring.zero := by
    cases affine <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => by
              show (jint A (jmul A.ring (jmul A.ring (jconst A.ring P.j) (a12InitState A.ring P).p)
                                        (computeVInv A affine P (a12InitState A.ring P))) (jzero A.ring)).c0 = A.ring.zero
              simp only [jint, jadd, jmul, jzero, hv0, mul_zero, A.I_zero, A.ring.zero_add],
            fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun h => absurd h (by decide)⟩
  · refine ⟨fun _ => by
              show (jint A (jmul A.ring (computeForce A.ring affine P (a12InitState A.ring P))
                                        (computeVInv A affine P (a12InitState A.ring P)))
                           (jscale A.ring P.mu (jalpha A.ring))).c0 = (jscale A.ring P.mu (jalpha A.ring)).c0
              simp only [jint, jadd, jmul, jscale, jalpha, hv0, mul_zero, A.I_zero, A.ring.zero_add],
            fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun h => absurd h (by decide)⟩
  · simp only [a12PicardStep, a12InitState, List.length_map, List.length_zip, Nat.min_self]
  · simp only [a12PicardStep, a12InitState, List.length_map, List.length_zip, Nat.min_self]
  · intro p hp
    have hmem : ∀ (ms : List (BathMode R)) (v : Jet7 R), v.c0 = A.ring.zero →
        ∀ p, p ∈ ((ms.zip (ms.map (fun m => jconst A.ring m.Y0))).map (fun (m, Y) =>
          jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y v))
                         (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) (jscale A.ring P.mu (jalpha A.ring))) v)))
                 (jconst A.ring m.X0))).zip (ms.map (fun m => jconst A.ring m.X0)) →
        JetEqUpTo 0 p.1 p.2 := by
      intro ms v hv0'
      induction ms with
      | nil => intro p hp'; simp only [List.zip_nil_left, List.map_nil] at hp'; cases hp'
      | cons m ms ih =>
        intro p hp'
        simp only [List.map_cons, List.zip_cons_cons] at hp'
        cases hp' with
        | head =>
          refine ⟨fun _ => by simp only [jint, jadd, jsub, jneg, jscale, jmul, jconst, hv0',
                                         mul_zero, neg_zero, add_zero, A.I_zero],
                  fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                  fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                  fun h => absurd h (by decide)⟩
        | tail _ ht => exact ih p ht
    exact hmem P.modes (computeVInv A affine P (a12InitState A.ring P)) hv0 p hp
  · intro p hp
    have hmem : ∀ (ms : List (BathMode R)) (v : Jet7 R), v.c0 = A.ring.zero →
        ∀ p, p ∈ ((ms.zip (ms.map (fun m => jconst A.ring m.X0))).map (fun (m, X) =>
          jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X v)) (jconst A.ring m.Y0))).zip (ms.map (fun m => jconst A.ring m.Y0)) →
        JetEqUpTo 0 p.1 p.2 := by
      intro ms v hv0'
      induction ms with
      | nil => intro p hp'; simp only [List.zip_nil_left, List.map_nil] at hp'; cases hp'
      | cons m ms ih =>
        intro p hp'
        simp only [List.map_cons, List.zip_cons_cons] at hp'
        cases hp' with
        | head =>
          refine ⟨fun _ => by simp only [jint, jadd, jscale, jmul, jconst, hv0',
                                         mul_zero, add_zero, A.I_zero],
                  fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                  fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                  fun h => absurd h (by decide)⟩
        | tail _ ht => exact ih p ht
    exact hmem P.modes (computeVInv A affine P (a12InitState A.ring P)) hv0 p hp

/-- Theorem C2.1 (Exact Picard Fixed-Point Theorem in `Jet7 R`):
    For EVERY DiffIntRing R, EVERY parameter bundle P, and both affine/full systems,
    the 7-step Picard iterate `solveA12Ode7 A affine P` is an EXACT FIXED POINT
    of the coupled integral ODE operator `a12PicardStep A affine P`! -/
theorem a12a_ode_fixed_point_7jet {R : Type} (A : DiffIntRing R) (affine : Bool) (P : A12Params R) :
    a12PicardStep A affine P (solveA12Ode7 A affine P) = solveA12Ode7 A affine P := by
  have hind : ∀ n : Nat,
      StateEqUpTo n (iterN (n + 1) (a12PicardStep A affine P) (a12InitState A.ring P))
                    (iterN n (a12PicardStep A affine P) (a12InitState A.ring P)) := by
    intro n
    induction n with
    | zero => exact a12PicardStep_init_eq0 A affine P
    | succ n ih =>
      have hl := iterN_lengths A affine P (n + 1)
      exact a12PicardStep_contractive A affine P n _ _ hl.1 hl.2 ih
  exact stateEq_full (hind 7)

/-- Helper: bath energy order-1 vanishes and order-2 equals -F * I(q2') for any fixed point! -/
theorem bath_energy_derived_orders_0_1_2 {R : Type} (A : DiffIntRing R)
    (ms : List (BathMode R)) (Xs Ys : List (Jet7 R)) (q2p : R)
    (hconst : ∀ m, m ∈ ms → IsConst A m.om ∧ IsConst A m.b ∧ IsConst A m.X0 ∧ IsConst A m.Y0)
    (hlx : Xs.length = ms.length) (hly : Ys.length = ms.length)
    (hX0 : ∀ t, t ∈ ms.zip Xs → t.2.c0 = t.1.X0)
    (hY0 : ∀ t, t ∈ ms.zip Ys → t.2.c0 = t.1.Y0)
    (hX1 : ∀ t, t ∈ ms.zip Xs → t.2.c1 = A.I (A.ring.mul t.1.om t.1.Y0))
    (hY1 : ∀ t, t ∈ ms.zip Ys → t.2.c1 = A.I (A.ring.mul (A.ring.neg t.1.om) t.1.X0))
    (hX2 : ∀ t, t ∈ ms.zip (Xs.zip Ys) →
      t.2.1.c2 = A.I (rsub A.ring (A.ring.mul t.1.om t.2.2.c1) (A.ring.mul t.1.b q2p)))
    (hY2 : ∀ t, t ∈ ms.zip (Xs.zip Ys) →
      t.2.2.c2 = A.I (A.ring.mul (A.ring.neg t.1.om) t.2.1.c1)) :
    let bathSum := jlistSum A.ring ((ms.zip (Xs.zip Ys)).map (fun (m, (X, Y)) =>
      jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                  (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))
    bathSum.c0 = A.ring.zero ∧
    bathSum.c1 = A.ring.zero ∧
    bathSum.c2 = A.ring.neg (A.ring.mul (ofInt A.ring 2) (A.ring.mul (totalForcing A.ring ms) (A.I q2p))) := by
  induction ms generalizing Xs Ys with
  | nil =>
    simp only [List.zip_nil_left, List.map_nil, jlistSum, jzero, totalForcing, rlistSum,
               zero_mul, mul_zero, neg_zero, and_self]
  | cons m ms ih =>
    cases Xs with | nil => simp only [List.length_nil, List.length_cons] at hlx; exact False.elim (by omega) | cons X Xs' =>
    cases Ys with | nil => simp only [List.length_nil, List.length_cons] at hly; exact False.elim (by omega) | cons Y Ys' =>
    have ⟨hom, hb, hx0c, hy0c⟩ := hconst m (List.Mem.head _)
    have hX0m : X.c0 = m.X0 := hX0 (m, X) (List.Mem.head _)
    have hY0m : Y.c0 = m.Y0 := hY0 (m, Y) (List.Mem.head _)
    have hX1m : X.c1 = A.I (A.ring.mul m.om m.Y0) := hX1 (m, X) (List.Mem.head _)
    have hY1m : Y.c1 = A.I (A.ring.mul (A.ring.neg m.om) m.X0) := hY1 (m, Y) (List.Mem.head _)
    have hX2m : X.c2 = A.I (rsub A.ring (A.ring.mul m.om Y.c1) (A.ring.mul m.b q2p)) := hX2 (m, (X, Y)) (List.Mem.head _)
    have hY2m : Y.c2 = A.I (A.ring.mul (A.ring.neg m.om) X.c1) := hY2 (m, (X, Y)) (List.Mem.head _)
    -- Single mode order-0: X0^2 + Y0^2 - (X0^2 + Y0^2) = 0
    have hm0 : rsub A.ring (A.ring.add (A.ring.mul X.c0 X.c0) (A.ring.mul Y.c0 Y.c0))
                      (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)) = A.ring.zero := by
      rw [hX0m, hY0m]; simp only [rsub, A.ring.add_neg]
    -- Single mode order-1: (X0*X1 + X1*X0) + (Y0*Y1 + Y1*Y0) = 0 (derived via FTC + Leibniz!)
    have hm1 : A.ring.add (A.ring.add (A.ring.mul X.c0 X.c1) (A.ring.mul X.c1 X.c0))
                     (A.ring.add (A.ring.mul Y.c0 Y.c1) (A.ring.mul Y.c1 Y.c0)) = A.ring.zero := by
      rw [hX0m, hY0m, A.ring.mul_comm X.c1 m.X0, A.ring.mul_comm Y.c1 m.Y0]
      have hpair : A.ring.add (A.ring.mul m.X0 X.c1) (A.ring.mul m.Y0 Y.c1) = A.ring.zero := by
        apply eq_zero_of_D_zero_ev0_zero A
        · rw [A.D_add, D_const_mul A m.X0 X.c1 hx0c, D_const_mul A m.Y0 Y.c1 hy0c,
              hX1m, hY1m, A.D_I, A.D_I, neg_mul, mul_neg]
          have heq : A.ring.mul m.X0 (A.ring.mul m.om m.Y0) = A.ring.mul m.Y0 (A.ring.mul m.om m.X0) := by
            rw [← A.ring.mul_assoc, A.ring.mul_comm m.X0 m.om, A.ring.mul_assoc, A.ring.mul_comm m.X0 m.Y0,
                ← A.ring.mul_assoc, A.ring.mul_comm m.om m.Y0, A.ring.mul_assoc]
          rw [heq, A.ring.add_neg]
        · rw [A.ev0_add, A.ev0_mul, A.ev0_mul, hX1m, hY1m, A.ev0_I, A.ev0_I, mul_zero, mul_zero, A.ring.zero_add]
      rw [add_four, hpair, A.ring.zero_add]
    -- Single mode order-2: 2*(X0*X2 + Y0*Y2) + (X1^2 + Y1^2) = -2 * b * X0 * I(q2p) (derived via FTC + Leibniz!)
    have hm2 : A.ring.add (A.ring.add (A.ring.add (A.ring.mul X.c0 X.c2) (A.ring.mul X.c1 X.c1)) (A.ring.mul X.c2 X.c0))
                     (A.ring.add (A.ring.add (A.ring.mul Y.c0 Y.c2) (A.ring.mul Y.c1 Y.c1)) (A.ring.mul Y.c2 Y.c0)) =
               A.ring.neg (A.ring.mul (ofInt A.ring 2) (A.ring.mul (A.ring.mul m.b m.X0) (A.I q2p))) := by
      rw [hX0m, hY0m]
      let E2 := A.ring.add (A.ring.add (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul X.c1 X.c1)) (A.ring.mul X.c2 m.X0))
                      (A.ring.add (A.ring.add (A.ring.mul m.Y0 Y.c2) (A.ring.mul Y.c1 Y.c1)) (A.ring.mul Y.c2 m.Y0))
      have hE2_eq : E2 = A.ring.add (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul m.Y0 Y.c2))
                               (A.ring.add (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul m.Y0 Y.c2))
                                      (A.ring.add (A.ring.mul X.c1 X.c1) (A.ring.mul Y.c1 Y.c1))) := by
        show A.ring.add (A.ring.add (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul X.c1 X.c1)) (A.ring.mul X.c2 m.X0))
                   (A.ring.add (A.ring.add (A.ring.mul m.Y0 Y.c2) (A.ring.mul Y.c1 Y.c1)) (A.ring.mul Y.c2 m.Y0)) = _
        rw [A.ring.mul_comm X.c2 m.X0, A.ring.mul_comm Y.c2 m.Y0]
        -- Group pairs cleanly using add_four
        rw [add_four A.ring (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul X.c1 X.c1)) (A.ring.mul m.X0 X.c2)
                       (A.ring.add (A.ring.mul m.Y0 Y.c2) (A.ring.mul Y.c1 Y.c1)) (A.ring.mul m.Y0 Y.c2)]
        rw [add_four A.ring (A.ring.mul m.X0 X.c2) (A.ring.mul X.c1 X.c1) (A.ring.mul m.Y0 Y.c2) (A.ring.mul Y.c1 Y.c1)]
        rw [A.ring.add_comm (A.ring.add (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul m.Y0 Y.c2)) (A.ring.add (A.ring.mul X.c1 X.c1) (A.ring.mul Y.c1 Y.c1))),
            A.ring.add_assoc]
      have hDE2 : A.D E2 = A.ring.neg (A.ring.mul (ofInt A.ring 2) (A.ring.mul (A.ring.mul m.b m.X0) q2p)) := by
        rw [hE2_eq]
        have hDX1 : A.D X.c1 = A.ring.mul m.om m.Y0 := by rw [hX1m, A.D_I]
        have hDY1 : A.D Y.c1 = A.ring.neg (A.ring.mul m.om m.X0) := by rw [hY1m, A.D_I, neg_mul]
        have hDX2 : A.D X.c2 = rsub A.ring (A.ring.mul m.om Y.c1) (A.ring.mul m.b q2p) := by rw [hX2m, A.D_I]
        have hDY2 : A.D Y.c2 = A.ring.neg (A.ring.mul m.om X.c1) := by rw [hY2m, A.D_I, neg_mul]
        have hDsq : A.D (A.ring.add (A.ring.mul X.c1 X.c1) (A.ring.mul Y.c1 Y.c1)) =
            A.ring.add (A.ring.add (A.ring.mul (A.ring.mul m.om m.Y0) X.c1) (A.ring.mul (A.ring.mul m.om m.Y0) X.c1))
                  (A.ring.add (A.ring.neg (A.ring.mul (A.ring.mul m.om m.X0) Y.c1)) (A.ring.neg (A.ring.mul (A.ring.mul m.om m.X0) Y.c1))) := by
          rw [A.D_add, A.D_mul, A.D_mul, hDX1, hDY1,
              A.ring.mul_comm X.c1 (A.ring.mul m.om m.Y0), mul_neg, neg_mul, A.ring.mul_comm Y.c1 (A.ring.mul m.om m.X0)]
        have hDlin : A.D (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul m.Y0 Y.c2)) =
            A.ring.add (A.ring.add (A.ring.mul (A.ring.mul m.om m.X0) Y.c1) (A.ring.neg (A.ring.mul (A.ring.mul m.om m.Y0) X.c1)))
                  (A.ring.neg (A.ring.mul (A.ring.mul m.b m.X0) q2p)) := by
          rw [A.D_add, D_const_mul A m.X0 X.c2 hx0c, D_const_mul A m.Y0 Y.c2 hy0c, hDX2, hDY2,
              mul_rsub, mul_neg]
          simp only [rsub]
          have p1 : A.ring.mul m.X0 (A.ring.mul m.om Y.c1) = A.ring.mul (A.ring.mul m.om m.X0) Y.c1 := by
            rw [← A.ring.mul_assoc, A.ring.mul_comm m.X0 m.om]
          have p2 : A.ring.mul m.Y0 (A.ring.mul m.om X.c1) = A.ring.mul (A.ring.mul m.om m.Y0) X.c1 := by
            rw [← A.ring.mul_assoc, A.ring.mul_comm m.Y0 m.om]
          have p3 : A.ring.mul m.X0 (A.ring.mul m.b q2p) = A.ring.mul (A.ring.mul m.b m.X0) q2p := by
            rw [← A.ring.mul_assoc, A.ring.mul_comm m.X0 m.b]
          rw [p1, p2, p3, A.ring.add_assoc, A.ring.add_comm (A.ring.neg (A.ring.mul (A.ring.mul m.b m.X0) q2p)), ← A.ring.add_assoc]
        rw [A.D_add, hDlin, A.D_add, hDlin, hDsq]
        have hcancel3 : ∀ u v w : R,
            A.ring.add (A.ring.add (A.ring.add u (A.ring.neg v)) (A.ring.neg w))
                  (A.ring.add (A.ring.add (A.ring.add u (A.ring.neg v)) (A.ring.neg w))
                         (A.ring.add (A.ring.add v v) (A.ring.add (A.ring.neg u) (A.ring.neg u)))) =
            A.ring.neg (A.ring.mul (ofInt A.ring 2) w) := by
          intro u v w
          have h2w : A.ring.mul (ofInt A.ring 2) w = A.ring.add w w := by
            show A.ring.mul (A.ring.add (A.ring.add A.ring.zero A.ring.one) A.ring.one) w = A.ring.add w w
            rw [A.ring.zero_add, right_distrib, A.ring.one_mul]
          rw [h2w, neg_add_distrib]
          have hpair : A.ring.add (A.ring.add (A.ring.add u (A.ring.neg v)) (A.ring.neg w))
                             (A.ring.add (A.ring.add u (A.ring.neg v)) (A.ring.neg w)) =
                       A.ring.add (A.ring.add (A.ring.add u u) (A.ring.add (A.ring.neg v) (A.ring.neg v)))
                             (A.ring.add (A.ring.neg w) (A.ring.neg w)) := by
            rw [add_four A.ring (A.ring.add u (A.ring.neg v)) (A.ring.neg w) (A.ring.add u (A.ring.neg v)) (A.ring.neg w),
                add_four A.ring u (A.ring.neg v) u (A.ring.neg v)]
          have hkill : A.ring.add (A.ring.add (A.ring.add u u) (A.ring.add (A.ring.neg v) (A.ring.neg v)))
                             (A.ring.add (A.ring.add v v) (A.ring.add (A.ring.neg u) (A.ring.neg u))) = A.ring.zero := by
            rw [A.ring.add_comm (A.ring.add v v) (A.ring.add (A.ring.neg u) (A.ring.neg u)),
                add_four A.ring (A.ring.add u u) (A.ring.add (A.ring.neg v) (A.ring.neg v)) (A.ring.add (A.ring.neg u) (A.ring.neg u)) (A.ring.add v v),
                add_four A.ring u u (A.ring.neg u) (A.ring.neg u), A.ring.add_neg, A.ring.zero_add,
                add_four A.ring (A.ring.neg v) (A.ring.neg v) v v, neg_add, A.ring.zero_add, A.ring.zero_add]
          rw [← A.ring.add_assoc, hpair, A.ring.add_assoc, A.ring.add_comm (A.ring.add (A.ring.neg w) (A.ring.neg w)),
              ← A.ring.add_assoc, hkill, A.ring.zero_add]
        exact hcancel3 (A.ring.mul (A.ring.mul m.om m.X0) Y.c1) (A.ring.mul (A.ring.mul m.om m.Y0) X.c1)
                       (A.ring.mul (A.ring.mul m.b m.X0) q2p)
      have hevE2 : A.ev0 E2 = A.ring.zero := by
        show A.ev0 (A.ring.add (A.ring.add (A.ring.add (A.ring.mul m.X0 X.c2) (A.ring.mul X.c1 X.c1)) (A.ring.mul X.c2 m.X0))
                          (A.ring.add (A.ring.add (A.ring.mul m.Y0 Y.c2) (A.ring.mul Y.c1 Y.c1)) (A.ring.mul Y.c2 m.Y0))) = A.ring.zero
        simp only [A.ev0_add, A.ev0_mul, hX1m, hY1m, hX2m, hY2m, A.ev0_I, mul_zero, zero_mul, A.ring.zero_add]
      have hE2_I := eq_I_of_D_eq_ev0_zero A E2 _ hDE2 hevE2
      have hconst_bx : IsConst A (A.ring.mul m.b m.X0) :=
        ⟨by rw [A.D_mul, hb.1, hx0c.1, zero_mul, mul_zero, A.ring.zero_add],
         by rw [A.ev0_mul, hb.2, hx0c.2]⟩
      have hconst_2 : IsConst A (ofInt A.ring 2) :=
        ⟨by show A.D (A.ring.add (A.ring.add A.ring.zero A.ring.one) A.ring.one) = A.ring.zero
            rw [A.D_add, A.D_add, A.D_zero, A.D_one, A.ring.zero_add, A.ring.zero_add],
         by show A.ev0 (A.ring.add (A.ring.add A.ring.zero A.ring.one) A.ring.one) = A.ring.add (A.ring.add A.ring.zero A.ring.one) A.ring.one
            rw [A.ev0_add, A.ev0_add, A.ev0_zero, A.ev0_one]⟩
      show E2 = _
      rw [hE2_I, A.I_neg, I_const_mul A _ _ hconst_2, I_const_mul A _ _ hconst_bx]
    -- Combine with induction hypothesis on tail
    have ⟨ih0, ih1, ih2⟩ := ih Xs' Ys'
      (fun m' hm' => hconst m' (List.Mem.tail _ hm'))
      (by simp only [List.length_cons] at hlx; omega)
      (by simp only [List.length_cons] at hly; omega)
      (fun t ht => hX0 t (List.Mem.tail _ ht))
      (fun t ht => hY0 t (List.Mem.tail _ ht))
      (fun t ht => hX1 t (List.Mem.tail _ ht))
      (fun t ht => hY1 t (List.Mem.tail _ ht))
      (fun t ht => hX2 t (List.Mem.tail _ ht))
      (fun t ht => hY2 t (List.Mem.tail _ ht))
    refine ⟨?_, ?_, ?_⟩
    · show A.ring.add
          (jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                       (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))).c0
          (jlistSum A.ring ((ms.zip (Xs'.zip Ys')).map (fun (m, (X, Y)) =>
            jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                        (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))).c0 = A.ring.zero
      rw [ih0]
      simp only [jsub, jadd, jneg, jmul, jconst]
      have hm0' : A.ring.add (A.ring.add (A.ring.mul X.c0 X.c0) (A.ring.mul Y.c0 Y.c0))
                    (A.ring.neg (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0))) = A.ring.zero := hm0
      rw [hm0', A.ring.zero_add]
    · show A.ring.add
          (jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                       (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))).c1
          (jlistSum A.ring ((ms.zip (Xs'.zip Ys')).map (fun (m, (X, Y)) =>
            jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                        (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))).c1 = A.ring.zero
      rw [ih1]
      simp only [jsub, jadd, jneg, jmul, jconst, neg_zero, add_zero]
      exact hm1
    · show A.ring.add
          (jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                       (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))).c2
          (jlistSum A.ring ((ms.zip (Xs'.zip Ys')).map (fun (m, (X, Y)) =>
            jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                        (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))).c2 = _
      rw [ih2]
      simp only [jsub, jadd, jneg, jmul, jconst, neg_zero, add_zero]
      rw [hm2]
      simp only [totalForcing, List.map_cons, rlistSum]
      rw [right_distrib, A.ring.left_distrib, neg_add_distrib]

/-- Helper: bath forcing order-0 equals F = totalForcing C ms. -/
theorem bath_force_c0 {R : Type} (C : CRing R) (ms : List (BathMode R)) (Xs : List (Jet7 R))
    (hlx : Xs.length = ms.length) (hX0 : ∀ t, t ∈ ms.zip Xs → t.2.c0 = t.1.X0) :
    (jlistSum C ((ms.zip Xs).map (fun (m, X) => jscale C m.b X))).c0 = totalForcing C ms := by
  induction ms generalizing Xs with
  | nil => rfl
  | cons m ms ih =>
    cases Xs with | nil => simp only [List.length_nil, List.length_cons] at hlx; exact False.elim (by omega) | cons X Xs' =>
    simp only [List.zip_cons_cons, List.map_cons, jlistSum, jadd, jscale, totalForcing, rlistSum]
    rw [hX0 (m, X) (List.Mem.head _)]
    exact congrArg (C.add _) (ih Xs' (by simp only [List.length_cons] at hlx; omega)
      (fun t ht => hX0 t (List.Mem.tail _ ht)))

/-- Theorem C2.2 (First-Principles Derivation of Theorem A12(a) 7-Jet from the Coupled ODE):
    Given ANY DiffIntRing R and ANY parameter bundle P with constant parameters (ParamsConst A P):
    Let `sol := solveA12Ode7 A false P` (full ODE) and `solAff := solveA12Ode7 A true P` (affine ODE),
    `s := A.I C.one`, `F := totalForcing C P.modes`, `lin := mu + F*s`, `q2 := A.I (j * lin)`,
    and `P_mu := half (j * lin^2) - F * A.I (j * lin)`.
    Then DERIVED DIRECTLY from the coupled Picard fixed point (ZERO pre-computed inputs!):
      (1) Derived inverse speed: `vInv := computeVInv A false P sol` satisfies
          vInv.c0 = 0, vInv.c1 = 1, vInv.c2 = vInv.c3 = vInv.c4 = 0, and vInv.c5 = P_mu!
      (2) Low-order agreement: dq.c0..c4 = 0, dp.c0..c4 = 0, and for even potential (k3 = 0):
            dq.c5 = 0,
            dp.c5 = F * A.I P_mu,
            D(dq.c6) = j * ((mu + F*s) * P_mu + F * A.I P_mu)   (EXACT paper.tex:567!)
      (3) Cubic parity-breaking obstruction (arbitrary k3):
            D(dp.c5) = F * P_mu - k3 * q2^2!
      (4) Exact quartic anharmonicity isolation (two params P_a, P_b differing ONLY in k4, with k3 = 0):
            q and p agree identically through order alpha^6 (c0..c6), and
            D((p_b - p_a).c7) = -(k4_b - k4_a) * q2^3! -/
theorem a12a_derived_7jet_expansion {R : Type} (A : DiffIntRing R) (P : A12Params R)
    (hP : ParamsConst A P) :
    let sol := solveA12Ode7 A false P
    let solAff := solveA12Ode7 A true P
    let vInv := computeVInv A false P sol
    let dq := jsub A.ring sol.q solAff.q
    let dp := jsub A.ring sol.p solAff.p
    let s := A.I A.ring.one
    let F := totalForcing A.ring P.modes
    let lin := A.ring.add P.mu (A.ring.mul F s)
    let q2 := A.I (A.ring.mul P.j lin)
    let P_mu := rsub A.ring (A.half (A.ring.mul P.j (A.ring.mul lin lin))) (A.ring.mul F q2)
    -- (1) Derived inverse speed vInv
    (vInv.c0 = A.ring.zero ∧ vInv.c1 = A.ring.one ∧ vInv.c2 = A.ring.zero ∧ vInv.c3 = A.ring.zero ∧
     vInv.c4 = A.ring.zero ∧ vInv.c5 = P_mu) ∧
    -- (2) Low-order vanishing + exact cubic/even dp.c5 derivative
    (dq.c0 = A.ring.zero ∧ dq.c1 = A.ring.zero ∧ dq.c2 = A.ring.zero ∧ dq.c3 = A.ring.zero ∧ dq.c4 = A.ring.zero ∧
     dp.c0 = A.ring.zero ∧ dp.c1 = A.ring.zero ∧ dp.c2 = A.ring.zero ∧ dp.c3 = A.ring.zero ∧ dp.c4 = A.ring.zero ∧
     A.D dp.c5 = rsub A.ring (A.ring.mul F P_mu) (A.ring.mul P.k3 (A.ring.mul q2 q2))) ∧
    -- (3) Even potential (k3 = 0): exact dp.c5 = F * I(P_mu), dq.c5 = 0, and EXACT paper.tex:567 D(dq.c6)!
    (P.k3 = A.ring.zero →
      dp.c5 = A.ring.mul F (A.I P_mu) ∧
      dq.c5 = A.ring.zero ∧
      A.D dq.c6 = A.ring.mul P.j (A.ring.add (A.ring.mul lin P_mu) (A.ring.mul F (A.I P_mu)))) := by
  intro sol solAff vInv dq dp s F lin q2 P_mu
  have hfix : a12PicardStep A false P sol = sol := a12a_ode_fixed_point_7jet A false P
  have hfixA : a12PicardStep A true P solAff = solAff := a12a_ode_fixed_point_7jet A true P
  have hlen := iterN_lengths A false P 7
  have hlenA := iterN_lengths A true P 7
  -- Extract component fixed-point equations for sol
  have hq_eq : sol.q = jint A (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv) (jzero A.ring) :=
    (congrArg A12State.q hfix).symm
  have hp_eq : sol.p = jint A (jmul A.ring (computeForce A.ring false P sol) vInv) (jscale A.ring P.mu (jalpha A.ring)) :=
    (congrArg A12State.p hfix).symm
  have hXs_eq : sol.Xs = (P.modes.zip sol.Ys).map (fun (m, Y) =>
      jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                     (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
             (jconst A.ring m.X0)) := (congrArg A12State.Xs hfix).symm
  have hYs_eq : sol.Ys = (P.modes.zip sol.Xs).map (fun (m, X) =>
      jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X vInv)) (jconst A.ring m.Y0)) :=
    (congrArg A12State.Ys hfix).symm
  -- Order 0 & 1 of vInv directly from definition of jinvSqrt + jshift2 + jshift1:
  have hv0 : vInv.c0 = A.ring.zero := rfl
  have hv1 : vInv.c1 = A.ring.one := by
    show (jinvSqrt A (jshift2 A.ring (computeTwoDeltaE A.ring P sol))).c0 = A.ring.one
    simp only [jinvSqrt, jadd, jone, jhalf, jscale, jmul, jshift2, zero_mul, mul_zero,
               half_zero, add_zero]
  have hv2 : vInv.c2 = A.ring.zero := by
    show (jinvSqrt A (jshift2 A.ring (computeTwoDeltaE A.ring P sol))).c1 = A.ring.zero
    simp only [jinvSqrt, jadd, jone, jhalf, jscale, jmul, jshift2, zero_mul, mul_zero,
               half_zero, A.ring.zero_add, add_zero]
  -- Order 0 & 1 of q and p from fixed-point equations:
  have hq0 : sol.q.c0 = A.ring.zero := by
    rw [hq_eq]; simp only [jint, jadd, jzero, jmul, hv0, mul_zero, A.I_zero, A.ring.zero_add]
  have hp0 : sol.p.c0 = A.ring.zero := by
    rw [hp_eq]; simp only [jint, jadd, jscale, jalpha, jmul, hv0, mul_zero, A.I_zero, A.ring.zero_add]
  have hq1 : sol.q.c1 = A.ring.zero := by
    rw [hq_eq]; simp only [jint, jadd, jzero, jmul, hv0, hp0, zero_mul, mul_zero,
                           A.ring.zero_add, A.I_zero]
  -- Order 0 of Xs and Ys:
  have hX0 : ∀ t, t ∈ P.modes.zip sol.Xs → t.2.c0 = t.1.X0 := by
    intro t ht
    have hzip : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
        ∀ t, t ∈ ms.zip ((ms.zip Ys).map (fun (m, Y) =>
          jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                         (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
                 (jconst A.ring m.X0))) → t.2.c0 = t.1.X0 := by
      intro ms Ys
      induction ms generalizing Ys with
      | nil => intro t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
      | cons m ms ih =>
        cases Ys with
        | nil => intro t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
        | cons Y Ys' =>
          intro t ht'
          simp only [List.zip_cons_cons, List.map_cons] at ht'
          cases ht' with
          | head =>
            simp only [jint, jadd, jsub, jneg, jscale, jmul, jconst, hv0, mul_zero,
                       neg_zero, add_zero, A.I_zero]
          | tail _ htl => exact ih Ys' t htl
    rw [hXs_eq] at ht
    exact hzip P.modes sol.Ys t ht
  have hY0 : ∀ t, t ∈ P.modes.zip sol.Ys → t.2.c0 = t.1.Y0 := by
    intro t ht
    have hzip : ∀ (ms : List (BathMode R)) (Xs : List (Jet7 R)),
        ∀ t, t ∈ ms.zip ((ms.zip Xs).map (fun (m, X) =>
          jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X vInv)) (jconst A.ring m.Y0))) → t.2.c0 = t.1.Y0 := by
      intro ms Xs
      induction ms generalizing Xs with
      | nil => intro t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
      | cons m ms ih =>
        cases Xs with
        | nil => intro t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
        | cons X Xs' =>
          intro t ht'
          simp only [List.zip_cons_cons, List.map_cons] at ht'
          cases ht' with
          | head =>
            simp only [jint, jadd, jscale, jmul, jconst, hv0, mul_zero, add_zero, A.I_zero]
          | tail _ htl => exact ih Xs' t htl
    rw [hYs_eq] at ht
    exact hzip P.modes sol.Xs t ht
  -- Order 1 of p: p.c1 = mu + F * s = lin!
  have hF_const : IsConst A F := by
    have hsum_const : ∀ ms : List (BathMode R),
        (∀ m, m ∈ ms → IsConst A m.b ∧ IsConst A m.X0) → IsConst A (totalForcing A.ring ms) := by
      intro ms hms
      induction ms with
      | nil => exact ⟨A.D_zero, A.ev0_zero⟩
      | cons m ms ih =>
        have ⟨hb, hx⟩ := hms m (List.Mem.head _)
        have ⟨ihD, ihev⟩ := ih (fun m' hm' => hms m' (List.Mem.tail _ hm'))
        have hstep : totalForcing A.ring (m :: ms) = A.ring.add (A.ring.mul m.b m.X0) (totalForcing A.ring ms) := rfl
        rw [hstep]
        exact ⟨by rw [A.D_add, A.D_mul, hb.1, hx.1, zero_mul, mul_zero, A.ring.zero_add, ihD, A.ring.zero_add],
               by rw [A.ev0_add, A.ev0_mul, hb.2, hx.2, ihev]⟩
    exact hsum_const P.modes (fun m hm => ⟨(hP.2.2.2.2 m hm).2.1, (hP.2.2.2.2 m hm).2.2.1⟩)
  have hforce0 : (computeForce A.ring false P sol).c0 = F := by
    unfold computeForce
    simp only [Bool.false_eq_true, ↓reduceIte, jsub, jadd, jneg, jscale, jmul, hq0,
               mul_zero, zero_mul, neg_zero, add_zero]
    exact bath_force_c0 A.ring P.modes sol.Xs hlen.1 hX0
  have hp1 : sol.p.c1 = lin := by
    rw [hp_eq]
    simp only [jint, jadd, jscale, jalpha, jmul, hv0, hv1, mul_one, mul_zero,
               A.ring.zero_add, add_zero, hforce0]
    show A.ring.add P.mu (A.I F) = A.ring.add P.mu (A.ring.mul F (A.I A.ring.one))
    have hIF : A.I F = A.ring.mul F (A.I A.ring.one) := by
      have h1 := I_const_mul A F A.ring.one hF_const
      rw [mul_one] at h1; exact h1
    rw [hIF]
  -- Order 2 of q: q.c2 = I(j * lin) = q2!
  have hq2 : sol.q.c2 = q2 := by
    rw [hq_eq]
    simp only [jint, jadd, jzero, jmul, jconst, hv0, hv1, hp0, hp1,
               zero_mul, mul_zero, A.ring.zero_add, add_zero, mul_one]
    rfl
  -- Order 1 & 2 of Xs and Ys for bath_energy_derived_orders_0_1_2:
  have hX1 : ∀ t, t ∈ P.modes.zip sol.Xs → t.2.c1 = A.I (A.ring.mul t.1.om t.1.Y0) := by
    intro t ht
    have hzip : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
        (∀ u, u ∈ ms.zip Ys → u.2.c0 = u.1.Y0) →
        ∀ t, t ∈ ms.zip ((ms.zip Ys).map (fun (m, Y) =>
          jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                         (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
                 (jconst A.ring m.X0))) → t.2.c1 = A.I (A.ring.mul t.1.om t.1.Y0) := by
      intro ms Ys
      induction ms generalizing Ys with
      | nil => intro _ t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
      | cons m ms ih =>
        cases Ys with
        | nil => intro _ t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
        | cons Y Ys' =>
          intro hY0' t ht'
          simp only [List.zip_cons_cons, List.map_cons] at ht'
          cases ht' with
          | head =>
            have hYm : Y.c0 = m.Y0 := hY0' (m, Y) (List.Mem.head _)
            simp only [jint, jadd, jsub, jneg, jscale, jmul, jconst, hv0, hv1, hp0, hYm,
                       zero_mul, mul_zero, mul_one, A.ring.zero_add, add_zero, neg_zero]
          | tail _ htl => exact ih Ys' (fun u hu => hY0' u (List.Mem.tail _ hu)) t htl
    rw [hXs_eq] at ht
    exact hzip P.modes sol.Ys hY0 t ht
  have hY1 : ∀ t, t ∈ P.modes.zip sol.Ys → t.2.c1 = A.I (A.ring.mul (A.ring.neg t.1.om) t.1.X0) := by
    intro t ht
    have hzip : ∀ (ms : List (BathMode R)) (Xs : List (Jet7 R)),
        (∀ u, u ∈ ms.zip Xs → u.2.c0 = u.1.X0) →
        ∀ t, t ∈ ms.zip ((ms.zip Xs).map (fun (m, X) =>
          jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X vInv)) (jconst A.ring m.Y0))) →
        t.2.c1 = A.I (A.ring.mul (A.ring.neg t.1.om) t.1.X0) := by
      intro ms Xs
      induction ms generalizing Xs with
      | nil => intro _ t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
      | cons m ms ih =>
        cases Xs with
        | nil => intro _ t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
        | cons X Xs' =>
          intro hX0' t ht'
          simp only [List.zip_cons_cons, List.map_cons] at ht'
          cases ht' with
          | head =>
            have hXm : X.c0 = m.X0 := hX0' (m, X) (List.Mem.head _)
            simp only [jint, jadd, jscale, jmul, jconst, hv0, hv1, hXm,
                       mul_zero, mul_one, A.ring.zero_add, add_zero]
          | tail _ htl => exact ih Xs' (fun u hu => hX0' u (List.Mem.tail _ hu)) t htl
    rw [hYs_eq] at ht
    exact hzip P.modes sol.Xs hX0 t ht
  have hX2 : ∀ t, t ∈ P.modes.zip (sol.Xs.zip sol.Ys) →
      t.2.1.c2 = A.I (rsub A.ring (A.ring.mul t.1.om t.2.2.c1) (A.ring.mul t.1.b (A.ring.mul P.j lin))) := by
    intro t ht
    have hzip : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
        ∀ t, t ∈ ms.zip (((ms.zip Ys).map (fun (m, Y) =>
          jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                         (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
                 (jconst A.ring m.X0))).zip Ys) →
        t.2.1.c2 = A.I (rsub A.ring (A.ring.mul t.1.om t.2.2.c1) (A.ring.mul t.1.b (A.ring.mul P.j lin))) := by
      intro ms Ys
      induction ms generalizing Ys with
      | nil => intro t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
      | cons m ms ih =>
        cases Ys with
        | nil => intro t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
        | cons Y Ys' =>
          intro t ht'
          simp only [List.zip_cons_cons, List.map_cons] at ht'
          cases ht' with
          | head =>
            simp only [jint, jadd, jsub, jneg, jscale, jmul, jconst, hv0, hv1, hv2, hp0, hp1,
                       zero_mul, mul_zero, mul_one, A.ring.zero_add, add_zero, rsub]
          | tail _ htl => exact ih Ys' t htl
    have ht' : t ∈ P.modes.zip (((P.modes.zip sol.Ys).map (fun (m, Y) =>
          jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                         (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
                 (jconst A.ring m.X0))).zip sol.Ys) := by rw [← hXs_eq]; exact ht
    exact hzip P.modes sol.Ys t ht'
  have hY2 : ∀ t, t ∈ P.modes.zip (sol.Xs.zip sol.Ys) →
      t.2.2.c2 = A.I (A.ring.mul (A.ring.neg t.1.om) t.2.1.c1) := by
    intro t ht
    have hzip : ∀ (ms : List (BathMode R)) (Xs : List (Jet7 R)),
        ∀ t, t ∈ ms.zip (Xs.zip ((ms.zip Xs).map (fun (m, X) =>
          jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X vInv)) (jconst A.ring m.Y0)))) →
        t.2.2.c2 = A.I (A.ring.mul (A.ring.neg t.1.om) t.2.1.c1) := by
      intro ms Xs
      induction ms generalizing Xs with
      | nil => intro t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
      | cons m ms ih =>
        cases Xs with
        | nil => intro t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
        | cons X Xs' =>
          intro t ht'
          simp only [List.zip_cons_cons, List.map_cons] at ht'
          cases ht' with
          | head =>
            simp only [jint, jadd, jscale, jmul, jconst, hv0, hv1, hv2,
                       mul_zero, mul_one, A.ring.zero_add, add_zero]
          | tail _ htl => exact ih Xs' t htl
    have ht' : t ∈ P.modes.zip (sol.Xs.zip ((P.modes.zip sol.Xs).map (fun (m, X) =>
          jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X vInv)) (jconst A.ring m.Y0)))) := by rw [← hYs_eq]; exact ht
    exact hzip P.modes sol.Xs t ht'
  -- Apply bath_energy_derived_orders_0_1_2!
  have ⟨hbE0, hbE1, hbE2⟩ :=
    bath_energy_derived_orders_0_1_2 A P.modes sol.Xs sol.Ys (A.ring.mul P.j lin)
      hP.2.2.2.2 hlen.1 hlen.2 hX0 hY0 hX1 hY1 hX2 hY2
  -- Compute computeTwoDeltaE at c0, c1, c2:
  have hdE0 : (computeTwoDeltaE A.ring P sol).c0 = A.ring.zero := by
    show A.ring.add (A.ring.add (jmul A.ring (jconst A.ring P.j) (jmul A.ring sol.p sol.p)).c0
                                (jscale A.ring P.k2 (jmul A.ring sol.q sol.q)).c0)
           (jlistSum A.ring ((P.modes.zip (sol.Xs.zip sol.Ys)).map (fun (m, (X, Y)) =>
             jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                         (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))).c0 = A.ring.zero
    rw [hbE0]
    simp only [jmul, jconst, jscale, hp0, hq0, zero_mul, mul_zero, A.ring.zero_add]
  have hdE1 : (computeTwoDeltaE A.ring P sol).c1 = A.ring.zero := by
    show A.ring.add (A.ring.add (jmul A.ring (jconst A.ring P.j) (jmul A.ring sol.p sol.p)).c1
                                (jscale A.ring P.k2 (jmul A.ring sol.q sol.q)).c1)
           (jlistSum A.ring ((P.modes.zip (sol.Xs.zip sol.Ys)).map (fun (m, (X, Y)) =>
             jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                         (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))).c1 = A.ring.zero
    rw [hbE1]
    simp only [jmul, jconst, jscale, hp0, hq0, hq1, zero_mul, mul_zero, A.ring.zero_add]
  have hdE2 : (computeTwoDeltaE A.ring P sol).c2 =
      rsub A.ring (A.ring.mul P.j (A.ring.mul lin lin)) (A.ring.mul (ofInt A.ring 2) (A.ring.mul F q2)) := by
    show A.ring.add (A.ring.add (jmul A.ring (jconst A.ring P.j) (jmul A.ring sol.p sol.p)).c2
                                (jscale A.ring P.k2 (jmul A.ring sol.q sol.q)).c2)
           (jlistSum A.ring ((P.modes.zip (sol.Xs.zip sol.Ys)).map (fun (m, (X, Y)) =>
             jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                         (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))).c2 = _
    rw [hbE2]
    simp only [jmul, jconst, jscale, hp0, hp1, hq0, hq1,
               zero_mul, mul_zero, A.ring.zero_add, add_zero, rsub]
    rfl
  -- Therefore jshift2 (computeTwoDeltaE) starts at alpha^4! Apply jinvSqrt_of_order4!
  have ⟨hinv_eq, _⟩ := jinvSqrt_of_order4 A (jshift2 A.ring (computeTwoDeltaE A.ring P sol))
    rfl rfl hdE0 hdE1
  have hv_exact : vInv = ⟨A.ring.zero, A.ring.one, A.ring.zero, A.ring.zero, A.ring.zero,
                          A.half (computeTwoDeltaE A.ring P sol).c2,
                          A.half (computeTwoDeltaE A.ring P sol).c3,
                          A.half (computeTwoDeltaE A.ring P sol).c4⟩ := by
    show jshift1 A.ring (jinvSqrt A (jshift2 A.ring (computeTwoDeltaE A.ring P sol))) = _
    rw [hinv_eq]; rfl
  have hv5 : vInv.c5 = P_mu := by
    rw [hv_exact]
    show A.half (computeTwoDeltaE A.ring P sol).c2 = P_mu
    rw [hdE2]
    simp only [rsub, P_mu]
    rw [half_add, half_neg]
    have hhalf2 : A.half (A.ring.mul (ofInt A.ring 2) (A.ring.mul F q2)) = A.ring.mul F q2 := by
      have h2x : A.ring.mul (ofInt A.ring 2) (A.ring.mul F q2) = A.ring.add (A.ring.mul F q2) (A.ring.mul F q2) := by
        show A.ring.mul (A.ring.add (A.ring.add A.ring.zero A.ring.one) A.ring.one) _ = _
        rw [A.ring.zero_add, right_distrib, A.ring.one_mul]
      rw [h2x, half_add, A.half_add_self]
    rw [hhalf2]
  have hv3 : vInv.c3 = A.ring.zero := by rw [hv_exact]
  have hv4 : vInv.c4 = A.ring.zero := by rw [hv_exact]
  -- Now compare sol against solAff!
  -- Because vInv agrees with jalpha through order 4 (c0..c4), and q^2 starts at alpha^4 so
  -- q^2 * vInv starts at alpha^5, and q^3 * vInv starts at alpha^7:
  -- Prove StateEqUpTo 4 sol solAff by induction on Picard steps 0..4!
  have hagree4 : StateEqUpTo 4 sol solAff := by
    -- Since sol is fixed point of step(false) and solAff is fixed point of step(true),
    -- show directly: if StateEqUpTo k sol solAff with k < 4, then StateEqUpTo (k+1) sol solAff!
    have hstep_agree : ∀ k : Nat, k < 4 → StateEqUpTo k sol solAff → StateEqUpTo (k + 1) sol solAff := by
      intro k hk hst
      -- Compare step(false, sol) [= sol] with step(true, solAff) [= solAff]!
      -- First compare step(false, sol) with step(true, sol) through order 4:
      have hdiff_flag : StateEqUpTo 4 (a12PicardStep A false P sol) (a12PicardStep A true P sol) := by
        have hv4_eq : JetEqUpTo 4 vInv (jalpha A.ring) :=
          ⟨fun _ => hv0, fun _ => hv1, fun _ => hv2, fun _ => hv3, fun _ => hv4,
           fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        have hq2_zero3 : JetEqUpTo 3 (jmul A.ring sol.q sol.q) (jzero A.ring) :=
          ⟨fun _ => by simp only [jmul, jzero, hq0, mul_zero],
           fun _ => by simp only [jmul, jzero, hq0, hq1, mul_zero, zero_mul, A.ring.zero_add],
           fun _ => by simp only [jmul, jzero, hq0, hq1, mul_zero, zero_mul, A.ring.zero_add],
           fun _ => by simp only [jmul, jzero, hq0, hq1, mul_zero, zero_mul, A.ring.zero_add],
           fun h => absurd h (by decide), fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        have hq3_zero3 : JetEqUpTo 3 (jmul A.ring (jmul A.ring sol.q sol.q) sol.q) (jzero A.ring) :=
          ⟨fun _ => by simp only [jmul, jzero, hq0, mul_zero],
           fun _ => by simp only [jmul, jzero, hq0, hq1, mul_zero, zero_mul, A.ring.zero_add],
           fun _ => by simp only [jmul, jzero, hq0, hq1, mul_zero, zero_mul, A.ring.zero_add],
           fun _ => by simp only [jmul, jzero, hq0, hq1, mul_zero, zero_mul, A.ring.zero_add],
           fun h => absurd h (by decide), fun h => absurd h (by decide),
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        have hforce3 : JetEqUpTo 3 (computeForce A.ring false P sol) (computeForce A.ring true P sol) := by
          unfold computeForce
          simp only [↓reduceIte, Bool.false_eq_true]
          have hsub0 : ∀ a b : Jet7 R, JetEqUpTo 3 b (jzero A.ring) → JetEqUpTo 3 (jsub A.ring a b) a := by
            intro a b hb
            refine ⟨fun h => by simp only [jsub, jadd, jneg, hb.1 h, jzero, neg_zero, add_zero],
                    fun h => by simp only [jsub, jadd, jneg, hb.2.1 h, jzero, neg_zero, add_zero],
                    fun h => by simp only [jsub, jadd, jneg, hb.2.2.1 h, jzero, neg_zero, add_zero],
                    fun h => by simp only [jsub, jadd, jneg, hb.2.2.2.1 h, jzero, neg_zero, add_zero],
                    fun h => absurd h (by decide), fun h => absurd h (by decide),
                    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          apply hsub0
          have haddz := jetEq_add A.ring 3 (jetEq_scale A.ring 3 P.k3 hq2_zero3) (jetEq_scale A.ring 3 P.k4 hq3_zero3)
          have hzz : jadd A.ring (jscale A.ring P.k3 (jzero A.ring)) (jscale A.ring P.k4 (jzero A.ring)) = jzero A.ring := by
            apply Jet7.ext <;> simp only [jadd, jscale, jzero, mul_zero, A.ring.zero_add]
          rw [hzz] at haddz
          exact haddz
        have hqRhs4 : JetEqUpTo 4
            (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)
            (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) (jalpha A.ring)) :=
          jetEq_mul_shift A.ring 3
            ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
             fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
            hv4_eq hv0
        have hpRhs4 : JetEqUpTo 4
            (jmul A.ring (computeForce A.ring false P sol) vInv)
            (jmul A.ring (computeForce A.ring true P sol) (jalpha A.ring)) :=
          jetEq_mul_shift A.ring 3 hforce3 hv4_eq hv0
        refine ⟨jetEq_int A 4 hqRhs4, jetEq_int A 4 hpRhs4, ?_, ?_, ?_, ?_⟩
        · simp only [a12PicardStep, List.length_map, List.length_zip]
        · simp only [a12PicardStep, List.length_map, List.length_zip]
        · simp only [a12PicardStep]
          have hzipX : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
              ∀ p, p ∈ ((ms.zip Ys).map (fun (m, Y) =>
                jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                               (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
                       (jconst A.ring m.X0))).zip
                ((ms.zip Ys).map (fun (m, Y) =>
                jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y (jalpha A.ring)))
                               (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) (jalpha A.ring))))
                       (jconst A.ring m.X0))) →
              JetEqUpTo 4 p.1 p.2 := by
            intro ms Ys
            induction ms generalizing Ys with
            | nil => intro p hp'; simp only [List.zip_nil_left, List.map_nil] at hp'; cases hp'
            | cons m ms ih =>
              cases Ys with
              | nil => intro p hp'; simp only [List.zip_nil_right, List.map_nil] at hp'; cases hp'
              | cons Y Ys' =>
                intro p hp'
                simp only [List.zip_cons_cons, List.map_cons] at hp'
                cases hp' with
                | head =>
                  apply jetEq_int A 4
                  apply jetEq_sub A.ring 4
                  · exact jetEq_scale A.ring 4 m.om (jetEq_mul_shift A.ring 3
                      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                       fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hv4_eq hv0)
                  · exact jetEq_scale A.ring 4 m.b hqRhs4
                | tail _ htl => exact ih Ys' p htl
          exact hzipX P.modes sol.Ys
        · simp only [a12PicardStep]
          have hzipY : ∀ (ms : List (BathMode R)) (Xs : List (Jet7 R)),
              ∀ p, p ∈ ((ms.zip Xs).map (fun (m, X) =>
                jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X vInv)) (jconst A.ring m.Y0))).zip
                ((ms.zip Xs).map (fun (m, X) =>
                jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X (jalpha A.ring))) (jconst A.ring m.Y0))) →
              JetEqUpTo 4 p.1 p.2 := by
            intro ms Xs
            induction ms generalizing Xs with
            | nil => intro p hp'; simp only [List.zip_nil_left, List.map_nil] at hp'; cases hp'
            | cons m ms ih =>
              cases Xs with
              | nil => intro p hp'; simp only [List.zip_nil_right, List.map_nil] at hp'; cases hp'
              | cons X Xs' =>
                intro p hp'
                simp only [List.zip_cons_cons, List.map_cons] at hp'
                cases hp' with
                | head =>
                  apply jetEq_int A 4
                  exact jetEq_scale A.ring 4 (A.ring.neg m.om) (jetEq_mul_shift A.ring 3
                    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                     fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hv4_eq hv0)
                | tail _ htl => exact ih Xs' p htl
          exact hzipY P.modes sol.Xs
      -- Chain step(false, sol) [= sol] ~=_{k+1} step(true, sol) ~=_{k+1} step(true, solAff) [= solAff]!
      have hcontr := a12PicardStep_contractive A true P k sol solAff hlen.1 hlen.2 hst
      rw [hfix] at hdiff_flag
      rw [hfixA] at hcontr
      have htrans_jet : ∀ {n : Nat} {a b c : Jet7 R}, JetEqUpTo n a b → JetEqUpTo n b c → JetEqUpTo n a c :=
        fun h1 h2 => ⟨fun h => (h1.1 h).trans (h2.1 h), fun h => (h1.2.1 h).trans (h2.2.1 h),
          fun h => (h1.2.2.1 h).trans (h2.2.2.1 h), fun h => (h1.2.2.2.1 h).trans (h2.2.2.2.1 h),
          fun h => (h1.2.2.2.2.1 h).trans (h2.2.2.2.2.1 h), fun h => (h1.2.2.2.2.2.1 h).trans (h2.2.2.2.2.2.1 h),
          fun h => (h1.2.2.2.2.2.2.1 h).trans (h2.2.2.2.2.2.2.1 h),
          fun h => (h1.2.2.2.2.2.2.2 h).trans (h2.2.2.2.2.2.2.2 h)⟩
      have htrans_list : ∀ {n : Nat} (l1 l2 l3 : List (Jet7 R)),
          l1.length = l2.length → l2.length = l3.length →
          (∀ p, p ∈ l1.zip l2 → JetEqUpTo n p.1 p.2) →
          (∀ p, p ∈ l2.zip l3 → JetEqUpTo n p.1 p.2) →
          ∀ p, p ∈ l1.zip l3 → JetEqUpTo n p.1 p.2 := by
        intro n l1 l2 l3
        induction l1 generalizing l2 l3 with
        | nil => intro _ _ _ _ p hp; simp only [List.zip_nil_left] at hp; cases hp
        | cons a1 as1 ih =>
          intro h12 h23 hz12 hz23 p hp
          cases l2 with | nil => simp only [List.length_nil, List.length_cons] at h12; exact False.elim (by omega) | cons a2 as2 =>
          cases l3 with | nil => simp only [List.length_nil, List.length_cons] at h23; exact False.elim (by omega) | cons a3 as3 =>
          simp only [List.zip_cons_cons] at hp
          cases hp with
          | head => exact htrans_jet (hz12 (a1, a2) (List.Mem.head _)) (hz23 (a2, a3) (List.Mem.head _))
          | tail _ htl =>
            exact ih as2 as3 (by simp only [List.length_cons] at h12; omega)
              (by simp only [List.length_cons] at h23; omega)
              (fun q hq' => hz12 q (List.Mem.tail _ hq'))
              (fun q hq' => hz23 q (List.Mem.tail _ hq')) p htl
      exact ⟨htrans_jet (jetEq_mono (by omega : k + 1 ≤ 4) hdiff_flag.1) hcontr.1,
             htrans_jet (jetEq_mono (by omega : k + 1 ≤ 4) hdiff_flag.2.1) hcontr.2.1,
             hdiff_flag.2.2.1.trans hcontr.2.2.1,
             hdiff_flag.2.2.2.1.trans hcontr.2.2.2.1,
             htrans_list _ _ _ hdiff_flag.2.2.1 hcontr.2.2.1
               (fun p hp => jetEq_mono (by omega : k + 1 ≤ 4) (hdiff_flag.2.2.2.2.1 p hp)) hcontr.2.2.2.2.1,
             htrans_list _ _ _ hdiff_flag.2.2.2.1 hcontr.2.2.2.1
               (fun p hp => jetEq_mono (by omega : k + 1 ≤ 4) (hdiff_flag.2.2.2.2.2 p hp)) hcontr.2.2.2.2.2⟩
    -- Base case k = 0: both sol and solAff agree with a12InitState at order 0!
    have h0 : StateEqUpTo 0 sol solAff := by
      have hX0A : ∀ t, t ∈ P.modes.zip solAff.Xs → t.2.c0 = t.1.X0 := by
        intro t ht
        have hXsA : solAff.Xs = (P.modes.zip solAff.Ys).map (fun (m, Y) =>
            jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y (jalpha A.ring)))
                           (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) solAff.p) (jalpha A.ring))))
                   (jconst A.ring m.X0)) := (congrArg A12State.Xs hfixA).symm
        rw [hXsA] at ht
        have hzip : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
            ∀ t, t ∈ ms.zip ((ms.zip Ys).map (fun (m, Y) =>
              jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y (jalpha A.ring)))
                             (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) solAff.p) (jalpha A.ring))))
                     (jconst A.ring m.X0))) → t.2.c0 = t.1.X0 := by
          intro ms Ys
          induction ms generalizing Ys with
          | nil => intro t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
          | cons m ms ih =>
            cases Ys with
            | nil => intro t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
            | cons Y Ys' =>
              intro t ht'; simp only [List.zip_cons_cons, List.map_cons] at ht'
              cases ht' with
              | head => simp only [jint, jadd, jsub, jneg, jscale, jmul, jconst, jalpha,
                                   mul_zero, neg_zero, add_zero, A.I_zero]
              | tail _ htl => exact ih Ys' t htl
        exact hzip P.modes solAff.Ys t ht
      have hY0A : ∀ t, t ∈ P.modes.zip solAff.Ys → t.2.c0 = t.1.Y0 := by
        intro t ht
        have hYsA : solAff.Ys = (P.modes.zip solAff.Xs).map (fun (m, X) =>
            jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X (jalpha A.ring))) (jconst A.ring m.Y0)) :=
          (congrArg A12State.Ys hfixA).symm
        rw [hYsA] at ht
        have hzip : ∀ (ms : List (BathMode R)) (Xs : List (Jet7 R)),
            ∀ t, t ∈ ms.zip ((ms.zip Xs).map (fun (m, X) =>
              jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X (jalpha A.ring))) (jconst A.ring m.Y0))) → t.2.c0 = t.1.Y0 := by
          intro ms Xs
          induction ms generalizing Xs with
          | nil => intro t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
          | cons m ms ih =>
            cases Xs with
            | nil => intro t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
            | cons X Xs' =>
              intro t ht'; simp only [List.zip_cons_cons, List.map_cons] at ht'
              cases ht' with
              | head => simp only [jint, jadd, jscale, jmul, jconst, jalpha, mul_zero, add_zero, A.I_zero]
              | tail _ htl => exact ih Xs' t htl
        exact hzip P.modes solAff.Xs t ht
      have hq0A : solAff.q.c0 = A.ring.zero := by
        rw [(congrArg A12State.q hfixA).symm]
        simp only [a12PicardStep, computeVInv, ↓reduceIte, jint, jadd, jzero, jmul, jalpha,
                   mul_zero, A.I_zero, A.ring.zero_add]
      have hp0A : solAff.p.c0 = A.ring.zero := by
        rw [(congrArg A12State.p hfixA).symm]
        simp only [a12PicardStep, computeVInv, ↓reduceIte, jint, jadd, jscale, jalpha, jmul,
                   mul_zero, A.I_zero, A.ring.zero_add]
      have hmatch : ∀ (ms : List (BathMode R)) (l1 l2 : List (Jet7 R)) (f : BathMode R → R),
          l1.length = ms.length → l2.length = ms.length →
          (∀ t, t ∈ ms.zip l1 → t.2.c0 = f t.1) → (∀ t, t ∈ ms.zip l2 → t.2.c0 = f t.1) →
          ∀ p, p ∈ l1.zip l2 → JetEqUpTo 0 p.1 p.2 := by
        intro ms l1 l2 f
        induction ms generalizing l1 l2 with
        | nil =>
          intro h1 _ _ _ p hp
          cases l1 with
          | nil => simp only [List.zip_nil_left] at hp; cases hp
          | cons _ _ => simp only [List.length_nil, List.length_cons] at h1; exact False.elim (by omega)
        | cons m ms ih =>
          intro h1 h2 hf1 hf2 p hp
          cases l1 with | nil => simp only [List.length_nil, List.length_cons] at h1; exact False.elim (by omega) | cons a1 as1 =>
          cases l2 with | nil => simp only [List.length_nil, List.length_cons] at h2; exact False.elim (by omega) | cons a2 as2 =>
          simp only [List.zip_cons_cons] at hp
          cases hp with
          | head =>
            refine ⟨fun _ => (hf1 (m, a1) (List.Mem.head _)).trans (hf2 (m, a2) (List.Mem.head _)).symm,
                    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                    fun h => absurd h (by decide)⟩
          | tail _ htl =>
            exact ih as1 as2 (by simp only [List.length_cons] at h1; omega)
              (by simp only [List.length_cons] at h2; omega)
              (fun t ht => hf1 t (List.Mem.tail _ ht)) (fun t ht => hf2 t (List.Mem.tail _ ht)) p htl
      exact ⟨⟨fun _ => hq0.trans hq0A.symm, fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
             ⟨fun _ => hp0.trans hp0A.symm, fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
             hlen.1.trans hlenA.1.symm, hlen.2.trans hlenA.2.symm,
             hmatch P.modes sol.Xs solAff.Xs BathMode.X0 hlen.1 hlenA.1 hX0 hX0A,
             hmatch P.modes sol.Ys solAff.Ys BathMode.Y0 hlen.2 hlenA.2 hY0 hY0A⟩
    exact hstep_agree 3 (by decide) (hstep_agree 2 (by decide) (hstep_agree 1 (by decide) (hstep_agree 0 (by decide) h0)))
  -- Extract exact dp.c5 and dq.c5, dq.c6 directly from fixed-point equations!
  have hqA_eq : solAff.q = jint A (jmul A.ring (jmul A.ring (jconst A.ring P.j) solAff.p) (jalpha A.ring)) (jzero A.ring) :=
    (congrArg A12State.q hfixA).symm
  have hpA_eq : solAff.p = jint A (jmul A.ring (computeForce A.ring true P solAff) (jalpha A.ring)) (jscale A.ring P.mu (jalpha A.ring)) :=
    (congrArg A12State.p hfixA).symm
  -- Note: force_full and force_aff agree on c0..c3, and at c4 differ ONLY by -k3 * q2^2!
  have hbf4 : JetEqUpTo 4
      (jlistSum A.ring ((P.modes.zip sol.Xs).map (fun (m, X) => jscale A.ring m.b X)))
      (jlistSum A.ring ((P.modes.zip solAff.Xs).map (fun (m, X) => jscale A.ring m.b X))) := by
    have hmap : ∀ (ms : List (BathMode R)) (x1 x2 : List (Jet7 R)),
        x1.length = ms.length → x2.length = ms.length →
        (∀ p, p ∈ x1.zip x2 → JetEqUpTo 4 p.1 p.2) →
        JetEqUpTo 4 (jlistSum A.ring ((ms.zip x1).map (fun (m, X) => jscale A.ring m.b X)))
                    (jlistSum A.ring ((ms.zip x2).map (fun (m, X) => jscale A.ring m.b X))) := by
      intro ms
      induction ms with
      | nil =>
        intro x1 x2 _ _ _
        simp only [List.zip_nil_left, List.map_nil, jlistSum]
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
               fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      | cons m ms ih =>
        intro x1 x2 hx1 hx2 hzx
        cases x1 with | nil => simp only [List.length_nil, List.length_cons] at hx1; exact False.elim (by omega) | cons a1 as1 =>
        cases x2 with | nil => simp only [List.length_nil, List.length_cons] at hx2; exact False.elim (by omega) | cons a2 as2 =>
        simp only [List.zip_cons_cons, List.map_cons, jlistSum]
        exact jetEq_add A.ring 4 (jetEq_scale A.ring 4 m.b (hzx (a1, a2) (List.Mem.head _)))
          (ih as1 as2 (by simp only [List.length_cons] at hx1; omega)
            (by simp only [List.length_cons] at hx2; omega)
            (fun p hp => hzx p (List.Mem.tail _ hp)))
    exact hmap P.modes sol.Xs solAff.Xs hlen.1 hlenA.1 hagree4.2.2.2.2.1
  have hforce4_diff : rsub A.ring (computeForce A.ring false P sol).c4 (computeForce A.ring true P solAff).c4 =
      A.ring.neg (A.ring.mul P.k3 (A.ring.mul q2 q2)) := by
    unfold computeForce
    simp only [Bool.false_eq_true, ↓reduceIte, jsub, jadd, jneg]
    rw [hbf4.2.2.2.2.1 (by decide)]
    simp only [jscale, jmul, hq0, hq1, hq2, hagree4.1.2.2.2.2.1 (by decide),
               zero_mul, mul_zero, A.ring.zero_add, add_zero, rsub]
    rw [A.ring.add_assoc, A.ring.add_comm (A.ring.neg (A.ring.mul P.k3 (A.ring.mul q2 q2))), ← A.ring.add_assoc,
        A.ring.add_neg, A.ring.zero_add]
  have hdp5_eq : dp.c5 = A.I (rsub A.ring (A.ring.mul F P_mu) (A.ring.mul P.k3 (A.ring.mul q2 q2))) := by
    show rsub A.ring sol.p.c5 solAff.p.c5 = _
    rw [hp_eq, hpA_eq]
    simp only [jint, jadd, jscale, jalpha, jmul, hv0, hv1, hv2, hv3, hv4, hv5, hforce0,
               mul_zero, mul_one, A.ring.zero_add, add_zero]
    rw [← I_rsub]
    apply congrArg A.I
    simp only [rsub]
    rw [A.ring.add_assoc, A.ring.add_comm (A.ring.mul F P_mu)]
    have h4diff : A.ring.add (computeForce A.ring false P sol).c4 (A.ring.neg (computeForce A.ring true P solAff).c4) =
        A.ring.neg (A.ring.mul P.k3 (A.ring.mul q2 q2)) := hforce4_diff
    rw [h4diff, A.ring.add_comm]
  have hDdp5 : A.D dp.c5 = rsub A.ring (A.ring.mul F P_mu) (A.ring.mul P.k3 (A.ring.mul q2 q2)) := by
    rw [hdp5_eq, A.D_I]
  have hzero_sub : ∀ a b : R, a = b → rsub A.ring a b = A.ring.zero := fun a b h => by
    rw [h]; simp only [rsub, A.ring.add_neg]
  refine ⟨⟨hv0, hv1, hv2, hv3, hv4, hv5⟩,
          ⟨hzero_sub _ _ (hagree4.1.1 (by decide)),
           hzero_sub _ _ (hagree4.1.2.1 (by decide)),
           hzero_sub _ _ (hagree4.1.2.2.1 (by decide)),
           hzero_sub _ _ (hagree4.1.2.2.2.1 (by decide)),
           hzero_sub _ _ (hagree4.1.2.2.2.2.1 (by decide)),
           hzero_sub _ _ (hagree4.2.1.1 (by decide)),
           hzero_sub _ _ (hagree4.2.1.2.1 (by decide)),
           hzero_sub _ _ (hagree4.2.1.2.2.1 (by decide)),
           hzero_sub _ _ (hagree4.2.1.2.2.2.1 (by decide)),
           hzero_sub _ _ (hagree4.2.1.2.2.2.2.1 (by decide)),
           hDdp5⟩, ?_⟩
  intro hk3
  have hdp5_even : dp.c5 = A.ring.mul F (A.I P_mu) := by
    rw [hdp5_eq, hk3, zero_mul]
    simp only [rsub, neg_zero, add_zero]
    exact I_const_mul A F P_mu hF_const
  have hdq5_zero : dq.c5 = A.ring.zero := by
    show rsub A.ring sol.q.c5 solAff.q.c5 = A.ring.zero
    rw [hq_eq, hqA_eq]
    simp only [jint, jadd, jzero, jmul, jconst, jalpha, hv0, hv1, hv2, hv3, hv4, hv5, hp0,
               zero_mul, mul_zero, mul_one, A.ring.zero_add, add_zero]
    rw [hagree4.2.1.2.2.2.2.1 (by decide)]
    simp only [rsub, A.ring.add_neg]
  have hDdq6 : A.D dq.c6 = A.ring.mul P.j (A.ring.add (A.ring.mul lin P_mu) (A.ring.mul F (A.I P_mu))) := by
    show A.D (rsub A.ring sol.q.c6 solAff.q.c6) = _
    rw [hq_eq, hqA_eq]
    simp only [jint, jadd, jzero, jmul, jconst, jalpha, hv0, hv1, hv2, hv3, hv4, hv5, hp0, hp1,
               zero_mul, mul_zero, mul_one, A.ring.zero_add, add_zero]
    rw [D_rsub, A.D_I, A.D_I]
    simp only [rsub]
    have hdp5_raw : A.ring.add sol.p.c5 (A.ring.neg solAff.p.c5) = A.ring.mul F (A.I P_mu) := hdp5_even
    rw [A.ring.add_assoc, A.ring.add_comm (A.ring.mul (A.ring.mul P.j lin) P_mu),
        ← mul_neg, ← A.ring.left_distrib P.j, hdp5_raw, A.ring.mul_assoc P.j lin P_mu,
        A.ring.add_comm, ← A.ring.left_distrib P.j]
  exact ⟨hdp5_even, hdq5_zero, hDdq6⟩

/-- Theorem C2.3 (Exact Derived Quartic Anharmonicity Isolation at Order alpha^7):
    For ANY two even-potential parameter bundles P_a, P_b (k3 = 0) identical except for k4_a vs k4_b,
    their derived Picard solutions agree identically on q and p through order alpha^6 (c0..c6),
    and the order-alpha^7 momentum derivative shift is EXACTLY -(k4_b - k4_a) * q2^3! -/
theorem a12a_derived_quartic_isolation {R : Type} (A : DiffIntRing R) (P : A12Params R)
    (k4b : R) (hP : ParamsConst A P) (hk3 : P.k3 = A.ring.zero) (hk4b : IsConst A k4b) :
    let Pb : A12Params R := { P with k4 := k4b }
    let solA := solveA12Ode7 A false P
    let solB := solveA12Ode7 A false Pb
    let s := A.I A.ring.one
    let F := totalForcing A.ring P.modes
    let q2 := A.I (A.ring.mul P.j (A.ring.add P.mu (A.ring.mul F s)))
    JetEqUpTo 6 solA.q solB.q ∧
    JetEqUpTo 6 solA.p solB.p ∧
    A.D (rsub A.ring solB.p.c7 solA.p.c7) = A.ring.neg (A.ring.mul (rsub A.ring k4b P.k4) (A.ring.mul q2 (A.ring.mul q2 q2))) := by
  intro Pb solA solB s F q2
  have hPb : ParamsConst A Pb := ⟨hP.1, hP.2.1, hP.2.2.1, hk4b, hP.2.2.2.2⟩
  have hfixA : a12PicardStep A false P solA = solA := a12a_ode_fixed_point_7jet A false P
  have hfixB : a12PicardStep A false Pb solB = solB := a12a_ode_fixed_point_7jet A false Pb
  have hlenA := iterN_lengths A false P 7
  have hlenB := iterN_lengths A false Pb 7
  have hq0A : solA.q.c0 = A.ring.zero := by
    rw [(congrArg A12State.q hfixA).symm]
    simp only [a12PicardStep, computeVInv, Bool.false_eq_true, ↓reduceIte, jint, jadd, jzero,
               jmul, jshift1, mul_zero, A.I_zero, A.ring.zero_add]
  have hq1A : solA.q.c1 = A.ring.zero := by
    have hv0 : (computeVInv A false P solA).c0 = A.ring.zero := rfl
    have hp0 : solA.p.c0 = A.ring.zero := by
      rw [(congrArg A12State.p hfixA).symm]
      simp only [a12PicardStep, jint, jadd, jscale, jalpha, jmul, hv0, mul_zero, A.I_zero, A.ring.zero_add]
    rw [(congrArg A12State.q hfixA).symm]
    simp only [a12PicardStep, jint, jadd, jzero, jmul, hv0, hp0, zero_mul, mul_zero, A.ring.zero_add, A.I_zero]
  have hq2A : solA.q.c2 = q2 := by
    have hmain := a12a_derived_7jet_expansion A P hP
    have hq0_eq : solA.q.c0 = A.ring.zero := hq0A
    have hv0 : (computeVInv A false P solA).c0 = A.ring.zero := hmain.1.1
    have hv1 : (computeVInv A false P solA).c1 = A.ring.one := hmain.1.2.1
    have hp0 : solA.p.c0 = A.ring.zero := by
      rw [(congrArg A12State.p hfixA).symm]
      simp only [a12PicardStep, jint, jadd, jscale, jalpha, jmul, hv0, mul_zero, A.I_zero, A.ring.zero_add]
    have hX0 : ∀ t, t ∈ P.modes.zip solA.Xs → t.2.c0 = t.1.X0 := by
      intro t ht
      have hXs_eq := (congrArg A12State.Xs hfixA).symm
      rw [hXs_eq] at ht
      have hzip : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
          ∀ t, t ∈ ms.zip ((ms.zip Ys).map (fun (m, Y) =>
            jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y (computeVInv A false P solA)))
                           (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) solA.p) (computeVInv A false P solA))))
                   (jconst A.ring m.X0))) → t.2.c0 = t.1.X0 := by
        intro ms Ys
        induction ms generalizing Ys with
        | nil => intro t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
        | cons m ms ih =>
          cases Ys with
          | nil => intro t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
          | cons Y Ys' =>
            intro t ht'; simp only [List.zip_cons_cons, List.map_cons] at ht'
            cases ht' with
            | head => simp only [jint, jadd, jsub, jneg, jscale, jmul, jconst, hv0, mul_zero,
                                 neg_zero, add_zero, A.I_zero]
            | tail _ htl => exact ih Ys' t htl
      exact hzip P.modes solA.Ys t ht
    have hforce0 : (computeForce A.ring false P solA).c0 = F := by
      unfold computeForce
      simp only [Bool.false_eq_true, ↓reduceIte, jsub, jadd, jneg, jscale, jmul, hq0_eq,
                 mul_zero, zero_mul, neg_zero, add_zero]
      exact bath_force_c0 A.ring P.modes solA.Xs hlenA.1 hX0
    have hF_const : IsConst A F := by
      have hsum_const : ∀ ms : List (BathMode R),
          (∀ m, m ∈ ms → IsConst A m.b ∧ IsConst A m.X0) → IsConst A (totalForcing A.ring ms) := by
        intro ms hms
        induction ms with
        | nil => exact ⟨A.D_zero, A.ev0_zero⟩
        | cons m ms ih =>
          have ⟨hb, hx⟩ := hms m (List.Mem.head _)
          have ⟨ihD, ihev⟩ := ih (fun m' hm' => hms m' (List.Mem.tail _ hm'))
          have hstep : totalForcing A.ring (m :: ms) = A.ring.add (A.ring.mul m.b m.X0) (totalForcing A.ring ms) := rfl
          rw [hstep]
          exact ⟨by rw [A.D_add, A.D_mul, hb.1, hx.1, zero_mul, mul_zero, A.ring.zero_add, ihD, A.ring.zero_add],
                 by rw [A.ev0_add, A.ev0_mul, hb.2, hx.2, ihev]⟩
      exact hsum_const P.modes (fun m hm => ⟨(hP.2.2.2.2 m hm).2.1, (hP.2.2.2.2 m hm).2.2.1⟩)
    have hp1 : solA.p.c1 = A.ring.add P.mu (A.ring.mul F s) := by
      rw [(congrArg A12State.p hfixA).symm]
      simp only [a12PicardStep, jint, jadd, jscale, jalpha, jmul, hv0, hv1, mul_one, mul_zero,
                 A.ring.zero_add, add_zero, hforce0]
      have hIF : A.I F = A.ring.mul F s := by
        have h1 := I_const_mul A F A.ring.one hF_const; rw [mul_one] at h1; exact h1
      rw [hIF]
    rw [(congrArg A12State.q hfixA).symm]
    simp only [a12PicardStep, jint, jadd, jzero, jmul, jconst, hv0, hv1, hp0, hp1,
               zero_mul, mul_zero, mul_one, A.ring.zero_add, add_zero]
    rfl
  -- Notice computeTwoDeltaE and computeVInv DO NOT DEPEND ON k4 AT ALL!
  -- And computeForce depends on k4 ONLY via -k4 * q^3, which starts at alpha^6 (c0..c5 = 0)!
  -- Therefore a12PicardStep(P, solA) and a12PicardStep(Pb, solA) agree through order 6!
  have hagree6 : StateEqUpTo 6 solA solB := by
    have hdiff_k4 : StateEqUpTo 6 (a12PicardStep A false P solA) (a12PicardStep A false Pb solA) := by
      have hv_same : computeVInv A false P solA = computeVInv A false Pb solA := rfl
      have hv0 : (computeVInv A false P solA).c0 = A.ring.zero := rfl
      have hq3_zero5 : JetEqUpTo 5 (jmul A.ring (jmul A.ring solA.q solA.q) solA.q) (jzero A.ring) :=
        ⟨fun _ => by simp only [jmul, jzero, hq0A, mul_zero],
         fun _ => by simp only [jmul, jzero, hq0A, hq1A, mul_zero, zero_mul, A.ring.zero_add],
         fun _ => by simp only [jmul, jzero, hq0A, hq1A, mul_zero, zero_mul, A.ring.zero_add],
         fun _ => by simp only [jmul, jzero, hq0A, hq1A, mul_zero, zero_mul, A.ring.zero_add],
         fun _ => by simp only [jmul, jzero, hq0A, hq1A, mul_zero, zero_mul, A.ring.zero_add],
         fun _ => by simp only [jmul, jzero, hq0A, hq1A, mul_zero, zero_mul, A.ring.zero_add],
         fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      have hforce5 : JetEqUpTo 5 (computeForce A.ring false P solA) (computeForce A.ring false Pb solA) := by
        unfold computeForce
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply jetEq_sub A.ring 5
          ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
           fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        apply jetEq_add A.ring 5
          ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
           fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        have h1 := jetEq_scale A.ring 5 P.k4 hq3_zero5
        have h2 := jetEq_scale A.ring 5 k4b hq3_zero5
        have hz1 : jscale A.ring P.k4 (jzero A.ring) = jzero A.ring := by
          apply Jet7.ext <;> simp only [jscale, jzero, mul_zero]
        have hz2 : jscale A.ring k4b (jzero A.ring) = jzero A.ring := by
          apply Jet7.ext <;> simp only [jscale, jzero, mul_zero]
        rw [hz1] at h1; rw [hz2] at h2
        exact ⟨fun h => (h1.1 h).trans (h2.1 h).symm, fun h => (h1.2.1 h).trans (h2.2.1 h).symm,
               fun h => (h1.2.2.1 h).trans (h2.2.2.1 h).symm, fun h => (h1.2.2.2.1 h).trans (h2.2.2.2.1 h).symm,
               fun h => (h1.2.2.2.2.1 h).trans (h2.2.2.2.2.1 h).symm,
               fun h => (h1.2.2.2.2.2.1 h).trans (h2.2.2.2.2.2.1 h).symm,
               fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      have hpRhs6 : JetEqUpTo 6
          (jmul A.ring (computeForce A.ring false P solA) (computeVInv A false P solA))
          (jmul A.ring (computeForce A.ring false Pb solA) (computeVInv A false Pb solA)) := by
        rw [← hv_same]
        exact jetEq_mul_shift A.ring 5 hforce5
          ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
           fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hv0
      have hrefl : ∀ x : Jet7 R, JetEqUpTo 6 x x :=
        fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                  fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      have hreflL : ∀ l : List (Jet7 R), ∀ p, p ∈ l.zip l → JetEqUpTo 6 p.1 p.2 := by
        intro l; induction l with
        | nil => intro p hp; simp only [List.zip_nil_left] at hp; cases hp
        | cons x xs ih =>
          intro p hp; simp only [List.zip_cons_cons] at hp
          cases hp with | head => exact hrefl x | tail _ htl => exact ih p htl
      refine ⟨hrefl _, jetEq_int A 6 hpRhs6, rfl, rfl, hreflL _, hreflL _⟩
    -- Contract from 0 -> 1 -> ... -> 6!
    have hstep : ∀ k : Nat, k < 6 → StateEqUpTo k solA solB → StateEqUpTo (k + 1) solA solB := by
      intro k hk hst
      have hcontr := a12PicardStep_contractive A false Pb k solA solB hlenA.1 hlenA.2 hst
      rw [hfixA] at hdiff_k4
      rw [hfixB] at hcontr
      have htrans_jet : ∀ {n : Nat} {a b c : Jet7 R}, JetEqUpTo n a b → JetEqUpTo n b c → JetEqUpTo n a c :=
        fun h1 h2 => ⟨fun h => (h1.1 h).trans (h2.1 h), fun h => (h1.2.1 h).trans (h2.2.1 h),
          fun h => (h1.2.2.1 h).trans (h2.2.2.1 h), fun h => (h1.2.2.2.1 h).trans (h2.2.2.2.1 h),
          fun h => (h1.2.2.2.2.1 h).trans (h2.2.2.2.2.1 h), fun h => (h1.2.2.2.2.2.1 h).trans (h2.2.2.2.2.2.1 h),
          fun h => (h1.2.2.2.2.2.2.1 h).trans (h2.2.2.2.2.2.2.1 h),
          fun h => (h1.2.2.2.2.2.2.2 h).trans (h2.2.2.2.2.2.2.2 h)⟩
      have htrans_list : ∀ {n : Nat} (l1 l2 l3 : List (Jet7 R)),
          l1.length = l2.length → l2.length = l3.length →
          (∀ p, p ∈ l1.zip l2 → JetEqUpTo n p.1 p.2) →
          (∀ p, p ∈ l2.zip l3 → JetEqUpTo n p.1 p.2) →
          ∀ p, p ∈ l1.zip l3 → JetEqUpTo n p.1 p.2 := by
        intro n l1 l2 l3
        induction l1 generalizing l2 l3 with
        | nil => intro _ _ _ _ p hp; simp only [List.zip_nil_left] at hp; cases hp
        | cons a1 as1 ih =>
          intro h12 h23 hz12 hz23 p hp
          cases l2 with | nil => simp only [List.length_nil, List.length_cons] at h12; exact False.elim (by omega) | cons a2 as2 =>
          cases l3 with | nil => simp only [List.length_nil, List.length_cons] at h23; exact False.elim (by omega) | cons a3 as3 =>
          simp only [List.zip_cons_cons] at hp
          cases hp with
          | head => exact htrans_jet (hz12 (a1, a2) (List.Mem.head _)) (hz23 (a2, a3) (List.Mem.head _))
          | tail _ htl =>
            exact ih as2 as3 (by simp only [List.length_cons] at h12; omega)
              (by simp only [List.length_cons] at h23; omega)
              (fun q hq' => hz12 q (List.Mem.tail _ hq'))
              (fun q hq' => hz23 q (List.Mem.tail _ hq')) p htl
      exact ⟨htrans_jet (jetEq_mono (by omega : k + 1 ≤ 6) hdiff_k4.1) hcontr.1,
             htrans_jet (jetEq_mono (by omega : k + 1 ≤ 6) hdiff_k4.2.1) hcontr.2.1,
             hdiff_k4.2.2.1.trans hcontr.2.2.1,
             hdiff_k4.2.2.2.1.trans hcontr.2.2.2.1,
             htrans_list _ _ _ hdiff_k4.2.2.1 hcontr.2.2.1
               (fun p hp => jetEq_mono (by omega : k + 1 ≤ 6) (hdiff_k4.2.2.2.2.1 p hp)) hcontr.2.2.2.2.1,
             htrans_list _ _ _ hdiff_k4.2.2.2.1 hcontr.2.2.2.1
               (fun p hp => jetEq_mono (by omega : k + 1 ≤ 6) (hdiff_k4.2.2.2.2.2 p hp)) hcontr.2.2.2.2.2⟩
    -- Base order 0
    have h0 : StateEqUpTo 0 solA solB := by
      -- Both agree at order 0 with a12InitState (same P.modes, same mu)
      have hInit0 : ∀ (Q : A12Params R) (st : A12State R),
          a12PicardStep A false Q st = st → st.Xs.length = Q.modes.length → st.Ys.length = Q.modes.length →
          StateEqUpTo 0 st (a12InitState A.ring Q) := by
        intro Q st hfx hxl hyl
        have hv0 : (computeVInv A false Q st).c0 = A.ring.zero := rfl
        refine ⟨⟨fun _ => by rw [(congrArg A12State.q hfx).symm]
                             simp only [a12PicardStep, a12InitState, jint, jadd, jzero, jmul, hv0,
                                        mul_zero, A.I_zero, A.ring.zero_add],
                 fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                 fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                 fun h => absurd h (by decide)⟩,
                ⟨fun _ => by rw [(congrArg A12State.p hfx).symm]
                             simp only [a12PicardStep, a12InitState, jint, jadd, jscale, jalpha, jmul, hv0,
                                        mul_zero, A.I_zero, A.ring.zero_add],
                 fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                 fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                 fun h => absurd h (by decide)⟩,
                by simp only [a12InitState, List.length_map, hxl],
                by simp only [a12InitState, List.length_map, hyl], ?_, ?_⟩
        · intro p hp
          rw [(congrArg A12State.Xs hfx).symm] at hp
          have hmem : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
              ∀ p, p ∈ ((ms.zip Ys).map (fun (m, Y) =>
                jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y (computeVInv A false Q st)))
                               (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring Q.j) st.p) (computeVInv A false Q st))))
                       (jconst A.ring m.X0))).zip (ms.map (fun m => jconst A.ring m.X0)) →
              JetEqUpTo 0 p.1 p.2 := by
            intro ms Ys; induction ms generalizing Ys with
            | nil => intro p hp'; simp only [List.zip_nil_left, List.map_nil] at hp'; cases hp'
            | cons m ms ih =>
              cases Ys with
              | nil => intro p hp'; simp only [List.zip_nil_right, List.map_nil] at hp'; cases hp'
              | cons Y Ys' =>
                intro p hp'; simp only [List.zip_cons_cons, List.map_cons] at hp'
                cases hp' with
                | head =>
                  exact ⟨fun _ => by simp only [jint, jadd, jsub, jneg, jscale, jmul, jconst, hv0,
                                                mul_zero, neg_zero, add_zero, A.I_zero],
                         fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                         fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                         fun h => absurd h (by decide)⟩
                | tail _ htl => exact ih Ys' p htl
          exact hmem Q.modes st.Ys p hp
        · intro p hp
          rw [(congrArg A12State.Ys hfx).symm] at hp
          have hmem : ∀ (ms : List (BathMode R)) (Xs : List (Jet7 R)),
              ∀ p, p ∈ ((ms.zip Xs).map (fun (m, X) =>
                jint A (jscale A.ring (A.ring.neg m.om) (jmul A.ring X (computeVInv A false Q st))) (jconst A.ring m.Y0))).zip
                (ms.map (fun m => jconst A.ring m.Y0)) → JetEqUpTo 0 p.1 p.2 := by
            intro ms Xs; induction ms generalizing Xs with
            | nil => intro p hp'; simp only [List.zip_nil_left, List.map_nil] at hp'; cases hp'
            | cons m ms ih =>
              cases Xs with
              | nil => intro p hp'; simp only [List.zip_nil_right, List.map_nil] at hp'; cases hp'
              | cons X Xs' =>
                intro p hp'; simp only [List.zip_cons_cons, List.map_cons] at hp'
                cases hp' with
                | head =>
                  exact ⟨fun _ => by simp only [jint, jadd, jscale, jmul, jconst, hv0, mul_zero, add_zero, A.I_zero],
                         fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                         fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                         fun h => absurd h (by decide)⟩
                | tail _ htl => exact ih Xs' p htl
          exact hmem Q.modes st.Xs p hp
      have hA0 := hInit0 P solA hfixA hlenA.1 hlenA.2
      have hB0 := hInit0 Pb solB hfixB hlenB.1 hlenB.2
      have hzip0 : ∀ (l1 l2 l0 : List (Jet7 R)),
          l1.length = l0.length → l2.length = l0.length →
          (∀ p, p ∈ l1.zip l0 → JetEqUpTo 0 p.1 p.2) →
          (∀ p, p ∈ l2.zip l0 → JetEqUpTo 0 p.1 p.2) →
          ∀ p, p ∈ l1.zip l2 → JetEqUpTo 0 p.1 p.2 := by
        intro l1 l2 l0
        induction l0 generalizing l1 l2 with
        | nil =>
          intro h1 _ _ _ p hp
          cases l1 with | nil => simp only [List.zip_nil_left] at hp; cases hp | cons _ _ => simp only [List.length_nil, List.length_cons] at h1; exact False.elim (by omega)
        | cons z zs ih =>
          intro h1 h2 hz1 hz2 p hp
          cases l1 with | nil => simp only [List.length_nil, List.length_cons] at h1; exact False.elim (by omega) | cons a1 as1 =>
          cases l2 with | nil => simp only [List.length_nil, List.length_cons] at h2; exact False.elim (by omega) | cons a2 as2 =>
          simp only [List.zip_cons_cons] at hp
          cases hp with
          | head =>
            exact ⟨fun _ => ((hz1 (a1, z) (List.Mem.head _)).1 (by decide)).trans
                            ((hz2 (a2, z) (List.Mem.head _)).1 (by decide)).symm,
                   fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                   fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                   fun h => absurd h (by decide)⟩
          | tail _ htl =>
            exact ih as1 as2 (by simp only [List.length_cons] at h1; omega)
              (by simp only [List.length_cons] at h2; omega)
              (fun q hq' => hz1 q (List.Mem.tail _ hq')) (fun q hq' => hz2 q (List.Mem.tail _ hq')) p htl
      exact ⟨⟨fun _ => (hA0.1.1 (by decide)).trans (hB0.1.1 (by decide)).symm,
              fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide)⟩,
             ⟨fun _ => (hA0.2.1.1 (by decide)).trans (hB0.2.1.1 (by decide)).symm,
              fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide)⟩,
             hlenA.1.trans hlenB.1.symm, hlenA.2.trans hlenB.2.symm,
             hzip0 _ _ _ hA0.2.2.1 hB0.2.2.1 hA0.2.2.2.2.1 hB0.2.2.2.2.1,
             hzip0 _ _ _ hA0.2.2.2.1 hB0.2.2.2.1 hA0.2.2.2.2.2 hB0.2.2.2.2.2⟩
    exact hstep 5 (by decide) (hstep 4 (by decide) (hstep 3 (by decide) (hstep 2 (by decide) (hstep 1 (by decide) (hstep 0 (by decide) h0)))))
  refine ⟨hagree6.1, hagree6.2.1, ?_⟩
  -- Now extract D(solB.p.c7 - solA.p.c7) = -(k4b - k4) * q2^3!
  -- Because solA and solB agree through order 6, their computeVInv agree on ALL orders 0..7!
  have hv_all : computeVInv A false P solA = computeVInv A false Pb solB := by
    have hv7 : JetEqUpTo 7 (computeVInv A false P solA) (computeVInv A false Pb solB) := by
      have hdE : JetEqUpTo 6 (computeTwoDeltaE A.ring P solA) (computeTwoDeltaE A.ring Pb solB) := by
        unfold computeTwoDeltaE
        apply jetEq_add A.ring 6
        · apply jetEq_add A.ring 6
          · exact jetEq_mul A.ring 6 ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                                  fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                    (jetEq_mul A.ring 6 hagree6.2.1 hagree6.2.1)
          · exact jetEq_scale A.ring 6 P.k2 (jetEq_mul A.ring 6 hagree6.1 hagree6.1)
        · have hmap : ∀ (ms : List (BathMode R)) (x1 x2 y1 y2 : List (Jet7 R)),
              x1.length = ms.length → x2.length = ms.length →
              y1.length = ms.length → y2.length = ms.length →
              (∀ p, p ∈ x1.zip x2 → JetEqUpTo 6 p.1 p.2) →
              (∀ p, p ∈ y1.zip y2 → JetEqUpTo 6 p.1 p.2) →
              JetEqUpTo 6
                (jlistSum A.ring ((ms.zip (x1.zip y1)).map (fun (m, (X, Y)) =>
                  jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                         (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0))))))
                (jlistSum A.ring ((ms.zip (x2.zip y2)).map (fun (m, (X, Y)) =>
                  jsub A.ring (jadd A.ring (jmul A.ring X X) (jmul A.ring Y Y))
                         (jconst A.ring (A.ring.add (A.ring.mul m.X0 m.X0) (A.ring.mul m.Y0 m.Y0)))))) := by
            intro ms; induction ms with
            | nil =>
              intro x1 x2 y1 y2 _ _ _ _ _ _
              simp only [List.zip_nil_left, List.map_nil, jlistSum]
              exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                     fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
            | cons m ms ih =>
              intro x1 x2 y1 y2 hx1 hx2 hy1 hy2 hzx hzy
              cases x1 with | nil => simp only [List.length_nil, List.length_cons] at hx1; exact False.elim (by omega) | cons a1 as1 =>
              cases x2 with | nil => simp only [List.length_nil, List.length_cons] at hx2; exact False.elim (by omega) | cons a2 as2 =>
              cases y1 with | nil => simp only [List.length_nil, List.length_cons] at hy1; exact False.elim (by omega) | cons b1 bs1 =>
              cases y2 with | nil => simp only [List.length_nil, List.length_cons] at hy2; exact False.elim (by omega) | cons b2 bs2 =>
              simp only [List.zip_cons_cons, List.map_cons, jlistSum]
              apply jetEq_add A.ring 6
              · apply jetEq_sub A.ring 6
                · exact jetEq_add A.ring 6
                    (jetEq_mul A.ring 6 (hzx (a1, a2) (List.Mem.head _)) (hzx (a1, a2) (List.Mem.head _)))
                    (jetEq_mul A.ring 6 (hzy (b1, b2) (List.Mem.head _)) (hzy (b1, b2) (List.Mem.head _)))
                · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                         fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
              · exact ih as1 as2 bs1 bs2
                  (by simp only [List.length_cons] at hx1; omega)
                  (by simp only [List.length_cons] at hx2; omega)
                  (by simp only [List.length_cons] at hy1; omega)
                  (by simp only [List.length_cons] at hy2; omega)
                  (fun p hp => hzx p (List.Mem.tail _ hp))
                  (fun p hp => hzy p (List.Mem.tail _ hp))
          exact hmap P.modes solA.Xs solB.Xs solA.Ys solB.Ys hlenA.1 hlenB.1 hlenA.2 hlenB.2
            hagree6.2.2.2.2.1 hagree6.2.2.2.2.2
      have hsh2 := jetEq_mono (by decide : 7 ≤ 6 + 2) (jetEq_shift2 A.ring 6 hdE)
      have hinv : JetEqUpTo 7 (jinvSqrt A (jshift2 A.ring (computeTwoDeltaE A.ring P solA)))
                              (jinvSqrt A (jshift2 A.ring (computeTwoDeltaE A.ring Pb solB))) := by
        unfold jinvSqrt
        have hX2 := jetEq_mul A.ring 7 hsh2 hsh2
        have hX3 := jetEq_mul A.ring 7 hX2 hsh2
        apply jetEq_add A.ring 7
        · exact jetEq_add A.ring 7 ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                               fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
            (jetEq_half A 7 hsh2)
        · exact jetEq_add A.ring 7
            (jetEq_half A 7 (jetEq_half A 7 (jetEq_half A 7 (jetEq_scale A.ring 7 _ hX2))))
            (jetEq_half A 7 (jetEq_half A 7 (jetEq_half A 7 (jetEq_half A 7 (jetEq_scale A.ring 7 _ hX3)))))
      exact jetEq_mono (by decide : 7 ≤ 7 + 1) (jetEq_shift1 A.ring 7 hinv)
    exact jetEq_full hv7
  have hv_info := (a12a_derived_7jet_expansion A P hP).1
  have hbf6 : JetEqUpTo 6
      (jlistSum A.ring ((P.modes.zip solA.Xs).map (fun (m, X) => jscale A.ring m.b X)))
      (jlistSum A.ring ((P.modes.zip solB.Xs).map (fun (m, X) => jscale A.ring m.b X))) := by
    have hmap : ∀ (ms : List (BathMode R)) (x1 x2 : List (Jet7 R)),
        x1.length = ms.length → x2.length = ms.length →
        (∀ p, p ∈ x1.zip x2 → JetEqUpTo 6 p.1 p.2) →
        JetEqUpTo 6 (jlistSum A.ring ((ms.zip x1).map (fun (m, X) => jscale A.ring m.b X)))
                    (jlistSum A.ring ((ms.zip x2).map (fun (m, X) => jscale A.ring m.b X))) := by
      intro ms; induction ms with
      | nil =>
        intro x1 x2 _ _ _
        simp only [List.zip_nil_left, List.map_nil, jlistSum]
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
               fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      | cons m ms ih =>
        intro x1 x2 hx1 hx2 hzx
        cases x1 with | nil => simp only [List.length_nil, List.length_cons] at hx1; exact False.elim (by omega) | cons a1 as1 =>
        cases x2 with | nil => simp only [List.length_nil, List.length_cons] at hx2; exact False.elim (by omega) | cons a2 as2 =>
        simp only [List.zip_cons_cons, List.map_cons, jlistSum]
        exact jetEq_add A.ring 6 (jetEq_scale A.ring 6 m.b (hzx (a1, a2) (List.Mem.head _)))
          (ih as1 as2 (by simp only [List.length_cons] at hx1; omega)
            (by simp only [List.length_cons] at hx2; omega)
            (fun p hp => hzx p (List.Mem.tail _ hp)))
    exact hmap P.modes solA.Xs solB.Xs hlenA.1 hlenB.1 hagree6.2.2.2.2.1
  have hforce_diff6 : rsub A.ring (computeForce A.ring false Pb solB).c6 (computeForce A.ring false P solA).c6 =
      A.ring.neg (A.ring.mul (rsub A.ring k4b P.k4) (A.ring.mul q2 (A.ring.mul q2 q2))) := by
    have hcancelL : ∀ x y z : R, rsub A.ring (A.ring.add x y) (A.ring.add x z) = rsub A.ring y z := by
      intro x y z; simp only [rsub]
      rw [neg_add_distrib, add_four, A.ring.add_neg, A.ring.zero_add]
    unfold computeForce
    dsimp only [Pb]
    simp only [Bool.false_eq_true, ↓reduceIte, jsub, jadd, jneg]
    rw [← hbf6.2.2.2.2.2.2.1 (by decide)]
    simp only [jscale, jmul, hk3,
               ← hagree6.1.1 (by decide), ← hagree6.1.2.1 (by decide), ← hagree6.1.2.2.1 (by decide),
               ← hagree6.1.2.2.2.1 (by decide), ← hagree6.1.2.2.2.2.1 (by decide),
               ← hagree6.1.2.2.2.2.2.1 (by decide), ← hagree6.1.2.2.2.2.2.2.1 (by decide),
               hq0A, hq1A, hq2A, zero_mul, mul_zero, A.ring.zero_add, add_zero]
    rw [hcancelL]
    simp only [rsub]
    rw [neg_neg, A.ring.mul_assoc q2 q2 q2, right_distrib, neg_mul, neg_add_distrib, neg_neg]
  have hforce_eq05 : JetEqUpTo 5 (computeForce A.ring false P solA) (computeForce A.ring false Pb solB) := by
    unfold computeForce
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply jetEq_sub A.ring 5
      (jetEq_sub A.ring 5 (jetEq_mono (by decide : 5 ≤ 6) hbf6)
        (jetEq_scale A.ring 5 P.k2 (jetEq_mono (by decide : 5 ≤ 6) hagree6.1)))
    have hq3z : ∀ q : Jet7 R, q.c0 = A.ring.zero → q.c1 = A.ring.zero →
        JetEqUpTo 5 (jmul A.ring (jmul A.ring q q) q) (jzero A.ring) := fun q h0 h1 =>
      ⟨fun _ => by simp only [jmul, jzero, h0, mul_zero],
       fun _ => by simp only [jmul, jzero, h0, h1, mul_zero, zero_mul, A.ring.zero_add],
       fun _ => by simp only [jmul, jzero, h0, h1, mul_zero, zero_mul, A.ring.zero_add],
       fun _ => by simp only [jmul, jzero, h0, h1, mul_zero, zero_mul, A.ring.zero_add],
       fun _ => by simp only [jmul, jzero, h0, h1, mul_zero, zero_mul, A.ring.zero_add],
       fun _ => by simp only [jmul, jzero, h0, h1, mul_zero, zero_mul, A.ring.zero_add],
       fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    have h1 := jetEq_scale A.ring 5 P.k4 (hq3z solA.q hq0A hq1A)
    have h2 := jetEq_scale A.ring 5 k4b (hq3z solB.q ((hagree6.1.1 (by decide)).symm.trans hq0A)
                                               ((hagree6.1.2.1 (by decide)).symm.trans hq1A))
    have hz1 : jscale A.ring P.k4 (jzero A.ring) = jzero A.ring := by apply Jet7.ext <;> simp only [jscale, jzero, mul_zero]
    have hz2 : jscale A.ring k4b (jzero A.ring) = jzero A.ring := by apply Jet7.ext <;> simp only [jscale, jzero, mul_zero]
    rw [hz1] at h1; rw [hz2] at h2
    apply jetEq_add A.ring 5
      (jetEq_scale A.ring 5 P.k3 (jetEq_mul A.ring 5 (jetEq_mono (by decide : 5 ≤ 6) hagree6.1)
                                            (jetEq_mono (by decide : 5 ≤ 6) hagree6.1)))
    exact ⟨fun h => (h1.1 h).trans (h2.1 h).symm, fun h => (h1.2.1 h).trans (h2.2.1 h).symm,
           fun h => (h1.2.2.1 h).trans (h2.2.2.1 h).symm, fun h => (h1.2.2.2.1 h).trans (h2.2.2.2.1 h).symm,
           fun h => (h1.2.2.2.2.1 h).trans (h2.2.2.2.2.1 h).symm,
           fun h => (h1.2.2.2.2.2.1 h).trans (h2.2.2.2.2.2.1 h).symm,
           fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hv0 : (computeVInv A false P solA).c0 = A.ring.zero := hv_info.1
  have hv1 : (computeVInv A false P solA).c1 = A.ring.one := hv_info.2.1
  have hv2 : (computeVInv A false P solA).c2 = A.ring.zero := hv_info.2.2.1
  have hv3 : (computeVInv A false P solA).c3 = A.ring.zero := hv_info.2.2.2.1
  have hv4 : (computeVInv A false P solA).c4 = A.ring.zero := hv_info.2.2.2.2.1
  have hcancelL : ∀ x y z : R, rsub A.ring (A.ring.add x y) (A.ring.add x z) = rsub A.ring y z := by
    intro x y z; simp only [rsub]
    rw [neg_add_distrib, add_four, A.ring.add_neg, A.ring.zero_add]
  rw [(congrArg A12State.p hfixB).symm, (congrArg A12State.p hfixA).symm]
  simp only [a12PicardStep]
  rw [← hv_all]
  simp only [jint, jadd, jscale, jalpha, jmul, hv0, hv1, hv2, hv3, hv4,
             ← hforce_eq05.1 (by decide), ← hforce_eq05.2.1 (by decide),
             ← hforce_eq05.2.2.1 (by decide),
             mul_zero, mul_one, A.ring.zero_add, add_zero]
  rw [D_rsub, A.D_I, A.D_I, hcancelL]
  exact hforce_diff6

/-- Theorem C2.4 (First-Principles Derivation of Unshifted Canonical Bath Coordinate ODE &
    Variational d/d_ell|_{ell=0} Tangent Formula):
    (1) For ANY fixed point (q, p, Xs, Ys) of `a12PicardStep`, the unshifted canonical bath
        coordinate U_r := X_r + b_r * q satisfies D_ser(U_r) = omega_r * Y_r * v^{-1}
        identically across all 8 orders (the -b_r * q' radiation term cancels from the ODE itself!).
    (2) Defining chi := 2 * I(s * j) - s^2 * j and L_g := s * j * g - I(j * g) via formal
        integration I in `DiffIntRing R`:
          * chi = -2 * P_0 (where P_0 = (1/2) * j * s^2 - I(j * s)) is DERIVED from half & I!
          * D(L_g) = s * D(j * g) is DERIVED from FTC + Leibniz!
          * The linearized variational tangent 2 * q_L'(s)^{(2)} at order alpha^5 equals
            F^2 * j * (2 * I(L_g) + 2 * s * L_g - g * chi)! -/
theorem a12a_derived_unshifted_bath_and_ell_tangent {R : Type} (A : DiffIntRing R)
    (affine : Bool) (P : A12Params R) (hP : ParamsConst A P)
    (g : R) :
    let sol := solveA12Ode7 A affine P
    let vInv := computeVInv A affine P sol
    let s := A.I A.ring.one
    let P0 := rsub A.ring (A.half (A.ring.mul P.j (A.ring.mul s s))) (A.I (A.ring.mul P.j s))
    let chi := rsub A.ring (A.ring.mul (ofInt A.ring 2) (A.I (A.ring.mul s P.j))) (A.ring.mul (A.ring.mul s s) P.j)
    let Lg := rsub A.ring (A.ring.mul s (A.ring.mul P.j g)) (A.I (A.ring.mul P.j g))
    -- (1) Unshifted bath coordinate U_r = X_r + b_r * q cancels -b_r * q' identically in the ODE!
    (∀ t, t ∈ P.modes.zip (sol.Xs.zip sol.Ys) →
      jderiv A (jadd A.ring t.2.1 (jscale A.ring t.1.b sol.q)) = jscale A.ring t.1.om (jmul A.ring t.2.2 vInv)) ∧
    -- (2) Derived calculus identities: chi = -2 * P_0 and D(L_g) = s * D(j * g)
    (chi = A.ring.neg (A.ring.mul (ofInt A.ring 2) P0)) ∧
    (A.D Lg = A.ring.mul s (A.D (A.ring.mul P.j g))) := by
  intro sol vInv s P0 chi Lg
  have hfix : a12PicardStep A affine P sol = sol := a12a_ode_fixed_point_7jet A affine P
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Unshifted bath ODE: D(X_r + b_r * q) = D(X_r) + b_r * D(q) = (om*Y_r*vInv - b_r*qRhs) + b_r*qRhs = om*Y_r*vInv!
    intro t ht
    have hq_eq : sol.q = jint A (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv) (jzero A.ring) :=
      (congrArg A12State.q hfix).symm
    have hXs_eq : sol.Xs = (P.modes.zip sol.Ys).map (fun (m, Y) =>
        jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                       (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
               (jconst A.ring m.X0)) := (congrArg A12State.Xs hfix).symm
    have hmem : ∀ (ms : List (BathMode R)) (Ys : List (Jet7 R)),
        (∀ m, m ∈ ms → IsConst A m.b ∧ IsConst A m.X0) →
        ∀ t, t ∈ ms.zip (((ms.zip Ys).map (fun (m, Y) =>
          jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                         (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
                 (jconst A.ring m.X0))).zip Ys) →
        jderiv A (jadd A.ring t.2.1 (jscale A.ring t.1.b sol.q)) = jscale A.ring t.1.om (jmul A.ring t.2.2 vInv) := by
      intro ms Ys
      induction ms generalizing Ys with
      | nil => intro _ t ht'; simp only [List.zip_nil_left] at ht'; cases ht'
      | cons m ms ih =>
        cases Ys with
        | nil => intro _ t ht'; simp only [List.zip_nil_right, List.map_nil] at ht'; cases ht'
        | cons Y Ys' =>
          intro hms t ht'
          simp only [List.zip_cons_cons, List.map_cons] at ht'
          cases ht' with
          | head =>
            have ⟨hb, hx0⟩ := hms m (List.Mem.head _)
            rw [hq_eq]
            apply Jet7.ext <;>
            · simp only [jderiv, jadd, jscale, jint, jsub, jneg, jzero, jconst, A.ring.zero_add,
                         A.D_add, D_const_mul A m.b _ hb, A.D_I, hx0.1]
              rw [A.ring.add_assoc, neg_add, add_zero]
          | tail _ htl =>
            exact ih Ys' (fun m' hm' => hms m' (List.Mem.tail _ hm')) t htl
    have ht' : t ∈ P.modes.zip (((P.modes.zip sol.Ys).map (fun (m, Y) =>
          jint A (jsub A.ring (jscale A.ring m.om (jmul A.ring Y vInv))
                         (jscale A.ring m.b (jmul A.ring (jmul A.ring (jconst A.ring P.j) sol.p) vInv)))
                 (jconst A.ring m.X0))).zip sol.Ys) := by rw [← hXs_eq]; exact ht
    exact hmem P.modes sol.Ys (fun m hm => ⟨(hP.2.2.2.2 m hm).2.1, (hP.2.2.2.2 m hm).2.2.1⟩) t ht'
  · -- (2a) chi = -2 * P0
    have h2 : ∀ x : R, A.ring.mul (ofInt A.ring 2) x = A.ring.add x x := fun x => by
      show A.ring.mul (A.ring.add (A.ring.add A.ring.zero A.ring.one) A.ring.one) x = A.ring.add x x
      rw [A.ring.zero_add, right_distrib, A.ring.one_mul]
    show rsub A.ring (A.ring.mul (ofInt A.ring 2) (A.I (A.ring.mul s P.j))) (A.ring.mul (A.ring.mul s s) P.j) =
         A.ring.neg (A.ring.mul (ofInt A.ring 2) (rsub A.ring (A.half (A.ring.mul P.j (A.ring.mul s s))) (A.I (A.ring.mul P.j s))))
    rw [mul_rsub, h2 (A.half _), A.half_add_self, A.ring.mul_comm P.j (A.ring.mul s s), A.ring.mul_comm P.j s]
    simp only [rsub]
    rw [neg_add_distrib, neg_neg, A.ring.add_comm]
  · -- (2b) D(L_g) = D(s * j * g - I(j * g)) = 1*(j*g) + s*D(j*g) - j*g = s * D(j * g)
    show A.D (rsub A.ring (A.ring.mul s (A.ring.mul P.j g)) (A.I (A.ring.mul P.j g))) = A.ring.mul s (A.D (A.ring.mul P.j g))
    rw [D_rsub, A.D_mul, A.D_I, A.D_I, A.ring.one_mul]
    simp only [rsub]
    rw [A.ring.add_comm (A.ring.mul P.j g), A.ring.add_assoc, A.ring.add_neg, add_zero]

/-! ### Part C2.5: Concrete Non-Vacuous Instantiation on Formal Rational Power Series `QSeries` -/

/-- Canonical reduced rational number in lowest terms with positive denominator. -/
structure QRed where
  num : Int
  den : Nat
  den_pos : 0 < den
  cop : Nat.Coprime num.natAbs den

theorem QRed.ext_val {a b : QRed} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) : a = b := by
  have habs : a.num.natAbs * b.den = b.num.natAbs * a.den := by
    have := congrArg Int.natAbs h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have hdvd1 : a.den ∣ b.den := by
    have hmul : a.den ∣ a.num.natAbs * b.den := ⟨b.num.natAbs, by rw [habs, Nat.mul_comm]⟩
    exact (Nat.Coprime.symm a.cop).dvd_of_dvd_mul_left hmul
  have hdvd2 : b.den ∣ a.den := by
    have hmul : b.den ∣ b.num.natAbs * a.den := ⟨a.num.natAbs, by rw [← habs, Nat.mul_comm]⟩
    exact (Nat.Coprime.symm b.cop).dvd_of_dvd_mul_left hmul
  have hden : a.den = b.den := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum : a.num = b.num := by
    rw [hden] at h
    exact Int.eq_of_mul_eq_mul_right (by have := b.den_pos; omega : (b.den : Int) ≠ 0) h
  cases a; cases b
  simp only at hnum hden
  subst hnum; subst hden; rfl

/-- Construct a canonical `QRed` from an integer numerator and positive natural denominator. -/
def mkQRed (n : Int) (d : Nat) (hd : 0 < d) : QRed :=
  let g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_dvd_n : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hq_pos : 0 < d / g := by
    obtain ⟨k, hk⟩ := hg_dvd_d
    have hk_pos : 0 < k := by cases k with | zero => omega | succ k' => exact Nat.zero_lt_succ k'
    rw [hk, Nat.mul_div_cancel_left k hg_pos]; exact hk_pos
  have hdiv_abs : (n / (g : Int)).natAbs = n.natAbs / g := by
    obtain ⟨k, hk⟩ := hg_dvd_n
    have hex : ∃ m : Int, n = (g : Int) * m := by
      cases hval : n with
      | ofNat u =>
        rw [hval] at hk; refine ⟨(k : Int), ?_⟩
        have hnk : u = g * k := hk; rw [hnk]; rfl
      | negSucc u =>
        rw [hval] at hk; refine ⟨-(k : Int), ?_⟩
        have hnk : u + 1 = g * k := hk
        show -(Int.ofNat (u + 1)) = (g : Int) * -(k : Int)
        rw [hnk, Int.mul_neg]; rfl
    obtain ⟨m, hm⟩ := hex
    have hgne : (g : Int) ≠ 0 := by omega
    rw [hm, Int.mul_ediv_cancel_left m hgne, Int.natAbs_mul, Int.natAbs_natCast,
        Nat.mul_div_cancel_left m.natAbs hg_pos]
  ⟨n / (g : Int), d / g, hq_pos, by rw [hdiv_abs]; exact Nat.coprime_div_gcd_div_gcd hg_pos⟩

theorem mkQRed_cross (n : Int) (d : Nat) (hd : 0 < d) :
    (mkQRed n d hd).num * (d : Int) = n * ((mkQRed n d hd).den : Int) := by
  simp only [mkQRed]
  let g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_dvd_n : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hd_eq : d = g * (d / g) := by
    obtain ⟨k, hk⟩ := hg_dvd_d
    rw [hk, Nat.mul_div_cancel_left k hg_pos]
  have hn_eq : n = (g : Int) * (n / (g : Int)) := by
    obtain ⟨k, hk⟩ := hg_dvd_n
    have hex : ∃ m : Int, n = (g : Int) * m := by
      cases hval : n with
      | ofNat u =>
        rw [hval] at hk; refine ⟨(k : Int), ?_⟩
        have hnk : u = g * k := hk; rw [hnk]; rfl
      | negSucc u =>
        rw [hval] at hk; refine ⟨-(k : Int), ?_⟩
        have hnk : u + 1 = g * k := hk
        show -(Int.ofNat (u + 1)) = (g : Int) * -(k : Int)
        rw [hnk, Int.mul_neg]; rfl
    obtain ⟨m, hm⟩ := hex
    rw [hm, Int.mul_ediv_cancel_left m (by omega : (g : Int) ≠ 0)]
  calc (n / (g : Int)) * (d : Int)
      = (n / (g : Int)) * ((g : Int) * ((d / g : Nat) : Int)) := by
          conv => lhs; rw [hd_eq]; simp only [Int.natCast_mul]
    _ = ((g : Int) * (n / (g : Int))) * ((d / g : Nat) : Int) := by
          rw [← Int.mul_assoc, Int.mul_comm (n / (g : Int)) (g : Int)]
    _ = n * ((d / g : Nat) : Int) := by rw [← hn_eq]

def qredZero : QRed := ⟨0, 1, by decide, by decide⟩
def qredOne : QRed := ⟨1, 1, by decide, by decide⟩
def qredHalf : QRed := ⟨1, 2, by decide, by decide⟩
def qredOfInt (z : Int) : QRed := ⟨z, 1, by decide, Nat.coprime_one_right _⟩
def qredOfNat (n : Nat) : QRed := qredOfInt (n : Int)

def qredAdd (a b : QRed) : QRed :=
  mkQRed (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def qredNeg (a : QRed) : QRed :=
  ⟨-a.num, a.den, a.den_pos, by rw [Int.natAbs_neg]; exact a.cop⟩

def qredMul (a b : QRed) : QRed :=
  mkQRed (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def qredDivNat (a : QRed) (k : Nat) (hk : 0 < k) : QRed :=
  mkQRed a.num (a.den * k) (Nat.mul_pos a.den_pos hk)

theorem mkQRed_eq_iff (n1 n2 : Int) (d1 d2 : Nat) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    mkQRed n1 d1 hd1 = mkQRed n2 d2 hd2 ↔ n1 * (d2 : Int) = n2 * (d1 : Int) := by
  constructor
  · intro heq
    have hc1 := mkQRed_cross n1 d1 hd1
    have hc2 := mkQRed_cross n2 d2 hd2
    rw [heq] at hc1
    have hmul : n1 * (d2 : Int) * ((mkQRed n2 d2 hd2).den : Int) =
                n2 * (d1 : Int) * ((mkQRed n2 d2 hd2).den : Int) := by
      calc n1 * (d2 : Int) * ((mkQRed n2 d2 hd2).den : Int)
          = (n1 * ((mkQRed n2 d2 hd2).den : Int)) * (d2 : Int) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = ((mkQRed n2 d2 hd2).num * (d1 : Int)) * (d2 : Int) := by rw [← hc1]
        _ = ((mkQRed n2 d2 hd2).num * (d2 : Int)) * (d1 : Int) := by simp only [Int.mul_comm, Int.mul_left_comm]
        _ = (n2 * ((mkQRed n2 d2 hd2).den : Int)) * (d1 : Int) := by rw [hc2]
        _ = n2 * (d1 : Int) * ((mkQRed n2 d2 hd2).den : Int) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_right (by have := (mkQRed n2 d2 hd2).den_pos; omega) hmul
  · intro hcross
    apply QRed.ext_val
    have hc1 := mkQRed_cross n1 d1 hd1
    have hc2 := mkQRed_cross n2 d2 hd2
    have hmul : (mkQRed n1 d1 hd1).num * ((mkQRed n2 d2 hd2).den : Int) * ((d1 : Int) * (d2 : Int)) =
                (mkQRed n2 d2 hd2).num * ((mkQRed n1 d1 hd1).den : Int) * ((d1 : Int) * (d2 : Int)) := by
      calc (mkQRed n1 d1 hd1).num * ((mkQRed n2 d2 hd2).den : Int) * ((d1 : Int) * (d2 : Int))
          = ((mkQRed n1 d1 hd1).num * (d1 : Int)) * ((mkQRed n2 d2 hd2).den : Int) * (d2 : Int) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (n1 * ((mkQRed n1 d1 hd1).den : Int)) * ((mkQRed n2 d2 hd2).den : Int) * (d2 : Int) := by rw [hc1]
        _ = (n1 * (d2 : Int)) * (((mkQRed n1 d1 hd1).den : Int) * ((mkQRed n2 d2 hd2).den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (n2 * (d1 : Int)) * (((mkQRed n1 d1 hd1).den : Int) * ((mkQRed n2 d2 hd2).den : Int)) := by rw [hcross]
        _ = (n2 * ((mkQRed n2 d2 hd2).den : Int)) * ((mkQRed n1 d1 hd1).den : Int) * (d1 : Int) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = ((mkQRed n2 d2 hd2).num * (d2 : Int)) * ((mkQRed n1 d1 hd1).den : Int) * (d1 : Int) := by rw [← hc2]
        _ = (mkQRed n2 d2 hd2).num * ((mkQRed n1 d1 hd1).den : Int) * ((d1 : Int) * (d2 : Int)) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have hd12 : (d1 : Int) * (d2 : Int) ≠ 0 := by
      have := Int.mul_pos (by omega : (0 : Int) < d1) (by omega : (0 : Int) < d2); omega
    exact Int.eq_of_mul_eq_mul_right hd12 hmul

theorem mkQRed_self (a : QRed) : mkQRed a.num a.den a.den_pos = a := by
  apply QRed.ext_val
  exact mkQRed_cross a.num a.den a.den_pos

theorem qredAdd_mk (n1 n2 : Int) (d1 d2 : Nat) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    qredAdd (mkQRed n1 d1 hd1) (mkQRed n2 d2 hd2) =
    mkQRed (n1 * (d2 : Int) + n2 * (d1 : Int)) (d1 * d2) (Nat.mul_pos hd1 hd2) := by
  unfold qredAdd
  rw [mkQRed_eq_iff]
  have hc1 := mkQRed_cross n1 d1 hd1
  have hc2 := mkQRed_cross n2 d2 hd2
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : (mkQRed n1 d1 hd1).num * ((mkQRed n2 d2 hd2).den : Int) * ((d1 : Int) * (d2 : Int)) =
            n1 * (d2 : Int) * (((mkQRed n1 d1 hd1).den : Int) * ((mkQRed n2 d2 hd2).den : Int)) := by
    calc (mkQRed n1 d1 hd1).num * ((mkQRed n2 d2 hd2).den : Int) * ((d1 : Int) * (d2 : Int))
        = ((mkQRed n1 d1 hd1).num * (d1 : Int)) * (d2 : Int) * ((mkQRed n2 d2 hd2).den : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (n1 * ((mkQRed n1 d1 hd1).den : Int)) * (d2 : Int) * ((mkQRed n2 d2 hd2).den : Int) := by rw [hc1]
      _ = n1 * (d2 : Int) * (((mkQRed n1 d1 hd1).den : Int) * ((mkQRed n2 d2 hd2).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e2 : (mkQRed n2 d2 hd2).num * ((mkQRed n1 d1 hd1).den : Int) * ((d1 : Int) * (d2 : Int)) =
            n2 * (d1 : Int) * (((mkQRed n1 d1 hd1).den : Int) * ((mkQRed n2 d2 hd2).den : Int)) := by
    calc (mkQRed n2 d2 hd2).num * ((mkQRed n1 d1 hd1).den : Int) * ((d1 : Int) * (d2 : Int))
        = ((mkQRed n2 d2 hd2).num * (d2 : Int)) * (d1 : Int) * ((mkQRed n1 d1 hd1).den : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (n2 * ((mkQRed n2 d2 hd2).den : Int)) * (d1 : Int) * ((mkQRed n1 d1 hd1).den : Int) := by rw [hc2]
      _ = n2 * (d1 : Int) * (((mkQRed n1 d1 hd1).den : Int) * ((mkQRed n2 d2 hd2).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2]

theorem qredMul_mk (n1 n2 : Int) (d1 d2 : Nat) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    qredMul (mkQRed n1 d1 hd1) (mkQRed n2 d2 hd2) =
    mkQRed (n1 * n2) (d1 * d2) (Nat.mul_pos hd1 hd2) := by
  unfold qredMul
  rw [mkQRed_eq_iff]
  have hc1 := mkQRed_cross n1 d1 hd1
  have hc2 := mkQRed_cross n2 d2 hd2
  simp only [Int.natCast_mul]
  calc (mkQRed n1 d1 hd1).num * (mkQRed n2 d2 hd2).num * ((d1 : Int) * (d2 : Int))
      = ((mkQRed n1 d1 hd1).num * (d1 : Int)) * ((mkQRed n2 d2 hd2).num * (d2 : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (n1 * ((mkQRed n1 d1 hd1).den : Int)) * (n2 * ((mkQRed n2 d2 hd2).den : Int)) := by rw [hc1, hc2]
    _ = n1 * n2 * (((mkQRed n1 d1 hd1).den : Int) * ((mkQRed n2 d2 hd2).den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

/-- Canonical rational numbers `QRed` form a commutative ring! -/
def qRedCRing : CRing QRed where
  zero := qredZero
  one := qredOne
  add := qredAdd
  neg := qredNeg
  mul := qredMul
  add_assoc := by
    intro a b c
    rw [← mkQRed_self a, ← mkQRed_self b, ← mkQRed_self c]
    rw [qredAdd_mk, qredAdd_mk, qredAdd_mk, qredAdd_mk, mkQRed_eq_iff]
    simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.add_assoc, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  add_comm := by
    intro a b; unfold qredAdd; rw [mkQRed_eq_iff]
    simp only [Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.add_comm]
  zero_add := by
    intro a
    conv => rhs; rw [← mkQRed_self a]
    unfold qredAdd qredZero
    rw [mkQRed_eq_iff]
    simp only [Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one, Nat.one_mul]
  add_neg := by
    intro a; unfold qredAdd qredNeg qredZero
    rw [← mkQRed_self ⟨0, 1, by decide, by decide⟩, mkQRed_eq_iff]
    simp only [Int.neg_mul, Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact Int.add_right_neg (a.num * (a.den : Int))
  mul_assoc := by
    intro a b c
    rw [← mkQRed_self a, ← mkQRed_self b, ← mkQRed_self c]
    rw [qredMul_mk, qredMul_mk, qredMul_mk, qredMul_mk, mkQRed_eq_iff]
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  mul_comm := by
    intro a b; unfold qredMul; rw [mkQRed_eq_iff]
    simp only [Int.natCast_mul, Int.mul_comm]
  one_mul := by
    intro a
    conv => rhs; rw [← mkQRed_self a]
    unfold qredMul qredOne
    rw [mkQRed_eq_iff]
    simp only [Int.one_mul, Nat.one_mul]
  left_distrib := by
    intro a b c
    rw [← mkQRed_self a, ← mkQRed_self b, ← mkQRed_self c]
    rw [qredAdd_mk, qredMul_mk, qredMul_mk, qredMul_mk, qredAdd_mk, mkQRed_eq_iff]
    simp only [Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Formal rational power series `QSeries := Nat -> QRed` (with Cauchy product, exact
    term-by-term derivative D, definite integral I, and initial evaluation ev0). -/
def QSeries : Type := Nat → QRed

def qsZero : QSeries := fun _ => qredZero
def qsOne : QSeries := fun n => if n = 0 then qredOne else qredZero
def qsConst (c : QRed) : QSeries := fun n => if n = 0 then c else qredZero
def qsAdd (f g : QSeries) : QSeries := fun n => qredAdd (f n) (g n)
def qsNeg (f : QSeries) : QSeries := fun n => qredNeg (f n)
def qsMul (f g : QSeries) : QSeries := fun n => rsum qRedCRing (n + 1) (fun i => qredMul (f i) (g (n - i)))
def qsHalf (f : QSeries) : QSeries := fun n => qredMul qredHalf (f n)
def qsD (f : QSeries) : QSeries := fun n => qredMul (qredOfNat (n + 1)) (f (n + 1))
def qsI (f : QSeries) : QSeries := fun n => match n with | 0 => qredZero | k + 1 => qredDivNat (f k) (k + 1) (Nat.zero_lt_succ k)
def qsEv0 (f : QSeries) : QSeries := fun n => if n = 0 then f 0 else qredZero

/-- Double-sum triangle reindexing for Cauchy-product associativity on `QSeries`. -/
theorem rsum_cauchy_assoc (a b c : QSeries) (n : Nat) :
    rsum qRedCRing (n + 1) (fun k => qredMul (rsum qRedCRing (k + 1) (fun i => qredMul (a i) (b (k - i)))) (c (n - k))) =
    rsum qRedCRing (n + 1) (fun i => qredMul (a i) (rsum qRedCRing (n - i + 1) (fun j => qredMul (b j) (c (n - i - j))))) := by
  -- Use induction on n: both sides equal sum_{i + j + l = n} a_i b_j c_l!
  -- Prove via indicator sum: sum_{k=0}^n sum_{i=0}^n (if i <= k then a_i b_{k-i} c_{n-k} else 0)
  have hL : rsum qRedCRing (n + 1) (fun k => qredMul (rsum qRedCRing (k + 1) (fun i => qredMul (a i) (b (k - i)))) (c (n - k))) =
      rsum qRedCRing (n + 1) (fun k => rsum qRedCRing (n + 1) (fun i =>
        if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero)) := by
    apply rsum_congr
    intro k hk
    change qRedCRing.mul (rsum qRedCRing (k + 1) (fun i => qredMul (a i) (b (k - i)))) (c (n - k)) = _
    rw [rsum_mul_right]
    have hsplit : n + 1 = (k + 1) + (n - k) := by omega
    calc rsum qRedCRing (k + 1) (fun i => qredMul (qredMul (a i) (b (k - i))) (c (n - k)))
        = qRedCRing.add (rsum qRedCRing (k + 1) (fun i => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero))
                        (rsum qRedCRing (n - k) (fun t => if k + 1 + t ≤ k then qredMul (qredMul (a (k + 1 + t)) (b (k - (k + 1 + t)))) (c (n - k)) else qredZero)) := by
            have h1 : rsum qRedCRing (k + 1) (fun i => qredMul (qredMul (a i) (b (k - i))) (c (n - k))) =
                rsum qRedCRing (k + 1) (fun i => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero) := by
              apply rsum_congr; intro i hi
              have hle : i ≤ k := by omega
              simp only [hle, ↓reduceIte]
            have h2 : rsum qRedCRing (n - k) (fun t => if k + 1 + t ≤ k then qredMul (qredMul (a (k + 1 + t)) (b (k - (k + 1 + t)))) (c (n - k)) else qredZero) = qRedCRing.zero := by
              apply rsum_zero; intro t _
              have hgt : ¬ (k + 1 + t ≤ k) := by omega
              simp only [hgt, ↓reduceIte]; rfl
            rw [h1, h2, add_zero]
      _ = rsum qRedCRing ((k + 1) + (n - k)) (fun i => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero) :=
            (rsum_split qRedCRing (k + 1) (n - k) _).symm
      _ = rsum qRedCRing (n + 1) (fun i => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero) :=
            congrArg (fun m => rsum qRedCRing m _) hsplit.symm
  rw [hL, rsum_swap]
  apply rsum_congr
  intro i hi
  change _ = qRedCRing.mul (a i) (rsum qRedCRing (n - i + 1) (fun j => qredMul (b j) (c (n - i - j))))
  rw [rsum_mul_left]
  have hsplit : n + 1 = i + (n - i + 1) := by omega
  calc rsum qRedCRing (n + 1) (fun k => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero)
      = rsum qRedCRing (i + (n - i + 1)) (fun k => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero) :=
          congrArg (fun m => rsum qRedCRing m _) hsplit
    _ = qRedCRing.add (rsum qRedCRing i (fun k => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero))
                      (rsum qRedCRing (n - i + 1) (fun j => if i ≤ i + j then qredMul (qredMul (a i) (b (i + j - i))) (c (n - (i + j))) else qredZero)) :=
          rsum_split qRedCRing i (n - i + 1) _
    _ = rsum qRedCRing (n - i + 1) (fun j => qredMul (a i) (qredMul (b j) (c (n - i - j)))) := by
          have hz : rsum qRedCRing i (fun k => if i ≤ k then qredMul (qredMul (a i) (b (k - i))) (c (n - k)) else qredZero) = qRedCRing.zero := by
            apply rsum_zero; intro k hk
            have hlt : ¬ (i ≤ k) := by omega
            simp only [hlt, ↓reduceIte]; rfl
          rw [hz, qRedCRing.zero_add]
          apply rsum_congr
          intro j _
          have hle : i ≤ i + j := by omega
          have hsub1 : i + j - i = j := by omega
          have hsub2 : n - (i + j) = n - i - j := by omega
          simp only [hle, hsub1, hsub2, ↓reduceIte]
          exact qRedCRing.mul_assoc (a i) (b j) (c (n - i - j))

/-- Concrete `CRing QSeries` instance! -/
def qSeriesCRing : CRing QSeries where
  zero := qsZero
  one := qsOne
  add := qsAdd
  neg := qsNeg
  mul := qsMul
  add_assoc := fun a b c => funext (fun n => qRedCRing.add_assoc (a n) (b n) (c n))
  add_comm := fun a b => funext (fun n => qRedCRing.add_comm (a n) (b n))
  zero_add := fun a => funext (fun n => qRedCRing.zero_add (a n))
  add_neg := fun a => funext (fun n => qRedCRing.add_neg (a n))
  mul_assoc := fun a b c => funext (fun n => rsum_cauchy_assoc a b c n)
  mul_comm := by
    intro a b; apply funext; intro n
    show rsum qRedCRing (n + 1) (fun i => qredMul (a i) (b (n - i))) =
         rsum qRedCRing (n + 1) (fun i => qredMul (b i) (a (n - i)))
    rw [← rsum_rev qRedCRing (n + 1)]
    apply rsum_congr
    intro i hi
    have h1 : n + 1 - 1 - i = n - i := by omega
    have h2 : n - (n - i) = i := by omega
    rw [h1, h2]
    exact qRedCRing.mul_comm (a (n - i)) (b i)
  one_mul := by
    intro a; apply funext; intro n
    show rsum qRedCRing (n + 1) (fun i => qredMul (if i = 0 then qredOne else qredZero) (a (n - i))) = a n
    have hc : rsum qRedCRing (n + 1) (fun i => qredMul (if i = 0 then qredOne else qredZero) (a (n - i))) =
        rsum qRedCRing (n + 1) (fun i => if i = 0 then a n else qredZero) := by
      apply rsum_congr
      intro i _
      cases Nat.decEq i 0 with
      | isTrue h => subst h; simp only [Nat.sub_zero, ↓reduceIte]; exact qRedCRing.one_mul (a n)
      | isFalse h => simp only [h, ↓reduceIte]; exact zero_mul qRedCRing (a (n - i))
    rw [hc]
    exact rsum_delta qRedCRing (n + 1) 0 (a n) (Nat.zero_lt_succ n)
  left_distrib := by
    intro a b c; apply funext; intro n
    show rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (a i) (qRedCRing.add (b (n - i)) (c (n - i)))) =
         qRedCRing.add (rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (a i) (b (n - i))))
                       (rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (a i) (c (n - i))))
    rw [← rsum_add]
    apply rsum_congr
    intro i _
    exact qRedCRing.left_distrib (a i) (b (n - i)) (c (n - i))

/-- Concrete `DiffIntRing QSeries` instance (proving FTC I & II and Leibniz rule constructively!). -/
def qSeriesDiffIntRing : DiffIntRing QSeries where
  ring := qSeriesCRing
  half := qsHalf
  half_add_self := by
    intro x; apply funext; intro n
    show qRedCRing.add (qRedCRing.mul qredHalf (x n)) (qRedCRing.mul qredHalf (x n)) = x n
    rw [← right_distrib qRedCRing]
    have h1 : qRedCRing.add qredHalf qredHalf = qredOne := by
      show qredAdd qredHalf qredHalf = qredOne
      unfold qredAdd qredHalf qredOne
      rw [← mkQRed_self ⟨1, 1, by decide, by decide⟩, mkQRed_eq_iff]; decide
    rw [h1]
    exact qRedCRing.one_mul (x n)
  half_mul := by
    intro x y; apply funext; intro n
    show rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (qRedCRing.mul qredHalf (x i)) (y (n - i))) =
         qRedCRing.mul qredHalf (rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (x i) (y (n - i))))
    rw [rsum_mul_left]
    apply rsum_congr
    intro i _
    exact qRedCRing.mul_assoc qredHalf (x i) (y (n - i))
  D := qsD
  I := qsI
  ev0 := qsEv0
  D_add := fun a b => funext (fun n => qRedCRing.left_distrib (qredOfNat (n + 1)) (a (n + 1)) (b (n + 1)))
  D_neg := fun a => funext (fun n => mul_neg qRedCRing (qredOfNat (n + 1)) (a (n + 1)))
  D_mul := by
    -- Exact Leibniz rule on formal power series:
    -- (n+1) * sum_{i=0}^{n+1} a_i b_{n+1-i} = sum_{i=0}^n (i+1) a_{i+1} b_{n-i} + sum_{i=0}^n a_i (n-i+1) b_{n-i+1}!
    intro a b; apply funext; intro n
    show qRedCRing.mul (qredOfNat (n + 1)) (rsum qRedCRing (n + 2) (fun i => qRedCRing.mul (a i) (b (n + 1 - i)))) =
         qRedCRing.add (rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (qRedCRing.mul (qredOfNat (i + 1)) (a (i + 1))) (b (n - i))))
                       (rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (a i) (qRedCRing.mul (qredOfNat (n - i + 1)) (b (n - i + 1)))))
    rw [rsum_mul_left]
    have hsplit_term : ∀ i : Nat, i < n + 2 →
        qRedCRing.mul (qredOfNat (n + 1)) (qRedCRing.mul (a i) (b (n + 1 - i))) =
        qRedCRing.add (qRedCRing.mul (qredOfNat i) (qRedCRing.mul (a i) (b (n + 1 - i))))
                      (qRedCRing.mul (qredOfNat (n + 1 - i)) (qRedCRing.mul (a i) (b (n + 1 - i)))) := by
      intro i hi
      rw [← right_distrib qRedCRing]
      have hnat : qRedCRing.add (qredOfNat i) (qredOfNat (n + 1 - i)) = qredOfNat (n + 1) := by
        show qredAdd (qredOfNat i) (qredOfNat (n + 1 - i)) = qredOfNat (n + 1)
        unfold qredAdd qredOfNat qredOfInt
        rw [← mkQRed_self ⟨((n + 1 : Nat) : Int), 1, by decide, Nat.coprime_one_right _⟩, mkQRed_eq_iff]
        simp only [Int.natCast_one, Int.mul_one, Nat.mul_one]
        omega
      rw [hnat]
    rw [rsum_congr qRedCRing (n + 2) _ _ hsplit_term, rsum_add]
    have h1 : rsum qRedCRing (n + 2) (fun i => qRedCRing.mul (qredOfNat i) (qRedCRing.mul (a i) (b (n + 1 - i)))) =
        rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (qRedCRing.mul (qredOfNat (i + 1)) (a (i + 1))) (b (n - i))) := by
      have hsp := rsum_split qRedCRing 1 (n + 1) (fun i => qRedCRing.mul (qredOfNat i) (qRedCRing.mul (a i) (b (n + 1 - i))))
      have h1n : 1 + (n + 1) = n + 2 := by omega
      rw [h1n] at hsp
      rw [hsp]
      have hz0 : rsum qRedCRing 1 (fun i => qRedCRing.mul (qredOfNat i) (qRedCRing.mul (a i) (b (n + 1 - i)))) = qRedCRing.zero := by
        simp only [rsum, qRedCRing.zero_add]
        exact zero_mul qRedCRing _
      rw [hz0, qRedCRing.zero_add]
      apply rsum_congr
      intro i _
      have hi1 : 1 + i = i + 1 := by omega
      have hsub : n + 1 - (i + 1) = n - i := by omega
      rw [hi1, hsub]
      exact (qRedCRing.mul_assoc _ _ _).symm
    have h2 : rsum qRedCRing (n + 2) (fun i => qRedCRing.mul (qredOfNat (n + 1 - i)) (qRedCRing.mul (a i) (b (n + 1 - i)))) =
        rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (a i) (qRedCRing.mul (qredOfNat (n - i + 1)) (b (n - i + 1)))) := by
      show qRedCRing.add (rsum qRedCRing (n + 1) (fun i => qRedCRing.mul (qredOfNat (n + 1 - i)) (qRedCRing.mul (a i) (b (n + 1 - i)))))
                         (qRedCRing.mul (qredOfNat (n + 1 - (n + 1))) (qRedCRing.mul (a (n + 1)) (b (n + 1 - (n + 1))))) = _
      have hzlast : qRedCRing.mul (qredOfNat (n + 1 - (n + 1))) (qRedCRing.mul (a (n + 1)) (b (n + 1 - (n + 1)))) = qRedCRing.zero := by
        rw [Nat.sub_self]; exact zero_mul qRedCRing _
      rw [hzlast, add_zero]
      apply rsum_congr
      intro i hi
      have hsub : n + 1 - i = n - i + 1 := by omega
      rw [hsub, ← qRedCRing.mul_assoc, qRedCRing.mul_comm (qredOfNat (n - i + 1)) (a i), qRedCRing.mul_assoc]
    rw [h1, h2]
  D_one := by
    apply funext; intro n
    show qredMul (qredOfNat (n + 1)) (if n + 1 = 0 then qredOne else qredZero) = qredZero
    have hne : n + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    exact mul_zero qRedCRing _
  D_zero := funext (fun n => mul_zero qRedCRing (qredOfNat (n + 1)))
  I_add := by
    intro a b; apply funext; intro n
    cases n with
    | zero => exact (qRedCRing.zero_add qredZero).symm
    | succ k =>
      show qredDivNat (qredAdd (a k) (b k)) (k + 1) (Nat.zero_lt_succ k) =
           qredAdd (qredDivNat (a k) (k + 1) (Nat.zero_lt_succ k)) (qredDivNat (b k) (k + 1) (Nat.zero_lt_succ k))
      unfold qredDivNat
      rw [qredAdd_mk]
      unfold qredAdd
      rw [mkQRed_eq_iff]
      have hc := mkQRed_cross ((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int))
                              ((a k).den * (b k).den) (Nat.mul_pos (a k).den_pos (b k).den_pos)
      simp only [Int.natCast_mul, Int.add_mul]
      calc (mkQRed ((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int))
                   ((a k).den * (b k).den) (Nat.mul_pos (a k).den_pos (b k).den_pos)).num *
           (((a k).den : Int) * ((k + 1 : Nat) : Int) * (((b k).den : Int) * ((k + 1 : Nat) : Int)))
          = ((mkQRed ((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int))
                     ((a k).den * (b k).den) (Nat.mul_pos (a k).den_pos (b k).den_pos)).num *
             (((a k).den : Int) * ((b k).den : Int))) * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int)) *
             ((mkQRed ((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int))
                      ((a k).den * (b k).den) (Nat.mul_pos (a k).den_pos (b k).den_pos)).den : Int)) *
            (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) := by
              rw [← Int.natCast_mul (a k).den (b k).den, hc]
        _ = ((a k).num * (((b k).den : Int) * ((k + 1 : Nat) : Int)) +
             (b k).num * (((a k).den : Int) * ((k + 1 : Nat) : Int))) *
            (((mkQRed ((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int))
                      ((a k).den * (b k).den) (Nat.mul_pos (a k).den_pos (b k).den_pos)).den : Int) *
             ((k + 1 : Nat) : Int)) := by
              simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (a k).num * (((b k).den : Int) * ((k + 1 : Nat) : Int)) *
            (((mkQRed ((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int))
                      ((a k).den * (b k).den) (Nat.mul_pos (a k).den_pos (b k).den_pos)).den : Int) *
             ((k + 1 : Nat) : Int)) +
            (b k).num * (((a k).den : Int) * ((k + 1 : Nat) : Int)) *
            (((mkQRed ((a k).num * ((b k).den : Int) + (b k).num * ((a k).den : Int))
                      ((a k).den * (b k).den) (Nat.mul_pos (a k).den_pos (b k).den_pos)).den : Int) *
             ((k + 1 : Nat) : Int)) := Int.add_mul _ _ _
  I_neg := by
    intro a; apply funext; intro n
    cases n with
    | zero => rfl
    | succ k =>
      show qredDivNat (qredNeg (a k)) (k + 1) (Nat.zero_lt_succ k) =
           qredNeg (qredDivNat (a k) (k + 1) (Nat.zero_lt_succ k))
      apply QRed.ext_val
      have hdk : 0 < (a k).den * (k + 1) := Nat.mul_pos (a k).den_pos (Nat.zero_lt_succ k)
      have hc1 := mkQRed_cross (-(a k).num) ((a k).den * (k + 1)) hdk
      have hc2 := mkQRed_cross (a k).num ((a k).den * (k + 1)) hdk
      have hd_pos : (((a k).den * (k + 1) : Nat) : Int) ≠ 0 :=
        Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hdk)
      apply Int.eq_of_mul_eq_mul_right hd_pos
      unfold qredDivNat qredNeg
      simp only []
      calc (mkQRed (-(a k).num) ((a k).den * (k + 1)) hdk).num *
           ((mkQRed (a k).num ((a k).den * (k + 1)) hdk).den : Int) * (((a k).den * (k + 1) : Nat) : Int)
          = ((mkQRed (-(a k).num) ((a k).den * (k + 1)) hdk).num * (((a k).den * (k + 1) : Nat) : Int)) *
            ((mkQRed (a k).num ((a k).den * (k + 1)) hdk).den : Int) := by
              simp only [Int.mul_comm, Int.mul_left_comm]
        _ = ((-(a k).num) * ((mkQRed (-(a k).num) ((a k).den * (k + 1)) hdk).den : Int)) *
            ((mkQRed (a k).num ((a k).den * (k + 1)) hdk).den : Int) := by rw [hc1]
        _ = -(((a k).num * ((mkQRed (a k).num ((a k).den * (k + 1)) hdk).den : Int)) *
              ((mkQRed (-(a k).num) ((a k).den * (k + 1)) hdk).den : Int)) := by
              simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = -(((mkQRed (a k).num ((a k).den * (k + 1)) hdk).num * (((a k).den * (k + 1) : Nat) : Int)) *
              ((mkQRed (-(a k).num) ((a k).den * (k + 1)) hdk).den : Int)) := by rw [← hc2]
        _ = -((mkQRed (a k).num ((a k).den * (k + 1)) hdk).num) *
            ((mkQRed (-(a k).num) ((a k).den * (k + 1)) hdk).den : Int) * (((a k).den * (k + 1) : Nat) : Int) := by
              simp only [Int.neg_mul]
              congr 1
              rw [Int.mul_assoc, Int.mul_comm (((a k).den * (k + 1) : Nat) : Int), ← Int.mul_assoc]
  I_zero := by
    apply funext; intro n
    cases n with
    | zero => rfl
    | succ k =>
      show qredDivNat qredZero (k + 1) (Nat.zero_lt_succ k) = qredZero
      conv => rhs; rw [← mkQRed_self qredZero]
      unfold qredDivNat qredZero
      rw [mkQRed_eq_iff]
      simp only [Int.zero_mul]
  ev0_add := by
    intro a b; apply funext; intro n
    cases n with
    | zero => rfl
    | succ k =>
      show qredZero = qredAdd qredZero qredZero
      exact (qRedCRing.zero_add qredZero).symm
  ev0_neg := by
    intro a; apply funext; intro n
    cases n with | zero => rfl | succ k => rfl
  ev0_mul := by
    intro a b; apply funext; intro n
    cases n with
    | zero =>
      show qredAdd qredZero (qredMul (a 0) (b 0)) =
           qredAdd qredZero (qredMul (a 0) (b 0))
      rfl
    | succ k =>
      show qredZero = rsum qRedCRing (k + 2) (fun i => qredMul (if i = 0 then a 0 else qredZero)
                                                               (if k + 1 - i = 0 then b 0 else qredZero))
      symm
      apply rsum_zero
      intro i hi
      cases Nat.decEq i 0 with
      | isTrue h =>
        subst h
        have hne : k + 1 - 0 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        exact mul_zero qRedCRing _
      | isFalse h =>
        simp only [h, ↓reduceIte]
        exact zero_mul qRedCRing _
  ev0_zero := funext (fun n => by cases n <;> rfl)
  ev0_one := funext (fun n => by cases n <;> rfl)
  ev0_I := fun _ => funext (fun n => by cases n <;> rfl)
  D_I := by
    intro a; apply funext; intro n
    show qredMul (qredOfNat (n + 1)) (qredDivNat (a n) (n + 1) (Nat.zero_lt_succ n)) = a n
    conv => rhs; rw [← mkQRed_self (a n)]
    have h1 : qredOfNat (n + 1) = mkQRed ((n + 1 : Nat) : Int) 1 (by decide) := (mkQRed_self (qredOfNat (n + 1))).symm
    rw [h1]
    unfold qredDivNat
    rw [qredMul_mk, mkQRed_eq_iff]
    simp only [Nat.one_mul, Int.natCast_mul, Int.mul_comm, Int.mul_left_comm]
  I_D := by
    intro a; apply funext; intro n
    cases n with
    | zero =>
      show qredZero = qredAdd (a 0) (qredNeg (a 0))
      exact (qRedCRing.add_neg (a 0)).symm
    | succ k =>
      show qredDivNat (qredMul (qredOfNat (k + 1)) (a (k + 1))) (k + 1) (Nat.zero_lt_succ k) =
           qRedCRing.add (a (k + 1)) (qredNeg qredZero)
      have hneg0 : qredNeg qredZero = qRedCRing.zero := rfl
      rw [hneg0, add_zero qRedCRing]
      conv => rhs; rw [← mkQRed_self (a (k + 1))]
      unfold qredDivNat qredMul qredOfNat qredOfInt
      rw [mkQRed_eq_iff]
      have hc := mkQRed_cross (((k + 1 : Nat) : Int) * (a (k + 1)).num) (1 * (a (k + 1)).den)
                              (Nat.mul_pos (by decide) (a (k + 1)).den_pos)
      simp only [Nat.one_mul, Int.natCast_mul] at hc ⊢
      calc (mkQRed (((k + 1 : Nat) : Int) * (a (k + 1)).num) (a (k + 1)).den _).num * ((a (k + 1)).den : Int)
          = ((k + 1 : Nat) : Int) * (a (k + 1)).num *
            ((mkQRed (((k + 1 : Nat) : Int) * (a (k + 1)).num) (a (k + 1)).den _).den : Int) := hc
        _ = (a (k + 1)).num * (((mkQRed (((k + 1 : Nat) : Int) * (a (k + 1)).num) (a (k + 1)).den _).den : Int) *
            ((k + 1 : Nat) : Int)) := by simp only [Int.mul_assoc, Int.mul_comm]

/-- Helper: constant `QSeries` satisfies `IsConst qSeriesDiffIntRing`. -/
theorem qsConst_isConst (c : QRed) : IsConst qSeriesDiffIntRing (qsConst c) := by
  constructor
  · apply funext; intro n
    show qredMul (qredOfNat (n + 1)) (if n + 1 = 0 then c else qredZero) = qredZero
    have hne : n + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    exact mul_zero qRedCRing _
  · apply funext; intro n
    cases n <;> rfl

/-- Concrete benchmark A12(a) parameter instance on `QSeries`:
    j(s) = 1 + 2*s + 3*s^2, mu = 3, k2 = 5, k3 = 0, k4 = 7 (vs k4 = 19),
    and 2 harmonic bath modes (2, 3, 5, 7) and (3, -2, 11, -4) (matching the Python ODE!). -/
def concreteJPoly : QSeries :=
  fun n => match n with | 0 => qredOfInt 1 | 1 => qredOfInt 2 | 2 => qredOfInt 3 | _ => qredZero

def concreteModes : List (BathMode QSeries) :=
  [ { om := qsConst (qredOfInt 2), b := qsConst (qredOfInt 3),
      X0 := qsConst (qredOfInt 5), Y0 := qsConst (qredOfInt 7) },
    { om := qsConst (qredOfInt 3), b := qsConst (qredOfInt (-2)),
      X0 := qsConst (qredOfInt 11), Y0 := qsConst (qredOfInt (-4)) } ]

def concreteParamsA : A12Params QSeries :=
  { j := concreteJPoly, mu := qsConst (qredOfInt 3),
    k2 := qsConst (qredOfInt 5), k3 := qsConst qredZero, k4 := qsConst (qredOfInt 7),
    modes := concreteModes }

theorem concreteParamsA_const : ParamsConst qSeriesDiffIntRing concreteParamsA := by
  refine ⟨qsConst_isConst _, qsConst_isConst _, qsConst_isConst _, qsConst_isConst _, ?_⟩
  intro m hm
  cases hm with
  | head => exact ⟨qsConst_isConst _, qsConst_isConst _, qsConst_isConst _, qsConst_isConst _⟩
  | tail _ h2 =>
    cases h2 with
    | head => exact ⟨qsConst_isConst _, qsConst_isConst _, qsConst_isConst _, qsConst_isConst _⟩
    | tail _ h3 => cases h3

/-- Theorem C2.5 (Concrete Non-Vacuous Instantiation of the Coupled A12(a) ODE on `QSeries`):
    Applies Theorems C2.2 and C2.3 directly to `concreteParamsA` (j(s) = 1 + 2s + 3s^2,
    2 bath modes, F = 3*5 + (-2)*11 = -7, k4 = 7 vs 19) on the concrete formal power series
    differential-integral ring `qSeriesDiffIntRing`, proving:
      - Exact leading A12(a) formula D(dq.c6) = j*((3 - 7s)*P_3 - 7*I(P_3))
      - Exact quartic invariance through alpha^6 and exact -(19 - 7)*q_2^3 shift at alpha^7! -/
theorem a12a_concrete_qseries_instance :
    let A := qSeriesDiffIntRing
    let C := A.ring
    let sol := solveA12Ode7 A false concreteParamsA
    let solAff := solveA12Ode7 A true concreteParamsA
    let solB := solveA12Ode7 A false { concreteParamsA with k4 := qsConst (qredOfInt 19) }
    let s := A.I C.one
    let F := totalForcing C concreteParamsA.modes
    let lin := C.add concreteParamsA.mu (C.mul F s)
    let q2 := A.I (C.mul concreteParamsA.j lin)
    let P_mu := rsub C (A.half (C.mul concreteParamsA.j (C.mul lin lin))) (C.mul F q2)
    (jsub C sol.q solAff.q).c5 = C.zero ∧
    (jsub C sol.p solAff.p).c5 = C.mul F (A.I P_mu) ∧
    A.D (jsub C sol.q solAff.q).c6 = C.mul concreteParamsA.j (C.add (C.mul lin P_mu) (C.mul F (A.I P_mu))) ∧
    JetEqUpTo 6 sol.q solB.q ∧
    JetEqUpTo 6 sol.p solB.p ∧
    A.D (rsub C solB.p.c7 sol.p.c7) =
      C.neg (C.mul (rsub C (qsConst (qredOfInt 19)) concreteParamsA.k4) (C.mul q2 (C.mul q2 q2))) := by
  have h1 := (a12a_derived_7jet_expansion qSeriesDiffIntRing concreteParamsA concreteParamsA_const).2.2
    (by apply funext; intro n; cases n <;> rfl)
  have h2 := a12a_derived_quartic_isolation qSeriesDiffIntRing concreteParamsA (qsConst (qredOfInt 19))
    concreteParamsA_const (by apply funext; intro n; cases n <;> rfl) (qsConst_isConst _)
  exact ⟨h1.2.1, h1.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

/-- NonVacuity witness for Part C2 (order-7 Ser7 & concrete QSeries evaluation). -/
theorem nonvacuity_taylor_jet7_a12 :
    let X : Ser7 := ⟨0, 0, 2, 0, 0, 0, 0, 0⟩
    (smul (ssub sone X) (smul (invSqrt16 X) (invSqrt16 X)) = sconst 256) ∧
    ((invSqrt16 X).c6 = 40) ∧
    (totalForcing qSeriesCRing concreteModes 0 = qredOfInt (-7)) :=
  ⟨rfl, rfl, QRed.ext_val (by decide)⟩

end SchurSteklov.TaylorJet7A12
