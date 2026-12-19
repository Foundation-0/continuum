/-
SPDX-License-Identifier: Apache-2.0
PhysicsPack/TangentAlgebra.lean

Exact noncommutative Lie/commutator, Jacobi, Kato orthogonal-projection tangent
algebra, reduced-resolvent intertwiner, and arbitrary-dimension exact rational
matrix algebra (`Mat n`, generalizing `n = 1` with explicit `n = 1` collapse
proof and non-degenerate `n = 2`, `n = 3` witnesses).

Formalizes noncommutative adiabatic tangent algebra, reduced resolvents, and
finite-matrix trace cyclic & orthogonal invariance in Pure-`Init` Lean 4.36.0
(`<= [propext, Quot.sound]`, zero Mathlib, zero `Classical.choice`, zero
`sorryAx`, zero `native_decide`).
-/

import PhysicsPack.RatQ

namespace PhysicsPack

/-- Associative unital ring (pure-Init, zero axioms). -/
structure AssocRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Associative unital *-ring with anti-multiplicative involution. -/
structure StarAssocRing (α : Type) extends AssocRing α where
  star : α → α
  star_invol : ∀ a, star (star a) = a
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_neg : ∀ a, star (neg a) = neg (star a)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_one : star one = one

namespace TangentAlgebra

def rsub {α : Type} (R : AssocRing α) (a b : α) : α := R.add a (R.neg b)

/-- Ring commutator `[a, b] = a * b - b * a`. -/
def comm {α : Type} (R : AssocRing α) (a b : α) : α := rsub R (R.mul a b) (R.mul b a)

/-- Idempotent projection predicate `P^2 = P`. -/
def IsProj {α : Type} (R : AssocRing α) (P : α) : Prop := R.mul P P = P

/-- Projection tangent vector predicate `D = P D + D P`. -/
def IsTangent {α : Type} (R : AssocRing α) (P D : α) : Prop := D = R.add (R.mul P D) (R.mul D P)

/-- Central element predicate `∀ X, E X = X E`. -/
def IsCentral {α : Type} (R : AssocRing α) (E : α) : Prop := ∀ X, R.mul E X = R.mul X E

/-- Kato reduced resolvent predicate for `(H, E, P)`. -/
structure IsReducedResolvent {α : Type} (R : AssocRing α) (H E P Res : α) : Prop where
  proj : IsProj R P
  central_E : IsCentral R E
  hp_eq : R.mul H P = R.mul E P
  ph_eq : R.mul P H = R.mul E P
  left_inv : R.mul (rsub R H E) Res = rsub R R.one P
  right_inv : R.mul Res (rsub R H E) = rsub R R.one P
  res_p : R.mul Res P = R.zero
  p_res : R.mul P Res = R.zero

-- Elementary ring lemmas (0 axioms)

theorem radd_zero {α : Type} (R : AssocRing α) (a : α) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem rneg_add_cancel {α : Type} (R : AssocRing α) (a : α) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

theorem radd_left_comm {α : Type} (R : AssocRing α) (a b c : α) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

theorem radd_left_cancel {α : Type} (R : AssocRing α) {a b c : α} (h : R.add a b = R.add a c) : b = c := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [rneg_add_cancel]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add R.zero c := by rw [rneg_add_cancel]
    _ = c := R.zero_add c

theorem rneg_unique {α : Type} (R : AssocRing α) {a b : α} (h : R.add a b = R.zero) : b = R.neg a := by
  apply radd_left_cancel R (a := a)
  rw [h, R.add_neg_cancel]

theorem rneg_zero {α : Type} (R : AssocRing α) : R.neg R.zero = R.zero :=
  (rneg_unique R (R.zero_add R.zero)).symm

theorem rneg_neg {α : Type} (R : AssocRing α) (a : α) : R.neg (R.neg a) = a :=
  (rneg_unique R (rneg_add_cancel R a)).symm

theorem rneg_add {α : Type} (R : AssocRing α) (a b : α) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply rneg_unique R
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add a (R.add b (R.add (R.neg a) (R.neg b))) := R.add_assoc _ _ _
    _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by rw [radd_left_comm R b (R.neg a)]
    _ = R.add a (R.add (R.neg a) R.zero) := by rw [R.add_neg_cancel]
    _ = R.add a (R.neg a) := by rw [radd_zero]
    _ = R.zero := R.add_neg_cancel a

theorem rsub_self {α : Type} (R : AssocRing α) (a : α) : rsub R a a = R.zero := R.add_neg_cancel a

theorem rsub_zero {α : Type} (R : AssocRing α) (a : α) : rsub R a R.zero = a := by
  unfold rsub
  rw [rneg_zero, radd_zero]

theorem rzero_sub {α : Type} (R : AssocRing α) (a : α) : rsub R R.zero a = R.neg a := R.zero_add (R.neg a)

theorem rneg_sub {α : Type} (R : AssocRing α) (a b : α) : R.neg (rsub R a b) = rsub R b a := by
  unfold rsub
  rw [rneg_add, rneg_neg, R.add_comm]

theorem rsub_add_cancel {α : Type} (R : AssocRing α) (a b : α) : R.add (rsub R a b) b = a := by
  unfold rsub
  rw [R.add_assoc, rneg_add_cancel, radd_zero]

theorem radd_sub_cancel {α : Type} (R : AssocRing α) (a b : α) : rsub R (R.add a b) b = a := by
  unfold rsub
  rw [R.add_assoc, R.add_neg_cancel, radd_zero]

theorem rzero_mul {α : Type} (R : AssocRing α) (a : α) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.zero_add, radd_zero]
  exact radd_left_cancel R h

theorem rmul_zero {α : Type} (R : AssocRing α) (a : α) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, radd_zero]
  exact radd_left_cancel R h

theorem rneg_mul {α : Type} (R : AssocRing α) (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply rneg_unique R
  rw [← R.right_distrib, R.add_neg_cancel, rzero_mul]

theorem rmul_neg {α : Type} (R : AssocRing α) (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply rneg_unique R
  rw [← R.left_distrib, R.add_neg_cancel, rmul_zero]

theorem rmul_sub {α : Type} (R : AssocRing α) (a b c : α) :
    R.mul a (rsub R b c) = rsub R (R.mul a b) (R.mul a c) := by
  unfold rsub
  rw [R.left_distrib, rmul_neg]

theorem rsub_mul {α : Type} (R : AssocRing α) (a b c : α) :
    R.mul (rsub R a b) c = rsub R (R.mul a c) (R.mul b c) := by
  unfold rsub
  rw [R.right_distrib, rneg_mul]

-- Lie bracket / commutator and Jacobi identities

theorem comm_self {α : Type} (R : AssocRing α) (a : α) : comm R a a = R.zero :=
  rsub_self R (R.mul a a)

theorem comm_antisymm {α : Type} (R : AssocRing α) (a b : α) : comm R a b = R.neg (comm R b a) :=
  (rneg_sub R (R.mul b a) (R.mul a b)).symm

theorem comm_add_left {α : Type} (R : AssocRing α) (a b c : α) :
    comm R (R.add a b) c = R.add (comm R a c) (comm R b c) := by
  unfold comm rsub
  rw [R.right_distrib, R.left_distrib, rneg_add]
  rw [R.add_assoc, R.add_assoc, radd_left_comm R (R.mul b c)]

theorem comm_add_right {α : Type} (R : AssocRing α) (a b c : α) :
    comm R a (R.add b c) = R.add (comm R a b) (comm R a c) := by
  unfold comm rsub
  rw [R.left_distrib, R.right_distrib, rneg_add]
  rw [R.add_assoc, R.add_assoc, radd_left_comm R (R.mul a c)]

theorem comm_neg_left {α : Type} (R : AssocRing α) (a b : α) : comm R (R.neg a) b = R.neg (comm R a b) := by
  unfold comm rsub
  rw [rneg_mul, rmul_neg, rneg_add, rneg_neg]

theorem comm_neg_right {α : Type} (R : AssocRing α) (a b : α) : comm R a (R.neg b) = R.neg (comm R a b) := by
  unfold comm rsub
  rw [rmul_neg, rneg_mul, rneg_add, rneg_neg]

theorem comm_leibniz {α : Type} (R : AssocRing α) (a b c : α) :
    comm R a (R.mul b c) = R.add (R.mul (comm R a b) c) (R.mul b (comm R a c)) := by
  unfold comm
  rw [rsub_mul, rmul_sub]
  unfold rsub
  rw [R.mul_assoc, R.mul_assoc, R.mul_assoc]
  rw [R.add_assoc, ← R.add_assoc (R.neg (R.mul b (R.mul a c))), rneg_add_cancel, R.zero_add]

private theorem rsub_cancel_six {α : Type} (R : AssocRing α) (u1 u2 u3 u4 u5 u6 : α) :
    R.add (R.add (rsub R u1 u2) (rsub R u3 u4))
      (R.add (R.add (rsub R u2 u3) (rsub R u4 u5)) (R.add (rsub R u5 u6) (rsub R u6 u1))) =
      R.zero := by
  unfold rsub
  have collapse : ∀ x y z : α, R.add (R.add x (R.neg y)) (R.add y z) = R.add x z := by
    intro x y z
    rw [R.add_assoc, ← R.add_assoc (R.neg y) y z, rneg_add_cancel, R.zero_add]
  have step1 : R.add (R.add u5 (R.neg u6)) (R.add u6 (R.neg u1)) = R.add u5 (R.neg u1) :=
    collapse u5 u6 (R.neg u1)
  have step2 : R.add (R.add u4 (R.neg u5)) (R.add u5 (R.neg u1)) = R.add u4 (R.neg u1) :=
    collapse u4 u5 (R.neg u1)
  rw [step1, R.add_assoc (R.add u2 (R.neg u3)), step2]
  rw [R.add_assoc (R.add u1 (R.neg u2))]
  rw [radd_left_comm R (R.add u3 (R.neg u4)) (R.add u2 (R.neg u3))]
  have step4 : R.add (R.add u3 (R.neg u4)) (R.add u4 (R.neg u1)) = R.add u3 (R.neg u1) :=
    collapse u3 u4 (R.neg u1)
  rw [step4]
  have step5 : R.add (R.add u2 (R.neg u3)) (R.add u3 (R.neg u1)) = R.add u2 (R.neg u1) :=
    collapse u2 u3 (R.neg u1)
  rw [step5]
  have step6 : R.add (R.add u1 (R.neg u2)) (R.add u2 (R.neg u1)) = R.add u1 (R.neg u1) :=
    collapse u1 u2 (R.neg u1)
  rw [step6, R.add_neg_cancel]

private theorem comm_nested_expand {α : Type} (R : AssocRing α) (x y z : α) :
    comm R x (comm R y z) =
      R.add (rsub R (R.mul x (R.mul y z)) (R.mul x (R.mul z y)))
        (rsub R (R.mul z (R.mul y x)) (R.mul y (R.mul z x))) := by
  unfold comm
  rw [rmul_sub, rsub_mul]
  unfold rsub
  rw [rneg_add, rneg_neg, R.mul_assoc, R.mul_assoc]
  rw [R.add_comm (R.neg (R.mul y (R.mul z x))) (R.mul z (R.mul y x))]

theorem jacobi_identity {α : Type} (R : AssocRing α) (a b c : α) :
    R.add (R.add (comm R a (comm R b c)) (comm R b (comm R c a))) (comm R c (comm R a b)) =
      R.zero := by
  rw [comm_nested_expand R a b c, comm_nested_expand R b c a, comm_nested_expand R c a b]
  let u1 := R.mul a (R.mul b c)
  let u2 := R.mul a (R.mul c b)
  let u3 := R.mul c (R.mul a b)
  let u4 := R.mul c (R.mul b a)
  let u5 := R.mul b (R.mul c a)
  let u6 := R.mul b (R.mul a c)
  show R.add (R.add (R.add (rsub R u1 u2) (rsub R u4 u5))
        (R.add (rsub R u5 u6) (rsub R u2 u3)))
        (R.add (rsub R u3 u4) (rsub R u6 u1)) = R.zero
  have hre :
      R.add (R.add (R.add (rsub R u1 u2) (rsub R u4 u5))
        (R.add (rsub R u5 u6) (rsub R u2 u3)))
        (R.add (rsub R u3 u4) (rsub R u6 u1)) =
      R.add (R.add (rsub R u1 u2) (rsub R u3 u4))
        (R.add (R.add (rsub R u2 u3) (rsub R u4 u5))
          (R.add (rsub R u5 u6) (rsub R u6 u1))) := by
    let s12 := rsub R u1 u2
    let s23 := rsub R u2 u3
    let s34 := rsub R u3 u4
    let s45 := rsub R u4 u5
    let s56 := rsub R u5 u6
    let s61 := rsub R u6 u1
    show R.add (R.add (R.add s12 s45) (R.add s56 s23)) (R.add s34 s61) =
         R.add (R.add s12 s34) (R.add (R.add s23 s45) (R.add s56 s61))
    calc R.add (R.add (R.add s12 s45) (R.add s56 s23)) (R.add s34 s61)
        = R.add (R.add s12 (R.add s45 (R.add s23 s56))) (R.add s34 s61) := by
            rw [R.add_assoc s12 s45, R.add_comm s56 s23]
      _ = R.add s12 (R.add (R.add s23 (R.add s45 s56)) (R.add s34 s61)) := by
            rw [radd_left_comm R s45 s23 s56, R.add_assoc s12]
      _ = R.add s12 (R.add (R.add s34 s61) (R.add s23 (R.add s45 s56))) := by
            rw [R.add_comm (R.add s23 (R.add s45 s56)) (R.add s34 s61)]
      _ = R.add (R.add s12 s34) (R.add s61 (R.add s23 (R.add s45 s56))) := by
            rw [R.add_assoc s34 s61, ← R.add_assoc s12 s34]
      _ = R.add (R.add s12 s34) (R.add (R.add s23 s45) (R.add s56 s61)) := by
            apply congrArg (R.add (R.add s12 s34))
            rw [R.add_comm s61, R.add_assoc s23, R.add_assoc s45, R.add_assoc s23 s45]
  rw [hre]
  exact rsub_cancel_six R u1 u2 u3 u4 u5 u6

theorem star_comm {α : Type} (S : StarAssocRing α) (a b : α) :
    S.star (comm S.toAssocRing a b) = comm S.toAssocRing (S.star b) (S.star a) := by
  unfold comm rsub
  rw [S.star_add, S.star_neg, S.star_mul, S.star_mul]

theorem star_comm_self_adjoint_skew {α : Type} (S : StarAssocRing α) {a b : α}
    (ha : S.star a = a) (hb : S.star b = b) :
    S.star (comm S.toAssocRing a b) = S.neg (comm S.toAssocRing a b) := by
  rw [star_comm, ha, hb, ← comm_antisymm]

-- Kato Orthogonal Projection & Tangent Algebra Identities

theorem proj_comp_isProj {α : Type} (R : AssocRing α) {P : α} (hP : IsProj R P) :
    IsProj R (rsub R R.one P) := by
  unfold IsProj at *
  rw [rsub_mul, rmul_sub, rmul_sub, R.one_mul, R.one_mul, R.mul_one, hP, rsub_self, rsub_zero]

theorem proj_mul_comp {α : Type} (R : AssocRing α) {P : α} (hP : IsProj R P) :
    R.mul P (rsub R R.one P) = R.zero := by
  rw [rmul_sub, R.mul_one, hP, rsub_self]

theorem comp_mul_proj {α : Type} (R : AssocRing α) {P : α} (hP : IsProj R P) :
    R.mul (rsub R R.one P) P = R.zero := by
  rw [rsub_mul, R.one_mul, hP, rsub_self]

theorem tangent_diag_zero {α : Type} (R : AssocRing α) {P D : α}
    (hP : IsProj R P) (hD : IsTangent R P D) :
    R.mul (R.mul P D) P = R.zero := by
  have h1 : R.mul (R.mul P D) P = R.add (R.mul (R.mul P D) P) (R.mul (R.mul P D) P) := by
    calc R.mul (R.mul P D) P
        = R.mul (R.mul P (R.add (R.mul P D) (R.mul D P))) P := by conv => lhs; rw [hD]
      _ = R.mul (R.add (R.mul P (R.mul P D)) (R.mul P (R.mul D P))) P := by rw [R.left_distrib]
      _ = R.add (R.mul (R.mul P (R.mul P D)) P) (R.mul (R.mul P (R.mul D P)) P) := R.right_distrib _ _ _
      _ = R.add (R.mul (R.mul (R.mul P P) D) P) (R.mul (R.mul P D) (R.mul P P)) := by
            rw [← R.mul_assoc P P D, ← R.mul_assoc P D P, R.mul_assoc (R.mul P D) P P]
      _ = R.add (R.mul (R.mul P D) P) (R.mul (R.mul P D) P) := by rw [hP]
  have h2 : R.add (R.mul (R.mul P D) P) (R.mul (R.mul P D) P) =
      R.add (R.mul (R.mul P D) P) R.zero := by
    rw [radd_zero]
    exact h1.symm
  exact radd_left_cancel R h2

theorem tangent_comp_diag_zero {α : Type} (R : AssocRing α) {P D : α}
    (hP : IsProj R P) (hD : IsTangent R P D) :
    R.mul (R.mul (rsub R R.one P) D) (rsub R R.one P) = R.zero := by
  have h1 : R.mul (rsub R R.one P) D = R.mul D P := by
    rw [rsub_mul, R.one_mul]
    calc rsub R D (R.mul P D)
        = rsub R (R.add (R.mul P D) (R.mul D P)) (R.mul P D) := by rw [← hD]
      _ = rsub R (R.add (R.mul D P) (R.mul P D)) (R.mul P D) := by rw [R.add_comm]
      _ = R.mul D P := radd_sub_cancel R (R.mul D P) (R.mul P D)
  rw [h1, R.mul_assoc, proj_mul_comp R hP, rmul_zero]

theorem tangent_offdiag_decomp {α : Type} (R : AssocRing α) {P D : α}
    (hP : IsProj R P) (hD : IsTangent R P D) :
    D = R.add (R.mul (R.mul (rsub R R.one P) D) P)
              (R.mul (R.mul P D) (rsub R R.one P)) := by
  have hPD : R.mul (R.mul P D) P = R.zero := tangent_diag_zero R hP hD
  have h1 : R.mul (R.mul (rsub R R.one P) D) P = R.mul D P := by
    rw [rsub_mul, R.one_mul, rsub_mul, hPD, rsub_zero]
  have h2 : R.mul (R.mul P D) (rsub R R.one P) = R.mul P D := by
    rw [rmul_sub, R.mul_one, hPD, rsub_zero]
  rw [h1, h2, R.add_comm]
  exact hD

/-- Fundamental Kato generator identity: `[[D, P], P] = D`. -/
theorem kato_generator_comm {α : Type} (R : AssocRing α) {P D : α}
    (hP : IsProj R P) (hD : IsTangent R P D) :
    comm R (comm R D P) P = D := by
  have hPD : R.mul (R.mul P D) P = R.zero := tangent_diag_zero R hP hD
  unfold comm
  rw [rsub_mul, rmul_sub]
  rw [R.mul_assoc D P P, hP, hPD, rsub_zero]
  rw [← R.mul_assoc P D P, hPD, ← R.mul_assoc P P D, hP, rzero_sub]
  unfold rsub
  rw [rneg_neg, R.add_comm]
  exact hD.symm

theorem kato_generator_offdiag {α : Type} (R : AssocRing α) {P D : α}
    (hP : IsProj R P) (hD : IsTangent R P D) :
    R.mul (R.mul P (comm R D P)) P = R.zero ∧
    R.mul (R.mul (rsub R R.one P) (comm R D P)) (rsub R R.one P) = R.zero := by
  have hPD : R.mul (R.mul P D) P = R.zero := tangent_diag_zero R hP hD
  constructor
  · unfold comm
    rw [rmul_sub, rsub_mul, ← R.mul_assoc P D P, R.mul_assoc (R.mul P D) P P, hP,
        ← R.mul_assoc P P D, hP, hPD, rsub_self]
  · unfold comm
    rw [rmul_sub R (rsub R R.one P) (R.mul D P) (R.mul P D),
        rsub_mul R (R.mul (rsub R R.one P) (R.mul D P)) (R.mul (rsub R R.one P) (R.mul P D)) (rsub R R.one P)]
    have h1 : R.mul (R.mul (rsub R R.one P) (R.mul D P)) (rsub R R.one P) = R.zero := by
      rw [← R.mul_assoc (rsub R R.one P) D P, R.mul_assoc (R.mul (rsub R R.one P) D) P (rsub R R.one P),
          proj_mul_comp R hP, rmul_zero]
    have h2 : R.mul (R.mul (rsub R R.one P) (R.mul P D)) (rsub R R.one P) = R.zero := by
      rw [← R.mul_assoc (rsub R R.one P) P D, comp_mul_proj R hP, rzero_mul, rzero_mul]
    rw [h1, h2, rsub_self]

/-- Uniqueness of the off-diagonal Kato generator lifting `D = [X, P]`. -/
theorem kato_generator_unique {α : Type} (R : AssocRing α) {P D X : α}
    (hP : IsProj R P)
    (hcomm : comm R X P = D)
    (hPP : R.mul (R.mul P X) P = R.zero)
    (hQQ : R.mul (R.mul (rsub R R.one P) X) (rsub R R.one P) = R.zero) :
    X = comm R D P := by
  have hDP : R.mul D P = R.mul X P := by
    rw [← hcomm]
    unfold comm
    rw [rsub_mul, R.mul_assoc X P P, hP, hPP, rsub_zero]
  have hPD : R.mul P D = R.neg (R.mul P X) := by
    rw [← hcomm]
    unfold comm
    rw [rmul_sub, ← R.mul_assoc P X P, hPP, ← R.mul_assoc P P X, hP, rzero_sub]
  have hdecomp : X = R.add (R.mul X P) (R.mul P X) := by
    have hexp : R.mul (R.mul (rsub R R.one P) X) (rsub R R.one P) =
        rsub R X (R.add (R.mul X P) (R.mul P X)) := by
      rw [rsub_mul, R.one_mul, rsub_mul, rmul_sub, rmul_sub, R.mul_one, R.mul_one, hPP, rsub_zero]
      unfold rsub
      rw [R.add_assoc, rneg_add]
    rw [hexp] at hQQ
    calc X = R.add (rsub R X (R.add (R.mul X P) (R.mul P X))) (R.add (R.mul X P) (R.mul P X)) :=
            (rsub_add_cancel R X _).symm
      _ = R.add R.zero (R.add (R.mul X P) (R.mul P X)) := by rw [hQQ]
      _ = R.add (R.mul X P) (R.mul P X) := R.zero_add _
  unfold comm rsub
  rw [hDP, hPD, rneg_neg]
  exact hdecomp

theorem kato_generator_skew_adjoint {α : Type} (S : StarAssocRing α) {P D : α}
    (hP : S.star P = P) (hD : S.star D = D) :
    S.star (comm S.toAssocRing D P) = S.neg (comm S.toAssocRing D P) :=
  star_comm_self_adjoint_skew S hD hP

-- Kato Reduced Resolvent Uniqueness & Adiabatic Intertwiner Equations

theorem reduced_resolvent_unique {α : Type} (R : AssocRing α) {H E P Res₁ Res₂ : α}
    (h1 : IsReducedResolvent R H E P Res₁)
    (h2 : IsReducedResolvent R H E P Res₂) :
    Res₁ = Res₂ := by
  calc Res₁ = R.mul Res₁ R.one := (R.mul_one Res₁).symm
    _ = rsub R (R.mul Res₁ R.one) R.zero := (rsub_zero R _).symm
    _ = rsub R (R.mul Res₁ R.one) (R.mul Res₁ P) := by rw [h1.res_p]
    _ = R.mul Res₁ (rsub R R.one P) := (rmul_sub R Res₁ R.one P).symm
    _ = R.mul Res₁ (R.mul (rsub R H E) Res₂) := by rw [h2.left_inv]
    _ = R.mul (R.mul Res₁ (rsub R H E)) Res₂ := (R.mul_assoc _ _ _).symm
    _ = R.mul (rsub R R.one P) Res₂ := by rw [h1.right_inv]
    _ = rsub R (R.mul R.one Res₂) (R.mul P Res₂) := rsub_mul R R.one P Res₂
    _ = rsub R Res₂ R.zero := by rw [R.one_mul, h2.p_res]
    _ = Res₂ := rsub_zero R Res₂

private theorem hr_eq {α : Type} (R : AssocRing α) {H E P Res : α}
    (h : IsReducedResolvent R H E P Res) :
    R.mul H Res = R.add (rsub R R.one P) (R.mul E Res) := by
  have hsub : rsub R (R.mul H Res) (R.mul E Res) = rsub R R.one P := by
    rw [← rsub_mul]
    exact h.left_inv
  calc R.mul H Res = R.add (rsub R (R.mul H Res) (R.mul E Res)) (R.mul E Res) :=
          (rsub_add_cancel R _ _).symm
    _ = R.add (rsub R R.one P) (R.mul E Res) := by rw [hsub]

private theorem rh_eq {α : Type} (R : AssocRing α) {H E P Res : α}
    (h : IsReducedResolvent R H E P Res) :
    R.mul Res H = R.add (rsub R R.one P) (R.mul Res E) := by
  have hsub : rsub R (R.mul Res H) (R.mul Res E) = rsub R R.one P := by
    rw [← rmul_sub]
    exact h.right_inv
  calc R.mul Res H = R.add (rsub R (R.mul Res H) (R.mul Res E)) (R.mul Res E) :=
          (rsub_add_cancel R _ _).symm
    _ = R.add (rsub R R.one P) (R.mul Res E) := by rw [hsub]

/-- Half adiabatic intertwiner: `[H, R D P] = (1 - P) D P`. -/
theorem kato_adiabatic_intertwiner_left {α : Type} (R : AssocRing α) {H E P Res : α} (D : α)
    (h : IsReducedResolvent R H E P Res) :
    comm R H (R.mul (R.mul Res D) P) = R.mul (R.mul (rsub R R.one P) D) P := by
  unfold comm
  have h1 : R.mul H (R.mul (R.mul Res D) P) =
      R.add (R.mul (R.mul (rsub R R.one P) D) P) (R.mul E (R.mul (R.mul Res D) P)) := by
    rw [← R.mul_assoc H (R.mul Res D) P, ← R.mul_assoc H Res D, hr_eq R h,
        R.right_distrib, R.right_distrib, R.mul_assoc E Res D, R.mul_assoc E (R.mul Res D) P]
  have h2 : R.mul (R.mul (R.mul Res D) P) H = R.mul E (R.mul (R.mul Res D) P) := by
    rw [R.mul_assoc (R.mul Res D) P H, h.ph_eq, ← R.mul_assoc (R.mul Res D) E P,
        ← h.central_E (R.mul Res D), R.mul_assoc E (R.mul Res D) P]
  rw [h1, h2]
  exact radd_sub_cancel R _ _

/-- Symmetric half adiabatic intertwiner: `[H, P D R] = -(P D (1 - P))`. -/
theorem kato_adiabatic_intertwiner_right {α : Type} (R : AssocRing α) {H E P Res : α} (D : α)
    (h : IsReducedResolvent R H E P Res) :
    comm R H (R.mul (R.mul P D) Res) = R.neg (R.mul (R.mul P D) (rsub R R.one P)) := by
  unfold comm
  have h1 : R.mul H (R.mul (R.mul P D) Res) = R.mul E (R.mul (R.mul P D) Res) := by
    rw [← R.mul_assoc H (R.mul P D) Res, ← R.mul_assoc H P D, h.hp_eq,
        R.mul_assoc E P D, R.mul_assoc E (R.mul P D) Res]
  have h2 : R.mul (R.mul (R.mul P D) Res) H =
      R.add (R.mul (R.mul P D) (rsub R R.one P)) (R.mul E (R.mul (R.mul P D) Res)) := by
    rw [R.mul_assoc (R.mul P D) Res H, rh_eq R h, R.left_distrib,
        ← R.mul_assoc (R.mul P D) Res E, ← h.central_E (R.mul (R.mul P D) Res)]
  rw [h1, h2]
  change R.add (R.mul E (R.mul (R.mul P D) Res))
    (R.neg (R.add (R.mul (R.mul P D) (rsub R R.one P)) (R.mul E (R.mul (R.mul P D) Res)))) = _
  rw [rneg_add, R.add_comm (R.neg (R.mul (R.mul P D) (rsub R R.one P))),
      ← R.add_assoc, R.add_neg_cancel, R.zero_add]

/-- Exact algebraic Kato adiabatic equation: `[H, R D P - P D R] = D` for any tangent `D`. -/
theorem kato_adiabatic_sylvester {α : Type} (R : AssocRing α) {H E P Res D : α}
    (h : IsReducedResolvent R H E P Res) (hD : IsTangent R P D) :
    comm R H (rsub R (R.mul (R.mul Res D) P) (R.mul (R.mul P D) Res)) = D := by
  unfold rsub
  rw [comm_add_right, comm_neg_right, kato_adiabatic_intertwiner_left R D h,
      kato_adiabatic_intertwiner_right R D h, rneg_neg]
  exact (tangent_offdiag_decomp R h.proj hD).symm

/-- Exact Kato generator commutator equation: `[H, R D P + P D R] = [D, P]`. -/
theorem kato_adiabatic_generator_eq {α : Type} (R : AssocRing α) {H E P Res D : α}
    (h : IsReducedResolvent R H E P Res) (hD : IsTangent R P D) :
    comm R H (R.add (R.mul (R.mul Res D) P) (R.mul (R.mul P D) Res)) = comm R D P := by
  rw [comm_add_right, kato_adiabatic_intertwiner_left R D h,
      kato_adiabatic_intertwiner_right R D h]
  have hPD : R.mul (R.mul P D) P = R.zero := tangent_diag_zero R h.proj hD
  have h1 : R.mul (R.mul (rsub R R.one P) D) P = R.mul D P := by
    rw [rsub_mul, R.one_mul, rsub_mul, hPD, rsub_zero]
  have h2 : R.mul (R.mul P D) (rsub R R.one P) = R.mul P D := by
    rw [rmul_sub, R.mul_one, hPD, rsub_zero]
  rw [h1, h2]
  rfl

-- Arbitrary-dimension exact rational matrix algebra Mat n := Fin n → Fin n → RatQ

abbrev Mat (n : Nat) : Type := Fin n → Fin n → RatQ

def matZero (n : Nat) : Mat n := fun _ _ => 0

def matOne (n : Nat) : Mat n := fun i j => if i = j then 1 else 0

def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j

def matNeg {n : Nat} (A : Mat n) : Mat n := fun i j => -A i j

def matSub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => RatQ.finSum (fun k : Fin n => A i k * B k j)

def matTranspose {n : Nat} (A : Mat n) : Mat n := fun i j => A j i

def matTrace {n : Nat} (A : Mat n) : RatQ := RatQ.finSum (fun i : Fin n => A i i)

def matComm {n : Nat} (A B : Mat n) : Mat n := matSub (matMul A B) (matMul B A)

def matScalar (n : Nat) (c : RatQ) : Mat n := fun i j => if i = j then c else 0

theorem matAdd_assoc {n : Nat} (A B C : Mat n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j
  exact RatQ.add_assoc (A i j) (B i j) (C i j)

theorem matAdd_comm {n : Nat} (A B : Mat n) : matAdd A B = matAdd B A := by
  funext i j
  exact RatQ.add_comm (A i j) (B i j)

theorem matZero_add {n : Nat} (A : Mat n) : matAdd (matZero n) A = A := by
  funext i j
  exact RatQ.zero_add (A i j)

theorem matAdd_neg_cancel {n : Nat} (A : Mat n) : matAdd A (matNeg A) = matZero n := by
  funext i j
  exact RatQ.add_neg_cancel (A i j)

theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : RatQ.finSum (fun k : Fin n => RatQ.finSum (fun l : Fin n => A i l * B l k) * C k j) =
      RatQ.finSum (fun k : Fin n => RatQ.finSum (fun l : Fin n => (A i l * B l k) * C k j)) := by
    apply RatQ.finSum_congr
    intro k
    exact (RatQ.finSum_mul_right (fun l => A i l * B l k) (C k j)).symm
  have h2 : RatQ.finSum (fun l : Fin n => A i l * RatQ.finSum (fun k : Fin n => B l k * C k j)) =
      RatQ.finSum (fun l : Fin n => RatQ.finSum (fun k : Fin n => A i l * (B l k * C k j))) := by
    apply RatQ.finSum_congr
    intro l
    exact (RatQ.finSum_mul_left (A i l) (fun k => B l k * C k j)).symm
  rw [h1, h2, RatQ.finSum_swap]
  apply RatQ.finSum_congr
  intro l
  apply RatQ.finSum_congr
  intro k
  exact RatQ.mul_assoc (A i l) (B l k) (C k j)

theorem matOne_mul {n : Nat} (A : Mat n) : matMul (matOne n) A = A := by
  funext i j
  unfold matMul matOne
  have h : RatQ.finSum (fun k : Fin n => (if i = k then (1 : RatQ) else 0) * A k j) =
      RatQ.finSum (fun k : Fin n => if k = i then A i j else 0) := by
    apply RatQ.finSum_congr
    intro k
    by_cases hki : k = i
    · subst hki
      simp [RatQ.one_mul]
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik, RatQ.zero_mul]
  rw [h]
  exact RatQ.finSum_single i (A i j)

theorem matMul_one {n : Nat} (A : Mat n) : matMul A (matOne n) = A := by
  funext i j
  unfold matMul matOne
  have h : RatQ.finSum (fun k : Fin n => A i k * (if k = j then (1 : RatQ) else 0)) =
      RatQ.finSum (fun k : Fin n => if k = j then A i j else 0) := by
    apply RatQ.finSum_congr
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp [RatQ.mul_one]
    · simp [hkj, RatQ.mul_zero]
  rw [h]
  exact RatQ.finSum_single j (A i j)

theorem matMul_add {n : Nat} (A B C : Mat n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  rw [← RatQ.finSum_add]
  apply RatQ.finSum_congr
  intro k
  exact RatQ.mul_add (A i k) (B k j) (C k j)

theorem matAdd_mul {n : Nat} (A B C : Mat n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  rw [← RatQ.finSum_add]
  apply RatQ.finSum_congr
  intro k
  exact RatQ.add_mul (A i k) (B i k) (C k j)

theorem matTranspose_invol {n : Nat} (A : Mat n) : matTranspose (matTranspose A) = A := rfl

theorem matTranspose_add {n : Nat} (A B : Mat n) :
    matTranspose (matAdd A B) = matAdd (matTranspose A) (matTranspose B) := rfl

theorem matTranspose_neg {n : Nat} (A : Mat n) :
    matTranspose (matNeg A) = matNeg (matTranspose A) := rfl

theorem matTranspose_mul {n : Nat} (A B : Mat n) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  unfold matTranspose matMul
  apply RatQ.finSum_congr
  intro k
  exact RatQ.mul_comm (A j k) (B k i)

theorem matTranspose_one (n : Nat) : matTranspose (matOne n) = matOne n := by
  funext i j
  unfold matTranspose matOne
  by_cases h : i = j
  · subst h; simp
  · have h2 : j ≠ i := fun hc => h hc.symm
    simp [h, h2]

/-- Arbitrary-dimension `n × n` rational matrices form a `StarAssocRing`. -/
def matStarAssocRing (n : Nat) : StarAssocRing (Mat n) where
  zero := matZero n
  one := matOne n
  add := matAdd
  neg := matNeg
  mul := matMul
  add_assoc := matAdd_assoc
  add_comm := matAdd_comm
  zero_add := matZero_add
  add_neg_cancel := matAdd_neg_cancel
  mul_assoc := matMul_assoc
  one_mul := matOne_mul
  mul_one := matMul_one
  left_distrib := matMul_add
  right_distrib := matAdd_mul
  star := matTranspose
  star_invol := matTranspose_invol
  star_add := matTranspose_add
  star_neg := matTranspose_neg
  star_mul := matTranspose_mul
  star_one := matTranspose_one n

/-- Exact arbitrary-dimension matrix Jacobi identity (all `n : Nat`). -/
theorem mat_jacobi_identity {n : Nat} (A B C : Mat n) :
    matAdd (matAdd (matComm A (matComm B C)) (matComm B (matComm C A))) (matComm C (matComm A B)) =
      matZero n :=
  jacobi_identity (matStarAssocRing n).toAssocRing A B C

/-- Exact arbitrary-dimension matrix Kato generator identity `[[D, P], P] = D`. -/
theorem mat_kato_generator_comm {n : Nat} {P D : Mat n}
    (hP : matMul P P = P) (hD : D = matAdd (matMul P D) (matMul D P)) :
    matComm (matComm D P) P = D :=
  kato_generator_comm (matStarAssocRing n).toAssocRing hP hD

-- Finite-matrix trace cyclic & orthogonal invariance

theorem matTrace_add {n : Nat} (A B : Mat n) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  RatQ.finSum_add (fun i => A i i) (fun i => B i i)

theorem matTrace_sub {n : Nat} (A B : Mat n) :
    matTrace (matSub A B) = matTrace A - matTrace B :=
  RatQ.finSum_sub (fun i => A i i) (fun i => B i i)

theorem matTrace_mul_comm {n : Nat} (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [RatQ.finSum_swap]
  apply RatQ.finSum_congr
  intro k
  apply RatQ.finSum_congr
  intro i
  exact RatQ.mul_comm (A i k) (B k i)

theorem matTrace_comm_zero {n : Nat} (A B : Mat n) : matTrace (matComm A B) = 0 := by
  unfold matComm
  rw [matTrace_sub, matTrace_mul_comm A B, RatQ.sub_self]

theorem matTrace_orth_invariance {n : Nat} {Q A : Mat n}
    (hQ : matMul Q (matTranspose Q) = matOne n) :
    matTrace (matMul (matTranspose Q) (matMul A Q)) = matTrace A := by
  rw [matTrace_mul_comm (matTranspose Q) (matMul A Q), matMul_assoc, hQ, matMul_one]

theorem matScalar_central {n : Nat} (c : RatQ) :
    IsCentral (matStarAssocRing n).toAssocRing (matScalar n c) := by
  intro X
  funext i j
  show RatQ.finSum (fun k => (if i = k then c else 0) * X k j) =
       RatQ.finSum (fun k => X i k * (if k = j then c else 0))
  have hl : RatQ.finSum (fun k : Fin n => (if i = k then c else 0) * X k j) = c * X i j := by
    have hcongr : RatQ.finSum (fun k : Fin n => (if i = k then c else 0) * X k j) =
        RatQ.finSum (fun k : Fin n => if k = i then c * X i j else 0) := by
      apply RatQ.finSum_congr
      intro k
      by_cases hki : k = i
      · subst hki; simp
      · have hik : i ≠ k := fun h => hki h.symm
        simp [hki, hik, RatQ.zero_mul]
    rw [hcongr]
    exact RatQ.finSum_single i (c * X i j)
  have hr : RatQ.finSum (fun k : Fin n => X i k * (if k = j then c else 0)) = X i j * c := by
    have hcongr : RatQ.finSum (fun k : Fin n => X i k * (if k = j then c else 0)) =
        RatQ.finSum (fun k : Fin n => if k = j then X i j * c else 0) := by
      apply RatQ.finSum_congr
      intro k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, RatQ.mul_zero]
    rw [hcongr]
    exact RatQ.finSum_single j (X i j * c)
  rw [hl, hr, RatQ.mul_comm]

-- Explicit `n = 1` degeneracy proof vs. non-degenerate `n = 2` and `n = 3` witnesses

/-- Proof of why `n = 1` degenerates: every `1 × 1` rational projection is `0` or `1`,
forcing every tangent vector `D` to vanish identically. -/
theorem proj_n1_trivial (P : Mat 1) (hP : matMul P P = P) :
    (P = matZero 1 ∨ P = matOne 1) ∧
    (∀ D : Mat 1, IsTangent (matStarAssocRing 1).toAssocRing P D → D = matZero 1) := by
  have h00 : P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ *
      P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
      P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := congrFun (congrFun hP ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
    simpa [matMul, RatQ.finSum, RatQ.zero_add] using h
  have hfact : P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ *
      (P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ - 1) = 0 := by
    rw [RatQ.mul_sub, RatQ.mul_one, h00, RatQ.sub_self]
  have hcases : P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = 0 ∨
      P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = 1 := by
    rcases RatQ.mul_eq_zero.mp hfact with h0 | h1
    · exact Or.inl h0
    · right
      calc P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
          = (P ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ - 1) + 1 := (RatQ.sub_add_cancel _ 1).symm
        _ = 0 + 1 := by rw [h1]
        _ = 1 := RatQ.zero_add 1
  have hfin1 : ∀ i : Fin 1, i = ⟨0, Nat.zero_lt_one⟩ := fun i => Fin.ext (by omega)
  have hP01 : P = matZero 1 ∨ P = matOne 1 := by
    rcases hcases with h0 | h1
    · left; funext i j; rw [hfin1 i, hfin1 j]; exact h0
    · right; funext i j; rw [hfin1 i, hfin1 j]; exact h1
  refine ⟨hP01, ?_⟩
  intro D hD
  have hdiag := tangent_diag_zero (matStarAssocRing 1).toAssocRing hP hD
  rcases hP01 with rfl | rfl
  · rw [hD]
    funext i j
    simp [matStarAssocRing, matAdd, matMul, matZero, RatQ.finSum, RatQ.zero_add,
          RatQ.zero_mul, RatQ.mul_zero]
  · calc D = matMul (matOne 1) D := (matOne_mul D).symm
      _ = matMul (matMul (matOne 1) D) (matOne 1) := (matMul_one _).symm
      _ = matZero 1 := hdiag

-- Concrete non-vacuous `n = 2` Kato adiabatic system witness

def proj2 : Mat 2 := fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

def tangent2 : Mat 2 := fun i j => if i.val ≠ j.val then 1 else 0

def ham2 (g : RatQ) : Mat 2 := fun i j => if i.val = 1 ∧ j.val = 1 then g else 0

def res2 (g : RatQ) : Mat 2 := fun i j => if i.val = 1 ∧ j.val = 1 then RatQ.inv g else 0

private theorem mat2_ext {A B : Mat 2}
    (h00 : A ⟨0, by decide⟩ ⟨0, by decide⟩ = B ⟨0, by decide⟩ ⟨0, by decide⟩)
    (h01 : A ⟨0, by decide⟩ ⟨1, by decide⟩ = B ⟨0, by decide⟩ ⟨1, by decide⟩)
    (h10 : A ⟨1, by decide⟩ ⟨0, by decide⟩ = B ⟨1, by decide⟩ ⟨0, by decide⟩)
    (h11 : A ⟨1, by decide⟩ ⟨1, by decide⟩ = B ⟨1, by decide⟩ ⟨1, by decide⟩) : A = B := by
  funext i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 := by omega
  have hj : jv = 0 ∨ jv = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem witness_n2_kato_nondegenerate (g : RatQ) (hg : g ≠ 0) :
    IsProj (matStarAssocRing 2).toAssocRing proj2 ∧
    proj2 ≠ matZero 2 ∧
    proj2 ≠ matOne 2 ∧
    IsTangent (matStarAssocRing 2).toAssocRing proj2 tangent2 ∧
    tangent2 ≠ matZero 2 ∧
    matComm tangent2 proj2 ≠ matZero 2 ∧
    IsReducedResolvent (matStarAssocRing 2).toAssocRing (ham2 g) (matScalar 2 0) proj2 (res2 g) := by
  have hP : IsProj (matStarAssocRing 2).toAssocRing proj2 := by
    apply mat2_ext <;>
      simp [matStarAssocRing, matMul, proj2, RatQ.finSum,
            RatQ.zero_add, RatQ.add_zero, RatQ.one_mul, RatQ.zero_mul]
  have hP0 : proj2 ≠ matZero 2 := by
    intro h
    have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
    exact RatQ.one_ne_zero (by simpa [proj2, matZero] using h00)
  have hP1 : proj2 ≠ matOne 2 := by
    intro h
    have h11 := congrFun (congrFun h ⟨1, by decide⟩) ⟨1, by decide⟩
    have h01 : (0 : RatQ) = 1 := by simpa [proj2, matOne] using h11
    exact RatQ.one_ne_zero h01.symm
  have hT : IsTangent (matStarAssocRing 2).toAssocRing proj2 tangent2 := by
    apply mat2_ext <;>
      simp [matStarAssocRing, matAdd, matMul, proj2, tangent2, RatQ.finSum,
            RatQ.zero_add, RatQ.add_zero, RatQ.one_mul, RatQ.zero_mul]
  have hT0 : tangent2 ≠ matZero 2 := by
    intro h
    have h01 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
    exact RatQ.one_ne_zero (by simpa [tangent2, matZero] using h01)
  have hC0 : matComm tangent2 proj2 ≠ matZero 2 := by
    intro h
    have h10 := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
    have hval : matComm tangent2 proj2 ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := by
      simp [matComm, matSub, matMul, tangent2, proj2, RatQ.finSum,
            RatQ.zero_add, RatQ.add_zero, RatQ.one_mul, RatQ.zero_mul, RatQ.sub_zero]
    rw [hval] at h10
    exact RatQ.one_ne_zero (by simpa [matZero] using h10)
  have hRes : IsReducedResolvent (matStarAssocRing 2).toAssocRing
      (ham2 g) (matScalar 2 0) proj2 (res2 g) := by
    refine ⟨hP, matScalar_central 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply mat2_ext <;>
        simp [matStarAssocRing, matMul, ham2, matScalar, proj2, RatQ.finSum,
              RatQ.add_zero, RatQ.zero_mul, RatQ.mul_zero]
    · apply mat2_ext <;>
        simp [matStarAssocRing, matMul, ham2, matScalar, proj2, RatQ.finSum,
              RatQ.add_zero, RatQ.zero_mul, RatQ.mul_zero]
    · apply mat2_ext
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.zero_add, RatQ.zero_mul,
              RatQ.neg_zero, RatQ.add_neg_cancel]
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.zero_add, RatQ.zero_mul, RatQ.mul_zero,
              RatQ.neg_zero]
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.add_zero, RatQ.mul_zero,
              RatQ.neg_zero]
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.zero_add, RatQ.add_zero, RatQ.zero_mul,
              RatQ.neg_zero, RatQ.mul_inv_cancel hg]
    · apply mat2_ext
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.zero_add, RatQ.zero_mul,
              RatQ.neg_zero, RatQ.add_neg_cancel]
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.zero_add, RatQ.zero_mul, RatQ.mul_zero,
              RatQ.neg_zero]
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.add_zero, RatQ.mul_zero,
              RatQ.neg_zero]
      · simp [matStarAssocRing, rsub, matAdd, matNeg, matMul, ham2, matScalar, res2, matOne, proj2,
              RatQ.finSum, RatQ.zero_add, RatQ.add_zero, RatQ.zero_mul,
              RatQ.neg_zero, RatQ.inv_mul_cancel hg]
    · apply mat2_ext <;>
        simp [matStarAssocRing, matMul, res2, proj2, matZero, RatQ.finSum,
              RatQ.add_zero, RatQ.zero_mul, RatQ.mul_zero]
    · apply mat2_ext <;>
        simp [matStarAssocRing, matMul, res2, proj2, matZero, RatQ.finSum,
              RatQ.add_zero, RatQ.zero_mul, RatQ.mul_zero]
  exact ⟨hP, hP0, hP1, hT, hT0, hC0, hRes⟩

-- Concrete non-vacuous `n = 3` non-commuting matrix Lie witness

def matUnit3 (r c : Nat) : Mat 3 := fun i j => if i.val = r ∧ j.val = c then 1 else 0

theorem witness_n3_lie_noncommuting :
    matComm (matUnit3 0 1) (matUnit3 1 2) ≠ matZero 3 ∧
    matAdd (matAdd (matComm (matUnit3 0 1) (matComm (matUnit3 1 2) (matUnit3 2 0)))
      (matComm (matUnit3 1 2) (matComm (matUnit3 2 0) (matUnit3 0 1))))
      (matComm (matUnit3 2 0) (matComm (matUnit3 0 1) (matUnit3 1 2))) = matZero 3 := by
  refine ⟨?_, mat_jacobi_identity (matUnit3 0 1) (matUnit3 1 2) (matUnit3 2 0)⟩
  intro h
  have h02 := congrFun (congrFun h ⟨0, by decide⟩) ⟨2, by decide⟩
  have hval : matComm (matUnit3 0 1) (matUnit3 1 2) ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := by
    simp [matComm, matSub, matMul, matUnit3, RatQ.finSum,
          RatQ.zero_add, RatQ.add_zero, RatQ.one_mul, RatQ.zero_mul, RatQ.sub_zero]
  rw [hval] at h02
  exact RatQ.one_ne_zero (by simpa [matZero] using h02)

end TangentAlgebra
end PhysicsPack
