-- SPDX-License-Identifier: Apache-2.0
import TraceOneGram.Polynomial

/-! The four-variable product margin and the discriminants of a centered
quartic. All identities are homogeneous over the integers. -/

namespace TraceOneGram
open Arith

theorem tusi4d_weighted_sos_identity (a b c d : Int) :
    let S := a+b+c+d
    let P := a+b
    let Q := c+d
    S^4 - 256*a*b*c*d = (P-Q)^2*(S^2+4*P*Q) + 16*(a-b)^2*Q^2 + 64*a*b*(c-d)^2 := by
  dsimp only
  poly [a, b, c, d]

theorem tusi4d_weights_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let S := a+b+c+d
    let P := a+b
    let Q := c+d
    0 ≤ (P-Q)^2*(S^2+4*P*Q) ∧ 0 ≤ 16*(a-b)^2*Q^2 ∧ 0 ≤ 64*a*b*(c-d)^2 := by
  exact ⟨imul_nonneg_af (nnSquare _) (nnAdd (nnSquare _)
      (imul_nonneg_af (imul_nonneg_af (by decide) (nnAdd ha hb)) (nnAdd hc hd))),
    imul_nonneg_af (imul_nonneg_af (by decide) (nnSquare _)) (nnSquare _),
    imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (by decide) ha) hb) (nnSquare _)⟩

theorem tusi4d_simplex_nonneg (a b c d : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256*a*b*c*d ≤ (a+b+c+d)^4 := by
  obtain ⟨u,v,w⟩ := tusi4d_weights_nonneg ha hb hc hd
  apply leOfSub
  rw [tusi4d_weighted_sos_identity]
  exact nnAdd (nnAdd u v) w

theorem tusi4d_simplex_eq_iff (a b c d : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a+b+c+d)^4 = 256*a*b*c*d ↔ a = b ∧ b = c ∧ c = d := by
  constructor
  · intro he
    obtain ⟨u,v,w⟩ := tusi4d_weights_nonneg ha hb hc hd
    have h := tusi4d_weighted_sos_identity a b c d
    dsimp only at h
    rw [he, isub_eq, iadd_neg_right] at h
    obtain ⟨huv,hw⟩ := zeroParts (nnAdd u v) w h.symm
    obtain ⟨hu,hv⟩ := zeroParts u v huv
    have hp := nnAdd ha hb
    have hq := nnAdd hc hd
    have balance : a+b = c+d := by
      rcases mulZero hu with e | e
      · exact subZero (squareZero _ e)
      · have hs := squareZero _ (zeroParts (nnSquare _)
          (imul_nonneg_af (imul_nonneg_af (by decide) hp) hq) e).1
        rw [iadd_assoc (a+b)] at hs
        obtain ⟨p,q⟩ := zeroParts hp hq hs
        exact p.trans q.symm
    by_cases hq0 : c+d = 0
    · obtain ⟨ea,eb⟩ := zeroParts ha hb (balance.trans hq0)
      obtain ⟨ec,ed⟩ := zeroParts hc hd hq0
      exact ⟨ea.trans eb.symm, eb.trans ec.symm, ec.trans ed.symm⟩
    · have ab : a = b := by
        rcases mulZero hv with e | e
        · exact subZero (squareZero _ (strip (by decide) e))
        · exact False.elim (hq0 (squareZero _ e))
      have bn : b ≠ 0 := by
        intro e
        apply hq0
        rw [← balance, ab, e]; rfl
      have cd : c = d := by
        rw [ab, imul_assoc 64, imul_comm 64] at hw
        have nz : b*b*64 ≠ 0 := fun e =>
          (mulZero e).elim (fun f => (mulZero f).elim bn bn) (by decide)
        exact subZero (squareZero _ (strip nz hw))
      rw [ab, ← cd, ← itwo_mul, ← itwo_mul] at balance
      exact ⟨ab, cancel (k := 2) (by decide) balance, cd⟩
  · rintro ⟨rfl,rfl,rfl⟩
    poly [a]

/-! Centered elementary invariants. The coordinate scale is four. -/

def e₂ (a b c d : Int) := a*b + a*c + a*d + b*c + b*d + c*d
def e₃ (a b c d : Int) := a*b*c + a*b*d + a*c*d + b*c*d
def e₄ (a b c d : Int) := a*b*c*d

def centered (f : Int → Int → Int → Int → Int) (a b c d : Int) : Int :=
  let S := a+b+c+d
  f (4*a-S) (4*b-S) (4*c-S) (4*d-S)

def Q2 (a b c d : Int) := -centered e₂ a b c d
def D3 := centered e₃
def H4 := centered e₄

theorem centered_elementary_translation_int (a b c d : Int) :
    let S := a+b+c+d
    (4*a-S)+(4*b-S)+(4*c-S)+(4*d-S) = 0 ∧
    16*e₂ a b c d = 6*S^2 - Q2 a b c d ∧
    64*e₃ a b c d = 4*S^3 - 2*S*Q2 a b c d + D3 a b c d ∧
    256*e₄ a b c d = S^4 - S^2*Q2 a b c d + S*D3 a b c d + H4 a b c d := by
  dsimp only [Q2, D3, H4, centered, e₂, e₃, e₄]
  refine ⟨?_,?_,?_,?_⟩ <;> poly [a, b, c, d]

/-- Discriminant of X^4 - q X^2 - u X + h, as a cubic in h. -/
def quarticDisc (q u h : Int) :=
  (4*q^3*u^2 - 27*u^4) + (16*q^4 - 144*q*u^2)*h - 128*q^2*h^2 + 256*h^3

set_option maxHeartbeats 8000000 in
theorem quartic_disc_eq_vandermonde_sq (a b c d : Int) (hz : a+b+c+d = 0) :
    quarticDisc (-e₂ a b c d) (e₃ a b c d) (e₄ a b c d) =
      ((a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d))^2 := by
  have hd : d = -(a+b+c) := by
    apply subZero
    rw [isub_eq, ineg_neg, iadd_comm, hz]
  rw [hd]
  unfold quarticDisc e₂ e₃ e₄
  poly [a, b, c]

theorem centered_quartic_disc (a b c d : Int) :
    let S := a+b+c+d
    let x := 4*a-S
    let y := 4*b-S
    let z := 4*c-S
    let w := 4*d-S
    quarticDisc (Q2 a b c d) (D3 a b c d) (H4 a b c d) =
      ((x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w))^2 :=
  quartic_disc_eq_vandermonde_sq _ _ _ _ (centered_elementary_translation_int a b c d).1

/-- Cubic discriminant, with the constant coefficient first. -/
def cubicDisc (a b c d : Int) :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

/-- As a cubic in the height, the quartic discriminant has two
collision factors with different multiplicities. -/
theorem stratum_discriminant_cubics (q u : Int) :
    cubicDisc (4*q^3*u^2 - 27*u^4) (16*q^4 - 144*q*u^2) (-128*q^2) 256 =
      65536*u^2*(8*q^3 - 27*u^2)^3 := by
  unfold cubicDisc
  poly [q, u]

/-- Both collision loci in unscaled centered coordinates. The triple
has three entries equal to the negative of the parameter. -/
theorem stratum_centered_moments (t : Int) :
    -e₂ t t (-t) (-t) = 2*t^2 ∧ e₃ t t (-t) (-t) = 0 ∧
    e₄ t t (-t) (-t) = t^4 ∧
    -e₂ (-t) (-t) (-t) (3*t) = 6*t^2 ∧ e₃ (-t) (-t) (-t) (3*t) = 8*t^3 ∧
    e₄ (-t) (-t) (-t) (3*t) = -3*t^4 := by
  unfold e₂ e₃ e₄
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> poly [t]

/-- Weighted squares for the two axial margins. The pair weight
(m+t)(m-t) is nonnegative on the physical interval. -/
theorem stratum_axial_squares (m t : Int) :
    m^4 - (m+t)*(m+t)*(m-t)*(m-t) = (t*m)^2 + t^2*(m+t)*(m-t) ∧
    3*(m^4 - (m-t)*(m-t)*(m-t)*(m+3*t)) = t^2*((3*t-4*m)^2 + 2*m^2) := by
  constructor <;> poly [m, t]

theorem stratum_2plus2_identity (m t : Int) :
    let a := m+t
    let c := m-t
    let q := Q2 a a c c
    let u := D3 a a c c
    let h := H4 a a c c
    a+a+c+c = 4*m ∧ m^4 - a*a*c*c = t^2*(2*m^2-t^2) ∧
    q = 32*t^2 ∧ u = 0 ∧ h = 256*t^4 ∧ 4*h = q^2 ∧ quarticDisc q u h = 0 := by
  dsimp only
  have eq : Q2 (m+t) (m+t) (m-t) (m-t) = 32*t^2 := by
    dsimp only [Q2, centered, e₂]; poly [m, t]
  have eu : D3 (m+t) (m+t) (m-t) (m-t) = 0 := by
    dsimp only [D3, centered, e₃]; poly [m, t]
  have eh : H4 (m+t) (m+t) (m-t) (m-t) = 256*t^4 := by
    dsimp only [H4, centered, e₄]; poly [m, t]
  rw [eq, eu, eh]
  unfold quarticDisc
  refine ⟨?_,?_,rfl,rfl,rfl,?_,?_⟩ <;> poly [m, t]

theorem stratum_3plus1_identity (m t : Int) :
    let a := m+t
    let d := m-3*t
    let q := Q2 a a a d
    let u := D3 a a a d
    let h := H4 a a a d
    a+a+a+d = 4*m ∧ m^4 - a*a*a*d = t^2*(6*m^2+8*m*t+3*t^2) ∧
    q = 96*t^2 ∧ u = -512*t^3 ∧ h = -768*t^4 ∧
    27*u^2 = 8*q^3 ∧ 12*h = -(q^2) ∧ quarticDisc q u h = 0 := by
  dsimp only
  have eq : Q2 (m+t) (m+t) (m+t) (m-3*t) = 96*t^2 := by
    dsimp only [Q2, centered, e₂]; poly [m, t]
  have eu : D3 (m+t) (m+t) (m+t) (m-3*t) = -512*t^3 := by
    dsimp only [D3, centered, e₃]; poly [m, t]
  have eh : H4 (m+t) (m+t) (m+t) (m-3*t) = -768*t^4 := by
    dsimp only [H4, centered, e₄]; poly [m, t]
  rw [eq, eu, eh]
  unfold quarticDisc
  refine ⟨?_,?_,rfl,rfl,rfl,?_,?_,?_⟩ <;> poly [m, t]

theorem stratum_3plus1_reversed (m t : Int) :
    let a := m-t
    let d := m+3*t
    let q := Q2 a a a d
    let u := D3 a a a d
    let h := H4 a a a d
    a+a+a+d = 4*m ∧ m^4 - a*a*a*d = t^2*(6*m^2-8*m*t+3*t^2) ∧
    q = 96*t^2 ∧ u = 512*t^3 ∧ h = -768*t^4 ∧
    27*u^2 = 8*q^3 ∧ 12*h = -(q^2) ∧ quarticDisc q u h = 0 := by
  have h := stratum_3plus1_identity m (-t)
  dsimp only at h
  rw [show m + -t = m-t from rfl, show m-3*(-t) = m+3*t by poly [m, t],
    show (-t)^2 = t^2 by poly [m, t], show (-t)^4 = t^4 by poly [m, t],
    show -512*(-t)^3 = 512*t^3 by poly [m, t],
    show 6*m^2+8*m*(-t) = 6*m^2-8*m*t by poly [m, t]] at h
  exact h

/-- Independent parameters allow the two strata to approach the apex
at different rates. The mean is fixed by the common trace. -/
theorem stratum_collision_iff_apex (m s t : Int) :
    let a := m+s
    let c := m-s
    let b := m+t
    let d := m-3*t
    (Q2 a a c c = Q2 b b b d ∧ D3 a a c c = D3 b b b d ∧ H4 a a c c = H4 b b b d)
      ↔ s = 0 ∧ t = 0 := by
  dsimp only
  obtain ⟨_,_,qs,us,hs,_⟩ := stratum_2plus2_identity m s
  obtain ⟨_,_,qt,ut,ht,_⟩ := stratum_3plus1_identity m t
  rw [qs, us, hs, qt, ut, ht]
  constructor
  · rintro ⟨eq, eu, _⟩
    have z := strip (k := -512) (by decide) eu.symm
    rw [cube] at z
    have et := (mulZero z).elim (squareZero t) id
    rw [et] at eq
    exact ⟨squareZero s (strip (k := 32) (by decide) eq), et⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

end TraceOneGram
