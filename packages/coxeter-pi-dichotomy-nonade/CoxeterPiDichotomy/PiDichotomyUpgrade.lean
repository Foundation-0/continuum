-- SPDX-License-Identifier: MIT
/-
CoxeterPiDichotomy/PiDichotomyUpgrade.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Unconditional constructive-real (`TrigCReal.CReal`) 1-to-1 upgrade of all 59 directly-upgradable
theorems plus the 1 partially-upgraded theorem (`leech_conditional_spherical_pi_defect`, explicitly
retaining its classical 11-design and facet-rationality geometric hypotheses explicitly) from `PiDichotomy`.

Every algebraic Chebyshev/Niven predicate from `PiDichotomy` is bridged unconditionally to
`TrigCReal.IsRealPiRational θ` via `TrigCReal`'s `RingEmbed` theorems (`AlgebraicBridge`) and explicit
constructive angles (`arccosCReal`, `arccosHalfCReal`, `arccosRatClosed`, `arccosSqRat`, `piDiv`)
in `[0, piCReal]`.
-/

import TrigCReal
import PiDichotomy
import CoxeterPiDichotomy.NonADECoxeterVoronoi

namespace CoxeterPiDichotomy.PiDichotomyUpgrade

open TrigCReal
open PiDichotomy.Chebyshev
open PiDichotomy.Polytopes
open PiDichotomy.RootSystems
open PiDichotomy.Leech
open CoxeterPiDichotomy.NonADECoxeterVoronoi

/-! ### Part 0: Core `RealDichotomyClass`, `CReal` Helpers, and Universal Ring-Embedding Bridges -/

/-- Unconditional constructive-real packing-vs-covering pi-rationality dichotomy predicate.
    Both `θ_pack` and `θ_cov` are genuine `CReal` angles in `[0, piCReal]`, classified directly
    via `TrigCReal.IsRealPiRational` (zero algebraic proxy assumptions). -/
def RealDichotomyClass (θ_pack θ_cov : CReal) (cls : DichotomyClass) : Prop :=
  (0 : CReal) ≤ θ_pack ∧ θ_pack ≤ piCReal ∧
  (0 : CReal) ≤ θ_cov ∧ θ_cov ≤ piCReal ∧
  HasDichotomyClass (IsRealPiRational θ_pack) (IsRealPiRational θ_cov) cls

private theorem creal_nonneg_ofRat {r : RatQ} (hr : (0 : RatQ) ≤ r) :
    (0 : CReal) ≤ CReal.ofRat r :=
  CReal.ofRat_le_ofRat.mpr hr

private theorem creal_nonneg_add {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a + b := by
  have h := creal_add_le_add ha hb
  rwa [CReal.zero_add] at h

private theorem creal_nonneg_mul {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) ha (CReal.le_refl 0) hb
  rwa [CReal.zero_mul] at h

private theorem creal_two_eq : (2 : CReal) = 1 + 1 := by
  change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
  rw [← CReal.ofRat_add]
  exact congrArg CReal.ofRat (by decide)

private theorem creal_four_eq : (4 : CReal) = 2 * 2 := by
  change CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2
  rw [← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (by decide)

private theorem creal_two_mul (x : CReal) : 2 * x = x + x := by
  rw [creal_two_eq, CReal.add_mul, CReal.one_mul]

private theorem isRealPiRational_of_two_mul {θ : CReal} (h : IsRealPiRational (2 * θ)) :
    IsRealPiRational θ := by
  rcases h with ⟨m, k, hk, hrat⟩
  refine ⟨m, 2 * k, by omega, ?_⟩
  have h2k : CReal.ofRat (RatQ.ofNat (2 * k)) * θ =
      CReal.ofRat (RatQ.ofNat k) * (2 * θ) := by
    rw [← CReal.mul_assoc]
    apply congrArg (fun z => z * θ)
    change CReal.ofRat (RatQ.ofNat (2 * k)) = CReal.ofRat (RatQ.ofNat k) * CReal.ofRat (RatQ.ofNat 2)
    rw [← CReal.ofRat_mul, ← RatQ.ofNat_mul, Nat.mul_comm]
  rw [h2k]
  exact hrat

theorem piHalf_le_piCReal : piHalf ≤ piCReal := by
  rw [← piDiv_two_eq_piHalf]
  exact piDiv_le_pi (by decide)

theorem sqrt2CReal_ge_one : (1 : CReal) ≤ sqrt2CReal := by
  apply creal_le_of_sq_le_of_nonneg (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 1)) sqrt2CReal_nonneg
  change (1 : CReal) * 1 ≤ sqrt2CReal * sqrt2CReal
  rw [CReal.one_mul, sqrt2CReal_sq]
  exact CReal.ofRat_le_ofRat.mpr (by decide)

theorem sqrt2CReal_le_three_halves : sqrt2CReal ≤ CReal.ofRat ((3 : RatQ) / 2) := by
  apply creal_le_of_sq_le_of_nonneg sqrt2CReal_nonneg (CReal.ofRat_le_ofRat.mpr (by decide))
  rw [sqrt2CReal_sq, ← CReal.ofRat_mul]
  exact CReal.ofRat_le_ofRat.mpr (by decide)

theorem sqrt5CReal_ge_two : (2 : CReal) ≤ sqrt5CReal := by
  apply creal_le_of_sq_le_of_nonneg (CReal.ofRat_le_ofRat.mpr (by decide)) sqrt5CReal_nonneg
  rw [sqrt5CReal_sq]
  change CReal.ofRat 2 * CReal.ofRat 2 ≤ CReal.ofRat 5
  rw [← CReal.ofRat_mul]
  exact CReal.ofRat_le_ofRat.mpr (by decide)

theorem sqrt5CReal_le_nine_fourths : sqrt5CReal ≤ CReal.ofRat ((9 : RatQ) / 4) := by
  apply creal_le_of_sq_le_of_nonneg sqrt5CReal_nonneg (CReal.ofRat_le_ofRat.mpr (by decide))
  rw [sqrt5CReal_sq, ← CReal.ofRat_mul]
  exact CReal.ofRat_le_ofRat.mpr (by decide)

theorem phiCReal_ge_one : (1 : CReal) ≤ phiCReal := by
  unfold phiCReal
  have h1 : (3 : CReal) ≤ 1 + sqrt5CReal := by
    have h := creal_add_le_add (CReal.le_refl (1 : CReal)) sqrt5CReal_ge_two
    have h12 : (1 : CReal) + 2 = 3 := by
      change CReal.ofRat 1 + CReal.ofRat 2 = CReal.ofRat 3
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [h12] at h
  have h2 := creal_mul_le_mul_of_nonneg
    (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ (1 : RatQ) / 2))
    (CReal.le_refl (CReal.ofRat ((1 : RatQ) / 2)))
    (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) h1
  have h3 : (1 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) * 3 := by
    change CReal.ofRat 1 ≤ CReal.ofRat ((1 : RatQ) / 2) * CReal.ofRat 3
    rw [← CReal.ofRat_mul]
    exact CReal.ofRat_le_ofRat.mpr (by decide)
  exact CReal.le_trans h3 h2

theorem phiCReal_le_thirteen_eighths : phiCReal ≤ CReal.ofRat ((13 : RatQ) / 8) := by
  unfold phiCReal
  have h1 : 1 + sqrt5CReal ≤ CReal.ofRat ((13 : RatQ) / 4) := by
    have h := creal_add_le_add (CReal.le_refl (1 : CReal)) sqrt5CReal_le_nine_fourths
    have heq : (1 : CReal) + CReal.ofRat ((9 : RatQ) / 4) = CReal.ofRat ((13 : RatQ) / 4) := by
      change CReal.ofRat 1 + CReal.ofRat ((9 : RatQ) / 4) = CReal.ofRat ((13 : RatQ) / 4)
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at h
  have h0 : (0 : CReal) ≤ 1 + sqrt5CReal :=
    creal_nonneg_add (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 1)) sqrt5CReal_nonneg
  have h2 := creal_mul_le_mul_of_nonneg
    (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ (1 : RatQ) / 2))
    (CReal.le_refl (CReal.ofRat ((1 : RatQ) / 2))) h0 h1
  have heq : CReal.ofRat ((1 : RatQ) / 2) * CReal.ofRat ((13 : RatQ) / 4) =
      CReal.ofRat ((13 : RatQ) / 8) := by
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  rwa [heq] at h2

theorem phiCReal_nonneg : (0 : CReal) ≤ phiCReal :=
  CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1)) phiCReal_ge_one

/-! #### Embeddings of PiDichotomy's exact algebraic rings into `CReal` via TrigCReal's `RingEmbed` -/

/-- Embedding of `PiDichotomy.Chebyshev.ZPhi` into `CReal`. -/
def embedZPhiPD (x : ZPhi) : CReal := embedZPhi (x.a, x.b)

/-- Embedding of `PiDichotomy.Chebyshev.ZSqrt2` into `CReal`. -/
def embedZSqrt2PD (x : ZSqrt2) : CReal := embedZSqrt2 (x.a, x.b)

/-- Embedding of `PiDichotomy.Chebyshev.ZPhiSqrt2` into `CReal`. -/
def embedZPhiSqrt2PD (u : ZPhiSqrt2) : CReal :=
  embedZPhiSqrt2 ((u.x.a, u.x.b), (u.y.a, u.y.b))

theorem embedZPhiPD_ofInt (m : Int) :
    embedZPhiPD (ZPhi.ofInt m) = CReal.ofRat (RatQ.ofInt m) :=
  embedZPhi_ofInt m

theorem embedZPhiPD_add (x y : ZPhi) :
    embedZPhiPD (x + y) = embedZPhiPD x + embedZPhiPD y :=
  embedZPhi_add (x.a, x.b) (y.a, y.b)

theorem embedZPhiPD_sub (x y : ZPhi) :
    embedZPhiPD (x - y) = embedZPhiPD x - embedZPhiPD y :=
  embedZPhi_sub (x.a, x.b) (y.a, y.b)

theorem embedZPhiPD_mul (x y : ZPhi) :
    embedZPhiPD (x * y) = embedZPhiPD x * embedZPhiPD y :=
  embedZPhi_mul (x.a, x.b) (y.a, y.b)

theorem embedZPhiPD_injective {x y : ZPhi} (h : embedZPhiPD x = embedZPhiPD y) : x = y := by
  have hp := embedZPhi_injective h
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  injection hp with h1 h2
  change xa = ya at h1
  change xb = yb at h2
  rw [h1, h2]

theorem embedZSqrt2PD_ofInt (m : Int) :
    embedZSqrt2PD (ZSqrt2.ofInt m) = CReal.ofRat (RatQ.ofInt m) :=
  embedZSqrt2_ofInt m

theorem embedZSqrt2PD_add (x y : ZSqrt2) :
    embedZSqrt2PD (x + y) = embedZSqrt2PD x + embedZSqrt2PD y :=
  embedZSqrt2_add (x.a, x.b) (y.a, y.b)

theorem embedZSqrt2PD_sub (x y : ZSqrt2) :
    embedZSqrt2PD (x - y) = embedZSqrt2PD x - embedZSqrt2PD y :=
  embedZSqrt2_sub (x.a, x.b) (y.a, y.b)

theorem embedZSqrt2PD_mul (x y : ZSqrt2) :
    embedZSqrt2PD (x * y) = embedZSqrt2PD x * embedZSqrt2PD y :=
  embedZSqrt2_mul (x.a, x.b) (y.a, y.b)

theorem embedZSqrt2PD_injective {x y : ZSqrt2} (h : embedZSqrt2PD x = embedZSqrt2PD y) :
    x = y := by
  have hp := embedZSqrt2_injective h
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  injection hp with h1 h2
  change xa = ya at h1
  change xb = yb at h2
  rw [h1, h2]

theorem embedZPhiSqrt2PD_ofInt (m : Int) :
    embedZPhiSqrt2PD (ZPhiSqrt2.ofInt m) = CReal.ofRat (RatQ.ofInt m) :=
  embedZPhiSqrt2_ofInt m

theorem embedZPhiSqrt2PD_add (u v : ZPhiSqrt2) :
    embedZPhiSqrt2PD (u + v) = embedZPhiSqrt2PD u + embedZPhiSqrt2PD v :=
  embedZPhiSqrt2_add ((u.x.a, u.x.b), (u.y.a, u.y.b)) ((v.x.a, v.x.b), (v.y.a, v.y.b))

theorem embedZPhiSqrt2PD_sub (u v : ZPhiSqrt2) :
    embedZPhiSqrt2PD (u - v) = embedZPhiSqrt2PD u - embedZPhiSqrt2PD v :=
  embedZPhiSqrt2_sub ((u.x.a, u.x.b), (u.y.a, u.y.b)) ((v.x.a, v.x.b), (v.y.a, v.y.b))

theorem embedZPhiSqrt2PD_mul (u v : ZPhiSqrt2) :
    embedZPhiSqrt2PD (u * v) = embedZPhiSqrt2PD u * embedZPhiSqrt2PD v :=
  embedZPhiSqrt2_mul ((u.x.a, u.x.b), (u.y.a, u.y.b)) ((v.x.a, v.x.b), (v.y.a, v.y.b))

theorem embedZPhiSqrt2PD_injective {u v : ZPhiSqrt2}
    (h : embedZPhiSqrt2PD u = embedZPhiSqrt2PD v) : u = v := by
  have hp := embedZPhiSqrt2_injective h
  cases u with | mk ux uy =>
  cases v with | mk vx vy =>
  cases ux with | mk uxa uxb =>
  cases uy with | mk uya uyb =>
  cases vx with | mk vxa vxb =>
  cases vy with | mk vya vyb =>
  injection hp with hx hy
  injection hx with h1 h2
  injection hy with h3 h4
  change uxa = vxa at h1; change uxb = vxb at h2
  change uya = vya at h3; change uyb = vyb at h4
  rw [h1, h2, h3, h4]

def zPhiPDRingEmbed : RingEmbed ZPhi where
  zero := ZPhi.zero
  one := ZPhi.one
  add := ZPhi.add
  sub := ZPhi.sub
  mul := ZPhi.mul
  ofInt := ZPhi.ofInt
  toCReal := embedZPhiPD
  map_zero := embedZPhiPD_ofInt 0
  map_one := embedZPhiPD_ofInt 1
  map_add := embedZPhiPD_add
  map_sub := embedZPhiPD_sub
  map_mul := embedZPhiPD_mul
  map_ofInt := embedZPhiPD_ofInt
  injective := embedZPhiPD_injective

def zSqrt2PDRingEmbed : RingEmbed ZSqrt2 where
  zero := ZSqrt2.zero
  one := ZSqrt2.one
  add := ZSqrt2.add
  sub := ZSqrt2.sub
  mul := ZSqrt2.mul
  ofInt := ZSqrt2.ofInt
  toCReal := embedZSqrt2PD
  map_zero := embedZSqrt2PD_ofInt 0
  map_one := embedZSqrt2PD_ofInt 1
  map_add := embedZSqrt2PD_add
  map_sub := embedZSqrt2PD_sub
  map_mul := embedZSqrt2PD_mul
  map_ofInt := embedZSqrt2PD_ofInt
  injective := embedZSqrt2PD_injective

def zPhiSqrt2PDRingEmbed : RingEmbed ZPhiSqrt2 where
  zero := ZPhiSqrt2.zero
  one := ZPhiSqrt2.one
  add := ZPhiSqrt2.add
  sub := ZPhiSqrt2.sub
  mul := ZPhiSqrt2.mul
  ofInt := ZPhiSqrt2.ofInt
  toCReal := embedZPhiSqrt2PD
  map_zero := embedZPhiSqrt2PD_ofInt 0
  map_one := embedZPhiSqrt2PD_ofInt 1
  map_add := embedZPhiSqrt2PD_add
  map_sub := embedZPhiSqrt2PD_sub
  map_mul := embedZPhiSqrt2PD_mul
  map_ofInt := embedZPhiSqrt2PD_ofInt
  injective := embedZPhiSqrt2PD_injective

/-! #### Exact Bridges: `IsRealPiRational θ` implies EVERY PiDichotomy algebraic Chebyshev predicate -/

private theorem powRing_int_eq (q : Int) : ∀ n : Nat, powRing intRingEmbed q n = q ^ n
  | 0 => by simp only [powRing, intRingEmbed, Int.pow_zero]
  | n + 1 => by rw [powRing, powRing_int_eq q n, Int.pow_succ]; rfl

private theorem chebHomRing_int_eq (p q : Int) :
    ∀ n : Nat, chebHomRing intRingEmbed n p q = chebHom n p q
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomRing chebHom
    rw [chebHomRing_int_eq p q (n + 1), chebHomRing_int_eq p q n]; rfl

theorem isRealPiRational_implies_isPiRationalRat {θ : CReal} {p q : Int} (hq : q > 0)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = CReal.ofRat (RatQ.ofInt p))
    (h : IsRealPiRational θ) : IsPiRationalRat p q := by
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_chebHomRing intRingEmbed (α := p) (q := q) hcos h
  rw [chebHomRing_int_eq, powRing_int_eq] at hcheb
  exact ⟨hq, n, hn, Or.inl hcheb⟩

theorem isRealPiRational_implies_isPiRationalSqRat {θ : CReal} {p q : Int} (hq : q > 0)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = CReal.ofRat (RatQ.ofInt p))
    (h : IsRealPiRational θ) : IsPiRationalSqRat p q := by
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_sq_implies_chebHomRing intRingEmbed (α := p) (q := q) hcos h
  rw [chebHomRing_int_eq, powRing_int_eq] at hcheb
  exact ⟨hq, n, hn, hcheb⟩

private theorem powRing_zPhiPD_ofInt (q : Int) :
    ∀ n : Nat, powRing zPhiPDRingEmbed (ZPhi.ofInt q) n = ZPhi.ofInt (q ^ n)
  | 0 => by simp only [powRing, zPhiPDRingEmbed, Int.pow_zero]; rfl
  | n + 1 => by
    rw [powRing, powRing_zPhiPD_ofInt q n]
    change ZPhi.mul (ZPhi.ofInt (q ^ n)) (ZPhi.ofInt q) = ZPhi.ofInt (q ^ (n + 1))
    unfold ZPhi.mul ZPhi.ofInt
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.pow_succ]

private theorem chebHomRing_zPhiPD_eq (α : ZPhi) (q : Int) :
    ∀ n : Nat, chebHomRing zPhiPDRingEmbed n α (ZPhi.ofInt q) = ZPhi.chebZPhi n α q
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomRing ZPhi.chebZPhi
    rw [chebHomRing_zPhiPD_eq α q (n + 1), chebHomRing_zPhiPD_eq α q n]
    have hqq : ZPhi.mul (ZPhi.ofInt q) (ZPhi.ofInt q) = ZPhi.ofInt (q * q) := by
      unfold ZPhi.mul ZPhi.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
    change ZPhi.sub (ZPhi.mul α (ZPhi.chebZPhi (n + 1) α q))
      (ZPhi.mul (ZPhi.mul (ZPhi.ofInt q) (ZPhi.ofInt q)) (ZPhi.chebZPhi n α q)) = _
    rw [hqq]; rfl

theorem isRealPiRational_implies_isPiRationalZPhi {θ : CReal} {α : ZPhi} {q : Int} (hq : q > 0)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZPhiPD α)
    (h : IsRealPiRational θ) : ZPhi.IsPiRationalZPhi α q := by
  have hcos' : zPhiPDRingEmbed.toCReal (ZPhi.ofInt q) * (2 * cosCReal θ) =
      zPhiPDRingEmbed.toCReal α := by
    change embedZPhiPD (ZPhi.ofInt q) * (2 * cosCReal θ) = embedZPhiPD α
    rwa [embedZPhiPD_ofInt]
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_chebHomRing zPhiPDRingEmbed hcos' h
  rw [chebHomRing_zPhiPD_eq, powRing_zPhiPD_ofInt] at hcheb
  have hrhs : zPhiPDRingEmbed.mul (zPhiPDRingEmbed.ofInt 2) (ZPhi.ofInt (q ^ n)) =
      ZPhi.ofInt (2 * q ^ n) := by
    change ZPhi.mul (ZPhi.ofInt 2) (ZPhi.ofInt (q ^ n)) = ZPhi.ofInt (2 * q ^ n)
    unfold ZPhi.mul ZPhi.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  rw [hrhs] at hcheb
  exact ⟨hq, n, hn, Or.inl hcheb⟩

theorem isRealPiRational_implies_isPiRationalSqZPhi {θ : CReal} {α : ZPhi} {q : Int} (hq : q > 0)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZPhiPD α)
    (h : IsRealPiRational θ) : ZPhi.IsPiRationalSqZPhi α q := by
  have hcos' : zPhiPDRingEmbed.toCReal (ZPhi.ofInt q) * (4 * cosCReal θ * cosCReal θ) =
      zPhiPDRingEmbed.toCReal α := by
    change embedZPhiPD (ZPhi.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZPhiPD α
    rwa [embedZPhiPD_ofInt]
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_sq_implies_chebHomRing zPhiPDRingEmbed hcos' h
  rw [chebHomRing_zPhiPD_eq, powRing_zPhiPD_ofInt] at hcheb
  have h2q : zPhiPDRingEmbed.mul (zPhiPDRingEmbed.ofInt 2) (ZPhi.ofInt q) =
      ZPhi.ofInt (2 * q) := by
    change ZPhi.mul (ZPhi.ofInt 2) (ZPhi.ofInt q) = ZPhi.ofInt (2 * q)
    unfold ZPhi.mul ZPhi.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  have hrhs : zPhiPDRingEmbed.mul (zPhiPDRingEmbed.ofInt 2) (ZPhi.ofInt (q ^ n)) =
      ZPhi.ofInt (2 * q ^ n) := by
    change ZPhi.mul (ZPhi.ofInt 2) (ZPhi.ofInt (q ^ n)) = ZPhi.ofInt (2 * q ^ n)
    unfold ZPhi.mul ZPhi.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  rw [h2q, hrhs] at hcheb
  exact ⟨hq, n, hn, hcheb⟩

private theorem powRing_zPhiSqrt2PD_eq (w : ZPhiSqrt2) :
    ∀ n : Nat, powRing zPhiSqrt2PDRingEmbed w n = w ^ n
  | 0 => rfl
  | n + 1 => by rw [powRing, powRing_zPhiSqrt2PD_eq w n]; rfl

private theorem chebHomRing_zPhiSqrt2PD_eq (w : ZPhiSqrt2) :
    ∀ n : Nat,
      chebHomRing zPhiSqrt2PDRingEmbed n (ZPhiSqrt2.one - ZPhiSqrt2.ofInt 2 * w) w =
        ZPhiSqrt2.chebRecip n w
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomRing ZPhiSqrt2.chebRecip
    rw [chebHomRing_zPhiSqrt2PD_eq w (n + 1), chebHomRing_zPhiSqrt2PD_eq w n]; rfl

theorem isRealPiRational_implies_isPiRationalSqRecip {θ : CReal} {w : ZPhiSqrt2}
    (hcos : embedZPhiSqrt2PD w * (4 * cosCReal θ * cosCReal θ) = 1)
    (h : IsRealPiRational θ) : ZPhiSqrt2.IsPiRationalSqRecip w := by
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_recip_implies_chebHomRing zPhiSqrt2PDRingEmbed hcos h
  change chebHomRing zPhiSqrt2PDRingEmbed n (ZPhiSqrt2.one - ZPhiSqrt2.ofInt 2 * w) w =
    ZPhiSqrt2.ofInt 2 * powRing zPhiSqrt2PDRingEmbed w n at hcheb
  rw [chebHomRing_zPhiSqrt2PD_eq, powRing_zPhiSqrt2PD_eq] at hcheb
  exact ⟨n, hn, hcheb⟩

private theorem powRing_zSqrt2PD_one :
    ∀ n : Nat, powRing zSqrt2PDRingEmbed ZSqrt2.one n = ZSqrt2.one
  | 0 => rfl
  | n + 1 => by
    rw [powRing, powRing_zSqrt2PD_one n]
    rfl

private theorem chebHomRing_zSqrt2PD_one_eq (x : ZSqrt2) :
    ∀ n : Nat, chebHomRing zSqrt2PDRingEmbed n x ZSqrt2.one = ZSqrt2.chebZSqrt2 n x
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomRing ZSqrt2.chebZSqrt2
    rw [chebHomRing_zSqrt2PD_one_eq x (n + 1), chebHomRing_zSqrt2PD_one_eq x n]
    have h1 : zSqrt2PDRingEmbed.mul ZSqrt2.one ZSqrt2.one = ZSqrt2.one := rfl
    have h1m : ∀ y : ZSqrt2, zSqrt2PDRingEmbed.mul ZSqrt2.one y = y := by
      intro y; cases y; unfold zSqrt2PDRingEmbed ZSqrt2.mul ZSqrt2.one
      simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
    rw [h1, h1m]; rfl

theorem isRealPiRational_implies_isPiRationalZSqrt2 {θ : CReal} {x : ZSqrt2}
    (hcos : 2 * cosCReal θ = embedZSqrt2PD x)
    (h : IsRealPiRational θ) : ZSqrt2.IsPiRationalZSqrt2 x := by
  have hcos' : zSqrt2PDRingEmbed.toCReal ZSqrt2.one * (2 * cosCReal θ) =
      zSqrt2PDRingEmbed.toCReal x := by
    change embedZSqrt2PD (ZSqrt2.ofInt 1) * (2 * cosCReal θ) = embedZSqrt2PD x
    rw [embedZSqrt2PD_ofInt 1]
    change 1 * (2 * cosCReal θ) = embedZSqrt2PD x
    rw [CReal.one_mul]; exact hcos
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_chebHomRing zSqrt2PDRingEmbed hcos' h
  rw [chebHomRing_zSqrt2PD_one_eq, powRing_zSqrt2PD_one] at hcheb
  have hrhs : zSqrt2PDRingEmbed.mul (zSqrt2PDRingEmbed.ofInt 2) ZSqrt2.one = ZSqrt2.ofInt 2 := rfl
  rw [hrhs] at hcheb
  exact ⟨n, hn, Or.inl hcheb⟩

theorem isRealPiRational_implies_isPiRationalSqZSqrt2 {θ : CReal} {u : ZSqrt2}
    (hcos : 4 * cosCReal θ * cosCReal θ = embedZSqrt2PD u)
    (h : IsRealPiRational θ) : ZSqrt2.IsPiRationalSqZSqrt2 u := by
  have hcos' : zSqrt2PDRingEmbed.toCReal ZSqrt2.one * (4 * cosCReal θ * cosCReal θ) =
      zSqrt2PDRingEmbed.toCReal u := by
    change embedZSqrt2PD (ZSqrt2.ofInt 1) * (4 * cosCReal θ * cosCReal θ) = embedZSqrt2PD u
    rw [embedZSqrt2PD_ofInt 1]
    change 1 * (4 * cosCReal θ * cosCReal θ) = embedZSqrt2PD u
    rw [CReal.one_mul]; exact hcos
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_sq_implies_chebHomRing zSqrt2PDRingEmbed hcos' h
  rw [chebHomRing_zSqrt2PD_one_eq, powRing_zSqrt2PD_one] at hcheb
  have h21 : zSqrt2PDRingEmbed.mul (zSqrt2PDRingEmbed.ofInt 2) ZSqrt2.one = ZSqrt2.ofInt 2 := rfl
  rw [h21] at hcheb
  exact ⟨n, hn, hcheb⟩

/-! #### Constructive Rational-Cosine Angle Constructors on `CReal` -/

/-- Constructive `CReal` angle `θ ∈ [0, π]` satisfying `q * (2 cos θ) = p` (`|p| ≤ 2q`). -/
def thetaOfRatCos (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(2 * (q : Int)) ≤ p) (hhi : p ≤ 2 * (q : Int)) : CReal :=
  arccosRatClosed p (2 * q) (by omega) (by omega) (by omega)

theorem thetaOfRatCos_spec (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(2 * (q : Int)) ≤ p) (hhi : p ≤ 2 * (q : Int)) :
    (0 : CReal) ≤ thetaOfRatCos p q hq hlo hhi ∧
    thetaOfRatCos p q hq hlo hhi ≤ piCReal ∧
    CReal.ofRat (RatQ.ofInt (q : Int)) * (2 * cosCReal (thetaOfRatCos p q hq hlo hhi)) =
      CReal.ofRat (RatQ.ofInt p) := by
  have hb := arccosRatClosed_bounds p (2 * q) (by omega) (by omega) (by omega)
  refine ⟨hb.1, hb.2.1, ?_⟩
  change CReal.ofRat (RatQ.ofInt (q : Int)) * (2 * cosCReal (arccosRatClosed p (2 * q) _ _ _)) =
    CReal.ofRat (RatQ.ofInt p)
  rw [hb.2.2, ← CReal.mul_assoc]
  change CReal.ofRat (RatQ.ofInt (q : Int)) * CReal.ofRat (RatQ.ofNat 2) *
      CReal.ofRat (RatQ.ofInt p / RatQ.ofNat (2 * q)) = CReal.ofRat (RatQ.ofInt p)
  rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
  apply congrArg CReal.ofRat
  have h2q : RatQ.ofInt (q : Int) * RatQ.ofNat 2 = RatQ.ofNat (2 * q) := by
    rw [← RatQ.ofNat_eq_ofInt, ← RatQ.ofNat_mul, Nat.mul_comm]
  rw [h2q, ← RatQ.mul_div_assoc, RatQ.mul_comm, RatQ.mul_div_assoc,
      RatQ.div_self (RatQ.ofNat_ne_zero (by omega)), RatQ.mul_one]

theorem arccosSqRat_mul_spec (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : 0 ≤ p) (hhi : p ≤ 4 * (q : Int)) :
    (0 : CReal) ≤ arccosSqRat p q hq hlo hhi ∧
    arccosSqRat p q hq hlo hhi ≤ piHalf ∧
    arccosSqRat p q hq hlo hhi ≤ piCReal ∧
    CReal.ofRat (RatQ.ofInt (q : Int)) *
      (4 * cosCReal (arccosSqRat p q hq hlo hhi) * cosCReal (arccosSqRat p q hq hlo hhi)) =
      CReal.ofRat (RatQ.ofInt p) := by
  have hb := arccosSqRat_bounds p q hq hlo hhi
  refine ⟨hb.1, hb.2.1, CReal.le_trans hb.2.1 piHalf_le_piCReal, ?_⟩
  rw [hb.2.2, ← CReal.ofRat_mul]
  apply congrArg CReal.ofRat
  rw [← RatQ.ofNat_eq_ofInt, ← RatQ.mul_div_assoc, RatQ.mul_comm, RatQ.mul_div_assoc,
      RatQ.div_self (RatQ.ofNat_ne_zero (Nat.ne_of_gt hq)), RatQ.mul_one]

/-! ### Part 1: 15 Upgraded Theorems from `PiDichotomy/ChebyshevObstruction.lean` -/

/-- 1. Upgrade of `isPiRationalRat_implies_sq` onto `CReal`. -/
theorem isRealPiRational_cos_rat_implies_sq {θ : CReal} {p q : Int} (hq : q > 0)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = CReal.ofRat (RatQ.ofInt p))
    (h : IsRealPiRational θ) :
    IsPiRationalSqRat (p * p) (q * q) ∧
    CReal.ofRat (RatQ.ofInt (q * q)) * (4 * cosCReal θ * cosCReal θ) =
      CReal.ofRat (RatQ.ofInt (p * p)) := by
  refine ⟨isPiRationalRat_implies_sq (isRealPiRational_implies_isPiRationalRat hq hcos h), ?_⟩
  have hsq : (CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ)) *
      (CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ)) =
      CReal.ofRat (RatQ.ofInt p) * CReal.ofRat (RatQ.ofInt p) := by
    rw [hcos]
  rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul] at hsq
  have hL : (CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ)) *
      (CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ)) =
      CReal.ofRat (RatQ.ofInt (q * q)) * (4 * cosCReal θ * cosCReal θ) := by
    rw [RatQ.ofInt_mul, CReal.ofRat_mul, creal_four_eq]
    let Q := CReal.ofRat (RatQ.ofInt q)
    let c := cosCReal θ
    change (Q * (2 * c)) * (Q * (2 * c)) = (Q * Q) * ((2 * 2) * c * c)
    calc (Q * (2 * c)) * (Q * (2 * c))
        = (Q * Q) * ((2 * c) * (2 * c)) := by
            rw [CReal.mul_assoc Q (2 * c), CReal.mul_left_comm (2 * c) Q, ← CReal.mul_assoc Q Q]
      _ = (Q * Q) * ((2 * 2) * c * c) := by
            apply congrArg (fun z => (Q * Q) * z)
            rw [CReal.mul_assoc 2 c, CReal.mul_left_comm c 2 c, ← CReal.mul_assoc 2 2,
                ← CReal.mul_assoc (2 * 2)]
  rwa [hL] at hsq

/-- 2. Upgrade of `not_piRationalRat_of_denom_gt_one` onto `CReal`. -/
theorem not_realPiRational_of_cos_rat_denom_gt_one {θ : CReal} {p q : Int}
    (hq : q > 1) (hcop : Nat.gcd q.natAbs p.natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = CReal.ofRat (RatQ.ofInt p)) :
    ¬ IsRealPiRational θ := fun h =>
  not_piRationalRat_of_denom_gt_one hq hcop
    (isRealPiRational_implies_isPiRationalRat (by omega) hcos h)

/-- 3. Constructive unconditional Niven's theorem on `CReal` (upgrade of `niven_rat_iff`). -/
theorem niven_rat_creal_iff {θ : CReal} {p q : Int}
    (h0 : (0 : CReal) ≤ θ) (hpi : θ ≤ piCReal)
    (hq : q > 0) (hcop : Nat.gcd q.natAbs p.natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = CReal.ofRat (RatQ.ofInt p)) :
    IsRealPiRational θ ↔ (q = 1 ∧ (p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2)) := by
  constructor
  · intro h
    exact (niven_rat_iff hq hcop).mp (isRealPiRational_implies_isPiRationalRat hq hcos h)
  · rintro ⟨hq1, hp⟩
    rw [hq1] at hcos
    have h1 : CReal.ofRat (RatQ.ofInt 1) = (1 : CReal) := rfl
    rw [h1, CReal.one_mul] at hcos
    have hmatch : ∀ θ₀ : CReal, (0 : CReal) ≤ θ₀ → θ₀ ≤ piCReal →
        2 * cosCReal θ₀ = CReal.ofRat (RatQ.ofInt p) → IsRealPiRational θ₀ →
        IsRealPiRational θ := by
      intro θ₀ h0₀ hpi₀ hcos₀ hrat₀
      have hce : cosCReal θ = cosCReal θ₀ := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
        change 2 * cosCReal θ = 2 * cosCReal θ₀
        rw [hcos, hcos₀]
      have hteq : θ = θ₀ := cosCReal_inj_on_0_pi h0 hpi h0₀ hpi₀ hce
      rwa [hteq]
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hmatch piCReal piCReal_nonneg (CReal.le_refl _) (by
        rw [cosCReal_pi]
        change CReal.ofRat 2 * CReal.ofRat (-1) = CReal.ofRat (-2)
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)) isRealPiRational_pi
    · have h2pi3_le : 2 * piDiv 3 ≤ piCReal := by
        have h3 : 2 * piDiv 3 + piDiv 3 = piCReal := by
          have h21 : (2 : CReal) + 1 = CReal.ofRat (RatQ.ofNat 3) := by
            change CReal.ofRat 2 + CReal.ofRat 1 = CReal.ofRat 3
            rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
          calc 2 * piDiv 3 + piDiv 3
              = 2 * piDiv 3 + 1 * piDiv 3 := by rw [CReal.one_mul]
            _ = (2 + 1) * piDiv 3 := (CReal.add_mul 2 1 _).symm
            _ = CReal.ofRat (RatQ.ofNat 3) * piDiv 3 := by rw [h21]
            _ = piCReal := nat_mul_piDiv (by decide)
        rw [← h3]
        have h := creal_add_le_add (CReal.le_refl (2 * piDiv 3)) (piDiv_nonneg (k := 3) (by decide))
        rwa [CReal.add_zero] at h
      have h2pi3_nn : (0 : CReal) ≤ 2 * piDiv 3 := by
        have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
          (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2))
          (CReal.le_refl 0) (piDiv_nonneg (k := 3) (by decide))
        rwa [CReal.zero_mul] at h
      exact hmatch (2 * piDiv 3) h2pi3_nn h2pi3_le (by
        rw [cosCReal_two_mul_piDiv_three]
        change CReal.ofRat 2 * CReal.ofRat (-(1 : RatQ) / 2) = CReal.ofRat (-1)
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide))
        (nat_mul_piDiv_isRealPiRational 2 (k := 3) (by decide))
    · exact hmatch (piDiv 2) (piDiv_nonneg (by decide)) (piDiv_le_pi (by decide)) (by
        rw [piDiv_two_eq_piHalf, cosCReal_piHalf, CReal.mul_zero]; rfl)
        (piDiv_isRealPiRational (by decide))
    · exact hmatch (piDiv 3) (piDiv_nonneg (by decide)) (piDiv_le_pi (by decide))
        two_mul_cosCReal_piDiv_three (piDiv_isRealPiRational (by decide))
    · exact hmatch 0 (CReal.le_refl 0) piCReal_nonneg (by
        rw [cosCReal_zero, CReal.mul_one]; rfl) isRealPiRational_zero

/-- 4. Constructive unconditional squared-cosine Niven theorem on `CReal` (upgrade of `niven_sq_rat_iff`). -/
theorem niven_sq_rat_creal_iff {θ : CReal} {p q : Int}
    (h0 : (0 : CReal) ≤ θ) (hhalf : θ ≤ piHalf)
    (hq : q > 0) (hcop : Nat.gcd q.natAbs p.natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = CReal.ofRat (RatQ.ofInt p)) :
    IsRealPiRational θ ↔ (q = 1 ∧ (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4)) := by
  constructor
  · intro h
    exact (niven_sq_rat_iff hq hcop).mp (isRealPiRational_implies_isPiRationalSqRat hq hcos h)
  · rintro ⟨hq1, hp⟩
    rw [hq1] at hcos
    have h1 : CReal.ofRat (RatQ.ofInt 1) = (1 : CReal) := rfl
    rw [h1, CReal.one_mul] at hcos
    have h2t_nn : (0 : CReal) ≤ 2 * θ := by
      rw [creal_two_mul]
      have h := creal_add_le_add h0 h0
      rwa [CReal.zero_add] at h
    have h2t_pi : 2 * θ ≤ piCReal := by
      rw [creal_two_mul]
      exact creal_add_le_add hhalf hhalf
    have h2cos : CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (2 * θ)) =
        CReal.ofRat (RatQ.ofInt (p - 2)) := by
      rw [h1, CReal.one_mul, creal_two_mul θ, cosCReal_double θ, CReal.mul_sub, CReal.mul_one,
          ← CReal.mul_assoc 2, ← CReal.mul_assoc 2, ← creal_four_eq, hcos]
      change CReal.ofRat (RatQ.ofInt p) - CReal.ofRat (RatQ.ofInt 2) = CReal.ofRat (RatQ.ofInt (p - 2))
      rw [← CReal.ofRat_sub, ← RatQ.ofInt_sub]
    have hgcd : Nat.gcd (1 : Int).natAbs (p - 2).natAbs = 1 := Nat.gcd_one_left _
    have hrat2 : IsRealPiRational (2 * θ) :=
      (niven_rat_creal_iff h2t_nn h2t_pi (by omega) hgcd h2cos).mpr
        ⟨rfl, by rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega⟩
    exact isRealPiRational_of_two_mul hrat2

/-- 5. Upgrade of `not_piRationalSq_of_not_dvd` onto `CReal`. -/
theorem not_realPiRational_of_sq_rat_not_dvd {θ : CReal} {p q : Int}
    (hq : q > 0) (hndvd : ¬ (q ∣ p))
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = CReal.ofRat (RatQ.ofInt p)) :
    ¬ IsRealPiRational θ := fun h =>
  not_piRationalSq_of_not_dvd hq hndvd (isRealPiRational_implies_isPiRationalSqRat hq hcos h)

/-- 6. Upgrade of `not_piRationalSq_between_consec_ints` onto `CReal`. -/
theorem not_realPiRational_of_sq_rat_between_consec_ints {θ : CReal} {k p q : Int}
    (hq : q > 0) (hlo : k * q < p) (hhi : p < (k + 1) * q)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = CReal.ofRat (RatQ.ofInt p)) :
    ¬ IsRealPiRational θ := fun h =>
  not_piRationalSq_between_consec_ints hq hlo hhi
    (isRealPiRational_implies_isPiRationalSqRat hq hcos h)

/-- 7. Upgrade of `not_piRationalRat_of_not_dvd` onto `CReal`. -/
theorem not_realPiRational_of_rat_not_dvd {θ : CReal} {p q : Int}
    (hq : q > 0) (hndvd : ¬ (q ∣ p))
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = CReal.ofRat (RatQ.ofInt p)) :
    ¬ IsRealPiRational θ := fun h =>
  not_piRationalRat_of_not_dvd hq hndvd (isRealPiRational_implies_isPiRationalRat hq hcos h)

/-- 8. Upgrade of `ZPhi.not_piRationalZPhi_of_norm_coprime` onto `CReal`. -/
theorem not_realPiRational_of_zphi_norm_coprime {θ : CReal} {α : ZPhi} {q d : Int}
    (hq : q > 0) (hd : d > 1) (hdq : d ∣ q) (hcop : Nat.gcd d.natAbs α.norm.natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZPhiPD α) :
    ¬ IsRealPiRational θ := fun h =>
  ZPhi.not_piRationalZPhi_of_norm_coprime hd hdq hcop
    (isRealPiRational_implies_isPiRationalZPhi hq hcos h)

/-- 9. Upgrade of `ZPhi.not_piRationalSqZPhi_of_norm_coprime` onto `CReal`. -/
theorem not_realPiRational_of_sq_zphi_norm_coprime {θ : CReal} {α : ZPhi} {q d : Int}
    (hq : q > 0) (hd : d > 1) (hdq : d ∣ q) (hcop : Nat.gcd d.natAbs α.norm.natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZPhiPD α) :
    ¬ IsRealPiRational θ := fun h =>
  ZPhi.not_piRationalSqZPhi_of_norm_coprime hd hdq hcop
    (isRealPiRational_implies_isPiRationalSqZPhi hq hcos h)

/-- 10. Upgrade of `ZPhiSqrt2.not_piRationalSqRecip_of_nonunit` onto `CReal`. -/
theorem not_realPiRational_of_sq_recip_nonunit {θ : CReal} {w : ZPhiSqrt2}
    (h1 : w.norm ≠ 1) (hm1 : w.norm ≠ -1)
    (hcos : embedZPhiSqrt2PD w * (4 * cosCReal θ * cosCReal θ) = 1) :
    ¬ IsRealPiRational θ := fun h =>
  ZPhiSqrt2.not_piRationalSqRecip_of_nonunit h1 hm1
    (isRealPiRational_implies_isPiRationalSqRecip hcos h)

/-- 11. Upgrade of `ZSqrt2.not_piRationalZSqrt2_of_conj_gt_two` onto `CReal`. -/
theorem not_realPiRational_of_zsqrt2_conj_gt_two {θ : CReal} {x : ZSqrt2}
    (hgt : ZSqrt2.Pos (x.conj - ZSqrt2.ofInt 2))
    (hcos : 2 * cosCReal θ = embedZSqrt2PD x) :
    ¬ IsRealPiRational θ := fun h =>
  ZSqrt2.not_piRationalZSqrt2_of_conj_gt_two hgt
    (isRealPiRational_implies_isPiRationalZSqrt2 hcos h)

/-- 12. Upgrade of `ZSqrt2.not_piRationalZSqrt2_of_conj_lt_neg_two` onto `CReal`. -/
theorem not_realPiRational_of_zsqrt2_conj_lt_neg_two {θ : CReal} {x : ZSqrt2}
    (hlt : ZSqrt2.Pos ((-x).conj - ZSqrt2.ofInt 2))
    (hcos : 2 * cosCReal θ = embedZSqrt2PD x) :
    ¬ IsRealPiRational θ := fun h =>
  ZSqrt2.not_piRationalZSqrt2_of_conj_lt_neg_two hlt
    (isRealPiRational_implies_isPiRationalZSqrt2 hcos h)

/-- 13. Upgrade of `ZSqrt2.not_piRationalSqZSqrt2_of_conj_gt_four` onto `CReal`. -/
theorem not_realPiRational_of_sq_zsqrt2_conj_gt_four {θ : CReal} {u : ZSqrt2}
    (hgt : ZSqrt2.Pos (u.conj - ZSqrt2.ofInt 4))
    (hcos : 4 * cosCReal θ * cosCReal θ = embedZSqrt2PD u) :
    ¬ IsRealPiRational θ := fun h =>
  ZSqrt2.not_piRationalSqZSqrt2_of_conj_gt_four hgt
    (isRealPiRational_implies_isPiRationalSqZSqrt2 hcos h)

/-- Constructive `CReal` witness for `monicDeg2Witness` (`2 cos θ = √2 - 1`). -/
def thetaMonicDeg2 : CReal :=
  arccosCReal (CReal.ofRat ((1 : RatQ) / 2) * (sqrt2CReal - 1))

private theorem monicDeg2_cos_bounds :
    CReal.ofRat (-1) ≤ CReal.ofRat ((1 : RatQ) / 2) * (sqrt2CReal - 1) ∧
    CReal.ofRat ((1 : RatQ) / 2) * (sqrt2CReal - 1) ≤ 1 := by
  have hsub0 : (0 : CReal) ≤ sqrt2CReal - 1 := creal_sub_nonneg_iff.mpr sqrt2CReal_ge_one
  have hsub1 : sqrt2CReal - 1 ≤ CReal.ofRat ((1 : RatQ) / 2) := by
    have h := creal_add_le_add sqrt2CReal_le_three_halves (CReal.le_refl (-(1 : CReal)))
    rw [← CReal.sub_eq_add_neg] at h
    have heq : CReal.ofRat ((3 : RatQ) / 2) + -(1 : CReal) = CReal.ofRat ((1 : RatQ) / 2) := by
      change CReal.ofRat ((3 : RatQ) / 2) + -CReal.ofRat 1 = CReal.ofRat ((1 : RatQ) / 2)
      rw [← CReal.ofRat_neg, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at h
  have h0half : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) :=
    CReal.ofRat_le_ofRat.mpr (by decide)
  have hnn : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) * (sqrt2CReal - 1) := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h0half (CReal.le_refl 0) hsub0
    rwa [CReal.zero_mul] at h
  have hhi : CReal.ofRat ((1 : RatQ) / 2) * (sqrt2CReal - 1) ≤ 1 := by
    have h := creal_mul_le_mul_of_nonneg h0half (CReal.le_refl _) hsub0 hsub1
    have hle1 : CReal.ofRat ((1 : RatQ) / 2) * CReal.ofRat ((1 : RatQ) / 2) ≤ 1 := by
      rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans h hle1
  exact ⟨CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) hnn, hhi⟩

/-- 14. Upgrade of `ZSqrt2.monicDeg2Witness_pi_defect` onto `CReal`. -/
theorem monicDeg2Witness_creal_pi_defect :
    (0 : CReal) ≤ thetaMonicDeg2 ∧ thetaMonicDeg2 ≤ piCReal ∧
    2 * cosCReal thetaMonicDeg2 = embedZSqrt2PD ZSqrt2.monicDeg2Witness ∧
    ¬ IsRealPiRational thetaMonicDeg2 := by
  have hb := monicDeg2_cos_bounds
  have hcos : 2 * cosCReal thetaMonicDeg2 = embedZSqrt2PD ZSqrt2.monicDeg2Witness := by
    unfold thetaMonicDeg2
    rw [cosCReal_arccosCReal hb.1 hb.2, ← CReal.mul_assoc]
    change CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 2) * (sqrt2CReal - 1) =
      CReal.ofRat (RatQ.ofInt (-1)) + CReal.ofRat (RatQ.ofInt 1) * sqrt2CReal
    rw [← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((2 : RatQ) * ((1 : RatQ) / 2)) = 1 :=
      congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul]
    change sqrt2CReal - 1 = CReal.ofRat (-1) + 1 * sqrt2CReal
    rw [CReal.one_mul, CReal.sub_eq_add_neg, CReal.add_comm]
    rfl
  refine ⟨arccosCReal_nonneg _, arccosCReal_le_pi hb.1 hb.2, hcos, fun hrat =>
    ZSqrt2.monicDeg2Witness_pi_defect (isRealPiRational_implies_isPiRationalZSqrt2 hcos hrat)⟩

/-- Constructive `CReal` witness for `monicDeg4Witness` (`4 cos² θ = 3 - √2`). -/
def thetaMonicDeg4 : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal)))

private theorem monicDeg4_rad_bounds :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal) ∧
    CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal) ≤ 1 := by
  have h3s_nn : (0 : CReal) ≤ 3 - sqrt2CReal :=
    creal_sub_nonneg_iff.mpr (CReal.le_trans sqrt2CReal_le_three_halves
      (CReal.ofRat_le_ofRat.mpr (by decide)))
  have h3s_le : 3 - sqrt2CReal ≤ 3 := by
    rw [CReal.sub_eq_add_neg]
    have hneg : -sqrt2CReal ≤ 0 := by
      have h := creal_add_le_add (CReal.le_refl (-sqrt2CReal)) sqrt2CReal_nonneg
      rw [CReal.neg_add_cancel, CReal.add_zero] at h; exact h
    have h := creal_add_le_add (CReal.le_refl (3 : CReal)) hneg
    rwa [CReal.add_zero] at h
  have h0q : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 4) := CReal.ofRat_le_ofRat.mpr (by decide)
  have hlo : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal) := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h0q (CReal.le_refl 0) h3s_nn
    rwa [CReal.zero_mul] at h
  have hhi : CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal) ≤ 1 := by
    have h := creal_mul_le_mul_of_nonneg h0q (CReal.le_refl _) h3s_nn h3s_le
    have h34 : CReal.ofRat ((1 : RatQ) / 4) * (3 : CReal) ≤ 1 := by
      change CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat 3 ≤ CReal.ofRat 1
      rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans h h34
  exact ⟨hlo, hhi⟩

/-- 15. Upgrade of `ZSqrt2.monicDeg4Witness_pi_defect` onto `CReal`. -/
theorem monicDeg4Witness_creal_pi_defect :
    (0 : CReal) ≤ thetaMonicDeg4 ∧ thetaMonicDeg4 ≤ piHalf ∧
    4 * cosCReal thetaMonicDeg4 * cosCReal thetaMonicDeg4 =
      embedZSqrt2PD ZSqrt2.monicDeg4Witness ∧
    ¬ IsRealPiRational thetaMonicDeg4 := by
  have hb := monicDeg4_rad_bounds
  have hs0 : (0 : CReal) ≤ sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal)) :=
    sqrtOfCReal_nonneg _
  have hs1 : sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal)) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    change sqrtOfCReal _ ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  have hcos : 4 * cosCReal thetaMonicDeg4 * cosCReal thetaMonicDeg4 =
      embedZSqrt2PD ZSqrt2.monicDeg4Witness := by
    unfold thetaMonicDeg4
    rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 4, sqrtOfCReal_sq hb.1, ← CReal.mul_assoc]
    change CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 4) * (3 - sqrt2CReal) =
      CReal.ofRat (RatQ.ofInt 3) + CReal.ofRat (RatQ.ofInt (-1)) * sqrt2CReal
    rw [← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((4 : RatQ) * ((1 : RatQ) / 4)) = 1 := congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul, CReal.sub_eq_add_neg]
    have hm1 : CReal.ofRat (RatQ.ofInt (-1)) * sqrt2CReal = -sqrt2CReal := by
      change CReal.ofRat (-1) * sqrt2CReal = -sqrt2CReal
      rw [CReal.ofRat_neg, CReal.neg_mul]
      change -(1 * sqrt2CReal) = -sqrt2CReal
      rw [CReal.one_mul]
    rw [hm1]; rfl
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hs0 hs1, hcos, fun hrat =>
    ZSqrt2.monicDeg4Witness_pi_defect (isRealPiRational_implies_isPiRationalSqZSqrt2 hcos hrat)⟩

/-! ### Part 2: 31 Upgraded Theorems from `PiDichotomy/Polytopes.lean` -/

/-- 16. Upgrade of `regular_ngon_classI`: genuine `CReal` angles `2π/N` and `π/N` in `[0, π]`. -/
theorem regular_ngon_creal_classI (N : Nat) (hN : N ≥ 3) :
    RealDichotomyClass (2 * piDiv N) (piDiv N) .classI_dualRational := by
  have hNpos : 0 < N := by omega
  have hnn2 : (0 : CReal) ≤ 2 * piDiv N := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2))
      (CReal.le_refl 0) (piDiv_nonneg hNpos)
    rwa [CReal.zero_mul] at h
  have hle_pi2 : 2 * piDiv N ≤ piCReal := by
    have hle_half : piDiv N ≤ piDiv 2 := piDiv_le_piDiv (by decide) (by omega)
    have h := creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2)) (CReal.le_refl 2)
      (piDiv_nonneg hNpos) hle_half
    have h2half : (2 : CReal) * piDiv 2 = piCReal := nat_mul_piDiv (by decide)
    rwa [h2half] at h
  exact ⟨hnn2, hle_pi2, piDiv_nonneg hNpos, piDiv_le_pi hNpos,
         ⟨nat_mul_piDiv_isRealPiRational 2 hNpos, piDiv_isRealPiRational hNpos⟩⟩

/-- 17. Upgrade of `regular_ngon_small_cases_chebyshev` onto `CReal`. -/
theorem regular_ngon_small_cases_creal :
    (RealDichotomyClass (2 * piDiv 3) (piDiv 3) .classI_dualRational ∧
      2 * cosCReal (2 * piDiv 3) = CReal.ofRat (-1) ∧
      4 * cosCReal (piDiv 3) * cosCReal (piDiv 3) = 1) ∧
    (RealDichotomyClass (2 * piDiv 4) (piDiv 4) .classI_dualRational ∧
      2 * cosCReal (2 * piDiv 4) = 0 ∧
      4 * cosCReal (piDiv 4) * cosCReal (piDiv 4) = 2) ∧
    (RealDichotomyClass (2 * piDiv 6) (piDiv 6) .classI_dualRational ∧
      2 * cosCReal (2 * piDiv 6) = 1 ∧
      4 * cosCReal (piDiv 6) * cosCReal (piDiv 6) = 3) := by
  have h24 : 2 * piDiv 4 = piDiv 2 := by
    rw [creal_two_mul]; exact piDiv_double_add (k := 2) (by decide)
  have h26 : 2 * piDiv 6 = piDiv 3 := by
    rw [creal_two_mul]; exact piDiv_double_add (k := 3) (by decide)
  refine ⟨⟨regular_ngon_creal_classI 3 (by decide), ?_, ?_⟩,
          ⟨regular_ngon_creal_classI 4 (by decide), ?_, ?_⟩,
          ⟨regular_ngon_creal_classI 6 (by decide), ?_, ?_⟩⟩
  · rw [cosCReal_two_mul_piDiv_three]
    change CReal.ofRat 2 * CReal.ofRat (-(1 : RatQ) / 2) = CReal.ofRat (-1)
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  · rw [cosCReal_piDiv_three]
    change CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 2) * CReal.ofRat ((1 : RatQ) / 2) = CReal.ofRat 1
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  · rw [h24, piDiv_two_eq_piHalf, cosCReal_piHalf, CReal.mul_zero]
  · have h := four_cos_sq_piDiv_double (k := 2) (by decide)
    change 4 * cosCReal (piDiv 4) * cosCReal (piDiv 4) = 2 + 2 * cosCReal (piDiv 2) at h
    rw [piDiv_two_eq_piHalf, cosCReal_piHalf, CReal.mul_zero, CReal.add_zero] at h; exact h
  · rw [h26]; exact two_mul_cosCReal_piDiv_three
  · have h := four_cos_sq_piDiv_double (k := 3) (by decide)
    change 4 * cosCReal (piDiv 6) * cosCReal (piDiv 6) = 2 + 2 * cosCReal (piDiv 3) at h
    rw [two_mul_cosCReal_piDiv_three] at h
    have h21 : (2 : CReal) + 1 = 3 := by
      change CReal.ofRat 2 + CReal.ofRat 1 = CReal.ofRat 3
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [h21] at h

/-- Constructive `CReal` angles for the regular `d`-simplex `α_d` (`d ≥ 2`). -/
def thetaPackSimplex (d : Nat) (hd : d ≥ 2) : CReal :=
  thetaOfRatCos (-2) d (by omega) (by omega) (by omega)

def thetaCovSimplex (d : Nat) (hd : d ≥ 2) : CReal :=
  thetaOfRatCos 2 d (by omega) (by omega) (by omega)

/-- 18. Upgrade of `simplex_pack_iff` onto `CReal`. -/
theorem simplex_pack_creal_iff (d : Nat) (hd : d ≥ 2) :
    IsRealPiRational (thetaPackSimplex d hd) ↔ d = 2 := by
  have hs := thetaOfRatCos_spec (-2) d (by omega) (by omega) (by omega)
  constructor
  · intro h
    exact (simplex_pack_iff d hd).mp (isRealPiRational_implies_isPiRationalRat (by omega) hs.2.2 h)
  · intro h2
    subst h2
    have hcos : CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaPackSimplex 2 hd)) =
        CReal.ofRat (RatQ.ofInt (-1)) := by
      apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
      have hL : CReal.ofRat 2 * (CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaPackSimplex 2 hd))) =
          CReal.ofRat (RatQ.ofInt (2 : Nat)) * (2 * cosCReal (thetaPackSimplex 2 hd)) := by
        rw [← CReal.mul_assoc]; rfl
      rw [hL]
      unfold thetaPackSimplex
      rw [hs.2.2]
      change CReal.ofRat (-2) = CReal.ofRat 2 * CReal.ofRat (-1)
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    exact (niven_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos).mpr ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- 19. Upgrade of `simplex_cov_iff` onto `CReal`. -/
theorem simplex_cov_creal_iff (d : Nat) (hd : d ≥ 2) :
    IsRealPiRational (thetaCovSimplex d hd) ↔ d = 2 := by
  have hs := thetaOfRatCos_spec 2 d (by omega) (by omega) (by omega)
  constructor
  · intro h
    exact (simplex_cov_iff d hd).mp (isRealPiRational_implies_isPiRationalRat (by omega) hs.2.2 h)
  · intro h2
    subst h2
    have hcos : CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaCovSimplex 2 hd)) =
        CReal.ofRat (RatQ.ofInt 1) := by
      apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
      have hL : CReal.ofRat 2 * (CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaCovSimplex 2 hd))) =
          CReal.ofRat (RatQ.ofInt (2 : Nat)) * (2 * cosCReal (thetaCovSimplex 2 hd)) := by
        rw [← CReal.mul_assoc]; rfl
      rw [hL]
      unfold thetaCovSimplex
      rw [hs.2.2]
      change CReal.ofRat 2 = CReal.ofRat 2 * CReal.ofRat 1
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    exact (niven_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos).mpr
      ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- 20. Upgrade of `simplex_dichotomy` onto `CReal`. -/
theorem simplex_creal_dichotomy (d : Nat) (hd : d ≥ 2) :
    (d = 2 → RealDichotomyClass (thetaPackSimplex d hd) (thetaCovSimplex d hd) .classI_dualRational) ∧
    (d ≥ 3 → RealDichotomyClass (thetaPackSimplex d hd) (thetaCovSimplex d hd) .classIII_dualDefect) := by
  have hp := thetaOfRatCos_spec (-2) d (by omega) (by omega) (by omega)
  have hc := thetaOfRatCos_spec 2 d (by omega) (by omega) (by omega)
  refine ⟨fun h2 => ⟨hp.1, hp.2.1, hc.1, hc.2.1,
            ⟨(simplex_pack_creal_iff d hd).mpr h2, (simplex_cov_creal_iff d hd).mpr h2⟩⟩,
          fun h3 => ⟨hp.1, hp.2.1, hc.1, hc.2.1,
            ⟨fun h => by have := (simplex_pack_creal_iff d hd).mp h; omega,
             fun h => by have := (simplex_cov_creal_iff d hd).mp h; omega⟩⟩⟩

/-- Constructive `CReal` covering angle for cross-polytope `β_d` & hypercube `γ_d` (`4 cos² = 4/d`). -/
def thetaCovCross (d : Nat) (hd : d ≥ 2) : CReal :=
  arccosSqRat 4 d (by omega) (by omega) (by omega)

/-- 21. Upgrade of `cross_polytope_pack_rational` onto `CReal`. -/
theorem cross_polytope_pack_creal_rational :
    (0 : CReal) ≤ piDiv 2 ∧ piDiv 2 ≤ piCReal ∧
    IsRealPiRational (piDiv 2) ∧ cosCReal (piDiv 2) = 0 :=
  ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
   piDiv_isRealPiRational (by decide), by rw [piDiv_two_eq_piHalf]; exact cosCReal_piHalf⟩

/-- 22. Upgrade of `cross_polytope_cov_iff` onto `CReal`. -/
theorem cross_polytope_cov_creal_iff (d : Nat) (hd : d ≥ 2) :
    IsRealPiRational (thetaCovCross d hd) ↔ (d = 2 ∨ d = 4) := by
  have hs := arccosSqRat_mul_spec 4 d (by omega) (by omega) (by omega)
  constructor
  · intro h
    exact (cross_polytope_cov_iff d hd).mp (isRealPiRational_implies_isPiRationalSqRat (by omega) hs.2.2.2 h)
  · rintro (rfl | rfl)
    · have hcos : CReal.ofRat (RatQ.ofInt 1) *
          (4 * cosCReal (thetaCovCross 2 hd) * cosCReal (thetaCovCross 2 hd)) =
          CReal.ofRat (RatQ.ofInt 2) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
        have hL : CReal.ofRat 2 * (CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (thetaCovCross 2 hd) * cosCReal (thetaCovCross 2 hd))) =
            CReal.ofRat (RatQ.ofInt (2 : Nat)) *
            (4 * cosCReal (thetaCovCross 2 hd) * cosCReal (thetaCovCross 2 hd)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL]; unfold thetaCovCross; rw [hs.2.2.2]
        change CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · have hcos : CReal.ofRat (RatQ.ofInt 1) *
          (4 * cosCReal (thetaCovCross 4 hd) * cosCReal (thetaCovCross 4 hd)) =
          CReal.ofRat (RatQ.ofInt 1) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 4)
        have hL : CReal.ofRat 4 * (CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (thetaCovCross 4 hd) * cosCReal (thetaCovCross 4 hd))) =
            CReal.ofRat (RatQ.ofInt (4 : Nat)) *
            (4 * cosCReal (thetaCovCross 4 hd) * cosCReal (thetaCovCross 4 hd)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL]; unfold thetaCovCross; rw [hs.2.2.2]
        change CReal.ofRat 4 = CReal.ofRat 4 * CReal.ofRat 1
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos).mpr
        ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- 23. Upgrade of `cross_polytope_dichotomy` onto `CReal`. -/
theorem cross_polytope_creal_dichotomy (d : Nat) (hd : d ≥ 2) :
    ((d = 2 ∨ d = 4) →
      RealDichotomyClass (piDiv 2) (thetaCovCross d hd) .classI_dualRational) ∧
    ((d = 3 ∨ d ≥ 5) →
      RealDichotomyClass (piDiv 2) (thetaCovCross d hd) .classII_packRational_covDefect) := by
  have hp := cross_polytope_pack_creal_rational
  have hc := arccosSqRat_mul_spec 4 d (by omega) (by omega) (by omega)
  refine ⟨fun h24 => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1, ⟨hp.2.2.1, (cross_polytope_cov_creal_iff d hd).mpr h24⟩⟩,
          fun ho => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1,
            ⟨hp.2.2.1, fun h => by have := (cross_polytope_cov_creal_iff d hd).mp h; omega⟩⟩⟩

/-- Constructive `CReal` packing angle for hypercube `γ_d` (`2 cos = (2d - 4)/d`). -/
def thetaPackHypercube (d : Nat) (hd : d ≥ 2) : CReal :=
  thetaOfRatCos (2 * (d : Int) - 4) d (by omega) (by omega) (by omega)

/-- 24. Upgrade of `hypercube_pack_iff` onto `CReal`. -/
theorem hypercube_pack_creal_iff (d : Nat) (hd : d ≥ 2) :
    IsRealPiRational (thetaPackHypercube d hd) ↔ (d = 2 ∨ d = 4) := by
  have hs := thetaOfRatCos_spec (2 * (d : Int) - 4) d (by omega) (by omega) (by omega)
  constructor
  · intro h
    exact (hypercube_pack_iff d hd).mp (isRealPiRational_implies_isPiRationalRat (by omega) hs.2.2 h)
  · rintro (rfl | rfl)
    · have hcos : CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaPackHypercube 2 hd)) =
          CReal.ofRat (RatQ.ofInt 0) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
        have hL : CReal.ofRat 2 * (CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaPackHypercube 2 hd))) =
            CReal.ofRat (RatQ.ofInt (2 : Nat)) * (2 * cosCReal (thetaPackHypercube 2 hd)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL]; unfold thetaPackHypercube; rw [hs.2.2]
        change CReal.ofRat 0 = CReal.ofRat 2 * CReal.ofRat 0
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · have hcos : CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaPackHypercube 4 hd)) =
          CReal.ofRat (RatQ.ofInt 1) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 4)
        have hL : CReal.ofRat 4 * (CReal.ofRat (RatQ.ofInt 1) * (2 * cosCReal (thetaPackHypercube 4 hd))) =
            CReal.ofRat (RatQ.ofInt (4 : Nat)) * (2 * cosCReal (thetaPackHypercube 4 hd)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL]; unfold thetaPackHypercube; rw [hs.2.2]
        change CReal.ofRat 4 = CReal.ofRat 4 * CReal.ofRat 1
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- 25. Upgrade of `hypercube_dichotomy` onto `CReal`. -/
theorem hypercube_creal_dichotomy (d : Nat) (hd : d ≥ 2) :
    ((d = 2 ∨ d = 4) →
      RealDichotomyClass (thetaPackHypercube d hd) (thetaCovCross d hd) .classI_dualRational) ∧
    ((d = 3 ∨ d ≥ 5) →
      RealDichotomyClass (thetaPackHypercube d hd) (thetaCovCross d hd) .classIII_dualDefect) := by
  have hp := thetaOfRatCos_spec (2 * (d : Int) - 4) d (by omega) (by omega) (by omega)
  have hc := arccosSqRat_mul_spec 4 d (by omega) (by omega) (by omega)
  refine ⟨fun h24 => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1,
            ⟨(hypercube_pack_creal_iff d hd).mpr h24, (cross_polytope_cov_creal_iff d hd).mpr h24⟩⟩,
          fun ho => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1,
            ⟨fun h => by have := (hypercube_pack_creal_iff d hd).mp h; omega,
             fun h => by have := (cross_polytope_cov_creal_iff d hd).mp h; omega⟩⟩⟩

/-- 26. Upgrade of `tetrahedron_classIII` onto `CReal`. -/
theorem tetrahedron_creal_classIII :
    RealDichotomyClass (thetaPackSimplex 3 (by decide)) (thetaCovSimplex 3 (by decide))
      .classIII_dualDefect :=
  (simplex_creal_dichotomy 3 (by decide)).2 (by decide)

/-- 27. Upgrade of `octahedron_classII` onto `CReal`. -/
theorem octahedron_creal_classII :
    RealDichotomyClass (piDiv 2) (thetaCovCross 3 (by decide)) .classII_packRational_covDefect :=
  (cross_polytope_creal_dichotomy 3 (by decide)).2 (Or.inl rfl)

/-- 28. Upgrade of `cube_classIII` onto `CReal`. -/
theorem cube_creal_classIII :
    RealDichotomyClass (thetaPackHypercube 3 (by decide)) (thetaCovCross 3 (by decide))
      .classIII_dualDefect :=
  (hypercube_creal_dichotomy 3 (by decide)).2 (Or.inl rfl)

/-- Constructive `CReal` covering angle for Icosahedron & Dodecahedron (`4 cos² = (12 + 16φ)/15`). -/
def thetaCovIcosaDod : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 60) * embedZPhiPD icosaDodCovAlpha))

private theorem icosaDod_rad_bounds :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 60) * embedZPhiPD icosaDodCovAlpha ∧
    CReal.ofRat ((1 : RatQ) / 60) * embedZPhiPD icosaDodCovAlpha ≤ 1 := by
  have h16p_nn : (0 : CReal) ≤ CReal.ofRat 16 * phiCReal := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 16))
      (CReal.le_refl 0) phiCReal_nonneg
    rwa [CReal.zero_mul] at h
  have ha_nn : (0 : CReal) ≤ embedZPhiPD icosaDodCovAlpha :=
    creal_nonneg_add (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 12)) h16p_nn
  have ha_le : embedZPhiPD icosaDodCovAlpha ≤ CReal.ofRat 38 := by
    change CReal.ofRat 12 + CReal.ofRat 16 * phiCReal ≤ CReal.ofRat 38
    have h16 := creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 16)) (CReal.le_refl _)
      phiCReal_nonneg phiCReal_le_thirteen_eighths
    have hadd := creal_add_le_add (CReal.le_refl (CReal.ofRat 12)) h16
    have heq : CReal.ofRat 12 + CReal.ofRat 16 * CReal.ofRat ((13 : RatQ) / 8) = CReal.ofRat 38 := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at hadd
  have h0c : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 60) := CReal.ofRat_le_ofRat.mpr (by decide)
  have hlo : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 60) * embedZPhiPD icosaDodCovAlpha := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h0c (CReal.le_refl 0) ha_nn
    rwa [CReal.zero_mul] at h
  have hhi : CReal.ofRat ((1 : RatQ) / 60) * embedZPhiPD icosaDodCovAlpha ≤ 1 := by
    have h := creal_mul_le_mul_of_nonneg h0c (CReal.le_refl _) ha_nn ha_le
    have h38 : CReal.ofRat ((1 : RatQ) / 60) * CReal.ofRat 38 ≤ 1 := by
      rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans h h38
  exact ⟨hlo, hhi⟩

/-- 29. Upgrade of `icosaDod_cov_pi_defect` onto `CReal`. -/
theorem icosaDod_cov_creal_pi_defect :
    (0 : CReal) ≤ thetaCovIcosaDod ∧ thetaCovIcosaDod ≤ piHalf ∧
    CReal.ofRat (RatQ.ofInt 15) * (4 * cosCReal thetaCovIcosaDod * cosCReal thetaCovIcosaDod) =
      embedZPhiPD icosaDodCovAlpha ∧
    ¬ IsRealPiRational thetaCovIcosaDod := by
  have hb := icosaDod_rad_bounds
  have hs0 : (0 : CReal) ≤ sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 60) * embedZPhiPD icosaDodCovAlpha) :=
    sqrtOfCReal_nonneg _
  have hs1 : sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 60) * embedZPhiPD icosaDodCovAlpha) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    change sqrtOfCReal _ ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  have hcos : CReal.ofRat (RatQ.ofInt 15) *
      (4 * cosCReal thetaCovIcosaDod * cosCReal thetaCovIcosaDod) =
      embedZPhiPD icosaDodCovAlpha := by
    unfold thetaCovIcosaDod
    rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 4, sqrtOfCReal_sq hb.1,
        ← CReal.mul_assoc, ← CReal.mul_assoc]
    change CReal.ofRat 15 * CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 60) *
      embedZPhiPD icosaDodCovAlpha = _
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((15 : RatQ) * 4 * ((1 : RatQ) / 60)) = 1 :=
      congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul]
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hs0 hs1, hcos, fun hrat =>
    icosaDod_cov_pi_defect (isRealPiRational_implies_isPiRationalSqZPhi (by decide) hcos hrat)⟩

/-- Constructive `CReal` packing angles for Icosahedron (`4 cos² = 4/5`) and Dodecahedron (`4 cos² = 20/9`). -/
def thetaPackIcosa : CReal := arccosSqRat 4 5 (by decide) (by decide) (by decide)
def thetaPackDodeca : CReal := arccosSqRat 20 9 (by decide) (by decide) (by decide)

/-- 30. Upgrade of `icosahedron_classIII` onto `CReal`. -/
theorem icosahedron_creal_classIII :
    RealDichotomyClass thetaPackIcosa thetaCovIcosaDod .classIII_dualDefect := by
  have hp := arccosSqRat_mul_spec 4 5 (by decide) (by decide) (by decide)
  have hc := icosaDod_cov_creal_pi_defect
  exact ⟨hp.1, hp.2.2.1, hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal,
         ⟨not_realPiRational_of_sq_rat_not_dvd (by decide) (by decide) hp.2.2.2, hc.2.2.2⟩⟩

/-- 31. Upgrade of `dodecahedron_classIII` onto `CReal`. -/
theorem dodecahedron_creal_classIII :
    RealDichotomyClass thetaPackDodeca thetaCovIcosaDod .classIII_dualDefect := by
  have hp := arccosSqRat_mul_spec 20 9 (by decide) (by decide) (by decide)
  have hc := icosaDod_cov_creal_pi_defect
  exact ⟨hp.1, hp.2.2.1, hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal,
         ⟨not_realPiRational_of_sq_rat_not_dvd (by decide) (by decide) hp.2.2.2, hc.2.2.2⟩⟩

/-- 32. Upgrade of `cuboctahedron_classI` onto `CReal`. -/
theorem cuboctahedron_creal_classI :
    RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational :=
  ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
   piDiv_nonneg (by decide), piDiv_le_pi (by decide),
   ⟨piDiv_isRealPiRational (by decide), piDiv_isRealPiRational (by decide)⟩⟩

/-- 33. Upgrade of `no_platonic_solid_is_classI` onto `CReal`. -/
theorem no_platonic_solid_is_creal_classI :
    ¬ RealDichotomyClass (thetaPackSimplex 3 (by decide)) (thetaCovSimplex 3 (by decide)) .classI_dualRational ∧
    ¬ RealDichotomyClass (piDiv 2) (thetaCovCross 3 (by decide)) .classI_dualRational ∧
    ¬ RealDichotomyClass (thetaPackHypercube 3 (by decide)) (thetaCovCross 3 (by decide)) .classI_dualRational ∧
    ¬ RealDichotomyClass thetaPackIcosa thetaCovIcosaDod .classI_dualRational ∧
    ¬ RealDichotomyClass thetaPackDodeca thetaCovIcosaDod .classI_dualRational :=
  ⟨fun h => tetrahedron_creal_classIII.2.2.2.2.1 h.2.2.2.2.1,
   fun h => octahedron_creal_classII.2.2.2.2.2 h.2.2.2.2.2,
   fun h => cube_creal_classIII.2.2.2.2.1 h.2.2.2.2.1,
   fun h => icosahedron_creal_classIII.2.2.2.2.1 h.2.2.2.2.1,
   fun h => dodecahedron_creal_classIII.2.2.2.2.1 h.2.2.2.2.1⟩

/-- 34. Upgrade of `five_cell_classIII` onto `CReal`. -/
theorem five_cell_creal_classIII :
    RealDichotomyClass (thetaPackSimplex 4 (by decide)) (thetaCovSimplex 4 (by decide))
      .classIII_dualDefect :=
  (simplex_creal_dichotomy 4 (by decide)).2 (by decide)

/-- 35. Upgrade of `sixteen_cell_classI` onto `CReal`. -/
theorem sixteen_cell_creal_classI :
    RealDichotomyClass (piDiv 2) (thetaCovCross 4 (by decide)) .classI_dualRational :=
  (cross_polytope_creal_dichotomy 4 (by decide)).1 (Or.inr rfl)

/-- 36. Upgrade of `eight_cell_classI` onto `CReal`. -/
theorem eight_cell_creal_classI :
    RealDichotomyClass (thetaPackHypercube 4 (by decide)) (thetaCovCross 4 (by decide))
      .classI_dualRational :=
  (hypercube_creal_dichotomy 4 (by decide)).1 (Or.inr rfl)

/-- 37. Upgrade of `twentyfour_cell_classI` onto `CReal`. -/
theorem twentyfour_cell_creal_classI :
    RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational :=
  cuboctahedron_creal_classI

/-- Constructive `CReal` covering angle for `A_4` root shell (`4 cos² = 5/3`). -/
def thetaCovA4 : CReal := arccosSqRat 5 3 (by decide) (by decide) (by decide)

/-- 38. Upgrade of `A4_shell_classII` onto `CReal`. -/
theorem A4_shell_creal_classII :
    RealDichotomyClass (piDiv 3) thetaCovA4 .classII_packRational_covDefect := by
  have hc := arccosSqRat_mul_spec 5 3 (by decide) (by decide) (by decide)
  exact ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide), hc.1, hc.2.2.1,
         ⟨piDiv_isRealPiRational (by decide),
          not_realPiRational_of_sq_rat_not_dvd (by decide) (by decide) hc.2.2.2⟩⟩

/-- 39. Upgrade of `V120_pack_rational` onto `CReal` (both full-angle `π/5` and half-angle `π/10`,
    aligned with Arm 2 cross-arm convention). -/
theorem V120_pack_creal_rational :
    IsRealPiRational (piDiv 5) ∧
    2 * cosCReal (piDiv 5) = embedZPhiPD ZPhi.phi ∧
    IsRealPiRational (piDiv 10) ∧
    4 * cosCReal (piDiv 10) * cosCReal (piDiv 10) = 2 + phiCReal := by
  refine ⟨piDiv_isRealPiRational (by decide), ?_, piDiv_isRealPiRational (by decide),
          four_cos_sq_piDiv_ten⟩
  rw [two_mul_cosCReal_piDiv_five]
  change phiCReal = 0 + 1 * phiCReal
  rw [CReal.one_mul]; exact (CReal.zero_add phiCReal).symm

/-- Constructive `CReal` covering angle for `600-cell` (`V_120`) and `120-cell` (`V_600`):
    `4 cos² θ = (2 + 3φ)/2`, equivalently `cos θ = φ² / (2√2)`. -/
def thetaCovH4 : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha))

private theorem h4Cov_rad_bounds :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha ∧
    CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha ≤ 1 := by
  have h3p_nn : (0 : CReal) ≤ CReal.ofRat 3 * phiCReal := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3))
      (CReal.le_refl 0) phiCReal_nonneg
    rwa [CReal.zero_mul] at h
  have ha_nn : (0 : CReal) ≤ embedZPhiPD h4CovAlpha :=
    creal_nonneg_add (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 2)) h3p_nn
  have ha_le : embedZPhiPD h4CovAlpha ≤ CReal.ofRat ((55 : RatQ) / 8) := by
    change CReal.ofRat 2 + CReal.ofRat 3 * phiCReal ≤ CReal.ofRat ((55 : RatQ) / 8)
    have h3 := creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) (CReal.le_refl _)
      phiCReal_nonneg phiCReal_le_thirteen_eighths
    have hadd := creal_add_le_add (CReal.le_refl (CReal.ofRat 2)) h3
    have heq : CReal.ofRat 2 + CReal.ofRat 3 * CReal.ofRat ((13 : RatQ) / 8) =
        CReal.ofRat ((55 : RatQ) / 8) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at hadd
  have h0e : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 8) := CReal.ofRat_le_ofRat.mpr (by decide)
  have hlo : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h0e (CReal.le_refl 0) ha_nn
    rwa [CReal.zero_mul] at h
  have hhi : CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha ≤ 1 := by
    have h := creal_mul_le_mul_of_nonneg h0e (CReal.le_refl _) ha_nn ha_le
    have h55 : CReal.ofRat ((1 : RatQ) / 8) * CReal.ofRat ((55 : RatQ) / 8) ≤ 1 := by
      rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans h h55
  exact ⟨hlo, hhi⟩

/-- 40. Upgrade of `h4_cov_pi_defect` onto `CReal`. -/
theorem h4_cov_creal_pi_defect :
    (0 : CReal) ≤ thetaCovH4 ∧ thetaCovH4 ≤ piHalf ∧
    CReal.ofRat (RatQ.ofInt 2) * (4 * cosCReal thetaCovH4 * cosCReal thetaCovH4) =
      embedZPhiPD h4CovAlpha ∧
    ¬ IsRealPiRational thetaCovH4 := by
  have hb := h4Cov_rad_bounds
  have hs0 : (0 : CReal) ≤ sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha) :=
    sqrtOfCReal_nonneg _
  have hs1 : sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    change sqrtOfCReal _ ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  have hcos : CReal.ofRat (RatQ.ofInt 2) * (4 * cosCReal thetaCovH4 * cosCReal thetaCovH4) =
      embedZPhiPD h4CovAlpha := by
    unfold thetaCovH4
    rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 4, sqrtOfCReal_sq hb.1,
        ← CReal.mul_assoc, ← CReal.mul_assoc]
    change CReal.ofRat 2 * CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 8) * embedZPhiPD h4CovAlpha = _
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((2 : RatQ) * 4 * ((1 : RatQ) / 8)) = 1 :=
      congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul]
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hs0 hs1, hcos, fun hrat =>
    h4_cov_pi_defect (isRealPiRational_implies_isPiRationalSqZPhi (by decide) hcos hrat)⟩

/-- 41. Upgrade of `V120_classII` onto `CReal` (both nearest-neighbor angle `π/5` and half-angle `π/10`). -/
theorem V120_creal_classII :
    RealDichotomyClass (piDiv 5) thetaCovH4 .classII_packRational_covDefect ∧
    RealDichotomyClass (piDiv 10) thetaCovH4 .classII_packRational_covDefect := by
  have hc := h4_cov_creal_pi_defect
  exact ⟨⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
          hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal,
          ⟨piDiv_isRealPiRational (by decide), hc.2.2.2⟩⟩,
         ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
          hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal,
          ⟨piDiv_isRealPiRational (by decide), hc.2.2.2⟩⟩⟩

/-- Constructive `CReal` nearest-neighbor packing angle of `V_600` (`120-cell`):
    `2 cos θ = (-1 + 3φ)/2`. -/
def thetaPackV600 : CReal :=
  arccosCReal (CReal.ofRat ((1 : RatQ) / 4) * embedZPhiPD v600PackAlpha)

/-- Constructive `CReal` half-angle packing radius of `V_600` (`cos θ = √3 φ / (2√2)`,
    `2 * thetaPackHalfV600 = thetaPackV600`, matching Arm 2 cross-arm convention). -/
def thetaPackHalfV600 : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal)))

private theorem v600Pack_cos_bounds :
    CReal.ofRat (-1) ≤ CReal.ofRat ((1 : RatQ) / 4) * embedZPhiPD v600PackAlpha ∧
    CReal.ofRat ((1 : RatQ) / 4) * embedZPhiPD v600PackAlpha ≤ 1 := by
  have ha_nn : (0 : CReal) ≤ embedZPhiPD v600PackAlpha := by
    change (0 : CReal) ≤ CReal.ofRat (-1) + CReal.ofRat 3 * phiCReal
    have h3 := creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) (CReal.le_refl _)
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1)) phiCReal_ge_one
    have hadd := creal_add_le_add (CReal.le_refl (CReal.ofRat (-1))) h3
    have h2 : (0 : CReal) ≤ CReal.ofRat (-1) + CReal.ofRat 3 * CReal.ofRat 1 := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans h2 hadd
  have ha_le : embedZPhiPD v600PackAlpha ≤ CReal.ofRat ((31 : RatQ) / 8) := by
    change CReal.ofRat (-1) + CReal.ofRat 3 * phiCReal ≤ CReal.ofRat ((31 : RatQ) / 8)
    have h3 := creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) (CReal.le_refl _)
      phiCReal_nonneg phiCReal_le_thirteen_eighths
    have hadd := creal_add_le_add (CReal.le_refl (CReal.ofRat (-1))) h3
    have heq : CReal.ofRat (-1) + CReal.ofRat 3 * CReal.ofRat ((13 : RatQ) / 8) =
        CReal.ofRat ((31 : RatQ) / 8) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at hadd
  have h0q : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 4) := CReal.ofRat_le_ofRat.mpr (by decide)
  have hlo : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 4) * embedZPhiPD v600PackAlpha := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h0q (CReal.le_refl 0) ha_nn
    rwa [CReal.zero_mul] at h
  have hhi : CReal.ofRat ((1 : RatQ) / 4) * embedZPhiPD v600PackAlpha ≤ 1 := by
    have h := creal_mul_le_mul_of_nonneg h0q (CReal.le_refl _) ha_nn ha_le
    have h31 : CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat ((31 : RatQ) / 8) ≤ 1 := by
      rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans h h31
  exact ⟨CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) hlo, hhi⟩

private theorem v600PackHalf_rad_bounds :
    (0 : CReal) ≤ CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal) ∧
    CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal) ≤ 1 := by
  have h1p_nn : (0 : CReal) ≤ 1 + phiCReal :=
    creal_nonneg_add (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 1)) phiCReal_nonneg
  have h1p_le : 1 + phiCReal ≤ CReal.ofRat ((21 : RatQ) / 8) := by
    have h := creal_add_le_add (CReal.le_refl (1 : CReal)) phiCReal_le_thirteen_eighths
    have heq : (1 : CReal) + CReal.ofRat ((13 : RatQ) / 8) = CReal.ofRat ((21 : RatQ) / 8) := by
      change CReal.ofRat 1 + CReal.ofRat ((13 : RatQ) / 8) = CReal.ofRat ((21 : RatQ) / 8)
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at h
  have h0c : (0 : CReal) ≤ CReal.ofRat ((3 : RatQ) / 8) := CReal.ofRat_le_ofRat.mpr (by decide)
  have hlo : (0 : CReal) ≤ CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal) := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h0c (CReal.le_refl 0) h1p_nn
    rwa [CReal.zero_mul] at h
  have hhi : CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal) ≤ 1 := by
    have h := creal_mul_le_mul_of_nonneg h0c (CReal.le_refl _) h1p_nn h1p_le
    have h63 : CReal.ofRat ((3 : RatQ) / 8) * CReal.ofRat ((21 : RatQ) / 8) ≤ 1 := by
      rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans h h63
  exact ⟨hlo, hhi⟩

/-- 42. Upgrade of `v600_pack_pi_defect` onto `CReal`. -/
theorem v600_pack_creal_pi_defect :
    (0 : CReal) ≤ thetaPackV600 ∧ thetaPackV600 ≤ piCReal ∧
    CReal.ofRat (RatQ.ofInt 2) * (2 * cosCReal thetaPackV600) = embedZPhiPD v600PackAlpha ∧
    ¬ IsRealPiRational thetaPackV600 := by
  have hb := v600Pack_cos_bounds
  have hcos : CReal.ofRat (RatQ.ofInt 2) * (2 * cosCReal thetaPackV600) =
      embedZPhiPD v600PackAlpha := by
    unfold thetaPackV600
    rw [cosCReal_arccosCReal hb.1 hb.2, ← CReal.mul_assoc, ← CReal.mul_assoc]
    change CReal.ofRat 2 * CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 4) *
      embedZPhiPD v600PackAlpha = _
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((2 : RatQ) * 2 * ((1 : RatQ) / 4)) = 1 :=
      congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul]
  refine ⟨arccosCReal_nonneg _, arccosCReal_le_pi hb.1 hb.2, hcos, fun hrat =>
    v600_pack_pi_defect (isRealPiRational_implies_isPiRationalZPhi (by decide) hcos hrat)⟩

/-- Exact link between `thetaPackHalfV600` (Arm 2 half-angle packing radius) and `thetaPackV600`. -/
theorem two_mul_thetaPackHalfV600_eq :
    (0 : CReal) ≤ thetaPackHalfV600 ∧ thetaPackHalfV600 ≤ piHalf ∧
    2 * thetaPackHalfV600 = thetaPackV600 ∧
    ¬ IsRealPiRational thetaPackHalfV600 := by
  have hb := v600PackHalf_rad_bounds
  have hs0 : (0 : CReal) ≤ sqrtOfCReal (CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal)) :=
    sqrtOfCReal_nonneg _
  have hs1 : sqrtOfCReal (CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal)) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    change sqrtOfCReal _ ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  have h0 : (0 : CReal) ≤ thetaPackHalfV600 := arccosHalfCReal_nonneg _
  have hh : thetaPackHalfV600 ≤ piHalf := arccosHalfCReal_le_piHalf hs0 hs1
  have h2_0 : (0 : CReal) ≤ 2 * thetaPackHalfV600 := by
    rw [creal_two_mul]; have h := creal_add_le_add h0 h0; rwa [CReal.zero_add] at h
  have h2_pi : 2 * thetaPackHalfV600 ≤ piCReal := by
    rw [creal_two_mul]; exact creal_add_le_add hh hh
  have hv := v600_pack_creal_pi_defect
  have hcos_eq : cosCReal (2 * thetaPackHalfV600) = cosCReal thetaPackV600 := by
    apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 4)
    have hL : CReal.ofRat 4 * cosCReal (2 * thetaPackHalfV600) =
        embedZPhiPD v600PackAlpha := by
      rw [creal_two_mul thetaPackHalfV600, cosCReal_double, CReal.mul_sub, CReal.mul_one]
      have h8 : CReal.ofRat 4 * (2 * cosCReal thetaPackHalfV600 * cosCReal thetaPackHalfV600) =
          CReal.ofRat 3 * (1 + phiCReal) := by
        unfold thetaPackHalfV600
        rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 2, sqrtOfCReal_sq hb.1,
            ← CReal.mul_assoc, ← CReal.mul_assoc]
        change CReal.ofRat 4 * CReal.ofRat 2 * CReal.ofRat ((3 : RatQ) / 8) * (1 + phiCReal) = _
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
        have h3 : CReal.ofRat ((4 : RatQ) * 2 * ((3 : RatQ) / 8)) = CReal.ofRat 3 :=
          congrArg CReal.ofRat (by decide)
        rw [h3]
      rw [h8]
      change CReal.ofRat 3 * (1 + phiCReal) - CReal.ofRat 4 =
        CReal.ofRat (-1) + CReal.ofRat 3 * phiCReal
      rw [CReal.mul_add, CReal.mul_one, CReal.sub_eq_add_neg,
          CReal.add_comm (CReal.ofRat 3) (CReal.ofRat 3 * phiCReal),
          CReal.add_assoc, CReal.add_comm (CReal.ofRat 3 * phiCReal)]
      have hm1 : CReal.ofRat 3 + -CReal.ofRat 4 = CReal.ofRat (-1) := by
        rw [← CReal.ofRat_neg, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [hm1]
    have hR : CReal.ofRat 4 * cosCReal thetaPackV600 = embedZPhiPD v600PackAlpha := by
      have h := hv.2.2.1
      rw [← CReal.mul_assoc] at h
      have h4 : CReal.ofRat (RatQ.ofInt 2) * (2 : CReal) = CReal.ofRat 4 := by
        change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rwa [h4] at h
    rw [hL, hR]
  have heq : 2 * thetaPackHalfV600 = thetaPackV600 :=
    cosCReal_inj_on_0_pi h2_0 h2_pi hv.1 hv.2.1 hcos_eq
  refine ⟨h0, hh, heq, fun hrat => ?_⟩
  have hrat2 := isRealPiRational_two_mul_of hrat
  rw [heq] at hrat2
  exact hv.2.2.2 hrat2

/-- 43. Upgrade of `V600_classIII` onto `CReal`. -/
theorem V600_creal_classIII :
    RealDichotomyClass thetaPackV600 thetaCovH4 .classIII_dualDefect ∧
    RealDichotomyClass thetaPackHalfV600 thetaCovH4 .classIII_dualDefect := by
  have hp := v600_pack_creal_pi_defect
  have hph := two_mul_thetaPackHalfV600_eq
  have hc := h4_cov_creal_pi_defect
  exact ⟨⟨hp.1, hp.2.1, hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal, ⟨hp.2.2.2, hc.2.2.2⟩⟩,
         ⟨hph.1, CReal.le_trans hph.2.1 piHalf_le_piCReal,
          hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal, ⟨hph.2.2.2, hc.2.2.2⟩⟩⟩

/-- Exact inverse of `v720CovRecip` scaled by its norm `151` in `Z[phi, sqrt 2]`:
    `v720CovRecip * v720CovInvScaled = 151`, so `cos²(thetaCovV720) = embed(v720CovInvScaled)/604`. -/
def v720CovInvScaled : ZPhiSqrt2 := ⟨⟨96, 121⟩, ⟨57, 86⟩⟩

theorem v720CovRecip_mul_inv :
    v720CovRecip * v720CovInvScaled = ZPhiSqrt2.ofInt 151 := rfl

/-- Constructive `CReal` covering angle for `V_720 = V_120 ∪ V_600` on `S^3`. -/
def thetaCovV720 : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled))

private theorem v720Cov_rad_bounds :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled ∧
    CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled ≤ 1 := by
  have h1_nn : (0 : CReal) ≤ embedZPhi (96, 121) :=
    creal_nonneg_add (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 96))
      (creal_nonneg_mul (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 121)) phiCReal_nonneg)
  have h2_nn : (0 : CReal) ≤ embedZPhi (57, 86) :=
    creal_nonneg_add (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 57))
      (creal_nonneg_mul (creal_nonneg_ofRat (by decide : (0 : RatQ) ≤ 86)) phiCReal_nonneg)
  have h1_le : embedZPhi (96, 121) ≤ CReal.ofRat ((2341 : RatQ) / 8) := by
    change CReal.ofRat 96 + CReal.ofRat 121 * phiCReal ≤ CReal.ofRat ((2341 : RatQ) / 8)
    have hm := creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 121)) (CReal.le_refl _)
      phiCReal_nonneg phiCReal_le_thirteen_eighths
    have ha := creal_add_le_add (CReal.le_refl (CReal.ofRat 96)) hm
    have heq : CReal.ofRat 96 + CReal.ofRat 121 * CReal.ofRat ((13 : RatQ) / 8) =
        CReal.ofRat ((2341 : RatQ) / 8) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at ha
  have h2_le : embedZPhi (57, 86) ≤ CReal.ofRat ((1574 : RatQ) / 8) := by
    change CReal.ofRat 57 + CReal.ofRat 86 * phiCReal ≤ CReal.ofRat ((1574 : RatQ) / 8)
    have hm := creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 86)) (CReal.le_refl _)
      phiCReal_nonneg phiCReal_le_thirteen_eighths
    have ha := creal_add_le_add (CReal.le_refl (CReal.ofRat 57)) hm
    have heq : CReal.ofRat 57 + CReal.ofRat 86 * CReal.ofRat ((13 : RatQ) / 8) =
        CReal.ofRat ((1574 : RatQ) / 8) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at ha
  have hs_nn : (0 : CReal) ≤ embedZPhiSqrt2PD v720CovInvScaled := by
    change (0 : CReal) ≤ embedZPhi (96, 121) + embedZPhi (57, 86) * sqrt2CReal
    have hm := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h2_nn (CReal.le_refl 0) sqrt2CReal_nonneg
    rw [CReal.zero_mul] at hm
    have ha := creal_add_le_add h1_nn hm
    rwa [CReal.zero_add] at ha
  have hs_le : embedZPhiSqrt2PD v720CovInvScaled ≤ CReal.ofRat 604 := by
    change embedZPhi (96, 121) + embedZPhi (57, 86) * sqrt2CReal ≤ CReal.ofRat 604
    have hm := creal_mul_le_mul_of_nonneg h2_nn h2_le sqrt2CReal_nonneg sqrt2CReal_le_three_halves
    have ha := creal_add_le_add h1_le hm
    have hnum : CReal.ofRat ((2341 : RatQ) / 8) +
        CReal.ofRat ((1574 : RatQ) / 8) * CReal.ofRat ((3 : RatQ) / 2) ≤ CReal.ofRat 604 := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact CReal.le_trans ha hnum
  have h0c : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 604) := CReal.ofRat_le_ofRat.mpr (by decide)
  have hlo : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h0c (CReal.le_refl 0) hs_nn
    rwa [CReal.zero_mul] at h
  have hhi : CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled ≤ 1 := by
    have h := creal_mul_le_mul_of_nonneg h0c (CReal.le_refl _) hs_nn hs_le
    have h1 : CReal.ofRat ((1 : RatQ) / 604) * CReal.ofRat 604 = 1 := by
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rwa [h1] at h
  exact ⟨hlo, hhi⟩

/-- 44. Upgrade of `v720_cov_pi_defect` onto `CReal`. -/
theorem v720_cov_creal_pi_defect :
    (0 : CReal) ≤ thetaCovV720 ∧ thetaCovV720 ≤ piHalf ∧
    embedZPhiSqrt2PD v720CovRecip * (4 * cosCReal thetaCovV720 * cosCReal thetaCovV720) = 1 ∧
    ¬ IsRealPiRational thetaCovV720 := by
  have hb := v720Cov_rad_bounds
  have hs0 : (0 : CReal) ≤
      sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled) :=
    sqrtOfCReal_nonneg _
  have hs1 :
      sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    change sqrtOfCReal _ ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  have hcos : embedZPhiSqrt2PD v720CovRecip *
      (4 * cosCReal thetaCovV720 * cosCReal thetaCovV720) = 1 := by
    unfold thetaCovV720
    rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 4, sqrtOfCReal_sq hb.1]
    have h4604 : (4 : CReal) * (CReal.ofRat ((1 : RatQ) / 604) * embedZPhiSqrt2PD v720CovInvScaled) =
        CReal.ofRat ((1 : RatQ) / 151) * embedZPhiSqrt2PD v720CovInvScaled := by
      rw [← CReal.mul_assoc]
      change CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 604) * _ = _
      rw [← CReal.ofRat_mul]
      have h : CReal.ofRat ((4 : RatQ) * ((1 : RatQ) / 604)) = CReal.ofRat ((1 : RatQ) / 151) :=
        congrArg CReal.ofRat (by decide)
      rw [h]
    rw [h4604, CReal.mul_left_comm, ← embedZPhiSqrt2PD_mul, v720CovRecip_mul_inv,
        embedZPhiSqrt2PD_ofInt]
    change CReal.ofRat ((1 : RatQ) / 151) * CReal.ofRat 151 = CReal.ofRat 1
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hs0 hs1, hcos, fun hrat =>
    v720_cov_pi_defect (isRealPiRational_implies_isPiRationalSqRecip hcos hrat)⟩

/-- 45. Upgrade of `V720_classIII` onto `CReal`. -/
theorem V720_creal_classIII :
    RealDichotomyClass thetaPackV600 thetaCovV720 .classIII_dualDefect ∧
    RealDichotomyClass thetaPackHalfV600 thetaCovV720 .classIII_dualDefect := by
  have hp := v600_pack_creal_pi_defect
  have hph := two_mul_thetaPackHalfV600_eq
  have hc := v720_cov_creal_pi_defect
  exact ⟨⟨hp.1, hp.2.1, hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal, ⟨hp.2.2.2, hc.2.2.2⟩⟩,
         ⟨hph.1, CReal.le_trans hph.2.1 piHalf_le_piCReal,
          hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal, ⟨hph.2.2.2, hc.2.2.2⟩⟩⟩

/-- 46. Upgrade of `all_regular_polytopes_ge3_summary` onto `CReal`. -/
theorem all_regular_polytopes_ge3_creal_summary :
    RealDichotomyClass (piDiv 2) (thetaCovCross 4 (by decide)) .classI_dualRational ∧
    RealDichotomyClass (thetaPackHypercube 4 (by decide)) (thetaCovCross 4 (by decide)) .classI_dualRational ∧
    RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
    (¬ RealDichotomyClass (thetaPackSimplex 3 (by decide)) (thetaCovSimplex 3 (by decide)) .classI_dualRational ∧
     ¬ RealDichotomyClass (piDiv 2) (thetaCovCross 3 (by decide)) .classI_dualRational ∧
     ¬ RealDichotomyClass (thetaPackHypercube 3 (by decide)) (thetaCovCross 3 (by decide)) .classI_dualRational ∧
     ¬ RealDichotomyClass thetaPackIcosa thetaCovIcosaDod .classI_dualRational ∧
     ¬ RealDichotomyClass thetaPackDodeca thetaCovIcosaDod .classI_dualRational) ∧
    RealDichotomyClass (thetaPackSimplex 4 (by decide)) (thetaCovSimplex 4 (by decide)) .classIII_dualDefect ∧
    RealDichotomyClass (piDiv 5) thetaCovH4 .classII_packRational_covDefect ∧
    RealDichotomyClass thetaPackV600 thetaCovH4 .classIII_dualDefect ∧
    (∀ (d : Nat) (hd : d ≥ 5),
      RealDichotomyClass (thetaPackSimplex d (by omega)) (thetaCovSimplex d (by omega)) .classIII_dualDefect ∧
      RealDichotomyClass (piDiv 2) (thetaCovCross d (by omega)) .classII_packRational_covDefect ∧
      RealDichotomyClass (thetaPackHypercube d (by omega)) (thetaCovCross d (by omega)) .classIII_dualDefect) :=
  ⟨sixteen_cell_creal_classI, eight_cell_creal_classI, twentyfour_cell_creal_classI,
   no_platonic_solid_is_creal_classI, five_cell_creal_classIII, V120_creal_classII.1,
   V600_creal_classIII.1,
   fun d hd => ⟨(simplex_creal_dichotomy d (by omega)).2 (by omega),
                (cross_polytope_creal_dichotomy d (by omega)).2 (Or.inr hd),
                (hypercube_creal_dichotomy d (by omega)).2 (Or.inr hd)⟩⟩

/-! ### Part 3: 9 Upgraded Theorems from `PiDichotomy/RootSystems.lean` -/

/-- 47. Upgrade of `simply_laced_pack_rational` onto `CReal`. -/
theorem simply_laced_pack_creal_rational :
    (0 : CReal) ≤ piDiv 3 ∧ piDiv 3 ≤ piCReal ∧
    IsRealPiRational (piDiv 3) ∧ 2 * cosCReal (piDiv 3) = 1 :=
  ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
   piDiv_isRealPiRational (by decide), two_mul_cosCReal_piDiv_three⟩

private theorem A_n_tcov_num_le_four_den (n : Nat) (hn : n ≥ 2) :
    A_n_tcov_num n ≤ 4 * A_n_tcov_den n := by
  unfold A_n_tcov_num A_n_tcov_den
  let h := (n + 1) / 2
  have hh1 : h ≥ 1 := by omega
  have hr1 : n + 1 - h ≥ 1 := by omega
  by_cases hn2 : n = 2
  · subst hn2; decide
  · have hh2 : h ≥ 2 := by omega
    have hr2 : n + 1 - h ≥ 2 := by omega
    have hsum : (h : Int) + ((n + 1 - h : Nat) : Int) = (n : Int) + 1 := by omega
    have hprod : 2 * ((h : Int) + ((n + 1 - h : Nat) : Int)) ≤
        4 * ((h : Int) * ((n + 1 - h : Nat) : Int)) := by
      have ha : (h : Int) ≥ 2 := by omega
      have hb : ((n + 1 - h : Nat) : Int) ≥ 2 := by omega
      have h1 : (h : Int) * ((n + 1 - h : Nat) : Int) ≥ (h : Int) * 2 :=
        Int.mul_le_mul_of_nonneg_left hb (by omega)
      have h2 : (h : Int) * ((n + 1 - h : Nat) : Int) ≥ 2 * ((n + 1 - h : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right ha (by omega)
      omega
    change 2 * ((n : Int) + 1) ≤ 4 * ((h : Int) * ((n + 1 - h : Nat) : Int))
    omega

/-- Constructive `CReal` covering angle for `A_n` root shell (`n ≥ 2`). -/
def thetaCovA (n : Nat) (hn : n ≥ 2) : CReal :=
  arccosSqRat (A_n_tcov_num n) (A_n_tcov_den n).toNat
    (by have h := A_n_tcov_den_pos n hn; omega)
    (by unfold A_n_tcov_num; omega)
    (by have hp := A_n_tcov_den_pos n hn
        have hl := A_n_tcov_num_le_four_den n hn
        have ht : ((A_n_tcov_den n).toNat : Int) = A_n_tcov_den n := by omega
        omega)

/-- 48. Upgrade of `A_n_cov_pi_rational_iff` onto `CReal`. -/
theorem A_n_cov_creal_pi_rational_iff (n : Nat) (hn : n ≥ 2) :
    IsRealPiRational (thetaCovA n hn) ↔ (n = 2 ∨ n = 3 ∨ n = 7) := by
  have hp := A_n_tcov_den_pos n hn
  have hl := A_n_tcov_num_le_four_den n hn
  have ht : ((A_n_tcov_den n).toNat : Int) = A_n_tcov_den n := by omega
  have hs := arccosSqRat_mul_spec (A_n_tcov_num n) (A_n_tcov_den n).toNat
    (by omega) (by unfold A_n_tcov_num; omega) (by omega)
  have hcos_eq : CReal.ofRat (RatQ.ofInt (A_n_tcov_den n)) *
      (4 * cosCReal (thetaCovA n hn) * cosCReal (thetaCovA n hn)) =
      CReal.ofRat (RatQ.ofInt (A_n_tcov_num n)) := by
    have hmul_eq : CReal.ofRat (RatQ.ofInt ((A_n_tcov_den n).toNat : Int)) =
        CReal.ofRat (RatQ.ofInt (A_n_tcov_den n)) :=
      congrArg (fun z => CReal.ofRat (RatQ.ofInt z)) ht
    rw [← hmul_eq]
    exact hs.2.2.2
  constructor
  · intro h
    exact (A_n_cov_pi_rational_iff n hn).mp (isRealPiRational_implies_isPiRationalSqRat hp hcos_eq h)
  · rintro (rfl | rfl | rfl)
    · have hcos1 : CReal.ofRat (RatQ.ofInt 1) *
          (4 * cosCReal (thetaCovA 2 hn) * cosCReal (thetaCovA 2 hn)) =
          CReal.ofRat (RatQ.ofInt 3) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
        have hL : CReal.ofRat 2 * (CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (thetaCovA 2 hn) * cosCReal (thetaCovA 2 hn))) =
            CReal.ofRat (RatQ.ofInt (A_n_tcov_den 2)) *
            (4 * cosCReal (thetaCovA 2 hn) * cosCReal (thetaCovA 2 hn)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL, hcos_eq]
        change CReal.ofRat 6 = CReal.ofRat 2 * CReal.ofRat 3
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos1).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · have hcos1 : CReal.ofRat (RatQ.ofInt 1) *
          (4 * cosCReal (thetaCovA 3 hn) * cosCReal (thetaCovA 3 hn)) =
          CReal.ofRat (RatQ.ofInt 2) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 4)
        have hL : CReal.ofRat 4 * (CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (thetaCovA 3 hn) * cosCReal (thetaCovA 3 hn))) =
            CReal.ofRat (RatQ.ofInt (A_n_tcov_den 3)) *
            (4 * cosCReal (thetaCovA 3 hn) * cosCReal (thetaCovA 3 hn)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL, hcos_eq]
        change CReal.ofRat 8 = CReal.ofRat 4 * CReal.ofRat 2
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos1).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · have hcos1 : CReal.ofRat (RatQ.ofInt 1) *
          (4 * cosCReal (thetaCovA 7 hn) * cosCReal (thetaCovA 7 hn)) =
          CReal.ofRat (RatQ.ofInt 1) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 16)
        have hL : CReal.ofRat 16 * (CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (thetaCovA 7 hn) * cosCReal (thetaCovA 7 hn))) =
            CReal.ofRat (RatQ.ofInt (A_n_tcov_den 7)) *
            (4 * cosCReal (thetaCovA 7 hn) * cosCReal (thetaCovA 7 hn)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL, hcos_eq]
        change CReal.ofRat 16 = CReal.ofRat 16 * CReal.ofRat 1
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos1).mpr
        ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- 49. Upgrade of `A_n_dichotomy` onto `CReal`. -/
theorem A_n_creal_dichotomy (n : Nat) (hn : n ≥ 2) :
    ((n = 2 ∨ n = 3 ∨ n = 7) →
      RealDichotomyClass (piDiv 3) (thetaCovA n hn) .classI_dualRational) ∧
    ((n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 7) →
      RealDichotomyClass (piDiv 3) (thetaCovA n hn) .classII_packRational_covDefect) := by
  have hp := simply_laced_pack_creal_rational
  have hden := A_n_tcov_den_pos n hn
  have hle := A_n_tcov_num_le_four_den n hn
  have hc := arccosSqRat_mul_spec (A_n_tcov_num n) (A_n_tcov_den n).toNat
    (by omega) (by unfold A_n_tcov_num; omega) (by omega)
  refine ⟨fun h => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1, ⟨hp.2.2.1, (A_n_cov_creal_pi_rational_iff n hn).mpr h⟩⟩,
          fun h => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1,
            ⟨hp.2.2.1, fun hc' => by have := (A_n_cov_creal_pi_rational_iff n hn).mp hc'; omega⟩⟩⟩

/-- Constructive `CReal` covering angle for `D_n` root shell (`n ≥ 3`). -/
def thetaCovD (n : Nat) (hn : n ≥ 3) : CReal :=
  arccosSqRat (D_n_tcov_num n) (D_n_tcov_den n).toNat
    (by unfold D_n_tcov_den; split <;> omega)
    (by unfold D_n_tcov_num; split <;> omega)
    (by unfold D_n_tcov_num D_n_tcov_den; split <;> omega)

/-- 50. Upgrade of `D_n_cov_pi_rational_iff` onto `CReal`. -/
theorem D_n_cov_creal_pi_rational_iff (n : Nat) (hn : n ≥ 3) :
    IsRealPiRational (thetaCovD n hn) ↔ (n = 3 ∨ n = 4 ∨ n = 8) := by
  have hp : D_n_tcov_den n > 0 := by unfold D_n_tcov_den; split <;> omega
  have ht : ((D_n_tcov_den n).toNat : Int) = D_n_tcov_den n := by omega
  have hs := arccosSqRat_mul_spec (D_n_tcov_num n) (D_n_tcov_den n).toNat
    (by omega) (by unfold D_n_tcov_num; split <;> omega)
    (by unfold D_n_tcov_num D_n_tcov_den; split <;> omega)
  have hcos_eq : CReal.ofRat (RatQ.ofInt (D_n_tcov_den n)) *
      (4 * cosCReal (thetaCovD n hn) * cosCReal (thetaCovD n hn)) =
      CReal.ofRat (RatQ.ofInt (D_n_tcov_num n)) := by
    have hmul_eq : CReal.ofRat (RatQ.ofInt ((D_n_tcov_den n).toNat : Int)) =
        CReal.ofRat (RatQ.ofInt (D_n_tcov_den n)) :=
      congrArg (fun z => CReal.ofRat (RatQ.ofInt z)) ht
    rw [← hmul_eq]
    exact hs.2.2.2
  constructor
  · intro h
    exact (D_n_cov_pi_rational_iff n hn).mp (isRealPiRational_implies_isPiRationalSqRat hp hcos_eq h)
  · rintro (rfl | rfl | rfl)
    · exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos_eq).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · have hcos1 : CReal.ofRat (RatQ.ofInt 1) *
          (4 * cosCReal (thetaCovD 4 hn) * cosCReal (thetaCovD 4 hn)) =
          CReal.ofRat (RatQ.ofInt 2) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 4)
        have hL : CReal.ofRat 4 * (CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (thetaCovD 4 hn) * cosCReal (thetaCovD 4 hn))) =
            CReal.ofRat (RatQ.ofInt (D_n_tcov_den 4)) *
            (4 * cosCReal (thetaCovD 4 hn) * cosCReal (thetaCovD 4 hn)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL, hcos_eq]
        change CReal.ofRat 8 = CReal.ofRat 4 * CReal.ofRat 2
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos1).mpr
        ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · have hcos1 : CReal.ofRat (RatQ.ofInt 1) *
          (4 * cosCReal (thetaCovD 8 hn) * cosCReal (thetaCovD 8 hn)) =
          CReal.ofRat (RatQ.ofInt 1) := by
        apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 8)
        have hL : CReal.ofRat 8 * (CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (thetaCovD 8 hn) * cosCReal (thetaCovD 8 hn))) =
            CReal.ofRat (RatQ.ofInt (D_n_tcov_den 8)) *
            (4 * cosCReal (thetaCovD 8 hn) * cosCReal (thetaCovD 8 hn)) := by
          rw [← CReal.mul_assoc]; rfl
        rw [hL, hcos_eq]
        change CReal.ofRat 8 = CReal.ofRat 8 * CReal.ofRat 1
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos1).mpr
        ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- 51. Upgrade of `D_n_dichotomy` onto `CReal`. -/
theorem D_n_creal_dichotomy (n : Nat) (hn : n ≥ 3) :
    ((n = 3 ∨ n = 4 ∨ n = 8) →
      RealDichotomyClass (piDiv 3) (thetaCovD n hn) .classI_dualRational) ∧
    ((n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 8) →
      RealDichotomyClass (piDiv 3) (thetaCovD n hn) .classII_packRational_covDefect) := by
  have hp := simply_laced_pack_creal_rational
  have hc := arccosSqRat_mul_spec (D_n_tcov_num n) (D_n_tcov_den n).toNat
    (by unfold D_n_tcov_den; split <;> omega)
    (by unfold D_n_tcov_num; split <;> omega)
    (by unfold D_n_tcov_num D_n_tcov_den; split <;> omega)
  refine ⟨fun h => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1, ⟨hp.2.2.1, (D_n_cov_creal_pi_rational_iff n hn).mpr h⟩⟩,
          fun h => ⟨hp.1, hp.2.1, hc.1, hc.2.2.1,
            ⟨hp.2.2.1, fun hc' => by have := (D_n_cov_creal_pi_rational_iff n hn).mp hc'; omega⟩⟩⟩

/-- Constructive `CReal` covering angles for `E_6`, `E_7`, and the `E_8` shallow hole. -/
def thetaCovE6 : CReal := arccosSqRat 3 2 (by decide) (by decide) (by decide)
def thetaCovE7 : CReal := arccosSqRat 4 3 (by decide) (by decide) (by decide)
def thetaShallowE8 : CReal := thetaOfRatCos 3 2 (by decide) (by decide) (by decide)

/-- 52. Upgrade of `E6_classII` onto `CReal`. -/
theorem E6_creal_classII :
    E6_tcov_num * 2 = 3 * E6_tcov_den ∧
    CReal.ofRat (RatQ.ofInt E6_tcov_den) * (4 * cosCReal thetaCovE6 * cosCReal thetaCovE6) =
      CReal.ofRat (RatQ.ofInt E6_tcov_num) ∧
    RealDichotomyClass (piDiv 3) thetaCovE6 .classII_packRational_covDefect := by
  have hc := arccosSqRat_mul_spec 3 2 (by decide) (by decide) (by decide)
  have hcert := E6_tcov_sq_from_certificates
  have hcos_cert : CReal.ofRat (RatQ.ofInt E6_tcov_den) *
      (4 * cosCReal thetaCovE6 * cosCReal thetaCovE6) = CReal.ofRat (RatQ.ofInt E6_tcov_num) := by
    have h4 : CReal.ofRat (RatQ.ofInt E6_tcov_den) =
        CReal.ofRat 2 * CReal.ofRat (RatQ.ofInt (2 : Nat)) := by
      change CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h4, CReal.mul_assoc]; unfold thetaCovE6; rw [hc.2.2.2]
    change CReal.ofRat 2 * CReal.ofRat 3 = CReal.ofRat 6
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  exact ⟨hcert.2.2.2.1, hcos_cert,
         ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide), hc.1, hc.2.2.1,
          ⟨piDiv_isRealPiRational (by decide),
           not_realPiRational_of_sq_rat_not_dvd (by decide) (by decide) hc.2.2.2⟩⟩⟩

/-- 53. Upgrade of `E7_classII` onto `CReal`. -/
theorem E7_creal_classII :
    E7_tcov_num * 3 = 4 * E7_tcov_den ∧
    CReal.ofRat (RatQ.ofInt E7_tcov_den) * (4 * cosCReal thetaCovE7 * cosCReal thetaCovE7) =
      CReal.ofRat (RatQ.ofInt E7_tcov_num) ∧
    RealDichotomyClass (piDiv 3) thetaCovE7 .classII_packRational_covDefect := by
  have hc := arccosSqRat_mul_spec 4 3 (by decide) (by decide) (by decide)
  have hcert := E7_tcov_sq_from_certificates
  exact ⟨hcert.2.2.2.1, hc.2.2.2,
         ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide), hc.1, hc.2.2.1,
          ⟨piDiv_isRealPiRational (by decide),
           not_realPiRational_of_sq_rat_not_dvd (by decide) (by decide) hc.2.2.2⟩⟩⟩

/-- 54. Upgrade of `E8_classI_with_shallow_hole_split` onto `CReal`. -/
theorem E8_creal_classI_with_shallow_hole_split :
    RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
    (0 : CReal) ≤ thetaShallowE8 ∧ thetaShallowE8 ≤ piCReal ∧
    CReal.ofRat (RatQ.ofInt 2) * (2 * cosCReal thetaShallowE8) = CReal.ofRat (RatQ.ofInt 3) ∧
    ¬ IsRealPiRational thetaShallowE8 ∧
    E8_tcov_num = 2 * E8_tcov_den ∧
    E8_shallow_num * 4 = 9 * E8_shallow_den := by
  have hs := thetaOfRatCos_spec 3 2 (by decide) (by decide) (by decide)
  have hcert := E8_tcov_sq_from_certificates
  exact ⟨cuboctahedron_creal_classI, hs.1, hs.2.1, hs.2.2,
         not_realPiRational_of_rat_not_dvd (by decide) (by decide) hs.2.2,
         hcert.2.2.2.1, hcert.2.2.2.2.2⟩

/-- 55. Upgrade of `ADE_complete_dichotomy` onto `CReal`. -/
theorem ADE_complete_creal_dichotomy :
    (∀ (n : Nat) (hn : n ≥ 2), (IsRealPiRational (thetaCovA n hn) ↔ (n = 2 ∨ n = 3 ∨ n = 7))) ∧
    (∀ (n : Nat) (hn : n ≥ 3), (IsRealPiRational (thetaCovD n hn) ↔ (n = 3 ∨ n = 4 ∨ n = 8))) ∧
    ¬ IsRealPiRational thetaCovE6 ∧
    ¬ IsRealPiRational thetaCovE7 ∧
    IsRealPiRational (piDiv 4) :=
  ⟨fun n hn => A_n_cov_creal_pi_rational_iff n hn,
   fun n hn => D_n_cov_creal_pi_rational_iff n hn,
   E6_creal_classII.2.2.2.2.2.2.2,
   E7_creal_classII.2.2.2.2.2.2.2,
   piDiv_isRealPiRational (by decide)⟩

/-! ### Part 4: 3 Upgraded Theorems from `PiDichotomy/LeechDecoupling.lean` -/

/-- 56. Upgrade of `leech_spherical_cov_pi_defect` onto `CReal`. -/
theorem leech_spherical_cov_creal_pi_defect {θ : CReal} {p q : Int}
    (hq : q > 0) (hlo : p > q) (hhi : 2 * p ≤ 3 * q)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = CReal.ofRat (RatQ.ofInt p)) :
    ¬ IsRealPiRational θ :=
  not_realPiRational_of_sq_rat_between_consec_ints (k := 1) hq (by omega) (by omega) hcos

/-- Constructive `CReal` Type-3 facet angle of `Λ_24(4)` (`4 cos² = 3/2`). -/
def thetaLeechType3 : CReal := arccosSqRat 3 2 (by decide) (by decide) (by decide)

/-- 57. Upgrade of `leech_euclidean_vs_spherical_split` onto `CReal`. -/
theorem leech_euclidean_vs_spherical_creal_split :
    RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
    ((3 : Int) < 2 * 2 ∧ ¬ IsRealPiRational thetaLeechType3) ∧
    (∀ (θ : CReal) (p q : Int),
      (0 : CReal) ≤ θ → θ ≤ piCReal →
      q > 0 → p > q → 2 * p ≤ 3 * q →
      CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = CReal.ofRat (RatQ.ofInt p) →
      RealDichotomyClass (piDiv 3) θ .classII_packRational_covDefect) :=
  ⟨cuboctahedron_creal_classI,
   ⟨by decide, E6_creal_classII.2.2.2.2.2.2.2⟩,
   fun θ p q h0 hpi hq hlo hhi hcos =>
     ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide), h0, hpi,
      ⟨piDiv_isRealPiRational (by decide), leech_spherical_cov_creal_pi_defect hq hlo hhi hcos⟩⟩⟩

/-- 58. PARTIAL UPGRADE (`PARTIALLY_UPGRADED_EXPLICIT_GEOM_HYP` explicitly) of
    `leech_conditional_spherical_pi_defect` onto `CReal`:
    - The Chebyshev/Niven algebraic rationality proxy IS unconditionally eliminated and replaced by
      `RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect` on `CReal`.
    - The classical geometric hypotheses (`hdesign`: 11-design degree-9 moment identity; `hrat`:
      facet-normal rationality `4 (c/b)^2 = pNum / q`; `hhi`: Type-3 upper bound `pNum/q ≤ 3/2`)
      are EXPLICITLY RETAINED as hypotheses and NOT claimed as unconditionally proved in Lean. -/
theorem leech_conditional_spherical_creal_pi_defect (b : Int) (hb : b > 0) (xs : List Int)
    (hne : xs.length > 0)
    (hdesign : momentL * sumCertExpanded b xs =
      (xs.length : Int) * b ^ 9 * certPolySphereExpectationScaled)
    (c : Int) (hmax : ∀ a ∈ xs, a ≤ c)
    (pNum q : Int) (hq : q > 0) (hrat : pNum * (b * b) = 4 * (c * c) * q)
    (hhi : 2 * pNum ≤ 3 * q)
    (θ_cov : CReal) (h0 : (0 : CReal) ≤ θ_cov) (hpi : θ_cov ≤ piCReal)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ_cov * cosCReal θ_cov) =
      CReal.ofRat (RatQ.ofInt pNum)) :
    RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect := by
  have hPD := leech_conditional_spherical_pi_defect b hb xs hne hdesign c hmax pNum q hq hrat hhi
  exact ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide), h0, hpi,
         ⟨piDiv_isRealPiRational (by decide), fun hr =>
           hPD.2 (isRealPiRational_implies_isPiRationalSqRat hq hcos hr)⟩⟩

/-! ### Part 5: 2 Upgraded Theorems from `PiDichotomy/UniversalTheorem.lean` -/

/-- 59. Upgrade of `universal_packing_vs_covering_pi_dichotomy` onto `CReal`. -/
theorem universal_packing_vs_covering_creal_pi_dichotomy :
    -- (1) S^1: Every regular N-gon (N >= 3) is Class I on CReal
    (∀ N : Nat, N ≥ 3 → RealDichotomyClass (2 * piDiv N) (piDiv N) .classI_dualRational) ∧
    -- (2) S^2: All 5 Platonic solids fail Class I; Cuboctahedron (A_3) is Class I
    (RealDichotomyClass (thetaPackSimplex 3 (by decide)) (thetaCovSimplex 3 (by decide)) .classIII_dualDefect ∧
     RealDichotomyClass (piDiv 2) (thetaCovCross 3 (by decide)) .classII_packRational_covDefect ∧
     RealDichotomyClass (thetaPackHypercube 3 (by decide)) (thetaCovCross 3 (by decide)) .classIII_dualDefect ∧
     RealDichotomyClass thetaPackIcosa thetaCovIcosaDod .classIII_dualDefect ∧
     RealDichotomyClass thetaPackDodeca thetaCovIcosaDod .classIII_dualDefect ∧
     RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational) ∧
    -- (3) S^3: 16-cell, 8-cell, 24-cell Class I; A_4, V_120 Class II; 5-cell, V_600, V_720 Class III
    (RealDichotomyClass (piDiv 2) (thetaCovCross 4 (by decide)) .classI_dualRational ∧
     RealDichotomyClass (thetaPackHypercube 4 (by decide)) (thetaCovCross 4 (by decide)) .classI_dualRational ∧
     RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
     RealDichotomyClass (piDiv 3) thetaCovA4 .classII_packRational_covDefect ∧
     RealDichotomyClass (piDiv 5) thetaCovH4 .classII_packRational_covDefect ∧
     RealDichotomyClass (thetaPackSimplex 4 (by decide)) (thetaCovSimplex 4 (by decide)) .classIII_dualDefect ∧
     RealDichotomyClass thetaPackV600 thetaCovH4 .classIII_dualDefect ∧
     RealDichotomyClass thetaPackV600 thetaCovV720 .classIII_dualDefect) ∧
    -- (4) Infinite regular families in all d >= 5
    (∀ (d : Nat) (hd : d ≥ 5),
      RealDichotomyClass (thetaPackSimplex d (by omega)) (thetaCovSimplex d (by omega)) .classIII_dualDefect ∧
      RealDichotomyClass (piDiv 2) (thetaCovCross d (by omega)) .classII_packRational_covDefect ∧
      RealDichotomyClass (thetaPackHypercube d (by omega)) (thetaCovCross d (by omega)) .classIII_dualDefect) ∧
    -- (5) Complete ADE simply-laced root-shell classification + E_8 shallow-hole split
    ((∀ (n : Nat) (hn : n ≥ 2), (IsRealPiRational (thetaCovA n hn) ↔ (n = 2 ∨ n = 3 ∨ n = 7))) ∧
     (∀ (n : Nat) (hn : n ≥ 3), (IsRealPiRational (thetaCovD n hn) ↔ (n = 3 ∨ n = 4 ∨ n = 8))) ∧
     RealDichotomyClass (piDiv 3) thetaCovE6 .classII_packRational_covDefect ∧
     RealDichotomyClass (piDiv 3) thetaCovE7 .classII_packRational_covDefect ∧
     RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
     ¬ IsRealPiRational thetaShallowE8) ∧
    -- (6) Leech Lambda_24 Euclidean deep-hole vs spherical rational trap
    (RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
     (∀ (θ : CReal) (p q : Int), (0 : CReal) ≤ θ → θ ≤ piCReal →
       q > 0 → p > q → 2 * p ≤ 3 * q →
       CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = CReal.ofRat (RatQ.ofInt p) →
       RealDichotomyClass (piDiv 3) θ .classII_packRational_covDefect)) ∧
    -- (7) Galois-conjugate |sigma(t)| > 2 obstruction witnesses on CReal
    (¬ IsRealPiRational thetaMonicDeg2 ∧ ¬ IsRealPiRational thetaMonicDeg4) :=
  ⟨regular_ngon_creal_classI,
   ⟨tetrahedron_creal_classIII, octahedron_creal_classII, cube_creal_classIII,
    icosahedron_creal_classIII, dodecahedron_creal_classIII, cuboctahedron_creal_classI⟩,
   ⟨sixteen_cell_creal_classI, eight_cell_creal_classI, twentyfour_cell_creal_classI,
    A4_shell_creal_classII, V120_creal_classII.1, five_cell_creal_classIII,
    V600_creal_classIII.1, V720_creal_classIII.1⟩,
   all_regular_polytopes_ge3_creal_summary.2.2.2.2.2.2.2,
   ⟨ADE_complete_creal_dichotomy.1, ADE_complete_creal_dichotomy.2.1,
    E6_creal_classII.2.2, E7_creal_classII.2.2,
    E8_creal_classI_with_shallow_hole_split.1,
    E8_creal_classI_with_shallow_hole_split.2.2.2.2.1⟩,
   ⟨leech_euclidean_vs_spherical_creal_split.1, leech_euclidean_vs_spherical_creal_split.2.2⟩,
   ⟨monicDeg2Witness_creal_pi_defect.2.2.2, monicDeg4Witness_creal_pi_defect.2.2.2⟩⟩

/-- 60. Upgrade of `nonvacuity_pi_dichotomy` onto `CReal`. -/
theorem nonvacuity_creal_pi_dichotomy :
    IsRealPiRational (piDiv 3) ∧ ¬ IsRealPiRational (thetaPackHypercube 3 (by decide)) ∧
    IsRealPiRational (piDiv 4) ∧ ¬ IsRealPiRational thetaCovE6 ∧
    IsRealPiRational (piDiv 5) ∧ ¬ IsRealPiRational thetaPackV600 ∧
    ¬ IsRealPiRational thetaCovIcosaDod ∧
    ¬ IsRealPiRational thetaCovH4 ∧
    ¬ IsRealPiRational thetaCovV720 ∧
    matEntry invE6Scaled3 0 0 = 4 ∧ matEntry invE7Scaled2 6 6 = 3 ∧
    matEntry invE8 0 0 = 4 ∧ matEntry invE8 1 1 = 8 ∧
    checkScaledInverse cartanE6 invE6Scaled3 6 3 = true ∧
    checkScaledInverse cartanE8 invE8 8 1 = true ∧
    checkScaledInverse cartanE8 (invE8.set 0 [5, 5, 7, 10, 8, 6, 4, 2]) 8 1 = false ∧
    dotList leechShellVec leechType3Vec = 24 ∧
    certPolySphereExpectationScaled = 1280 :=
  ⟨piDiv_isRealPiRational (by decide), cube_creal_classIII.2.2.2.2.1,
   piDiv_isRealPiRational (by decide), E6_creal_classII.2.2.2.2.2.2.2,
   piDiv_isRealPiRational (by decide), v600_pack_creal_pi_defect.2.2.2,
   icosaDod_cov_creal_pi_defect.2.2.2, h4_cov_creal_pi_defect.2.2.2,
   v720_cov_creal_pi_defect.2.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CoxeterPiDichotomy.PiDichotomyUpgrade
