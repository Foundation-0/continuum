-- SPDX-License-Identifier: MIT
import LatticeIsotropy.ZPhi
import LatticeIsotropy.ChebyshevObstruction

/-!
# Part A: Exact 600-Cell `V120` Geometry, Packing Identities, and Algebraic Chebyshev Obstructions

Pure `Init` Lean 4.36.0 (`[propext, Quot.sound]` ONLY; zero Mathlib, zero `Classical.choice`).

Constructs the exact 120 vertices of `2 * V120` in `Z[phi]^4` (squared norm `= 4`), and proves
purely algebraically (the constructive real `CReal` / `arccosCReal` / Niven bridge lives in
`SchurLatticeUpgrade.LatticeUpgrade`):
1. Exact cardinality `120`, duplicate-freeness (`Nodup`), and uniform norm^2 = `4`.
2. Full binary icosahedral group `2I` orthogonal transitivity via the 2 generators `g1, g2`:
   both act as exact orthogonal bijections on `2 * V120` generating all 120 vertices from `e0`.
3. Exact nearest-neighbor inner product bound `<u, v> <= 2*phi` (squared ratio `cos^2 = phi^2/4`)
   for ALL distinct pairs `u != v` in `2 * V120`, with exact kissing degree `12` at EVERY vertex.
4. Exact packing Chebyshev identities at `phi`:
   - `C_5(phi) = -2`, `C_10(phi) = 2`, `phi^2 - phi - 1 = 0`,
   - `uSq = 2 + phi` obeys `uSq^2 - 5*uSq + 5 = 0`.
5. Explicit single regular tetrahedral cell `{tetV1, tetV2, tetV3, tetV4} ⊂ 2*V120` and its
   unnormalized circumcenter `tetSum`:
   - Exact cleared squared-cosine ratio `(2 + 3*phi)/8` at `tetSum`,
   - Single-circumcenter Voronoi optimality over ALL 120 vertices (`<tetSum, v> <= <tetSum, tetV1>`,
     with exactly 4 ties; global `S^3` Delaunay-cell equivalence is external classical Coxeter theory),
   - Strict algebraic gap `2*(2 + phi) - (2 + 3*phi) = 2 - phi > 0`,
   - Exact annihilating quadratic `4y^2 + 2y - 11 = 0` at `v120CovDoubleNum / 2`,
   - Exact algebraic complementarity identities linking the `V120` covering and `V600` packing
     cleared numerators (upgraded to `CReal` `arccosCReal` complementarity in `SchurLatticeUpgrade`),
   - Combined with `ChebyshevObstruction`: exact algebraic Chebyshev mod-2 and Gauss-Lemma
     non-integrality obstructions for `v120CovDoubleNum / 2`.
-/

namespace LatticeIsotropy

/-! ## Explicit Construction of `2 * V120 ⊂ Z[phi]^4` -/

def v120Axes : List Vec4ZPhi :=
  let t : ZPhi := ZPhi.ofInt 2
  let nt : ZPhi := ZPhi.ofInt (-2)
  [ ⟨t, 0, 0, 0⟩, ⟨nt, 0, 0, 0⟩,
    ⟨0, t, 0, 0⟩, ⟨0, nt, 0, 0⟩,
    ⟨0, 0, t, 0⟩, ⟨0, 0, nt, 0⟩,
    ⟨0, 0, 0, t⟩, ⟨0, 0, 0, nt⟩ ]

def v120Halfs : List Vec4ZPhi :=
  let signs : List ZPhi := [1, -1]
  signs.flatMap fun s0 =>
    signs.flatMap fun s1 =>
      signs.flatMap fun s2 =>
        signs.map fun s3 => ⟨s0, s1, s2, s3⟩

/-- All 12 even permutations of `(a, b, c, d)`. -/
def evenPerms4 (a b c d : ZPhi) : List Vec4ZPhi :=
  [ ⟨a, b, c, d⟩, ⟨a, c, d, b⟩, ⟨a, d, b, c⟩,
    ⟨b, a, d, c⟩, ⟨b, c, a, d⟩, ⟨b, d, c, a⟩,
    ⟨c, a, b, d⟩, ⟨c, b, d, a⟩, ⟨c, d, a, b⟩,
    ⟨d, a, c, b⟩, ⟨d, b, a, c⟩, ⟨d, c, b, a⟩ ]

def v120Golden : List Vec4ZPhi :=
  let signs : List ZPhi := [1, -1]
  signs.flatMap fun s0 =>
    signs.flatMap fun s1 =>
      signs.flatMap fun s2 =>
        evenPerms4 (s0 * ZPhi.phi) (s1 * 1) (s2 * ZPhi.phiInv) 0

/-- Complete list of the 120 vertices of `2 * V120` in `Z[phi]^4`. -/
def v120Cleared : List Vec4ZPhi :=
  v120Axes ++ v120Halfs ++ v120Golden

/-- Decidable `List.Nodup` check for `DecidableEq`. -/
def listNoDup {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && listNoDup xs

theorem listNoDup_sound {α : Type} [DecidableEq α] :
    ∀ L : List α, listNoDup L = true → L.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNoDup_sound xs h.2⟩
    intro hmem
    have : xs.contains x = true := List.elem_eq_true_of_mem hmem
    rw [this] at h; exact Bool.false_ne_true h.1.symm

theorem v120_card_120 : v120Cleared.length = 120 := by decide

theorem v120_nodup : v120Cleared.Nodup :=
  listNoDup_sound v120Cleared (by decide)

private theorem all_true_iff_mem {α : Type} (p : α → Bool) (L : List α) :
    L.all p = true → ∀ x ∈ L, p x = true := fun h x hx => List.all_eq_true.mp h x hx

theorem v120_unit_norm_cleared :
    ∀ v ∈ v120Cleared, Vec4ZPhi.normSq v = ZPhi.ofInt 4 := by
  have h : v120Cleared.all (fun v => decide (Vec4ZPhi.normSq v = ZPhi.ofInt 4)) = true := by decide
  intro v hv
  exact of_decide_eq_true (all_true_iff_mem _ _ h v hv)

/-! ## Binary Icosahedral Group `2I` Orthogonal Transitivity -/

/-- Raw quaternion multiplication in `Z[phi]^4`. -/
def qMul (u v : Vec4ZPhi) : Vec4ZPhi :=
  ⟨u.x0 * v.x0 - u.x1 * v.x1 - u.x2 * v.x2 - u.x3 * v.x3,
   u.x0 * v.x1 + u.x1 * v.x0 + u.x2 * v.x3 - u.x3 * v.x2,
   u.x0 * v.x2 - u.x1 * v.x3 + u.x2 * v.x0 + u.x3 * v.x1,
   u.x0 * v.x3 + u.x1 * v.x2 - u.x2 * v.x1 + u.x3 * v.x0⟩

def zphiHalf (x : ZPhi) : ZPhi := ⟨x.a / 2, x.b / 2⟩

/-- Scaled quaternion product `(u * v) / 2` preserving `2 * V120`. -/
def qMulHalf (u v : Vec4ZPhi) : Vec4ZPhi :=
  let w := qMul u v
  ⟨zphiHalf w.x0, zphiHalf w.x1, zphiHalf w.x2, zphiHalf w.x3⟩

def qConj (u : Vec4ZPhi) : Vec4ZPhi := ⟨u.x0, -u.x1, -u.x2, -u.x3⟩

/-- Universal quaternion inner-product scaling identity: `<g*u, g*v> = ||g||^2 * <u, v>`. -/
theorem qMul_dot_isometry (g u v : Vec4ZPhi) :
    Vec4ZPhi.dot (qMul g u) (qMul g v) = Vec4ZPhi.normSq g * Vec4ZPhi.dot u v := by
  -- Expand each of the 4 terms using ZPhi ring axioms
  simp only [qMul, Vec4ZPhi.dot, Vec4ZPhi.normSq]
  -- Prove via coordinate-free ZPhi polynomial expansion:
  -- Notice each coordinate of (g*u) is linear in g and u, and cross terms cancel identically!
  have h1 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ZPhi,
      (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * (a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3) +
      (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * (a0 * c1 + a1 * c0 + a2 * c3 - a3 * c2) +
      (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * (a0 * c2 - a1 * c3 + a2 * c0 + a3 * c1) +
      (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * (a0 * c3 + a1 * c2 - a2 * c1 + a3 * c0) =
      (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * c0 + b1 * c1 + b2 * c2 + b3 * c3) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
    -- Expand all products over ZPhi into sums of monomials and match by ac_rfl + cancellation!
    have e0 : (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * (a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3) =
        (a0 * a0 * (b0 * c0) + a1 * a1 * (b1 * c1) + a2 * a2 * (b2 * c2) + a3 * a3 * (b3 * c3)) +
        (-(a0 * a1 * (b0 * c1 + b1 * c0)) + -(a0 * a2 * (b0 * c2 + b2 * c0)) + -(a0 * a3 * (b0 * c3 + b3 * c0)) +
         a1 * a2 * (b1 * c2 + b2 * c1) + a1 * a3 * (b1 * c3 + b3 * c1) + a2 * a3 * (b2 * c3 + b3 * c2)) := by
      simp only [ZPhi.left_distrib, ZPhi.right_distrib,
                 ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.neg_neg, ZPhi.mul_neg, ZPhi.neg_mul]
      have m00 : a0 * b0 * (a0 * c0) = a0 * a0 * (b0 * c0) := by ac_rfl
      have m11 : a1 * b1 * (a1 * c1) = a1 * a1 * (b1 * c1) := by ac_rfl
      have m22 : a2 * b2 * (a2 * c2) = a2 * a2 * (b2 * c2) := by ac_rfl
      have m33 : a3 * b3 * (a3 * c3) = a3 * a3 * (b3 * c3) := by ac_rfl
      have m01 : a0 * b0 * (a1 * c1) = a0 * a1 * (b0 * c1) := by ac_rfl
      have m10 : a1 * b1 * (a0 * c0) = a0 * a1 * (b1 * c0) := by ac_rfl
      have m02 : a0 * b0 * (a2 * c2) = a0 * a2 * (b0 * c2) := by ac_rfl
      have m20 : a2 * b2 * (a0 * c0) = a0 * a2 * (b2 * c0) := by ac_rfl
      have m03 : a0 * b0 * (a3 * c3) = a0 * a3 * (b0 * c3) := by ac_rfl
      have m30 : a3 * b3 * (a0 * c0) = a0 * a3 * (b3 * c0) := by ac_rfl
      have m12 : a1 * b1 * (a2 * c2) = a1 * a2 * (b1 * c2) := by ac_rfl
      have m21 : a2 * b2 * (a1 * c1) = a1 * a2 * (b2 * c1) := by ac_rfl
      have m13 : a1 * b1 * (a3 * c3) = a1 * a3 * (b1 * c3) := by ac_rfl
      have m31 : a3 * b3 * (a1 * c1) = a1 * a3 * (b3 * c1) := by ac_rfl
      have m23 : a2 * b2 * (a3 * c3) = a2 * a3 * (b2 * c3) := by ac_rfl
      have m32 : a3 * b3 * (a2 * c2) = a2 * a3 * (b3 * c2) := by ac_rfl
      rw [m00, m11, m22, m33, m01, m10, m02, m20, m03, m30, m12, m21, m13, m31, m23, m32]; ac_rfl
    have e1 : (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * (a0 * c1 + a1 * c0 + a2 * c3 - a3 * c2) =
        (a0 * a0 * (b1 * c1) + a1 * a1 * (b0 * c0) + a2 * a2 * (b3 * c3) + a3 * a3 * (b2 * c2)) +
        (a0 * a1 * (b0 * c1 + b1 * c0) + a0 * a2 * (b1 * c3 + b3 * c1) + -(a0 * a3 * (b1 * c2 + b2 * c1)) +
         a1 * a2 * (b0 * c3 + b3 * c0) + -(a1 * a3 * (b0 * c2 + b2 * c0)) + -(a2 * a3 * (b2 * c3 + b3 * c2))) := by
      simp only [ZPhi.left_distrib, ZPhi.right_distrib,
                 ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.neg_neg, ZPhi.mul_neg, ZPhi.neg_mul]
      have m00 : a0 * b1 * (a0 * c1) = a0 * a0 * (b1 * c1) := by ac_rfl
      have m11 : a1 * b0 * (a1 * c0) = a1 * a1 * (b0 * c0) := by ac_rfl
      have m22 : a2 * b3 * (a2 * c3) = a2 * a2 * (b3 * c3) := by ac_rfl
      have m33 : a3 * b2 * (a3 * c2) = a3 * a3 * (b2 * c2) := by ac_rfl
      have m01 : a0 * b1 * (a1 * c0) = a0 * a1 * (b1 * c0) := by ac_rfl
      have m10 : a1 * b0 * (a0 * c1) = a0 * a1 * (b0 * c1) := by ac_rfl
      have m02 : a0 * b1 * (a2 * c3) = a0 * a2 * (b1 * c3) := by ac_rfl
      have m20 : a2 * b3 * (a0 * c1) = a0 * a2 * (b3 * c1) := by ac_rfl
      have m03 : a0 * b1 * (a3 * c2) = a0 * a3 * (b1 * c2) := by ac_rfl
      have m30 : a3 * b2 * (a0 * c1) = a0 * a3 * (b2 * c1) := by ac_rfl
      have m12 : a1 * b0 * (a2 * c3) = a1 * a2 * (b0 * c3) := by ac_rfl
      have m21 : a2 * b3 * (a1 * c0) = a1 * a2 * (b3 * c0) := by ac_rfl
      have m13 : a1 * b0 * (a3 * c2) = a1 * a3 * (b0 * c2) := by ac_rfl
      have m31 : a3 * b2 * (a1 * c0) = a1 * a3 * (b2 * c0) := by ac_rfl
      have m23 : a2 * b3 * (a3 * c2) = a2 * a3 * (b3 * c2) := by ac_rfl
      have m32 : a3 * b2 * (a2 * c3) = a2 * a3 * (b2 * c3) := by ac_rfl
      rw [m00, m11, m22, m33, m01, m10, m02, m20, m03, m30, m12, m21, m13, m31, m23, m32]; ac_rfl
    have e2 : (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * (a0 * c2 - a1 * c3 + a2 * c0 + a3 * c1) =
        (a0 * a0 * (b2 * c2) + a1 * a1 * (b3 * c3) + a2 * a2 * (b0 * c0) + a3 * a3 * (b1 * c1)) +
        (-(a0 * a1 * (b2 * c3 + b3 * c2)) + a0 * a2 * (b0 * c2 + b2 * c0) + a0 * a3 * (b1 * c2 + b2 * c1) +
         -(a1 * a2 * (b0 * c3 + b3 * c0)) + -(a1 * a3 * (b1 * c3 + b3 * c1)) + a2 * a3 * (b0 * c1 + b1 * c0)) := by
      simp only [ZPhi.left_distrib, ZPhi.right_distrib,
                 ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.neg_neg, ZPhi.mul_neg, ZPhi.neg_mul]
      have m00 : a0 * b2 * (a0 * c2) = a0 * a0 * (b2 * c2) := by ac_rfl
      have m11 : a1 * b3 * (a1 * c3) = a1 * a1 * (b3 * c3) := by ac_rfl
      have m22 : a2 * b0 * (a2 * c0) = a2 * a2 * (b0 * c0) := by ac_rfl
      have m33 : a3 * b1 * (a3 * c1) = a3 * a3 * (b1 * c1) := by ac_rfl
      have m01 : a0 * b2 * (a1 * c3) = a0 * a1 * (b2 * c3) := by ac_rfl
      have m10 : a1 * b3 * (a0 * c2) = a0 * a1 * (b3 * c2) := by ac_rfl
      have m02 : a0 * b2 * (a2 * c0) = a0 * a2 * (b2 * c0) := by ac_rfl
      have m20 : a2 * b0 * (a0 * c2) = a0 * a2 * (b0 * c2) := by ac_rfl
      have m03 : a0 * b2 * (a3 * c1) = a0 * a3 * (b2 * c1) := by ac_rfl
      have m30 : a3 * b1 * (a0 * c2) = a0 * a3 * (b1 * c2) := by ac_rfl
      have m12 : a1 * b3 * (a2 * c0) = a1 * a2 * (b3 * c0) := by ac_rfl
      have m21 : a2 * b0 * (a1 * c3) = a1 * a2 * (b0 * c3) := by ac_rfl
      have m13 : a1 * b3 * (a3 * c1) = a1 * a3 * (b3 * c1) := by ac_rfl
      have m31 : a3 * b1 * (a1 * c3) = a1 * a3 * (b1 * c3) := by ac_rfl
      have m23 : a2 * b0 * (a3 * c1) = a2 * a3 * (b0 * c1) := by ac_rfl
      have m32 : a3 * b1 * (a2 * c0) = a2 * a3 * (b1 * c0) := by ac_rfl
      rw [m00, m11, m22, m33, m01, m10, m02, m20, m03, m30, m12, m21, m13, m31, m23, m32]; ac_rfl
    have e3 : (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * (a0 * c3 + a1 * c2 - a2 * c1 + a3 * c0) =
        (a0 * a0 * (b3 * c3) + a1 * a1 * (b2 * c2) + a2 * a2 * (b1 * c1) + a3 * a3 * (b0 * c0)) +
        (a0 * a1 * (b2 * c3 + b3 * c2) + -(a0 * a2 * (b1 * c3 + b3 * c1)) + a0 * a3 * (b0 * c3 + b3 * c0) +
         -(a1 * a2 * (b1 * c2 + b2 * c1)) + a1 * a3 * (b0 * c2 + b2 * c0) + -(a2 * a3 * (b0 * c1 + b1 * c0))) := by
      simp only [ZPhi.left_distrib, ZPhi.right_distrib,
                 ZPhi.sub_eq_add_neg, ZPhi.neg_add, ZPhi.neg_neg, ZPhi.mul_neg, ZPhi.neg_mul]
      have m00 : a0 * b3 * (a0 * c3) = a0 * a0 * (b3 * c3) := by ac_rfl
      have m11 : a1 * b2 * (a1 * c2) = a1 * a1 * (b2 * c2) := by ac_rfl
      have m22 : a2 * b1 * (a2 * c1) = a2 * a2 * (b1 * c1) := by ac_rfl
      have m33 : a3 * b0 * (a3 * c0) = a3 * a3 * (b0 * c0) := by ac_rfl
      have m01 : a0 * b3 * (a1 * c2) = a0 * a1 * (b3 * c2) := by ac_rfl
      have m10 : a1 * b2 * (a0 * c3) = a0 * a1 * (b2 * c3) := by ac_rfl
      have m02 : a0 * b3 * (a2 * c1) = a0 * a2 * (b3 * c1) := by ac_rfl
      have m20 : a2 * b1 * (a0 * c3) = a0 * a2 * (b1 * c3) := by ac_rfl
      have m03 : a0 * b3 * (a3 * c0) = a0 * a3 * (b3 * c0) := by ac_rfl
      have m30 : a3 * b0 * (a0 * c3) = a0 * a3 * (b0 * c3) := by ac_rfl
      have m12 : a1 * b2 * (a2 * c1) = a1 * a2 * (b2 * c1) := by ac_rfl
      have m21 : a2 * b1 * (a1 * c2) = a1 * a2 * (b1 * c2) := by ac_rfl
      have m13 : a1 * b2 * (a3 * c0) = a1 * a3 * (b2 * c0) := by ac_rfl
      have m31 : a3 * b0 * (a1 * c2) = a1 * a3 * (b0 * c2) := by ac_rfl
      have m23 : a2 * b1 * (a3 * c0) = a2 * a3 * (b1 * c0) := by ac_rfl
      have m32 : a3 * b0 * (a2 * c1) = a2 * a3 * (b0 * c1) := by ac_rfl
      rw [m00, m11, m22, m33, m01, m10, m02, m20, m03, m30, m12, m21, m13, m31, m23, m32]; ac_rfl
    rw [e0, e1, e2, e3]
    -- All 12 off-diagonal pairs cancel (t + -t = 0) and the 16 diagonal terms match RHS!
    have hR : (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * c0 + b1 * c1 + b2 * c2 + b3 * c3) =
        (a0 * a0 * (b0 * c0) + a1 * a1 * (b1 * c1) + a2 * a2 * (b2 * c2) + a3 * a3 * (b3 * c3)) +
        (a0 * a0 * (b1 * c1) + a1 * a1 * (b0 * c0) + a2 * a2 * (b3 * c3) + a3 * a3 * (b2 * c2)) +
        (a0 * a0 * (b2 * c2) + a1 * a1 * (b3 * c3) + a2 * a2 * (b0 * c0) + a3 * a3 * (b1 * c1)) +
        (a0 * a0 * (b3 * c3) + a1 * a1 * (b2 * c2) + a2 * a2 * (b1 * c1) + a3 * a3 * (b0 * c0)) := by
      simp only [ZPhi.left_distrib, ZPhi.right_distrib]; ac_rfl
    rw [hR]
    apply ZPhi.ext <;> simp <;> omega
  exact h1 g.x0 g.x1 g.x2 g.x3 u.x0 u.x1 u.x2 u.x3 v.x0 v.x1 v.x2 v.x3

/-- Two generators of `2I` (order 6 and order 10) generating all 120 vertices of `2 * V120`. -/
def gen2I_1 : Vec4ZPhi := ⟨1, 1, 1, 1⟩
def gen2I_2 : Vec4ZPhi := ⟨ZPhi.phi, 1, ZPhi.phiInv, 0⟩
def v120Origin : Vec4ZPhi := ⟨ZPhi.ofInt 2, 0, 0, 0⟩

def apply2IWord : Nat → Nat → Vec4ZPhi → Vec4ZPhi
  | 0, _, x => x
  | len + 1, mask, x =>
    let y := apply2IWord len (mask / 2) x
    qMulHalf (if mask % 2 == 1 then gen2I_2 else gen2I_1) y

/-- Compact table of 120 `(word_len, bitmask)` pairs generating `v120Cleared` from `v120Origin`. -/
def v120WordTable : List (Nat × Nat) :=
  [ (0,0), (3,0), (9,19), (6,19), (9,38), (6,38), (9,76), (12,76), (1,0), (8,19),
    (8,76), (7,76), (8,38), (7,19), (7,38), (5,0), (2,0), (10,38), (10,19), (11,38),
    (10,76), (11,76), (5,19), (4,0), (1,1), (7,4), (7,2), (8,9), (8,7), (8,14),
    (2,3), (8,12), (8,6), (2,1), (2,2), (8,4), (7,12), (7,6), (7,3), (8,25),
    (8,39), (8,78), (3,7), (9,9), (9,14), (9,25), (9,39), (9,78), (7,7), (7,9),
    (7,14), (3,3), (3,6), (9,12), (8,204), (8,102), (8,51), (9,51), (9,102), (9,204),
    (6,2), (6,1), (6,4), (10,39), (10,78), (10,25), (10,51), (10,204), (10,102), (9,409),
    (10,614), (11,409), (3,2), (3,1), (3,4), (7,39), (7,78), (7,25), (7,51), (8,153),
    (7,102), (11,1228), (10,409), (9,307), (4,7), (4,9), (4,14), (6,3), (6,6), (6,12),
    (11,204), (10,819), (11,51), (6,51), (11,819), (11,1638), (4,12), (4,6), (4,3), (5,25),
    (11,39), (11,78), (6,7), (6,9), (6,14), (6,25), (6,39), (12,78), (4,1), (4,4),
    (4,2), (5,9), (5,7), (5,14), (5,3), (5,12), (5,6), (5,1), (5,2), (5,4) ]

/-- Balanced binary tree for O(log n) kernel lookup with zero `Array`/`List` linear scans. -/
private inductive BTree (α : Type) where
  | empty : BTree α
  | leaf (v : α) : BTree α
  | node (left right : BTree α) : BTree α

private def BTree.ofListAux {α : Type} : Nat → List α → BTree α × List α
  | 0, x :: xs => (.leaf x, xs)
  | 0, [] => (.empty, [])
  | d + 1, xs =>
    let (l, rest1) := BTree.ofListAux d xs
    let (r, rest2) := BTree.ofListAux d rest1
    (.node l r, rest2)

private def BTree.ofList7 {α : Type} (L : List α) : BTree α := (BTree.ofListAux 7 L).1

private def BTree.lookup {α : Type} : Nat → BTree α → Nat → Option α
  | _, .empty, _ => none
  | 0, .leaf v, _ => some v
  | d + 1, .node l r, idx =>
    let half := 2 ^ d
    if idx < half then BTree.lookup d l idx else BTree.lookup d r (idx - half)
  | _, _, _ => none

private def BTree.mem {α : Type} (x : α) : BTree α → Prop
  | .empty => False
  | .leaf v => x = v
  | .node l r => l.mem x ∨ r.mem x

private theorem BTree.lookup_mem {α : Type} :
    ∀ (d : Nat) (t : BTree α) (idx : Nat) (x : α), BTree.lookup d t idx = some x → t.mem x
  | 0, .leaf v, _, x, h => by simp [BTree.lookup] at h; exact h.symm
  | d + 1, .node l r, idx, x, h => by
    simp only [BTree.lookup] at h
    split at h
    · left; exact BTree.lookup_mem d l idx x h
    · right; exact BTree.lookup_mem d r (idx - 2 ^ d) x h
  | 0, .empty, _, _, h => by simp [BTree.lookup] at h
  | 0, .node _ _, _, _, h => by simp [BTree.lookup] at h
  | _ + 1, .empty, _, _, h => by simp [BTree.lookup] at h
  | _ + 1, .leaf _, _, _, h => by simp [BTree.lookup] at h

private theorem BTree.ofListAux_mem {α : Type} :
    ∀ (d : Nat) (L : List α) (x : α),
      ((BTree.ofListAux d L).1.mem x → x ∈ L) ∧
      (x ∈ (BTree.ofListAux d L).2 → x ∈ L)
  | 0, [], x => ⟨fun h => False.elim h, fun h => h⟩
  | 0, y :: ys, x => ⟨fun h => by subst h; exact List.mem_cons_self, fun h => List.mem_cons_of_mem y h⟩
  | d + 1, L, x => by
    simp only [BTree.ofListAux]
    have h1 := BTree.ofListAux_mem d L x
    have h2 := BTree.ofListAux_mem d (BTree.ofListAux d L).2 x
    constructor
    · rintro (hl | hr)
      · exact h1.1 hl
      · exact h1.2 (h2.1 hr)
    · intro hrest
      exact h1.2 (h2.2 hrest)

private theorem BTree.lookup_ofList_mem {α : Type} (d : Nat) {L : List α} {idx : Nat} {x : α}
    (h : BTree.lookup d (BTree.ofListAux d L).1 idx = some x) : x ∈ L :=
  (BTree.ofListAux_mem d L x).1 (BTree.lookup_mem d _ idx x h)

private def vecEqBool (u v : Vec4ZPhi) : Bool :=
  decide (u.x0.a = v.x0.a) && decide (u.x0.b = v.x0.b) &&
  decide (u.x1.a = v.x1.a) && decide (u.x1.b = v.x1.b) &&
  decide (u.x2.a = v.x2.a) && decide (u.x2.b = v.x2.b) &&
  decide (u.x3.a = v.x3.a) && decide (u.x3.b = v.x3.b)

private theorem vecEqBool_sound {u v : Vec4ZPhi} (h : vecEqBool u v = true) : u = v := by
  cases u with | mk u0 u1 u2 u3 =>
  cases v with | mk v0 v1 v2 v3 =>
  cases u0; cases u1; cases u2; cases u3
  cases v0; cases v1; cases v2; cases v3
  simp only [vecEqBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩
  subst h0a; subst h0b; subst h1a; subst h1b; subst h2a; subst h2b; subst h3a; subst h3b; rfl

private def zipAllTree {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && zipAllTree p as bs
  | _, _ => false

/-- Check `zipAllTree` in chunks of 30 to keep kernel recursion depth `< 100`. -/
private def zipAll4 {α β : Type} (p : α → β → Bool) (A : List α) (B : List β) : Bool :=
  zipAllTree p (A.take 30) (B.take 30) &&
  zipAllTree p ((A.drop 30).take 30) ((B.drop 30).take 30) &&
  zipAllTree p ((A.drop 60).take 30) ((B.drop 60).take 30) &&
  zipAllTree p (A.drop 90) (B.drop 90)

private theorem zipAllTree_sound {α β : Type} {p : α → β → Bool} :
    ∀ (A : List α) (B : List β), zipAllTree p A B = true →
      ∀ a ∈ A, ∃ b ∈ B, p a b = true
  | [], [], _, _, ha => nomatch ha
  | a :: as, b :: bs, h, x, hx => by
    simp only [zipAllTree, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · rcases zipAllTree_sound as bs h.2 x hxs with ⟨b', hb', hp⟩
      exact ⟨b', List.mem_cons_of_mem b hb', hp⟩
  | [], _ :: _, h, _, _ => by simp [zipAllTree] at h
  | _ :: _, [], h, _, _ => by simp [zipAllTree] at h

private theorem mem_chunk4 {α : Type} (A : List α) (x : α) (hx : x ∈ A) :
    x ∈ A.take 30 ∨ x ∈ (A.drop 30).take 30 ∨ x ∈ (A.drop 60).take 30 ∨ x ∈ A.drop 90 := by
  have h1 : A = A.take 30 ++ A.drop 30 := (List.take_append_drop 30 A).symm
  rw [h1] at hx
  rcases List.mem_append.mp hx with hA | hR1
  · exact Or.inl hA
  · have h2 : A.drop 30 = (A.drop 30).take 30 ++ (A.drop 30).drop 30 := (List.take_append_drop 30 _).symm
    rw [h2, List.drop_drop] at hR1
    rcases List.mem_append.mp hR1 with hB | hR2
    · exact Or.inr (Or.inl hB)
    · have h3 : A.drop 60 = (A.drop 60).take 30 ++ (A.drop 60).drop 30 := (List.take_append_drop 30 _).symm
      rw [h3, List.drop_drop] at hR2
      rcases List.mem_append.mp hR2 with hC | hD
      · exact Or.inr (Or.inr (Or.inl hC))
      · exact Or.inr (Or.inr (Or.inr hD))

private theorem zipAll4_sound {α β : Type} {p : α → β → Bool} {A : List α} {B : List β}
    (h : zipAll4 p A B = true) : ∀ a ∈ A, ∃ b ∈ B, p a b = true := by
  simp only [zipAll4, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  intro a ha
  rcases mem_chunk4 A a ha with c1 | c2 | c3 | c4
  · rcases zipAllTree_sound _ _ h1 a c1 with ⟨b, hb, hp⟩
    exact ⟨b, List.mem_of_mem_take hb, hp⟩
  · rcases zipAllTree_sound _ _ h2 a c2 with ⟨b, hb, hp⟩
    exact ⟨b, List.mem_of_mem_drop (List.mem_of_mem_take hb), hp⟩
  · rcases zipAllTree_sound _ _ h3 a c3 with ⟨b, hb, hp⟩
    exact ⟨b, List.mem_of_mem_drop (List.mem_of_mem_take hb), hp⟩
  · rcases zipAllTree_sound _ _ h4 a c4 with ⟨b, hb, hp⟩
    exact ⟨b, List.mem_of_mem_drop hb, hp⟩

private def permG1List : List Nat := [8, 23, 17, 14, 20, 11, 18, 13, 16, 4, 2, 9, 6, 12, 10, 0, 1, 21, 19, 7, 22, 3, 5, 15, 34, 33, 35, 42, 44, 43, 52, 51, 53, 72, 74, 73, 30, 31, 32, 46, 47, 45, 86, 84, 85, 63, 64, 65, 29, 28, 27, 97, 96, 98, 57, 59, 58, 68, 67, 66, 25, 26, 24, 101, 99, 100, 91, 92, 90, 83, 81, 82, 109, 110, 108, 41, 39, 40, 55, 56, 54, 71, 69, 70, 113, 112, 111, 37, 36, 38, 93, 95, 94, 80, 79, 78, 114, 115, 116, 106, 107, 105, 50, 48, 49, 75, 76, 77, 118, 117, 119, 102, 104, 103, 88, 87, 89, 60, 62, 61]
private def permG1InvList : List Nat := [15, 16, 10, 21, 9, 22, 12, 19, 0, 11, 14, 5, 13, 7, 3, 23, 8, 2, 6, 18, 4, 17, 20, 1, 62, 60, 61, 50, 49, 48, 36, 37, 38, 25, 24, 26, 88, 87, 89, 76, 77, 75, 27, 29, 28, 41, 39, 40, 103, 104, 102, 31, 30, 32, 80, 78, 79, 54, 56, 55, 117, 119, 118, 45, 46, 47, 59, 58, 57, 82, 83, 81, 33, 35, 34, 105, 106, 107, 95, 94, 93, 70, 71, 69, 43, 44, 42, 115, 114, 116, 68, 66, 67, 90, 92, 91, 52, 51, 53, 64, 65, 63, 111, 113, 112, 101, 99, 100, 74, 72, 73, 86, 85, 84, 96, 97, 98, 109, 108, 110]
private def permG2List : List Nat := [24, 108, 63, 75, 44, 104, 59, 95, 33, 46, 54, 79, 29, 40, 50, 61, 73, 86, 100, 113, 67, 90, 106, 117, 30, 27, 8, 2, 34, 31, 42, 45, 35, 51, 16, 43, 39, 25, 28, 57, 32, 10, 72, 18, 53, 66, 52, 6, 26, 9, 36, 84, 74, 65, 69, 41, 4, 17, 47, 82, 0, 38, 49, 97, 20, 92, 19, 71, 64, 91, 58, 80, 1, 98, 85, 37, 11, 56, 12, 83, 76, 55, 94, 68, 110, 22, 96, 48, 62, 77, 81, 101, 5, 14, 107, 70, 99, 109, 112, 93, 116, 21, 60, 13, 89, 78, 88, 7, 114, 111, 23, 3, 118, 115, 102, 105, 119, 87, 15, 103]
private def permG2InvList : List Nat := [60, 72, 27, 111, 56, 92, 47, 107, 26, 49, 41, 76, 78, 103, 93, 118, 34, 57, 43, 66, 64, 101, 85, 110, 0, 37, 48, 25, 38, 12, 24, 29, 40, 8, 28, 32, 50, 75, 61, 36, 13, 55, 30, 35, 4, 31, 9, 58, 87, 62, 14, 33, 46, 44, 10, 81, 77, 39, 70, 6, 102, 15, 88, 2, 68, 53, 45, 20, 83, 54, 95, 67, 42, 16, 52, 3, 80, 89, 105, 11, 71, 90, 59, 79, 51, 74, 17, 117, 106, 104, 21, 69, 65, 99, 82, 7, 86, 63, 73, 96, 18, 91, 114, 119, 5, 115, 22, 94, 1, 97, 84, 109, 98, 19, 108, 113, 100, 23, 112, 116]

private def v120Tree : BTree Vec4ZPhi := BTree.ofList7 v120Cleared

private theorem gen_closure_from_perm (g : Vec4ZPhi) (perm permInv : List Nat)
    (hcheck : zipAll4 (fun v p =>
      match BTree.lookup 7 v120Tree p.1, BTree.lookup 7 v120Tree p.2 with
      | some w, some wInv =>
        vecEqBool (qMulHalf g v) w &&
        vecEqBool (qMulHalf (qConj g) v) wInv &&
        vecEqBool (Vec4ZPhi.scale (ZPhi.ofInt 2) (qMulHalf g v)) (qMul g v) &&
        vecEqBool (qMulHalf (qConj g) w) v &&
        vecEqBool (qMulHalf g wInv) v
      | _, _ => false) v120Cleared (perm.zip permInv) = true) :
    ∀ v ∈ v120Cleared,
      qMulHalf g v ∈ v120Cleared ∧
      Vec4ZPhi.scale (ZPhi.ofInt 2) (qMulHalf g v) = qMul g v ∧
      qMulHalf (qConj g) (qMulHalf g v) = v ∧
      qMulHalf g (qMulHalf (qConj g) v) = v ∧
      qMulHalf (qConj g) v ∈ v120Cleared := by
  intro v hv
  rcases zipAll4_sound hcheck v hv with ⟨⟨j, k⟩, _, hp⟩
  cases h1 : BTree.lookup 7 v120Tree j with
  | none => rw [h1] at hp; exact False.elim (Bool.false_ne_true hp)
  | some w =>
    cases h2 : BTree.lookup 7 v120Tree k with
    | none => rw [h1, h2] at hp; exact False.elim (Bool.false_ne_true hp)
    | some wInv =>
      rw [h1, h2] at hp
      simp only [Bool.and_eq_true] at hp
      rcases hp with ⟨⟨⟨⟨heq1, heq2⟩, heven⟩, hinv1⟩, hinv2⟩
      have h1' := vecEqBool_sound heq1
      have h2' := vecEqBool_sound heq2
      refine ⟨?_, vecEqBool_sound heven, ?_, ?_, ?_⟩
      · rw [h1']; exact BTree.lookup_ofList_mem 7 h1
      · rw [h1']; exact vecEqBool_sound hinv1
      · rw [h2']; exact vecEqBool_sound hinv2
      · rw [h2']; exact BTree.lookup_ofList_mem 7 h2

private theorem gen_closure_and_even :
    (∀ v ∈ v120Cleared,
      qMulHalf gen2I_1 v ∈ v120Cleared ∧
      Vec4ZPhi.scale (ZPhi.ofInt 2) (qMulHalf gen2I_1 v) = qMul gen2I_1 v ∧
      qMulHalf (qConj gen2I_1) (qMulHalf gen2I_1 v) = v ∧
      qMulHalf gen2I_1 (qMulHalf (qConj gen2I_1) v) = v ∧
      qMulHalf (qConj gen2I_1) v ∈ v120Cleared) ∧
    (∀ v ∈ v120Cleared,
      qMulHalf gen2I_2 v ∈ v120Cleared ∧
      Vec4ZPhi.scale (ZPhi.ofInt 2) (qMulHalf gen2I_2 v) = qMul gen2I_2 v ∧
      qMulHalf (qConj gen2I_2) (qMulHalf gen2I_2 v) = v ∧
      qMulHalf gen2I_2 (qMulHalf (qConj gen2I_2) v) = v ∧
      qMulHalf (qConj gen2I_2) v ∈ v120Cleared) :=
  ⟨gen_closure_from_perm gen2I_1 permG1List permG1InvList (by decide),
   gen_closure_from_perm gen2I_2 permG2List permG2InvList (by decide)⟩

private theorem gen_preserves_dot (g : Vec4ZPhi) (hnorm : Vec4ZPhi.normSq g = ZPhi.ofInt 4)
    {u v : Vec4ZPhi}
    (hu : Vec4ZPhi.scale (ZPhi.ofInt 2) (qMulHalf g u) = qMul g u)
    (hv : Vec4ZPhi.scale (ZPhi.ofInt 2) (qMulHalf g v) = qMul g v) :
    Vec4ZPhi.dot (qMulHalf g u) (qMulHalf g v) = Vec4ZPhi.dot u v := by
  have hscale : ∀ x y : Vec4ZPhi,
      Vec4ZPhi.dot (Vec4ZPhi.scale (ZPhi.ofInt 2) x) (Vec4ZPhi.scale (ZPhi.ofInt 2) y) =
      ZPhi.ofInt 4 * Vec4ZPhi.dot x y := by
    intro x y
    simp only [Vec4ZPhi.dot, Vec4ZPhi.scale, ZPhi.left_distrib]
    have e : ∀ p q : ZPhi, (ZPhi.ofInt 2 * p) * (ZPhi.ofInt 2 * q) = ZPhi.ofInt 4 * (p * q) := by
      intro p q
      have h4 : ZPhi.ofInt 2 * ZPhi.ofInt 2 = ZPhi.ofInt 4 := by decide
      calc (ZPhi.ofInt 2 * p) * (ZPhi.ofInt 2 * q)
          = (ZPhi.ofInt 2 * ZPhi.ofInt 2) * (p * q) := by ac_rfl
        _ = ZPhi.ofInt 4 * (p * q) := by rw [h4]
    rw [e, e, e, e]
  have h4eq : ZPhi.ofInt 4 * Vec4ZPhi.dot (qMulHalf g u) (qMulHalf g v) = ZPhi.ofInt 4 * Vec4ZPhi.dot u v := by
    rw [← hscale, hu, hv, qMul_dot_isometry, hnorm]
  have hdiff : ZPhi.ofInt 4 * (Vec4ZPhi.dot (qMulHalf g u) (qMulHalf g v) - Vec4ZPhi.dot u v) = 0 := by
    rw [ZPhi.mul_sub, h4eq, ZPhi.sub_eq_add_neg, ZPhi.add_neg_self]
  exact ZPhi.eq_of_sub_eq_zero ((ZPhi.mul_eq_zero hdiff).resolve_left (by decide))

private theorem apply2IWord_props (len mask : Nat) :
    (∀ v ∈ v120Cleared, apply2IWord len mask v ∈ v120Cleared) ∧
    (∀ u ∈ v120Cleared, ∀ v ∈ v120Cleared,
      Vec4ZPhi.dot (apply2IWord len mask u) (apply2IWord len mask v) = Vec4ZPhi.dot u v) ∧
    (∀ u ∈ v120Cleared, ∀ v ∈ v120Cleared,
      apply2IWord len mask u = apply2IWord len mask v → u = v) ∧
    (∀ w ∈ v120Cleared, ∃ v ∈ v120Cleared, apply2IWord len mask v = w) := by
  induction len generalizing mask with
  | zero =>
    exact ⟨fun v hv => hv, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun w hw => ⟨w, hw, rfl⟩⟩
  | succ k ih =>
    rcases ih (mask / 2) with ⟨hmem, hdot, hinj, hsurj⟩
    have hstep : ∀ g : Vec4ZPhi,
        Vec4ZPhi.normSq g = ZPhi.ofInt 4 →
        (∀ v ∈ v120Cleared,
          qMulHalf g v ∈ v120Cleared ∧
          Vec4ZPhi.scale (ZPhi.ofInt 2) (qMulHalf g v) = qMul g v ∧
          qMulHalf (qConj g) (qMulHalf g v) = v ∧
          qMulHalf g (qMulHalf (qConj g) v) = v ∧
          qMulHalf (qConj g) v ∈ v120Cleared) →
        (∀ v ∈ v120Cleared, qMulHalf g (apply2IWord k (mask / 2) v) ∈ v120Cleared) ∧
        (∀ u ∈ v120Cleared, ∀ v ∈ v120Cleared,
          Vec4ZPhi.dot (qMulHalf g (apply2IWord k (mask / 2) u)) (qMulHalf g (apply2IWord k (mask / 2) v)) = Vec4ZPhi.dot u v) ∧
        (∀ u ∈ v120Cleared, ∀ v ∈ v120Cleared,
          qMulHalf g (apply2IWord k (mask / 2) u) = qMulHalf g (apply2IWord k (mask / 2) v) → u = v) ∧
        (∀ w ∈ v120Cleared, ∃ v ∈ v120Cleared, qMulHalf g (apply2IWord k (mask / 2) v) = w) := by
      intro g hng hg
      refine ⟨fun v hv => (hg _ (hmem v hv)).1, ?_, ?_, ?_⟩
      · intro u hu v hv
        rw [gen_preserves_dot g hng (hg _ (hmem u hu)).2.1 (hg _ (hmem v hv)).2.1]
        exact hdot u hu v hv
      · intro u hu v hv heq
        have h1 : apply2IWord k (mask / 2) u = apply2IWord k (mask / 2) v := by
          have := congrArg (qMulHalf (qConj g)) heq
          rw [(hg _ (hmem u hu)).2.2.1, (hg _ (hmem v hv)).2.2.1] at this
          exact this
        exact hinj u hu v hv h1
      · intro w hw
        have hw' := (hg w hw).2.2.2.2
        rcases hsurj (qMulHalf (qConj g) w) hw' with ⟨v, hv, hvw⟩
        exact ⟨v, hv, by rw [hvw, (hg w hw).2.2.2.1]⟩
    simp only [apply2IWord]
    split
    · exact hstep gen2I_2 (by decide) gen_closure_and_even.2
    · exact hstep gen2I_1 (by decide) gen_closure_and_even.1

private def permG1Tree : BTree Nat := BTree.ofList7 permG1List
private def permG2Tree : BTree Nat := BTree.ofList7 permG2List

private def applyPermWord : Nat → Nat → Nat → Nat
  | 0, _, idx => idx
  | len + 1, mask, idx =>
    let j := applyPermWord len (mask / 2) idx
    (BTree.lookup 7 (if mask % 2 == 1 then permG2Tree else permG1Tree) j).getD 0

private theorem permStep_check_sound (g : Vec4ZPhi) (permTree : BTree Nat)
    (hcheck : zipAll4 (fun i _ =>
      match BTree.lookup 7 v120Tree i, BTree.lookup 7 permTree i with
      | some v, some j =>
        (j < 120) &&
        match BTree.lookup 7 v120Tree j with
        | some w => vecEqBool (qMulHalf g v) w
        | none => false
      | _, _ => false) (List.range 120) (List.range 120) = true) :
    ∀ i < 120, ∀ v, BTree.lookup 7 v120Tree i = some v →
      let j := (BTree.lookup 7 permTree i).getD 0
      j < 120 ∧ BTree.lookup 7 v120Tree j = some (qMulHalf g v) := by
  intro i hi v hv
  have himem : i ∈ List.range 120 := List.mem_range.mpr hi
  rcases zipAll4_sound hcheck i himem with ⟨_, _, hp⟩
  rw [hv] at hp
  cases hj : BTree.lookup 7 permTree i with
  | none => rw [hj] at hp; exact False.elim (Bool.false_ne_true hp)
  | some j =>
    rw [hj] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    cases hw : BTree.lookup 7 v120Tree j with
    | none => rw [hw] at hp; exact False.elim (Bool.false_ne_true hp.2)
    | some w =>
      rw [hw] at hp
      have heq := vecEqBool_sound hp.2
      simp only [Option.getD_some]
      exact ⟨hp.1, by rw [heq, hw]⟩

private theorem applyPermWord_sound :
    ∀ (len mask : Nat),
      applyPermWord len mask 0 < 120 ∧
      BTree.lookup 7 v120Tree (applyPermWord len mask 0) = some (apply2IWord len mask v120Origin) := by
  have hg1 := permStep_check_sound gen2I_1 permG1Tree (by decide)
  have hg2 := permStep_check_sound gen2I_2 permG2Tree (by decide)
  have h0 : BTree.lookup 7 v120Tree 0 = some v120Origin := by decide
  intro len
  induction len with
  | zero => intro mask; exact ⟨by simp [applyPermWord], h0⟩
  | succ k ih =>
    intro mask
    rcases ih (mask / 2) with ⟨hjlt, hjeq⟩
    simp only [applyPermWord, apply2IWord]
    split
    · exact hg2 _ hjlt _ hjeq
    · exact hg1 _ hjlt _ hjeq

/-- Full `2I` transitivity on `v120Cleared`: EVERY vertex `u ∈ 2 * V120` is `apply2IWord len mask v120Origin`. -/
theorem v120_2I_transitive :
    ∀ u ∈ v120Cleared, ∃ len mask : Nat, apply2IWord len mask v120Origin = u := by
  have hgen : zipAll4 (fun u w =>
      let idx := applyPermWord w.1 w.2 0
      match BTree.lookup 7 v120Tree idx with
      | some v => vecEqBool v u
      | none => false) v120Cleared v120WordTable = true := by decide
  intro u hu
  rcases zipAll4_sound hgen u hu with ⟨⟨len, mask⟩, _, hp⟩
  have hsound := (applyPermWord_sound len mask).2
  dsimp only at hp
  rw [hsound] at hp
  exact ⟨len, mask, vecEqBool_sound hp⟩

/-! ## Nearest-Neighbor Packing Angle `alpha_nn = pi/5`, Packing Radius `theta_pack = pi/10` -/

private theorem v120_origin_nearest_neighbor :
    ∀ v ∈ v120Cleared, v ≠ v120Origin → ZPhi.le (Vec4ZPhi.dot v120Origin v) (ZPhi.ofInt 2 * ZPhi.phi) := by
  have h : v120Cleared.all (fun v =>
      decide (v = v120Origin ∨ ZPhi.le (Vec4ZPhi.dot v120Origin v) (ZPhi.ofInt 2 * ZPhi.phi))) = true := by decide
  intro v hv hne
  exact (of_decide_eq_true (all_true_iff_mem _ _ h v hv)).resolve_left hne

theorem v120_nearest_neighbor_bound :
    ∀ u ∈ v120Cleared, ∀ v ∈ v120Cleared, u ≠ v →
      ZPhi.le (Vec4ZPhi.dot u v) (ZPhi.ofInt 2 * ZPhi.phi) := by
  intro u hu v hv hne
  rcases v120_2I_transitive u hu with ⟨len, mask, hEu⟩
  rcases apply2IWord_props len mask with ⟨_, hdot, _, hsurj⟩
  rcases hsurj v hv with ⟨v0, hv0, hEv⟩
  have hv0_ne : v0 ≠ v120Origin := by
    intro heq; subst heq; exact hne (hEu.symm.trans hEv)
  rw [← hEu, ← hEv, hdot v120Origin (by decide) v0 hv0]
  exact v120_origin_nearest_neighbor v0 hv0 hv0_ne

private theorem nodup_filter {α : Type} (p : α → Bool) : ∀ L : List α, L.Nodup → (L.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxsnd⟩
    simp only [List.filter_cons]
    cases p x
    · exact nodup_filter p xs hxsnd
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter p xs hxsnd⟩
      intro hmem; exact hxnot (List.mem_filter.mp hmem).1

/-- Bijection preserves filter length on duplicate-free lists. -/
private theorem filter_length_eq_of_bij {α : Type} (L : List α) (hnodup : L.Nodup)
    (f : α → α) (p q : α → Bool)
    (hmem : ∀ x ∈ L, f x ∈ L)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (hsurj : ∀ y ∈ L, ∃ x ∈ L, f x = y)
    (hpred : ∀ x ∈ L, q (f x) = p x) :
    (L.filter q).length = (L.filter p).length := by
  have hsub : ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B hnd hinc
      rcases List.nodup_cons.mp hnd with ⟨hanot, hasnd⟩
      have haB : a ∈ B := hinc a List.mem_cons_self
      rcases List.append_of_mem haB with ⟨B1, B2, hBeq⟩
      have hlenB : B.length = (B1 ++ B2).length + 1 := by
        rw [hBeq]; simp only [List.length_append, List.length_cons]; omega
      have hinc' : ∀ x ∈ as, x ∈ B1 ++ B2 := by
        intro x hx
        have hxB : x ∈ B1 ++ a :: B2 := by rw [← hBeq]; exact hinc x (List.mem_cons_of_mem a hx)
        rcases List.mem_append.mp hxB with h1 | h2
        · exact List.mem_append_left B2 h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exfalso; exact hanot hx
          · exact List.mem_append_right B1 h2'
      have hle := ih (B1 ++ B2) hasnd hinc'
      rw [hlenB, List.length_cons]; omega
  let A := (L.filter p).map f
  let B := L.filter q
  have hAnd : A.Nodup := by
    have hfp_nd : (L.filter p).Nodup := nodup_filter p L hnodup
    have haux : ∀ M : List α, M.Nodup → (∀ x ∈ M, x ∈ L) → (M.map f).Nodup := by
      intro M
      induction M with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons m ms ihM =>
        intro hMnd hML
        rcases List.nodup_cons.mp hMnd with ⟨hmnot, hmsnd⟩
        refine List.nodup_cons.mpr ⟨?_, ihM hmsnd (fun x hx => hML x (List.mem_cons_of_mem m hx))⟩
        intro hmem_map
        rcases List.mem_map.mp hmem_map with ⟨y, hyms, hyEq⟩
        have hmy := hinj y (hML y (List.mem_cons_of_mem m hyms)) m (hML m List.mem_cons_self) hyEq
        subst hmy; exact hmnot hyms
    exact haux (L.filter p) hfp_nd (fun x hx => (List.mem_filter.mp hx).1)
  have hBnd : B.Nodup := nodup_filter q L hnodup
  have hAB : ∀ y ∈ A, y ∈ B := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases List.mem_filter.mp hx with ⟨hxL, hpx⟩
    exact List.mem_filter.mpr ⟨hmem x hxL, by rw [hpred x hxL]; exact hpx⟩
  have hBA : ∀ y ∈ B, y ∈ A := by
    intro y hy
    rcases List.mem_filter.mp hy with ⟨hyL, hqy⟩
    rcases hsurj y hyL with ⟨x, hxL, rfl⟩
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hxL, by rwa [← hpred x hxL]⟩, rfl⟩
  have hle1 : A.length ≤ B.length := hsub A B hAnd hAB
  have hle2 : B.length ≤ A.length := hsub B A hBnd hBA
  have hAlen : A.length = (L.filter p).length := List.length_map f
  dsimp only [A, B] at hle1 hle2 hAlen
  omega

theorem v120_kissing_degree_12 :
    ∀ u ∈ v120Cleared,
      (v120Cleared.filter (fun v => decide (Vec4ZPhi.dot u v = ZPhi.ofInt 2 * ZPhi.phi))).length = 12 := by
  have h0 : (v120Cleared.filter (fun v => decide (Vec4ZPhi.dot v120Origin v = ZPhi.ofInt 2 * ZPhi.phi))).length = 12 := by
    decide
  intro u hu
  rcases v120_2I_transitive u hu with ⟨len, mask, hEu⟩
  rcases apply2IWord_props len mask with ⟨hmem, hdot, hinj, hsurj⟩
  have hlen := filter_length_eq_of_bij v120Cleared v120_nodup
    (apply2IWord len mask)
    (fun v => decide (Vec4ZPhi.dot v120Origin v = ZPhi.ofInt 2 * ZPhi.phi))
    (fun v => decide (Vec4ZPhi.dot u v = ZPhi.ofInt 2 * ZPhi.phi))
    hmem hinj hsurj
    (fun x hx => by
      rw [← hEu, hdot v120Origin (by decide) x hx])
  rw [hlen, h0]

/-- Exact Chebyshev verification of rational packing angle `theta_pack = pi/10` (`2*theta_pack = pi/5`):
    - Nearest-neighbor separation `alpha_nn = pi/5`: `2*cos(pi/5) = phi`, `phi^2 - phi - 1 = 0`,
      `C_5(phi) = -2` (i.e. `T_5(phi/2) = -1`), `C_10(phi) = 2` (i.e. `T_10(phi/2) = +1`).
    - Packing half-angle `theta_pack = pi/10`: `cos^2(pi/10) = (2 + phi)/4`, so `u = 2*cos(pi/10)`
      satisfies `u^2 = 2 + phi`, hence the monic quartic `u^4 - 5u^2 + 5 = 0`, giving
      `C_5(u) = u*(u^4 - 5u^2 + 5) = 0` (`T_5(cos(pi/10)) = 0`) and `T_10(cos(pi/10)) = -1`. -/
theorem v120_packing_chebyshev_exact :
    ZPhi.phi * ZPhi.phi - ZPhi.phi - 1 = 0 ∧
    evalZPhi (chebC 5) ZPhi.phi = ZPhi.ofInt (-2) ∧
    evalZPhi (chebC 10) ZPhi.phi = ZPhi.ofInt 2 ∧
    let uSq := ZPhi.ofInt 2 + ZPhi.phi
    uSq * uSq - ZPhi.ofInt 5 * uSq + ZPhi.ofInt 5 = 0 := by
  decide

/-! ## Single Regular Tetrahedral Cell, Deep-Hole Squared-Cosine Witness, & Algebraic Obstruction -/

def tetV1 : Vec4ZPhi := ⟨ZPhi.ofInt 2, 0, 0, 0⟩
def tetV2 : Vec4ZPhi := ⟨ZPhi.phi, 1, ZPhi.phiInv, 0⟩
def tetV3 : Vec4ZPhi := ⟨ZPhi.phi, 0, 1, ZPhi.phiInv⟩
def tetV4 : Vec4ZPhi := ⟨ZPhi.phi, ZPhi.phiInv, 0, 1⟩

/-- Unnormalized circumcenter `2*(v1 + v2 + v3 + v4) = (2 + 3*phi, phi, phi, phi)` of the single
    regular tetrahedral cell `{tetV1, tetV2, tetV3, tetV4}`. -/
def tetSum : Vec4ZPhi :=
  Vec4ZPhi.add (Vec4ZPhi.add tetV1 tetV2) (Vec4ZPhi.add tetV3 tetV4)

theorem tet_vertices_in_v120 :
    tetV1 ∈ v120Cleared ∧ tetV2 ∈ v120Cleared ∧ tetV3 ∈ v120Cleared ∧ tetV4 ∈ v120Cleared := by
  decide

theorem tet_pairwise_nearest_neighbors :
    Vec4ZPhi.dot tetV1 tetV2 = ZPhi.ofInt 2 * ZPhi.phi ∧
    Vec4ZPhi.dot tetV1 tetV3 = ZPhi.ofInt 2 * ZPhi.phi ∧
    Vec4ZPhi.dot tetV1 tetV4 = ZPhi.ofInt 2 * ZPhi.phi ∧
    Vec4ZPhi.dot tetV2 tetV3 = ZPhi.ofInt 2 * ZPhi.phi ∧
    Vec4ZPhi.dot tetV2 tetV4 = ZPhi.ofInt 2 * ZPhi.phi ∧
    Vec4ZPhi.dot tetV3 tetV4 = ZPhi.ofInt 2 * ZPhi.phi := by
  decide

/-- Exact cleared squared-cosine ratio at the single regular tetrahedral cell circumcenter `tetSum`:
    `8 * <tetSum, tetV1>^2 = (2 + 3*phi) * (||tetSum||^2 * ||tetV1||^2)`.
    This certifies the single deep-hole witness (global `S^3` Delaunay-cell equivalence over all
    600 cells is external Coxeter geometry). -/
theorem v120_tetrahedron_covering_cosSq_exact :
    Vec4ZPhi.dot tetSum tetV1 = ZPhi.ofInt 4 + ZPhi.ofInt 6 * ZPhi.phi ∧
    Vec4ZPhi.dot tetSum tetV2 = Vec4ZPhi.dot tetSum tetV1 ∧
    Vec4ZPhi.dot tetSum tetV3 = Vec4ZPhi.dot tetSum tetV1 ∧
    Vec4ZPhi.dot tetSum tetV4 = Vec4ZPhi.dot tetSum tetV1 ∧
    Vec4ZPhi.normSq tetSum = ZPhi.ofInt 16 + ZPhi.ofInt 24 * ZPhi.phi ∧
    ZPhi.ofInt 8 * (Vec4ZPhi.dot tetSum tetV1 * Vec4ZPhi.dot tetSum tetV1) =
      (ZPhi.ofInt 2 + ZPhi.ofInt 3 * ZPhi.phi) * (Vec4ZPhi.normSq tetSum * Vec4ZPhi.normSq tetV1) := by
  decide

/-- Voronoi optimality at the single regular tetrahedral cell circumcenter `tetSum` over ALL 120
    vertices of `2 * V120` (with exactly the 4 tetrahedral vertices attaining the maximum dot product). -/
theorem v120_single_circumcenter_voronoi_optimality :
    (∀ v ∈ v120Cleared, ZPhi.le (Vec4ZPhi.dot tetSum v) (Vec4ZPhi.dot tetSum tetV1)) ∧
    (v120Cleared.filter (fun v => decide (Vec4ZPhi.dot tetSum v = Vec4ZPhi.dot tetSum tetV1))).length = 4 := by
  constructor
  · have h : v120Cleared.all (fun v => decide (ZPhi.le (Vec4ZPhi.dot tetSum v) (Vec4ZPhi.dot tetSum tetV1))) = true := by
      decide
    intro v hv
    exact of_decide_eq_true (all_true_iff_mem _ _ h v hv)
  · decide

/-- Strict algebraic separation between the `V120` packing and tetrahedral-circumcenter squared-cosine
    numerators, plus verification of the annihilating quadratic `4y^2 + 2y - 11 = 0` at
    `v120CovDoubleNum / 2` (irreducibility is not claimed here). -/
theorem v120_covering_gap_and_annihilating_quad_exact :
    ZPhi.lt 0 (ZPhi.ofInt 2 * (ZPhi.ofInt 2 + ZPhi.phi) - (ZPhi.ofInt 2 + ZPhi.ofInt 3 * ZPhi.phi)) ∧
    ZPhi.ofInt 2 * (ZPhi.ofInt 2 + ZPhi.ofInt 3 * ZPhi.phi) - ZPhi.ofInt 8 = ZPhi.ofInt 2 * v120CovDoubleNum ∧
    evalClearedZPhi [-11, 2, 4] v120CovDoubleNum 2 = 0 := by
  decide

/-- Exact algebraic complementarity identities in `Z[phi]` relating the `V120` tetrahedral
    squared-cosine numerator and `V600` packing numerator (upgraded to constructive real
    `thetaCovV120 + thetaPackV600 = pi/6` in `SchurLatticeUpgrade.LatticeUpgrade`). -/
theorem v120_v600_algebraic_complementarity_identities :
    ZPhi.phiSq * ZPhi.phiSq = ZPhi.ofInt 2 + ZPhi.ofInt 3 * ZPhi.phi ∧
    ZPhi.ofInt 8 - (ZPhi.ofInt 2 + ZPhi.ofInt 3 * ZPhi.phi) = ZPhi.ofInt 3 * (ZPhi.phiInv * ZPhi.phiInv) ∧
    ZPhi.ofInt 8 - ZPhi.ofInt 3 * (ZPhi.phi * ZPhi.phi) = ZPhi.phiInvSq * ZPhi.phiInvSq ∧
    ZPhi.phiSq * ZPhi.phi - ZPhi.phiInv * ZPhi.phiInvSq = ZPhi.ofInt 4 ∧
    evalClearedZPhi [-11, -2, 4] v600PackDoubleNum 2 = 0 := by
  decide

/-- Part A Flagship Theorem: `V120` algebraic Chebyshev packing identities paired with exact
    mod-2 Chebyshev and Gauss-Lemma non-integrality obstructions for `v120CovDoubleNum / 2`
    (upgraded unconditionally to `CReal` Niven irrationality in `SchurLatticeUpgrade.LatticeUpgrade`). -/
theorem v120_packing_vs_covering_chebyshev_obstruction :
    (evalZPhi (chebC 5) ZPhi.phi = ZPhi.ofInt (-2) ∧
     (ZPhi.ofInt 2 + ZPhi.phi) * (ZPhi.ofInt 2 + ZPhi.phi) -
       ZPhi.ofInt 5 * (ZPhi.ofInt 2 + ZPhi.phi) + ZPhi.ofInt 5 = 0) ∧
    (evalClearedZPhi [-11, 2, 4] v120CovDoubleNum 2 = 0) ∧
    (∀ q : Nat, 1 ≤ q → ∀ s : Int,
      evalClearedZPhi (polySub (chebC q) [s]) v120CovDoubleNum 2 ≠ 0) ∧
    (∀ P : List Int, ∀ d : Nat, IsMonic P d → ∀ m : Nat, 0 < m → ∀ Q : List Int,
      polyScale (m : Int) P ≠ polyMul [-11, 2, 4] Q) :=
  ⟨⟨v120_packing_chebyshev_exact.2.1, v120_packing_chebyshev_exact.2.2.2⟩,
   v120_covering_gap_and_annihilating_quad_exact.2.2,
   v120_covering_chebyshev_obstruction,
   v120_quad_4_2_neg11_non_integral⟩

end LatticeIsotropy
