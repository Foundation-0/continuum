-- SPDX-License-Identifier: MIT
import LatticeIsotropy.ZPhi
import LatticeIsotropy.ChebyshevObstruction
import LatticeIsotropy.V120Geometry

/-!
# Part C: Exact `V720 = V120 ∪ V600` Two-Orbit `H_4` Chamber Cone Covering & Chebyshev Obstruction

Pure `Init` Lean 4.36.0 (`[propext, Quot.sound]` ONLY; zero Mathlib, zero `Classical.choice`).

Proves (purely algebraically over `Z[phi]` and `Z[phi, sqrt(2)]`; the constructive real
`CReal` / `arccosCReal` / Niven upgrade lives in `SchurLatticeUpgrade.LatticeUpgrade`):
1. Exact `H_4` simple roots `(h4Root0, h4Root1, h4Root2, h4Root3)` in `Z[phi]^4` with uniform
   squared norm `8 - 4*phi` and exact Coxeter-Cartan Gram matrix (`-1/2`, `-1/2`, `-phi/2`).
2. Complete 600-vertex dual 120-cell `v600Cleared` (`2*sqrt(2) * V600` in `Z[phi]^4`, squared norm `= 8`,
   8 orbits: `24 + 64 + 64 + 64 + 96 + 96 + 96 + 96 = 600`), duplicate-free, plus the combined
   720-vertex lifted two-orbit shell `v720S2 = v120S2 ++ v600S2` (`length = 720`, `Nodup`,
   uniform squared norm `= 16`).
3. Exact Voronoi optimality on the fundamental `H_4` orthoscheme `Delta = cone(R0, R1, R2, R3)`:
   - For ALL 4 rays `R_k` and ALL 120 vertices `v ∈ v120Cleared`, `<R_k, v> <= <R_k, R0>` (ties `1, 2, 3, 4`).
   - For ALL 4 rays `R_k` and ALL 600 vertices `w ∈ v600Cleared`, `<R_k, w> <= <R_k, R3>` (ties `20, 5, 2, 1`).
   - All 4 simple reflections preserve `V120` (and are involutions); `V600` reflection invariance
     and full `S^3` Coxeter tiling are combined externally (`verify_lattice_isotropy.py` + Coxeter theory).
4. Exact `Z[phi, sqrt(2)]_{>= 0}` chamber cone covering theorem (`v720_chamber_cone_covering_bound`)
   over all cone points `x = a0*ray0 + a1*ray1 + a2*ray2 + a3*ray3` (`a_k >= 0` in `ZPhiSqrt2`):
     `(<x, ray0> >= 0 ∧ 151 * <x, ray0>^2 >= 4 * v720CosSqNum * ||x||^2) ∨`
     `(<x, ray3> >= 0 ∧ 151 * <x, ray3>^2 >= 4 * v720CosSqNum * ||x||^2)`
   where `v720CosSqNum = 96 + 121*phi + (57 + 86*phi)*sqrt(2)` (`cos^2 = v720CosSqNum / 604`),
   proved via entrywise-nonnegative quadratic-form certificates `M0` (`4 x 4`) on `Delta_0`
   and `M3` (`6 x 6`) on `Delta_3` (which extend by entrywise nonnegativity and bilinearity to `R_{>= 0}`).
5. Exact tightness witness `W1` (`Q_{01} ∈ Delta_0 ∩ Delta_3`): `<W1, ray0> = <W1, ray3>`,
   no nearer vertex across `V120 ∪ V600` (`bisW1_v720_nearest_and_tight`), and equality
   `151 * <W1, ray0>^2 = 4 * v720CosSqNum * ||W1||^2`.
6. Exact `V720` algebraic Chebyshev obstruction: `v720CovDoubleNum / 151` is annihilated by the
   primitive quartic `151*t^4 + 582*t^3 + 89*t^2 - 1822*t - 1759 = 0`, and the mod-151 unit
   obstruction rejects every monic integer polynomial (upgraded unconditionally to `CReal` Niven
   irrationality in `SchurLatticeUpgrade.LatticeUpgrade`).
-/

namespace LatticeIsotropy

/-! ## Section 1: Exact `H_4` Simple Roots & Coxeter-Cartan Matrix in `Z[phi]^4` -/

def h4Root0 : Vec4ZPhi := Vec4ZPhi.sub tetV1 tetV2
def h4Root1 : Vec4ZPhi := Vec4ZPhi.sub tetV2 tetV3
def h4Root2 : Vec4ZPhi := Vec4ZPhi.sub tetV3 tetV4
def h4Root3 : Vec4ZPhi := ⟨0, ZPhi.phiInvSq, ⟨1, -1⟩, 1⟩

def h4RootNormSq : ZPhi := ⟨8, -4⟩  -- 8 - 4*phi = 4*phi^-2

/-- Exact `H_4` Coxeter-Cartan Gram matrix (`1, -1/2, -1/2, -phi/2`). -/
theorem h4_simple_roots_coxeter_cartan_exact :
    Vec4ZPhi.normSq h4Root0 = h4RootNormSq ∧
    Vec4ZPhi.normSq h4Root1 = h4RootNormSq ∧
    Vec4ZPhi.normSq h4Root2 = h4RootNormSq ∧
    Vec4ZPhi.normSq h4Root3 = h4RootNormSq ∧
    ZPhi.ofInt 2 * Vec4ZPhi.dot h4Root0 h4Root1 = -h4RootNormSq ∧
    Vec4ZPhi.dot h4Root0 h4Root2 = 0 ∧
    Vec4ZPhi.dot h4Root0 h4Root3 = 0 ∧
    ZPhi.ofInt 2 * Vec4ZPhi.dot h4Root1 h4Root2 = -h4RootNormSq ∧
    Vec4ZPhi.dot h4Root1 h4Root3 = 0 ∧
    ZPhi.ofInt 2 * Vec4ZPhi.dot h4Root2 h4Root3 = -(ZPhi.phi * h4RootNormSq) := by
  decide

/-- Fundamental orthoscheme rays in `Z[phi]^4` (unnormalized):
    `R0 ∈ 2*V120` (norm^2 = 4), `R1 = tetV1 + tetV2`, `R2 = tetV1 + tetV2 + tetV3`,
    `R3 = (phi^2, phi^-1, phi^-1, phi^-1) ∈ 2*sqrt(2)*V600` (norm^2 = 8). -/
def h4Ray0 : Vec4ZPhi := tetV1
def h4Ray1 : Vec4ZPhi := Vec4ZPhi.add tetV1 tetV2
def h4Ray2 : Vec4ZPhi := Vec4ZPhi.add h4Ray1 tetV3
def h4Ray3 : Vec4ZPhi := ⟨ZPhi.phiSq, ZPhi.phiInv, ZPhi.phiInv, ZPhi.phiInv⟩

/-- Duality between the 4 fundamental rays and the 4 `H_4` simple roots:
    `<R_k, n_j> = 0` for `j != k`, and `<R_k, n_k> > 0` for all `k = 0..3`! -/
theorem h4_rays_dual_to_simple_roots :
    ZPhi.lt 0 (Vec4ZPhi.dot h4Ray0 h4Root0) ∧
    Vec4ZPhi.dot h4Ray0 h4Root1 = 0 ∧ Vec4ZPhi.dot h4Ray0 h4Root2 = 0 ∧ Vec4ZPhi.dot h4Ray0 h4Root3 = 0 ∧
    Vec4ZPhi.dot h4Ray1 h4Root0 = 0 ∧ ZPhi.lt 0 (Vec4ZPhi.dot h4Ray1 h4Root1) ∧
    Vec4ZPhi.dot h4Ray1 h4Root2 = 0 ∧ Vec4ZPhi.dot h4Ray1 h4Root3 = 0 ∧
    Vec4ZPhi.dot h4Ray2 h4Root0 = 0 ∧ Vec4ZPhi.dot h4Ray2 h4Root1 = 0 ∧
    ZPhi.lt 0 (Vec4ZPhi.dot h4Ray2 h4Root2) ∧ Vec4ZPhi.dot h4Ray2 h4Root3 = 0 ∧
    Vec4ZPhi.dot h4Ray3 h4Root0 = 0 ∧ Vec4ZPhi.dot h4Ray3 h4Root1 = 0 ∧
    Vec4ZPhi.dot h4Ray3 h4Root2 = 0 ∧ ZPhi.lt 0 (Vec4ZPhi.dot h4Ray3 h4Root3) := by
  decide

/-- Exact `H_4` reflection across mirror `n` (`||n||^2 = 4*phi^-2`, so `2 / ||n||^2 = phi^2 / 2`):
    `s_n(v) = v - ((<v, n> * phi^2) / 2) * n`. -/
def h4Reflect (n v : Vec4ZPhi) : Vec4ZPhi :=
  let c := Vec4ZPhi.dot v n * ZPhi.phiSq
  let h : ZPhi := ⟨c.a / 2, c.b / 2⟩
  Vec4ZPhi.sub v (Vec4ZPhi.scale h n)

/-- Boolean certificate for one simple reflection `s_n` acting on one vertex `v`:
    the cleared division by `2` is exact, `s_n` is an involution at `v`, preserves the squared norm `4`,
    and the image `s_n(v)` is again a member of `v120Cleared`. -/
def h4ReflectCheck (n v : Vec4ZPhi) : Bool :=
  let c := Vec4ZPhi.dot v n * ZPhi.phiSq
  decide (c.a % 2 = 0) && decide (c.b % 2 = 0) &&
  decide (h4Reflect n (h4Reflect n v) = v) &&
  decide (Vec4ZPhi.normSq (h4Reflect n v) = ZPhi.ofInt 4) &&
  v120Cleared.contains (h4Reflect n v)

/-- All 4 `H_4` simple reflections are exact involutions on `v120Cleared` (exact cleared division,
    norm preserved) and map every vertex of `v120Cleared` back into `v120Cleared`. -/
theorem h4_reflections_involution_on_v120 :
    ∀ n ∈ [h4Root0, h4Root1, h4Root2, h4Root3],
      v120Cleared.all (fun v => h4ReflectCheck n v) = true := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Membership closure: every `H_4` simple reflection maps `v120Cleared` into itself. -/
theorem h4_reflections_preserve_v120 :
    ∀ n ∈ [h4Root0, h4Root1, h4Root2, h4Root3],
      ∀ v ∈ v120Cleared, h4Reflect n v ∈ v120Cleared := by
  intro n hn v hv
  have h := List.all_eq_true.mp (h4_reflections_involution_on_v120 n hn) v hv
  simp only [h4ReflectCheck, Bool.and_eq_true] at h
  exact List.mem_of_elem_eq_true h.2

/-- Every `H_4` simple reflection is an exact involution on `v120Cleared`. -/
theorem h4_reflections_involutive_on_v120 :
    ∀ n ∈ [h4Root0, h4Root1, h4Root2, h4Root3],
      ∀ v ∈ v120Cleared, h4Reflect n (h4Reflect n v) = v := by
  intro n hn v hv
  have h := List.all_eq_true.mp (h4_reflections_involution_on_v120 n hn) v hv
  simp only [h4ReflectCheck, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2

/-! ## Section 2: Complete 600-Vertex Dual 120-Cell `v600Cleared` & Voronoi Optimality on `Delta` -/

def v600Orbit1 : List Vec4ZPhi :=  -- 24: perms of (±2, ±2, 0, 0)
  let s : List ZPhi := [ZPhi.ofInt 2, ZPhi.ofInt (-2)]
  let pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  pairs.flatMap fun (i, j) =>
    s.flatMap fun a =>
      s.map fun b =>
        let c (k : Nat) : ZPhi := if k == i then a else if k == j then b else 0
        ⟨c 0, c 1, c 2, c 3⟩

private def perms13 (a b : ZPhi) : List Vec4ZPhi :=
  [⟨a, b, b, b⟩, ⟨b, a, b, b⟩, ⟨b, b, a, b⟩, ⟨b, b, b, a⟩]

private def signedOrbit13 (x y : ZPhi) : List Vec4ZPhi :=
  let s : List ZPhi := [1, -1]
  s.flatMap fun s0 => s.flatMap fun s1 => s.flatMap fun s2 => s.flatMap fun s3 =>
    [⟨s0 * x, s1 * y, s2 * y, s3 * y⟩,
     ⟨s0 * y, s1 * x, s2 * y, s3 * y⟩,
     ⟨s0 * y, s1 * y, s2 * x, s3 * y⟩,
     ⟨s0 * y, s1 * y, s2 * y, s3 * x⟩]

def v600Orbit2 : List Vec4ZPhi := signedOrbit13 ZPhi.sqrt5 1         -- 64
def v600Orbit3 : List Vec4ZPhi := signedOrbit13 ZPhi.phiInvSq ZPhi.phi -- 64
def v600Orbit4 : List Vec4ZPhi := signedOrbit13 ZPhi.phiSq ZPhi.phiInv -- 64

def v600Orbit5 : List Vec4ZPhi :=  -- 96: even perms of (±phi^2, ±phi^-2, ±1, 0)
  let s : List ZPhi := [1, -1]
  s.flatMap fun s0 => s.flatMap fun s1 => s.flatMap fun s2 =>
    evenPerms4 (s0 * ZPhi.phiSq) (s1 * ZPhi.phiInvSq) (s2 * 1) 0

def v600Orbit6 : List Vec4ZPhi :=  -- 96: even perms of (±sqrt5, ±phi^-1, ±phi, 0)
  let s : List ZPhi := [1, -1]
  s.flatMap fun s0 => s.flatMap fun s1 => s.flatMap fun s2 =>
    evenPerms4 (s0 * ZPhi.sqrt5) (s1 * ZPhi.phiInv) (s2 * ZPhi.phi) 0

def v600Orbit7a : List Vec4ZPhi :=  -- 96 (s0 = +1): even perms of (+2, ±1, ±phi, ±phi^-1)
  let s : List ZPhi := [1, -1]
  s.flatMap fun s1 => s.flatMap fun s2 => s.flatMap fun s3 =>
    evenPerms4 (ZPhi.ofInt 2) (s1 * 1) (s2 * ZPhi.phi) (s3 * ZPhi.phiInv)

def v600Orbit7b : List Vec4ZPhi :=  -- 96 (s0 = -1): even perms of (-2, ±1, ±phi, ±phi^-1)
  let s : List ZPhi := [1, -1]
  s.flatMap fun s1 => s.flatMap fun s2 => s.flatMap fun s3 =>
    evenPerms4 (ZPhi.ofInt (-2)) (s1 * 1) (s2 * ZPhi.phi) (s3 * ZPhi.phiInv)

def v600Orbits : List (List Vec4ZPhi) :=
  [v600Orbit1, v600Orbit2, v600Orbit3, v600Orbit4, v600Orbit5, v600Orbit6, v600Orbit7a, v600Orbit7b]

def v600Cleared : List Vec4ZPhi := v600Orbits.flatten

theorem v600_orbit_sizes_and_card_600 :
    v600Orbit1.length = 24 ∧ v600Orbit2.length = 64 ∧ v600Orbit3.length = 64 ∧
    v600Orbit4.length = 64 ∧ v600Orbit5.length = 96 ∧ v600Orbit6.length = 96 ∧
    v600Orbit7a.length = 96 ∧ v600Orbit7b.length = 96 ∧
    v600Cleared.length = 600 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp only [v600Cleared, v600Orbits, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil]
  have h1 : v600Orbit1.length = 24 := by decide
  have h2 : v600Orbit2.length = 64 := by decide
  have h3 : v600Orbit3.length = 64 := by decide
  have h4 : v600Orbit4.length = 64 := by decide
  have h5 : v600Orbit5.length = 96 := by decide
  have h6 : v600Orbit6.length = 96 := by decide
  have h7a : v600Orbit7a.length = 96 := by decide
  have h7b : v600Orbit7b.length = 96 := by decide
  omega

private theorem mem_v600_iff_mem_orbit (w : Vec4ZPhi) :
    w ∈ v600Cleared ↔
      w ∈ v600Orbit1 ∨ w ∈ v600Orbit2 ∨ w ∈ v600Orbit3 ∨ w ∈ v600Orbit4 ∨
      w ∈ v600Orbit5 ∨ w ∈ v600Orbit6 ∨ w ∈ v600Orbit7a ∨ w ∈ v600Orbit7b := by
  simp only [v600Cleared, v600Orbits, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]

theorem v600_unit_norm_cleared :
    ∀ w ∈ v600Cleared, Vec4ZPhi.normSq w = ZPhi.ofInt 8 := by
  have c1 : v600Orbit1.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  have c2 : v600Orbit2.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  have c3 : v600Orbit3.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  have c4 : v600Orbit4.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  have c5 : v600Orbit5.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  have c6 : v600Orbit6.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  have c7a : v600Orbit7a.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  have c7b : v600Orbit7b.all (fun w => decide (Vec4ZPhi.normSq w = ZPhi.ofInt 8)) = true := by decide
  intro w hw
  rcases (mem_v600_iff_mem_orbit w).mp hw with h | h | h | h | h | h | h | h
  · exact of_decide_eq_true (List.all_eq_true.mp c1 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c2 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c3 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c4 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c5 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c6 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c7a w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c7b w h)

/-- Orbit-separating key `(sum_i x_i^4, sum_i x_i^6)`: constant on each of the 7 sign/permutation
    orbits of `v600Cleared` and pairwise distinct across them. -/
def v600Key (w : Vec4ZPhi) : ZPhi × ZPhi :=
  let p4 (x : ZPhi) : ZPhi := (x * x) * (x * x)
  let p6 (x : ZPhi) : ZPhi := (x * x) * (x * x) * (x * x)
  (p4 w.x0 + p4 w.x1 + p4 w.x2 + p4 w.x3, p6 w.x0 + p6 w.x1 + p6 w.x2 + p6 w.x3)

/-- Number of coordinates equal to `+2`; separates `v600Orbit7a` (exactly one) from `v600Orbit7b` (none). -/
def countPlusTwo (w : Vec4ZPhi) : Nat :=
  (if w.x0 = ZPhi.ofInt 2 then 1 else 0) + (if w.x1 = ZPhi.ofInt 2 then 1 else 0) +
  (if w.x2 = ZPhi.ofInt 2 then 1 else 0) + (if w.x3 = ZPhi.ofInt 2 then 1 else 0)

/-- `A ++ B` is duplicate-free if `A` and `B` are, and a key function is constantly `k` on `A`
    and never `k` on `B`. -/
theorem nodup_append_of_key {α β : Type} [DecidableEq β] (f : α → β) (k : β)
    {A B : List α} (hA : A.Nodup) (hB : B.Nodup)
    (hfA : A.all (fun a => decide (f a = k)) = true)
    (hfB : B.all (fun b => decide (f b ≠ k)) = true) : (A ++ B).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_append]
  refine ⟨hA, hB, ?_⟩
  intro a ha b hb hab
  have h1 := of_decide_eq_true (List.all_eq_true.mp hfA a ha)
  have h2 := of_decide_eq_true (List.all_eq_true.mp hfB b hb)
  subst hab
  exact h2 h1

/-- `v600Cleared` is duplicate-free: each orbit is duplicate-free (kernel `listNoDup` check)
    and distinct orbits are separated by `v600Key` (and `countPlusTwo` for `7a` vs `7b`). -/
theorem v600_nodup : v600Cleared.Nodup := by
  simp only [v600Cleared, v600Orbits, List.flatten_cons, List.flatten_nil, List.append_nil]
  have n1 : v600Orbit1.Nodup := listNoDup_sound _ (by decide +kernel)
  have n2 : v600Orbit2.Nodup := listNoDup_sound _ (by decide +kernel)
  have n3 : v600Orbit3.Nodup := listNoDup_sound _ (by decide +kernel)
  have n4 : v600Orbit4.Nodup := listNoDup_sound _ (by decide +kernel)
  have n5 : v600Orbit5.Nodup := listNoDup_sound _ (by decide +kernel)
  have n6 : v600Orbit6.Nodup := listNoDup_sound _ (by decide +kernel)
  have n7a : v600Orbit7a.Nodup := listNoDup_sound _ (by decide +kernel)
  have n7b : v600Orbit7b.Nodup := listNoDup_sound _ (by decide +kernel)
  have m7 := nodup_append_of_key countPlusTwo 1 n7a n7b (by decide +kernel) (by decide +kernel)
  have m6 := nodup_append_of_key v600Key (v600Key (v600Orbit6.headD ⟨0, 0, 0, 0⟩)) n6 m7 (by decide +kernel) (by decide +kernel)
  have m5 := nodup_append_of_key v600Key (v600Key (v600Orbit5.headD ⟨0, 0, 0, 0⟩)) n5 m6 (by decide +kernel) (by decide +kernel)
  have m4 := nodup_append_of_key v600Key (v600Key (v600Orbit4.headD ⟨0, 0, 0, 0⟩)) n4 m5 (by decide +kernel) (by decide +kernel)
  have m3 := nodup_append_of_key v600Key (v600Key (v600Orbit3.headD ⟨0, 0, 0, 0⟩)) n3 m4 (by decide +kernel) (by decide +kernel)
  have m2 := nodup_append_of_key v600Key (v600Key (v600Orbit2.headD ⟨0, 0, 0, 0⟩)) n2 m3 (by decide +kernel) (by decide +kernel)
  exact nodup_append_of_key v600Key (v600Key (v600Orbit1.headD ⟨0, 0, 0, 0⟩)) n1 m2 (by decide +kernel) (by decide +kernel)

theorem h4Ray3_in_v600 : h4Ray3 ∈ v600Cleared := by
  rw [mem_v600_iff_mem_orbit]
  right; right; right; left; decide

/-- Voronoi optimality of `h4Ray0` (`P_0 ∈ V120`) at ALL 4 fundamental rays of `Delta`
    over ALL 120 vertices of `V120` (hence by linearity for EVERY cone point `x ∈ Delta`!). -/
theorem v120_voronoi_optimal_on_h4_chamber :
    ∀ R ∈ [h4Ray0, h4Ray1, h4Ray2, h4Ray3],
      ∀ v ∈ v120Cleared, ZPhi.le (Vec4ZPhi.dot R v) (Vec4ZPhi.dot R h4Ray0) := by
  have c0 : v120Cleared.all (fun v => decide (ZPhi.le (Vec4ZPhi.dot h4Ray0 v) (Vec4ZPhi.dot h4Ray0 h4Ray0))) = true := by decide
  have c1 : v120Cleared.all (fun v => decide (ZPhi.le (Vec4ZPhi.dot h4Ray1 v) (Vec4ZPhi.dot h4Ray1 h4Ray0))) = true := by decide
  have c2 : v120Cleared.all (fun v => decide (ZPhi.le (Vec4ZPhi.dot h4Ray2 v) (Vec4ZPhi.dot h4Ray2 h4Ray0))) = true := by decide
  have c3 : v120Cleared.all (fun v => decide (ZPhi.le (Vec4ZPhi.dot h4Ray3 v) (Vec4ZPhi.dot h4Ray3 h4Ray0))) = true := by decide
  intro R hR v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp c0 v hv)
  · exact of_decide_eq_true (List.all_eq_true.mp c1 v hv)
  · exact of_decide_eq_true (List.all_eq_true.mp c2 v hv)
  · exact of_decide_eq_true (List.all_eq_true.mp c3 v hv)

private theorem v600_ray_optimal (R : Vec4ZPhi)
    (c1 : v600Orbit1.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true)
    (c2 : v600Orbit2.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true)
    (c3 : v600Orbit3.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true)
    (c4 : v600Orbit4.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true)
    (c5 : v600Orbit5.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true)
    (c6 : v600Orbit6.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true)
    (c7a : v600Orbit7a.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true)
    (c7b : v600Orbit7b.all (fun w => decide (ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3))) = true) :
    ∀ w ∈ v600Cleared, ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3) := by
  intro w hw
  rcases (mem_v600_iff_mem_orbit w).mp hw with h | h | h | h | h | h | h | h
  · exact of_decide_eq_true (List.all_eq_true.mp c1 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c2 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c3 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c4 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c5 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c6 w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c7a w h)
  · exact of_decide_eq_true (List.all_eq_true.mp c7b w h)

/-- Voronoi optimality of `h4Ray3` (`P_3 ∈ V600`) at ALL 4 fundamental rays of `Delta`
    over ALL 600 vertices of `V600` (hence by linearity for EVERY cone point `x ∈ Delta`!). -/
theorem v600_voronoi_optimal_on_h4_chamber :
    ∀ R ∈ [h4Ray0, h4Ray1, h4Ray2, h4Ray3],
      ∀ w ∈ v600Cleared, ZPhi.le (Vec4ZPhi.dot R w) (Vec4ZPhi.dot R h4Ray3) := by
  have o0 := v600_ray_optimal h4Ray0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have o1 := v600_ray_optimal h4Ray1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have o2 := v600_ray_optimal h4Ray2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have o3 := v600_ray_optimal h4Ray3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro R hR w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact o0 w hw
  · exact o1 w hw
  · exact o2 w hw
  · exact o3 w hw

/-! ## Section 3: Exact Global `V720` Covering Theorem over `Z[phi, sqrt(2)]` -/

/-- Cleared fundamental rays in `ZPhiSqrt2^4`:
    `ray0 = 4 * P0` (`||ray0||^2 = 16`), `ray3 = 4 * P3` (`||ray3||^2 = 16`),
    so `P0` and `P3` have EQUAL norm `4`, and the bisector hyperplane is `<x, ray0> = <x, ray3>`! -/
def ray0 : Vec4S2 := ⟨ZPhiSqrt2.ofInt 4, 0, 0, 0⟩
def ray1 : Vec4S2 := ⟨⟨⟨2, 1⟩, 0⟩, 1, ⟨ZPhi.phiInv, 0⟩, 0⟩
def ray2 : Vec4S2 := ⟨⟨⟨2, 2⟩, 0⟩, 1, ⟨ZPhi.phi, 0⟩, ⟨ZPhi.phiInv, 0⟩⟩
def ray3 : Vec4S2 := ⟨⟨0, ZPhi.phiSq⟩, ⟨0, ZPhi.phiInv⟩, ⟨0, ZPhi.phiInv⟩, ⟨0, ZPhi.phiInv⟩⟩

theorem ray0_ray3_equal_normSq_16 :
    Vec4S2.normSq ray0 = ZPhiSqrt2.ofInt 16 ∧ Vec4S2.normSq ray3 = ZPhiSqrt2.ofInt 16 := by decide

/-- Exact positive bisector offsets `d_k` separating `ray0` (`Delta_0`) from `ray1, ray2, ray3` (`Delta_3`). -/
def bisD0 : ZPhiSqrt2 := Vec4S2.dot ray0 (ray0 - ray3)
def bisD1 : ZPhiSqrt2 := Vec4S2.dot ray1 (ray3 - ray0)
def bisD2 : ZPhiSqrt2 := Vec4S2.dot ray2 (ray3 - ray0)
def bisD3 : ZPhiSqrt2 := Vec4S2.dot ray3 (ray3 - ray0)

theorem bis_offsets_pos :
    ZPhiSqrt2.nonneg bisD0 ∧ bisD0 ≠ 0 ∧
    ZPhiSqrt2.nonneg bisD1 ∧ bisD1 ≠ 0 ∧
    ZPhiSqrt2.nonneg bisD2 ∧ bisD2 ≠ 0 ∧
    ZPhiSqrt2.nonneg bisD3 ∧ bisD3 ≠ 0 ∧
    bisD3 = bisD0 := by
  decide

/-- The three exact bisector intersection rays `W_k = d_k * ray0 + d_0 * ray_k` on `H_{03}`.
    `W1` is the exact tight global worst-case covering witness (`Q_{01}`, `theta = 13.89227844 deg`). -/
def bisW1 : Vec4S2 := Vec4S2.scale bisD1 ray0 + Vec4S2.scale bisD0 ray1
def bisW2 : Vec4S2 := Vec4S2.scale bisD2 ray0 + Vec4S2.scale bisD0 ray2
def bisW3 : Vec4S2 := Vec4S2.scale bisD3 ray0 + Vec4S2.scale bisD0 ray3

theorem bisW_on_bisector :
    Vec4S2.dot bisW1 ray0 = Vec4S2.dot bisW1 ray3 ∧
    Vec4S2.dot bisW2 ray0 = Vec4S2.dot bisW2 ray3 ∧
    Vec4S2.dot bisW3 ray0 = Vec4S2.dot bisW3 ray3 := by
  decide

/-- Exact global covering cosine squared numerator:
    `cos^2(theta_cov(V720)) = (96 + 121*phi + (57 + 86*phi)*sqrt(2)) / 604`. -/
def v720CosSqNum : ZPhiSqrt2 := ⟨⟨96, 121⟩, ⟨57, 86⟩⟩

/-- Exact link between `cos^2 = v720CosSqNum / 604` and double-angle `y720 = 2*cos(2*theta) = v720CovDoubleNum / 151`:
    `4 * (v720CosSqNum / 604) - 2 = v720CovDoubleNum / 151`. -/
theorem v720_cosSq_to_double_angle_exact :
    v720CosSqNum - ZPhiSqrt2.ofInt 302 = v720CovDoubleNum := by decide

/-- Extreme rays of `Delta_0` (4 rays) and `Delta_3` (6 rays). -/
def raysD0 : Fin 4 → Vec4S2
  | ⟨0, _⟩ => ray0 | ⟨1, _⟩ => bisW1 | ⟨2, _⟩ => bisW2 | ⟨3, _⟩ => bisW3

def raysD3 : Fin 6 → Vec4S2
  | ⟨0, _⟩ => ray1 | ⟨1, _⟩ => ray2 | ⟨2, _⟩ => ray3
  | ⟨3, _⟩ => bisW1 | ⟨4, _⟩ => bisW2 | ⟨5, _⟩ => bisW3

/-- Bilinear certificate form `B_u(r, s) = 151 * <r, u> * <s, u> - 4 * v720CosSqNum * <r, s>`. -/
def certForm (u r s : Vec4S2) : ZPhiSqrt2 :=
  ZPhiSqrt2.ofInt 151 * (Vec4S2.dot r u * Vec4S2.dot s u) -
  (ZPhiSqrt2.ofInt 4 * v720CosSqNum) * Vec4S2.dot r s

/-- ALL 16 entries of `M^(0)` (`Delta_0`, 4 x 4) are `>= 0` in `ZPhiSqrt2`, with EXACT equality `M^(0)[1,1] = 0` at `W1`! -/
theorem certMatrix_D0_nonneg_and_tight :
    (∀ j k : Fin 4, ZPhiSqrt2.nonneg (certForm ray0 (raysD0 j) (raysD0 k))) ∧
    certForm ray0 bisW1 bisW1 = 0 := by
  decide

/-- ALL 36 entries of `M^(3)` (`Delta_3`, 6 x 6) are `>= 0` in `ZPhiSqrt2`, with EXACT equality `M^(3)[3,3] = 0` at `W1`! -/
theorem certMatrix_D3_nonneg_and_tight :
    (∀ j k : Fin 6, ZPhiSqrt2.nonneg (certForm ray3 (raysD3 j) (raysD3 k))) ∧
    certForm ray3 bisW1 bisW1 = 0 := by
  decide

/-- Bilinearity of `certForm u` in both arguments. -/
private theorem certForm_add_left (u r1 r2 s : Vec4S2) :
    certForm u (r1 + r2) s = certForm u r1 s + certForm u r2 s := by
  simp only [certForm, Vec4S2.dot_add_left, ZPhiSqrt2.right_distrib, ZPhiSqrt2.left_distrib,
             ZPhiSqrt2.sub_eq_add_neg, ZPhiSqrt2.neg_add]
  ac_rfl

private theorem certForm_add_right (u r s1 s2 : Vec4S2) :
    certForm u r (s1 + s2) = certForm u r s1 + certForm u r s2 := by
  simp only [certForm, Vec4S2.dot_add_right, Vec4S2.dot_add_left, ZPhiSqrt2.left_distrib,
             ZPhiSqrt2.sub_eq_add_neg, ZPhiSqrt2.neg_add]
  ac_rfl

private theorem certForm_scale_left (u : Vec4S2) (c : ZPhiSqrt2) (r s : Vec4S2) :
    certForm u (Vec4S2.scale c r) s = c * certForm u r s := by
  simp only [certForm, Vec4S2.dot_scale_left, ZPhiSqrt2.mul_sub]
  have e1 : ZPhiSqrt2.ofInt 151 * (c * Vec4S2.dot r u * Vec4S2.dot s u) =
      c * (ZPhiSqrt2.ofInt 151 * (Vec4S2.dot r u * Vec4S2.dot s u)) := by ac_rfl
  have e2 : ZPhiSqrt2.ofInt 4 * v720CosSqNum * (c * Vec4S2.dot r s) =
      c * (ZPhiSqrt2.ofInt 4 * v720CosSqNum * Vec4S2.dot r s) := by ac_rfl
  rw [e1, e2]

private theorem certForm_scale_right (u : Vec4S2) (c : ZPhiSqrt2) (r s : Vec4S2) :
    certForm u r (Vec4S2.scale c s) = c * certForm u r s := by
  simp only [certForm, Vec4S2.dot_scale_right, Vec4S2.dot_scale_left, ZPhiSqrt2.mul_sub]
  have e1 : ZPhiSqrt2.ofInt 151 * (Vec4S2.dot r u * (c * Vec4S2.dot s u)) =
      c * (ZPhiSqrt2.ofInt 151 * (Vec4S2.dot r u * Vec4S2.dot s u)) := by ac_rfl
  have e2 : ZPhiSqrt2.ofInt 4 * v720CosSqNum * (c * Vec4S2.dot r s) =
      c * (ZPhiSqrt2.ofInt 4 * v720CosSqNum * Vec4S2.dot r s) := by ac_rfl
  rw [e1, e2]

/-- General positive-entry quadratic form lemma: if `certForm u v_j v_k >= 0` for all `j, k`
    and `c_j >= 0`, then `certForm u (sum c_j v_j) (sum c_j v_j) >= 0`! -/
private theorem certForm_cone4_nonneg (u : Vec4S2) (v : Fin 4 → Vec4S2)
    (hM : ∀ j k : Fin 4, ZPhiSqrt2.nonneg (certForm u (v j) (v k)))
    (c0 c1 c2 c3 : ZPhiSqrt2)
    (hc0 : ZPhiSqrt2.nonneg c0) (hc1 : ZPhiSqrt2.nonneg c1)
    (hc2 : ZPhiSqrt2.nonneg c2) (hc3 : ZPhiSqrt2.nonneg c3) :
    let w := Vec4S2.scale c0 (v ⟨0, by omega⟩) + Vec4S2.scale c1 (v ⟨1, by omega⟩) +
             Vec4S2.scale c2 (v ⟨2, by omega⟩) + Vec4S2.scale c3 (v ⟨3, by omega⟩)
    ZPhiSqrt2.nonneg (certForm u w w) := by
  intro w
  have hrow : ∀ (j : Fin 4), ZPhiSqrt2.nonneg (certForm u (v j) w) := by
    intro j
    dsimp only [w]
    simp only [certForm_add_right, certForm_scale_right]
    exact ZPhiSqrt2.nonneg_add
      (ZPhiSqrt2.nonneg_add
        (ZPhiSqrt2.nonneg_add
          (ZPhiSqrt2.nonneg_mul hc0 (hM j ⟨0, by omega⟩))
          (ZPhiSqrt2.nonneg_mul hc1 (hM j ⟨1, by omega⟩)))
        (ZPhiSqrt2.nonneg_mul hc2 (hM j ⟨2, by omega⟩)))
      (ZPhiSqrt2.nonneg_mul hc3 (hM j ⟨3, by omega⟩))
  conv => arg 1; arg 2; dsimp only [w]
  simp only [certForm_add_left, certForm_scale_left]
  exact ZPhiSqrt2.nonneg_add
    (ZPhiSqrt2.nonneg_add
      (ZPhiSqrt2.nonneg_add
        (ZPhiSqrt2.nonneg_mul hc0 (hrow ⟨0, by omega⟩))
        (ZPhiSqrt2.nonneg_mul hc1 (hrow ⟨1, by omega⟩)))
      (ZPhiSqrt2.nonneg_mul hc2 (hrow ⟨2, by omega⟩)))
    (ZPhiSqrt2.nonneg_mul hc3 (hrow ⟨3, by omega⟩))

private theorem certForm_cone6_nonneg (u : Vec4S2) (v : Fin 6 → Vec4S2)
    (hM : ∀ j k : Fin 6, ZPhiSqrt2.nonneg (certForm u (v j) (v k)))
    (c0 c1 c2 c3 c4 c5 : ZPhiSqrt2)
    (hc0 : ZPhiSqrt2.nonneg c0) (hc1 : ZPhiSqrt2.nonneg c1)
    (hc2 : ZPhiSqrt2.nonneg c2) (hc3 : ZPhiSqrt2.nonneg c3)
    (hc4 : ZPhiSqrt2.nonneg c4) (hc5 : ZPhiSqrt2.nonneg c5) :
    let w := Vec4S2.scale c0 (v ⟨0, by omega⟩) + Vec4S2.scale c1 (v ⟨1, by omega⟩) +
             Vec4S2.scale c2 (v ⟨2, by omega⟩) + Vec4S2.scale c3 (v ⟨3, by omega⟩) +
             Vec4S2.scale c4 (v ⟨4, by omega⟩) + Vec4S2.scale c5 (v ⟨5, by omega⟩)
    ZPhiSqrt2.nonneg (certForm u w w) := by
  intro w
  have hrow : ∀ (j : Fin 6), ZPhiSqrt2.nonneg (certForm u (v j) w) := by
    intro j
    dsimp only [w]
    simp only [certForm_add_right, certForm_scale_right]
    exact ZPhiSqrt2.nonneg_add
      (ZPhiSqrt2.nonneg_add
        (ZPhiSqrt2.nonneg_add
          (ZPhiSqrt2.nonneg_add
            (ZPhiSqrt2.nonneg_add
              (ZPhiSqrt2.nonneg_mul hc0 (hM j ⟨0, by omega⟩))
              (ZPhiSqrt2.nonneg_mul hc1 (hM j ⟨1, by omega⟩)))
            (ZPhiSqrt2.nonneg_mul hc2 (hM j ⟨2, by omega⟩)))
          (ZPhiSqrt2.nonneg_mul hc3 (hM j ⟨3, by omega⟩)))
        (ZPhiSqrt2.nonneg_mul hc4 (hM j ⟨4, by omega⟩)))
      (ZPhiSqrt2.nonneg_mul hc5 (hM j ⟨5, by omega⟩))
  conv => arg 1; arg 2; dsimp only [w]
  simp only [certForm_add_left, certForm_scale_left]
  exact ZPhiSqrt2.nonneg_add
    (ZPhiSqrt2.nonneg_add
      (ZPhiSqrt2.nonneg_add
        (ZPhiSqrt2.nonneg_add
          (ZPhiSqrt2.nonneg_add
            (ZPhiSqrt2.nonneg_mul hc0 (hrow ⟨0, by omega⟩))
            (ZPhiSqrt2.nonneg_mul hc1 (hrow ⟨1, by omega⟩)))
          (ZPhiSqrt2.nonneg_mul hc2 (hrow ⟨2, by omega⟩)))
        (ZPhiSqrt2.nonneg_mul hc3 (hrow ⟨3, by omega⟩)))
      (ZPhiSqrt2.nonneg_mul hc4 (hrow ⟨4, by omega⟩)))
    (ZPhiSqrt2.nonneg_mul hc5 (hrow ⟨5, by omega⟩))

/-- General point in the closed fundamental `H_4` orthoscheme `Delta = cone(ray0, ray1, ray2, ray3)`. -/
def conePoint (a0 a1 a2 a3 : ZPhiSqrt2) : Vec4S2 :=
  Vec4S2.scale a0 ray0 + Vec4S2.scale a1 ray1 + Vec4S2.scale a2 ray2 + Vec4S2.scale a3 ray3

private theorem vec4s2_ext {u v : Vec4S2}
    (h0 : u.x0 = v.x0) (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.x3 = v.x3) : u = v := by
  cases u; cases v; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

private theorem cone_decomp_D0 (a0 a1 a2 a3 : ZPhiSqrt2) :
    let L := a0 * bisD0
    let R := a1 * bisD1 + a2 * bisD2 + a3 * bisD3
    Vec4S2.scale bisD0 (conePoint a0 a1 a2 a3) =
      Vec4S2.scale (L - R) (raysD0 ⟨0, by omega⟩) +
      Vec4S2.scale a1 (raysD0 ⟨1, by omega⟩) +
      Vec4S2.scale a2 (raysD0 ⟨2, by omega⟩) +
      Vec4S2.scale a3 (raysD0 ⟨3, by omega⟩) := by
  intro L R
  have hcoord : ∀ (r0 r1 r2 r3 : ZPhiSqrt2),
      bisD0 * (a0 * r0 + a1 * r1 + a2 * r2 + a3 * r3) =
      (a0 * bisD0 - (a1 * bisD1 + a2 * bisD2 + a3 * bisD3)) * r0 +
      a1 * (bisD1 * r0 + bisD0 * r1) +
      a2 * (bisD2 * r0 + bisD0 * r2) +
      a3 * (bisD3 * r0 + bisD0 * r3) := by
    intro r0 r1 r2 r3
    simp only [ZPhiSqrt2.left_distrib, ZPhiSqrt2.right_distrib,
               ZPhiSqrt2.sub_eq_add_neg, ZPhiSqrt2.neg_add, ZPhiSqrt2.neg_mul]
    have e0 : bisD0 * (a0 * r0) = a0 * bisD0 * r0 := by ac_rfl
    have e1 : bisD0 * (a1 * r1) = a1 * (bisD0 * r1) := by ac_rfl
    have e2 : bisD0 * (a2 * r2) = a2 * (bisD0 * r2) := by ac_rfl
    have e3 : bisD0 * (a3 * r3) = a3 * (bisD0 * r3) := by ac_rfl
    have c1 : a1 * bisD1 * r0 = a1 * (bisD1 * r0) := by ac_rfl
    have c2 : a2 * bisD2 * r0 = a2 * (bisD2 * r0) := by ac_rfl
    have c3 : a3 * bisD3 * r0 = a3 * (bisD3 * r0) := by ac_rfl
    rw [e0, e1, e2, e3, c1, c2, c3]
    apply ZPhiSqrt2.ext <;> apply ZPhi.ext <;> simp <;> omega
  apply vec4s2_ext <;>
  simp only [conePoint, raysD0, bisW1, bisW2, bisW3, Vec4S2.scale, Vec4S2.add_x0, Vec4S2.add_x1,
             Vec4S2.add_x2, Vec4S2.add_x3, L, R] <;>
  exact hcoord _ _ _ _

private theorem cone_decomp_D3 (a0 a1 a2 a3 : ZPhiSqrt2) :
    let L := a0 * bisD0
    let R := a1 * bisD1 + a2 * bisD2 + a3 * bisD3
    Vec4S2.scale R (conePoint a0 a1 a2 a3) =
      Vec4S2.scale (a1 * (R - L)) (raysD3 ⟨0, by omega⟩) +
      Vec4S2.scale (a2 * (R - L)) (raysD3 ⟨1, by omega⟩) +
      Vec4S2.scale (a3 * (R - L)) (raysD3 ⟨2, by omega⟩) +
      Vec4S2.scale (a0 * a1) (raysD3 ⟨3, by omega⟩) +
      Vec4S2.scale (a0 * a2) (raysD3 ⟨4, by omega⟩) +
      Vec4S2.scale (a0 * a3) (raysD3 ⟨5, by omega⟩) := by
  intro L R
  have hcoord : ∀ (r0 r1 r2 r3 : ZPhiSqrt2),
      R * (a0 * r0 + a1 * r1 + a2 * r2 + a3 * r3) =
      (a1 * (R - L)) * r1 + (a2 * (R - L)) * r2 + (a3 * (R - L)) * r3 +
      (a0 * a1) * (bisD1 * r0 + bisD0 * r1) +
      (a0 * a2) * (bisD2 * r0 + bisD0 * r2) +
      (a0 * a3) * (bisD3 * r0 + bisD0 * r3) := by
    intro r0 r1 r2 r3
    simp only [ZPhiSqrt2.left_distrib, ZPhiSqrt2.right_distrib,
               ZPhiSqrt2.sub_eq_add_neg, ZPhiSqrt2.mul_neg, ZPhiSqrt2.neg_mul]
    have hR0 : R * (a0 * r0) = a0 * a1 * (bisD1 * r0) + a0 * a2 * (bisD2 * r0) + a0 * a3 * (bisD3 * r0) := by
      dsimp only [R]; simp only [ZPhiSqrt2.right_distrib]
      have f1 : a1 * bisD1 * (a0 * r0) = a0 * a1 * (bisD1 * r0) := by ac_rfl
      have f2 : a2 * bisD2 * (a0 * r0) = a0 * a2 * (bisD2 * r0) := by ac_rfl
      have f3 : a3 * bisD3 * (a0 * r0) = a0 * a3 * (bisD3 * r0) := by ac_rfl
      rw [f1, f2, f3]
    have e1 : R * (a1 * r1) = a1 * R * r1 := by ac_rfl
    have e2 : R * (a2 * r2) = a2 * R * r2 := by ac_rfl
    have e3 : R * (a3 * r3) = a3 * R * r3 := by ac_rfl
    have c1 : a1 * L * r1 = a0 * a1 * (bisD0 * r1) := by dsimp only [L]; ac_rfl
    have c2 : a2 * L * r2 = a0 * a2 * (bisD0 * r2) := by dsimp only [L]; ac_rfl
    have c3 : a3 * L * r3 = a0 * a3 * (bisD0 * r3) := by dsimp only [L]; ac_rfl
    rw [hR0, e1, e2, e3, c1, c2, c3]
    apply ZPhiSqrt2.ext <;> apply ZPhi.ext <;> simp <;> omega
  apply vec4s2_ext <;>
  simp only [conePoint, raysD3, bisW1, bisW2, bisW3, Vec4S2.scale, Vec4S2.add_x0, Vec4S2.add_x1,
             Vec4S2.add_x2, Vec4S2.add_x3, L, R] <;>
  exact hcoord _ _ _ _

/-- Every `Z[phi, sqrt(2)]_{>= 0}` cone point in the fundamental `H_4` orthoscheme `Delta` has
    nonnegative inner products with both winning centers `ray0` and `ray3` (justifying the
    acute-angle `cos >= 0` reading of the squared-cosine bound). -/
theorem v720_chamber_cone_dots_nonneg (a0 a1 a2 a3 : ZPhiSqrt2)
    (h0 : ZPhiSqrt2.nonneg a0) (h1 : ZPhiSqrt2.nonneg a1)
    (h2 : ZPhiSqrt2.nonneg a2) (h3 : ZPhiSqrt2.nonneg a3) :
    let x := conePoint a0 a1 a2 a3
    ZPhiSqrt2.nonneg (Vec4S2.dot x ray0) ∧ ZPhiSqrt2.nonneg (Vec4S2.dot x ray3) := by
  intro x
  have hdots :
      ZPhiSqrt2.nonneg (Vec4S2.dot ray0 ray0) ∧ ZPhiSqrt2.nonneg (Vec4S2.dot ray1 ray0) ∧
      ZPhiSqrt2.nonneg (Vec4S2.dot ray2 ray0) ∧ ZPhiSqrt2.nonneg (Vec4S2.dot ray3 ray0) ∧
      ZPhiSqrt2.nonneg (Vec4S2.dot ray0 ray3) ∧ ZPhiSqrt2.nonneg (Vec4S2.dot ray1 ray3) ∧
      ZPhiSqrt2.nonneg (Vec4S2.dot ray2 ray3) ∧ ZPhiSqrt2.nonneg (Vec4S2.dot ray3 ray3) := by
    decide
  rcases hdots with ⟨d00, d10, d20, d30, d03, d13, d23, d33⟩
  constructor
  · simp only [x, conePoint, Vec4S2.dot_add_left, Vec4S2.dot_scale_left]
    exact ZPhiSqrt2.nonneg_add
      (ZPhiSqrt2.nonneg_add
        (ZPhiSqrt2.nonneg_add (ZPhiSqrt2.nonneg_mul h0 d00) (ZPhiSqrt2.nonneg_mul h1 d10))
        (ZPhiSqrt2.nonneg_mul h2 d20))
      (ZPhiSqrt2.nonneg_mul h3 d30)
  · simp only [x, conePoint, Vec4S2.dot_add_left, Vec4S2.dot_scale_left]
    exact ZPhiSqrt2.nonneg_add
      (ZPhiSqrt2.nonneg_add
        (ZPhiSqrt2.nonneg_add (ZPhiSqrt2.nonneg_mul h0 d03) (ZPhiSqrt2.nonneg_mul h1 d13))
        (ZPhiSqrt2.nonneg_mul h2 d23))
      (ZPhiSqrt2.nonneg_mul h3 d33)

/-- **FLAGSHIP PART C CHAMBER CONE COVERING BOUND (`V720`):**
    For EVERY point `x = a0*ray0 + a1*ray1 + a2*ray2 + a3*ray3` in the closed fundamental `H_4`
    orthoscheme `Delta` over `Z[phi, sqrt(2)]_{>= 0}`, EITHER `ray0` (`2*P_0 ∈ v120S2`)
    OR `ray3` (`sqrt(2)*P_3 ∈ v600S2`) satisfies nonnegativity `<x, ray_k> >= 0` AND
      `151 * <x, ray_k>^2 >= 4 * v720CosSqNum * ||x||^2`
    (global `S^3` extension over `R_{>= 0}` and `H_4` chamber tiling are bridged externally
    and in `SchurLatticeUpgrade.LatticeUpgrade`). -/
theorem v720_chamber_cone_covering_bound (a0 a1 a2 a3 : ZPhiSqrt2)
    (h0 : ZPhiSqrt2.nonneg a0) (h1 : ZPhiSqrt2.nonneg a1)
    (h2 : ZPhiSqrt2.nonneg a2) (h3 : ZPhiSqrt2.nonneg a3) :
    let x := conePoint a0 a1 a2 a3
    (ZPhiSqrt2.nonneg (Vec4S2.dot x ray0) ∧
     ZPhiSqrt2.le (ZPhiSqrt2.ofInt 4 * v720CosSqNum * Vec4S2.normSq x)
                  (ZPhiSqrt2.ofInt 151 * (Vec4S2.dot x ray0 * Vec4S2.dot x ray0))) ∨
    (ZPhiSqrt2.nonneg (Vec4S2.dot x ray3) ∧
     ZPhiSqrt2.le (ZPhiSqrt2.ofInt 4 * v720CosSqNum * Vec4S2.normSq x)
                  (ZPhiSqrt2.ofInt 151 * (Vec4S2.dot x ray3 * Vec4S2.dot x ray3))) := by
  intro x
  have hdots := v720_chamber_cone_dots_nonneg a0 a1 a2 a3 h0 h1 h2 h3
  let L := a0 * bisD0
  let R := a1 * bisD1 + a2 * bisD2 + a3 * bisD3
  rcases ZPhiSqrt2.le_total R L with hRL | hLR
  · -- Case 1: x ∈ Delta_0 (R <= L, so 0 <= L - R)
    left
    refine ⟨hdots.1, ?_⟩
    change ZPhiSqrt2.nonneg (certForm ray0 x x)
    have hscaled : ZPhiSqrt2.nonneg (certForm ray0 (Vec4S2.scale bisD0 x) (Vec4S2.scale bisD0 x)) := by
      rw [cone_decomp_D0 a0 a1 a2 a3]
      exact certForm_cone4_nonneg ray0 raysD0 certMatrix_D0_nonneg_and_tight.1
        (L - R) a1 a2 a3 hRL h1 h2 h3
    rw [certForm_scale_left, certForm_scale_right, ← ZPhiSqrt2.mul_assoc] at hscaled
    exact ZPhiSqrt2.nonneg_cancel_pos_sq bis_offsets_pos.2.1 hscaled
  · -- Case 2: x ∈ Delta_3 (L <= R, so 0 <= R - L)
    right
    refine ⟨hdots.2, ?_⟩
    change ZPhiSqrt2.nonneg (certForm ray3 x x)
    by_cases hR0 : R = 0
    · -- R = 0 with L >= 0 and L <= R => L = 0 => a0 = 0, and a1 = a2 = a3 = 0 => x = 0!
      have hL_nn : ZPhiSqrt2.nonneg L := ZPhiSqrt2.nonneg_mul h0 bis_offsets_pos.1
      have hL_neg : ZPhiSqrt2.nonneg (-L) := by
        have : -L = R - L := by
          rw [hR0, ZPhiSqrt2.sub_eq_add_neg, ZPhiSqrt2.zero_add]
        rw [this]; exact hLR
      have hL0 : L = 0 := ZPhiSqrt2.nonneg_antisymm hL_nn hL_neg
      have ha0 : a0 = 0 := (ZPhiSqrt2.mul_eq_zero hL0).resolve_right bis_offsets_pos.2.1
      have ht1 : ZPhiSqrt2.nonneg (a1 * bisD1) := ZPhiSqrt2.nonneg_mul h1 bis_offsets_pos.2.2.1
      have ht2 : ZPhiSqrt2.nonneg (a2 * bisD2) := ZPhiSqrt2.nonneg_mul h2 bis_offsets_pos.2.2.2.2.1
      have ht3 : ZPhiSqrt2.nonneg (a3 * bisD3) := ZPhiSqrt2.nonneg_mul h3 bis_offsets_pos.2.2.2.2.2.2.1
      have hsum_zero : ∀ p q : ZPhiSqrt2, ZPhiSqrt2.nonneg p → ZPhiSqrt2.nonneg q → p + q = 0 → p = 0 ∧ q = 0 := by
        intro p q hp hq hpq
        have hnp : -p = q := by
          have := congrArg (fun z => -p + z) hpq
          rw [← ZPhiSqrt2.add_assoc, ZPhiSqrt2.add_comm (-p) p, ZPhiSqrt2.add_neg_self,
              ZPhiSqrt2.zero_add, ZPhiSqrt2.add_zero] at this
          exact this.symm
        have hp0 : p = 0 := ZPhiSqrt2.nonneg_antisymm hp (by rw [hnp]; exact hq)
        have hq0 : q = 0 := by rw [← hnp, hp0]; decide
        exact ⟨hp0, hq0⟩
      rcases hsum_zero (a1 * bisD1 + a2 * bisD2) (a3 * bisD3) (ZPhiSqrt2.nonneg_add ht1 ht2) ht3 hR0 with ⟨h12, h30⟩
      rcases hsum_zero (a1 * bisD1) (a2 * bisD2) ht1 ht2 h12 with ⟨h10, h20⟩
      have ha1 : a1 = 0 := (ZPhiSqrt2.mul_eq_zero h10).resolve_right bis_offsets_pos.2.2.2.1
      have ha2 : a2 = 0 := (ZPhiSqrt2.mul_eq_zero h20).resolve_right bis_offsets_pos.2.2.2.2.2.1
      have ha3 : a3 = 0 := (ZPhiSqrt2.mul_eq_zero h30).resolve_right bis_offsets_pos.2.2.2.2.2.2.2.1
      have hx0 : x = ⟨0, 0, 0, 0⟩ := by
        dsimp only [x, conePoint]; rw [ha0, ha1, ha2, ha3]; decide
      rw [hx0]; decide
    · have hscaled : ZPhiSqrt2.nonneg (certForm ray3 (Vec4S2.scale R x) (Vec4S2.scale R x)) := by
        rw [cone_decomp_D3 a0 a1 a2 a3]
        exact certForm_cone6_nonneg ray3 raysD3 certMatrix_D3_nonneg_and_tight.1
          (a1 * (R - L)) (a2 * (R - L)) (a3 * (R - L)) (a0 * a1) (a0 * a2) (a0 * a3)
          (ZPhiSqrt2.nonneg_mul h1 hLR) (ZPhiSqrt2.nonneg_mul h2 hLR) (ZPhiSqrt2.nonneg_mul h3 hLR)
          (ZPhiSqrt2.nonneg_mul h0 h1) (ZPhiSqrt2.nonneg_mul h0 h2) (ZPhiSqrt2.nonneg_mul h0 h3)
      rw [certForm_scale_left, certForm_scale_right, ← ZPhiSqrt2.mul_assoc] at hscaled
      exact ZPhiSqrt2.nonneg_cancel_pos_sq hR0 hscaled

/-! ## Section 4: Algebraic Link `Z[phi]^4 → Z[phi, sqrt(2)]^4` and Lifted Voronoi Optimality

The chamber rays `h4Ray0..3 : Vec4ZPhi` (Section 1) and the cleared rays `ray0..3 : Vec4S2` (Section 3)
are related by the coordinatewise embedding `Vec4ZPhi.toS2` and positive scalars `(2, 1, 1, sqrt(2))`.
The `V120` and `V600` vertex lists are lifted with the scalars `2` and `sqrt(2)`, so that every lifted
vertex has squared norm exactly `16` (the same as `ray0` and `ray3`); the `Z[phi]` Voronoi optimality
theorems of Section 2 then lift to every cone point of `Delta` over `Z[phi, sqrt(2)]`. -/

/-- Coordinatewise embedding `Z[phi]^4 → Z[phi, sqrt(2)]^4`. -/
def Vec4ZPhi.toS2 (u : Vec4ZPhi) : Vec4S2 :=
  ⟨ZPhiSqrt2.ofZPhi u.x0, ZPhiSqrt2.ofZPhi u.x1, ZPhiSqrt2.ofZPhi u.x2, ZPhiSqrt2.ofZPhi u.x3⟩

theorem ofZPhi_add (x y : ZPhi) :
    ZPhiSqrt2.ofZPhi x + ZPhiSqrt2.ofZPhi y = ZPhiSqrt2.ofZPhi (x + y) := by
  apply ZPhiSqrt2.ext <;> apply ZPhi.ext <;> simp [ZPhiSqrt2.ofZPhi]

theorem ofZPhi_sub (x y : ZPhi) :
    ZPhiSqrt2.ofZPhi x - ZPhiSqrt2.ofZPhi y = ZPhiSqrt2.ofZPhi (x - y) := by
  apply ZPhiSqrt2.ext <;> apply ZPhi.ext <;> simp [ZPhiSqrt2.ofZPhi]

theorem ofZPhi_mul (x y : ZPhi) :
    ZPhiSqrt2.ofZPhi x * ZPhiSqrt2.ofZPhi y = ZPhiSqrt2.ofZPhi (x * y) := by
  apply ZPhiSqrt2.ext <;> apply ZPhi.ext <;> simp [ZPhiSqrt2.ofZPhi]

theorem ofZPhi_nonneg {x : ZPhi} (h : ZPhi.nonneg x) : ZPhiSqrt2.nonneg (ZPhiSqrt2.ofZPhi x) :=
  Or.inl ⟨h, ZPhi.nonneg_zero⟩

/-- The embedding is an isometry: `<toS2 u, toS2 v> = ofZPhi <u, v>`. -/
theorem toS2_dot (u v : Vec4ZPhi) :
    Vec4S2.dot u.toS2 v.toS2 = ZPhiSqrt2.ofZPhi (Vec4ZPhi.dot u v) := by
  simp only [Vec4S2.dot, Vec4ZPhi.dot, Vec4ZPhi.toS2, ofZPhi_mul, ofZPhi_add]

/-- Exact algebraic link between the two ray systems:
    `ray0 = 2 * h4Ray0`, `ray1 = h4Ray1`, `ray2 = h4Ray2`, `ray3 = sqrt(2) * h4Ray3`. -/
theorem rays_link_h4Rays :
    ray0 = Vec4S2.scale (ZPhiSqrt2.ofInt 2) h4Ray0.toS2 ∧
    ray1 = Vec4S2.scale 1 h4Ray1.toS2 ∧
    ray2 = Vec4S2.scale 1 h4Ray2.toS2 ∧
    ray3 = Vec4S2.scale ZPhiSqrt2.sqrt2 h4Ray3.toS2 := by
  decide

/-- Lifted vertex lists: `2 * V120`, `sqrt(2) * V600`, and combined `V720` inside `Z[phi, sqrt(2)]^4`. -/
def v120S2 : List Vec4S2 := v120Cleared.map (fun v => Vec4S2.scale (ZPhiSqrt2.ofInt 2) v.toS2)
def v600S2 : List Vec4S2 := v600Cleared.map (fun w => Vec4S2.scale ZPhiSqrt2.sqrt2 w.toS2)
def v720S2 : List Vec4S2 := v120S2 ++ v600S2

private theorem normSq_scale_toS2 (c : ZPhiSqrt2) (u : Vec4ZPhi) :
    Vec4S2.normSq (Vec4S2.scale c u.toS2) = c * (c * ZPhiSqrt2.ofZPhi (Vec4ZPhi.normSq u)) := by
  simp only [Vec4S2.normSq, Vec4ZPhi.normSq, Vec4S2.dot_scale_left, Vec4S2.dot_scale_right, toS2_dot]

/-- `ray0 ∈ v120S2`, `ray3 ∈ v600S2`, and every lifted vertex has squared norm exactly `16`. -/
theorem v720_lifted_centers_and_norms :
    ray0 ∈ v120S2 ∧ ray3 ∈ v600S2 ∧
    (∀ v ∈ v120S2, Vec4S2.normSq v = ZPhiSqrt2.ofInt 16) ∧
    (∀ w ∈ v600S2, Vec4S2.normSq w = ZPhiSqrt2.ofInt 16) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rays_link_h4Rays.1]
    exact List.mem_map.mpr ⟨h4Ray0, tet_vertices_in_v120.1, rfl⟩
  · rw [rays_link_h4Rays.2.2.2]
    exact List.mem_map.mpr ⟨h4Ray3, h4Ray3_in_v600, rfl⟩
  · intro v hv
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
    rw [normSq_scale_toS2, v120_unit_norm_cleared v' hv']
    decide
  · intro w hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    rw [normSq_scale_toS2, v600_unit_norm_cleared w' hw']
    decide

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    unfold List.Nodup at *
    rw [List.map_cons, List.pairwise_cons]
    rw [List.pairwise_cons] at hnd
    refine ⟨?_, nodup_map_of_inj hinj hnd.2⟩
    intro y hy hxy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hnd.1 z hz (hinj x z hxy)

/-- Exact combined two-orbit shell theorem: `v720S2 = v120S2 ++ v600S2` has cardinality `720`,
    is duplicate-free (`v120S2` and `v600S2` are disjoint because `v120S2` has zero `sqrt(2)`-part
    while every `w ∈ v600S2` is nonzero with zero rational-`Z[phi]`-part), and has uniform squared
    norm `16`. -/
theorem v720S2_card_nodup_and_norm :
    v720S2.length = 720 ∧
    v720S2.Nodup ∧
    (∀ v ∈ v720S2, Vec4S2.normSq v = ZPhiSqrt2.ofInt 16) := by
  have hlen : v720S2.length = 720 := by
    simp only [v720S2, v120S2, v600S2, List.length_append, List.length_map,
               v120_card_120, v600_orbit_sizes_and_card_600.2.2.2.2.2.2.2.2]
  have hinj1 : ∀ u v : Vec4ZPhi,
      Vec4S2.scale (ZPhiSqrt2.ofInt 2) u.toS2 = Vec4S2.scale (ZPhiSqrt2.ofInt 2) v.toS2 → u = v := by
    intro u v h
    have hcoord : ∀ x y : ZPhi,
        ZPhiSqrt2.ofInt 2 * ZPhiSqrt2.ofZPhi x = ZPhiSqrt2.ofInt 2 * ZPhiSqrt2.ofZPhi y → x = y := by
      intro x y hxy
      have hu := congrArg ZPhiSqrt2.u hxy
      simp only [ZPhiSqrt2.ofInt, ZPhiSqrt2.ofZPhi, ZPhiSqrt2.mul_u, ZPhi.mul_zero, ZPhi.add_zero] at hu
      have ha := congrArg ZPhi.a hu
      have hb := congrArg ZPhi.b hu
      simp only [ZPhi.mul_a, ZPhi.mul_b, ZPhi.ofInt_a, ZPhi.ofInt_b] at ha hb
      apply ZPhi.ext <;> omega
    cases u; cases v
    have hx0 := hcoord _ _ (congrArg Vec4S2.x0 h)
    have hx1 := hcoord _ _ (congrArg Vec4S2.x1 h)
    have hx2 := hcoord _ _ (congrArg Vec4S2.x2 h)
    have hx3 := hcoord _ _ (congrArg Vec4S2.x3 h)
    subst hx0; subst hx1; subst hx2; subst hx3; rfl
  have hinj2 : ∀ u v : Vec4ZPhi,
      Vec4S2.scale ZPhiSqrt2.sqrt2 u.toS2 = Vec4S2.scale ZPhiSqrt2.sqrt2 v.toS2 → u = v := by
    intro u v h
    have hcoord : ∀ x y : ZPhi,
        ZPhiSqrt2.sqrt2 * ZPhiSqrt2.ofZPhi x = ZPhiSqrt2.sqrt2 * ZPhiSqrt2.ofZPhi y → x = y := by
      intro x y hxy
      have hv := congrArg ZPhiSqrt2.v hxy
      simp only [ZPhiSqrt2.sqrt2, ZPhiSqrt2.ofZPhi, ZPhiSqrt2.mul_v, ZPhi.zero_mul,
                 ZPhi.one_mul, ZPhi.zero_add] at hv
      exact hv
    cases u; cases v
    have hx0 := hcoord _ _ (congrArg Vec4S2.x0 h)
    have hx1 := hcoord _ _ (congrArg Vec4S2.x1 h)
    have hx2 := hcoord _ _ (congrArg Vec4S2.x2 h)
    have hx3 := hcoord _ _ (congrArg Vec4S2.x3 h)
    subst hx0; subst hx1; subst hx2; subst hx3; rfl
  have hnd1 : v120S2.Nodup := nodup_map_of_inj hinj1 v120_nodup
  have hnd2 : v600S2.Nodup := nodup_map_of_inj hinj2 v600_nodup
  have hnd : v720S2.Nodup := by
    unfold v720S2 List.Nodup at *
    rw [List.pairwise_append]
    refine ⟨hnd1, hnd2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w', hw', heq⟩ := List.mem_map.mp hb
    have hwx0 : w'.x0 = 0 := by
      have := congrArg (fun p => p.x0.v) heq
      simp only [Vec4S2.scale, Vec4ZPhi.toS2, ZPhiSqrt2.sqrt2, ZPhiSqrt2.ofInt, ZPhiSqrt2.ofZPhi,
                 ZPhiSqrt2.mul_v, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.one_mul, ZPhi.zero_add,
                 ZPhi.add_zero] at this
      exact this
    have hwx1 : w'.x1 = 0 := by
      have := congrArg (fun p => p.x1.v) heq
      simp only [Vec4S2.scale, Vec4ZPhi.toS2, ZPhiSqrt2.sqrt2, ZPhiSqrt2.ofInt, ZPhiSqrt2.ofZPhi,
                 ZPhiSqrt2.mul_v, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.one_mul, ZPhi.zero_add,
                 ZPhi.add_zero] at this
      exact this
    have hwx2 : w'.x2 = 0 := by
      have := congrArg (fun p => p.x2.v) heq
      simp only [Vec4S2.scale, Vec4ZPhi.toS2, ZPhiSqrt2.sqrt2, ZPhiSqrt2.ofInt, ZPhiSqrt2.ofZPhi,
                 ZPhiSqrt2.mul_v, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.one_mul, ZPhi.zero_add,
                 ZPhi.add_zero] at this
      exact this
    have hwx3 : w'.x3 = 0 := by
      have := congrArg (fun p => p.x3.v) heq
      simp only [Vec4S2.scale, Vec4ZPhi.toS2, ZPhiSqrt2.sqrt2, ZPhiSqrt2.ofInt, ZPhiSqrt2.ofZPhi,
                 ZPhiSqrt2.mul_v, ZPhi.zero_mul, ZPhi.mul_zero, ZPhi.one_mul, ZPhi.zero_add,
                 ZPhi.add_zero] at this
      exact this
    have hnorm : Vec4ZPhi.normSq w' = ZPhi.ofInt 8 := v600_unit_norm_cleared w' hw'
    have hzero : Vec4ZPhi.normSq w' = 0 := by
      simp only [Vec4ZPhi.normSq, Vec4ZPhi.dot, hwx0, hwx1, hwx2, hwx3, ZPhi.zero_mul, ZPhi.add_zero]
    rw [hzero] at hnorm
    exact (by decide : (0 : ZPhi) ≠ ZPhi.ofInt 8) hnorm
  have hnorm_all : ∀ v ∈ v720S2, Vec4S2.normSq v = ZPhiSqrt2.ofInt 16 := by
    intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact v720_lifted_centers_and_norms.2.2.1 v hv1
    · exact v720_lifted_centers_and_norms.2.2.2 v hv2
  exact ⟨hlen, hnd, hnorm_all⟩

/-- Generic lift of a `Z[phi]` dot-product comparison through positive scalings and `toS2`. -/
theorem lift_le_scaled {c d : ZPhiSqrt2} (hc : ZPhiSqrt2.nonneg c) (hd : ZPhiSqrt2.nonneg d)
    (h u u' : Vec4ZPhi) (H : ZPhi.le (Vec4ZPhi.dot h u) (Vec4ZPhi.dot h u')) :
    ZPhiSqrt2.le (Vec4S2.dot (Vec4S2.scale c h.toS2) (Vec4S2.scale d u.toS2))
                 (Vec4S2.dot (Vec4S2.scale c h.toS2) (Vec4S2.scale d u'.toS2)) := by
  unfold ZPhiSqrt2.le
  simp only [Vec4S2.dot_scale_left, Vec4S2.dot_scale_right, toS2_dot]
  rw [← ZPhiSqrt2.mul_sub, ← ZPhiSqrt2.mul_sub, ofZPhi_sub]
  exact ZPhiSqrt2.nonneg_mul hd (ZPhiSqrt2.nonneg_mul hc (ofZPhi_nonneg H))

private theorem nonneg_ofInt2 : ZPhiSqrt2.nonneg (ZPhiSqrt2.ofInt 2) := by decide

/-- Lifted Voronoi optimality at the 4 cleared rays: for every `R ∈ {ray0, ray1, ray2, ray3}`,
    `ray0` maximizes `<R, ·>` over `v120S2` and `ray3` maximizes `<R, ·>` over `v600S2`. -/
theorem v720_voronoi_optimal_on_rays :
    ∀ R ∈ [ray0, ray1, ray2, ray3],
      (∀ v ∈ v120S2, ZPhiSqrt2.le (Vec4S2.dot R v) (Vec4S2.dot R ray0)) ∧
      (∀ w ∈ v600S2, ZPhiSqrt2.le (Vec4S2.dot R w) (Vec4S2.dot R ray3)) := by
  obtain ⟨e0, e1, e2, e3⟩ := rays_link_h4Rays
  have key : ∀ (c : ZPhiSqrt2) (h : Vec4ZPhi), ZPhiSqrt2.nonneg c →
      h ∈ [h4Ray0, h4Ray1, h4Ray2, h4Ray3] →
      (∀ v ∈ v120S2, ZPhiSqrt2.le (Vec4S2.dot (Vec4S2.scale c h.toS2) v)
                                  (Vec4S2.dot (Vec4S2.scale c h.toS2) ray0)) ∧
      (∀ w ∈ v600S2, ZPhiSqrt2.le (Vec4S2.dot (Vec4S2.scale c h.toS2) w)
                                  (Vec4S2.dot (Vec4S2.scale c h.toS2) ray3)) := by
    intro c h hc hh
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
      rw [e0]
      exact lift_le_scaled hc nonneg_ofInt2 h v' h4Ray0 (v120_voronoi_optimal_on_h4_chamber h hh v' hv')
    · intro w hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      rw [e3]
      exact lift_le_scaled hc ZPhiSqrt2.nonneg_sqrt2 h w' h4Ray3 (v600_voronoi_optimal_on_h4_chamber h hh w' hw')
  intro R hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · have k := key (ZPhiSqrt2.ofInt 2) h4Ray0 nonneg_ofInt2 (by simp)
    rw [← e0] at k; exact k
  · have k := key 1 h4Ray1 ZPhiSqrt2.nonneg_one (by simp)
    rw [← e1] at k; exact k
  · have k := key 1 h4Ray2 ZPhiSqrt2.nonneg_one (by simp)
    rw [← e2] at k; exact k
  · have k := key ZPhiSqrt2.sqrt2 h4Ray3 ZPhiSqrt2.nonneg_sqrt2 (by simp)
    rw [← e3] at k; exact k

private theorem le_add_add {a b c d : ZPhiSqrt2} (h1 : ZPhiSqrt2.le a b) (h2 : ZPhiSqrt2.le c d) :
    ZPhiSqrt2.le (a + c) (b + d) := by
  unfold ZPhiSqrt2.le at *
  have e : (b + d) - (a + c) = (b - a) + (d - c) := by
    apply ZPhiSqrt2.ext <;> apply ZPhi.ext <;> simp <;> omega
  rw [e]; exact ZPhiSqrt2.nonneg_add h1 h2

private theorem le_mul_left {a b c : ZPhiSqrt2} (hc : ZPhiSqrt2.nonneg c) (h : ZPhiSqrt2.le a b) :
    ZPhiSqrt2.le (c * a) (c * b) := by
  unfold ZPhiSqrt2.le at *
  rw [← ZPhiSqrt2.mul_sub]; exact ZPhiSqrt2.nonneg_mul hc h

private theorem dot_conePoint (a0 a1 a2 a3 : ZPhiSqrt2) (v : Vec4S2) :
    Vec4S2.dot (conePoint a0 a1 a2 a3) v =
      a0 * Vec4S2.dot ray0 v + a1 * Vec4S2.dot ray1 v + a2 * Vec4S2.dot ray2 v + a3 * Vec4S2.dot ray3 v := by
  simp only [conePoint, Vec4S2.dot_add_left, Vec4S2.dot_scale_left]

/-- Lifted Voronoi optimality on the whole chamber: for EVERY cone point
    `x = a0*ray0 + a1*ray1 + a2*ray2 + a3*ray3` (`a_k >= 0` in `Z[phi, sqrt(2)]`),
    `ray0` is a nearest point of `2 * V120` and `ray3` is a nearest point of `sqrt(2) * V600`
    (all lifted vertices have the same squared norm `16`, so larger dot product = smaller angle). -/
theorem v720_voronoi_optimal_on_chamber (a0 a1 a2 a3 : ZPhiSqrt2)
    (h0 : ZPhiSqrt2.nonneg a0) (h1 : ZPhiSqrt2.nonneg a1)
    (h2 : ZPhiSqrt2.nonneg a2) (h3 : ZPhiSqrt2.nonneg a3) :
    (∀ v ∈ v120S2, ZPhiSqrt2.le (Vec4S2.dot (conePoint a0 a1 a2 a3) v)
                                (Vec4S2.dot (conePoint a0 a1 a2 a3) ray0)) ∧
    (∀ w ∈ v600S2, ZPhiSqrt2.le (Vec4S2.dot (conePoint a0 a1 a2 a3) w)
                                (Vec4S2.dot (conePoint a0 a1 a2 a3) ray3)) := by
  have o0 := v720_voronoi_optimal_on_rays ray0 (by simp)
  have o1 := v720_voronoi_optimal_on_rays ray1 (by simp)
  have o2 := v720_voronoi_optimal_on_rays ray2 (by simp)
  have o3 := v720_voronoi_optimal_on_rays ray3 (by simp)
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [dot_conePoint, dot_conePoint]
    exact le_add_add (le_add_add (le_add_add (le_mul_left h0 (o0.1 v hv)) (le_mul_left h1 (o1.1 v hv)))
      (le_mul_left h2 (o2.1 v hv))) (le_mul_left h3 (o3.1 v hv))
  · intro w hw
    rw [dot_conePoint, dot_conePoint]
    exact le_add_add (le_add_add (le_add_add (le_mul_left h0 (o0.2 w hw)) (le_mul_left h1 (o1.2 w hw)))
      (le_mul_left h2 (o2.2 w hw))) (le_mul_left h3 (o3.2 w hw))

/-- `W1` lower bound for the covering radius of `V720 = V120 ∪ V600`: at the chamber point `W1`,
    `ray0` is a nearest point of `2 * V120`, `ray3` is a nearest point of `sqrt(2) * V600`, both are at
    the same dot product, and that common value attains the covering threshold with equality
    (`certForm ray0 W1 W1 = 0`). Hence no point of `V720` is closer to `W1` than the angle
    `theta` with `cos^2(theta) = v720CosSqNum / 604`. -/
theorem bisW1_v720_nearest_and_tight :
    (∀ v ∈ v120S2, ZPhiSqrt2.le (Vec4S2.dot bisW1 v) (Vec4S2.dot bisW1 ray0)) ∧
    (∀ w ∈ v600S2, ZPhiSqrt2.le (Vec4S2.dot bisW1 w) (Vec4S2.dot bisW1 ray3)) ∧
    Vec4S2.dot bisW1 ray0 = Vec4S2.dot bisW1 ray3 ∧
    certForm ray0 bisW1 bisW1 = 0 ∧
    Vec4S2.normSq ray0 = ZPhiSqrt2.ofInt 16 ∧ Vec4S2.normSq ray3 = ZPhiSqrt2.ofInt 16 := by
  have hW : bisW1 = conePoint bisD1 bisD0 0 0 := by decide
  have hc := v720_voronoi_optimal_on_chamber bisD1 bisD0 0 0 bis_offsets_pos.2.2.1 bis_offsets_pos.1
    ZPhiSqrt2.nonneg_zero ZPhiSqrt2.nonneg_zero
  rw [← hW] at hc
  exact ⟨hc.1, hc.2, bisW_on_bisector.1, certMatrix_D0_nonneg_and_tight.2,
         ray0_ray3_equal_normSq_16.1, ray0_ray3_equal_normSq_16.2⟩

/-- Combined Part C Flagship Theorem: `V720` Chamber Tightness Witness `W1`,
    Annihilating Quartic, and Mod-151 Chebyshev Obstruction (upgraded unconditionally to
    constructive real `CReal` Niven irrationality in `SchurLatticeUpgrade.LatticeUpgrade`). -/
theorem partC_v720_chamber_tight_and_chebyshev_obstruction :
    -- (1) Exact tight witness W1 = Q_{01} ∈ Delta on bisector H_{03}
    (bisW1 = conePoint bisD1 bisD0 0 0 ∧
     Vec4S2.dot bisW1 ray0 = Vec4S2.dot bisW1 ray3 ∧
     certForm ray0 bisW1 bisW1 = 0 ∧
     certForm ray3 bisW1 bisW1 = 0) ∧
    -- (2) Annihilating primitive quartic 151*t^4 + 582*t^3 + 89*t^2 - 1822*t - 1759 = 0
    (evalClearedS2 [-1759, -1822, 89, 582, 151] v720CovDoubleNum 151 = 0) ∧
    -- (3) Exact mod-151 Chebyshev obstruction: C_q(v720CovDoubleNum/151) != s for ALL q >= 1, s : Int
    (∀ q : Nat, 1 ≤ q → ∀ s : Int,
      evalClearedS2 (polySub (chebC q) [s]) v720CovDoubleNum 151 ≠ 0) :=
  ⟨⟨by decide, bisW_on_bisector.1, certMatrix_D0_nonneg_and_tight.2, certMatrix_D3_nonneg_and_tight.2⟩,
   v720_cov_double_annihilating_quartic,
   v720_covering_chebyshev_obstruction⟩

end LatticeIsotropy
