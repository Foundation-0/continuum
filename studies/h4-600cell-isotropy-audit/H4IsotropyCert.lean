import Init

/-!
# H4IsotropyCert — exact algebraic certificate for the 600-cell / H4 B6 cancellation
# and the observer-patch-holography (OPH) finite-screen physics audit.

Pure-`Init` Lean 4 (v4.36.0), zero external dependencies.  Scope, stated
plainly: this file certifies only the arithmetic of the stated
coefficients and counts.  It does not formalise the icosians, the
spherical design, the stationarity law or the holonomy; those are
checked geometrically in the companion `verify.py` in exact `Q(√5)`
arithmetic.  Of the 27 theorems, 18 are `by decide` on small integer
literals, 6 are `by rfl`, and 3 are tactic proofs.  No placeholders, no
native code generation, and no axioms beyond
`[propext, Classical.choice, Quot.sound]` (most theorems use none).

## 1. Icosahedral B6 cancellation (ports / seams / faces hop orbits)

The degree-6 anisotropy of a 3D hop stencil is a single harmonic `I6`.  Evaluated at a
port axis, the degree-6 remainder of each orbit takes the exact values

* ports:  `β_port = 64/175`   (single-orbit dispersion coefficient `B6_port = 2/7875`,  `c_port = 1/2`)
* seams:  `β_seam = -2/7`     (single-orbit `B6_seam = -1/12600`, `c_seam = 1/5`)
* faces:  `β_face = -64/189`  (single-orbit `B6_face = -2/14175`, `c_face = 3/10`)

A weighted mix of orbits cancels `B6` exactly when `Σ w_n β_n = 0`; since
`β_n = B6_n · 720 / c_n`, the same condition reads `Σ w_n B6_n / c_n = 0` in the
single-orbit dispersion coefficients.  `C4 = -1/20` and `B0 = 1/840` are orbit-independent
(any 3D 4-design resp. 6-design), so every mix below keeps them.
-/

namespace H4IsotropyCert

-- 25:32 port:seam stencil: 25·(64/175) + 32·(-2/7) = 0, cleared by 175·7.
theorem b6_cancel_25_32_raw : 25 * 64 * 7 = 32 * 2 * 175 := by decide

-- The same cancellation in single-orbit dispersion coefficients:
-- 25·(2/7875)/(1/2) + 32·(-1/12600)/(1/5) = 0, i.e. 50·(2/7875) + 160·(-1/12600) = 0,
-- equivalently 25·(2/7875) + 80·(-1/12600) = 0, cleared by 7875·12600.
theorem b6_cancel_25_32_normalized : 25 * 2 * 12600 = 80 * 7875 := by rfl

-- McLaren's 32-point degree-9 rule, 25:27 port:face: 25·(64/175) + 27·(-64/189) = 0.
theorem b6_cancel_25_27_raw : 25 * 64 * 189 = 27 * 64 * 175 := by decide

-- The same in single-orbit coefficients: 50·(2/7875) + 90·(-2/14175) = 0.
theorem b6_cancel_25_27_normalized : 100 * 14175 = 180 * 7875 := by rfl

-- All three orbits at 625:512:243 kill I6 and I10 together (weighted 11-design):
-- 625·(64/175) + 512·(-2/7) + 243·(-64/189) = 0, cleared by lcm(175, 7, 189) = 4725.
theorem b6_cancel_625_512_243_raw : 625 * 64 * 27 = 512 * 2 * 675 + 243 * 64 * 25 := by decide

-- Total point weight of the 625:512:243 mix: 625·12 + 512·30 + 243·20 = 27720,
-- so the mix normalization is c = 6/27720 = 1/4620.
theorem mix_total_weight : 625 * 12 + 512 * 30 + 243 * 20 = 27720 := by rfl

-- Orbit independence of the lower coefficients, for any total weight W with c = 6/W:
-- C4 = -(6/W)·(W/5)/24 = -6/(5·24) = -1/20  and  B0 = (6/W)·(W/7)/720 = 6/(7·720) = 1/840.
theorem c4_orbit_independent : 6 * 20 = 5 * 24 := by decide
theorem b0_orbit_independent : 6 * 840 = 7 * 720 := by decide

-- Concrete normalization check on the 625:512:243 mix (c = 1/4620, W/5 = 5544, W/7 = 3960):
-- C4 = -(1/4620)·5544/24 = -1/20  and  B0 = (1/4620)·3960/720 = 1/840.
theorem mix_c4_normalization : 5544 * 20 = 4620 * 24 := by rfl
theorem mix_b0_normalization : 3960 * 840 = 4620 * 720 := by rfl

-- The port/seam B6 ratio: (2/7875) / (-1/12600) = -16/5, cleared.
theorem b6_ratio_port_seam : 2 * 12600 * 5 = 16 * 7875 := by rfl

/-!
## 2. Finite-screen Jacobson stationarity witness (integer cut counts)

On the product (opening) ensemble the exact first variation along a fixed-volume tangent is
`d(S+K)[e_i - e_j] = (C_i - C_j) · ln 5`, where `C` counts the nonsingle loads inside the
region.  Since `ln 5 ≠ 0`, stationarity at fixed volume holds exactly when the cut counts
agree; the witness pair below differs by one cut, so the variation is `ln 5 ≠ 0`.
The microcanonical ensemble at fixed global load counts (3, 14, 3) on the 20 homes is
stationary exactly, with `Z = 20!/(3!·14!·3!) = 775200` joint records.
The discrete area deficit on the seam net is `A² = (6 - n5)·V` per enclosed π/3 defect,
and the deficit is linear in the radius (`A_flat - A_cone = r`), not cubic.
-/

-- Cut count of a load configuration: the number of loads different from the single (1).
def cutCount (cfg : List Int) : Int := ((cfg.filter fun x => x != 1).length : Int)

-- The exact witness: configurations (0,1,1,1) and (1,1,1,1) on the contact ball B_1(home 0).
theorem witness_cut_count_open : cutCount [0, 1, 1, 1] = 1 := by decide
theorem witness_cut_count_closed : cutCount [1, 1, 1, 1] = 0 := by decide
theorem witness_gap_nonzero : cutCount [0, 1, 1, 1] - cutCount [1, 1, 1, 1] ≠ 0 := by decide

-- The stationarity criterion on integer cut counts: the variation vanishes iff C_i = C_j.
theorem stationarity_iff_equal_cut_counts (ci cj : Int) : (ci - cj = 0) ↔ ci = cj := by
  constructor
  · intro h
    exact Int.eq_of_sub_eq_zero h
  · intro h
    subst h
    exact Int.sub_self _

-- Factorial for the microcanonical record count (Init has no Nat.factorial).
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

-- Z = 20!/(3!·14!·3!) = 775200 exactly.  Proved by cancelling `fact 14`
-- algebraically instead of unfolding it: no kernel computation ever touches a
-- numeral above 775200, so this checks instantly even under an independent
-- naive kernel (`leanchecker --fresh`), where `by decide` on `fact 20` explodes.
theorem fact_20_eq : fact 20 = (20 * 19 * 18 * 17 * 16 * 15) * fact 14 := by
  simp only [fact, Nat.mul_assoc]

theorem microcanonical_Z : fact 20 = 775200 * fact 3 * fact 14 * fact 3 := by
  rw [fact_20_eq]
  have h3 : fact 3 = 6 := by decide
  rw [h3]
  have hA : 20 * 19 * 17 = 6460 := by rfl
  have hB : 18 * 16 * 15 = 4320 := by rfl
  have hC : 6460 * 120 = 775200 := by rfl
  have hD : 120 * 6 * 6 = 4320 := by rfl
  calc
    (20 * 19 * 18 * 17 * 16 * 15) * fact 14
        = ((20 * 19 * 17) * (18 * 16 * 15)) * fact 14 := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (6460 * 4320) * fact 14 := by rw [hA, hB]
    _ = (6460 * (120 * 6 * 6)) * fact 14 := by rw [← hD]
    _ = ((6460 * 120) * 6 * 6) * fact 14 := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (775200 * 6 * 6) * fact 14 := by rw [hC]
    _ = 775200 * 6 * fact 14 * 6 := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]

-- Corner discs on the subdivided seam net: around a 5-corner (V, A) = (5r², 5r) with one
-- enclosed defect; around a flat 6-corner (V, A) = (6r², 6r) with none.
theorem cone_deficit : ∀ r ∈ ([1, 2, 3, 4] : List Int), (5 * r) * (5 * r) = (6 - 1) * (5 * r * r) := by decide
theorem flat_deficit : ∀ r ∈ ([1, 2] : List Int), (6 * r) * (6 * r) = (6 - 0) * (6 * r * r) := by decide

-- The deficit is linear in the radius: A_flat - A_cone = r (not cubic as for smooth curvature).
theorem deficit_linear : ∀ r ∈ ([1, 2] : List Int), 6 * r - 5 * r = r := by decide

/-!
## 3. Dimension arithmetic for the simple dimensions 3, 8 and 10

The compact simple Lie algebras of dimension at most 12 are su(2) (dim 3), su(3) (dim 8)
and so(5) ≅ sp(2) (dim 10).  This section checks arithmetic about that
list only: neither 11 nor 12 is in it, 11 = 3+8 is the unique sum of two
listed dimensions, and 12 is not a sum of two or three listed dimensions.
That is not a classification of decompositions once u(1) factors are
allowed: 12 also decomposes as 1+1+10, 1+1+1+1+8 and 3+3+3+1+1+1, and
11 as 1+10, none of which these theorems exclude.  The two decompositions
of 12 recorded below, 3+3+3+3 and 1+3+8, are examples, not an exhaustive
list.  No README claim rests on this section.
-/

-- The compact simple dimensions ≤ 12.
def simpleDims : List Int := [3, 8, 10]

-- All ordered pairs / triples drawn from a list (Init has no List.product).
def pairs : List Int → List Int → List (Int × Int)
  | [], _ => []
  | a :: as, ys => (ys.map fun b => (a, b)) ++ pairs as ys

def triples : List Int → List Int → List Int → List (Int × Int × Int)
  | [], _, _ => []
  | a :: as, ys, zs => (pairs ys zs |>.map fun (b, c) => (a, b, c)) ++ triples as ys zs

-- Neither 11 nor 12 is the dimension of a compact simple Lie algebra.
theorem dim11_not_simple : 11 ∉ simpleDims := by decide
theorem dim12_not_simple : 12 ∉ simpleDims := by decide

-- 11 = 3 + 8 is the unique two-simple decomposition (su(2)×su(3), in both orders).
theorem eleven_unique_pair :
    (pairs simpleDims simpleDims |>.filter fun (a, b) => a + b == 11) = [(3, 8), (8, 3)] := by decide

-- 12 is not a sum of two or three simple dimensions.
theorem twelve_no_pair :
    (pairs simpleDims simpleDims |>.filter fun (a, b) => a + b == 12) = [] := by decide
theorem twelve_no_triple :
    (triples simpleDims simpleDims simpleDims |>.filter fun (a, b, c) => a + b + c == 12) = [] := by decide

-- Two decompositions of 12, recorded as examples: four su(2) factors, and u(1)+su(2)+su(3).
theorem twelve_four_su2 : 3 + 3 + 3 + 3 = 12 := by decide
theorem twelve_u1_su2_su3 : 1 + 3 + 8 = 12 := by decide

end H4IsotropyCert
