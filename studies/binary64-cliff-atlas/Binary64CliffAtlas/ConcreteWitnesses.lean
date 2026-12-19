/-
  Binary64CliffAtlas.ConcreteWitnesses
  Kernel-checked concrete instantiations of exact Atlas cliff witnesses
  (bit-for-bit identical to `atlas_certificate.txt`), applying the universal
  theorems from `SylvesterSchur` and `OrbitalAndACPF`.
  Zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `trustCompiler`.
-/

import Binary64CliffAtlas.SylvesterSchur
import Binary64CliffAtlas.OrbitalAndACPF

namespace Binary64CliffAtlas

/-! ### Domain C: Production LAPACK / SciPy Binary64-Exact Spectral, KKT & Solve Cliffs -/

/-- Hero C01 (`a=19, b=1024, c=948126237341157, D=8589934592`):
    Exact Schur numerator is `-1 < 0`, so `v = (-1024, -1024, 19)` certifies strict
    indefiniteness (despite LAPACK `dpotrf`, `dsyevd`, and `dsyevr` unanimously reporting SPD). -/
theorem witness_C01_triple_false_spd_indef :
    schur3QuadForm 19 1024 948126237341157 8589934592 (-1024) (-1024) 19 < 0 := by
  apply schur3_neg_witness_of_neg
  · decide
  · decide

/-- Hero C04 (`a=3, b=1024, c=3002399751580331, D=4294967296`):
    Exact Schur numerator is `+1 > 0`, so EVERY non-zero integer vector `(x, y, z)`
    satisfies `v^T M v > 0` (strictly SPD, despite LAPACK `dpotrf`, `dsyevd`, `dsyevr`
    unanimously issuing a false alarm). -/
theorem witness_C04_triple_false_alarm_strict_spd
    (x y z : Int) (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < schur3QuadForm 3 1024 3002399751580331 4294967296 x y z := by
  apply schur3_strict_spd_of_pos
  · decide
  · decide
  · decide
  · exact hnz

/-- Hero C08 (`4x4` KKT saddle-point matrix):
    `w = (-1024, -1024, 19, 0)` lies in `ker(B)` (`x - y = 0`) and achieves `w^T K w < 0`,
    certifying constrained indefiniteness (exact inertia `(2, 0, 2)` vs LAPACK `(3, 0, 1)`). -/
theorem witness_C08_kkt_nullspace_indef :
    ((-1024 : Int) - (-1024) = 0) ∧
    kkt4QuadForm 19 1024 948126237341157 8589934592 (-1024) (-1024) 19 0 < 0 := by
  apply kkt4_nullspace_indef_of_schur_neg
  · decide
  · decide

/-- Hero C09 (`2x2` hyperbolic Bunch-Kaufman pivot block `[[0, 1], [1, 0]]`):
    has strictly positive AND strictly negative directions (signature `(1, 0, 1)`). -/
theorem witness_C09_b2_hyperbolic_block :
    (∃ u v : Int, 0 < sym2QuadForm 0 1 0 u v) ∧
    (∃ u v : Int, sym2QuadForm 0 1 0 u v < 0) := by
  apply hyperbolic_2x2_indefinite
  decide

/-- Hero C10 (`M_C01 x = e_3`):
    exact rational solution satisfies all 3 rows and has strictly negative 3rd component
    `x_3 = -163208757248 < 0` (while `scipy.linalg.solve` returns `+6.87e+10` and
    `numpy.linalg.solve` raises `LinAlgError: Singular matrix`). -/
theorem witness_C10_linear_solve_sign_neg :
    let a : Int := 19
    let b : Int := 1024
    let c : Int := 948126237341157
    let D : Int := 8589934592
    let Delta := a * c - 2 * b * b * D
    let x1_num := -b * D
    let x2_num := -b * D
    let x3_num := a * D
    (a * x1_num + b * x3_num = 0) ∧
    (a * x2_num + b * x3_num = 0) ∧
    (D * (b * x1_num + b * x2_num) + c * x3_num = D * Delta) ∧
    (0 < x3_num ∧ Delta < 0) := by
  apply solve3_exact_rows_and_sign_neg
  · decide
  · decide
  · decide

/-! ### Domain A: AC Power-Grid Voltage-Collapse & Kuramoto Swing-Equation Cliffs -/

/-- Hero A11 (2-Bus Rectangular AC Power Flow Past Saddle-Node Nose):
    For exact binary64 parameters `B = 8, P_L = 2, Q_L = 844424930131969 / 562949953421312`
    (`3/2 + 2^-49`), NO rational equilibrium `(f_n/s, e_n/s)` exists — proving float64
    Newton-Raphson's converged point (`res = 3.55e-15`) is a mathematically impossible
    phantom solution. -/
theorem witness_A11_past_nose_no_rational_solution :
    ∀ (f_n e_n s : Int), 0 < s →
      2 * s + 8 * f_n = 0 →
      844424930131969 * s * s
        + 8 * 562949953421312 * (e_n * e_n + f_n * f_n - e_n * s) = 0 →
      False := by
  apply acpf_2bus_past_nose_no_rational_root
  · decide
  · decide
  · decide

/-- Sparse symmetric quadratic form evaluator `sum_{(r,c,v)} (if r=c then 1 else 2) * v * x_r * x_c`. -/
def sparseQuadCleared (entries : List (Nat × Nat × Int)) (vec : List Int) : Int :=
  entries.foldl (fun acc (r, c, val) =>
    let xr := vec.getD r 0
    let xc := vec.getD c 0
    let mult : Int := if r == c then 1 else 2
    acc + mult * val * xr * xc) 0

/-- Hero A09 (5-Bus Kron-Reduced Kuramoto Swing Hessian, `4x4`, exact denominator `D = 2^54`):
    exact witness `v = [2588743181, -4294967296, -705999811, -706038414]` satisfies
    `2^54 * (v^T H v) < 0` (proving instability despite LAPACK `dpotrf`/`dsyevd`/`dsyevr`
    unanimously reporting `STABLE / SPD`). -/
theorem witness_A09_kuramoto_5bus_indef :
    let D : Int := 18014398509481984
    let entries : List (Nat × Nat × Int) := [
      (0, 0, 3281478241188721),
      (0, 1, 2348021293024399),
      (0, 2, -(D / 8)),
      (1, 1, 2155578334346097),
      (1, 3, -(D / 4)),
      (2, 2, 262151 * (D / 16)),
      (2, 3, -(16384 * D)),
      (3, 3, 131077 * (D / 8))
    ]
    let v : List Int := [2588743181, -4294967296, -705999811, -706038414]
    sparseQuadCleared entries v < 0 := by
  decide

/-- Hero A04 (IEEE 14-Bus Uniform-Susceptance Kuramoto Swing Hessian, `13x13`, denominator `2^44`):
    exact integer witness satisfies `2^44 * (v^T H v) < 0`, certifying instability
    despite LAPACK `dsyevd` and `dsyevr` reporting `min_eig = +5.305e-15 > 0`. -/
theorem witness_A04_ieee14_kuramoto_indef :
    let D : Int := 17592186044416
    let entries : List (Nat × Nat × Int) := [
      (0, 0, 59 * D), (0, 1, -12 * D), (0, 2, -19 * D), (0, 3, -11 * D),
      (1, 1, 34 * D), (1, 2, -22 * D),
      (2, 2, 89 * D), (2, 3, -17 * D), (2, 5, -16 * D), (2, 7, -15 * D),
      (3, 3, 780356261391383), (3, 4, 116845226873833),
      (4, 4, 780356261391383), (4, 9, -20 * D), (4, 10, -12 * D), (4, 11, -19 * D),
      (5, 5, 57 * D), (5, 6, -17 * D), (5, 7, -24 * D),
      (6, 6, 17 * D),
      (7, 7, 81 * D), (7, 8, -22 * D), (7, 12, -20 * D),
      (8, 8, 39 * D), (8, 9, -17 * D),
      (9, 9, 37 * D),
      (10, 10, 34 * D), (10, 11, -22 * D),
      (11, 11, 58 * D), (11, 12, -17 * D),
      (12, 12, 37 * D)
    ]
    let v : List Int := [
      -340677052, -638252678, -800566656, 251804777, -4294967296,
      -1537130666, -1537130666, -2028173339, -2696032910, -3560321767,
      -3920091797, -3715614253, -2803484029
    ]
    sparseQuadCleared entries v < 0 := by
  decide

/-! ### Domain B: Orbital Conjunction & Mahalanobis Ellipsoid Breach Witnesses -/

/-- Hero B01 (LEO 15 km/s head-on Euclidean interior-window conjunction):
    proves `q(11/2) < 0` strictly inside `(0, 10)` while EVERY integer second `k in [0, 10]`
    has `q(k) > 0` (missed by 1 Hz discrete ephemeris grid). -/
theorem witness_B01_leo_interior_breach :
    ((0 : Int) * 2 < 11 ∧ (11 : Int) < 10 * 2 ∧ (0 : Int) < 2 ∧
      orbQuadEvalCleared 5671867 (-2062500) 187500 11 2 < 0) ∧
    (∀ k : Int, 0 ≤ k → k ≤ 10 → 0 < 5671867 + (-2062500) * k + 187500 * k * k) := by
  apply orbital_interior_breach_certified 5671867 (-2062500) 187500 11 2 0 10
  · decide
  · decide
  · decide
  · decide
  · intro k _ _
    unfold orbQuadEvalCleared
    simp only [Int.mul_one]
    have h4 : 0 < 4 * (5671867 + (-2062500) * k + 187500 * k * k) := by
      have hid : 4 * (5671867 + (-2062500) * k + 187500 * k * k)
                 = 187500 * ((2 * k - 11) * (2 * k - 11)) - 32 := by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
                   Int.neg_add, Int.neg_neg]
        -- Group like powers of k:
        calc 4 * 5671867 + -(4 * (2062500 * k)) + 4 * (187500 * k * k)
            = (187500 * (11 * 11) + -32) + -((187500 * (11 * 2) + 187500 * (2 * 11)) * k)
              + (187500 * (2 * 2)) * (k * k) := by
                have hc0 : (4 : Int) * 5671867 = 187500 * (11 * 11) + -32 := by decide
                have hc1 : (4 : Int) * 2062500 = 187500 * (11 * 2) + 187500 * (2 * 11) := by decide
                have hc2 : (4 : Int) * 187500 = 187500 * (2 * 2) := by decide
                have h1 : 4 * (2062500 * k) = (4 * 2062500) * k := by ac_rfl
                have h2 : 4 * (187500 * k * k) = (4 * 187500) * (k * k) := by ac_rfl
                rw [h1, h2, hc0, hc1, hc2]
          _ = 187500 * (2 * k * (2 * k)) + -(187500 * (11 * (2 * k)))
              + (-(187500 * (2 * k * 11)) + 187500 * (11 * 11)) + -32 := by
                simp only [Int.add_mul, Int.neg_add]
                ac_rfl
      rw [hid]
      have hne : 2 * k - 11 ≠ 0 := by
        intro h0
        have heq : 2 * k = 11 := by
          have h1 := congrArg (· + 11) h0
          rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.zero_add] at h1
          exact h1
        have hmod := congrArg (· % 2) heq
        rw [Int.mul_emod_right] at hmod
        exact (by decide : (0 : Int) ≠ 11 % 2) hmod
      have hsq : 1 ≤ (2 * k - 11) * (2 * k - 11) :=
        Int.add_one_le_iff.mpr (int_sq_pos_of_ne_zero (2 * k - 11) hne)
      have hmul : 187500 * 1 ≤ 187500 * ((2 * k - 11) * (2 * k - 11)) :=
        Int.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Int) ≤ 187500)
      have hsub := Int.add_le_add_right hmul (-32)
      rw [← Int.sub_eq_add_neg] at hsub
      exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 187500 * 1 + -32) hsub
    cases int_lt_or_ge 0 (5671867 + (-2062500) * k + 187500 * k * k) with
    | inl hok => exact hok
    | inr hle =>
      have hm : 4 * (5671867 + (-2062500) * k + 187500 * k * k) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) ≤ 4) hle
      exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le h4 hm))

/-- Hero B03 (LEO 6878 km Anisotropic Mahalanobis Conjunction Cliff):
    proves exact ellipsoid breach at `t* = 901/3 s` strictly inside `(0, 600)`
    (while 1 Hz grid, ECI+solve, and Rel+solve in float64 falsely report `SAFE`). -/
theorem witness_B03_leo_mahalanobis_breach :
    (0 : Int) * 3 < 901 ∧ 901 < 600 * 3 ∧
    orbQuadEvalCleared
      19966780381041983615227221333333
      (-132964131283298448048128000000)
      221360928884514619392000000
      901 3 < 0 := by
  decide

end Binary64CliffAtlas
