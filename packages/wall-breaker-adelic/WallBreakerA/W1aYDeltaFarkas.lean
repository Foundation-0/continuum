-- SPDX-License-Identifier: Apache-2.0
-- W1a: Exact r=2 Y-Delta boundary equivalence, r=3 algebraic separation,
-- and exact rational Farkas non-cloaking certificate in Z[sqrt(2)] and any CharZeroSqrt2Ring.
-- Pure Init Lean 4.36.0 (0 Mathlib, 0 Classical.choice, 0 sorry).

import WallBreakerA.QuadSqrt2

namespace WallBreakerA

-- ==========================================================================
-- Part 1: Exact r = 2 Y-Delta Boundary Equivalence (cleared denominator x3)
-- ==========================================================================

/-- Cleared-denominator (x3) boundary currents of unit symmetric Y at r = 2:
    `3 * I_k^Y = 3 * (V_k - u_0)` where `3 * u_0 = V_1 + V_2 + V_3`. -/
def yCurrentScaledR2 (v1 v2 v3 : Int) : Int × Int × Int :=
  (3 * v1 - (v1 + v2 + v3), 3 * v2 - (v1 + v2 + v3), 3 * v3 - (v1 + v2 + v3))

/-- Cleared-denominator (x3) boundary currents of uniform Delta (g = 1/3) at r = 2:
    `3 * I_1^Delta = (V_1 - V_2) + (V_1 - V_3)`, etc. -/
def deltaCurrentScaledR2 (v1 v2 v3 : Int) : Int × Int × Int :=
  ((v1 - v2) + (v1 - v3), (v2 - v1) + (v2 - v3), (v3 - v1) + (v3 - v2))

/-- Universal r = 2 Y-Delta equivalence over `Int`: for ALL boundary voltages `(V_1, V_2, V_3)`,
    unit Y and uniform Delta (`g = (1/3, 1/3, 1/3)`) produce identical boundary currents. -/
theorem w1a_r2_ydelta_boundary_equiv (v1 v2 v3 : Int) :
    yCurrentScaledR2 v1 v2 v3 = deltaCurrentScaledR2 v1 v2 v3 := by
  unfold yCurrentScaledR2 deltaCurrentScaledR2
  have h1 : 3 * v1 - (v1 + v2 + v3) = (v1 - v2) + (v1 - v3) := by omega
  have h2 : 3 * v2 - (v1 + v2 + v3) = (v2 - v1) + (v2 - v3) := by omega
  have h3 : 3 * v3 - (v1 + v2 + v3) = (v3 - v1) + (v3 - v2) := by omega
  rw [h1, h2, h3]

/-- Ring-level r = 2 Y-Delta identity helper: `3*x - (x + y + z) = (x - y) + (x - z)`
    in ANY `CharZeroSqrt2Ring` (hence over `R` as well as `Z`). -/
theorem w1a_r2_ring_port_equiv (K : CharZeroSqrt2Ring) (x y z : K.R) :
    K.sub (K.mul (K.ofInt 3) x) (K.add (K.add x y) z) =
      K.add (K.sub x y) (K.sub x z) := by
  have hneg_add : ∀ a b : K.R, K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
    intro a b
    have hsum : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
      rw [K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b), K.add_comm b (K.neg a),
          K.add_assoc (K.neg a) b (K.neg b), K.add_neg, K.add_zero, K.add_neg]
    have h1 := congrArg (fun t => K.add (K.neg (K.add a b)) t) hsum
    rw [← K.add_assoc, K.neg_add, K.zero_add, K.add_zero] at h1
    exact h1.symm
  have h3x : K.mul (K.ofInt 3) x = K.add x (K.add x x) := by
    have h3 : (3 : Int) = 1 + (1 + 1) := rfl
    rw [h3, K.ofInt_add, K.ofInt_add, K.ofInt_one, K.right_distrib, K.right_distrib, K.one_mul]
  unfold CharZeroSqrt2Ring.sub
  rw [h3x, hneg_add, hneg_add]
  -- Goal: `(x + (x + x)) + ((-x + -y) + -z) = (x + -y) + (x + -z)`
  rw [K.add_assoc x (K.add x x) _, K.add_assoc x x _]
  rw [← K.add_assoc x (K.add (K.neg x) (K.neg y)) (K.neg z)]
  rw [← K.add_assoc x (K.neg x) (K.neg y), K.add_neg, K.zero_add]
  rw [K.add_comm x (K.add (K.neg y) (K.neg z)), K.add_assoc (K.neg y) (K.neg z) x,
      K.add_comm (K.neg z) x, ← K.add_assoc x (K.neg y) (K.add x (K.neg z))]

/-- Universal r = 2 Y-Delta boundary equivalence over ANY `CharZeroSqrt2Ring` (including `R`). -/
theorem w1a_r2_ydelta_boundary_equiv_ring (K : CharZeroSqrt2Ring) (v1 v2 v3 : K.R) :
    let s := K.add (K.add v1 v2) v3
    K.sub (K.mul (K.ofInt 3) v1) s = K.add (K.sub v1 v2) (K.sub v1 v3) ∧
    K.sub (K.mul (K.ofInt 3) v2) s = K.add (K.sub v2 v1) (K.sub v2 v3) ∧
    K.sub (K.mul (K.ofInt 3) v3) s = K.add (K.sub v3 v1) (K.sub v3 v2) := by
  refine ⟨w1a_r2_ring_port_equiv K v1 v2 v3, ?_, ?_⟩
  · have hperm : K.add (K.add v1 v2) v3 = K.add (K.add v2 v1) v3 := by
      rw [K.add_comm v1 v2]
    rw [hperm]
    exact w1a_r2_ring_port_equiv K v2 v1 v3
  · have hperm : K.add (K.add v1 v2) v3 = K.add (K.add v3 v1) v2 := by
      rw [K.add_comm (K.add v1 v2) v3, ← K.add_assoc]
    rw [hperm]
    exact w1a_r2_ring_port_equiv K v3 v1 v2

/-- Kirchhoff conservation at r = 2: sum of boundary currents vanishes identically. -/
theorem w1a_r2_kirchhoff_conservation (v1 v2 v3 : Int) :
    let c := yCurrentScaledR2 v1 v2 v3
    c.1 + c.2.1 + c.2.2 = 0 := by
  change (3 * v1 - (v1 + v2 + v3)) + (3 * v2 - (v1 + v2 + v3)) + (3 * v3 - (v1 + v2 + v3)) = 0
  omega

/-- Exact scale-free ratio match at r = 2 on probes `V^(A) = (1,0,0)` and `V^(B) = (1,-1,0)`:
    `I_1(V^(B)) / I_1(V^(A)) = 3 / 2` (cross-multiplied: `2 * I_1(B) = 3 * I_1(A)`). -/
theorem w1a_r2_ratio_three_halves :
    let iyA := (yCurrentScaledR2 1 0 0).1
    let iyB := (yCurrentScaledR2 1 (-1) 0).1
    let idA := (deltaCurrentScaledR2 1 0 0).1
    let idB := (deltaCurrentScaledR2 1 (-1) 0).1
    iyA = 2 ∧ iyB = 3 ∧ idA = 2 ∧ idB = 3 ∧ 2 * iyB = 3 * iyA ∧ 2 * idB = 3 * idA := by
  decide

-- ==========================================================================
-- Part 2: Exact r = 3 Nonlinear Y Equilibrium & Strict Algebraic Separation
-- ==========================================================================

/-- Interior equilibrium potential `u_0 = sqrt(2) - 1` of unit Y on `V^(1) = (1, 0, 0)` at r = 3. -/
def yU0Probe1R3 : ZSqrt2 :=
  { a := -1, b := 1 }

/-- `u_0 = sqrt(2) - 1` lies strictly inside `(0, 1)`: `0 < sqrt(2) - 1` and `0 < 2 - sqrt(2)`. -/
theorem w1a_r3_u0_in_unit_interval :
    ZSqrt2.posReal yU0Probe1R3 ∧ ZSqrt2.posReal (ZSqrt2.sub ZSqrt2.one yU0Probe1R3) := by
  constructor
  · right; right
    unfold yU0Probe1R3
    decide
  · right; left
    unfold yU0Probe1R3 ZSqrt2.sub ZSqrt2.one
    decide

/-- Exact r = 3 Kirchhoff balance at `u_0 = sqrt(2) - 1` on `V^(1) = (1, 0, 0)`:
    `(1 - u_0)^2 = 2 * u_0^2`, so `I_1 + I_2 + I_3 = 0`. -/
theorem w1a_r3_y_kirchhoff_probe1 :
    let d1 := ZSqrt2.sub ZSqrt2.one yU0Probe1R3
    ZSqrt2.mul d1 d1 = ZSqrt2.smul 2 (ZSqrt2.mul yU0Probe1R3 yU0Probe1R3) := by
  decide

/-- Exact r = 3 Y boundary current on probe 1 `(1,0,0)`:
    `I_1 = 6 - 4*sqrt(2)`, `I_2 = I_3 = 2*sqrt(2) - 3`. -/
def yCurrentProbe1R3 : ZSqrt2 × ZSqrt2 × ZSqrt2 :=
  let d1 := ZSqrt2.sub ZSqrt2.one yU0Probe1R3
  let i1 := ZSqrt2.mul d1 d1
  let i2 := ZSqrt2.neg (ZSqrt2.mul yU0Probe1R3 yU0Probe1R3)
  (i1, i2, i2)

/-- Exact closed-form verification of `yCurrentProbe1R3` and Kirchhoff sum `= 0`. -/
theorem w1a_r3_y_probe1_closed_form :
    yCurrentProbe1R3 = ({ a := 6, b := -4 }, { a := -3, b := 2 }, { a := -3, b := 2 }) ∧
    ZSqrt2.add (ZSqrt2.add yCurrentProbe1R3.1 yCurrentProbe1R3.2.1) yCurrentProbe1R3.2.2 =
      ZSqrt2.zero := by
  decide

/-- Exact scale-free ratio identity at r = 3:
    `R_Y(3) = 1 / (6 - 4*sqrt(2)) = (3 + 2*sqrt(2)) / 2`, verified via
    `(3 + 2*sqrt(2)) * (6 - 4*sqrt(2)) = 2`. -/
theorem w1a_r3_y_ratio_inverse_identity :
    ZSqrt2.mul { a := 3, b := 2 } yCurrentProbe1R3.1 = ZSqrt2.ofInt 2 := by
  decide

/-- Strict algebraic separation at r = 3 over exact integers:
    if `a^2 = 2`, then `(3 + 2a)/2 ≠ 5/2` (equivalently `3 + 2a = 5` implies `8 = 4`, absurd). -/
theorem w1a_r3_separation_int_witness (a : Int) (ha : a * a = 2) : 3 + 2 * a ≠ 5 := by
  intro h
  have ha1 : a = 1 := by omega
  rw [ha1] at ha
  omega

/-- Strict algebraic separation at r = 3 in ANY characteristic-0 ring containing `s` with `s^2 = 2`
    (including `R`): `3 + 2*s ≠ 5`, equivalently `(3 + 2*s)/2 ≠ 5/2`. -/
theorem w1a_r3_separation_any_ring (K : CharZeroSqrt2Ring) :
    K.add (K.ofInt 3) (K.mul (K.ofInt 2) K.s) ≠ K.ofInt 5 := by
  intro h
  have hdiff : K.add (K.ofInt (-2)) (K.mul (K.ofInt 2) K.s) = K.zero := by
    have h1 := congrArg (fun t => K.add (K.ofInt (-5)) t) h
    rw [← K.add_assoc, ← K.ofInt_add, ← K.ofInt_add] at h1
    have hneg53 : (-5 : Int) + 3 = -2 := rfl
    have hneg55 : (-5 : Int) + 5 = 0 := rfl
    rw [hneg53, hneg55, K.ofInt_zero] at h1
    exact h1
  have h0 := K.linear_indep (-2) 2 hdiff
  omega

/-- Strict positivity of the r = 3 ratio gap `2 * (R_Y(3) - R_Delta(3)) = 2*sqrt(2) - 2 > 0`. -/
theorem w1a_r3_ratio_gap_positive :
    ZSqrt2.posReal (ZSqrt2.sub { a := 3, b := 2 } (ZSqrt2.ofInt 5)) := by
  right; right
  decide

-- ==========================================================================
-- Part 3: Exact r = 3 Constitutive Design Matrix & Farkas Non-Cloaking Glue
-- ==========================================================================

/-- Exact r = 3 nonlinear edge-flux constitutive law on integer potential drops:
    `phi_3(d) = |d| * d = |d|^{3-2} * d`. -/
def phi3Int (d : Int) : Int :=
  Int.ofNat d.natAbs * d

/-- Probe 3 (`V^(3) = (1, -1, 0)`) equilibrium and boundary currents of unit symmetric Y
    derived directly from `phi3Int` at interior potential `u_0 = 0`:
    Kirchhoff sum `= 0` and `(I_1^Y, I_2^Y, I_3^Y) = (1, -1, 0)` (hence `I_1^Y(1,-1,0) = 1`). -/
theorem w1a_r3_y_probe3_from_constitutive :
    phi3Int (1 - 0) + phi3Int (-1 - 0) + phi3Int (0 - 0) = 0 ∧
    phi3Int (1 - 0) = 1 ∧
    phi3Int (-1 - 0) = -1 ∧
    phi3Int (0 - 0) = 0 := by
  decide

/-- 3-port Delta constitutive design rows for an integer boundary probe `(v1, v2, v3)` at r = 3,
    mapping `(g12, g23, g31)` directly via `phi3Int(v_i - v_j)`. -/
def deltaProbeRowsR3 (v1 v2 v3 : Int) : List (Int × Int × Int) :=
  [ (phi3Int (v1 - v2), 0, phi3Int (v1 - v3)),
    (phi3Int (v2 - v1), phi3Int (v2 - v3), 0),
    (0, phi3Int (v3 - v2), phi3Int (v3 - v1)) ]

/-- 9-row Delta design matrix `A` at r = 3 for probes
    `V^(1)=(1,0,0)`, `V^(2)=(0,1,0)`, `V^(3)=(1,-1,0)`,
    mapping `(g12, g23, g31)` to `(I_1, I_2, I_3)` on each probe. -/
def deltaDesignRowsR3 : List (Int × Int × Int) :=
  [ ( 1,  0,  1),   -- Row 0: I_1(1,0,0)  =  g12 + g31
    (-1,  0,  0),   -- Row 1: I_2(1,0,0)  = -g12
    ( 0,  0, -1),   -- Row 2: I_3(1,0,0)  = -g31
    (-1,  0,  0),   -- Row 3: I_1(0,1,0)  = -g12
    ( 1,  1,  0),   -- Row 4: I_2(0,1,0)  =  g12 + g23
    ( 0, -1,  0),   -- Row 5: I_3(0,1,0)  = -g23
    ( 4,  0,  1),   -- Row 6: I_1(1,-1,0) =  4*g12 + g31
    (-4, -1,  0),   -- Row 7: I_2(1,-1,0) = -4*g12 - g23
    ( 0,  1, -1) ]  -- Row 8: I_3(1,-1,0) =  g23 - g31

/-- Exact constitutive derivation: concatenating `deltaProbeRowsR3` over the three probes
    `(1,0,0)`, `(0,1,0)`, `(1,-1,0)` yields `deltaDesignRowsR3` identically. -/
theorem w1a_r3_delta_design_from_constitutive :
    deltaProbeRowsR3 1 0 0 ++ deltaProbeRowsR3 0 1 0 ++ deltaProbeRowsR3 1 (-1) 0 =
      deltaDesignRowsR3 := by
  decide

/-- Exact constitutive derivation of `R_Delta(3) = 5 / 2` for uniform Delta (`g12 = g23 = g31 = g`):
    `I_1^Delta(1,0,0) = 2*g`, `I_1^Delta(1,-1,0) = 5*g`, so `2 * I_1^Delta(B) = 5 * I_1^Delta(A)`. -/
theorem w1a_r3_delta_ratio_five_halves (g : Int) :
    let i1A := phi3Int (1 - 0) * g + phi3Int (1 - 0) * g
    let i1B := phi3Int (1 - (-1)) * g + phi3Int (1 - 0) * g
    i1A = 2 * g ∧ i1B = 5 * g ∧ 2 * i1B = 5 * i1A := by
  have h1 : 1 * g + 1 * g = 2 * g := by
    rw [← Int.add_mul]; rfl
  have h2 : 4 * g + 1 * g = 5 * g := by
    rw [← Int.add_mul]; rfl
  have h3 : 2 * (4 * g + 1 * g) = 5 * (1 * g + 1 * g) := by
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
  exact ⟨h1, h2, h3⟩

/-- 9-component target current vector `b` of unit symmetric Y at r = 3 across the 3 probes. -/
def yTargetVecR3 : List ZSqrt2 :=
  [ { a :=  6, b := -4 },   -- Row 0: I_1^Y(1,0,0)  = 6 - 4*sqrt(2)
    { a := -3, b :=  2 },   -- Row 1: I_2^Y(1,0,0)  = 2*sqrt(2) - 3
    { a := -3, b :=  2 },   -- Row 2: I_3^Y(1,0,0)  = 2*sqrt(2) - 3
    { a := -3, b :=  2 },   -- Row 3: I_1^Y(0,1,0)  = 2*sqrt(2) - 3
    { a :=  6, b := -4 },   -- Row 4: I_2^Y(0,1,0)  = 6 - 4*sqrt(2)
    { a := -3, b :=  2 },   -- Row 5: I_3^Y(0,1,0)  = 2*sqrt(2) - 3
    { a :=  1, b :=  0 },   -- Row 6: I_1^Y(1,-1,0) = 1
    { a := -1, b :=  0 },   -- Row 7: I_2^Y(1,-1,0) = -1
    { a :=  0, b :=  0 } ]  -- Row 8: I_3^Y(1,-1,0) = 0

/-- Exact integer Farkas dual certificate `y = (0, 4, 1, 0, 0, 0, 1, 0, 0)`. -/
def farkasDualCertR3 : List Int :=
  [0, 4, 1, 0, 0, 0, 1, 0, 0]

/-- Compute `y^T A` (3-component integer vector) for any 9-vector `y`. -/
def dotCertA (y : List Int) (rows : List (Int × Int × Int)) : Int × Int × Int :=
  match y, rows with
  | yi :: ys, (a1, a2, a3) :: rs =>
    let (s1, s2, s3) := dotCertA ys rs
    (yi * a1 + s1, yi * a2 + s2, yi * a3 + s3)
  | _, _ => (0, 0, 0)

/-- Compute `y^T b` in `Z[sqrt(2)]` for any integer 9-vector `y`. -/
def dotCertB (y : List Int) (b : List ZSqrt2) : ZSqrt2 :=
  match y, b with
  | yi :: ys, bi :: bs => ZSqrt2.add (ZSqrt2.smul yi bi) (dotCertB ys bs)
  | _, _ => ZSqrt2.zero

/-- Exact Farkas certificate equations: `y^T A = (0, 0, 0)` and `y^T b = -14 + 10*sqrt(2)`. -/
theorem w1a_farkas_cert_exact :
    dotCertA farkasDualCertR3 deltaDesignRowsR3 = (0, 0, 0) ∧
    dotCertB farkasDualCertR3 yTargetVecR3 = { a := -14, b := 10 } := by
  decide

/-- Strict positivity of the Farkas witness `y^T b = 10*sqrt(2) - 14 > 0` (`200 > 196`). -/
theorem w1a_farkas_gap_positive :
    ZSqrt2.posReal (dotCertB farkasDualCertR3 yTargetVecR3) := by
  right; right
  decide

/-- Evaluate one integer matrix row `(a1, a2, a3)` on Delta conductances `(g12, g23, g31)` in `K`. -/
def evalRowK (K : CharZeroSqrt2Ring) (g12 g23 g31 : K.R) (row : Int × Int × Int) : K.R :=
  K.add (K.mul (K.ofInt row.1) g12)
    (K.add (K.mul (K.ofInt row.2.1) g23) (K.mul (K.ofInt row.2.2) g31))

/-- Full linear-system satisfaction predicate `A * g = b` across all rows of `rows` and `target`. -/
def systemSatisfied (K : CharZeroSqrt2Ring) (g12 g23 g31 : K.R) :
    List (Int × Int × Int) → List ZSqrt2 → Prop
  | [], [] => True
  | r :: rs, b :: bs => evalRowK K g12 g23 g31 r = K.eval b ∧ systemSatisfied K g12 g23 g31 rs bs
  | _, _ => False

theorem eval_add_k (K : CharZeroSqrt2Ring) (x y : ZSqrt2) :
    K.eval (ZSqrt2.add x y) = K.add (K.eval x) (K.eval y) := by
  unfold CharZeroSqrt2Ring.eval ZSqrt2.add
  rw [K.ofInt_add, K.ofInt_add, K.right_distrib]
  rw [K.add_assoc (K.ofInt x.a) (K.ofInt y.a) _,
      ← K.add_assoc (K.ofInt y.a) (K.mul (K.ofInt x.b) K.s) (K.mul (K.ofInt y.b) K.s),
      K.add_comm (K.ofInt y.a) (K.mul (K.ofInt x.b) K.s),
      K.add_assoc (K.mul (K.ofInt x.b) K.s) (K.ofInt y.a) (K.mul (K.ofInt y.b) K.s),
      ← K.add_assoc (K.ofInt x.a) (K.mul (K.ofInt x.b) K.s) _]

theorem eval_smul_k (K : CharZeroSqrt2Ring) (c : Int) (x : ZSqrt2) :
    K.eval (ZSqrt2.smul c x) = K.mul (K.ofInt c) (K.eval x) := by
  unfold CharZeroSqrt2Ring.eval ZSqrt2.smul
  rw [K.ofInt_mul, K.ofInt_mul, K.left_distrib, K.mul_assoc]

theorem evalRowK_zero (K : CharZeroSqrt2Ring) (g12 g23 g31 : K.R) :
    evalRowK K g12 g23 g31 (0, 0, 0) = K.zero := by
  unfold evalRowK
  rw [K.ofInt_zero, K.zero_mul, K.zero_mul, K.zero_mul, K.zero_add, K.zero_add]

theorem evalRowK_linear_step (K : CharZeroSqrt2Ring) (g12 g23 g31 : K.R)
    (yi : Int) (r s : Int × Int × Int) :
    evalRowK K g12 g23 g31 (yi * r.1 + s.1, yi * r.2.1 + s.2.1, yi * r.2.2 + s.2.2) =
      K.add (K.mul (K.ofInt yi) (evalRowK K g12 g23 g31 r)) (evalRowK K g12 g23 g31 s) := by
  unfold evalRowK
  rw [K.ofInt_add, K.ofInt_add, K.ofInt_add,
      K.ofInt_mul, K.ofInt_mul, K.ofInt_mul,
      K.right_distrib, K.right_distrib, K.right_distrib,
      K.mul_assoc, K.mul_assoc, K.mul_assoc,
      K.left_distrib, K.left_distrib]
  let A1 := K.mul (K.ofInt yi) (K.mul (K.ofInt r.1) g12)
  let B1 := K.mul (K.ofInt yi) (K.mul (K.ofInt r.2.1) g23)
  let C1 := K.mul (K.ofInt yi) (K.mul (K.ofInt r.2.2) g31)
  let A2 := K.mul (K.ofInt s.1) g12
  let B2 := K.mul (K.ofInt s.2.1) g23
  let C2 := K.mul (K.ofInt s.2.2) g31
  change K.add (K.add A1 A2) (K.add (K.add B1 B2) (K.add C1 C2)) =
    K.add (K.add A1 (K.add B1 C1)) (K.add A2 (K.add B2 C2))
  rw [K.add_assoc A1 A2 _, K.add_assoc A1 (K.add B1 C1) _]
  apply congrArg (fun t => K.add A1 t)
  rw [← K.add_assoc (K.add B1 C1) A2 _, K.add_comm (K.add B1 C1) A2, K.add_assoc A2 (K.add B1 C1) _]
  apply congrArg (fun t => K.add A2 t)
  rw [K.add_assoc B1 C1 (K.add B2 C2), ← K.add_assoc C1 B2 C2, K.add_comm C1 B2,
      K.add_assoc B2 C1 C2, ← K.add_assoc B1 B2 (K.add C1 C2)]

/-- General Inductive Farkas Dual Identity: if `A * g = b` holds across all rows (`systemSatisfied`),
    then for ANY integer dual vector `y` matching the row count, `(y^T A) * g = y^T b` in `K`. -/
theorem w1a_farkas_linear_combination (K : CharZeroSqrt2Ring) (g12 g23 g31 : K.R)
    (y : List Int) (rows : List (Int × Int × Int)) (target : List ZSqrt2)
    (hlen : y.length = rows.length)
    (hsat : systemSatisfied K g12 g23 g31 rows target) :
    evalRowK K g12 g23 g31 (dotCertA y rows) = K.eval (dotCertB y target) := by
  induction y generalizing rows target with
  | nil =>
    cases rows with
    | nil =>
      cases target with
      | nil =>
        unfold dotCertA dotCertB CharZeroSqrt2Ring.eval ZSqrt2.zero
        rw [evalRowK_zero, K.ofInt_zero, K.zero_mul, K.zero_add]
      | cons _ _ => exact False.elim hsat
    | cons _ _ =>
      cases hlen
  | cons yi ys ih =>
    cases rows with
    | nil => cases hlen
    | cons r rs =>
      cases target with
      | nil => exact False.elim hsat
      | cons b bs =>
        rcases hsat with ⟨hrow, hrest⟩
        have hlen' : ys.length = rs.length := by
          change ys.length + 1 = rs.length + 1 at hlen
          omega
        unfold dotCertA dotCertB
        rw [eval_add_k, eval_smul_k]
        have hrec := ih rs bs hlen' hrest
        rw [← hrow, ← hrec]
        exact evalRowK_linear_step K g12 g23 g31 yi r (dotCertA ys rs)

/-- End-to-End Farkas Non-Cloaking Theorem Directly From the Full 9-Row Constitutive System:
    If `(g12, g23, g31)` satisfies `A * g = b` (`systemSatisfied ... deltaDesignRowsR3 yTargetVecR3`)
    in ANY `CharZeroSqrt2Ring` (including `R`), applying `w1a_farkas_linear_combination` with
    `farkasDualCertR3` yields `0 = (y^T A)*g = y^T b = 10*sqrt(2) - 14 != 0`, contradiction! -/
theorem w1a_farkas_no_delta_cloak_from_system (K : CharZeroSqrt2Ring) (g12 g23 g31 : K.R)
    (hsat : systemSatisfied K g12 g23 g31 deltaDesignRowsR3 yTargetVecR3) :
    False := by
  have hcomb := w1a_farkas_linear_combination K g12 g23 g31
    farkasDualCertR3 deltaDesignRowsR3 yTargetVecR3 (by decide) hsat
  rw [w1a_farkas_cert_exact.1, w1a_farkas_cert_exact.2, evalRowK_zero] at hcomb
  have hne : K.eval { a := -14, b := 10 } ≠ K.zero :=
    K.eval_ne_zero { a := -14, b := 10 } (Or.inl (by decide))
  exact hne hcomb.symm

/-- Direct 3-Row Non-Cloaking Corollary (extracting rows 1, 2, 6 explicitly):
    NO triple of Delta conductances `(g12, g23, g31)` — positive or otherwise — can match
    even the 3-row subset `(I_2(1,0,0), I_3(1,0,0), I_1(1,-1,0))` of symmetric Y at r = 3. -/
theorem w1a_farkas_no_delta_cloak (K : CharZeroSqrt2Ring) (g12 _g23 g31 : K.R)
    (hRow1 : K.neg g12 = K.eval { a := -3, b := 2 })
    (hRow2 : K.neg g31 = K.eval { a := -3, b := 2 })
    (hRow6 : K.add (K.mul (K.ofInt 4) g12) g31 = K.eval { a := 1, b := 0 }) :
    False := by
  have h1 : K.add (K.mul (K.ofInt 4) (K.neg g12))
      (K.add (K.neg g31) (K.add (K.mul (K.ofInt 4) g12) g31)) = K.zero := by
    rw [K.mul_neg]
    rw [K.add_comm (K.mul (K.ofInt 4) g12) g31]
    rw [← K.add_assoc (K.neg g31) g31 (K.mul (K.ofInt 4) g12)]
    rw [K.neg_add, K.zero_add, K.neg_add]
  have h2 : K.add (K.mul (K.ofInt 4) (K.eval { a := -3, b := 2 }))
      (K.add (K.eval { a := -3, b := 2 }) (K.eval { a := 1, b := 0 })) = K.zero := by
    rw [hRow1, hRow2, hRow6] at h1
    exact h1
  have heval : K.add (K.mul (K.ofInt 4) (K.eval { a := -3, b := 2 }))
      (K.add (K.eval { a := -3, b := 2 }) (K.eval { a := 1, b := 0 })) =
      K.eval { a := -14, b := 10 } := by
    unfold CharZeroSqrt2Ring.eval
    rw [K.left_distrib]
    rw [← K.ofInt_mul, ← K.mul_assoc, ← K.ofInt_mul]
    rw [K.ofInt_zero, K.zero_mul, K.add_zero]
    rw [K.add_assoc (K.ofInt (-3)) (K.mul (K.ofInt 2) K.s) (K.ofInt 1)]
    rw [K.add_comm (K.mul (K.ofInt 2) K.s) (K.ofInt 1)]
    rw [← K.add_assoc (K.ofInt (-3)) (K.ofInt 1) (K.mul (K.ofInt 2) K.s)]
    rw [← K.ofInt_add]
    rw [K.add_assoc (K.ofInt (4 * -3)) (K.mul (K.ofInt (4 * 2)) K.s)
        (K.add (K.ofInt (-3 + 1)) (K.mul (K.ofInt 2) K.s))]
    rw [← K.add_assoc (K.mul (K.ofInt (4 * 2)) K.s) (K.ofInt (-3 + 1)) (K.mul (K.ofInt 2) K.s)]
    rw [K.add_comm (K.mul (K.ofInt (4 * 2)) K.s) (K.ofInt (-3 + 1))]
    rw [K.add_assoc (K.ofInt (-3 + 1)) (K.mul (K.ofInt (4 * 2)) K.s) (K.mul (K.ofInt 2) K.s)]
    rw [← K.add_assoc (K.ofInt (4 * -3)) (K.ofInt (-3 + 1)) _]
    rw [← K.ofInt_add]
    rw [← K.right_distrib, ← K.ofInt_add]
    rfl
  rw [heval] at h2
  have hne : K.eval { a := -14, b := 10 } ≠ K.zero :=
    K.eval_ne_zero { a := -14, b := 10 } (Or.inl (by decide))
  exact hne h2

-- ==========================================================================
-- Part 4: Law-4 Scope Honesty (3-Scalar Positive Fit Fails Off-Port I_2)
-- ==========================================================================

/-- Cleared-denominator (x3) asymmetric Delta weights fitting ONLY the 3 diagonal scalars
    `(I_1(1,0,0), I_2(0,1,0), I_1(1,-1,0))`:
    `3*g12 = 4*sqrt(2) - 5`, `3*g23 = 3*g31 = 23 - 16*sqrt(2)`. -/
def threeScalarFitScaled : ZSqrt2 × ZSqrt2 × ZSqrt2 :=
  ({ a := -5, b := 4 }, { a := 23, b := -16 }, { a := 23, b := -16 })

/-- Law-4 scope honesty theorem: the 3-scalar asymmetric fit is strictly positive
    (`32 > 25` and `529 > 512`), matches all 3 diagonal scalars identically,
    yet strictly fails off-port `I_2(1,0,0)` with nonzero discrepancy `(14 - 10*sqrt(2))/3`. -/
theorem w1a_three_scalar_fit_scope_honesty :
    let (g12, g23, g31) := threeScalarFitScaled
    ZSqrt2.posReal g12 ∧
    ZSqrt2.posReal g23 ∧
    ZSqrt2.add g12 g31 = ZSqrt2.smul 3 { a := 6, b := -4 } ∧
    ZSqrt2.add g12 g23 = ZSqrt2.smul 3 { a := 6, b := -4 } ∧
    ZSqrt2.add (ZSqrt2.smul 4 g12) g31 = ZSqrt2.smul 3 { a := 1, b := 0 } ∧
    ZSqrt2.sub (ZSqrt2.neg g12) (ZSqrt2.smul 3 { a := -3, b := 2 }) = { a := 14, b := -10 } ∧
    ZSqrt2.posReal (ZSqrt2.sub (ZSqrt2.smul 3 { a := -3, b := 2 }) (ZSqrt2.neg g12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · right; right; decide
  · right; left; decide
  · decide
  · decide
  · decide
  · decide
  · right; right; decide

end WallBreakerA
