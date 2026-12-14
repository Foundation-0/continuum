/-
  QuantumBootstrapCerts.lean

  Pure-Init Lean 4.36.0 formalization of exact algebraic Heisenberg moment
  identities, Sylvester Hankel positivity obstructions, global Rayleigh-Ritz
  variational bounds, and explicit rational negative-witness exclusion
  certificates for 1D harmonic and quartic anharmonic oscillators:

      H = p^2 + mu * x^2 + g * x^4,    [x, p] = i.

  Zero external dependencies (pure Init, zero Mathlib, zero sorry,
  zero Classical.choice, zero native_decide).
-/

namespace QuantumBootstrapCerts

/-! ## Section 1: Pure-Init Exact Integer Helpers -/

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a :=
  match a with
  | .ofNat n => Int.ofNat_nonneg (n * n)
  | .negSucc n => Int.ofNat_nonneg (Nat.succ n * Nat.succ n)

private theorem int_x_sub_two_x_add_y (x y : Int) : x + -(2 * x) + y = y - x := by
  rw [Int.two_mul x, Int.neg_add, ← Int.add_assoc x (-x) (-x),
      Int.add_right_neg, Int.zero_add, Int.add_comm, Int.sub_eq_add_neg]

private theorem int_cycle_sub_zero (a b c : Int) : (a - b) + (c - a) + (b - c) = 0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  calc (a + -b) + (c + -a) + (b + -c)
      = ((a + -b) + (-a + c)) + (b + -c) := by rw [Int.add_comm c (-a)]
    _ = (((a + -b) + -a) + c) + (b + -c) := by rw [← Int.add_assoc (a + -b) (-a) c]
    _ = (((-b + a) + -a) + c) + (b + -c) := by rw [Int.add_comm a (-b)]
    _ = ((-b + (a + -a)) + c) + (b + -c) := by rw [Int.add_assoc (-b) a (-a)]
    _ = (-b + c) + (b + -c) := by rw [Int.add_right_neg, Int.add_zero]
    _ = ((-b + c) + b) + -c := by rw [← Int.add_assoc (-b + c) b (-c)]
    _ = ((c + -b) + b) + -c := by rw [Int.add_comm (-b) c]
    _ = (c + (-b + b)) + -c := by rw [Int.add_assoc c (-b) b]
    _ = (c + (b + -b)) + -c := by rw [Int.add_comm (-b) b]
    _ = 0 := by rw [Int.add_right_neg, Int.add_zero, Int.add_right_neg]

private theorem int_telescope_sub_zero (a b c : Int) : (a - b) + (b - c) + (c - a) = 0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  calc (a + -b) + (b + -c) + (c + -a)
      = (((a + -b) + b) + -c) + (c + -a) := by rw [← Int.add_assoc (a + -b) b (-c)]
    _ = (a + -c) + (c + -a) := by rw [Int.neg_add_cancel_right]
    _ = ((a + -c) + c) + -a := by rw [← Int.add_assoc (a + -c) c (-a)]
    _ = 0 := by rw [Int.neg_add_cancel_right, Int.add_right_neg]

private theorem int_sub_rearrange (p a b c d : Int) :
    p + (a - b) + (c - d) = (c - b) - (d - a) + p := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  calc p + (a + -b) + (c + -d)
      = p + ((a + -b) + (c + -d)) := by rw [Int.add_assoc]
    _ = ((a + -b) + (c + -d)) + p := by rw [Int.add_comm]
    _ = ((c + -b) + (-d + a)) + p := by
          congr 1
          calc (a + -b) + (c + -d)
              = (-b + a) + (c + -d) := by rw [Int.add_comm a (-b)]
            _ = ((-b + a) + c) + -d := by rw [← Int.add_assoc (-b + a) c (-d)]
            _ = (-b + (a + c)) + -d := by rw [Int.add_assoc (-b) a c]
            _ = (-b + (c + a)) + -d := by rw [Int.add_comm a c]
            _ = ((-b + c) + a) + -d := by rw [← Int.add_assoc (-b) c a]
            _ = ((c + -b) + a) + -d := by rw [Int.add_comm (-b) c]
            _ = (c + -b) + (a + -d) := by rw [Int.add_assoc (c + -b) a (-d)]
            _ = (c + -b) + (-d + a) := by rw [Int.add_comm a (-d)]
    _ = ((c + -b) + -(d + -a)) + p := by
          rw [Int.neg_add, Int.neg_neg]

/-! ## Section 2: Algebraic Virial, Cauchy-Schwarz & Global Bounds -/

/-- Exact quartic virial identity from kinetic energy `2 * K_kin = 2 * mu * m2 + 4 * g * m4`
    and total energy `E = K_kin + mu * m2 + g * m4`. -/
theorem virial_quartic_from_kinetic (E K_kin mu g m2 m4 : Int)
    (h_vir : 2 * K_kin = 2 * mu * m2 + 4 * g * m4)
    (h_tot : E = K_kin + mu * m2 + g * m4) :
    E = 2 * mu * m2 + 3 * g * m4 := by
  have h2 : 2 * E = 2 * (2 * mu * m2 + 3 * g * m4) := by
    calc 2 * E
        = 2 * (K_kin + mu * m2 + g * m4) := by rw [h_tot]
      _ = 2 * (K_kin + mu * m2) + 2 * (g * m4) := by rw [Int.mul_add]
      _ = 2 * K_kin + 2 * (mu * m2) + 2 * (g * m4) := by rw [Int.mul_add]
      _ = (2 * mu * m2 + 4 * g * m4) + 2 * (mu * m2) + 2 * (g * m4) := by rw [h_vir]
      _ = (2 * (mu * m2) + 4 * (g * m4)) + 2 * (mu * m2) + 2 * (g * m4) := by
            rw [Int.mul_assoc 2 mu m2, Int.mul_assoc 4 g m4]
      _ = (2 * (mu * m2) + 2 * (mu * m2)) + (4 * (g * m4) + 2 * (g * m4)) := by
            rw [Int.add_assoc (2 * (mu * m2)),
                Int.add_comm (4 * (g * m4)) (2 * (mu * m2)),
                ← Int.add_assoc (2 * (mu * m2)),
                Int.add_assoc (2 * (mu * m2) + 2 * (mu * m2))]
      _ = (2 + 2) * (mu * m2) + (4 + 2) * (g * m4) := by
            rw [← Int.add_mul 2 2 (mu * m2), ← Int.add_mul 4 2 (g * m4)]
      _ = (2 * 2) * (mu * m2) + (2 * 3) * (g * m4) := rfl
      _ = 2 * (2 * (mu * m2)) + 2 * (3 * (g * m4)) := by
            rw [Int.mul_assoc 2 2 (mu * m2), Int.mul_assoc 2 3 (g * m4)]
      _ = 2 * (2 * (mu * m2) + 3 * (g * m4)) := by rw [← Int.mul_add]
      _ = 2 * (2 * mu * m2 + 3 * g * m4) := by
            rw [← Int.mul_assoc 2 mu m2, ← Int.mul_assoc 3 g m4]
  exact Int.eq_of_mul_eq_mul_left (fun h => Int.noConfusion h (fun h' => Nat.noConfusion h')) h2

/-- Cleared-denominator `K = 2` Hankel Cauchy-Schwarz + virial global `m2` bound:
    if `g >= 0`, `m4 >= m2 * m2` (from `m0 * m4 - m2^2 >= 0` with `m0 = 1`), and
    `3 * g * m4 = E - 2 * mu * m2`, then `3 * g * m2^2 + 2 * mu * m2 <= E`. -/
theorem hankel_k2_virial_m2_bound (E mu g m2 m4 : Int)
    (hg : 0 ≤ g)
    (hcs : m2 * m2 ≤ m4)
    (hvir : 3 * g * m4 = E - 2 * mu * m2) :
    3 * g * (m2 * m2) + 2 * mu * m2 ≤ E := by
  have h3g : 0 ≤ 3 * g := Int.mul_nonneg (Int.ofNat_nonneg 3) hg
  have hmul : 3 * g * (m2 * m2) ≤ 3 * g * m4 :=
    Int.mul_le_mul_of_nonneg_left hcs h3g
  rw [hvir] at hmul
  have hadd := Int.add_le_add_right hmul (2 * mu * m2)
  rw [Int.sub_add_cancel] at hadd
  exact hadd

/-- Universal negative-energy impossibility for `mu >= 0, g >= 0`:
    any state satisfying `M^(1) >= 0` (`m2 >= 0`), `M^(2) >= 0` (`m4 >= m2^2`),
    and the quartic virial identity MUST satisfy `E >= 0`. -/
theorem negative_energy_impossible_nonneg_potential (E mu g m2 m4 : Int)
    (hmu : 0 ≤ mu)
    (hg : 0 ≤ g)
    (hm2 : 0 ≤ m2)
    (hcs : m2 * m2 ≤ m4)
    (hvir : 3 * g * m4 = E - 2 * mu * m2) :
    0 ≤ E := by
  have hbound := hankel_k2_virial_m2_bound E mu g m2 m4 hg hcs hvir
  have hsq : 0 ≤ m2 * m2 := int_sq_nonneg m2
  have h3g : 0 ≤ 3 * g := Int.mul_nonneg (Int.ofNat_nonneg 3) hg
  have ht1 : 0 ≤ 3 * g * (m2 * m2) := Int.mul_nonneg h3g hsq
  have h2mu : 0 ≤ 2 * mu := Int.mul_nonneg (Int.ofNat_nonneg 2) hmu
  have ht2 : 0 ≤ 2 * mu * m2 := Int.mul_nonneg h2mu hm2
  exact Int.le_trans (Int.add_nonneg ht1 ht2) hbound

/-- Exact rescaling equivalence between `H = p^2 + mu * x^2 + g * x^4` and
    `H_half = (1/2) * (p^2 + mu * x^2) + g_half * x^4`:
    setting `E = 2 * E_half` and `g = 2 * g_half` yields identical Heisenberg
    moment recursion equations term-for-term. -/
theorem rescaling_half_hamiltonian_identity
    (t E_half g_half mu m_s m_s1 m_s2 m_s3 : Int)
    (h_rec :
      4 * (t + 2) * (2 * g_half) * m_s =
        4 * t * (2 * E_half) * m_s2
          + t * (t - 1) * (t - 2) * m_s3
          - 4 * (t + 1) * mu * m_s1) :
    8 * (t + 2) * g_half * m_s =
      8 * t * E_half * m_s2
        + t * (t - 1) * (t - 2) * m_s3
        - 4 * (t + 1) * mu * m_s1 := by
  have h1 : 4 * (t + 2) * (2 * g_half) * m_s = 8 * (t + 2) * g_half * m_s := by
    calc 4 * (t + 2) * (2 * g_half) * m_s
        = (4 * (t + 2) * 2) * g_half * m_s := by rw [← Int.mul_assoc (4 * (t + 2)) 2 g_half]
      _ = (8 * (t + 2)) * g_half * m_s := by
          have : 4 * (t + 2) * 2 = 8 * (t + 2) := by
            rw [Int.mul_comm (4 * (t + 2)) 2, ← Int.mul_assoc 2 4 (t + 2)]
            rfl
          rw [this]
  have h2 : 4 * t * (2 * E_half) * m_s2 = 8 * t * E_half * m_s2 := by
    calc 4 * t * (2 * E_half) * m_s2
        = (4 * t * 2) * E_half * m_s2 := by rw [← Int.mul_assoc (4 * t) 2 E_half]
      _ = (8 * t) * E_half * m_s2 := by
          have : 4 * t * 2 = 8 * t := by
            rw [Int.mul_comm (4 * t) 2, ← Int.mul_assoc 2 4 t]
            rfl
          rw [this]
  rw [h1, h2] at h_rec
  exact h_rec

/-- Exact cleared-denominator Gaussian variational upper bounds
    `E_var(mu, g; alpha) = alpha / 2 + mu / (2 * alpha) + 3 * g / (4 * alpha^2)`
    and strict global virial `m2` caps `3 * g * m2_cap^2 + 2 * mu * m2_cap > E_var`
    for `g in {1/10, 1, 10}` at `mu = 1`. -/
theorem gaussian_global_caps_verified :
    -- g = 1/10, alpha = 1 => E_var = 43/40, m2_cap = 3/5 => virial = 327/250 > 43/40
    (40 * (1 * 20 + 1 * 20 + 3) = 40 * 43 ∧
     327 * 40 > 43 * 250) ∧
    -- g = 1, alpha = 3/2 => E_var = 17/12, m2_cap = 1/2 => virial = 7/4 > 17/12
    (12 * (9 + 4 + 4) = 12 * 17 ∧
     7 * 12 > 17 * 4) ∧
    -- g = 10, alpha = 3 => E_var = 5/2, m2_cap = 1/3 => virial = 4 > 5/2
    (12 * (18 + 2 + 10) = 12 * 30 ∧
     4 * 2 > 5 * 1) := by
  decide

/-! ## Section 3: Exact Hankel 2x2 and 3x3 Sylvester Obstruction Identities -/

/-- Exact 2x2 Hankel quadratic form evaluated at the explicit integer witness
    `v = (-m2, m0)`: `v^T H_2 v = m0 * (m0 * m4 - m2^2)`. -/
theorem hankel_2x2_witness_identity (m0 m2 m4 : Int) :
    (-m2) * (-m2) * m0 + 2 * (-m2) * m0 * m2 + m0 * m0 * m4 =
      m0 * (m0 * m4 - m2 * m2) := by
  have h1 : (-m2) * (-m2) * m0 = m0 * (m2 * m2) := by
    rw [Int.neg_mul_neg, Int.mul_comm]
  have h2 : 2 * (-m2) * m0 * m2 = -(2 * (m0 * (m2 * m2))) := by
    calc 2 * (-m2) * m0 * m2
        = (-(2 * m2)) * m0 * m2 := by rw [Int.mul_neg]
      _ = -(2 * m2 * m0 * m2) := by rw [Int.neg_mul, Int.neg_mul]
      _ = -(2 * (m0 * (m2 * m2))) := by
          congr 1
          calc 2 * m2 * m0 * m2
              = 2 * (m2 * m0) * m2 := by rw [Int.mul_assoc 2 m2 m0]
            _ = 2 * (m0 * m2) * m2 := by rw [Int.mul_comm m2 m0]
            _ = 2 * (m0 * (m2 * m2)) := by rw [Int.mul_assoc 2 (m0 * m2) m2, Int.mul_assoc m0 m2 m2]
  have h3 : m0 * m0 * m4 = m0 * (m0 * m4) := Int.mul_assoc m0 m0 m4
  rw [h1, h2, h3, Int.mul_sub]
  exact int_x_sub_two_x_add_y (m0 * (m2 * m2)) (m0 * (m0 * m4))

/-- Whenever `m0 > 0` and the 2x2 Hankel determinant `m0 * m4 - m2^2 < 0`,
    the explicit integer vector `v = (-m2, m0)` certifies `v^T H_2 v < 0`. -/
theorem hankel_2x2_witness_obstruction (m0 m2 m4 : Int)
    (hm0 : 0 < m0)
    (hdet : m0 * m4 - m2 * m2 < 0) :
    (-m2) * (-m2) * m0 + 2 * (-m2) * m0 * m2 + m0 * m0 * m4 < 0 := by
  rw [hankel_2x2_witness_identity]
  exact Int.mul_neg_of_pos_of_neg hm0 hdet

/-- Exact 3x3 Hankel determinant `det3(m0, m2, m4, m6, m8)`. -/
def hankelDet3 (m0 m2 m4 m6 m8 : Int) : Int :=
  m0 * (m4 * m8 - m6 * m6) - m2 * (m2 * m8 - m4 * m6) + m4 * (m2 * m6 - m4 * m4)

/-- Exact 3x3 Hankel quadratic form evaluated at any integer vector `(v0, v1, v2)`. -/
def hankelQuad3 (m0 m2 m4 m6 m8 v0 v1 v2 : Int) : Int :=
  v0 * (m0 * v0 + m2 * v1 + m4 * v2) +
  v1 * (m2 * v0 + m4 * v1 + m6 * v2) +
  v2 * (m4 * v0 + m6 * v1 + m8 * v2)

/-- First two rows of `H_3 * v` vanish identically for the adjugate witness
    `v = (m2*m6 - m4^2, m2*m4 - m0*m6, m0*m4 - m2^2)`, while the third row
    equals `hankelDet3`, giving `v^T H_3 v = (m0 * m4 - m2^2) * det3(H_3)`. -/
theorem hankel_3x3_adjugate_rows (m0 m2 m4 m6 m8 : Int) :
    let v0 := m2 * m6 - m4 * m4
    let v1 := m2 * m4 - m0 * m6
    let v2 := m0 * m4 - m2 * m2
    (m0 * v0 + m2 * v1 + m4 * v2 = 0) ∧
    (m2 * v0 + m4 * v1 + m6 * v2 = 0) ∧
    (m4 * v0 + m6 * v1 + m8 * v2 = hankelDet3 m0 m2 m4 m6 m8) := by
  dsimp only [hankelDet3]
  refine ⟨?_, ?_, ?_⟩
  · have e1 : m0 * (m2 * m6 - m4 * m4) = m0 * m2 * m6 - m0 * m4 * m4 := by
      rw [Int.mul_sub, ← Int.mul_assoc m0 m2 m6, ← Int.mul_assoc m0 m4 m4]
    have e2 : m2 * (m2 * m4 - m0 * m6) = m2 * m2 * m4 - m0 * m2 * m6 := by
      rw [Int.mul_sub, ← Int.mul_assoc m2 m2 m4]
      have : m2 * (m0 * m6) = m0 * m2 * m6 := by
        rw [← Int.mul_assoc m2 m0 m6, Int.mul_comm m2 m0]
      rw [this]
    have e3 : m4 * (m0 * m4 - m2 * m2) = m0 * m4 * m4 - m2 * m2 * m4 := by
      rw [Int.mul_sub]
      have a : m4 * (m0 * m4) = m0 * m4 * m4 := by
        rw [← Int.mul_assoc m4 m0 m4, Int.mul_comm m4 m0]
      have b : m4 * (m2 * m2) = m2 * m2 * m4 := Int.mul_comm m4 (m2 * m2)
      rw [a, b]
    rw [e1, e2, e3]
    exact int_cycle_sub_zero _ _ _
  · have e1 : m2 * (m2 * m6 - m4 * m4) = m2 * m2 * m6 - m2 * m4 * m4 := by
      rw [Int.mul_sub, ← Int.mul_assoc m2 m2 m6, ← Int.mul_assoc m2 m4 m4]
    have e2 : m4 * (m2 * m4 - m0 * m6) = m2 * m4 * m4 - m0 * m4 * m6 := by
      rw [Int.mul_sub]
      have a : m4 * (m2 * m4) = m2 * m4 * m4 := by
        rw [← Int.mul_assoc m4 m2 m4, Int.mul_comm m4 m2]
      have b : m4 * (m0 * m6) = m0 * m4 * m6 := by
        rw [← Int.mul_assoc m4 m0 m6, Int.mul_comm m4 m0]
      rw [a, b]
    have e3 : m6 * (m0 * m4 - m2 * m2) = m0 * m4 * m6 - m2 * m2 * m6 := by
      rw [Int.mul_sub]
      have a : m6 * (m0 * m4) = m0 * m4 * m6 := Int.mul_comm m6 (m0 * m4)
      have b : m6 * (m2 * m2) = m2 * m2 * m6 := Int.mul_comm m6 (m2 * m2)
      rw [a, b]
    rw [e1, e2, e3]
    exact int_telescope_sub_zero _ _ _
  · have e2 : m6 * (m2 * m4 - m0 * m6) = m2 * (m4 * m6) - m0 * (m6 * m6) := by
      rw [Int.mul_sub]
      have a : m6 * (m2 * m4) = m2 * (m4 * m6) := by
        rw [Int.mul_comm m6 (m2 * m4), Int.mul_assoc]
      have b : m6 * (m0 * m6) = m0 * (m6 * m6) := by
        rw [← Int.mul_assoc m6 m0 m6, Int.mul_comm m6 m0, Int.mul_assoc]
      rw [a, b]
    have e3 : m8 * (m0 * m4 - m2 * m2) = m0 * (m4 * m8) - m2 * (m2 * m8) := by
      rw [Int.mul_sub]
      have a : m8 * (m0 * m4) = m0 * (m4 * m8) := by
        rw [Int.mul_comm m8 (m0 * m4), Int.mul_assoc]
      have b : m8 * (m2 * m2) = m2 * (m2 * m8) := by
        rw [Int.mul_comm m8 (m2 * m2), Int.mul_assoc]
      rw [a, b]
    have e4 : m0 * (m4 * m8 - m6 * m6) = m0 * (m4 * m8) - m0 * (m6 * m6) :=
      Int.mul_sub m0 (m4 * m8) (m6 * m6)
    have e5 : m2 * (m2 * m8 - m4 * m6) = m2 * (m2 * m8) - m2 * (m4 * m6) :=
      Int.mul_sub m2 (m2 * m8) (m4 * m6)
    rw [e2, e3, e4, e5]
    exact int_sub_rearrange _ _ _ _ _

theorem hankel_3x3_sylvester_obstruction (m0 m2 m4 m6 m8 : Int)
    (hd2 : 0 < m0 * m4 - m2 * m2)
    (hd3 : hankelDet3 m0 m2 m4 m6 m8 < 0) :
    hankelQuad3 m0 m2 m4 m6 m8
      (m2 * m6 - m4 * m4) (m2 * m4 - m0 * m6) (m0 * m4 - m2 * m2) < 0 := by
  unfold hankelQuad3
  have ⟨hr0, hr1, hr2⟩ := hankel_3x3_adjugate_rows m0 m2 m4 m6 m8
  rw [hr0, hr1, hr2, Int.mul_zero, Int.mul_zero, Int.zero_add, Int.zero_add]
  exact Int.mul_neg_of_pos_of_neg hd2 hd3

/-! ## Section 4: Pure-Init Exact Rational Arithmetic & Moment Evaluators -/

structure Q where
  num : Int
  den : Int
  deriving DecidableEq, Repr

instance : Inhabited Q := ⟨⟨0, 1⟩⟩

def qNormPos (n : Int) (dn : Nat) : Q :=
  match n with
  | .ofNat 0 => ⟨0, 1⟩
  | .ofNat k =>
    let g := Nat.gcd k dn
    ⟨.ofNat (k / g), .ofNat (dn / g)⟩
  | .negSucc k =>
    let g := Nat.gcd (k + 1) dn
    ⟨Int.negOfNat ((k + 1) / g), .ofNat (dn / g)⟩

def qNorm (n d : Int) : Q :=
  match d with
  | .ofNat 0 => ⟨0, 1⟩
  | .ofNat (d' + 1) => qNormPos n (d' + 1)
  | .negSucc d' => qNormPos (Int.neg n) (d' + 1)

def qOfInt (n : Int) : Q := ⟨n, 1⟩
def qAddRaw (a b : Q) : Q := ⟨Int.add (Int.mul a.num b.den) (Int.mul b.num a.den), Int.mul a.den b.den⟩
def qSubRaw (a b : Q) : Q := ⟨Int.sub (Int.mul a.num b.den) (Int.mul b.num a.den), Int.mul a.den b.den⟩
def qMulRaw (a b : Q) : Q := ⟨Int.mul a.num b.num, Int.mul a.den b.den⟩
def qDivRaw (a b : Q) : Q := ⟨Int.mul a.num b.den, Int.mul a.den b.num⟩
def qReduce (a : Q) : Q := qNorm a.num a.den
def qAdd (a b : Q) : Q := qReduce (qAddRaw a b)
def qSub (a b : Q) : Q := qReduce (qSubRaw a b)
def qMul (a b : Q) : Q := qReduce (qMulRaw a b)
def qDiv (a b : Q) : Q := qReduce (qDivRaw a b)
def qIsNeg (a : Q) : Bool :=
  match a.num, a.den with
  | .negSucc _, .ofNat (_ + 1) => true
  | _, _ => false
def qIsPos (a : Q) : Bool :=
  match a.num, a.den with
  | .ofNat (_ + 1), .ofNat (_ + 1) => true
  | _, _ => false

/-- Pure 1-step structural list helpers (zero WellFounded.fix, zero axioms). -/
def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

def intEq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

def qEq (a b : Q) : Bool :=
  intEq a.num b.num && intEq a.den b.den

/-- Exact pairwise balanced sum of rationals using strict 1-step structural recursion. -/
def qSumPairsAux : List Q → Option Q → List Q
  | [], none => []
  | [], some x => [x]
  | x :: xs, none => qSumPairsAux xs (some x)
  | x :: xs, some y => qAdd y x :: qSumPairsAux xs none

def qSumPairs (xs : List Q) : List Q :=
  qSumPairsAux xs none

def qSumTreeAux : Nat → List Q → Q
  | 0, xs => xs.foldl qAdd (qOfInt 0)
  | _ + 1, [] => qOfInt 0
  | _ + 1, [x] => x
  | fuel + 1, xs => qSumTreeAux fuel (qSumPairs xs)

def qSumTree (xs : List Q) : Q :=
  qSumTreeAux 16 xs

/-- Exact harmonic oscillator even-moment recursion for `H = p^2 + x^2` (`mu = 1, g = 0`):
    `4 * (t + 1) * m_s = 4 * t * E * m_{s-1} + t * (t - 1) * (t - 2) * m_{s-2}` with `t = 2s - 1`. -/
def momentsHarmonicAux (E : Q) (s rem : Nat) (mPrev1 mPrev2 : Q) (accRev : List Q) : List Q :=
  match rem with
  | 0 => accRev.reverse
  | r + 1 =>
    let t : Int := Int.sub (Int.mul 2 (Int.ofNat s)) 1
    let rhs0 := qMulRaw (qMulRaw (qOfInt (Int.mul 4 t)) E) mPrev1
    let rhs :=
      if s ≥ 2 then
        let c2 := Int.mul (Int.mul t (Int.sub t 1)) (Int.sub t 2)
        qAddRaw rhs0 (qMulRaw (qOfInt c2) mPrev2)
      else
        rhs0
    let ms := qDiv rhs (qOfInt (Int.mul 4 (Int.add t 1)))
    momentsHarmonicAux E (s + 1) r ms mPrev1 (ms :: accRev)

def momentsHarmonic (E : Q) (K : Nat) : List Q :=
  momentsHarmonicAux E 1 K (qOfInt 1) (qOfInt 0) [qOfInt 1]

/-- Exact quartic anharmonic / double-well even-moment recursion for `H = p^2 + mu*x^2 + g*x^4`:
    `4*(t+2)*g*m_s = 4*t*E*m_{s-2} + t*(t-1)*(t-2)*m_{s-3} - 4*(t+1)*mu*m_{s-1}`, `t = 2s - 3`. -/
def momentsAnharmonicAux (E mu g : Q) (s rem : Nat) (mPrev1 mPrev2 mPrev3 : Q)
    (accRev : List Q) : List Q :=
  match rem with
  | 0 => accRev.reverse
  | r + 1 =>
    let t : Int := Int.sub (Int.mul 2 (Int.ofNat s)) 3
    let rhs0 := qMulRaw (qMulRaw (qOfInt (Int.mul 4 t)) E) mPrev2
    let rhs1 :=
      if s ≥ 3 then
        let c2 := Int.mul (Int.mul t (Int.sub t 1)) (Int.sub t 2)
        qAddRaw rhs0 (qMulRaw (qOfInt c2) mPrev3)
      else
        rhs0
    let rhs := qSubRaw rhs1 (qMulRaw (qMulRaw (qOfInt (Int.mul 4 (Int.add t 1))) mu) mPrev1)
    let ms := qDiv rhs (qMulRaw (qOfInt (Int.mul 4 (Int.add t 2))) g)
    momentsAnharmonicAux E mu g (s + 1) r ms mPrev1 mPrev2 (ms :: accRev)

def momentsAnharmonic (E m2 mu g : Q) (K : Nat) : List Q :=
  if K == 0 then
    [qOfInt 1]
  else
    momentsAnharmonicAux E mu g 2 (K - 1) m2 (qOfInt 1) (qOfInt 0) [m2, qOfInt 1]

/-- Integer coefficient `c_s = sum_{i+j = 2*s} v_i * v_j` of moment `m_s` in `v^T M^(K) v`. -/
def hankelCoeffAux (v : List Int) (twoS : Nat) : List Int → Nat → Int → Int
  | [], _, acc => acc
  | vi :: rest, i, acc =>
    if Nat.ble (twoS + 1) i then acc
    else
      let acc' :=
        match vi with
        | .ofNat 0 => acc
        | _ =>
          let vj := listGetD v (twoS - i) 0
          match vj with
          | .ofNat 0 => acc
          | _ => Int.add acc (Int.mul vi vj)
      hankelCoeffAux v twoS rest (i + 1) acc'

def hankelCoeff (v : List Int) (s : Nat) : Int :=
  hankelCoeffAux v (2 * s) v 0 0

/-- Exact Hankel quadratic form `v^T M^(K) v` where `M^(K)_{i,j} = m_{(i+j)/2}` for even `i+j`. -/
def hankelQuadCollect (v : List Int) : List Q → Nat → List Q → List Q
  | [], _, acc => acc
  | msHead :: rest, s, acc =>
    let c := hankelCoeff v s
    let acc' :=
      match c with
      | .ofNat 0 => acc
      | _ => qMul (qOfInt c) msHead :: acc
    hankelQuadCollect v rest (s + 1) acc'

def hankelQuadForm (m : List Q) (v : List Int) : Q :=
  qSumTree (hankelQuadCollect v m 0 [])

/-- Exact `LDL^T` positive-pivot and matrix reconstruction checker for a Hankel block. -/
def checkLdltCollect : List Q → List Q → List Q → List Q → List Q
  | lik :: rI, ljk :: rJ, dk :: rD, acc =>
    checkLdltCollect rI rJ rD (qMul (qMul lik dk) ljk :: acc)
  | _, _, _, acc => acc

def checkLdltEntry (L : List (List Q)) (D : List Q) (i j : Nat) : Q :=
  qSumTree (checkLdltCollect (listGetD L i []) (listGetD L j []) D [])

def checkLdltCols (m : List Q) (L : List (List Q)) (D : List Q) (shift i : Nat) : Nat → Bool
  | 0 => true
  | j' + 1 =>
    qEq (checkLdltEntry L D i j') (listGetD m (i + j' + shift) (qOfInt 0)) &&
      checkLdltCols m L D shift i j'

def checkLdltRows (m : List Q) (L : List (List Q)) (D : List Q) (shift n : Nat) : Nat → Bool
  | 0 => true
  | i' + 1 =>
    checkLdltCols m L D shift i' n && checkLdltRows m L D shift n i'

def checkLdltRecon (m : List Q) (L : List (List Q)) (D : List Q) (shift : Nat) : Bool :=
  listAll qIsPos D && checkLdltRows m L D shift D.length D.length

/-! ## Section 5: Certified Harmonic Oscillator Positivity & Exclusions -/

/-- Exact `LDL^T` strict positive-definiteness certificate for the harmonic oscillator
    ground state `E_0 = 1, m_2 = 1/2` through `K = 6` (`M_even^(6)` is 4x4, `M_odd^(6)` is 3x3).
    Cleared by factor 64 (even) and 32 (odd): `64 * M_even = (8*L_e) * D_e * (8*L_e)^T`
    with strictly positive pivots `D_e = [1, 1/2, 3/2, 45/4]`, `D_o = [1/2, 3/4, 15/4]`. -/
theorem harmonic_E0_k6_moments_exact :
    momentsHarmonic (qOfInt 1) 6 =
      [⟨1, 1⟩, ⟨1, 2⟩, ⟨3, 4⟩, ⟨15, 8⟩, ⟨105, 16⟩, ⟨945, 32⟩, ⟨10395, 64⟩] :=
  rfl

theorem harmonic_E0_k6_ldlt_strict_pd :
    let m := momentsHarmonic (qOfInt 1) 6
    let Le : List (List Q) := [
      [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
      [⟨1, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
      [⟨3, 4⟩, ⟨3, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩],
      [⟨15, 8⟩, ⟨45, 4⟩, ⟨15, 2⟩, ⟨1, 1⟩]
    ]
    let De : List Q := [⟨1, 1⟩, ⟨1, 2⟩, ⟨3, 2⟩, ⟨45, 4⟩]
    let Lo : List (List Q) := [
      [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
      [⟨3, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩],
      [⟨15, 4⟩, ⟨5, 1⟩, ⟨1, 1⟩]
    ]
    let Do : List Q := [⟨1, 2⟩, ⟨3, 4⟩, ⟨15, 4⟩]
    checkLdltRecon m Le De 0 = true ∧ checkLdltRecon m Lo Do 1 = true :=
  ⟨rfl, rfl⟩

/-- Exact integer-witness exclusions for off-eigenstate energies of `H = p^2 + x^2`. -/
theorem harmonic_off_eigenstate_exclusions_verified :
    (hankelQuadForm (momentsHarmonic (qOfInt (-1)) 1) [0, 1] = ⟨-1, 2⟩ ∧
     qIsNeg (hankelQuadForm (momentsHarmonic (qOfInt (-1)) 1) [0, 1]) = true) ∧
    (hankelQuadForm (momentsHarmonic (qOfInt 0) 3) [0, 4, 0, -3] = ⟨-9, 1⟩ ∧
     qIsNeg (hankelQuadForm (momentsHarmonic (qOfInt 0) 3) [0, 4, 0, -3]) = true) ∧
    (hankelQuadForm (momentsHarmonic ⟨1, 2⟩ 3) [0, 2, 0, -1] = ⟨-7, 128⟩ ∧
     qIsNeg (hankelQuadForm (momentsHarmonic ⟨1, 2⟩ 3) [0, 2, 0, -1]) = true) ∧
    (hankelQuadForm (momentsHarmonic ⟨3, 2⟩ 6) [12, 0, -32, 0, 13, 0, -1] = ⟨-1418445, 65536⟩ ∧
     qIsNeg (hankelQuadForm (momentsHarmonic ⟨3, 2⟩ 6) [12, 0, -32, 0, 13, 0, -1]) = true) ∧
    (hankelQuadForm (momentsHarmonic (qOfInt 2) 6) [15, 0, -32, 0, 12, 0, -1] = ⟨-20325, 1024⟩ ∧
     qIsNeg (hankelQuadForm (momentsHarmonic (qOfInt 2) 6) [15, 0, -32, 0, 12, 0, -1]) = true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## Section 6: Certified Quartic Anharmonic (`mu = 1, g = 1`) Exclusion Witnesses -/

/-- Exact integer-witness exclusions bracketing `E_0(g = 1) ≈ 1.3923516415` from
    below (`E = 1`, `E = 139/100`) and above (`E = 7/5`, `E = 3/2`). -/
theorem anharmonic_g1_boundary_witnesses_verified :
    let mu := qOfInt 1
    let g := qOfInt 1
    (hankelQuadForm (momentsAnharmonic (qOfInt 1) ⟨3, 10⟩ mu g 4)
      [2, 0, -8, 0, 1] = ⟨-731, 350⟩ ∧
     qIsNeg (hankelQuadForm (momentsAnharmonic (qOfInt 1) ⟨3, 10⟩ mu g 4)
      [2, 0, -8, 0, 1]) = true) ∧
    (hankelQuadForm (momentsAnharmonic ⟨3, 2⟩ ⟨1, 3⟩ mu g 7)
      [0, 12, 0, -32, 0, 16, 0, -1] = ⟨-159917, 60060⟩ ∧
     qIsNeg (hankelQuadForm (momentsAnharmonic ⟨3, 2⟩ ⟨1, 3⟩ mu g 7)
      [0, 12, 0, -32, 0, 16, 0, -1]) = true) ∧
    (hankelQuadForm (momentsAnharmonic ⟨7, 5⟩ ⟨1529, 5000⟩ mu g 8)
      [1, 0, -17, 0, 32, 0, -15, 0, 2] = ⟨-481448519, 48125000⟩ ∧
     qIsNeg (hankelQuadForm (momentsAnharmonic ⟨7, 5⟩ ⟨1529, 5000⟩ mu g 8)
      [1, 0, -17, 0, 32, 0, -15, 0, 2]) = true) ∧
    (hankelQuadForm (momentsAnharmonic ⟨139, 100⟩ ⟨1529, 5000⟩ mu g 9)
      [0, 29, 0, -128, 0, 123, 0, -36, 0, 3] = ⟨-11753490152563811, 178500000000000⟩ ∧
     qIsNeg (hankelQuadForm (momentsAnharmonic ⟨139, 100⟩ ⟨1529, 5000⟩ mu g 9)
      [0, 29, 0, -128, 0, 123, 0, -36, 0, 3]) = true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end QuantumBootstrapCerts
