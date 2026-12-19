/-
  Binary64CliffAtlas.OrbitalAndACPF
  Pure-Init Lean 4.36.0 exact theorems (zero Classical.choice, zero Quot.sound) for:
  1. 2-Bus Rectangular AC Power-Flow Past-Nose Impossibility Theorem:
     when `Delta = B^2*D - 4*P_L^2*D - 4*B*Q_num < 0` (`B > 0, D > 0`), NO rational
     operating point `(f_n/s, e_n/s)` with `s > 0` satisfies both AC power-flow equations.
  2. Exact Affine Interval Enclosure Theorem (Krawczyk Jacobian sign preservation).
  3. Exact Orbital Conjunction Interior-Window Breach Theorem:
     cleared-denominator evaluation certifies breach at `t* = p/d` strictly inside `(t0, t1)`
     while every integer ephemeris sample `k in [t0, t1]` remains strictly safe (`> 0`).
-/

import Binary64CliffAtlas.SylvesterSchur

namespace Binary64CliffAtlas

private theorem int_eq_of_add_eq' (x y z : Int) (h : x + z = y + z) : x = y := by
  have h1 := congrArg (· + (-z)) h
  simpa only [Int.add_assoc, Int.add_right_neg, Int.add_zero] using h1

private theorem int_two_mul' (u : Int) : 2 * u = u + u := by
  rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]

private theorem int_four_mul' (u : Int) : 4 * u = (u + u) + (u + u) := by
  rw [show (4 : Int) = (1 + 1) + (1 + 1) from rfl, Int.add_mul, Int.add_mul, Int.one_mul]

private theorem int_cancel4 (u v : Int) :
    u + (-v + -v + (-v + -v)) + (v + v + (v + v)) = u := by
  calc u + (-v + -v + (-v + -v)) + (v + v + (v + v))
      = u + (-v + v) + (-v + v) + (-v + v) + (-v + v) := by ac_rfl
    _ = u + 0 + 0 + 0 + 0 := by rw [Int.add_left_neg]
    _ = u := by simp only [Int.add_zero]

/-- 2-Bus Rectangular AC Power-Flow Past-Nose Impossibility Theorem (universally quantified
    over all rational voltages `(f_n / s, e_n / s)` with positive denominator `s > 0`):
    Given positive susceptance `B > 0`, integer active load `P_L`, and rational reactive load
    `Q_L = Q_num / D` (`D > 0`), the rectangular AC power-flow equations are:
      (1) `P_L * s + B * f_n = 0`
      (2) `Q_num * s^2 + B * D * (e_n^2 + f_n^2 - e_n * s) = 0`.
    If the exact discriminant `B^2 * D - 4 * P_L^2 * D - 4 * B * Q_num < 0`, then NO
    rational voltage `(f_n / s, e_n / s)` can solve (1) and (2) simultaneously. -/
theorem acpf_2bus_past_nose_no_rational_root
    (B PL Q_num D : Int)
    (hB : 0 < B) (hD : 0 < D)
    (hdisc : B * B * D - 4 * PL * PL * D - 4 * B * Q_num < 0) :
    ∀ (f_n e_n s : Int), 0 < s →
      PL * s + B * f_n = 0 →
      Q_num * s * s + B * D * (e_n * e_n + f_n * f_n - e_n * s) = 0 →
      False := by
  intro f_n e_n s hs h1 h2
  -- Eliminate f_n via B * f_n = -PL * s and complete the square in e_n:
  -- D * (2 * B * e_n - B * s)^2 = s^2 * (B^2 * D - 4 * PL^2 * D - 4 * B * Q_num).
  have hbf : B * f_n = -(PL * s) := by
    have ha := congrArg (· + -(PL * s)) h1
    rw [Int.zero_add] at ha
    have hl : PL * s + B * f_n + -(PL * s) = B * f_n := by
      calc PL * s + B * f_n + -(PL * s)
          = B * f_n + (PL * s + -(PL * s)) := by ac_rfl
        _ = B * f_n + 0 := by rw [Int.add_right_neg]
        _ = B * f_n := by rw [Int.add_zero]
    rw [hl] at ha
    exact ha
  -- Step 1: 4 * B * (Eq 2) = 0 gives:
  -- 4 * B * Q_num * s^2 + 4 * B^2 * D * e_n^2 + 4 * D * (B*f_n)^2 - 4 * B^2 * D * e_n * s = 0
  have h2s : 4 * B * (Q_num * s * s + B * D * (e_n * e_n + f_n * f_n - e_n * s)) = 0 := by
    rw [h2, Int.mul_zero]
  have hclean :
      D * ((2 * B * e_n - B * s) * (2 * B * e_n - B * s))
      = s * s * (B * B * D - 4 * PL * PL * D - 4 * B * Q_num) := by
    -- Subtract h2s = 0 and substitute B * f_n = -(PL * s):
    have hbf2 : (B * f_n) * (B * f_n) = (PL * s) * (PL * s) := by
      rw [hbf, Int.neg_mul_neg]
    have h4D_bf : 4 * B * (B * D * (f_n * f_n)) = 4 * D * ((PL * s) * (PL * s)) := by
      calc 4 * B * (B * D * (f_n * f_n))
          = 4 * D * ((B * f_n) * (B * f_n)) := by ac_rfl
        _ = 4 * D * ((PL * s) * (PL * s)) := by rw [hbf2]
    have h2sub :
        4 * B * (Q_num * s * s)
        + 4 * B * (B * D * (e_n * e_n))
        + 4 * D * ((PL * s) * (PL * s))
        - 4 * B * (B * D * (e_n * s)) = 0 := by
      have h2exp :
          4 * B * (Q_num * s * s + B * D * (e_n * e_n + f_n * f_n - e_n * s))
          = 4 * B * (Q_num * s * s)
            + 4 * B * (B * D * (e_n * e_n))
            + 4 * B * (B * D * (f_n * f_n))
            - 4 * B * (B * D * (e_n * s)) := by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
        ac_rfl
      rw [h2exp, h4D_bf] at h2s
      exact h2s
    -- Now cancel all 4-fold negative terms against h2sub = 0!
    have hadd0 :
        D * ((2 * B * e_n - B * s) * (2 * B * e_n - B * s))
        = s * s * (B * B * D - 4 * PL * PL * D - 4 * B * Q_num)
          + (4 * B * (Q_num * s * s)
             + 4 * B * (B * D * (e_n * e_n))
             + 4 * D * ((PL * s) * (PL * s))
             - 4 * B * (B * D * (e_n * s))) := by
      apply int_eq_of_add_eq' _ _
        ((s * s * (B * Q_num) + s * s * (B * Q_num) + (s * s * (B * Q_num) + s * s * (B * Q_num)))
         + (s * s * (PL * PL * D) + s * s * (PL * PL * D) + (s * s * (PL * PL * D) + s * s * (PL * PL * D)))
         + (D * (B * e_n * (B * s)) + D * (B * e_n * (B * s)) + (D * (B * e_n * (B * s)) + D * (B * e_n * (B * s)))))
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
                 Int.neg_neg, Int.neg_add, int_two_mul', int_four_mul']
      let tQ := s * s * (B * Q_num)
      let tP := s * s * (PL * PL * D)
      let tE := D * (B * e_n * (B * s))
      let tE2 := D * (B * e_n * (B * e_n))
      let tS2 := D * (B * s * (B * s))
      have hsym : D * (B * s * (B * e_n)) = tE := by dsimp [tE]; ac_rfl
      have hS2 : s * s * (B * B * D) = tS2 := by dsimp [tS2]; ac_rfl
      have hBQ : B * (Q_num * s * s) = tQ := by dsimp [tQ]; ac_rfl
      have hBE2 : B * (B * D * (e_n * e_n)) = tE2 := by dsimp [tE2]; ac_rfl
      have hDP : D * (PL * s * (PL * s)) = tP := by dsimp [tP]; ac_rfl
      have hBE : B * (B * D * (e_n * s)) = tE := by dsimp [tE]; ac_rfl
      rw [hsym, hS2, hBQ, hBE2, hDP, hBE]
      change (tE2 + tE2 + -tE) + (tE2 + tE2 + -tE) + (-tE + -tE + tS2)
             + ((tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) + (tE + tE + (tE + tE)))
             = tS2 + (-tP + -tP + (-tP + -tP)) + (-tQ + -tQ + (-tQ + -tQ))
               + (tQ + tQ + (tQ + tQ) + (tE2 + tE2 + (tE2 + tE2))
                  + (tP + tP + (tP + tP)) + (-tE + -tE + (-tE + -tE)))
               + ((tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) + (tE + tE + (tE + tE)))
      have hLHS :
          (tE2 + tE2 + -tE) + (tE2 + tE2 + -tE) + (-tE + -tE + tS2)
          + ((tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) + (tE + tE + (tE + tE)))
          = tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) := by
        calc (tE2 + tE2 + -tE) + (tE2 + tE2 + -tE) + (-tE + -tE + tS2)
             + ((tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) + (tE + tE + (tE + tE)))
            = (tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)))
              + (-tE + -tE + (-tE + -tE)) + (tE + tE + (tE + tE)) := by ac_rfl
          _ = tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) :=
              int_cancel4 _ tE
      have hRHS :
          tS2 + (-tP + -tP + (-tP + -tP)) + (-tQ + -tQ + (-tQ + -tQ))
            + (tQ + tQ + (tQ + tQ) + (tE2 + tE2 + (tE2 + tE2))
               + (tP + tP + (tP + tP)) + (-tE + -tE + (-tE + -tE)))
            + ((tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) + (tE + tE + (tE + tE)))
          = tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) := by
        calc tS2 + (-tP + -tP + (-tP + -tP)) + (-tQ + -tQ + (-tQ + -tQ))
               + (tQ + tQ + (tQ + tQ) + (tE2 + tE2 + (tE2 + tE2))
                  + (tP + tP + (tP + tP)) + (-tE + -tE + (-tE + -tE)))
               + ((tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) + (tE + tE + (tE + tE)))
            = ((tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)))
                 + (-tP + -tP + (-tP + -tP)) + (tP + tP + (tP + tP)))
              + (-tQ + -tQ + (-tQ + -tQ)) + (tQ + tQ + (tQ + tQ))
              + (-tE + -tE + (-tE + -tE)) + (tE + tE + (tE + tE)) := by ac_rfl
          _ = (tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)))
              + (-tQ + -tQ + (-tQ + -tQ)) + (tQ + tQ + (tQ + tQ))
              + (-tE + -tE + (-tE + -tE)) + (tE + tE + (tE + tE)) := by rw [int_cancel4 _ tP]
          _ = (tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)))
              + (-tE + -tE + (-tE + -tE)) + (tE + tE + (tE + tE)) := by rw [int_cancel4 _ tQ]
          _ = tE2 + tE2 + (tE2 + tE2) + tS2 + (tQ + tQ + (tQ + tQ)) + (tP + tP + (tP + tP)) := by
              rw [int_cancel4 _ tE]
      rw [hLHS, hRHS]
    rw [hadd0, h2sub, Int.add_zero]
  have hlhs : 0 ≤ D * ((2 * B * e_n - B * s) * (2 * B * e_n - B * s)) :=
    Int.mul_nonneg (Int.le_of_lt hD) (int_sq_nonneg _)
  have hs2 : 0 < s * s := Int.mul_pos hs hs
  have hrhs : s * s * (B * B * D - 4 * PL * PL * D - 4 * B * Q_num) < 0 :=
    Int.mul_neg_of_pos_of_neg hs2 hdisc
  rw [hclean] at hlhs
  have _ := hB
  exact Int.lt_irrefl 0 (Int.lt_of_le_of_lt hlhs hrhs)

/-- Exact cleared-denominator affine interval enclosure (Krawczyk box Jacobian preservation):
    for any `x` with `|x - xc| <= r` (expressed with integer bounds `xc - r <= x <= xc + r`),
    and any integer slope `a` and shift `b`, `a * x + b` stays strictly positive whenever
    `a * xc + b > |a| * r`. -/
theorem affine_box_strict_pos
    (a b xc r x : Int)
    (hx_lo : xc - r ≤ x) (hx_hi : x ≤ xc + r)
    (hpos_pos : a * xc + b - a * r > 0)
    (hpos_neg : a * xc + b + a * r > 0) :
    0 < a * x + b := by
  cases Int.le_total 0 a with
  | inl ha =>
    have hmul : a * (xc - r) ≤ a * x := Int.mul_le_mul_of_nonneg_left hx_lo ha
    have hstep : a * (xc - r) + b ≤ a * x + b := Int.add_le_add_right hmul b
    have hexp : a * (xc - r) + b = a * xc + b - a * r := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      ac_rfl
    rw [hexp] at hstep
    exact Int.lt_of_lt_of_le hpos_pos hstep
  | inr hale =>
    have hna : 0 ≤ -a := by
      have h1 := Int.add_le_add_right hale (-a)
      rw [Int.zero_add, Int.add_right_neg] at h1
      exact h1
    have hmul : (-a) * x ≤ (-a) * (xc + r) := Int.mul_le_mul_of_nonneg_left hx_hi hna
    have hmul' : a * (xc + r) ≤ a * x := by
      rw [Int.neg_mul, Int.neg_mul] at hmul
      have h1 := Int.add_le_add_right hmul (a * x + a * (xc + r))
      have hl : -(a * x) + (a * x + a * (xc + r)) = a * (xc + r) := by
        calc -(a * x) + (a * x + a * (xc + r))
            = (-(a * x) + a * x) + a * (xc + r) := by ac_rfl
          _ = 0 + a * (xc + r) := by rw [Int.add_left_neg]
          _ = a * (xc + r) := by rw [Int.zero_add]
      have hr : -(a * (xc + r)) + (a * x + a * (xc + r)) = a * x := by
        calc -(a * (xc + r)) + (a * x + a * (xc + r))
            = a * x + (-(a * (xc + r)) + a * (xc + r)) := by ac_rfl
          _ = a * x + 0 := by rw [Int.add_left_neg]
          _ = a * x := by rw [Int.add_zero]
      rw [hl, hr] at h1
      exact h1
    have hstep : a * (xc + r) + b ≤ a * x + b := Int.add_le_add_right hmul' b
    have hexp : a * (xc + r) + b = a * xc + b + a * r := by
      rw [Int.mul_add]; ac_rfl
    rw [hexp] at hstep
    exact Int.lt_of_lt_of_le hpos_neg hstep

/-- Exact cleared-denominator evaluation of degree-2 orbital conjunction polynomial
    `q(t) = c0 + c1*t + c2*t^2` at rational time `t = p / d` (`d > 0`):
    `d^2 * q(p/d) = c0*d^2 + c1*p*d + c2*p^2`. -/
def orbQuadEvalCleared (c0 c1 c2 p d : Int) : Int :=
  c0 * d * d + c1 * p * d + c2 * p * p

/-- Orbital interior-window breach theorem:
    If `t* = p/d` satisfies `t0 * d < p < t1 * d` (`d > 0`) and `orbQuadEvalCleared c0 c1 c2 p d < 0`,
    while every integer sample `k` in `[t0, t1]` satisfies `c0 + c1*k + c2*k^2 > 0`,
    then the continuous window `(t0, t1)` suffers an exact collision-ellipsoid breach
    even though the entire discrete 1 Hz integer ephemeris grid reports SAFE. -/
theorem orbital_interior_breach_certified
    (c0 c1 c2 p d t0 t1 : Int)
    (hd : 0 < d)
    (hlo : t0 * d < p) (hhi : p < t1 * d)
    (hbreach : orbQuadEvalCleared c0 c1 c2 p d < 0)
    (hgrid : ∀ k : Int, t0 ≤ k → k ≤ t1 → 0 < orbQuadEvalCleared c0 c1 c2 k 1) :
    (t0 * d < p ∧ p < t1 * d ∧ 0 < d ∧ orbQuadEvalCleared c0 c1 c2 p d < 0) ∧
    (∀ k : Int, t0 ≤ k → k ≤ t1 → 0 < c0 + c1 * k + c2 * k * k) := by
  refine ⟨⟨hlo, hhi, hd, hbreach⟩, ?_⟩
  intro k hk0 hk1
  have hk := hgrid k hk0 hk1
  unfold orbQuadEvalCleared at hk
  simpa only [Int.mul_one] using hk

end Binary64CliffAtlas
