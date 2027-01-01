/-
FluidBlowupFidelityBridge.lean

Standalone Lean 4.37.1 formalization (`import Init` ONLY, zero Mathlib, zero `sorry`,
zero custom axioms) for (`tristanbuckmaster/fluid_lean` vs `tristanbuckmaster/navier-stokes`
):

  Part 1: Exact Rational Layer `Q` (pure `Init`, zero floats, zero custom axioms).
  Part 2: Euler / Boussinesq / Classical & Fractional Navier-Stokes Self-Similar
          Blow-Up Structural Comparison Theorem:
          - Inviscid 2-parameter scaling freedom vs viscous parabolic locking (`α = 1`)
            and fractional NS locking (`α = 2s - 1`, `s = 501/500 => α = 251/250`).
          - Continuous self-similar vs rotating discretely self-similar (DSS) dichotomy
            `W(s + P, y) = R (W s (R⁻¹ y))`, twist period-doubling (`m = 2`, Remark 7.3),
            and NRS/Tsai Liouville obstruction forcing strict `s`-dependence.
          - 3D vortex-stretching antisymmetric cancellation (`fluid_lean` #3) and
            forced multi-scale `Staircase` blow-up divergence (`fluid_lean`).
  Part 3: `small_third` (`ε ≤ 1`) Guard Theorem:
          - Exact algebraic identity `LHS_quad - LHS_lin = 8 * P_half * c_act * ε * (ε - 1)`.
          - Guard sufficiency (`0 ≤ ε ≤ 1` => linear `(7.27)` implies `small_third`).
          - Sharp counterexample at `ε = 2 > 1` satisfying `(7.25)`, `(7.26)`, linear `(7.27)`,
            `(7.28)` with physical Xie/Agmon bound while strictly violating `small_third`.
          - Automatic Appendix B closure (`w_* = 39/50`, `c_L > 98.3` => `M < 0.017`,
            `ε < 0.0075 < 1`) and shipped H200 `FIXED_INSTANCE` (`ε = 59/250000 < 1`).
  Part 4: Pin-Value Reparametrization (`target`/`targetGap` <-> `l_bar`) Exact Equivalence
          Theorem, Appendix B `target_eq <-> targetGap = 0`, and
          continuity transfer (`InstAssembly.lean:127-133`).
  Part 5: Vanishing-Harmonic `modelLabels` Filter Losslessness Theorem.
  Part 6: Master Combined Fidelity Bridge Theorem + axiom audit.
-/
import Init

namespace FluidFidelityBridge

/-! ## Part 1: Self-Contained Exact Rational Arithmetic (`Q`) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩

def mkPos (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def zero : Q := ofInt 0
def one  : Q := ofInt 1
def two  : Q := ofInt 2

def denInt (q : Q) : Int := (q.den : Int)

theorem denInt_pos (q : Q) : 0 < q.denInt := by
  unfold denInt
  have h := q.den_pos
  omega

theorem denInt_nonneg (q : Q) : 0 ≤ q.denInt := Int.le_of_lt (denInt_pos q)

def eqv (a b : Q) : Prop := a.num * b.denInt = b.num * a.denInt

def le (a b : Q) : Prop := a.num * b.denInt ≤ b.num * a.denInt

def lt (a b : Q) : Prop := a.num * b.denInt < b.num * a.denInt

infix:50 " ≈q " => eqv
infix:50 " ≤q " => le
infix:50 " <q " => lt

instance instDecidableEqv (a b : Q) : Decidable (a ≈q b) :=
  inferInstanceAs (Decidable (a.num * b.denInt = b.num * a.denInt))

instance instDecidableLe (a b : Q) : Decidable (a ≤q b) :=
  inferInstanceAs (Decidable (a.num * b.denInt ≤ b.num * a.denInt))

instance instDecidableLt (a b : Q) : Decidable (a <q b) :=
  inferInstanceAs (Decidable (a.num * b.denInt < b.num * a.denInt))

def add (a b : Q) : Q :=
  ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sq (a : Q) : Q := mul a a

infixl:65 " +q " => add
infixl:65 " -q " => sub
infixl:70 " *q " => mul

theorem eqv_refl (a : Q) : a ≈q a := rfl

theorem eqv_symm {a b : Q} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈q b) (hbc : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : b.denInt ≠ 0 := Int.ne_of_gt (denInt_pos b)
  have h1 : (a.num * c.denInt) * b.denInt = (c.num * a.denInt) * b.denInt := by
    calc (a.num * c.denInt) * b.denInt
        = (a.num * b.denInt) * c.denInt := Int.mul_right_comm _ _ _
      _ = (b.num * a.denInt) * c.denInt := by rw [hab]
      _ = (b.num * c.denInt) * a.denInt := Int.mul_right_comm _ _ _
      _ = (c.num * b.denInt) * a.denInt := by rw [hbc]
      _ = (c.num * a.denInt) * b.denInt := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h

theorem le_of_eqv {a b : Q} (h : a ≈q b) : a ≤q b := Int.le_of_eq h

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have hb : 0 < b.denInt := denInt_pos b
  have ha : 0 ≤ a.denInt := denInt_nonneg a
  have hc : 0 ≤ c.denInt := denInt_nonneg c
  have h1 : (a.num * b.denInt) * c.denInt ≤ (b.num * a.denInt) * c.denInt :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : (b.num * c.denInt) * a.denInt ≤ (c.num * b.denInt) * a.denInt :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have h3 : (a.num * c.denInt) * b.denInt ≤ (c.num * a.denInt) * b.denInt := by
    calc (a.num * c.denInt) * b.denInt
        = (a.num * b.denInt) * c.denInt := Int.mul_right_comm _ _ _
      _ ≤ (b.num * a.denInt) * c.denInt := h1
      _ = (b.num * c.denInt) * a.denInt := Int.mul_right_comm _ _ _
      _ ≤ (c.num * b.denInt) * a.denInt := h2
      _ = (c.num * a.denInt) * b.denInt := Int.mul_right_comm _ _ _
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold le lt at *
  have hb : 0 < b.denInt := denInt_pos b
  have ha : 0 < a.denInt := denInt_pos a
  have hc : 0 < c.denInt := denInt_pos c
  have h1 : (a.num * b.denInt) * c.denInt ≤ (b.num * a.denInt) * c.denInt :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : (b.num * c.denInt) * a.denInt < (c.num * b.denInt) * a.denInt :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have h3 : (a.num * c.denInt) * b.denInt < (c.num * a.denInt) * b.denInt := by
    calc (a.num * c.denInt) * b.denInt
        = (a.num * b.denInt) * c.denInt := Int.mul_right_comm _ _ _
      _ ≤ (b.num * a.denInt) * c.denInt := h1
      _ = (b.num * c.denInt) * a.denInt := Int.mul_right_comm _ _ _
      _ < (c.num * b.denInt) * a.denInt := h2
      _ = (c.num * a.denInt) * b.denInt := Int.mul_right_comm _ _ _
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold le lt at *
  have hb : 0 < b.denInt := denInt_pos b
  have ha : 0 < a.denInt := denInt_pos a
  have hc : 0 < c.denInt := denInt_pos c
  have h1 : (a.num * b.denInt) * c.denInt < (b.num * a.denInt) * c.denInt :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : (b.num * c.denInt) * a.denInt ≤ (c.num * b.denInt) * a.denInt :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : (a.num * c.denInt) * b.denInt < (c.num * a.denInt) * b.denInt := by
    calc (a.num * c.denInt) * b.denInt
        = (a.num * b.denInt) * c.denInt := Int.mul_right_comm _ _ _
      _ < (b.num * a.denInt) * c.denInt := h1
      _ = (b.num * c.denInt) * a.denInt := Int.mul_right_comm _ _ _
      _ ≤ (c.num * b.denInt) * a.denInt := h2
      _ = (c.num * a.denInt) * b.denInt := Int.mul_right_comm _ _ _
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem nonneg_iff (a : Q) : zero ≤q a ↔ 0 ≤ a.num := by
  simp [le, zero, ofInt, denInt]

theorem pos_iff (a : Q) : zero <q a ↔ 0 < a.num := by
  simp [lt, zero, ofInt, denInt]

theorem le_of_sub_nonpos {a b : Q} (h : (a -q b) ≤q zero) : a ≤q b := by
  simp only [le, sub, add, neg, zero, ofInt, denInt, Int.zero_mul, Int.neg_mul] at h ⊢
  omega

theorem lt_of_sub_pos {a b : Q} (h : zero <q (a -q b)) : b <q a := by
  simp only [lt, sub, add, neg, zero, ofInt, denInt, Int.zero_mul, Int.neg_mul] at h ⊢
  omega

theorem mul_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q (a *q b) := by
  rw [nonneg_iff] at *
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q (a *q b) := by
  rw [pos_iff] at *
  exact Int.mul_pos ha hb

theorem sub_nonpos_of_le {a b : Q} (h : a ≤q b) : (a -q b) ≤q zero := by
  simp only [le, sub, add, neg, zero, ofInt, denInt, Int.zero_mul, Int.neg_mul] at h ⊢
  omega

theorem sub_pos_of_lt {a b : Q} (h : b <q a) : zero <q (a -q b) := by
  simp only [lt, sub, add, neg, zero, ofInt, denInt, Int.zero_mul, Int.neg_mul] at h ⊢
  omega

theorem mul_nonpos_of_nonneg_of_nonpos {a b : Q} (ha : zero ≤q a) (hb : b ≤q zero) :
    (a *q b) ≤q zero := by
  simp only [le, mul, zero, ofInt, denInt, Int.natCast_one, Int.mul_one, Int.zero_mul] at ha hb ⊢
  have h1 : 0 ≤ a.num * (-b.num) := Int.mul_nonneg ha (by omega)
  rw [Int.mul_neg] at h1
  omega

theorem le_of_eqv_of_le {a b c : Q} (hab : a ≈q b) (hbc : b ≤q c) : a ≤q c :=
  le_trans (le_of_eqv hab) hbc

theorem lt_of_lt_of_eqv {a b c : Q} (hab : a <q b) (hbc : b ≈q c) : a <q c :=
  lt_of_lt_of_le hab (le_of_eqv hbc)

end Q

/-! ## Part 2: Euler / Boussinesq / Navier-Stokes Self-Similar Blow-Up Structural Comparison -/

section ScalingAndDSS

open Q

/-- Scaling exponents under `(x, t, u, p) ↦ (λ x, λ^{1+α} t, λ^α u, λ^β p)`.
    In `∂_t u + (u·∇)u + ∇p = ν (-Δ)^s u`:
    - `∂_t u` scales by `λ^{2α + 1}`
    - `(u·∇)u` scales by `λ^{2α + 1}`
    - `∇p` scales by `λ^{β + 1}`
    - `ν (-Δ)^s u` scales by `λ^{α + 2s}` (with `s = 1` for classical NS). -/
def timeDerivExp (α : Q) : Q := (Q.two *q α) +q Q.one
def advectExp (α : Q) : Q := (Q.two *q α) +q Q.one
def pressureGradExp (β : Q) : Q := β +q Q.one
def viscousExp (α s : Q) : Q := α +q (Q.two *q s)

/-- Inviscid Euler inertial-pressure scaling balance (`ν = 0`). -/
def InviscidBalanced (α β : Q) : Prop :=
  (advectExp α ≈q timeDerivExp α) ∧ (pressureGradExp β ≈q timeDerivExp α)

/-- Inviscid 2D Boussinesq buoyancy balance (`∂_t u + (u·∇)u + ∇p = κ θ e_2`, `ν = 0`). -/
def BoussinesqBalanced (α β γ : Q) : Prop :=
  InviscidBalanced α β ∧ (γ ≈q timeDerivExp α)

/-- Viscous Navier-Stokes scaling balance with dissipation `(-Δ)^s` (`ν > 0`). -/
def ViscousBalanced (α β s : Q) : Prop :=
  InviscidBalanced α β ∧ (viscousExp α s ≈q timeDerivExp α)

/-- Inviscid Euler admits a continuous 1-parameter family of scaling exponents `α`. -/
theorem inviscid_euler_arbitrary_scaling (α : Q) :
    InviscidBalanced α (Q.two *q α) := by
  refine ⟨Q.eqv_refl _, ?_⟩
  simp [pressureGradExp, timeDerivExp, Q.eqv, Q.add, Q.mul, Q.two, Q.one, Q.ofInt, Q.denInt]

/-- Inviscid 2D Boussinesq likewise admits every scaling exponent `α` with `θ`-exponent `2α + 1`. -/
theorem inviscid_boussinesq_arbitrary_scaling (α : Q) :
    BoussinesqBalanced α (Q.two *q α) ((Q.two *q α) +q Q.one) :=
  ⟨inviscid_euler_arbitrary_scaling α, Q.eqv_refl _⟩

/-- Viscous fractional Navier-Stokes (`ν (-Δ)^s u`) uniquely locks `α = 2s - 1` and `β = 4s - 2`. -/
theorem fractional_ns_locks_exponent (α β s : Q) (h : ViscousBalanced α β s) :
    (α ≈q ((Q.two *q s) -q Q.one)) ∧ (β ≈q ((Q.ofInt 4 *q s) -q Q.two)) := by
  obtain ⟨⟨_, hp⟩, hv⟩ := h
  simp only [viscousExp, timeDerivExp, pressureGradExp, Q.eqv, Q.add, Q.sub, Q.neg, Q.mul,
             Q.two, Q.one, Q.ofInt, Q.denInt, Int.natCast_mul, Int.natCast_one,
             Int.mul_one, Int.one_mul, Int.neg_mul] at hp hv ⊢
  have hdα_pos : 0 < (α.den : Int) := by have := α.den_pos; omega
  have hdα : (α.den : Int) ≠ 0 := Int.ne_of_gt hdα_pos
  have hα : α.num * (s.den : Int) = (2 * s.num + -(s.den : Int)) * (α.den : Int) := by
    have hv' : α.num * (s.den : Int) * (α.den : Int) + 2 * s.num * (α.den : Int) * (α.den : Int) =
        2 * α.num * (s.den : Int) * (α.den : Int) + (s.den : Int) * (α.den : Int) * (α.den : Int) := by
      calc α.num * (s.den : Int) * (α.den : Int) + 2 * s.num * (α.den : Int) * (α.den : Int)
          = (α.num * (s.den : Int) + 2 * s.num * (α.den : Int)) * (α.den : Int) := (Int.add_mul _ _ _).symm
        _ = (2 * α.num + (α.den : Int)) * ((α.den : Int) * (s.den : Int)) := hv
        _ = 2 * α.num * (s.den : Int) * (α.den : Int) + (s.den : Int) * (α.den : Int) * (α.den : Int) := by
              rw [Int.add_mul]; simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hmul : (α.num * (s.den : Int)) * (α.den : Int) =
        ((2 * s.num + -(s.den : Int)) * (α.den : Int)) * (α.den : Int) := by
      have hsub : α.num * (s.den : Int) * (α.den : Int) =
          2 * s.num * (α.den : Int) * (α.den : Int) - (s.den : Int) * (α.den : Int) * (α.den : Int) := by
        have h2 : 2 * α.num * (s.den : Int) * (α.den : Int) =
            α.num * (s.den : Int) * (α.den : Int) + α.num * (s.den : Int) * (α.den : Int) := by
          have : (2 : Int) * α.num = α.num + α.num := by omega
          rw [this, Int.add_mul, Int.add_mul]
        omega
      rw [hsub]
      rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
      rw [Int.sub_eq_add_neg]
    exact Int.eq_of_mul_eq_mul_right hdα hmul
  have hβ_eq : β.num * (α.den : Int) = 2 * α.num * (β.den : Int) := by
    rw [Int.add_mul, Int.add_mul] at hp
    have hc : (β.den : Int) * (α.den : Int) = (α.den : Int) * (β.den : Int) := Int.mul_comm _ _
    omega
  constructor
  · exact hα
  · have hmul : (β.num * (s.den : Int)) * (α.den : Int) =
        ((4 * s.num + -(2 * (s.den : Int))) * (β.den : Int)) * (α.den : Int) := by
      calc (β.num * (s.den : Int)) * (α.den : Int)
          = (β.num * (α.den : Int)) * (s.den : Int) := Int.mul_right_comm _ _ _
        _ = (2 * α.num * (β.den : Int)) * (s.den : Int) := by rw [hβ_eq]
        _ = 2 * (α.num * (s.den : Int)) * (β.den : Int) := by
              simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 2 * ((2 * s.num + -(s.den : Int)) * (α.den : Int)) * (β.den : Int) := by rw [hα]
        _ = ((4 * s.num + -(2 * (s.den : Int))) * (β.den : Int)) * (α.den : Int) := by
              have h2e : 2 * (2 * s.num + -(s.den : Int)) = 4 * s.num + -(2 * (s.den : Int)) := by omega
              calc 2 * ((2 * s.num + -(s.den : Int)) * (α.den : Int)) * (β.den : Int)
                  = (2 * (2 * s.num + -(s.den : Int))) * (β.den : Int) * (α.den : Int) := by
                      simp [Int.mul_left_comm, Int.mul_comm]
                _ = ((4 * s.num + -(2 * (s.den : Int))) * (β.den : Int)) * (α.den : Int) := by rw [h2e]
    exact Int.eq_of_mul_eq_mul_right hdα hmul

/-- Classical 3D Navier-Stokes (`s = 1`, `ν > 0`) uniquely locks parabolic scaling `α = 1`, `β = 2`. -/
theorem classical_ns_locks_parabolic_scaling (α β : Q) (h : ViscousBalanced α β Q.one) :
    (α ≈q Q.one) ∧ (β ≈q Q.two) := by
  have ⟨hα, hβ⟩ := fractional_ns_locks_exponent α β Q.one h
  constructor
  · exact Q.eqv_trans hα (by decide : ((Q.two *q Q.one) -q Q.one) ≈q Q.one)
  · exact Q.eqv_trans hβ (by decide : ((Q.ofInt 4 *q Q.one) -q Q.two) ≈q Q.two)

/-- Fractional NS exponent `s = 501/500` (from `FractionalCellSystemChallenge.lean`) locks `α = 251/250`, `β = 251/125`. -/
theorem fractional_ns_501_500_locks_251_250 (α β : Q)
    (h : ViscousBalanced α β (Q.mkPos 501 500)) :
    (α ≈q Q.mkPos 251 250) ∧ (β ≈q Q.mkPos 251 125) := by
  have ⟨hα, hβ⟩ := fractional_ns_locks_exponent α β (Q.mkPos 501 500) h
  constructor
  · exact Q.eqv_trans hα (by decide : ((Q.two *q Q.mkPos 501 500) -q Q.one) ≈q Q.mkPos 251 250)
  · exact Q.eqv_trans hβ (by decide : ((Q.ofInt 4 *q Q.mkPos 501 500) -q Q.two) ≈q Q.mkPos 251 125)

/-- Abstract linear isometry on spatial state `V` with explicit inverse. -/
structure LinearIsometry (V : Type) where
  apply : V → V
  inv   : V → V
  left_inv  : ∀ x, inv (apply x) = x
  right_inv : ∀ x, apply (inv x) = x

namespace LinearIsometry

def id (V : Type) : LinearIsometry V :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

def iter {V : Type} (R : LinearIsometry V) : Nat → V → V
  | 0, x => x
  | n + 1, x => R.apply (R.iter n x)

def iterInv {V : Type} (R : LinearIsometry V) : Nat → V → V
  | 0, x => x
  | n + 1, x => R.iterInv n (R.inv x)

end LinearIsometry

/-- Rotating discretely self-similar profile: `W(s + P, y) = R W(s, R⁻¹ y)`. -/
def IsRotatingDSS {V : Type} (W : Int → V → V) (P : Int) (R : LinearIsometry V) : Prop :=
  0 < P ∧ ∀ s y, W (s + P) y = R.apply (W s (R.inv y))

/-- Continuous (steady) self-similar profile (`∂_s W = 0`): independent of self-similar time `s`. -/
def IsSteadySS {V : Type} (W : Int → V → V) : Prop :=
  ∀ s₁ s₂ y, W s₁ y = W s₂ y

/-- Iteration law for rotating-DSS profiles over `n` periods. -/
theorem rotating_dss_iterate {V : Type} (W : Int → V → V) (P : Int) (R : LinearIsometry V)
    (h : IsRotatingDSS W P R) :
    ∀ n : Nat, ∀ s y, W (s + (n : Int) * P) y = R.iter n (W s (R.iterInv n y)) := by
  intro n
  induction n with
  | zero =>
    intro s y
    simp [LinearIsometry.iter, LinearIsometry.iterInv]
  | succ k ih =>
    intro s y
    have hstep : s + ((k + 1 : Nat) : Int) * P = (s + (k : Int) * P) + P := by
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
      rw [this, Int.add_mul, Int.one_mul, Int.add_assoc]
    rw [hstep, h.2 (s + (k : Int) * P) y, ih s (R.inv y)]
    rfl

/-- Exact algebraic formalization of `navier-stokes` Remark 7.3 / `twist_mem` (`m = 2`,
    `R = R_{π/19}`, `R² = R_{2π/19} ∈ Γ`): if `W` is `(P, R)`-rotating-DSS and spatially
    invariant under `R²`, then `W` is pure `(2P, I)`-DSS. -/
theorem rotating_dss_twist_period_doubling {V : Type} (W : Int → V → V) (P : Int)
    (R : LinearIsometry V) (h : IsRotatingDSS W P R)
    (hsym : ∀ s y, R.apply (R.apply (W s (R.inv (R.inv y)))) = W s y) :
    IsRotatingDSS W (2 * P) (LinearIsometry.id V) := by
  have hP := h.1
  refine ⟨by omega, ?_⟩
  intro s y
  have h2 := rotating_dss_iterate W P R h 2 s y
  simpa [LinearIsometry.iter, LinearIsometry.iterInv, LinearIsometry.id] using h2.trans (hsym s y)

/-- Every steady self-similar profile is `(P, I)`-DSS for every period `P > 0`. -/
theorem steady_ss_implies_all_period_dss {V : Type} (W : Int → V → V) (h : IsSteadySS W)
    (P : Int) (hP : 0 < P) :
    IsRotatingDSS W P (LinearIsometry.id V) :=
  ⟨hP, fun s y => h (s + P) s y⟩

/-- NRS (1996) / Tsai (1998) structural dichotomy: under any Liouville obstruction excluding
    nonzero steady profiles, every nonzero `(P, R)`-rotating-DSS profile must have strictly
    non-constant self-similar time dependence. -/
theorem nrs_tsai_obstruction_forces_nonsteady_dss {V : Type} (zero : V)
    (W : Int → V → V) (P : Int) (R : LinearIsometry V)
    (_hdss : IsRotatingDSS W P R)
    (hnz : ∃ s y, W s y ≠ zero)
    (hNRS : IsSteadySS W → ∀ s y, W s y = zero) :
    ¬ IsSteadySS W := by
  intro hsteady
  obtain ⟨s, y, hne⟩ := hnz
  exact hne (hNRS hsteady s y)

/-- 3D bilinear/quadratic form `ωᵀ M ω` for integer 3×3 tensors (`fluid_lean` #3). -/
def quadForm3 (M : Fin 3 → Fin 3 → Int) (ω : Fin 3 → Int) : Int :=
  (ω 0 * M 0 0 * ω 0 + ω 0 * M 0 1 * ω 1 + ω 0 * M 0 2 * ω 2) +
  (ω 1 * M 1 0 * ω 0 + ω 1 * M 1 1 * ω 1 + ω 1 * M 1 2 * ω 2) +
  (ω 2 * M 2 0 * ω 0 + ω 2 * M 2 1 * ω 1 + ω 2 * M 2 2 * ω 2)

def sym2 (J : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int := J i j + J j i
def antisym2 (J : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int := J i j - J j i

/-- Exact antisymmetric cancellation in 3D vortex stretching: `ωᵀ (J - Jᵀ) ω = 0`. -/
theorem vortex_stretching_antisym_vanishes (J : Fin 3 → Fin 3 → Int) (ω : Fin 3 → Int) :
    quadForm3 (antisym2 J) ω = 0 := by
  unfold quadForm3 antisym2
  have h00 : ω 0 * (J 0 0 - J 0 0) * ω 0 = 0 := by simp
  have h11 : ω 1 * (J 1 1 - J 1 1) * ω 1 = 0 := by simp
  have h22 : ω 2 * (J 2 2 - J 2 2) * ω 2 = 0 := by simp
  have h01 : ω 0 * (J 0 1 - J 1 0) * ω 1 + ω 1 * (J 1 0 - J 0 1) * ω 0 = 0 := by
    have a : ω 0 * (J 0 1 - J 1 0) * ω 1 = (J 0 1 - J 1 0) * (ω 0 * ω 1) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have b : ω 1 * (J 1 0 - J 0 1) * ω 0 = -(J 0 1 - J 1 0) * (ω 0 * ω 1) := by
      have hn : J 1 0 - J 0 1 = -(J 0 1 - J 1 0) := by omega
      rw [hn]; simp [Int.mul_assoc, Int.mul_comm]
    rw [a, b, Int.neg_mul]; omega
  have h02 : ω 0 * (J 0 2 - J 2 0) * ω 2 + ω 2 * (J 2 0 - J 0 2) * ω 0 = 0 := by
    have a : ω 0 * (J 0 2 - J 2 0) * ω 2 = (J 0 2 - J 2 0) * (ω 0 * ω 2) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have b : ω 2 * (J 2 0 - J 0 2) * ω 0 = -(J 0 2 - J 2 0) * (ω 0 * ω 2) := by
      have hn : J 2 0 - J 0 2 = -(J 0 2 - J 2 0) := by omega
      rw [hn]; simp [Int.mul_assoc, Int.mul_comm]
    rw [a, b, Int.neg_mul]; omega
  have h12 : ω 1 * (J 1 2 - J 2 1) * ω 2 + ω 2 * (J 2 1 - J 1 2) * ω 1 = 0 := by
    have a : ω 1 * (J 1 2 - J 2 1) * ω 2 = (J 1 2 - J 2 1) * (ω 1 * ω 2) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have b : ω 2 * (J 2 1 - J 1 2) * ω 1 = -(J 1 2 - J 2 1) * (ω 1 * ω 2) := by
      have hn : J 2 1 - J 1 2 = -(J 1 2 - J 2 1) := by omega
      rw [hn]; simp [Int.mul_assoc, Int.mul_comm]
    rw [a, b, Int.neg_mul]; omega
  omega

/-- Exact symmetric-strain identity: `2 (ωᵀ (∇u) ω) = ωᵀ (∇u + (∇u)ᵀ) ω`. -/
theorem vortex_stretching_eq_strain (J : Fin 3 → Fin 3 → Int) (ω : Fin 3 → Int) :
    2 * quadForm3 J ω = quadForm3 (sym2 J) ω := by
  have hanti := vortex_stretching_antisym_vanishes J ω
  have hsplit : ∀ i j : Fin 3,
      2 * (ω i * J i j * ω j) = ω i * sym2 J i j * ω j + ω i * antisym2 J i j * ω j := by
    intro i j
    unfold sym2 antisym2
    calc 2 * (ω i * J i j * ω j)
        = ω i * (2 * J i j) * ω j := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ω i * ((J i j + J j i) + (J i j - J j i)) * ω j := by
            have : 2 * J i j = (J i j + J j i) + (J i j - J j i) := by omega
            rw [this]
      _ = ω i * (J i j + J j i) * ω j + ω i * (J i j - J j i) * ω j := by
            rw [Int.mul_add, Int.add_mul]
  unfold quadForm3 at *
  have s00 := hsplit 0 0; have s01 := hsplit 0 1; have s02 := hsplit 0 2
  have s10 := hsplit 1 0; have s11 := hsplit 1 1; have s12 := hsplit 1 2
  have s20 := hsplit 2 0; have s21 := hsplit 2 1; have s22 := hsplit 2 2
  omega

/-- Discrete multi-scale `Staircase` blow-up model (`fluid_lean` cascade amplitude growth). -/
structure DiscreteStaircase where
  A : Nat → Nat
  A0_pos : 0 < A 0
  step_double : ∀ n, 2 * A n ≤ A (n + 1)

theorem staircase_exp_lower (S : DiscreteStaircase) : ∀ n, 2 ^ n * S.A 0 ≤ S.A n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := S.step_double k
    have hpow : 2 ^ (k + 1) * S.A 0 = 2 * (2 ^ k * S.A 0) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    omega

theorem pow2_ge_self : ∀ n : Nat, n ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem staircase_unbounded (S : DiscreteStaircase) (M : Nat) : ∃ n, M ≤ S.A n := by
  refine ⟨M, ?_⟩
  have h1 := staircase_exp_lower S M
  have h2 := pow2_ge_self M
  have h3 : 2 ^ M ≤ 2 ^ M * S.A 0 := Nat.le_mul_of_pos_right (2 ^ M) S.A0_pos
  omega

end ScalingAndDSS

/-! ## Part 3: `small_third` (`ε ≤ 1`) Guard, Sharp `ε > 1` Counterexample, & Appendix B Closure -/

section SmallThirdGuard

open Q

/-- Parameters entering `small_first` `(7.25)`, `small_second` `(7.26)`, and `small_third` `(7.27)`.
    Here `invW = 1 / w_*`, `cAct = b_* / ω`, `invCL = 1 / c_L`, `pHalf = S_max / m`. -/
structure SmallThirdParams where
  invW  : Q
  pHalf : Q
  c3    : Q
  cAct  : Q
  dMax  : Q
  cAg   : Q
  cL    : Q
  invCL : Q
  M     : Q
  eps   : Q

/-- Paper `(7.25)` / Lean `small_first`: `2 * c_L * c_w * M < 1`. -/
def smallFirstHolds (p : SmallThirdParams) : Prop :=
  (Q.two *q p.cL *q p.cAg *q p.M) <q Q.one

/-- Paper `(7.26)` / Lean `small_second`:
    `4 * ε² * ((1/w + 2 * (S_max/m) * c_3) + 2 * (S_max/m) * (b_*/ω) + 2 * (S_max/m) / c_L) ≤ M²`. -/
def smallSecondLHS (p : SmallThirdParams) : Q :=
  (Q.ofInt 4 *q Q.sq p.eps) *q
    ((p.invW +q (Q.two *q p.pHalf *q p.c3))
      +q (Q.two *q p.pHalf *q p.cAct)
      +q (Q.two *q p.pHalf *q p.invCL))

def smallSecondHolds (p : SmallThirdParams) : Prop :=
  smallSecondLHS p ≤q Q.sq p.M

/-- Common non-actuator portion of `small_third`:
    `4 * (1/w + 2*(S_max/m)*c_3) * ε² + 4*(S_max/m)*ε*(δ_max + 2*c_w*ε*M)`. -/
def smallThirdBase (p : SmallThirdParams) : Q :=
  (Q.ofInt 4 *q (p.invW +q (Q.two *q p.pHalf *q p.c3)) *q Q.sq p.eps)
    +q (Q.ofInt 4 *q p.pHalf *q p.eps *q (p.dMax +q (Q.two *q p.cAg *q p.eps *q p.M)))

/-- Lean `small_third` & `04d6f97` paper `(7.27)` (quadratic actuator term `8*(S_max/m)*(b_*/ω)*ε²`). -/
def smallThirdQuadLHS (p : SmallThirdParams) : Q :=
  smallThirdBase p +q (Q.ofInt 8 *q p.pHalf *q p.cAct *q Q.sq p.eps)

/-- `ad53419` paper `(7.27)` reported in an upstream issue (linear actuator term `8*(S_max/m)*(b_*/ω)*ε`). -/
def smallThirdLinLHS (p : SmallThirdParams) : Q :=
  smallThirdBase p +q (Q.ofInt 8 *q p.pHalf *q p.cAct *q p.eps)

def smallThirdQuadHolds (p : SmallThirdParams) : Prop := smallThirdQuadLHS p ≤q Q.sq p.M
def smallThirdLinHolds  (p : SmallThirdParams) : Prop := smallThirdLinLHS p ≤q Q.sq p.M

instance (p : SmallThirdParams) : Decidable (smallFirstHolds p) :=
  inferInstanceAs (Decidable ((Q.two *q p.cL *q p.cAg *q p.M) <q Q.one))

instance (p : SmallThirdParams) : Decidable (smallSecondHolds p) :=
  inferInstanceAs (Decidable (smallSecondLHS p ≤q Q.sq p.M))

instance (p : SmallThirdParams) : Decidable (smallThirdQuadHolds p) :=
  inferInstanceAs (Decidable (smallThirdQuadLHS p ≤q Q.sq p.M))

instance (p : SmallThirdParams) : Decidable (smallThirdLinHolds p) :=
  inferInstanceAs (Decidable (smallThirdLinLHS p ≤q Q.sq p.M))

/-- Exact algebraic difference identity:
    `LHS_quad - LHS_lin = 8 * (S_max/m) * (b_*/ω) * ε * (ε - 1)`. -/
theorem small_third_exact_diff (p : SmallThirdParams) :
    (smallThirdQuadLHS p -q smallThirdLinLHS p) ≈q
      (Q.ofInt 8 *q p.pHalf *q p.cAct *q p.eps *q (p.eps -q Q.one)) := by
  simp only [smallThirdQuadLHS, smallThirdLinLHS, Q.eqv, Q.sub, Q.add, Q.neg, Q.sq, Q.mul,
             Q.one, Q.ofInt, Q.denInt, Int.natCast_mul, Int.natCast_one,
             Int.mul_one, Int.one_mul, Int.neg_mul]
  let B  : Int := (smallThirdBase p).num
  let dB : Int := ((smallThirdBase p).den : Int)
  let P  : Int := p.pHalf.num
  let dP : Int := (p.pHalf.den : Int)
  let C  : Int := p.cAct.num
  let dC : Int := (p.cAct.den : Int)
  let E  : Int := p.eps.num
  let dE : Int := (p.eps.den : Int)
  show ((B * (dP * dC * (dE * dE)) + 8 * P * C * (E * E) * dB) * (dB * (dP * dC * dE)) +
        -((B * (dP * dC * dE) + 8 * P * C * E * dB) * (dB * (dP * dC * (dE * dE))))) *
        (dP * dC * dE * dE) =
      8 * P * C * E * (E + -dE) * (dB * (dP * dC * (dE * dE)) * (dB * (dP * dC * dE)))
  have h1 : B * (dP * dC * (dE * dE)) * (dB * (dP * dC * dE))
      = B * (dP * dC * dE) * (dB * (dP * dC * (dE * dE))) := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : 8 * P * C * (E * E) * dB * (dB * (dP * dC * dE))
      + -(8 * P * C * E * dB * (dB * (dP * dC * (dE * dE))))
      = 8 * P * C * E * (E + -dE) * (dB * dB * dP * dC * dE) := by
    rw [Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hL : (B * (dP * dC * (dE * dE)) + 8 * P * C * (E * E) * dB) * (dB * (dP * dC * dE)) +
        -((B * (dP * dC * dE) + 8 * P * C * E * dB) * (dB * (dP * dC * (dE * dE))))
      = 8 * P * C * E * (E + -dE) * (dB * dB * dP * dC * dE) := by
    rw [Int.add_mul, Int.add_mul, Int.neg_add]
    omega
  rw [hL]
  simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- **Guard Sufficiency Theorem:** Whenever `0 ≤ S_max/m`, `0 ≤ b_*/ω`, `0 ≤ ε`, and **`ε ≤ 1`**,
    the linear `(7.27)` inequality implies Lean's quadratic `small_third` inequality. -/
theorem small_third_of_linear_with_guard (p : SmallThirdParams)
    (hp : Q.zero ≤q p.pHalf) (hc : Q.zero ≤q p.cAct)
    (he0 : Q.zero ≤q p.eps) (he1 : p.eps ≤q Q.one)
    (hlin : smallThirdLinHolds p) :
    smallThirdQuadHolds p := by
  have hdiff := small_third_exact_diff p
  have h8 : Q.zero ≤q Q.ofInt 8 := by decide
  have hcoef : Q.zero ≤q (Q.ofInt 8 *q p.pHalf *q p.cAct *q p.eps) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg h8 hp) hc) he0
  have hsub : (p.eps -q Q.one) ≤q Q.zero := Q.sub_nonpos_of_le he1
  have hrhs : (Q.ofInt 8 *q p.pHalf *q p.cAct *q p.eps *q (p.eps -q Q.one)) ≤q Q.zero :=
    Q.mul_nonpos_of_nonneg_of_nonpos hcoef hsub
  have hlhs : (smallThirdQuadLHS p -q smallThirdLinLHS p) ≤q Q.zero :=
    Q.le_of_eqv_of_le hdiff hrhs
  have hle : smallThirdQuadLHS p ≤q smallThirdLinLHS p := Q.le_of_sub_nonpos hlhs
  exact Q.le_trans hle hlin

/-- **Strict Reversal Above `ε = 1`:** When `S_max/m > 0`, `b_*/ω > 0`, and **`ε > 1`**,
    Lean's `small_third` LHS is *strictly larger* than the linear `(7.27)` LHS. -/
theorem small_third_strict_reversal_gt_one (p : SmallThirdParams)
    (hp : Q.zero <q p.pHalf) (hc : Q.zero <q p.cAct) (he1 : Q.one <q p.eps) :
    smallThirdLinLHS p <q smallThirdQuadLHS p := by
  have hdiff := small_third_exact_diff p
  have h8 : Q.zero <q Q.ofInt 8 := by decide
  have he0 : Q.zero <q p.eps := Q.lt_of_le_of_lt (by decide : Q.zero ≤q Q.one) he1
  have hcoef : Q.zero <q (Q.ofInt 8 *q p.pHalf *q p.cAct *q p.eps) :=
    Q.mul_pos (Q.mul_pos (Q.mul_pos h8 hp) hc) he0
  have hsub : Q.zero <q (p.eps -q Q.one) := Q.sub_pos_of_lt he1
  have hrhs : Q.zero <q (Q.ofInt 8 *q p.pHalf *q p.cAct *q p.eps *q (p.eps -q Q.one)) :=
    Q.mul_pos hcoef hsub
  have hlhs : Q.zero <q (smallThirdQuadLHS p -q smallThirdLinLHS p) :=
    Q.lt_of_lt_of_eqv hrhs (Q.eqv_symm hdiff)
  exact Q.lt_of_sub_pos hlhs

/-- **Sharp Counterexample Witness (`ε = 2 > 1`)** with physically valid Xie/Agmon upper bound
    `c_w = 29/1000 > (4π√10000)^{-1/2} ≈ 0.02821`: satisfies `(7.25)`, `(7.26)`, linear `(7.27)`,
    and `(7.28)`, while strictly violating quadratic `small_third` (`129.2816 > 100`). -/
def counterexampleParams : SmallThirdParams :=
  { invW  := Q.mkPos 1 10000
    pHalf := Q.one
    c3    := Q.zero
    cAct  := Q.two
    dMax  := Q.ofInt 7
    cAg   := Q.mkPos 29 1000
    cL    := Q.one
    invCL := Q.one
    M     := Q.ofInt 10
    eps   := Q.two }

theorem small_third_sharp_counterexample_gt_one :
    (Q.one <q counterexampleParams.eps) ∧
    smallFirstHolds counterexampleParams ∧
    smallSecondHolds counterexampleParams ∧
    smallThirdLinHolds counterexampleParams ∧
    (Q.ofInt 4 *q Q.sq counterexampleParams.eps *q counterexampleParams.invW <q Q.one) ∧
    (Q.sq counterexampleParams.M <q smallThirdQuadLHS counterexampleParams) ∧
    ¬ smallThirdQuadHolds counterexampleParams := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have hgt : Q.sq counterexampleParams.M <q smallThirdQuadLHS counterexampleParams := by decide
  unfold smallThirdQuadHolds at h
  unfold Q.le at h
  unfold Q.lt at hgt
  omega

/-- **Appendix B Automatic Satisfaction Theorem (Paper p. 71 & H200 Certificate):**
    Exact rational enclosures of Appendix B's fixed constants (`w_* = 39/50`, `c = 3/50`,
    `t = 1000`, `τ_max = 400*(1 + 2^{-18})`) and shipped H200 certificate `sizeBound = 59/250000`. -/
theorem appendix_b_constants_enclosure :
    (Q.mkPos 39 50 <q Q.sq (Q.mkPos 8832 10000)) ∧
    (Q.sq (Q.mkPos 3 10) *q Q.ofInt 4 *q Q.mkPos 355 113 *q Q.mkPos 8832 10000 <q Q.one) ∧
    (Q.sq (Q.mkPos 8164 100) <q (Q.mkPos 50 3 *q Q.ofInt 400 *q Q.mkPos 262145 262144)) ∧
    (Q.sq (Q.ofInt 129) <q (Q.ofInt 1000 *q Q.mkPos 50 3)) ∧
    (Q.mkPos 983 10 <q (Q.mkPos 50 3 +q Q.mkPos 8164 100)) ∧
    (Q.mkPos 59 250000 <q Q.mkPos 1 4000) ∧
    (Q.mkPos 59 250000 <q Q.one) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem appendix_b_automatic_epsilon_lt_one (cL cW M eps : Q)
    (hcL : Q.mkPos 983 10 ≤q cL)
    (hcW : Q.mkPos 3 10 ≤q cW)
    (hM0 : Q.zero <q M)
    (he0 : Q.zero ≤q eps)
    (h725 : (Q.two *q cL *q cW *q M) <q Q.one)
    (h727_lead : (Q.ofInt 4 *q Q.sq eps) ≤q (Q.mkPos 39 50 *q Q.sq M)) :
    (M <q Q.mkPos 1696 100000) ∧ (eps <q Q.mkPos 75 10000) ∧ (eps <q Q.one) := by
  have hM_bound : M <q Q.mkPos 1696 100000 := by
    simp only [Q.le, Q.lt, Q.mul, Q.two, Q.one, Q.zero, Q.mkPos, Q.ofInt, Q.denInt,
               Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.zero_mul] at hcL hcW hM0 h725 ⊢
    have hdL : 0 < (cL.den : Int) := by have := cL.den_pos; omega
    have hdW : 0 < (cW.den : Int) := by have := cW.den_pos; omega
    have h1 : 983 * (cL.den : Int) * (3 * (cW.den : Int)) ≤ (10 * cL.num) * (10 * cW.num) := by
      have a : 983 * (cL.den : Int) ≤ 10 * cL.num := by omega
      have b : 3 * (cW.den : Int) ≤ 10 * cW.num := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right a (by omega))
        (Int.mul_le_mul_of_nonneg_left b (by omega))
    have h2 : 2 * (983 * (cL.den : Int) * (3 * (cW.den : Int))) * M.num
        ≤ 2 * ((10 * cL.num) * (10 * cW.num)) * M.num :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h1 (by omega)) (by omega)
    have h3 : 2 * ((10 * cL.num) * (10 * cW.num)) * M.num
        < 100 * ((cL.den : Int) * (cW.den : Int) * (M.den : Int)) := by
      have h100 : 100 * (2 * cL.num * cW.num * M.num)
          < 100 * ((cL.den : Int) * (cW.den : Int) * (M.den : Int)) :=
        Int.mul_lt_mul_of_pos_left h725 (by omega)
      have heq : 2 * ((10 * cL.num) * (10 * cW.num)) * M.num = 100 * (2 * cL.num * cW.num * M.num) := by
        have h200 : 2 * ((10 * cL.num) * (10 * cW.num)) * M.num = 200 * (cL.num * cW.num * M.num) := by
          have : (2 : Int) * (10 * 10) = 200 := by decide
          calc 2 * ((10 * cL.num) * (10 * cW.num)) * M.num
              = (2 * (10 * 10)) * (cL.num * cW.num * M.num) := by
                  simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = 200 * (cL.num * cW.num * M.num) := by rw [this]
        have hr : 100 * (2 * cL.num * cW.num * M.num) = 200 * (cL.num * cW.num * M.num) := by
          have hgrp : 2 * cL.num * cW.num * M.num = 2 * (cL.num * cW.num * M.num) := by
            simp only [Int.mul_assoc]
          rw [hgrp]
          omega
        rw [h200, hr]
      omega
    have h4 : (5898 * M.num) * ((cL.den : Int) * (cW.den : Int))
        < (100 * (M.den : Int)) * ((cL.den : Int) * (cW.den : Int)) := by
      have hleft : 2 * (983 * (cL.den : Int) * (3 * (cW.den : Int))) * M.num
          = (5898 * M.num) * ((cL.den : Int) * (cW.den : Int)) := by
        have h5898 : (2 : Int) * (983 * 3) = 5898 := by decide
        calc 2 * (983 * (cL.den : Int) * (3 * (cW.den : Int))) * M.num
            = (2 * (983 * 3) * M.num) * ((cL.den : Int) * (cW.den : Int)) := by
                simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = (5898 * M.num) * ((cL.den : Int) * (cW.den : Int)) := by rw [h5898]
      have hright : 100 * ((cL.den : Int) * (cW.den : Int) * (M.den : Int))
          = (100 * (M.den : Int)) * ((cL.den : Int) * (cW.den : Int)) := by
        simp [Int.mul_assoc, Int.mul_comm]
      omega
    have h5 : 5898 * M.num < 100 * (M.den : Int) :=
      Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt (Int.mul_pos hdL hdW))
    omega
  have heps_bound : eps <q Q.mkPos 75 10000 := by
    have hMsq : Q.sq M <q Q.sq (Q.mkPos 1696 100000) := by
      simp only [Q.lt, Q.sq, Q.mul, Q.mkPos, Q.zero, Q.ofInt, Q.denInt,
                 Int.natCast_mul, Int.zero_mul] at hM0 hM_bound ⊢
      have h1 : (M.num * 100000) * (M.num * 100000) < (1696 * (M.den : Int)) * (1696 * (M.den : Int)) := by
        have a := Int.mul_lt_mul_of_pos_right hM_bound (by omega : 0 < M.num * 100000)
        have b := Int.mul_lt_mul_of_pos_left hM_bound (by have := M.den_pos; omega : 0 < 1696 * (M.den : Int))
        exact Int.lt_trans a b
      have hl : (M.num * 100000) * (M.num * 100000) = M.num * M.num * (100000 * 100000) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hr : (1696 * (M.den : Int)) * (1696 * (M.den : Int)) = 1696 * 1696 * ((M.den : Int) * (M.den : Int)) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hnum_check : (Q.mkPos 39 50 *q Q.sq (Q.mkPos 1696 100000)) <q (Q.ofInt 4 *q Q.sq (Q.mkPos 75 10000)) := by
      decide
    have hmul : (Q.mkPos 39 50 *q Q.sq M) <q (Q.mkPos 39 50 *q Q.sq (Q.mkPos 1696 100000)) := by
      simp only [Q.lt, Q.sq, Q.mul, Q.mkPos, Q.denInt, Int.natCast_mul] at hMsq ⊢
      have hpos : (0 : Int) < 39 * 50 := by decide
      have h := Int.mul_lt_mul_of_pos_left hMsq hpos
      have hl : 39 * 50 * (M.num * M.num * (100000 * 100000))
          = 39 * (M.num * M.num) * (50 * (100000 * 100000)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hr : 39 * 50 * (1696 * 1696 * ((M.den : Int) * (M.den : Int)))
          = 39 * (1696 * 1696) * (50 * ((M.den : Int) * (M.den : Int))) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hchain : (Q.ofInt 4 *q Q.sq eps) <q (Q.ofInt 4 *q Q.sq (Q.mkPos 75 10000)) :=
      Q.lt_of_le_of_lt h727_lead (Q.lt_of_le_of_lt (Q.le_of_lt hmul) hnum_check)
    simp only [Q.lt, Q.le, Q.sq, Q.mul, Q.mkPos, Q.zero, Q.ofInt, Q.denInt,
               Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.zero_mul] at hchain he0 ⊢
    if hlt : eps.num * 10000 < 75 * (eps.den : Int) then
      exact hlt
    else
      have hge : 75 * (eps.den : Int) ≤ eps.num * 10000 := by omega
      have hsq : (75 * (eps.den : Int)) * (75 * (eps.den : Int)) ≤ (eps.num * 10000) * (eps.num * 10000) := by
        have hde : 0 < (eps.den : Int) := by have := eps.den_pos; omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hge (by omega))
          (Int.mul_le_mul_of_nonneg_right hge (by omega))
      have hl : (75 * (eps.den : Int)) * (75 * (eps.den : Int)) = 75 * 75 * ((eps.den : Int) * (eps.den : Int)) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hr : (eps.num * 10000) * (eps.num * 10000) = eps.num * eps.num * (10000 * 10000) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
  have heps_lt1 : eps <q Q.one := Q.lt_of_le_of_lt (Q.le_of_lt heps_bound) (by decide)
  exact ⟨hM_bound, heps_bound, heps_lt1⟩

end SmallThirdGuard

/-! ## Part 4: Pin-Value Reparametrization (`target`/`targetGap` <-> `l_bar`) Exact Equivalence -/

section PinReparametrization

/-- Minimal additive abelian group abstraction for field space `V` and pin-value space `P` (`ℝ^k`). -/
structure AddAbGrp (G : Type) where
  zero : G
  add  : G → G → G
  neg  : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  add_zero  : ∀ a, add a zero = a
  add_neg   : ∀ a, add a (neg a) = zero

namespace AddAbGrp

def sub {G : Type} (g : AddAbGrp G) (a b : G) : G := g.add a (g.neg b)

theorem zero_add {G : Type} (g : AddAbGrp G) (a : G) : g.add g.zero a = a := by
  rw [g.add_comm, g.add_zero]

theorem neg_add {G : Type} (g : AddAbGrp G) (a : G) : g.add (g.neg a) a = g.zero := by
  rw [g.add_comm, g.add_neg]

theorem sub_self {G : Type} (g : AddAbGrp G) (a : G) : g.sub a a = g.zero := g.add_neg a

theorem add_sub_cancel {G : Type} (g : AddAbGrp G) (a b : G) : g.sub (g.add a b) b = a := by
  unfold sub
  rw [g.add_assoc, g.add_neg, g.add_zero]

theorem sub_add_cancel {G : Type} (g : AddAbGrp G) (a b : G) : g.add (g.sub a b) b = a := by
  unfold sub
  rw [g.add_assoc, g.neg_add, g.add_zero]

theorem add_eq_iff_eq_sub {G : Type} (g : AddAbGrp G) (a b c : G) :
    g.add a b = c ↔ b = g.sub c a := by
  constructor
  · intro h
    rw [← h, g.add_comm a b, g.add_sub_cancel]
  · intro h
    rw [h, g.add_comm, g.sub_add_cancel]

theorem sub_eq_zero_iff {G : Type} (g : AddAbGrp G) (a b : G) :
    g.sub a b = g.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => g.add x b) h
    rw [g.sub_add_cancel, g.zero_add] at h1
    exact h1
  · intro h
    rw [h, g.sub_self]

end AddAbGrp

/-- Linear pin functional `ℓ : V → P` (`ExtendedCertificateChallenge.lean` `pinValue`). -/
structure LinearPin {V P : Type} (gV : AddAbGrp V) (gP : AddAbGrp P) where
  eval : V → P
  map_add : ∀ x y, eval (gV.add x y) = gP.add (eval x) (eval y)

/-- Lean's `targetGap q := target q - ℓ(W^a_q)` (`ExtendedCertificateChallenge.lean:79-80`). -/
def targetGap {V P : Type} {gV : AddAbGrp V} {gP : AddAbGrp P}
    (ell : LinearPin gV gP) (target : P) (Wa : V) : P :=
  gP.sub target (ell.eval Wa)

/-- **Exact Constraint Equivalence:** Prescribing `ℓ(W^a + v) = target` for the full profile
    is logically equivalent to prescribing `ℓ(v) = targetGap(target, W^a)` for the perturbation. -/
theorem pin_constraint_equiv {V P : Type} {gV : AddAbGrp V} {gP : AddAbGrp P}
    (ell : LinearPin gV gP) (Wa v : V) (target : P) :
    ell.eval (gV.add Wa v) = target ↔ ell.eval v = targetGap ell target Wa := by
  rw [ell.map_add, targetGap]
  exact gP.add_eq_iff_eq_sub (ell.eval Wa) (ell.eval v) target

/-- **Exact Reparametrization Bijection (`target = l_bar + ℓ(W^a)` <-> `targetGap = l_bar`):**
    Under `target := l_bar + ℓ(W^a)`, Lean's `targetGap` recovers paper's `l_bar` identically,
    and inversely `target = targetGap + ℓ(W^a)`. -/
theorem pin_reparam_bijection {V P : Type} {gV : AddAbGrp V} {gP : AddAbGrp P}
    (ell : LinearPin gV gP) (Wa : V) (lBar target : P) :
    (targetGap ell (gP.add lBar (ell.eval Wa)) Wa = lBar) ∧
    (gP.add (targetGap ell target Wa) (ell.eval Wa) = target) ∧
    (targetGap ell target Wa = lBar ↔ target = gP.add lBar (ell.eval Wa)) := by
  refine ⟨gP.add_sub_cancel lBar (ell.eval Wa), gP.sub_add_cancel target (ell.eval Wa), ?_⟩
  constructor
  · intro h
    rw [← h]
    unfold targetGap
    exact (gP.sub_add_cancel target (ell.eval Wa)).symm
  · intro h
    rw [h, targetGap, gP.add_sub_cancel]

/-- **Appendix B Specialization (`CellLayerChallenge.lean:3854` `target_eq` <-> `l_bar = 0`):**
    `targetGap = 0` if and only if `target = ℓ(W^a)`, and then `ℓ(W^a + v) = target ↔ ℓ(v) = 0`. -/
theorem pin_reparam_appendix_b_zero_iff {V P : Type} {gV : AddAbGrp V} {gP : AddAbGrp P}
    (ell : LinearPin gV gP) (Wa v : V) (target : P) :
    (targetGap ell target Wa = gP.zero ↔ target = ell.eval Wa) ∧
    (target = ell.eval Wa → (ell.eval (gV.add Wa v) = target ↔ ell.eval v = gP.zero)) := by
  constructor
  · exact gP.sub_eq_zero_iff target (ell.eval Wa)
  · intro h
    rw [pin_constraint_equiv ell Wa v target]
    unfold targetGap
    rw [(gP.sub_eq_zero_iff target (ell.eval Wa)).mpr h]

/-- **Continuity Transfer (`InstAssembly.lean:127-133`):** For any continuity predicate `IsCont`
    closed under pointwise `+` and `-`, when `q ↦ ℓ(W^a_q)` is continuous, `target = l_bar + ℓ(W^a)`
    is continuous iff `l_bar` is continuous; and under `target_eq`, `target` is automatically continuous. -/
theorem pin_reparam_continuity_transfer {QSpace V P : Type} {gV : AddAbGrp V} {gP : AddAbGrp P}
    (ell : LinearPin gV gP)
    (IsCont : (QSpace → P) → Prop)
    (hadd : ∀ f g, IsCont f → IsCont g → IsCont (fun q => gP.add (f q) (g q)))
    (hsub : ∀ f g, IsCont f → IsCont g → IsCont (fun q => gP.sub (f q) (g q)))
    (Wa : QSpace → V) (lBar : QSpace → P)
    (hPinCont : IsCont (fun q => ell.eval (Wa q))) :
    (IsCont (fun q => gP.add (lBar q) (ell.eval (Wa q))) ↔ IsCont lBar) ∧
    (∀ target : QSpace → P, (∀ q, target q = ell.eval (Wa q)) → IsCont target) := by
  constructor
  · constructor
    · intro h
      have hs := hsub _ _ h hPinCont
      have heq : (fun q => gP.sub (gP.add (lBar q) (ell.eval (Wa q))) (ell.eval (Wa q))) = lBar :=
        funext fun q => gP.add_sub_cancel (lBar q) (ell.eval (Wa q))
      rwa [heq] at hs
    · intro h
      exact hadd _ _ h hPinCont
  · intro target hteq
    have heq : target = fun q => ell.eval (Wa q) := funext hteq
    rwa [heq]

end PinReparametrization

/-! ## Part 5: Vanishing-Harmonic `modelLabels` Filter Losslessness -/

section ModelLabelsLosslessness

def listSum {α : Type} (term : α → Int) : List α → Int
  | []      => 0
  | a :: as => term a + listSum term as

/-- **Nov 20 Patch 3 Losslessness Theorem:** Filtering a finite harmonic list `L` by `active`
    (`modelLabels` = harmonics whose model fields do not vanish identically on cell `K`) leaves
    the total coupling sum completely unchanged whenever inactive harmonics have zero coupling. -/
theorem modelLabels_filter_sum_eq {α : Type} (active : α → Bool) (term : α → Int)
    (hvanish : ∀ a, active a = false → term a = 0) :
    ∀ L : List α, listSum term (L.filter active) = listSum term L := by
  intro L
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases ha : active a
    · simp [List.filter, ha, listSum, hvanish a ha, ih]
    · simp [List.filter, ha, listSum, ih]

end ModelLabelsLosslessness

/-! ## Part 6: Master Combined Fidelity Bridge Theorem -/

/-- Master combined theorem bundling every structural comparison and live-gap closure. -/
theorem fluid_blowup_fidelity_bridge :
    (∀ α : Q, InviscidBalanced α (Q.two *q α)) ∧
    (∀ α β : Q, ViscousBalanced α β Q.one → (α ≈q Q.one) ∧ (β ≈q Q.two)) ∧
    (∀ α β : Q, ViscousBalanced α β (Q.mkPos 501 500) →
      (α ≈q Q.mkPos 251 250) ∧ (β ≈q Q.mkPos 251 125)) ∧
    (∀ J ω, 2 * quadForm3 J ω = quadForm3 (sym2 J) ω) ∧
    (∀ p : SmallThirdParams, Q.zero ≤q p.pHalf → Q.zero ≤q p.cAct →
      Q.zero ≤q p.eps → p.eps ≤q Q.one → smallThirdLinHolds p → smallThirdQuadHolds p) ∧
    (Q.one <q counterexampleParams.eps ∧
      smallFirstHolds counterexampleParams ∧
      smallSecondHolds counterexampleParams ∧
      smallThirdLinHolds counterexampleParams ∧
      ¬ smallThirdQuadHolds counterexampleParams) ∧
    (∀ cL cW M eps : Q, Q.mkPos 983 10 ≤q cL → Q.mkPos 3 10 ≤q cW →
      Q.zero <q M → Q.zero ≤q eps →
      (Q.two *q cL *q cW *q M) <q Q.one →
      (Q.ofInt 4 *q Q.sq eps) ≤q (Q.mkPos 39 50 *q Q.sq M) →
      (M <q Q.mkPos 1696 100000) ∧ (eps <q Q.mkPos 75 10000) ∧ (eps <q Q.one)) := by
  refine ⟨inviscid_euler_arbitrary_scaling,
          classical_ns_locks_parabolic_scaling,
          fractional_ns_501_500_locks_251_250,
          vortex_stretching_eq_strain,
          small_third_of_linear_with_guard,
          ?_,
          appendix_b_automatic_epsilon_lt_one⟩
  have hce := small_third_sharp_counterexample_gt_one
  exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2.1, hce.2.2.2.2.2.2⟩

end FluidFidelityBridge

#print axioms FluidFidelityBridge.fluid_blowup_fidelity_bridge
#print axioms FluidFidelityBridge.rotating_dss_twist_period_doubling
#print axioms FluidFidelityBridge.nrs_tsai_obstruction_forces_nonsteady_dss
#print axioms FluidFidelityBridge.pin_reparam_bijection
#print axioms FluidFidelityBridge.pin_reparam_continuity_transfer
#print axioms FluidFidelityBridge.modelLabels_filter_sum_eq
#print axioms FluidFidelityBridge.appendix_b_constants_enclosure
#print axioms FluidFidelityBridge.staircase_unbounded
