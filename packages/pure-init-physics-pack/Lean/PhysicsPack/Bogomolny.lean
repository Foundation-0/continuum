/-
SPDX-License-Identifier: Apache-2.0
PhysicsPack/Bogomolny.lean

Exact algebraic Bogomolny energy-splitting (`E = ||D_±||^2 ± Q >= |Q|`,
saturation iff self-dual / anti-self-dual) for:
  1. Arbitrary finite lattices (`Fin n`, zero vacuous hypotheses),
  2. Arbitrary finite 1D chains (`Fin (n + 1)`) with exact midpoint-superpotential
     topological boundary charge (`Q = φ_n^2 - φ_0^2`) and explicit non-vacuous
     BPS soliton family (`φ_k = 3^k φ_0`) saturating `E = |Q|` for every `n`,
  3. 2D Abelian-Higgs algebraic Bogomolny identity over any commutative ring
     equipped with commuting derivations `(dx, dy)` with ZERO decay
     assumptions and an explicit non-trivial bivariate `Poly2D` derivation witness
     with `dx ∘ dy = dy ∘ dx ≠ 0`, `B ≠ 0`, `covD ≠ 0`, and `curlCurrent ≠ 0`.

Pure-`Init` Lean 4.36.0 (`<= [propext, Quot.sound]`, zero Mathlib, zero
`Classical.choice`, zero `sorryAx`, zero `native_decide`).
-/

import PhysicsPack.RatQ

namespace PhysicsPack
namespace Bogomolny

/-- Chirality sign `s ∈ {+1, -1}` for self-dual (`pos`) vs anti-self-dual (`neg`) splitting. -/
inductive BSign where
  | pos : BSign
  | neg : BSign
deriving DecidableEq

def BSign.toRatQ : BSign → RatQ
  | .pos => 1
  | .neg => -1

theorem BSign.toRatQ_sq (s : BSign) : s.toRatQ * s.toRatQ = 1 := by
  cases s with
  | pos => exact RatQ.one_mul 1
  | neg => rw [BSign.toRatQ, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.one_mul]

-- Part 1: Arbitrary Finite-Lattice Algebraic Bogomolny Splitting

def energyDensity {n : Nat} (a b : Fin n → RatQ) (i : Fin n) : RatQ :=
  a i * a i + b i * b i

def totalEnergy {n : Nat} (a b : Fin n → RatQ) : RatQ :=
  RatQ.finSum (energyDensity a b)

def chargeDensity {n : Nat} (a b : Fin n → RatQ) (i : Fin n) : RatQ :=
  2 * a i * b i

def totalCharge {n : Nat} (a b : Fin n → RatQ) : RatQ :=
  RatQ.finSum (chargeDensity a b)

def bogomolnyResidual (s : BSign) {n : Nat} (a b : Fin n → RatQ) (i : Fin n) : RatQ :=
  a i - s.toRatQ * b i

def residualNormSq (s : BSign) {n : Nat} (a b : Fin n → RatQ) : RatQ :=
  RatQ.finSum (fun i => bogomolnyResidual s a b i * bogomolnyResidual s a b i)

theorem rat_two_eq_one_add_one : (2 : RatQ) = 1 + 1 := by
  exact RatQ.ofNat_add 1 1

theorem bogomolny_splitting_pointwise (s : BSign) (x y : RatQ) :
    x * x + y * y = (x - s.toRatQ * y) * (x - s.toRatQ * y) + s.toRatQ * (2 * x * y) := by
  have h2 : (2 : RatQ) * x * y = x * y + x * y := by
    rw [rat_two_eq_one_add_one, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
  have hexp : (x - s.toRatQ * y) * (x - s.toRatQ * y) =
      x * x - s.toRatQ * (2 * x * y) + y * y := by
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub]
    have ht1 : x * (s.toRatQ * y) = s.toRatQ * (x * y) := by
      rw [← RatQ.mul_assoc, RatQ.mul_comm x s.toRatQ, RatQ.mul_assoc]
    have ht2 : s.toRatQ * y * x = s.toRatQ * (x * y) := by
      rw [RatQ.mul_assoc, RatQ.mul_comm y x]
    have ht3 : s.toRatQ * y * (s.toRatQ * y) = y * y := by
      rw [RatQ.mul_assoc, RatQ.mul_left_comm y s.toRatQ, ← RatQ.mul_assoc, s.toRatQ_sq, RatQ.one_mul]
    rw [ht1, ht2, ht3, h2, RatQ.mul_add]
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
    rw [RatQ.add_assoc, RatQ.add_assoc, RatQ.add_assoc]
  rw [hexp, RatQ.add_assoc, RatQ.add_comm (y * y), ← RatQ.add_assoc, RatQ.sub_add_cancel]

/-- Exact finite-lattice Bogomolny splitting: `E = ||D_±||^2 ± Q` for arbitrary `n`. -/
theorem bogomolny_splitting_lattice (s : BSign) {n : Nat} (a b : Fin n → RatQ) :
    totalEnergy a b = residualNormSq s a b + s.toRatQ * totalCharge a b := by
  unfold totalEnergy residualNormSq totalCharge
  rw [← RatQ.finSum_mul_left, ← RatQ.finSum_add]
  apply RatQ.finSum_congr
  intro i
  exact bogomolny_splitting_pointwise s (a i) (b i)

theorem residualNormSq_nonneg (s : BSign) {n : Nat} (a b : Fin n → RatQ) :
    0 ≤ residualNormSq s a b :=
  RatQ.finSum_nonneg (fun i => RatQ.sq_nonneg (bogomolnyResidual s a b i))

theorem bogomolny_energy_ge_charge {n : Nat} (a b : Fin n → RatQ) :
    totalCharge a b ≤ totalEnergy a b := by
  rw [bogomolny_splitting_lattice .pos a b, BSign.toRatQ, RatQ.one_mul]
  calc totalCharge a b = 0 + totalCharge a b := (RatQ.zero_add _).symm
    _ ≤ residualNormSq .pos a b + totalCharge a b :=
        RatQ.add_le_add_right (residualNormSq_nonneg .pos a b) _

theorem bogomolny_energy_ge_neg_charge {n : Nat} (a b : Fin n → RatQ) :
    -totalCharge a b ≤ totalEnergy a b := by
  rw [bogomolny_splitting_lattice .neg a b, BSign.toRatQ, RatQ.neg_one_mul]
  calc -totalCharge a b = 0 + (-totalCharge a b) := (RatQ.zero_add _).symm
    _ ≤ residualNormSq .neg a b + (-totalCharge a b) :=
        RatQ.add_le_add_right (residualNormSq_nonneg .neg a b) _

/-- Exact arbitrary-lattice Bogomolny lower bound: `|Q| ≤ E`. -/
theorem bogomolny_energy_ge_abs_charge {n : Nat} (a b : Fin n → RatQ) :
    RatQ.abs (totalCharge a b) ≤ totalEnergy a b := by
  apply RatQ.abs_le.mpr
  refine ⟨?_, bogomolny_energy_ge_charge a b⟩
  have h := RatQ.neg_le_neg (bogomolny_energy_ge_neg_charge a b)
  rwa [RatQ.neg_neg] at h

/-- Exact self-dual saturation: `E = Q ↔ ∀ i, a i = b i`. -/
theorem bogomolny_saturation_iff_self_dual {n : Nat} (a b : Fin n → RatQ) :
    totalEnergy a b = totalCharge a b ↔ ∀ i : Fin n, a i = b i := by
  constructor
  · intro heq
    rw [bogomolny_splitting_lattice .pos a b, BSign.toRatQ, RatQ.one_mul] at heq
    have hzero : residualNormSq .pos a b = 0 := by
      have h1 : residualNormSq .pos a b + totalCharge a b - totalCharge a b =
          totalCharge a b - totalCharge a b := by rw [heq]
      rwa [RatQ.add_sub_cancel, RatQ.sub_self] at h1
    have hall := RatQ.finSum_eq_zero_of_nonneg
      (fun i => RatQ.sq_nonneg (bogomolnyResidual .pos a b i)) hzero
    intro i
    have hres : a i - b i = 0 := by
      have hs := RatQ.sq_eq_zero_iff.mp (hall i)
      simpa [bogomolnyResidual, BSign.toRatQ, RatQ.one_mul] using hs
    calc a i = (a i - b i) + b i := (RatQ.sub_add_cancel (a i) (b i)).symm
      _ = 0 + b i := by rw [hres]
      _ = b i := RatQ.zero_add (b i)
  · intro hall
    rw [bogomolny_splitting_lattice .pos a b, BSign.toRatQ, RatQ.one_mul]
    have hzero : residualNormSq .pos a b = 0 := by
      unfold residualNormSq
      have hcongr : RatQ.finSum (fun i => bogomolnyResidual .pos a b i * bogomolnyResidual .pos a b i) =
          RatQ.finSum (fun _ : Fin n => (0 : RatQ)) := by
        apply RatQ.finSum_congr
        intro i
        simp [bogomolnyResidual, BSign.toRatQ, RatQ.one_mul, hall i, RatQ.sub_self, RatQ.mul_zero]
      rw [hcongr]
      exact RatQ.finSum_const_zero n
    rw [hzero, RatQ.zero_add]

/-- Exact anti-self-dual saturation: `E = -Q ↔ ∀ i, a i = -b i`. -/
theorem bogomolny_saturation_iff_anti_self_dual {n : Nat} (a b : Fin n → RatQ) :
    totalEnergy a b = -totalCharge a b ↔ ∀ i : Fin n, a i = -b i := by
  constructor
  · intro heq
    rw [bogomolny_splitting_lattice .neg a b, BSign.toRatQ, RatQ.neg_one_mul] at heq
    have hzero : residualNormSq .neg a b = 0 := by
      have h1 : residualNormSq .neg a b + (-totalCharge a b) - (-totalCharge a b) =
          (-totalCharge a b) - (-totalCharge a b) := by rw [heq]
      rwa [RatQ.add_sub_cancel, RatQ.sub_self] at h1
    have hall := RatQ.finSum_eq_zero_of_nonneg
      (fun i => RatQ.sq_nonneg (bogomolnyResidual .neg a b i)) hzero
    intro i
    have hres : a i - (-b i) = 0 := by
      have hs := RatQ.sq_eq_zero_iff.mp (hall i)
      simpa [bogomolnyResidual, BSign.toRatQ, RatQ.neg_one_mul] using hs
    calc a i = (a i - (-b i)) + (-b i) := (RatQ.sub_add_cancel (a i) (-b i)).symm
      _ = 0 + (-b i) := by rw [hres]
      _ = -b i := RatQ.zero_add (-b i)
  · intro hall
    rw [bogomolny_splitting_lattice .neg a b, BSign.toRatQ, RatQ.neg_one_mul]
    have hzero : residualNormSq .neg a b = 0 := by
      unfold residualNormSq
      have hcongr : RatQ.finSum (fun i => bogomolnyResidual .neg a b i * bogomolnyResidual .neg a b i) =
          RatQ.finSum (fun _ : Fin n => (0 : RatQ)) := by
        apply RatQ.finSum_congr
        intro i
        simp [bogomolnyResidual, BSign.toRatQ, RatQ.neg_one_mul, hall i, RatQ.sub_self, RatQ.mul_zero]
      rw [hcongr]
      exact RatQ.finSum_const_zero n
    rw [hzero, RatQ.zero_add]

/-- Unified absolute-charge saturation: `E = |Q| ↔ self-dual ∨ anti-self-dual`. -/
theorem bogomolny_saturation_iff_abs {n : Nat} (a b : Fin n → RatQ) :
    totalEnergy a b = RatQ.abs (totalCharge a b) ↔
      (∀ i : Fin n, a i = b i) ∨ (∀ i : Fin n, a i = -b i) := by
  constructor
  · intro heq
    rcases RatQ.le_total 0 (totalCharge a b) with hnn | hnp
    · rw [RatQ.abs_of_nonneg hnn] at heq
      exact Or.inl ((bogomolny_saturation_iff_self_dual a b).mp heq)
    · rw [RatQ.abs_of_nonpos hnp] at heq
      exact Or.inr ((bogomolny_saturation_iff_anti_self_dual a b).mp heq)
  · rintro (hsd | hasd)
    · have heq := (bogomolny_saturation_iff_self_dual a b).mpr hsd
      have hqnn : 0 ≤ totalCharge a b := by
        rw [← heq]
        exact RatQ.finSum_nonneg (fun i => RatQ.add_nonneg (RatQ.sq_nonneg _) (RatQ.sq_nonneg _))
      rw [RatQ.abs_of_nonneg hqnn]
      exact heq
    · have heq := (bogomolny_saturation_iff_anti_self_dual a b).mpr hasd
      have hqnp : totalCharge a b ≤ 0 := by
        have hnn : 0 ≤ -totalCharge a b := by
          rw [← heq]
          exact RatQ.finSum_nonneg (fun i => RatQ.add_nonneg (RatQ.sq_nonneg _) (RatQ.sq_nonneg _))
        have := RatQ.neg_le_neg hnn
        rwa [RatQ.neg_neg, RatQ.neg_zero] at this
      rw [RatQ.abs_of_nonpos hqnp]
      exact heq

-- Part 2: Arbitrary Finite 1D Chain Kink with Telescoping Boundary Charge & Exact BPS Soliton

def chainDiff {n : Nat} (φ : Fin (n + 1) → RatQ) (i : Fin n) : RatQ :=
  φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ - φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def chainMidpoint {n : Nat} (φ : Fin (n + 1) → RatQ) (i : Fin n) : RatQ :=
  (φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) / 2

def chainEnergy {n : Nat} (φ : Fin (n + 1) → RatQ) : RatQ :=
  totalEnergy (chainDiff φ) (chainMidpoint φ)

def chainCharge {n : Nat} (φ : Fin (n + 1) → RatQ) : RatQ :=
  totalCharge (chainDiff φ) (chainMidpoint φ)

private theorem two_ne_zero : (2 : RatQ) ≠ 0 := RatQ.ofNat_ne_zero (by decide)

theorem chain_topological_charge_telescopes {n : Nat} (φ : Fin (n + 1) → RatQ) :
    chainCharge φ =
      φ (Fin.last n) * φ (Fin.last n) -
      φ ⟨0, Nat.zero_lt_succ n⟩ * φ ⟨0, Nat.zero_lt_succ n⟩ := by
  unfold chainCharge totalCharge chargeDensity chainDiff chainMidpoint
  let u : Nat → RatQ := fun k =>
    if h : k < n + 1 then φ ⟨k, h⟩ * φ ⟨k, h⟩ else 0
  have hterm : ∀ i : Fin n,
      2 * (φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ - φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
        ((φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) / 2) =
      u (i.val + 1) - u i.val := by
    intro i
    let x := φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let y := φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hu1 : u (i.val + 1) = x * x := by simp [u, Nat.succ_lt_succ i.isLt, x]
    have hu0 : u i.val = y * y := by simp [u, Nat.lt_succ_of_lt i.isLt, y]
    rw [hu1, hu0]
    show 2 * (x - y) * ((y + x) / 2) = x * x - y * y
    have hmul : 2 * (x - y) * ((y + x) / 2) = (x - y) * (y + x) := by
      rw [RatQ.mul_comm 2 (x - y), RatQ.mul_assoc, RatQ.mul_comm 2 ((y + x) / 2),
          RatQ.div_mul_cancel (y + x) two_ne_zero]
    rw [hmul, RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm y x]
    rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_comm (x * y) (x * x),
        RatQ.add_assoc (x * x), RatQ.add_comm (-(y * y)) (-(x * y)),
        ← RatQ.add_assoc (x * y), RatQ.add_neg_cancel, RatQ.zero_add,
        ← RatQ.sub_eq_add_neg]
  rw [RatQ.finSum_congr hterm, RatQ.finSum_telescoping u]
  simp [u, Fin.last]

/-- Exact discrete-chain Bogomolny bound: `|φ_n^2 - φ_0^2| ≤ E(φ)` for arbitrary length `n`. -/
theorem chain_bogomolny_bound {n : Nat} (φ : Fin (n + 1) → RatQ) :
    RatQ.abs (φ (Fin.last n) * φ (Fin.last n) -
      φ ⟨0, Nat.zero_lt_succ n⟩ * φ ⟨0, Nat.zero_lt_succ n⟩) ≤ chainEnergy φ := by
  rw [← chain_topological_charge_telescopes φ]
  exact bogomolny_energy_ge_abs_charge (chainDiff φ) (chainMidpoint φ)

theorem chain_bps_self_dual_iff {n : Nat} (φ : Fin (n + 1) → RatQ) :
    chainEnergy φ =
      φ (Fin.last n) * φ (Fin.last n) -
      φ ⟨0, Nat.zero_lt_succ n⟩ * φ ⟨0, Nat.zero_lt_succ n⟩ ↔
    ∀ i : Fin n, φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
      3 * φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
  rw [← chain_topological_charge_telescopes φ]
  unfold chainEnergy chainCharge
  rw [bogomolny_saturation_iff_self_dual (chainDiff φ) (chainMidpoint φ)]
  constructor
  · intro h i
    have hi := h i
    unfold chainDiff chainMidpoint at hi
    let x := φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let y := φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    show x = 3 * y
    have hm : (x - y) * 2 = y + x := (RatQ.eq_div_iff two_ne_zero).mp hi
    have h2 : (2 : RatQ) = 1 + 1 := rat_two_eq_one_add_one
    have h3 : (3 : RatQ) = 2 + 1 := RatQ.ofNat_add 2 1
    rw [RatQ.sub_mul, RatQ.mul_comm x 2, RatQ.mul_comm y 2] at hm
    have hadd : 2 * x - 2 * y + 2 * y = (y + x) + 2 * y := by rw [hm]
    rw [RatQ.sub_add_cancel] at hadd
    have hsub : 2 * x - x = ((y + x) + 2 * y) - x := by rw [hadd]
    have hlhs : 2 * x - x = x := by
      rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_sub_cancel]
    have hrhs : ((y + x) + 2 * y) - x = 3 * y := by
      rw [RatQ.add_comm y x, RatQ.add_assoc x y (2 * y), RatQ.add_comm x (y + 2 * y),
          RatQ.add_sub_cancel, RatQ.add_comm y (2 * y), h3, RatQ.add_mul, RatQ.one_mul]
    rw [hlhs, hrhs] at hsub
    exact hsub
  · intro h i
    unfold chainDiff chainMidpoint
    rw [h i]
    let y := φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    show 3 * y - y = (y + 3 * y) / 2
    have h3 : (3 : RatQ) = 2 + 1 := RatQ.ofNat_add 2 1
    have h2 : (2 : RatQ) = 1 + 1 := rat_two_eq_one_add_one
    rw [RatQ.eq_div_iff two_ne_zero]
    have hlhs : (3 * y - y) * 2 = 4 * y := by
      rw [h3, RatQ.add_mul, RatQ.one_mul, RatQ.add_sub_cancel, RatQ.mul_comm (2 * y) 2,
          ← RatQ.mul_assoc]
      have h22 : (2 : RatQ) * 2 = 4 := (RatQ.ofNat_mul 2 2).symm
      rw [h22]
    have hrhs : y + 3 * y = 4 * y := by
      rw [RatQ.add_comm y (3 * y), show (4 : RatQ) = 3 + 1 from RatQ.ofNat_add 3 1,
          RatQ.add_mul, RatQ.one_mul]
    rw [hlhs, hrhs]

/-- Exact discrete BPS soliton family `φ_k = 3^k · φ_0` on an arbitrary length-`n` chain. -/
def bpsSoliton (n : Nat) (φ0 : RatQ) (k : Fin (n + 1)) : RatQ :=
  (3 : RatQ) ^ k.val * φ0

theorem bpsSoliton_saturates (n : Nat) (φ0 : RatQ) :
    chainEnergy (bpsSoliton n φ0) =
      bpsSoliton n φ0 (Fin.last n) * bpsSoliton n φ0 (Fin.last n) -
      bpsSoliton n φ0 ⟨0, Nat.zero_lt_succ n⟩ * bpsSoliton n φ0 ⟨0, Nat.zero_lt_succ n⟩ := by
  apply (chain_bps_self_dual_iff (bpsSoliton n φ0)).mpr
  intro i
  unfold bpsSoliton
  rw [RatQ.pow_succ, RatQ.mul_comm ((3 : RatQ) ^ i.val) 3, RatQ.mul_assoc]

/-- Concrete non-vacuous `n = 3` BPS soliton witness with `E = Q = 728 > 0`. -/
theorem witness_chain3_bps_soliton :
    chainEnergy (bpsSoliton 3 1) = 728 ∧
    chainCharge (bpsSoliton 3 1) = 728 ∧
    (0 : RatQ) < chainEnergy (bpsSoliton 3 1) := by
  have hsat := bpsSoliton_saturates 3 1
  have hchg := chain_topological_charge_telescopes (bpsSoliton 3 1)
  have hval : bpsSoliton 3 1 (Fin.last 3) * bpsSoliton 3 1 (Fin.last 3) -
      bpsSoliton 3 1 ⟨0, Nat.zero_lt_succ 3⟩ * bpsSoliton 3 1 ⟨0, Nat.zero_lt_succ 3⟩ = 728 := by
    unfold bpsSoliton
    simp only [Fin.last]
    show ((3 : RatQ) ^ 3 * 1) * ((3 : RatQ) ^ 3 * 1) - ((3 : RatQ) ^ 0 * 1) * ((3 : RatQ) ^ 0 * 1) = 728
    decide
  rw [hval] at hsat hchg
  refine ⟨hsat, hchg, ?_⟩
  rw [hsat]
  exact RatQ.ofNat_pos (by decide)

-- Part 3: 2D Abelian-Higgs Algebraic Bogomolny Identity Over Any Commutative Derivation Ring

/-- Commutative unital ring with two commuting derivations `(dx, dy)` (0 axioms). -/
structure CommDerivRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  dx : R → R
  dy : R → R
  dx_add : ∀ a b, dx (add a b) = add (dx a) (dx b)
  dx_neg : ∀ a, dx (neg a) = neg (dx a)
  dx_mul : ∀ a b, dx (mul a b) = add (mul (dx a) b) (mul a (dx b))
  dy_add : ∀ a b, dy (add a b) = add (dy a) (dy b)
  dy_neg : ∀ a, dy (neg a) = neg (dy a)
  dy_mul : ∀ a b, dy (mul a b) = add (mul (dy a) b) (mul a (dy b))
  dx_dy_comm : ∀ a, dx (dy a) = dy (dx a)

/-- Explicit 2D Abelian-Higgs field configuration `(φ₁, φ₂, A₁, A₂)` over a `CommDerivRing`. -/
structure HiggsConfig (R : Type) where
  phi1 : R
  phi2 : R
  a1 : R
  a2 : R

section AbelianHiggs

def csub {R : Type} (C : CommDerivRing R) (a b : R) : R := C.add a (C.neg b)
def ctwo {R : Type} (C : CommDerivRing R) (a : R) : R := C.add a a
def cfour {R : Type} (C : CommDerivRing R) (a : R) : R := ctwo C (ctwo C a)
def csq {R : Type} (C : CommDerivRing R) (a : R) : R := C.mul a a
def csign {R : Type} (C : CommDerivRing R) (s : BSign) (a : R) : R := match s with | .pos => a | .neg => C.neg a

def covD1Re {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R := C.add (C.dx F.phi1) (C.mul F.a1 F.phi2)
def covD1Im {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R := csub C (C.dx F.phi2) (C.mul F.a1 F.phi1)
def covD2Re {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R := C.add (C.dy F.phi1) (C.mul F.a2 F.phi2)
def covD2Im {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R := csub C (C.dy F.phi2) (C.mul F.a2 F.phi1)
def magField {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R := csub C (C.dx F.a2) (C.dy F.a1)
def phiNormSq {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R := C.add (csq C F.phi1) (csq C F.phi2)

def superCurrent1 {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R :=
  csub C (C.mul F.phi1 (covD2Im C F)) (C.mul F.phi2 (covD2Re C F))

def superCurrent2 {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R :=
  csub C (C.mul F.phi1 (covD1Im C F)) (C.mul F.phi2 (covD1Re C F))

def curlCurrent {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R :=
  csub C (C.dx (superCurrent1 C F)) (C.dy (superCurrent2 C F))

/-- Scaled (`× 4`) critical-coupling 2D Abelian-Higgs energy density (division-free in any ring). -/
def higgsDensity4 {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) : R :=
  C.add
    (cfour C (C.add (C.add (csq C (covD1Re C F)) (csq C (covD1Im C F)))
                    (C.add (csq C (covD2Re C F)) (csq C (covD2Im C F)))))
    (C.add (cfour C (csq C (magField C F)))
           (csq C (csub C C.one (phiNormSq C F))))

/-- Scaled (`× 4`) Bogomolny sum of squares for chirality `s ∈ {+1, -1}`. -/
def bogomolnySquares4 {R : Type} (C : CommDerivRing R) (s : BSign) (F : HiggsConfig R) : R :=
  C.add
    (cfour C (C.add (csq C (csub C (covD1Re C F) (csign C s (covD2Im C F))))
                    (csq C (C.add (covD1Im C F) (csign C s (covD2Re C F))))))
    (csq C (csub C (ctwo C (magField C F)) (csign C s (csub C C.one (phiNormSq C F)))))

-- Commutative ring algebraic helper lemmas (0 axioms)

private theorem cadd_zero {R : Type} (C : CommDerivRing R) (a : R) : C.add a C.zero = a := by rw [C.add_comm, C.zero_add]
private theorem cneg_add_cancel {R : Type} (C : CommDerivRing R) (a : R) : C.add (C.neg a) a = C.zero := by rw [C.add_comm, C.add_neg_cancel]
private theorem cadd_left_comm {R : Type} (C : CommDerivRing R) (a b c : R) : C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]
private theorem cmul_left_comm {R : Type} (C : CommDerivRing R) (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]
private theorem cright_distrib {R : Type} (C : CommDerivRing R) (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem cadd_left_cancel {R : Type} (C : CommDerivRing R) {a b c : R} (h : C.add a b = C.add a c) : b = c := by
  calc b = C.add C.zero b := (C.zero_add b).symm
    _ = C.add (C.add (C.neg a) a) b := by rw [cneg_add_cancel]
    _ = C.add (C.neg a) (C.add a b) := C.add_assoc _ _ _
    _ = C.add (C.neg a) (C.add a c) := by rw [h]
    _ = C.add (C.add (C.neg a) a) c := (C.add_assoc _ _ _).symm
    _ = C.add C.zero c := by rw [cneg_add_cancel]
    _ = c := C.zero_add c
private theorem cneg_unique {R : Type} (C : CommDerivRing R) {a b : R} (h : C.add a b = C.zero) : b = C.neg a := by
  apply cadd_left_cancel C (a := a)
  rw [h, C.add_neg_cancel]
private theorem cneg_neg {R : Type} (C : CommDerivRing R) (a : R) : C.neg (C.neg a) = a := (cneg_unique C (cneg_add_cancel C a)).symm
private theorem cneg_add {R : Type} (C : CommDerivRing R) (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm; apply cneg_unique C
  calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
    _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by rw [cadd_left_comm C b]
    _ = C.add a (C.add (C.neg a) C.zero) := by rw [C.add_neg_cancel]
    _ = C.add a (C.neg a) := by rw [cadd_zero]
    _ = C.zero := C.add_neg_cancel a
private theorem czero_mul {R : Type} (C : CommDerivRing R) (a : R) : C.mul C.zero a = C.zero := by
  have h : C.add (C.mul C.zero a) (C.mul C.zero a) = C.add (C.mul C.zero a) C.zero := by
    rw [← cright_distrib, C.zero_add, cadd_zero]
  exact cadd_left_cancel C h
private theorem cneg_mul {R : Type} (C : CommDerivRing R) (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  apply cneg_unique C
  rw [← cright_distrib, C.add_neg_cancel, czero_mul]
private theorem cmul_neg {R : Type} (C : CommDerivRing R) (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, cneg_mul, C.mul_comm]
private theorem csq_neg {R : Type} (C : CommDerivRing R) (a : R) : csq C (C.neg a) = csq C a := by
  unfold csq; rw [cneg_mul, cmul_neg, cneg_neg]
private theorem csq_add {R : Type} (C : CommDerivRing R) (a b : R) :
    csq C (C.add a b) = C.add (C.add (csq C a) (csq C b)) (ctwo C (C.mul a b)) := by
  unfold csq ctwo
  rw [cright_distrib, C.left_distrib, C.left_distrib, C.mul_comm b a]
  rw [C.add_assoc, C.add_assoc, C.add_comm (C.mul a b) (C.mul b b),
      ← C.add_assoc (C.mul a b) (C.mul b b), C.add_comm (C.mul a b) (C.mul b b),
      C.add_assoc (C.mul b b), ← C.add_assoc (C.mul a a)]
private theorem csq_sub {R : Type} (C : CommDerivRing R) (a b : R) :
    csq C (csub C a b) = csub C (C.add (csq C a) (csq C b)) (ctwo C (C.mul a b)) := by
  unfold csub
  rw [csq_add, csq_neg, cmul_neg]
  unfold ctwo
  rw [cneg_add]
private theorem csub_add_cancel {R : Type} (C : CommDerivRing R) (a b : R) : C.add (csub C a b) b = a := by
  unfold csub; rw [C.add_assoc, cneg_add_cancel, cadd_zero]
private theorem ctwo_add {R : Type} (C : CommDerivRing R) (a b : R) : ctwo C (C.add a b) = C.add (ctwo C a) (ctwo C b) := by
  unfold ctwo; rw [C.add_assoc, C.add_assoc, cadd_left_comm C b a]
private theorem ctwo_neg {R : Type} (C : CommDerivRing R) (a : R) : ctwo C (C.neg a) = C.neg (ctwo C a) := by
  unfold ctwo; rw [cneg_add]
private theorem ctwo_sub {R : Type} (C : CommDerivRing R) (a b : R) : ctwo C (csub C a b) = csub C (ctwo C a) (ctwo C b) := by
  unfold csub; rw [ctwo_add, ctwo_neg]
private theorem cfour_add {R : Type} (C : CommDerivRing R) (a b : R) : cfour C (C.add a b) = C.add (cfour C a) (cfour C b) := by
  unfold cfour; rw [ctwo_add, ctwo_add]
private theorem cfour_sub {R : Type} (C : CommDerivRing R) (a b : R) : cfour C (csub C a b) = csub C (cfour C a) (cfour C b) := by
  unfold cfour; rw [ctwo_sub, ctwo_sub]
private theorem cmul_ctwo_left {R : Type} (C : CommDerivRing R) (a b : R) : C.mul (ctwo C a) b = ctwo C (C.mul a b) :=
  cright_distrib C a a b
private theorem cmul_ctwo_right {R : Type} (C : CommDerivRing R) (a b : R) : C.mul a (ctwo C b) = ctwo C (C.mul a b) :=
  C.left_distrib a b b
private theorem csq_ctwo {R : Type} (C : CommDerivRing R) (a : R) : csq C (ctwo C a) = cfour C (csq C a) := by
  unfold csq cfour; rw [cmul_ctwo_left, cmul_ctwo_right]

private theorem csign_sq {R : Type} (C : CommDerivRing R) (s : BSign) (a : R) : csq C (csign C s a) = csq C a := by
  cases s with
  | pos => rfl
  | neg => exact csq_neg C a

private theorem csign_add {R : Type} (C : CommDerivRing R) (s : BSign) (a b : R) :
    csign C s (C.add a b) = C.add (csign C s a) (csign C s b) := by
  cases s with
  | pos => rfl
  | neg => exact cneg_add C a b

private theorem csign_neg {R : Type} (C : CommDerivRing R) (s : BSign) (a : R) :
    csign C s (C.neg a) = C.neg (csign C s a) := by
  cases s with
  | pos => rfl
  | neg => rfl

private theorem csign_sub {R : Type} (C : CommDerivRing R) (s : BSign) (a b : R) :
    csign C s (csub C a b) = csub C (csign C s a) (csign C s b) := by
  unfold csub; rw [csign_add, csign_neg]

private theorem cmul_csign_right {R : Type} (C : CommDerivRing R) (s : BSign) (a b : R) :
    C.mul a (csign C s b) = csign C s (C.mul a b) := by
  cases s with
  | pos => rfl
  | neg => exact cmul_neg C a b

private theorem csign_ctwo {R : Type} (C : CommDerivRing R) (s : BSign) (a : R) :
    csign C s (ctwo C a) = ctwo C (csign C s a) := by
  unfold ctwo; exact csign_add C s a a

private theorem csign_cfour {R : Type} (C : CommDerivRing R) (s : BSign) (a : R) :
    csign C s (cfour C a) = cfour C (csign C s a) := by
  unfold cfour; rw [csign_ctwo, csign_ctwo]

private theorem cdx_sub {R : Type} (C : CommDerivRing R) (a b : R) : C.dx (csub C a b) = csub C (C.dx a) (C.dx b) := by
  unfold csub; rw [C.dx_add, C.dx_neg]

private theorem cdy_sub {R : Type} (C : CommDerivRing R) (a b : R) : C.dy (csub C a b) = csub C (C.dy a) (C.dy b) := by
  unfold csub; rw [C.dy_add, C.dy_neg]

private theorem superCurrent_alt {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) :
    superCurrent1 C F = csub C (csub C (C.mul F.phi1 (C.dy F.phi2)) (C.mul F.phi2 (C.dy F.phi1)))
                               (C.mul F.a2 (phiNormSq C F)) ∧
    superCurrent2 C F = csub C (csub C (C.mul F.phi1 (C.dx F.phi2)) (C.mul F.phi2 (C.dx F.phi1)))
                               (C.mul F.a1 (phiNormSq C F)) := by
  have helper : ∀ (u1 u2 d1 d2 a : R),
      csub C (C.mul u1 (csub C d2 (C.mul a u1))) (C.mul u2 (C.add d1 (C.mul a u2))) =
      csub C (csub C (C.mul u1 d2) (C.mul u2 d1)) (C.mul a (C.add (csq C u1) (csq C u2))) := by
    intro u1 u2 d1 d2 a
    unfold csub csq
    rw [C.left_distrib u1 d2, cmul_neg, C.left_distrib u2 d1, cneg_add,
        C.left_distrib a, cneg_add]
    have h1 : C.mul u1 (C.mul a u1) = C.mul a (C.mul u1 u1) := cmul_left_comm C u1 a u1
    have h2 : C.mul u2 (C.mul a u2) = C.mul a (C.mul u2 u2) := cmul_left_comm C u2 a u2
    rw [h1, h2]
    rw [C.add_assoc, C.add_assoc, cadd_left_comm C (C.neg (C.mul a (C.mul u1 u1))) (C.neg (C.mul u2 d1)),
        ← C.add_assoc (C.mul u1 d2)]
  exact ⟨helper F.phi1 F.phi2 (C.dy F.phi1) (C.dy F.phi2) F.a2,
         helper F.phi1 F.phi2 (C.dx F.phi1) (C.dx F.phi2) F.a1⟩

/-- Exact covariant Jacobian / supercurrent curl identity over any `CommDerivRing`. -/
theorem covariant_curl_identity {R : Type} (C : CommDerivRing R) (F : HiggsConfig R) :
    ctwo C (csub C (C.mul (covD1Re C F) (covD2Im C F)) (C.mul (covD1Im C F) (covD2Re C F))) =
    C.add (curlCurrent C F) (C.mul (magField C F) (phiNormSq C F)) := by
  -- Expand LHS: 2(D1Re * D2Im - D1Im * D2Re)
  have hjac :
      csub C (C.mul (covD1Re C F) (covD2Im C F)) (C.mul (covD1Im C F) (covD2Re C F)) =
      C.add (csub C (C.mul (C.dx F.phi1) (C.dy F.phi2)) (C.mul (C.dx F.phi2) (C.dy F.phi1)))
            (csub C (C.mul F.a1 (C.add (C.mul F.phi1 (C.dy F.phi1)) (C.mul F.phi2 (C.dy F.phi2))))
                    (C.mul F.a2 (C.add (C.mul F.phi1 (C.dx F.phi1)) (C.mul F.phi2 (C.dx F.phi2))))) := by
    unfold covD1Re covD1Im covD2Re covD2Im csub
    rw [cright_distrib, C.left_distrib, C.left_distrib, cmul_neg, cmul_neg,
        cright_distrib, C.left_distrib, C.left_distrib, cneg_mul, cneg_mul,
        cneg_add, cneg_add, cneg_add, cneg_neg, cneg_neg]
    rw [C.left_distrib F.a1, C.left_distrib F.a2, cneg_add]
    have c_cancel : C.mul (C.mul F.a1 F.phi2) (C.mul F.a2 F.phi1) =
        C.mul (C.mul F.a1 F.phi1) (C.mul F.a2 F.phi2) := by
      calc C.mul (C.mul F.a1 F.phi2) (C.mul F.a2 F.phi1)
          = C.mul F.a1 (C.mul F.phi2 (C.mul F.a2 F.phi1)) := C.mul_assoc _ _ _
        _ = C.mul F.a1 (C.mul F.a2 (C.mul F.phi2 F.phi1)) := by rw [cmul_left_comm C F.phi2 F.a2]
        _ = C.mul F.a1 (C.mul F.a2 (C.mul F.phi1 F.phi2)) := by rw [C.mul_comm F.phi2 F.phi1]
        _ = C.mul F.a1 (C.mul F.phi1 (C.mul F.a2 F.phi2)) := by rw [cmul_left_comm C F.a2 F.phi1]
        _ = C.mul (C.mul F.a1 F.phi1) (C.mul F.a2 F.phi2) := (C.mul_assoc _ _ _).symm
    have t1 : C.mul (C.dx F.phi1) (C.mul F.a2 F.phi1) = C.mul F.a2 (C.mul F.phi1 (C.dx F.phi1)) := by
      rw [cmul_left_comm C (C.dx F.phi1) F.a2, C.mul_comm (C.dx F.phi1) F.phi1]
    have t2 : C.mul (C.mul F.a1 F.phi2) (C.dy F.phi2) = C.mul F.a1 (C.mul F.phi2 (C.dy F.phi2)) :=
      C.mul_assoc _ _ _
    have t3 : C.mul (C.dx F.phi2) (C.mul F.a2 F.phi2) = C.mul F.a2 (C.mul F.phi2 (C.dx F.phi2)) := by
      rw [cmul_left_comm C (C.dx F.phi2) F.a2, C.mul_comm (C.dx F.phi2) F.phi2]
    have t4 : C.mul (C.mul F.a1 F.phi1) (C.dy F.phi1) = C.mul F.a1 (C.mul F.phi1 (C.dy F.phi1)) :=
      C.mul_assoc _ _ _
    rw [c_cancel, t1, t2, t3, t4]
    -- Cancel the matching ± (a1*phi1)*(a2*phi2) terms and align remaining 6 summands
    let P1 := C.mul (C.dx F.phi1) (C.dy F.phi2)
    let P2 := C.mul (C.dx F.phi2) (C.dy F.phi1)
    let Q1 := C.mul F.a1 (C.mul F.phi1 (C.dy F.phi1))
    let Q2 := C.mul F.a1 (C.mul F.phi2 (C.dy F.phi2))
    let R1 := C.mul F.a2 (C.mul F.phi1 (C.dx F.phi1))
    let R2 := C.mul F.a2 (C.mul F.phi2 (C.dx F.phi2))
    let Z := C.mul (C.mul F.a1 F.phi1) (C.mul F.a2 F.phi2)
    have hcanc :
        C.add (C.add (C.add P1 (C.neg R1)) (C.add Q2 (C.neg Z)))
              (C.add (C.add (C.neg P2) (C.neg R2)) (C.add Q1 Z)) =
        C.add (C.add P1 (C.neg P2)) (C.add (C.add Q1 Q2) (C.add (C.neg R1) (C.neg R2))) := by
      have step : ∀ a b c d e f g : R,
          C.add (C.add (C.add a b) (C.add c (C.neg g)))
                (C.add (C.add d e) (C.add f g)) =
          C.add (C.add a d) (C.add (C.add f c) (C.add b e)) := by
        intro a b c d e f g
        -- First cancel -g and g
        have hc : C.add (C.add c (C.neg g)) (C.add f g) = C.add f c := by
          rw [C.add_assoc c (C.neg g), cadd_left_comm C (C.neg g) f, cneg_add_cancel,
              cadd_zero, C.add_comm]
        calc C.add (C.add (C.add a b) (C.add c (C.neg g))) (C.add (C.add d e) (C.add f g))
            = C.add (C.add (C.add a b) (C.add d e)) (C.add (C.add c (C.neg g)) (C.add f g)) := by
                rw [C.add_assoc, cadd_left_comm C (C.add c (C.neg g)) (C.add d e), ← C.add_assoc]
          _ = C.add (C.add (C.add a b) (C.add d e)) (C.add f c) := by rw [hc]
          _ = C.add (C.add (C.add a d) (C.add b e)) (C.add f c) := by
                have hab : C.add (C.add a b) (C.add d e) = C.add (C.add a d) (C.add b e) := by
                  rw [C.add_assoc, cadd_left_comm C b d, ← C.add_assoc]
                rw [hab]
          _ = C.add (C.add a d) (C.add (C.add f c) (C.add b e)) := by
                rw [C.add_assoc, C.add_comm (C.add b e) (C.add f c)]
      exact step P1 (C.neg R1) Q2 (C.neg P2) (C.neg R2) Q1 Z
    exact hcanc
  -- Now compute curlCurrent + B * phiNormSq
  have hsc := superCurrent_alt C F
  have hcurl :
      C.add (curlCurrent C F) (C.mul (magField C F) (phiNormSq C F)) =
      C.add (ctwo C (csub C (C.mul (C.dx F.phi1) (C.dy F.phi2)) (C.mul (C.dx F.phi2) (C.dy F.phi1))))
            (csub C (ctwo C (C.mul F.a1 (C.add (C.mul F.phi1 (C.dy F.phi1)) (C.mul F.phi2 (C.dy F.phi2)))))
                    (ctwo C (C.mul F.a2 (C.add (C.mul F.phi1 (C.dx F.phi1)) (C.mul F.phi2 (C.dx F.phi2)))))) := by
    unfold curlCurrent
    rw [hsc.1, hsc.2, cdx_sub, cdx_sub, cdy_sub, cdy_sub]
    rw [C.dx_mul, C.dx_mul, C.dx_mul, C.dy_mul, C.dy_mul, C.dy_mul]
    rw [C.dx_dy_comm F.phi1, C.dx_dy_comm F.phi2]
    have hdx_ns : C.dx (phiNormSq C F) =
        ctwo C (C.add (C.mul F.phi1 (C.dx F.phi1)) (C.mul F.phi2 (C.dx F.phi2))) := by
      unfold phiNormSq csq ctwo
      rw [C.dx_add, C.dx_mul, C.dx_mul, C.mul_comm (C.dx F.phi1) F.phi1,
          C.mul_comm (C.dx F.phi2) F.phi2]
      let u1 := C.mul F.phi1 (C.dx F.phi1)
      let u2 := C.mul F.phi2 (C.dx F.phi2)
      show C.add (C.add u1 u1) (C.add u2 u2) = C.add (C.add u1 u2) (C.add u1 u2)
      rw [C.add_assoc, cadd_left_comm C u1 u2, ← C.add_assoc]
    have hdy_ns : C.dy (phiNormSq C F) =
        ctwo C (C.add (C.mul F.phi1 (C.dy F.phi1)) (C.mul F.phi2 (C.dy F.phi2))) := by
      unfold phiNormSq csq ctwo
      rw [C.dy_add, C.dy_mul, C.dy_mul, C.mul_comm (C.dy F.phi1) F.phi1,
          C.mul_comm (C.dy F.phi2) F.phi2]
      let u1 := C.mul F.phi1 (C.dy F.phi1)
      let u2 := C.mul F.phi2 (C.dy F.phi2)
      show C.add (C.add u1 u1) (C.add u2 u2) = C.add (C.add u1 u2) (C.add u1 u2)
      rw [C.add_assoc, cadd_left_comm C u1 u2, ← C.add_assoc]
    rw [hdx_ns, hdy_ns, cmul_ctwo_right, cmul_ctwo_right]
    unfold magField csub
    rw [cright_distrib, cneg_mul]
    -- Pure abelian group cancellation of mixed partials and B * |phi|^2
    let J1 := C.mul (C.dx F.phi1) (C.dy F.phi2)
    let J2 := C.mul (C.dx F.phi2) (C.dy F.phi1)
    let M1 := C.mul F.phi1 (C.dy (C.dx F.phi2))
    let M2 := C.mul F.phi2 (C.dy (C.dx F.phi1))
    let B1 := C.mul (C.dx F.a2) (phiNormSq C F)
    let B2 := C.mul (C.dy F.a1) (phiNormSq C F)
    let A1T := ctwo C (C.mul F.a1 (C.add (C.mul F.phi1 (C.dy F.phi1)) (C.mul F.phi2 (C.dy F.phi2))))
    let A2T := ctwo C (C.mul F.a2 (C.add (C.mul F.phi1 (C.dx F.phi1)) (C.mul F.phi2 (C.dx F.phi2))))
    have hcomm1 : C.mul (C.dy F.phi1) (C.dx F.phi2) = J2 := C.mul_comm _ _
    have hcomm2 : C.mul (C.dy F.phi2) (C.dx F.phi1) = J1 := C.mul_comm _ _
    rw [hcomm1, hcomm2]
    -- Part A: ((J1 + M1) - (J2 + M2)) - ((J2 + M1) - (J1 + M2)) = 2(J1 - J2)
    have hpartA :
        C.add (C.add (C.add J1 M1) (C.neg (C.add J2 M2)))
              (C.neg (C.add (C.add J2 M1) (C.neg (C.add J1 M2)))) =
        ctwo C (C.add J1 (C.neg J2)) := by
      rw [cneg_add, cneg_add, cneg_add, cneg_neg]
      -- (J1 + M1 + -J2 + -M2) + (-J2 + -M1 + J1 + M2)
      have hm1 : C.add (C.add J1 M1) (C.add (C.neg J2) (C.neg M1)) = C.add J1 (C.neg J2) := by
        rw [C.add_assoc J1 M1, cadd_left_comm C M1 (C.neg J2),
            C.add_neg_cancel, cadd_zero]
      have hm2 : C.add (C.add (C.neg J2) (C.neg M2)) (C.add J1 M2) = C.add J1 (C.neg J2) := by
        rw [C.add_assoc (C.neg J2) (C.neg M2), cadd_left_comm C (C.neg M2) J1,
            cneg_add_cancel, cadd_zero, C.add_comm]
      calc C.add (C.add (C.add J1 M1) (C.add (C.neg J2) (C.neg M2)))
                 (C.add (C.add (C.neg J2) (C.neg M1)) (C.add J1 M2))
          = C.add (C.add (C.add J1 M1) (C.add (C.neg J2) (C.neg M1)))
                  (C.add (C.add (C.neg J2) (C.neg M2)) (C.add J1 M2)) := by
              rw [C.add_assoc, cadd_left_comm C (C.add (C.neg J2) (C.neg M2)) (C.add (C.neg J2) (C.neg M1)),
                  ← C.add_assoc]
        _ = C.add (C.add J1 (C.neg J2)) (C.add J1 (C.neg J2)) := by rw [hm1, hm2]
        _ = ctwo C (C.add J1 (C.neg J2)) := rfl
    -- Part B: (-(B1 + A2T) + (B2 + A1T)) + (B1 - B2) = A1T - A2T
    have hpartB :
        C.add (C.add (C.neg (C.add B1 A2T)) (C.add B2 A1T)) (C.add B1 (C.neg B2)) =
        C.add A1T (C.neg A2T) := by
      rw [cneg_add]
      calc C.add (C.add (C.add (C.neg B1) (C.neg A2T)) (C.add B2 A1T)) (C.add B1 (C.neg B2))
          = C.add (C.add (C.neg B1) (C.neg A2T)) (C.add (C.add B2 A1T) (C.add B1 (C.neg B2))) :=
              C.add_assoc _ _ _
        _ = C.add (C.add (C.neg B1) (C.neg A2T)) (C.add A1T B1) := by
              have h1 : C.add (C.add B2 A1T) (C.add B1 (C.neg B2)) = C.add A1T B1 := by
                rw [C.add_comm B2 A1T, C.add_assoc A1T B2, cadd_left_comm C B2 B1,
                    C.add_neg_cancel, cadd_zero]
              rw [h1]
        _ = C.add A1T (C.neg A2T) := by
              rw [C.add_comm A1T B1, C.add_assoc (C.neg B1) (C.neg A2T),
                  cadd_left_comm C (C.neg A2T) B1, ← C.add_assoc (C.neg B1) B1,
                  cneg_add_cancel, C.zero_add, C.add_comm]
    -- Combine Part A and Part B
    let X := C.add (C.add J1 M1) (C.neg (C.add J2 M2))
    let Y := C.add (C.add J2 M1) (C.neg (C.add J1 M2))
    calc C.add (C.add (C.add X (C.neg (C.add B1 A2T))) (C.neg (C.add Y (C.neg (C.add B2 A1T)))))
               (C.add B1 (C.neg B2))
        = C.add (C.add (C.add X (C.neg Y)) (C.add (C.neg (C.add B1 A2T)) (C.add B2 A1T)))
                (C.add B1 (C.neg B2)) := by
            rw [cneg_add C Y, cneg_neg]
            have hre : C.add (C.add X (C.neg (C.add B1 A2T))) (C.add (C.neg Y) (C.add B2 A1T)) =
                C.add (C.add X (C.neg Y)) (C.add (C.neg (C.add B1 A2T)) (C.add B2 A1T)) := by
              rw [C.add_assoc, cadd_left_comm C (C.neg (C.add B1 A2T)) (C.neg Y), ← C.add_assoc]
            rw [hre]
      _ = C.add (C.add X (C.neg Y))
                (C.add (C.add (C.neg (C.add B1 A2T)) (C.add B2 A1T)) (C.add B1 (C.neg B2))) :=
            C.add_assoc _ _ _
      _ = C.add (ctwo C (C.add J1 (C.neg J2))) (C.add A1T (C.neg A2T)) := by
            rw [hpartA, hpartB]
  rw [hjac, ctwo_add, hcurl]
  apply congrArg (C.add _)
  exact ctwo_sub C _ _

/-- Exact 2D Abelian-Higgs Bogomolny identity over ANY commutative ring with commuting derivations
`(dx, dy)` — zero decay hypotheses, zero division, both chiralities `s ∈ {+1, -1}`! -/
theorem abelian_higgs_bogomolny_identity {R : Type} (C : CommDerivRing R) (s : BSign) (F : HiggsConfig R) :
    higgsDensity4 C F =
      C.add (bogomolnySquares4 C s F)
            (C.add (cfour C (csign C s (magField C F)))
                   (cfour C (csign C s (curlCurrent C F)))) := by
  -- Step 1: Kinetic Bogomolny splitting (× 4)
  have hkin :
      cfour C (C.add (C.add (csq C (covD1Re C F)) (csq C (covD1Im C F)))
                     (C.add (csq C (covD2Re C F)) (csq C (covD2Im C F)))) =
      C.add (cfour C (C.add (csq C (csub C (covD1Re C F) (csign C s (covD2Im C F))))
                            (csq C (C.add (covD1Im C F) (csign C s (covD2Re C F))))))
            (C.add (cfour C (csign C s (curlCurrent C F)))
                   (cfour C (csign C s (C.mul (magField C F) (phiNormSq C F))))) := by
    have hsq1 :
        C.add (csq C (csub C (covD1Re C F) (csign C s (covD2Im C F))))
              (csq C (C.add (covD1Im C F) (csign C s (covD2Re C F)))) =
        csub C (C.add (C.add (csq C (covD1Re C F)) (csq C (covD1Im C F)))
                      (C.add (csq C (covD2Re C F)) (csq C (covD2Im C F))))
               (csign C s (ctwo C (csub C (C.mul (covD1Re C F) (covD2Im C F))
                                          (C.mul (covD1Im C F) (covD2Re C F))))) := by
      rw [csq_sub, csq_add, csign_sq, csign_sq, cmul_csign_right, cmul_csign_right]
      rw [← csign_ctwo, ← csign_ctwo, ctwo_sub, csign_sub]
      unfold csub
      rw [cneg_add, cneg_neg]
      let a1 := csq C (covD1Re C F)
      let a2 := csq C (covD1Im C F)
      let b1 := csq C (covD2Re C F)
      let b2 := csq C (covD2Im C F)
      let c1 := csign C s (ctwo C (C.mul (covD1Re C F) (covD2Im C F)))
      let c2 := csign C s (ctwo C (C.mul (covD1Im C F) (covD2Re C F)))
      calc C.add (C.add (C.add a1 b2) (C.neg c1)) (C.add (C.add a2 b1) c2)
          = C.add (C.add (C.add a1 b2) (C.add a2 b1)) (C.add (C.neg c1) c2) := by
              rw [C.add_assoc, cadd_left_comm C (C.neg c1) (C.add a2 b1), ← C.add_assoc]
        _ = C.add (C.add (C.add a1 a2) (C.add b1 b2)) (C.add (C.neg c1) c2) := by
              have hre : C.add (C.add a1 b2) (C.add a2 b1) = C.add (C.add a1 a2) (C.add b1 b2) := by
                rw [C.add_assoc, cadd_left_comm C b2 a2, ← C.add_assoc, C.add_comm b2 b1]
              rw [hre]
    rw [hsq1, covariant_curl_identity C F, csign_add, cfour_sub C,
        cfour_add C (csign C s (curlCurrent C F))]
    exact (csub_add_cancel C _ _).symm
  -- Step 2: Magnetic + Higgs potential Bogomolny splitting (× 4)
  have hmag :
      C.add (cfour C (csq C (magField C F))) (csq C (csub C C.one (phiNormSq C F))) =
      C.add (csq C (csub C (ctwo C (magField C F)) (csign C s (csub C C.one (phiNormSq C F)))))
            (csub C (cfour C (csign C s (magField C F)))
                    (cfour C (csign C s (C.mul (magField C F) (phiNormSq C F))))) := by
    rw [csq_sub C (ctwo C (magField C F)), csq_ctwo, csign_sq, cmul_csign_right, cmul_ctwo_left]
    have hmul : C.mul (magField C F) (csub C C.one (phiNormSq C F)) =
        csub C (magField C F) (C.mul (magField C F) (phiNormSq C F)) := by
      unfold csub; rw [C.left_distrib, C.mul_comm (magField C F) C.one, C.one_mul, cmul_neg]
    rw [hmul, ctwo_sub, csign_sub, ctwo_sub]
    unfold cfour
    rw [csign_ctwo, csign_ctwo]
    exact (csub_add_cancel C _ _).symm
  -- Step 3: Add Kinetic + Magnetic/Higgs; ± 4 s B |φ|^2 cancels identically!
  unfold higgsDensity4 bogomolnySquares4
  rw [hkin, hmag]
  let K := cfour C (C.add (csq C (csub C (covD1Re C F) (csign C s (covD2Im C F))))
                          (csq C (C.add (covD1Im C F) (csign C s (covD2Re C F)))))
  let M := csq C (csub C (ctwo C (magField C F)) (csign C s (csub C C.one (phiNormSq C F))))
  let J := cfour C (csign C s (curlCurrent C F))
  let B := cfour C (csign C s (magField C F))
  let X := cfour C (csign C s (C.mul (magField C F) (phiNormSq C F)))
  have hcancel : C.add (C.add J X) (csub C B X) = C.add B J := by
    unfold csub
    rw [C.add_assoc J X, cadd_left_comm C X B, C.add_neg_cancel, cadd_zero, C.add_comm]
  calc C.add (C.add K (C.add J X)) (C.add M (csub C B X))
      = C.add (C.add K M) (C.add (C.add J X) (csub C B X)) := by
          rw [C.add_assoc, cadd_left_comm C (C.add J X) M, ← C.add_assoc]
    _ = C.add (C.add K M) (C.add B J) := by rw [hcancel]

end AbelianHiggs

-- Non-vacuous witness of `CommDerivRing`: genuine bivariate formal power series / polynomial ring
-- `Poly2D := Nat → Nat → RatQ` (representing `RatQ[[x, y]]`) where `dx ∘ dy = dy ∘ dx ≠ 0`!

abbrev Poly2D : Type := Nat → Nat → RatQ

def poly2Zero : Poly2D := fun _ _ => 0
def poly2One : Poly2D := fun i j => if i = 0 ∧ j = 0 then 1 else 0
def poly2Add (f g : Poly2D) : Poly2D := fun i j => f i j + g i j
def poly2Neg (f : Poly2D) : Poly2D := fun i j => -f i j

def poly2Mul (f g : Poly2D) : Poly2D :=
  fun m n =>
    RatQ.finSum (fun i : Fin (m + 1) =>
      RatQ.finSum (fun j : Fin (n + 1) => f i.val j.val * g (m - i.val) (n - j.val)))

def poly2Dx (f : Poly2D) : Poly2D :=
  fun m n => RatQ.ofNat (m + 1) * f (m + 1) n

def poly2Dy (f : Poly2D) : Poly2D :=
  fun m n => RatQ.ofNat (n + 1) * f m (n + 1)

private theorem finSum_rev {n : Nat} (f : Fin (n + 1) → RatQ) :
    RatQ.finSum (fun i : Fin (n + 1) => f ⟨n - i.val, by omega⟩) = RatQ.finSum f := by
  induction n with
  | zero =>
    simp [RatQ.finSum]
  | succ m ih =>
    have hsplit : ∀ (g : Fin (m + 2) → RatQ),
        RatQ.finSum g = g ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
          RatQ.finSum (fun i : Fin (m + 1) => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      intro g
      clear ih f
      induction m with
      | zero =>
        simp [RatQ.finSum, RatQ.zero_add]
      | succ k ihk =>
        rw [RatQ.finSum_succ]
        have hprev := ihk (fun i : Fin (k + 2) => g i.castSucc)
        rw [hprev, RatQ.add_assoc]
        apply congrArg (g ⟨0, Nat.zero_lt_succ (k + 2)⟩ + ·)
        rw [RatQ.finSum_succ]
        rfl
    rw [RatQ.finSum_succ, hsplit f]
    have hlast : f ⟨m + 1 - (Fin.last (m + 1)).val, by omega⟩ = f ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
      simp [Fin.last]
    rw [hlast, RatQ.add_comm]
    apply congrArg (f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + ·)
    have hcongr :
        RatQ.finSum (fun i : Fin (m + 1) => f ⟨m + 1 - i.castSucc.val, by omega⟩) =
        RatQ.finSum (fun i : Fin (m + 1) =>
          (fun j : Fin (m + 1) => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨m - i.val, by omega⟩) := by
      apply RatQ.finSum_congr
      intro i
      have hidx : m + 1 - i.castSucc.val = (m - i.val) + 1 := by
        have := i.isLt
        simp [Fin.castSucc]
        omega
      exact congrArg f (Fin.ext hidx)
    rw [hcongr]
    exact ih (fun j : Fin (m + 1) => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private theorem finSum_triangle_swap {n : Nat} (F : Nat → Nat → RatQ) :
    RatQ.finSum (fun i : Fin (n + 1) =>
      RatQ.finSum (fun j : Fin (i.val + 1) => F j.val (i.val - j.val))) =
    RatQ.finSum (fun j : Fin (n + 1) =>
      RatQ.finSum (fun k : Fin (n - j.val + 1) => F j.val k.val)) := by
  induction n with
  | zero =>
    simp [RatQ.finSum]
  | succ m ih =>
    rw [RatQ.finSum_succ]
    have hlhs : RatQ.finSum (fun i : Fin (m + 1) =>
        RatQ.finSum (fun j : Fin (i.castSucc.val + 1) => F j.val (i.castSucc.val - j.val))) =
        RatQ.finSum (fun j : Fin (m + 1) =>
          RatQ.finSum (fun k : Fin (m - j.val + 1) => F j.val k.val)) := ih
    rw [hlhs]
    conv => rhs; rw [RatQ.finSum_succ]
    have hlast_lhs :
        RatQ.finSum (fun j : Fin ((Fin.last (m + 1)).val + 1) =>
          F j.val ((Fin.last (m + 1)).val - j.val)) =
        RatQ.finSum (fun j : Fin (m + 1) => F j.val (m + 1 - j.val)) + F (m + 1) 0 := by
      rw [RatQ.finSum_succ]
      simp [Fin.last]
    rw [hlast_lhs, ← RatQ.add_assoc]
    have hlast_rhs :
        RatQ.finSum (fun k : Fin (m + 1 - (Fin.last (m + 1)).val + 1) =>
          F (Fin.last (m + 1)).val k.val) = F (m + 1) 0 := by
      have h0 : m + 1 - (Fin.last (m + 1)).val = 0 := by simp [Fin.last]
      have hcast0 :
          RatQ.finSum (fun k : Fin (m + 1 - (Fin.last (m + 1)).val + 1) =>
            F (Fin.last (m + 1)).val k.val) =
          RatQ.finSum (fun k : Fin 1 => F (m + 1) k.val) := by
        revert h0
        generalize m + 1 - (Fin.last (m + 1)).val = a
        intro h0
        subst h0
        rfl
      rw [hcast0]
      simp [RatQ.finSum, RatQ.zero_add]
    rw [hlast_rhs]
    apply congrArg (· + F (m + 1) 0)
    rw [← RatQ.finSum_add]
    apply RatQ.finSum_congr
    intro j
    have hlen : m + 1 - j.castSucc.val = (m - j.val) + 1 := by
      have := j.isLt; simp [Fin.castSucc]; omega
    have hcast :
        RatQ.finSum (fun k : Fin (m + 1 - j.castSucc.val + 1) => F j.castSucc.val k.val) =
        RatQ.finSum (fun k : Fin ((m - j.val + 1) + 1) => F j.val k.val) := by
      revert hlen
      generalize m + 1 - j.castSucc.val = a
      intro hlen
      subst hlen
      rfl
    rw [hcast]
    conv => rhs; rw [RatQ.finSum_succ]
    have heq : m + 1 - j.val = (Fin.last (m - j.val + 1)).val := by
      have := j.isLt; simp [Fin.last]; omega
    rw [heq]
    rfl

private theorem finSum_shift_zero {m : Nat} (u : Fin (m + 2) → RatQ)
    (hu0 : u ⟨0, Nat.zero_lt_succ (m + 1)⟩ = 0) :
    RatQ.finSum u = RatQ.finSum (fun i : Fin (m + 1) => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction m with
  | zero =>
    simp only [RatQ.finSum, RatQ.zero_add]
    have h0 : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) = (Fin.last 0).castSucc := rfl
    rw [← h0, hu0, RatQ.zero_add]
    rfl
  | succ k ihk =>
    rw [RatQ.finSum_succ]
    have hp := ihk (fun j : Fin (k + 2) => u j.castSucc) hu0
    rw [hp, RatQ.finSum_succ]
    rfl

private theorem poly2Mul_comm (f g : Poly2D) : poly2Mul f g = poly2Mul g f := by
  funext m n
  unfold poly2Mul
  rw [← finSum_rev (fun i : Fin (m + 1) =>
      RatQ.finSum (fun j : Fin (n + 1) => g i.val j.val * f (m - i.val) (n - j.val)))]
  apply RatQ.finSum_congr
  intro i
  rw [← finSum_rev (fun j : Fin (n + 1) => g (m - i.val) j.val * f (m - (m - i.val)) (n - j.val))]
  apply RatQ.finSum_congr
  intro j
  have hm : m - (m - i.val) = i.val := by omega
  have hn : n - (n - j.val) = j.val := by omega
  rw [hm, hn, RatQ.mul_comm]

private theorem poly2Mul_add (f g h : Poly2D) :
    poly2Mul f (poly2Add g h) = poly2Add (poly2Mul f g) (poly2Mul f h) := by
  funext m n
  unfold poly2Mul poly2Add
  rw [← RatQ.finSum_add]
  apply RatQ.finSum_congr
  intro i
  rw [← RatQ.finSum_add]
  apply RatQ.finSum_congr
  intro j
  exact RatQ.mul_add (f i.val j.val) (g (m - i.val) (n - j.val)) (h (m - i.val) (n - j.val))

private theorem poly2One_mul (f : Poly2D) : poly2Mul poly2One f = f := by
  funext m n
  unfold poly2Mul poly2One
  have houter :
      RatQ.finSum (fun i : Fin (m + 1) =>
        RatQ.finSum (fun j : Fin (n + 1) =>
          (if i.val = 0 ∧ j.val = 0 then (1 : RatQ) else 0) * f (m - i.val) (n - j.val))) =
      RatQ.finSum (fun i : Fin (m + 1) =>
        if i = ⟨0, Nat.zero_lt_succ m⟩ then f m n else 0) := by
    apply RatQ.finSum_congr
    intro i
    by_cases hi : i = ⟨0, Nat.zero_lt_succ m⟩
    · subst hi
      simp only [↓reduceIte, Nat.sub_zero]
      have hinner :
          RatQ.finSum (fun j : Fin (n + 1) =>
            (if True ∧ j.val = 0 then (1 : RatQ) else 0) * f m (n - j.val)) =
          RatQ.finSum (fun j : Fin (n + 1) =>
            if j = ⟨0, Nat.zero_lt_succ n⟩ then f m n else 0) := by
        apply RatQ.finSum_congr
        intro j
        by_cases hj : j = ⟨0, Nat.zero_lt_succ n⟩
        · subst hj; simp [RatQ.one_mul]
        · have hv : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
          rw [ite_eq_right (fun hc => absurd hc.2 hv), ite_eq_right (fun hc => absurd hc hj), RatQ.zero_mul]
      rw [hinner]
      exact RatQ.finSum_single ⟨0, Nat.zero_lt_succ n⟩ (f m n)
    · rw [ite_eq_right (fun hc => absurd hc hi)]
      have hv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
      have hzero : RatQ.finSum (fun j : Fin (n + 1) =>
          (if i.val = 0 ∧ j.val = 0 then (1 : RatQ) else 0) * f (m - i.val) (n - j.val)) =
          RatQ.finSum (fun _ : Fin (n + 1) => (0 : RatQ)) := by
        apply RatQ.finSum_congr
        intro j
        rw [ite_eq_right (fun hc => absurd hc.1 hv), RatQ.zero_mul]
      rw [hzero]
      exact RatQ.finSum_const_zero (n + 1)
  rw [houter]
  exact RatQ.finSum_single ⟨0, Nat.zero_lt_succ m⟩ (f m n)

private theorem poly2Mul_assoc (f g h : Poly2D) :
    poly2Mul (poly2Mul f g) h = poly2Mul f (poly2Mul g h) := by
  funext m n
  unfold poly2Mul
  -- Expand LHS by pushing `* h (m - i) (n - j)` inside the inner double sum
  have hl :
      RatQ.finSum (fun i : Fin (m + 1) =>
        RatQ.finSum (fun j : Fin (n + 1) =>
          RatQ.finSum (fun a : Fin (i.val + 1) =>
            RatQ.finSum (fun b : Fin (j.val + 1) =>
              f a.val b.val * g (i.val - a.val) (j.val - b.val))) *
          h (m - i.val) (n - j.val))) =
      RatQ.finSum (fun i : Fin (m + 1) =>
        RatQ.finSum (fun a : Fin (i.val + 1) =>
          RatQ.finSum (fun j : Fin (n + 1) =>
            RatQ.finSum (fun b : Fin (j.val + 1) =>
              f a.val b.val * (g (i.val - a.val) (j.val - b.val) * h (m - i.val) (n - j.val)))))) := by
    apply RatQ.finSum_congr
    intro i
    have hpush :
        RatQ.finSum (fun j : Fin (n + 1) =>
          RatQ.finSum (fun a : Fin (i.val + 1) =>
            RatQ.finSum (fun b : Fin (j.val + 1) =>
              f a.val b.val * g (i.val - a.val) (j.val - b.val))) *
          h (m - i.val) (n - j.val)) =
        RatQ.finSum (fun j : Fin (n + 1) =>
          RatQ.finSum (fun a : Fin (i.val + 1) =>
            RatQ.finSum (fun b : Fin (j.val + 1) =>
              f a.val b.val * (g (i.val - a.val) (j.val - b.val) * h (m - i.val) (n - j.val))))) := by
      apply RatQ.finSum_congr
      intro j
      rw [← RatQ.finSum_mul_right]
      apply RatQ.finSum_congr
      intro a
      rw [← RatQ.finSum_mul_right]
      apply RatQ.finSum_congr
      intro b
      exact RatQ.mul_assoc _ _ _
    rw [hpush, RatQ.finSum_swap]
  -- Expand RHS by pushing `f a b *` inside the inner double sum
  have hr :
      RatQ.finSum (fun a : Fin (m + 1) =>
        RatQ.finSum (fun b : Fin (n + 1) =>
          f a.val b.val *
          RatQ.finSum (fun c : Fin (m - a.val + 1) =>
            RatQ.finSum (fun d : Fin (n - b.val + 1) =>
              g c.val d.val * h (m - a.val - c.val) (n - b.val - d.val))))) =
      RatQ.finSum (fun a : Fin (m + 1) =>
        RatQ.finSum (fun c : Fin (m - a.val + 1) =>
          RatQ.finSum (fun b : Fin (n + 1) =>
            RatQ.finSum (fun d : Fin (n - b.val + 1) =>
              f a.val b.val * (g c.val d.val * h (m - a.val - c.val) (n - b.val - d.val)))))) := by
    apply RatQ.finSum_congr
    intro a
    have hpush :
        RatQ.finSum (fun b : Fin (n + 1) =>
          f a.val b.val *
          RatQ.finSum (fun c : Fin (m - a.val + 1) =>
            RatQ.finSum (fun d : Fin (n - b.val + 1) =>
              g c.val d.val * h (m - a.val - c.val) (n - b.val - d.val)))) =
        RatQ.finSum (fun b : Fin (n + 1) =>
          RatQ.finSum (fun c : Fin (m - a.val + 1) =>
            RatQ.finSum (fun d : Fin (n - b.val + 1) =>
              f a.val b.val * (g c.val d.val * h (m - a.val - c.val) (n - b.val - d.val))))) := by
      apply RatQ.finSum_congr
      intro b
      rw [← RatQ.finSum_mul_left]
      apply RatQ.finSum_congr
      intro c
      rw [← RatQ.finSum_mul_left]
    rw [hpush, RatQ.finSum_swap]
  rw [hl, hr]
  -- Swap outer (i, a) triangle to (a, c)
  have houter := finSum_triangle_swap (n := m) (fun a c =>
    RatQ.finSum (fun b : Fin (n + 1) =>
      RatQ.finSum (fun d : Fin (n - b.val + 1) =>
        f a b.val * (g c d.val * h (m - a - c) (n - b.val - d.val)))))
  rw [← houter]
  apply RatQ.finSum_congr
  intro i
  apply RatQ.finSum_congr
  intro a
  -- Swap inner (j, b) triangle to (b, d)
  have hinner := finSum_triangle_swap (n := n) (fun b d =>
    f a.val b * (g (i.val - a.val) d * h (m - a.val - (i.val - a.val)) (n - b - d)))
  rw [← hinner]
  apply RatQ.finSum_congr
  intro j
  apply RatQ.finSum_congr
  intro b
  have hm : m - a.val - (i.val - a.val) = m - i.val := by
    have hi := i.isLt; have ha := a.isLt; omega
  have hn : n - b.val - (j.val - b.val) = n - j.val := by
    have hj := j.isLt; have hb := b.isLt; omega
  rw [hm, hn]

private theorem poly2Dx_mul (f g : Poly2D) :
    poly2Dx (poly2Mul f g) = poly2Add (poly2Mul (poly2Dx f) g) (poly2Mul f (poly2Dx g)) := by
  funext m n
  unfold poly2Dx poly2Mul poly2Add
  rw [← RatQ.finSum_mul_left]
  have hdecomp :
      RatQ.finSum (fun i : Fin (m + 2) =>
        RatQ.ofNat (m + 1) *
          RatQ.finSum (fun j : Fin (n + 1) => f i.val j.val * g (m + 1 - i.val) (n - j.val))) =
      RatQ.finSum (fun i : Fin (m + 2) =>
        RatQ.ofNat i.val *
          RatQ.finSum (fun j : Fin (n + 1) => f i.val j.val * g (m + 1 - i.val) (n - j.val))) +
      RatQ.finSum (fun i : Fin (m + 2) =>
        RatQ.ofNat (m + 1 - i.val) *
          RatQ.finSum (fun j : Fin (n + 1) => f i.val j.val * g (m + 1 - i.val) (n - j.val))) := by
    rw [← RatQ.finSum_add]
    apply RatQ.finSum_congr
    intro i
    have hsum : m + 1 = i.val + (m + 1 - i.val) := by have := i.isLt; omega
    have hadd_i : RatQ.ofNat (m + 1) = RatQ.ofNat i.val + RatQ.ofNat (m + 1 - i.val) := by
      rw [← RatQ.ofNat_add, ← hsum]
    rw [hadd_i, RatQ.add_mul]
  rw [hdecomp]
  have hfirst :
      RatQ.finSum (fun i : Fin (m + 2) =>
        RatQ.ofNat i.val *
          RatQ.finSum (fun j : Fin (n + 1) => f i.val j.val * g (m + 1 - i.val) (n - j.val))) =
      RatQ.finSum (fun i : Fin (m + 1) =>
        RatQ.finSum (fun j : Fin (n + 1) =>
          (RatQ.ofNat (i.val + 1) * f (i.val + 1) j.val) * g (m - i.val) (n - j.val))) := by
    have hz0 : RatQ.ofNat 0 *
        RatQ.finSum (fun j : Fin (n + 1) => f 0 j.val * g (m + 1 - 0) (n - j.val)) = 0 := by
      rw [show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul]
    rw [finSum_shift_zero _ hz0]
    apply RatQ.finSum_congr
    intro i
    rw [← RatQ.finSum_mul_left]
    apply RatQ.finSum_congr
    intro j
    have hidx : m + 1 - (i.val + 1) = m - i.val := by omega
    rw [hidx, RatQ.mul_assoc]
  have hsecond :
      RatQ.finSum (fun i : Fin (m + 2) =>
        RatQ.ofNat (m + 1 - i.val) *
          RatQ.finSum (fun j : Fin (n + 1) => f i.val j.val * g (m + 1 - i.val) (n - j.val))) =
      RatQ.finSum (fun i : Fin (m + 1) =>
        RatQ.finSum (fun j : Fin (n + 1) =>
          f i.val j.val * (RatQ.ofNat (m - i.val + 1) * g (m - i.val + 1) (n - j.val)))) := by
    rw [RatQ.finSum_succ]
    have hlast : RatQ.ofNat (m + 1 - (Fin.last (m + 1)).val) *
        RatQ.finSum (fun j : Fin (n + 1) =>
          f (Fin.last (m + 1)).val j.val * g (m + 1 - (Fin.last (m + 1)).val) (n - j.val)) = 0 := by
      have h0 : m + 1 - (Fin.last (m + 1)).val = 0 := by simp [Fin.last]
      rw [h0, show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul]
    rw [hlast, RatQ.add_zero]
    apply RatQ.finSum_congr
    intro i
    rw [← RatQ.finSum_mul_left]
    apply RatQ.finSum_congr
    intro j
    have hidx : m + 1 - i.castSucc.val = m - i.val + 1 := by
      have := i.isLt; simp [Fin.castSucc]; omega
    rw [hidx, RatQ.mul_left_comm]
    rfl
  rw [hfirst, hsecond]

private theorem poly2Dy_mul (f g : Poly2D) :
    poly2Dy (poly2Mul f g) = poly2Add (poly2Mul (poly2Dy f) g) (poly2Mul f (poly2Dy g)) := by
  funext m n
  unfold poly2Dy poly2Mul poly2Add
  rw [← RatQ.finSum_mul_left, ← RatQ.finSum_add]
  apply RatQ.finSum_congr
  intro i
  rw [← RatQ.finSum_mul_left]
  have hdecomp :
      RatQ.finSum (fun j : Fin (n + 2) =>
        RatQ.ofNat (n + 1) * (f i.val j.val * g (m - i.val) (n + 1 - j.val))) =
      RatQ.finSum (fun j : Fin (n + 2) =>
        RatQ.ofNat j.val * (f i.val j.val * g (m - i.val) (n + 1 - j.val))) +
      RatQ.finSum (fun j : Fin (n + 2) =>
        RatQ.ofNat (n + 1 - j.val) * (f i.val j.val * g (m - i.val) (n + 1 - j.val))) := by
    rw [← RatQ.finSum_add]
    apply RatQ.finSum_congr
    intro j
    have hsum : n + 1 = j.val + (n + 1 - j.val) := by have := j.isLt; omega
    have hadd_j : RatQ.ofNat (n + 1) = RatQ.ofNat j.val + RatQ.ofNat (n + 1 - j.val) := by
      rw [← RatQ.ofNat_add, ← hsum]
    rw [hadd_j, RatQ.add_mul]
  rw [hdecomp]
  have hfirst :
      RatQ.finSum (fun j : Fin (n + 2) =>
        RatQ.ofNat j.val * (f i.val j.val * g (m - i.val) (n + 1 - j.val))) =
      RatQ.finSum (fun j : Fin (n + 1) =>
        (RatQ.ofNat (j.val + 1) * f i.val (j.val + 1)) * g (m - i.val) (n - j.val)) := by
    have hz0 : RatQ.ofNat 0 * (f i.val 0 * g (m - i.val) (n + 1 - 0)) = 0 := by
      rw [show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul]
    rw [finSum_shift_zero _ hz0]
    apply RatQ.finSum_congr
    intro j
    have hidx : n + 1 - (j.val + 1) = n - j.val := by omega
    rw [hidx, RatQ.mul_assoc]
  have hsecond :
      RatQ.finSum (fun j : Fin (n + 2) =>
        RatQ.ofNat (n + 1 - j.val) * (f i.val j.val * g (m - i.val) (n + 1 - j.val))) =
      RatQ.finSum (fun j : Fin (n + 1) =>
        f i.val j.val * (RatQ.ofNat (n - j.val + 1) * g (m - i.val) (n - j.val + 1))) := by
    rw [RatQ.finSum_succ]
    have hlast : RatQ.ofNat (n + 1 - (Fin.last (n + 1)).val) *
        (f i.val (Fin.last (n + 1)).val * g (m - i.val) (n + 1 - (Fin.last (n + 1)).val)) = 0 := by
      have h0 : n + 1 - (Fin.last (n + 1)).val = 0 := by simp [Fin.last]
      rw [h0, show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul]
    rw [hlast, RatQ.add_zero]
    apply RatQ.finSum_congr
    intro j
    have hidx : n + 1 - j.castSucc.val = n - j.val + 1 := by
      have := j.isLt; simp [Fin.castSucc]; omega
    rw [hidx, RatQ.mul_left_comm]
    rfl
  rw [hfirst, hsecond]

/-- Genuine bivariate `CommDerivRing` on `Poly2D := Nat → Nat → RatQ` (`RatQ[[x, y]]`),
where partial derivations `dx` and `dy` commute AND have non-trivial mixed partials `dx ∘ dy ≠ 0`! -/
def poly2DerivRing : CommDerivRing Poly2D where
  zero := poly2Zero
  one := poly2One
  add := poly2Add
  neg := poly2Neg
  mul := poly2Mul
  add_assoc := fun a b c => funext fun m => funext fun n => RatQ.add_assoc (a m n) (b m n) (c m n)
  add_comm := fun a b => funext fun m => funext fun n => RatQ.add_comm (a m n) (b m n)
  zero_add := fun a => funext fun m => funext fun n => RatQ.zero_add (a m n)
  add_neg_cancel := fun a => funext fun m => funext fun n => RatQ.add_neg_cancel (a m n)
  mul_assoc := poly2Mul_assoc
  mul_comm := poly2Mul_comm
  one_mul := poly2One_mul
  left_distrib := poly2Mul_add
  dx := poly2Dx
  dy := poly2Dy
  dx_add := fun _ _ => funext fun _ => funext fun _ => RatQ.mul_add _ _ _
  dx_neg := fun _ => funext fun _ => funext fun _ => RatQ.mul_neg _ _
  dx_mul := poly2Dx_mul
  dy_add := fun _ _ => funext fun _ => funext fun _ => RatQ.mul_add _ _ _
  dy_neg := fun _ => funext fun _ => funext fun _ => RatQ.mul_neg _ _
  dy_mul := poly2Dy_mul
  dx_dy_comm := fun _ => funext fun _ => funext fun _ => RatQ.mul_left_comm _ _ _

def poly2X : Poly2D := fun m n => if m = 1 ∧ n = 0 then 1 else 0
def poly2Y : Poly2D := fun m n => if m = 0 ∧ n = 1 then 1 else 0
def poly2XY : Poly2D := fun m n => if m = 1 ∧ n = 1 then 1 else 0

/-- Non-vacuous witness of a genuine bivariate 2D Abelian-Higgs configuration in `poly2DerivRing`:
proves non-zero commuting mixed partial `dx (dy phi1) = dy (dx phi1) ≠ 0`, non-zero magnetic
field `B ≠ 0`, all four covariant derivative components non-zero (`covD1Re, covD1Im, covD2Re,
covD2Im ≠ 0`), non-zero scalar potential `1 - |φ|^2 ≠ 0`, non-zero `curlCurrent ≠ 0`, AND
exact algebraic Bogomolny identity for BOTH chiralities `.pos` and `.neg`! -/
theorem witness_abelian_higgs_nontrivial :
    let F : HiggsConfig Poly2D :=
      ⟨poly2XY, poly2X, poly2Y, poly2Add poly2X poly2X⟩
    poly2DerivRing.dx (poly2DerivRing.dy F.phi1) = poly2DerivRing.dy (poly2DerivRing.dx F.phi1) ∧
    poly2DerivRing.dx (poly2DerivRing.dy F.phi1) ≠ poly2DerivRing.zero ∧
    magField poly2DerivRing F ≠ poly2DerivRing.zero ∧
    covD1Re poly2DerivRing F ≠ poly2DerivRing.zero ∧
    covD1Im poly2DerivRing F ≠ poly2DerivRing.zero ∧
    covD2Re poly2DerivRing F ≠ poly2DerivRing.zero ∧
    covD2Im poly2DerivRing F ≠ poly2DerivRing.zero ∧
    csub poly2DerivRing poly2DerivRing.one (phiNormSq poly2DerivRing F) ≠ poly2DerivRing.zero ∧
    curlCurrent poly2DerivRing F ≠ poly2DerivRing.zero ∧
    higgsDensity4 poly2DerivRing F =
      poly2DerivRing.add (bogomolnySquares4 poly2DerivRing .pos F)
        (poly2DerivRing.add
          (cfour poly2DerivRing (csign poly2DerivRing .pos (magField poly2DerivRing F)))
          (cfour poly2DerivRing (csign poly2DerivRing .pos (curlCurrent poly2DerivRing F)))) ∧
    higgsDensity4 poly2DerivRing F =
      poly2DerivRing.add (bogomolnySquares4 poly2DerivRing .neg F)
        (poly2DerivRing.add
          (cfour poly2DerivRing (csign poly2DerivRing .neg (magField poly2DerivRing F)))
          (cfour poly2DerivRing (csign poly2DerivRing .neg (curlCurrent poly2DerivRing F)))) := by
  intro F
  refine ⟨poly2DerivRing.dx_dy_comm F.phi1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          abelian_higgs_bogomolny_identity poly2DerivRing .pos F,
          abelian_higgs_bogomolny_identity poly2DerivRing .neg F⟩
  · intro h
    have h00 : poly2DerivRing.dx (poly2DerivRing.dy F.phi1) 0 0 = 0 := congrFun (congrFun h 0) 0
    have hval : poly2DerivRing.dx (poly2DerivRing.dy F.phi1) 0 0 = 1 := by decide
    rw [hval] at h00; exact RatQ.one_ne_zero h00
  · intro h
    have h00 : magField poly2DerivRing F 0 0 = 0 := congrFun (congrFun h 0) 0
    have hval : magField poly2DerivRing F 0 0 = 1 := by decide
    rw [hval] at h00; exact RatQ.one_ne_zero h00
  · intro h
    have h01 : covD1Re poly2DerivRing F 0 1 = 0 := congrFun (congrFun h 0) 1
    have hval : covD1Re poly2DerivRing F 0 1 = 1 := by decide
    rw [hval] at h01; exact RatQ.one_ne_zero h01
  · intro h
    have h00 : covD1Im poly2DerivRing F 0 0 = 0 := congrFun (congrFun h 0) 0
    have hval : covD1Im poly2DerivRing F 0 0 = 1 := by decide
    rw [hval] at h00; exact RatQ.one_ne_zero h00
  · intro h
    have h10 : covD2Re poly2DerivRing F 1 0 = 0 := congrFun (congrFun h 1) 0
    have hval : covD2Re poly2DerivRing F 1 0 = 1 := by decide
    rw [hval] at h10; exact RatQ.one_ne_zero h10
  · intro h
    have h21 : covD2Im poly2DerivRing F 2 1 = 0 := congrFun (congrFun h 2) 1
    have hval : covD2Im poly2DerivRing F 2 1 = RatQ.ofInt (-2) := by decide
    rw [hval] at h21
    exact absurd h21 (by decide)
  · intro h
    have h00 : csub poly2DerivRing poly2DerivRing.one (phiNormSq poly2DerivRing F) 0 0 = 0 :=
      congrFun (congrFun h 0) 0
    have hval : csub poly2DerivRing poly2DerivRing.one (phiNormSq poly2DerivRing F) 0 0 = 1 := by decide
    rw [hval] at h00; exact RatQ.one_ne_zero h00
  · intro h
    have h10 : curlCurrent poly2DerivRing F 1 0 = 0 := congrFun (congrFun h 1) 0
    have hval : curlCurrent poly2DerivRing F 1 0 = RatQ.ofInt (-2) := by decide
    rw [hval] at h10
    exact absurd h10 (by decide)

end Bogomolny
end PhysicsPack
