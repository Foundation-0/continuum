/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The ContinuumCore Authors

ContinuumCore/ContinuumBridge.lean
The `ContinuumTower` interface: projective towers of rational interval observables.
Each tower declares an observer category and a limit regime, and carries a machine-checked
certificate of what that regime means. The file also contains:
* a formal model of the two-tier import policy (`ImportGraph`). It is a model only;
  the real import rule is enforced by the Python gate against the actual `import` lines;
* algebraic obstructions (no rational root of x^2 - x - 1 or 4x^2 - 2x - 1);
* a 2-mode Plücker/Lagrange sum-of-squares identity;
* exact multi-step two-block Markov lumpability for a 4-state chain;
* concrete towers and a semantic coverage theorem.

Axioms used: propext and Quot.sound only.
-/

import ContinuumCore.RatQ
import ContinuumCore.ConstructiveReal
import ContinuumCore.SinEnclosure

namespace ContinuumCore.ContinuumBridge

open ContinuumCore
open ContinuumCore.ConstructiveReal

/-! ### Part 1: Observer categories, limit regimes and `ContinuumTower` -/

/-- Observer category tag. Distinct categories are never identified. -/
inductive ObserverCategory where
  | sphericalPeriodRing    -- pi-period ring: Steklov couplings, spherical designs
  | kreinQ                 -- indefinite real symmetric (Krein) Schur forms
  | ptKreinQI              -- complex Hermitian / pseudo-Hermitian forms over Q(i)
  | ultrametricTreeRG      -- p-adic Bruhat-Tits trees and jet towers
  | operationalSemiring    -- positive monoidal / operational semirings
  | quotientMarkovBoltz    -- lumpable Markov / Boltzmann quotients
  | metaReductionGraph     -- axiom-profile reduction graph
  deriving DecidableEq, Repr

/-- Limit classification of a projective tower. -/
inductive LimitRegime where
  | exactFixedPoint        -- constant across all scales
  | constructiveCauchy     -- converges with an explicit computable modulus
  | criticalPinchCollapse  -- unbounded: no finite limit exists
  | algebraicObstruction   -- brackets an algebraic number with no rational value
  deriving DecidableEq, Repr

/-- Monic integer quadratic x^2 - b x - c, evaluated in RatQ. -/
def quadEval (b c : Int) (x : RatQ) : RatQ := x * x - RatQ.ofInt b * x - RatQ.ofInt c

/-- Machine-checked meaning of each limit regime, carried by every tower. -/
abbrev RegimeCertificate (regime : LimitRegime) (State : Nat → Type)
    (obs : ∀ n, State n → RatInterval) (towerTarget : Option RegReal) : Prop :=
  match regime with
  | .exactFixedPoint => ∃ c : RatQ, ∀ n (s : State n), obs n s = RatInterval.point c
  | .constructiveCauchy => ∃ L : RegReal, towerTarget = some L
  | .criticalPinchCollapse => towerTarget = none ∧
      ∀ B : RatQ, ∃ n0 : Nat, ∀ n, n0 ≤ n → ∀ s : State n, B ≤ (obs n s).lo
  | .algebraicObstruction => towerTarget = none ∧ ∃ b c : Int,
      (∀ q : RatQ, quadEval b c q ≠ 0) ∧
      ∀ n (s : State n), quadEval b c (obs n s).lo ≤ 0 ∧ 0 ≤ quadEval b c (obs n s).hi

/-- Projective tower of rational interval observables with a certified limit regime. -/
structure ContinuumTower where
  category     : ObserverCategory
  regime       : LimitRegime
  State        : Nat → Type
  proj         : ∀ n, State (n + 1) → State n
  obs          : ∀ n, State n → RatInterval
  defect       : ∀ n, State n → RatQ
  defectNonneg : ∀ n s, RatQ.le RatQ.zero (defect n s)
  towerTarget  : Option RegReal
  limitProof   : ∀ (L : RegReal), towerTarget = some L →
                   ∀ (traj : (n : Nat) → State n), (∀ n, proj n (traj (n + 1)) = traj n) →
                   ∀ (eps : RatQ), RatQ.lt RatQ.zero eps →
                     ∃ N0 : Nat, ∀ n, N0 ≤ n → ∀ k, N0 ≤ k →
                       RatQ.le (RatQ.abs (RatQ.sub (obs n (traj n)).lo (L.approx k))) eps ∧
                       RatQ.le (RatQ.abs (RatQ.sub (obs n (traj n)).hi (L.approx k))) eps
  regimeCert   : RegimeCertificate regime State obs towerTarget

/-- A coherent projective trajectory through a ContinuumTower. -/
def IsProjectiveTraj (T : ContinuumTower) (traj : (n : Nat) → T.State n) : Prop :=
  ∀ n : Nat, T.proj n (traj (n + 1)) = traj n

/-- A projective trajectory converges to a RegReal L iff both interval endpoints converge to L. -/
def TrajConvergesTo (T : ContinuumTower) (traj : (n : Nat) → T.State n) (L : RegReal) : Prop :=
  ∀ eps : RatQ, RatQ.lt RatQ.zero eps →
    ∃ N0 : Nat, ∀ n, N0 ≤ n → ∀ k, N0 ≤ k →
      RatQ.le (RatQ.abs (RatQ.sub (T.obs n (traj n)).lo (L.approx k))) eps ∧
      RatQ.le (RatQ.abs (RatQ.sub (T.obs n (traj n)).hi (L.approx k))) eps

/-- Uniqueness of constructive continuum limits along any coherent projective trajectory. -/
theorem tower_limit_unique (T : ContinuumTower) (traj : (n : Nat) → T.State n)
    (L1 L2 : RegReal)
    (h1 : TrajConvergesTo T traj L1) (h2 : TrajConvergesTo T traj L2) :
    RegReal.equiv L1 L2 := by
  apply RegReal.equiv_of_forall_eps
  intro eps heps
  have hhalf_pos : (0 : RatQ) < eps / RatQ.ofNat 2 := RatQ.div_pos heps (by decide)
  obtain ⟨N1, hN1⟩ := h1 (eps / RatQ.ofNat 2) hhalf_pos
  obtain ⟨N2, hN2⟩ := h2 (eps / RatQ.ofNat 2) hhalf_pos
  let N := Nat.max N1 N2
  refine ⟨N, ?_⟩
  intro m hm
  have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left N1 N2) hm
  have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right N1 N2) hm
  have ha := (hN1 m hm1 m hm1).1
  have hb := (hN2 m hm2 m hm2).1
  have htri := RatQ.abs_sub_le (L1.approx m) (T.obs m (traj m)).lo (L2.approx m)
  rw [RatQ.abs_sub_comm (L1.approx m) ((T.obs m (traj m)).lo)] at htri
  have hsum : RatQ.abs ((T.obs m (traj m)).lo - L1.approx m) +
      RatQ.abs ((T.obs m (traj m)).lo - L2.approx m) ≤ eps / RatQ.ofNat 2 + eps / RatQ.ofNat 2 :=
    RatQ.add_le_add ha hb
  have hhalf_sum : eps / RatQ.ofNat 2 + eps / RatQ.ofNat 2 = eps := by
    rw [RatQ.div_add_div_same]
    have h2 : eps + eps = eps * RatQ.ofNat 2 := by
      have : (RatQ.ofNat 2 : RatQ) = 1 + 1 := by decide
      rw [this, RatQ.mul_add, RatQ.mul_one]
    rw [h2, RatQ.mul_div_cancel (by decide : (RatQ.ofNat 2 : RatQ) ≠ 0)]
  rw [hhalf_sum] at hsum
  exact RatQ.le_trans htri hsum

/-- Any convergent ContinuumTower trajectory has asymptotically vanishing interval width. -/
theorem tower_target_width_vanishes (T : ContinuumTower) (L : RegReal)
    (hT : T.towerTarget = some L) (traj : (n : Nat) → T.State n)
    (htraj : IsProjectiveTraj T traj)
    (eps : RatQ) (heps : RatQ.lt RatQ.zero eps) :
    ∃ N0 : Nat, ∀ n, N0 ≤ n → (T.obs n (traj n)).width ≤ eps := by
  have hhalf_pos : (0 : RatQ) < eps / RatQ.ofNat 2 := RatQ.div_pos heps (by decide)
  obtain ⟨N0, hN0⟩ := T.limitProof L hT traj htraj (eps / RatQ.ofNat 2) hhalf_pos
  refine ⟨N0, ?_⟩
  intro n hn
  have ⟨hlo, hhi⟩ := hN0 n hn n hn
  have hvalid := (T.obs n (traj n)).valid
  have hw : (T.obs n (traj n)).width =
      RatQ.abs ((T.obs n (traj n)).hi - (T.obs n (traj n)).lo) :=
    (RatQ.abs_sub_of_le hvalid).symm
  rw [hw]
  have htri := RatQ.abs_sub_le (T.obs n (traj n)).hi (L.approx n) (T.obs n (traj n)).lo
  rw [RatQ.abs_sub_comm (L.approx n)] at htri
  have hsum := RatQ.add_le_add hhi hlo
  have hhalf_sum : eps / RatQ.ofNat 2 + eps / RatQ.ofNat 2 = eps := by
    rw [RatQ.div_add_div_same]
    have h2 : eps + eps = eps * RatQ.ofNat 2 := by
      have : (RatQ.ofNat 2 : RatQ) = 1 + 1 := by decide
      rw [this, RatQ.mul_add, RatQ.mul_one]
    rw [h2, RatQ.mul_div_cancel (by decide : (RatQ.ofNat 2 : RatQ) ≠ 0)]
  rw [hhalf_sum] at hsum
  exact RatQ.le_trans htri hsum

/-- Distinct observer categories are provably unequal. -/
theorem observerCategory_disjoint :
    ObserverCategory.sphericalPeriodRing ≠ ObserverCategory.ultrametricTreeRG ∧
    ObserverCategory.ptKreinQI ≠ ObserverCategory.quotientMarkovBoltz ∧
    ObserverCategory.kreinQ ≠ ObserverCategory.ptKreinQI ∧
    ObserverCategory.operationalSemiring ≠ ObserverCategory.metaReductionGraph := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Generic builder: any scale-invariant constant rational observable yields an exactFixedPoint tower. -/
def exactFixedPointTower (cat : ObserverCategory) (c : RatQ) : ContinuumTower where
  category := cat
  regime := .exactFixedPoint
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun _ _ => RatInterval.point c
  defect := fun _ _ => 0
  defectNonneg := fun _ _ => RatQ.le_refl 0
  towerTarget := some (RegReal.ofRat c)
  limitProof := fun L hL _ _ eps heps => by
    cases hL
    refine ⟨0, ?_⟩
    intro _ _ _ _
    change RatQ.abs (c - c) ≤ eps ∧ RatQ.abs (c - c) ≤ eps
    rw [RatQ.sub_self, RatQ.abs_zero]
    exact ⟨RatQ.le_of_lt heps, RatQ.le_of_lt heps⟩
  regimeCert := ⟨c, fun _ _ => rfl⟩

/-- Generic builder: any NestedTower yields a constructiveCauchy ContinuumTower. -/
def nestedIntervalTower (cat : ObserverCategory) (T : NestedTower) : ContinuumTower where
  category := cat
  regime := .constructiveCauchy
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun n _ => T.iv n
  defect := fun n _ => (T.iv n).width
  defectNonneg := fun n _ => (T.iv n).width_nonneg
  towerTarget := some T.toRegReal
  limitProof := fun L hL _ _ eps heps => by
    cases hL
    let M := RatQ.ceilNat (RatQ.ofNat 3 / eps) + 1
    refine ⟨M, ?_⟩
    intro n hn k hk
    change RatQ.abs ((T.iv n).lo - (T.iv k).lo) ≤ eps ∧
           RatQ.abs ((T.iv n).hi - (T.iv k).lo) ≤ eps
    have hinv : ∀ m : Nat, M ≤ m → RatQ.invNat m ≤ eps / RatQ.ofNat 3 := by
      intro m hm
      have h3e : RatQ.ofNat 3 / eps ≤ RatQ.ofNat m :=
        RatQ.le_trans (RatQ.ceilNat_ge _) (RatQ.ofNat_le_ofNat (by omega))
      have hmul : RatQ.ofNat 3 ≤ RatQ.ofNat m * eps := (RatQ.div_le_iff heps).mp h3e
      have hmpos : (0 : RatQ) < RatQ.ofNat m := RatQ.ofNat_pos (by omega)
      have h1 : RatQ.ofNat 3 / RatQ.ofNat m ≤ eps := by
        rw [RatQ.div_le_iff hmpos]; rwa [RatQ.mul_comm]
      have h2 : RatQ.invNat m = (RatQ.ofNat 3 / RatQ.ofNat m) / RatQ.ofNat 3 := by
        unfold RatQ.invNat
        have h3ne : (RatQ.ofNat 3 : RatQ) ≠ 0 := by decide
        change RatQ.inv (RatQ.ofNat m) = (RatQ.ofNat 3 * RatQ.inv (RatQ.ofNat m)) * RatQ.inv (RatQ.ofNat 3)
        rw [RatQ.mul_comm (RatQ.ofNat 3), RatQ.mul_assoc, RatQ.mul_inv_cancel h3ne, RatQ.mul_one]
      rw [h2]
      exact RatQ.div_le_div_of_nonneg_right h1 (by decide)
    have hnge : M ≤ n + 1 := by omega
    have hkge : M ≤ k + 1 := by omega
    have hn_le := hinv (n + 1) hnge
    have hk_le := hinv (k + 1) hkge
    have hlo : RatQ.abs ((T.iv n).lo - (T.iv k).lo) ≤ eps := by
      have hreg := T.toRegReal.regular n k
      have hsum : RatQ.invNat (n + 1) + RatQ.invNat (k + 1) ≤ eps := by
        have hs := RatQ.add_le_add hn_le hk_le
        have h23 : eps / RatQ.ofNat 3 + eps / RatQ.ofNat 3 ≤ eps := by
          rw [RatQ.div_add_div_same]
          have h2 : eps + eps = RatQ.ofNat 2 * eps := by
            have : (RatQ.ofNat 2 : RatQ) = 1 + 1 := by decide
            rw [this, RatQ.add_mul, RatQ.one_mul]
          rw [h2, ← RatQ.div_mul_eq_mul_div]
          have h23le : RatQ.ofNat 2 / RatQ.ofNat 3 ≤ 1 := by decide
          have := RatQ.mul_le_mul_of_nonneg_right h23le (RatQ.le_of_lt heps)
          rwa [RatQ.one_mul] at this
        exact RatQ.le_trans hs h23
      exact RatQ.le_trans hreg hsum
    have hhi : RatQ.abs ((T.iv n).hi - (T.iv k).lo) ≤ eps := by
      have htri := RatQ.abs_sub_le (T.iv n).hi (T.iv n).lo (T.iv k).lo
      rw [RatQ.abs_sub_of_le (T.iv n).valid] at htri
      have hw : (T.iv n).hi - (T.iv n).lo ≤ RatQ.invNat (n + 1) := T.rate n
      have hreg := T.toRegReal.regular n k
      have h3sum : RatQ.invNat (n + 1) + (RatQ.invNat (n + 1) + RatQ.invNat (k + 1)) ≤ eps := by
        have hs := RatQ.add_le_add hn_le (RatQ.add_le_add hn_le hk_le)
        have h33 : eps / RatQ.ofNat 3 + (eps / RatQ.ofNat 3 + eps / RatQ.ofNat 3) = eps := by
          rw [RatQ.div_add_div_same, RatQ.div_add_div_same]
          have h3 : eps + (eps + eps) = eps * RatQ.ofNat 3 := by
            have : (RatQ.ofNat 3 : RatQ) = 1 + (1 + 1) := by decide
            rw [this, RatQ.mul_add, RatQ.mul_add, RatQ.mul_one]
          rw [h3, RatQ.mul_div_cancel (by decide : (RatQ.ofNat 3 : RatQ) ≠ 0)]
        rwa [h33] at hs
      exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add hw hreg)) h3sum
    exact ⟨hlo, hhi⟩
  regimeCert := ⟨_, rfl⟩

/-! ### Part 2: Axiom-tier classification and the two-tier import policy -/

/-- Axiom-kind tags used to classify a declaration's axiom profile. -/
inductive AxiomKind where
  | propextKind
  | quotSoundKind
  | classicalChoiceKind
  | unsoundHoleKind
  | kernelReduceBoolKind
  | compilerTrustKind
  | customAxiom (tag : String)
  deriving DecidableEq, Repr

/-- Three-level certification lattice: Tier0 < Tier1 < Rejected. -/
inductive AxiomTier where
  | Tier0_PureConstructive
  | Tier1_Classical
  | Rejected_Unsound
  deriving DecidableEq, Repr

def tierRank : AxiomTier → Nat
  | .Tier0_PureConstructive => 0
  | .Tier1_Classical => 1
  | .Rejected_Unsound => 2

def tierLe (t1 t2 : AxiomTier) : Prop := tierRank t1 ≤ tierRank t2

instance (t1 t2 : AxiomTier) : Decidable (tierLe t1 t2) :=
  inferInstanceAs (Decidable (tierRank t1 ≤ tierRank t2))

def tierJoin (t1 t2 : AxiomTier) : AxiomTier :=
  if tierRank t1 ≤ tierRank t2 then t2 else t1

theorem tierLe_refl (t : AxiomTier) : tierLe t t := Nat.le_refl _

theorem tierLe_trans {t1 t2 t3 : AxiomTier} (h1 : tierLe t1 t2) (h2 : tierLe t2 t3) :
    tierLe t1 t3 := Nat.le_trans h1 h2

theorem tierLe_antisymm {t1 t2 : AxiomTier} (h1 : tierLe t1 t2) (h2 : tierLe t2 t1) :
    t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [tierLe, tierRank] at h1 h2 ⊢

theorem tierJoin_comm (t1 t2 : AxiomTier) : tierJoin t1 t2 = tierJoin t2 t1 := by
  cases t1 <;> cases t2 <;> rfl

theorem tierJoin_assoc (t1 t2 t3 : AxiomTier) :
    tierJoin (tierJoin t1 t2) t3 = tierJoin t1 (tierJoin t2 t3) := by
  cases t1 <;> cases t2 <;> cases t3 <;> rfl

theorem tierJoin_le_iff (t1 t2 u : AxiomTier) :
    tierLe (tierJoin t1 t2) u ↔ tierLe t1 u ∧ tierLe t2 u := by
  cases t1 <;> cases t2 <;> cases u <;> decide

theorem tierJoin_mono {a1 a2 b1 b2 : AxiomTier} (ha : tierLe a1 a2) (hb : tierLe b1 b2) :
    tierLe (tierJoin a1 b1) (tierJoin a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [tierLe, tierRank, tierJoin] at ha hb ⊢

def classifyAxiom : AxiomKind → AxiomTier
  | .propextKind => .Tier0_PureConstructive
  | .quotSoundKind => .Tier0_PureConstructive
  | .classicalChoiceKind => .Tier1_Classical
  | .unsoundHoleKind => .Rejected_Unsound
  | .kernelReduceBoolKind => .Rejected_Unsound
  | .compilerTrustKind => .Rejected_Unsound
  | .customAxiom _ => .Rejected_Unsound

def classifyProfile : List AxiomKind → AxiomTier
  | [] => .Tier0_PureConstructive
  | a :: rest => tierJoin (classifyAxiom a) (classifyProfile rest)

theorem classifyProfile_tier0_iff (axs : List AxiomKind) :
    classifyProfile axs = .Tier0_PureConstructive ↔
    ∀ a ∈ axs, a = .propextKind ∨ a = .quotSoundKind := by
  induction axs with
  | nil =>
    constructor
    · intro _ a ha; cases ha
    · intro _; rfl
  | cons x rest ih =>
    simp only [classifyProfile]
    constructor
    · intro h a ha
      have hle : tierLe (tierJoin (classifyAxiom x) (classifyProfile rest)) .Tier0_PureConstructive := by
        rw [h]; exact tierLe_refl _
      have ⟨hx, hr⟩ := (tierJoin_le_iff _ _ _).mp hle
      have hx0 : classifyAxiom x = .Tier0_PureConstructive :=
        tierLe_antisymm hx (by cases classifyAxiom x <;> decide)
      have hr0 : classifyProfile rest = .Tier0_PureConstructive :=
        tierLe_antisymm hr (by cases classifyProfile rest <;> decide)
      cases ha with
      | head =>
        cases x <;> simp [classifyAxiom] at hx0
        · exact Or.inl rfl
        · exact Or.inr rfl
      | tail _ hmem => exact ih.mp hr0 a hmem
    · intro hall
      have hx : classifyAxiom x = .Tier0_PureConstructive := by
        cases hall x (List.Mem.head rest) with
        | inl h => rw [h]; rfl
        | inr h => rw [h]; rfl
      have hr : classifyProfile rest = .Tier0_PureConstructive :=
        ih.mpr (fun a ha => hall a (List.Mem.tail x ha))
      rw [hx, hr]; rfl

theorem classifyProfile_not_rejected_iff (axs : List AxiomKind) :
    classifyProfile axs ≠ .Rejected_Unsound ↔
    ∀ a ∈ axs, a = .propextKind ∨ a = .quotSoundKind ∨ a = .classicalChoiceKind := by
  induction axs with
  | nil =>
    constructor
    · intro _ a ha; cases ha
    · intro _; decide
  | cons x rest ih =>
    simp only [classifyProfile]
    constructor
    · intro h a ha
      have hxne : classifyAxiom x ≠ .Rejected_Unsound := by
        intro hrej; apply h; rw [hrej]; cases classifyProfile rest <;> rfl
      have hrne : classifyProfile rest ≠ .Rejected_Unsound := by
        intro hrej; apply h; rw [hrej]; cases classifyAxiom x <;> rfl
      cases ha with
      | head =>
        cases x <;> simp [classifyAxiom] at hxne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | tail _ hmem => exact ih.mp hrne a hmem
    · intro hall
      have hxne : classifyAxiom x ≠ .Rejected_Unsound := by
        rcases hall x (List.Mem.head rest) with h | h | h <;> rw [h] <;> decide
      have hrne : classifyProfile rest ≠ .Rejected_Unsound :=
        ih.mpr (fun a ha => hall a (List.Mem.tail x ha))
      cases h1 : classifyAxiom x <;> cases h2 : classifyProfile rest
      all_goals simp [tierJoin, tierRank] at *
      all_goals first | contradiction | decide

/-- No tier conflation: any profile containing Classical.choice
    can NEVER be stamped Tier0_PureConstructive. -/
theorem tier_conflation_rejected (axs : List AxiomKind) (h : .classicalChoiceKind ∈ axs) :
    classifyProfile axs ≠ .Tier0_PureConstructive := by
  intro h0
  rcases (classifyProfile_tier0_iff axs).mp h0 .classicalChoiceKind h with hc | hc <;> cases hc

/-- One-way import policy on tiers: Tier-1 may import Tier-0, never the reverse. -/
def isAllowedImportEdge (importer imported : AxiomTier) : Bool :=
  match importer, imported with
  | .Tier0_PureConstructive, .Tier0_PureConstructive => true
  | .Tier1_Classical, .Tier0_PureConstructive => true
  | .Tier1_Classical, .Tier1_Classical => true
  | _, _ => false

theorem tier0_cannot_import_tier1 :
    isAllowedImportEdge .Tier0_PureConstructive .Tier1_Classical = false := rfl

theorem tier1_may_import_tier0 :
    isAllowedImportEdge .Tier1_Classical .Tier0_PureConstructive = true := rfl

inductive ValidImportChain : AxiomTier → AxiomTier → Prop where
  | refl (t : AxiomTier) : ValidImportChain t t
  | step {a b c : AxiomTier} (hedge : isAllowedImportEdge a b = true)
      (hrest : ValidImportChain b c) : ValidImportChain a c

private theorem firewall_transitive_closure_aux {src dst : AxiomTier}
    (h : ValidImportChain src dst) (hsrc : src = .Tier0_PureConstructive) :
    dst = .Tier0_PureConstructive := by
  induction h with
  | refl _ => exact hsrc
  | @step a b c hedge _ ih =>
    subst hsrc
    cases b with
    | Tier0_PureConstructive => exact ih rfl
    | Tier1_Classical => cases hedge
    | Rejected_Unsound => cases hedge

/-- Tier-level model of the import policy: any chain of allowed tier edges that starts at
    Tier-0 ends at Tier-0. (See `ImportGraph.tier0_closed` for the module-graph version.) -/
theorem firewall_transitive_closure {dst : AxiomTier}
    (h : ValidImportChain .Tier0_PureConstructive dst) :
    dst = .Tier0_PureConstructive :=
  firewall_transitive_closure_aux h rfl

/-! #### Import-graph model of the one-way import policy

This is a formal *model*: it proves that, in any import graph whose edges obey
`isAllowedImportEdge`, everything reachable from a Tier-0 module is Tier-0. The actual
enforcement is external: the Python gate checks that `coreModuleNames` and
`coreImportTable` below match the real `import` lines of the core sources exactly, and
the Lake manifest pins zero external packages. -/

/-- A finite import graph: declared tier and direct imports of each module index. -/
structure ImportGraph where
  tierOf  : Nat → AxiomTier
  imports : Nat → List Nat

/-- Every direct import edge obeys the one-way policy. -/
def ImportGraph.EdgesAllowed (G : ImportGraph) : Prop :=
  ∀ i j, j ∈ G.imports i → isAllowedImportEdge (G.tierOf i) (G.tierOf j) = true

/-- Transitive (reflexive) import reachability. -/
inductive ImportGraph.Reaches (G : ImportGraph) : Nat → Nat → Prop
  | refl (i : Nat) : G.Reaches i i
  | step {i j k : Nat} : j ∈ G.imports i → G.Reaches j k → G.Reaches i k

/-- In any policy-respecting import graph, every module reachable from a Tier-0 module
    is Tier-0. -/
theorem ImportGraph.tier0_closed (G : ImportGraph) (hG : G.EdgesAllowed) {i j : Nat}
    (hr : G.Reaches i j) (h0 : G.tierOf i = .Tier0_PureConstructive) :
    G.tierOf j = .Tier0_PureConstructive := by
  induction hr with
  | refl _ => exact h0
  | @step a b c hab _ ih =>
    apply ih
    have he := hG a b hab
    rw [h0] at he
    revert he
    cases G.tierOf b with
    | Tier0_PureConstructive => intro _; rfl
    | Tier1_Classical => intro he; cases he
    | Rejected_Unsound => intro he; cases he

/-- Module names of the Tier-0 core, indexed by position. -/
def coreModuleNames : List String :=
  ["ContinuumCore.RatQ", "ContinuumCore.ConstructiveReal", "ContinuumCore.SinEnclosure",
   "ContinuumCore.ContinuumBridge", "ContinuumCore"]

/-- Direct imports of each core module, as indices into `coreModuleNames`. -/
def coreImportTable : List (List Nat) :=
  [[], [0], [1], [0, 1, 2], [0, 1, 2, 3]]

/-- The core import graph. Any index outside the core list is treated as Tier-1, so an
    edge to it would violate the policy. -/
def coreImportGraph : ImportGraph where
  tierOf := fun i => if i < coreModuleNames.length then .Tier0_PureConstructive
    else .Tier1_Classical
  imports := fun i => coreImportTable.getD i []

/-- The core import graph only references core modules. -/
theorem coreImportGraph_closed :
    ∀ i j, j ∈ coreImportGraph.imports i → j < coreModuleNames.length ∧ i < coreModuleNames.length := by
  intro i j hj
  match i with
  | 0 => simp [coreImportGraph, coreImportTable] at hj
  | 1 => simp [coreImportGraph, coreImportTable] at hj; subst hj; decide
  | 2 => simp [coreImportGraph, coreImportTable] at hj; subst hj; decide
  | 3 =>
    simp [coreImportGraph, coreImportTable] at hj
    rcases hj with rfl | rfl | rfl <;> decide
  | 4 =>
    simp [coreImportGraph, coreImportTable] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> decide
  | n + 5 => simp [coreImportGraph, coreImportTable] at hj

/-- The core import graph obeys the one-way policy. -/
theorem coreImportGraph_edges_allowed : coreImportGraph.EdgesAllowed := by
  intro i j hj
  obtain ⟨hjlt, hilt⟩ := coreImportGraph_closed i j hj
  show isAllowedImportEdge
    (if i < coreModuleNames.length then .Tier0_PureConstructive else .Tier1_Classical)
    (if j < coreModuleNames.length then .Tier0_PureConstructive else .Tier1_Classical) = true
  rw [ite_eq_left hilt, ite_eq_left hjlt]
  rfl

/-- Everything reachable from the library root `ContinuumCore` is Tier-0. -/
theorem core_root_reachable_tier0 (j : Nat) (h : coreImportGraph.Reaches 4 j) :
    coreImportGraph.tierOf j = .Tier0_PureConstructive :=
  coreImportGraph.tier0_closed coreImportGraph_edges_allowed h (by decide)

/-! ### Part 3: Algebraic obstructions (N = 10 golden ratio, icosahedral V120) -/

private theorem golden_int_no_solution : ∀ (d : Nat), 0 < d → ∀ (n : Int),
    n * n - n * (d : Int) - (d : Int) * (d : Int) ≠ 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd n heq
    have h2 : n % 2 = 0 ∧ (d : Int) % 2 = 0 := by
      have hmod := congrArg (fun z : Int => z % 2) heq
      have h0 : (0 : Int) % 2 = 0 := rfl
      rw [h0] at hmod
      have hrem : (n * n - n * (d : Int) - (d : Int) * (d : Int)) % 2 =
          ((((n % 2) * (n % 2)) % 2 - ((n % 2) * ((d : Int) % 2)) % 2) % 2 -
           (((d : Int) % 2) * ((d : Int) % 2)) % 2) % 2 := by
        calc (n * n - n * (d : Int) - (d : Int) * (d : Int)) % 2
            = ((n * n - n * (d : Int)) % 2 - ((d : Int) * (d : Int)) % 2) % 2 := Int.sub_emod _ _ _
          _ = (((n * n) % 2 - (n * (d : Int)) % 2) % 2 - ((d : Int) * (d : Int)) % 2) % 2 := by
                rw [Int.sub_emod (n * n)]
          _ = ((((n % 2) * (n % 2)) % 2 - ((n % 2) * ((d : Int) % 2)) % 2) % 2 -
               (((d : Int) % 2) * ((d : Int) % 2)) % 2) % 2 := by
                rw [Int.mul_emod n n, Int.mul_emod n (d : Int), Int.mul_emod (d : Int) (d : Int)]
      rw [hrem] at hmod
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hd2 : (d : Int) % 2 = 0 ∨ (d : Int) % 2 = 1 := by omega
      rcases hn2 with hn0 | hn1 <;> rcases hd2 with hd0 | hd1
      · exact ⟨hn0, hd0⟩
      · rw [hn0, hd1] at hmod; omega
      · rw [hn1, hd0] at hmod; omega
      · rw [hn1, hd1] at hmod; omega
    let n' : Int := n / 2
    let d' : Nat := d / 2
    have hn_eq : n = 2 * n' := by omega
    have hd_eq : (d : Int) = 2 * (d' : Int) := by omega
    have hd'_lt : d' < d := by omega
    have hd'_pos : 0 < d' := by omega
    rw [hn_eq, hd_eq] at heq
    have h4 : 4 * (n' * n' - n' * (d' : Int) - (d' : Int) * (d' : Int)) = 0 := by
      have hexp : (2 * n') * (2 * n') - (2 * n') * (2 * (d' : Int)) -
                  (2 * (d' : Int)) * (2 * (d' : Int)) =
                  4 * (n' * n' - n' * (d' : Int) - (d' : Int) * (d' : Int)) := by
        have a : (2 * n') * (2 * n') = 4 * (n' * n') := by
          have : (2 : Int) * 2 = 4 := rfl
          calc (2 * n') * (2 * n') = (2 * 2) * (n' * n') := by
                simp only [Int.mul_assoc, Int.mul_left_comm]
            _ = 4 * (n' * n') := by rw [this]
        have b : (2 * n') * (2 * (d' : Int)) = 4 * (n' * (d' : Int)) := by
          have : (2 : Int) * 2 = 4 := rfl
          calc (2 * n') * (2 * (d' : Int)) = (2 * 2) * (n' * (d' : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm]
            _ = 4 * (n' * (d' : Int)) := by rw [this]
        have c : (2 * (d' : Int)) * (2 * (d' : Int)) = 4 * ((d' : Int) * (d' : Int)) := by
          have : (2 : Int) * 2 = 4 := rfl
          calc (2 * (d' : Int)) * (2 * (d' : Int)) = (2 * 2) * ((d' : Int) * (d' : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm]
            _ = 4 * ((d' : Int) * (d' : Int)) := by rw [this]
        rw [a, b, c, Int.mul_sub, Int.mul_sub]
      rw [← hexp]
      exact heq
    have hsub : n' * n' - n' * (d' : Int) - (d' : Int) * (d' : Int) = 0 := by omega
    exact ih d' hd'_lt hd'_pos n' hsub

/-- N = 10 obstruction: x^2 - x - 1 = 0 has no rational root. -/
theorem n10_golden_no_rational_root (x : RatQ) : x * x - x - 1 ≠ 0 := by
  induction x using Quot.ind with | _ a =>
  intro h
  have heqv : PreRat.eqv (PreRat.sub (PreRat.sub (PreRat.mul a a) a) PreRat.one) PreRat.zero :=
    RatQ.mk_eq_mk_iff.mp h
  unfold PreRat.eqv PreRat.sub PreRat.add PreRat.neg PreRat.mul PreRat.one PreRat.zero PreRat.ofInt at heqv
  simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.zero_mul, Int.neg_mul,
             Nat.mul_one] at heqv
  have hd_ne : (a.den : Int) ≠ 0 := a.den_int_ne_zero
  have hfac : (a.num * a.num - a.num * (a.den : Int) - (a.den : Int) * (a.den : Int)) * (a.den : Int) = 0 := by
    have hrew : (a.num * a.num * (a.den : Int) + -(a.num * ((a.den : Int) * (a.den : Int)))) +
                -(((a.den : Int) * (a.den : Int)) * (a.den : Int)) =
                (a.num * a.num - a.num * (a.den : Int) - (a.den : Int) * (a.den : Int)) * (a.den : Int) := by
      rw [Int.sub_mul, Int.sub_mul]
      have h1 : a.num * (a.den : Int) * (a.den : Int) = a.num * ((a.den : Int) * (a.den : Int)) :=
        Int.mul_assoc _ _ _
      rw [h1]
      omega
    rw [← hrew]
    exact heqv
  rcases Int.mul_eq_zero.mp hfac with h0 | hden0
  · exact golden_int_no_solution a.den a.den_pos a.num h0
  · exact hd_ne hden0

/-- Icosahedral V120 obstruction: 4x^2 - 2x - 1 = 0 has no rational root. -/
theorem v120_icosahedral_no_rational_root (x : RatQ) :
    RatQ.ofNat 4 * (x * x) - RatQ.ofNat 2 * x - 1 ≠ 0 := by
  intro h
  apply n10_golden_no_rational_root (RatQ.ofNat 2 * x)
  have h4 : (RatQ.ofNat 2 * x) * (RatQ.ofNat 2 * x) = RatQ.ofNat 4 * (x * x) := by
    have h22 : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
    rw [← h22]
    simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
  rw [h4]
  exact h

/-! ### Part 4: Plücker/Lagrange sum of squares and two-block Markov lumpability -/

private theorem kahler_square_combine (A B C D E F G H : RatQ)
    (hcross : A * C + B * D = E * G + F * H) :
    ((A + C) * (A + C) + (B + D) * (B + D)) + ((E - G) * (E - G) + (F - H) * (F - H)) =
    ((A * A + B * B) + (C * C + D * D)) + ((E * E + F * F) + (G * G + H * H)) := by
  have hsq_add : ∀ x y : RatQ, (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
    intro x y
    rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm y x]
    simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
  have hsq_sub : ∀ x y : RatQ, (x - y) * (x - y) = (x * x + y * y) + (-(x * y) + -(x * y)) := by
    intro x y
    rw [RatQ.sub_eq_add_neg, hsq_add x (-y)]
    simp only [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  rw [hsq_add A C, hsq_add B D, hsq_sub E G, hsq_sub F H]
  have hcancel : ((A * C + A * C) + (B * D + B * D)) +
      ((-(E * G) + -(E * G)) + (-(F * H) + -(F * H))) = 0 := by
    have h1 : (A * C + A * C) + (B * D + B * D) = (A * C + B * D) + (A * C + B * D) := by
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    have h2 : (-(E * G) + -(E * G)) + (-(F * H) + -(F * H)) =
        -(E * G + F * H) + -(E * G + F * H) := by
      rw [RatQ.neg_add]
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [h1, h2, hcross, RatQ.add_assoc, ← RatQ.add_assoc (E * G + F * H) (-(E * G + F * H)),
        RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_neg_cancel]
  have hrearr :
      (((A * A + C * C) + (A * C + A * C)) + ((B * B + D * D) + (B * D + B * D))) +
      (((E * E + G * G) + (-(E * G) + -(E * G))) + ((F * F + H * H) + (-(F * H) + -(F * H)))) =
      (((A * A + B * B) + (C * C + D * D)) + ((E * E + F * F) + (G * G + H * H))) +
      (((A * C + A * C) + (B * D + B * D)) + ((-(E * G) + -(E * G)) + (-(F * H) + -(F * H)))) := by
    simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
  rw [hrearr, hcancel, RatQ.add_zero]

private theorem brahmagupta_add (x y u v : RatQ) :
    (x * x + y * y) * (u * u + v * v) =
    (x * u + y * v) * (x * u + y * v) + (x * v - y * u) * (x * v - y * u) := by
  rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add,
      RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub]
  have p1 : x * x * (u * u) = x * u * (x * u) := by simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
  have p2 : y * y * (v * v) = y * v * (y * v) := by simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
  have p3 : x * x * (v * v) = x * v * (x * v) := by simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
  have p4 : y * y * (u * u) = y * u * (y * u) := by simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
  have c1 : x * u * (y * v) = x * v * (y * u) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have c2 : y * v * (x * u) = x * v * (y * u) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have c3 : y * u * (x * v) = x * v * (y * u) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  rw [p1, p2, p3, p4, c1, c2, c3]
  let m1 := x * u * (x * u)
  let m2 := y * v * (y * v)
  let m3 := x * v * (x * v)
  let m4 := y * u * (y * u)
  let k := x * v * (y * u)
  change (m1 + m3) + (m4 + m2) = ((m1 + k) + (k + m2)) + ((m3 - k) - (k - m4))
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
  have hc : (k + k) + (-k + -k) = 0 := by
    rw [RatQ.add_assoc, ← RatQ.add_assoc k (-k), RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_neg_cancel]
  have hr : ((m1 + k) + (k + m2)) + ((m3 + -k) + (-k + m4)) =
      ((m1 + m3) + (m4 + m2)) + ((k + k) + (-k + -k)) := by
    simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
  rw [hr, hc, RatQ.add_zero]

private theorem brahmagupta_sub (x y u v : RatQ) :
    (x * x + y * y) * (u * u + v * v) =
    (x * u - y * v) * (x * u - y * v) + (x * v + y * u) * (x * v + y * u) := by
  have := brahmagupta_add x (-y) u v
  have hny : (-y) * (-y) = y * y := by rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  have h1 : x * u + (-y) * v = x * u - y * v := by rw [RatQ.neg_mul, ← RatQ.sub_eq_add_neg]
  have h2 : x * v - (-y) * u = x * v + y * u := by
    rw [RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_neg]
  rwa [hny, h1, h2] at this

private theorem kahler_cross_identity (a0 b0 c0 d0 a1 b1 c1 d1 : RatQ) :
    (a0 * a1 + b0 * b1) * (c0 * c1 + d0 * d1) + (a0 * b1 - b0 * a1) * (c0 * d1 - d0 * c1) =
    (a0 * c1 - b0 * d1) * (c0 * a1 - d0 * b1) + (a0 * d1 + b0 * c1) * (c0 * b1 + d0 * a1) := by
  have hmul_sub : ∀ x y u v : RatQ,
      (x - y) * (u - v) = x * u + -(x * v) + (-(y * u) + y * v) := by
    intro x y u v
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add,
        RatQ.mul_neg, RatQ.neg_mul, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  have hmul_add : ∀ x y u v : RatQ,
      (x + y) * (u + v) = x * u + x * v + (y * u + y * v) := by
    intro x y u v
    rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add]
  rw [hmul_add, hmul_sub, hmul_sub, hmul_add]
  have t1 : a0 * a1 * (c0 * c1) = a0 * c1 * (c0 * a1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have t2 : a0 * a1 * (d0 * d1) = a0 * d1 * (d0 * a1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have t3 : b0 * b1 * (c0 * c1) = b0 * c1 * (c0 * b1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have t4 : b0 * b1 * (d0 * d1) = b0 * d1 * (d0 * b1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have t5 : a0 * b1 * (c0 * d1) = a0 * d1 * (c0 * b1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have t6 : a0 * b1 * (d0 * c1) = a0 * c1 * (d0 * b1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have t7 : b0 * a1 * (c0 * d1) = b0 * d1 * (c0 * a1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  have t8 : b0 * a1 * (d0 * c1) = b0 * c1 * (d0 * a1) := by simp only [RatQ.mul_left_comm, RatQ.mul_comm]
  rw [t1, t2, t3, t4, t5, t6, t7, t8]
  let m1 := a0 * c1 * (c0 * a1)
  let m2 := a0 * d1 * (d0 * a1)
  let m3 := b0 * c1 * (c0 * b1)
  let m4 := b0 * d1 * (d0 * b1)
  let m5 := a0 * d1 * (c0 * b1)
  let m6 := a0 * c1 * (d0 * b1)
  let m7 := b0 * d1 * (c0 * a1)
  let m8 := b0 * c1 * (d0 * a1)
  change (m1 + m2 + (m3 + m4)) + (m5 + -m6 + (-m7 + m8)) =
         (m1 + -m6 + (-m7 + m4)) + (m5 + m2 + (m3 + m8))
  simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]

/-- 2-mode Plücker/Lagrange sum of squares over Q(i), encoded in RatQ coordinates:
    For w0 = (a0 + i b0, c0 + i d0), w1 = (a1 + i b1, c1 + i d1),
    g00*g11 - Re(ip)^2 - Im(ip)^2 = |w0_0 * w1_1 - w0_1 * w1_0|^2 >= 0. -/
theorem kahler_lagrange_plucker_sos_2d (a0 b0 c0 d0 a1 b1 c1 d1 : RatQ) :
    let g00 := a0 * a0 + b0 * b0 + c0 * c0 + d0 * d0
    let g11 := a1 * a1 + b1 * b1 + c1 * c1 + d1 * d1
    let reIp := (a0 * a1 + b0 * b1) + (c0 * c1 + d0 * d1)
    let imIp := (a0 * b1 - b0 * a1) + (c0 * d1 - d0 * c1)
    let detRe := (a0 * c1 - b0 * d1) - (c0 * a1 - d0 * b1)
    let detIm := (a0 * d1 + b0 * c1) - (c0 * b1 + d0 * a1)
    g00 * g11 - (reIp * reIp + imIp * imIp) = detRe * detRe + detIm * detIm ∧
    0 ≤ g00 * g11 - (reIp * reIp + imIp * imIp) := by
  intro g00 g11 reIp imIp detRe detIm
  have hg00 : g00 = (a0 * a0 + b0 * b0) + (c0 * c0 + d0 * d0) := by
    unfold g00; simp only [RatQ.add_assoc]
  have hg11 : g11 = (a1 * a1 + b1 * b1) + (c1 * c1 + d1 * d1) := by
    unfold g11; simp only [RatQ.add_assoc]
  have hprod : g00 * g11 =
      (((a0 * a1 + b0 * b1) * (a0 * a1 + b0 * b1) + (a0 * b1 - b0 * a1) * (a0 * b1 - b0 * a1)) +
       ((c0 * c1 + d0 * d1) * (c0 * c1 + d0 * d1) + (c0 * d1 - d0 * c1) * (c0 * d1 - d0 * c1))) +
      (((a0 * c1 - b0 * d1) * (a0 * c1 - b0 * d1) + (a0 * d1 + b0 * c1) * (a0 * d1 + b0 * c1)) +
       ((c0 * a1 - d0 * b1) * (c0 * a1 - d0 * b1) + (c0 * b1 + d0 * a1) * (c0 * b1 + d0 * a1))) := by
    rw [hg00, hg11, RatQ.add_mul, RatQ.mul_add (a0 * a0 + b0 * b0), RatQ.mul_add (c0 * c0 + d0 * d0),
        brahmagupta_add a0 b0 a1 b1, brahmagupta_add c0 d0 c1 d1,
        brahmagupta_sub a0 b0 c1 d1, brahmagupta_sub c0 d0 a1 b1]
    generalize (a0 * a1 + b0 * b1) * (a0 * a1 + b0 * b1) + (a0 * b1 - b0 * a1) * (a0 * b1 - b0 * a1) = p1
    generalize (a0 * c1 - b0 * d1) * (a0 * c1 - b0 * d1) + (a0 * d1 + b0 * c1) * (a0 * d1 + b0 * c1) = p2
    generalize (c0 * a1 - d0 * b1) * (c0 * a1 - d0 * b1) + (c0 * b1 + d0 * a1) * (c0 * b1 + d0 * a1) = p3
    generalize (c0 * c1 + d0 * d1) * (c0 * c1 + d0 * d1) + (c0 * d1 - d0 * c1) * (c0 * d1 - d0 * c1) = p4
    simp only [RatQ.add_left_comm, RatQ.add_comm]
  have hid : g00 * g11 = (reIp * reIp + imIp * imIp) + (detRe * detRe + detIm * detIm) := by
    rw [hprod]
    exact (kahler_square_combine _ _ _ _ _ _ _ _ (kahler_cross_identity a0 b0 c0 d0 a1 b1 c1 d1)).symm
  have hsub : g00 * g11 - (reIp * reIp + imIp * imIp) = detRe * detRe + detIm * detIm := by
    rw [hid, RatQ.add_comm, RatQ.add_sub_cancel]
  refine ⟨hsub, ?_⟩
  rw [hsub]
  have h1 := RatQ.sq_nonneg detRe
  have h2 := RatQ.sq_nonneg detIm
  have := RatQ.add_le_add h1 h2
  rwa [RatQ.add_zero] at this

/-- Two-block lumpability: the quotient chain on the blocks A = {0,1} and B = {2,3}.
    `r` is the A-to-B transition weight and `s` the B-to-A weight. -/
def lumpStep2 (r s : RatQ) (st : RatQ × RatQ) : RatQ × RatQ :=
  ((1 - r) * st.1 + r * st.2, s * st.1 + (1 - s) * st.2)

def lumpIter2 (r s : RatQ) : Nat → (RatQ × RatQ) → (RatQ × RatQ)
  | 0, st => st
  | k + 1, st => lumpStep2 r s (lumpIter2 r s k st)

/-- A 4-state chain acting on observables: (P f) i = sum_j P i j * f j. -/
def chainApply (P : Fin 4 → Fin 4 → RatQ) (f : Fin 4 → RatQ) : Fin 4 → RatQ :=
  fun i => P i 0 * f 0 + P i 1 * f 1 + P i 2 * f 2 + P i 3 * f 3

/-- k-fold application of the 4-state chain. -/
def chainIter (P : Fin 4 → Fin 4 → RatQ) : Nat → (Fin 4 → RatQ) → (Fin 4 → RatQ)
  | 0, f => f
  | k + 1, f => chainApply P (chainIter P k f)

/-- Lift of a block observable (value st.1 on block A, st.2 on block B) to the 4 states. -/
def blockLift (st : RatQ × RatQ) : Fin 4 → RatQ :=
  fun i => if i.val < 2 then st.1 else st.2

/-- Strong (Kemeny-Snell) lumpability of P for the partition {0,1} | {2,3}: every row's
    mass into each block depends only on the row's own block. -/
def IsLumpable2 (P : Fin 4 → Fin 4 → RatQ) (r s : RatQ) : Prop :=
  (∀ i : Fin 4, i.val < 2 → P i 0 + P i 1 = 1 - r ∧ P i 2 + P i 3 = r) ∧
  (∀ i : Fin 4, 2 ≤ i.val → P i 0 + P i 1 = s ∧ P i 2 + P i 3 = 1 - s)

/-- One step of a lumpable 4-state chain commutes with the block quotient. -/
theorem lumpable_step_commutes (P : Fin 4 → Fin 4 → RatQ) (r s : RatQ)
    (h : IsLumpable2 P r s) (st : RatQ × RatQ) :
    chainApply P (blockLift st) = blockLift (lumpStep2 r s st) := by
  funext i
  have hrow : ∀ a b c e : RatQ,
      a * st.1 + b * st.1 + c * st.2 + e * st.2 = (a + b) * st.1 + (c + e) * st.2 := by
    intro a b c e
    rw [RatQ.add_mul, RatQ.add_mul, RatQ.add_assoc (a * st.1 + b * st.1)]
  show P i 0 * st.1 + P i 1 * st.1 + P i 2 * st.2 + P i 3 * st.2 =
    (if i.val < 2 then (lumpStep2 r s st).1 else (lumpStep2 r s st).2)
  rw [hrow]
  rcases Nat.lt_or_ge i.val 2 with hlt | hge
  · rw [(h.1 i hlt).1, (h.1 i hlt).2, ite_eq_left hlt]
    rfl
  · rw [(h.2 i hge).1, (h.2 i hge).2, ite_eq_right (Nat.not_lt.mpr hge)]
    rfl

/-- Exact lumpability for every number of steps: if P is lumpable, then for all k the
    k-step evolution of any block-constant observable equals the lift of the k-step
    quotient evolution. Proved by induction on k. -/
theorem two_block_markov_lumpability_exact (P : Fin 4 → Fin 4 → RatQ) (r s : RatQ)
    (h : IsLumpable2 P r s) (st : RatQ × RatQ) :
    ∀ k : Nat, chainIter P k (blockLift st) = blockLift (lumpIter2 r s k st)
  | 0 => rfl
  | k + 1 => by
    show chainApply P (chainIter P k (blockLift st)) =
      blockLift (lumpStep2 r s (lumpIter2 r s k st))
    rw [two_block_markov_lumpability_exact P r s h st k, lumpable_step_commutes P r s h]

/-- A concrete row-stochastic lumpable chain (the matrix used by the Python oracle). -/
def exampleLumpableChain : Fin 4 → Fin 4 → RatQ
  | ⟨0, _⟩ => fun j => match j with
      | ⟨0, _⟩ => RatQ.mk 1 2 | ⟨1, _⟩ => RatQ.mk 1 4 | ⟨2, _⟩ => RatQ.mk 1 8 | _ => RatQ.mk 1 8
  | ⟨1, _⟩ => fun j => match j with
      | ⟨0, _⟩ => RatQ.mk 1 5 | ⟨1, _⟩ => RatQ.mk 11 20 | ⟨2, _⟩ => RatQ.mk 1 12 | _ => RatQ.mk 1 6
  | ⟨2, _⟩ => fun j => match j with
      | ⟨0, _⟩ => RatQ.mk 1 6 | ⟨1, _⟩ => RatQ.mk 1 6 | ⟨2, _⟩ => RatQ.mk 1 3 | _ => RatQ.mk 1 3
  | _ => fun j => match j with
      | ⟨0, _⟩ => RatQ.mk 1 12 | ⟨1, _⟩ => RatQ.mk 1 4 | ⟨2, _⟩ => RatQ.mk 1 6 | _ => RatQ.mk 1 2

/-- The lumpability hypothesis is satisfiable by a genuine non-trivial 4-state chain. -/
theorem exampleLumpableChain_lumpable :
    IsLumpable2 exampleLumpableChain (RatQ.mk 1 4) (RatQ.mk 1 3) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · match i, hi with
    | ⟨0, _⟩, _ =>
      exact ⟨(by decide : RatQ.mk 1 2 + RatQ.mk 1 4 = 1 - RatQ.mk 1 4),
        (by decide : RatQ.mk 1 8 + RatQ.mk 1 8 = RatQ.mk 1 4)⟩
    | ⟨1, _⟩, _ =>
      exact ⟨(by decide : RatQ.mk 1 5 + RatQ.mk 11 20 = 1 - RatQ.mk 1 4),
        (by decide : RatQ.mk 1 12 + RatQ.mk 1 6 = RatQ.mk 1 4)⟩
    | ⟨n + 2, _⟩, h => exact absurd h (by simp)
  · match i, hi with
    | ⟨0, _⟩, h => exact absurd h (by decide : ¬ 2 ≤ 0)
    | ⟨1, _⟩, h => exact absurd h (by decide : ¬ 2 ≤ 1)
    | ⟨2, _⟩, _ =>
      exact ⟨(by decide : RatQ.mk 1 6 + RatQ.mk 1 6 = RatQ.mk 1 3),
        (by decide : RatQ.mk 1 3 + RatQ.mk 1 3 = 1 - RatQ.mk 1 3)⟩
    | ⟨3, _⟩, _ =>
      exact ⟨(by decide : RatQ.mk 1 12 + RatQ.mk 1 4 = RatQ.mk 1 3),
        (by decide : RatQ.mk 1 6 + RatQ.mk 1 2 = 1 - RatQ.mk 1 3)⟩
    | ⟨n + 4, h⟩, _ => exact absurd h (by omega)

/-! ### Part 5: Concrete `ContinuumTower` instances -/

/-- Within the band [lo, hi], distance to x is bounded by the endpoint distances. -/
theorem abs_sub_le_of_between {lo g hi x e : RatQ} (h1 : lo ≤ g) (h2 : g ≤ hi)
    (hlo : RatQ.abs (lo - x) ≤ e) (hhi : RatQ.abs (hi - x) ≤ e) : RatQ.abs (g - x) ≤ e := by
  rw [RatQ.abs_le_iff] at hlo hhi ⊢
  exact ⟨RatQ.le_trans hlo.1 (RatQ.sub_le_sub h1 (RatQ.le_refl x)),
    RatQ.le_trans (RatQ.sub_le_sub h2 (RatQ.le_refl x)) hhi.2⟩

/-- Coherent choices of rational pi-candidates: one in each Machin interval at levels 0..n. -/
def PiCandidates (n : Nat) : Type :=
  (i : Nat) → i ≤ n → {p : RatQ // (piMachinTower.iv i).contains p}

/-- Projection: forget the candidate at the top level. -/
def PiCandidates.restrict (n : Nat) (s : PiCandidates (n + 1)) : PiCandidates n :=
  fun i hi => s i (Nat.le_succ_of_le hi)

/-- Candidate trajectory choosing the lower Machin endpoint at every level. -/
def piLoCandidates (n : Nat) : PiCandidates n :=
  fun i _ => ⟨(piMachinTower.iv i).lo, And.intro (RatQ.le_refl _) (piMachinTower.iv i).valid⟩

/-- Candidate trajectory choosing the upper Machin endpoint at every level. -/
def piHiCandidates (n : Nat) : PiCandidates n :=
  fun i _ => ⟨(piMachinTower.iv i).hi, And.intro (piMachinTower.iv i).valid (RatQ.le_refl _)⟩

/-- Steklov tower. The state at level n is a coherent sequence of rational pi-candidates;
    the observable is the exact coupling 2 / (N^2 * S_(n+2)(p*d/N)^2) at N = 4d + 2n,
    computed from the level-n candidate p with the Maclaurin sine series. -/
def steklovRieszTower (d : Nat) (hd : 1 ≤ d) : ContinuumTower where
  category := .sphericalPeriodRing
  regime := .constructiveCauchy
  State := PiCandidates
  proj := PiCandidates.restrict
  obs := fun n s =>
    RatInterval.point (steklovCouplingAt d (4 * d + 2 * n) (s n (Nat.le_refl n)).val (n + 2))
  defect := fun n s =>
    RatQ.abs (steklovCouplingAt d (4 * d + 2 * n) (s n (Nat.le_refl n)).val (n + 2) -
      (rieszLimitInterval d hd n).lo)
  defectNonneg := fun _ _ => RatQ.abs_nonneg _
  towerTarget := some (rieszLimitCReal d hd)
  limitProof := fun L hL traj _ eps heps => by
    cases hL
    obtain ⟨N0, hN0⟩ := steklov_interval_converges_to_rieszCReal d hd eps heps
    refine ⟨N0, fun n hn k hk => ?_⟩
    have h := hN0 n hn k hk
    dsimp only at h
    have hmem := steklovCouplingAt_mem d (4 * d + 2 * n) n hd (by omega)
      (traj n n (Nat.le_refl n)).val (traj n n (Nat.le_refl n)).property n
    have hb := abs_sub_le_of_between hmem.1 hmem.2 h.1 h.2
    exact ⟨hb, hb⟩
  regimeCert := ⟨_, rfl⟩

/-- Every coherent sequence of pi-candidates drives the Steklov coupling to the Riesz limit. -/
theorem steklovRieszTower_converges (d : Nat) (hd : 1 ≤ d)
    (traj : (n : Nat) → PiCandidates n)
    (htraj : IsProjectiveTraj (steklovRieszTower d hd) traj) :
    TrajConvergesTo (steklovRieszTower d hd) traj (rieszLimitCReal d hd) :=
  (steklovRieszTower d hd).limitProof _ rfl traj htraj

/-- The Steklov tower has genuinely different coherent trajectories (its state is not Unit). -/
theorem steklovRieszTower_distinct_trajectories (d : Nat) (hd : 1 ≤ d) :
    IsProjectiveTraj (steklovRieszTower d hd) piLoCandidates ∧
    IsProjectiveTraj (steklovRieszTower d hd) piHiCandidates ∧
    (piLoCandidates 0 0 (Nat.le_refl 0)).val ≠ (piHiCandidates 0 0 (Nat.le_refl 0)).val :=
  ⟨fun _ => rfl, fun _ => rfl, RatQ.ne_of_lt (by decide)⟩

/-- Golden-ratio obstruction tower: the observable [8/5, 5/3] brackets a root of
    x^2 - x - 1, which has no rational root. -/
def steklovN10ObstructionTower : ContinuumTower where
  category := .sphericalPeriodRing
  regime := .algebraicObstruction
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun _ _ => ⟨RatQ.mk 8 5, RatQ.mk 5 3, by decide⟩
  defect := fun _ _ => RatQ.mk 1 15
  defectNonneg := fun _ _ => by decide
  towerTarget := none
  limitProof := fun _ h => by cases h
  regimeCert := ⟨rfl, 1, 1, fun q => by
      have h : quadEval 1 1 q = q * q - q - 1 := by
        show q * q - RatQ.ofInt 1 * q - RatQ.ofInt 1 = q * q - q - 1
        have h1 : RatQ.ofInt 1 = 1 := rfl
        rw [h1, RatQ.one_mul]
      rw [h]
      exact n10_golden_no_rational_root q,
    fun _ _ => ⟨(by decide : quadEval 1 1 (RatQ.mk 8 5) ≤ 0),
      (by decide : 0 ≤ quadEval 1 1 (RatQ.mk 5 3))⟩⟩

/-- Zener anisotropy ratio A(D_(n+3)) = 2 / (n + 1) -> 0 constructively. -/
def zenerDnTower : ContinuumTower where
  category := .sphericalPeriodRing
  regime := .constructiveCauchy
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun n _ => RatInterval.point (RatQ.ofNat 2 * RatQ.invNat (n + 1))
  defect := fun n _ => RatQ.ofNat 2 * RatQ.invNat (n + 1)
  defectNonneg := fun n _ =>
    RatQ.mul_nonneg (RatQ.ofNat_le_ofNat (Nat.zero_le 2)) (RatQ.invNat_nonneg (Nat.succ_pos n))
  towerTarget := some (RegReal.ofRat 0)
  limitProof := fun L hL _ _ eps heps => by
    cases hL
    let M := RatQ.ceilNat (RatQ.ofNat 2 / eps)
    refine ⟨M, ?_⟩
    intro n hn _ _
    change RatQ.abs (RatQ.ofNat 2 * RatQ.invNat (n + 1) - 0) ≤ eps ∧
           RatQ.abs (RatQ.ofNat 2 * RatQ.invNat (n + 1) - 0) ≤ eps
    have hnn : 0 ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) :=
      RatQ.mul_nonneg (RatQ.ofNat_le_ofNat (Nat.zero_le 2)) (RatQ.invNat_nonneg (Nat.succ_pos n))
    rw [RatQ.sub_zero, RatQ.abs_of_nonneg hnn]
    have hle : RatQ.ofNat 2 * RatQ.invNat (n + 1) ≤ eps := by
      have hM : RatQ.ofNat 2 / eps ≤ RatQ.ofNat (n + 1) :=
        RatQ.le_trans (RatQ.ceilNat_ge _) (RatQ.ofNat_le_ofNat (by omega))
      have hmul : RatQ.ofNat 2 ≤ eps * RatQ.ofNat (n + 1) := by
        have := (RatQ.div_le_iff heps).mp hM
        rwa [RatQ.mul_comm] at this
      change RatQ.ofNat 2 / RatQ.ofNat (n + 1) ≤ eps
      exact (RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos n))).mpr hmul
    exact ⟨hle, hle⟩
  regimeCert := ⟨_, rfl⟩

/-- Builder for fixed-point towers whose observable is computed at every level and proved
    constant. The certificate is the proof `hf`, not a declared constant. -/
def certifiedFixedPointTower (cat : ObserverCategory) (f : Nat → RatQ) (c : RatQ)
    (hf : ∀ n, f n = c) : ContinuumTower where
  category := cat
  regime := .exactFixedPoint
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun n _ => RatInterval.point (f n)
  defect := fun n _ => RatQ.abs (f n - c)
  defectNonneg := fun _ _ => RatQ.abs_nonneg _
  towerTarget := some (RegReal.ofRat c)
  limitProof := fun L hL _ _ eps heps => by
    cases hL
    refine ⟨0, ?_⟩
    intro n _ _ _
    change RatQ.abs (f n - c) ≤ eps ∧ RatQ.abs (f n - c) ≤ eps
    rw [hf n, RatQ.sub_self, RatQ.abs_zero]
    exact ⟨RatQ.le_of_lt heps, RatQ.le_of_lt heps⟩
  regimeCert := ⟨c, fun n _ => by
    show RatInterval.point (f n) = RatInterval.point c
    rw [hf n]⟩

/-- The 24 roots of D4: two entries equal to +1 or -1, the other two equal to 0. -/
def d4Roots : List (List Int) :=
  [[1, 1, 0, 0], [1, -1, 0, 0], [-1, 1, 0, 0], [-1, -1, 0, 0], [1, 0, 1, 0], [1, 0, -1, 0],
   [-1, 0, 1, 0], [-1, 0, -1, 0], [1, 0, 0, 1], [1, 0, 0, -1], [-1, 0, 0, 1], [-1, 0, 0, -1],
   [0, 1, 1, 0], [0, 1, -1, 0], [0, -1, 1, 0], [0, -1, -1, 0], [0, 1, 0, 1], [0, 1, 0, -1],
   [0, -1, 0, 1], [0, -1, 0, -1], [0, 0, 1, 1], [0, 0, 1, -1], [0, 0, -1, 1], [0, 0, -1, -1]]

/-- Coordinate fourth moment: sum over the roots of x_i^4. -/
def rootMoment4 (rs : List (List Int)) (i : Nat) : Int :=
  (rs.map fun r => r.getD i 0 * r.getD i 0 * (r.getD i 0 * r.getD i 0)).foldl (· + ·) 0

/-- Mixed fourth moment: sum over the roots of x_i^2 x_j^2. -/
def rootMoment22 (rs : List (List Int)) (i j : Nat) : Int :=
  (rs.map fun r => r.getD i 0 * r.getD i 0 * (r.getD j 0 * r.getD j 0)).foldl (· + ·) 0

/-- Fourth-moment isotropy of D4 (the 4-design condition in coordinates): for all distinct
    coordinates i, j, sum x_i^4 = 3 * sum x_i^2 x_j^2 = 12. -/
theorem d4_fourth_moment_isotropic :
    ∀ i, i < 4 → ∀ j, j < 4 → i ≠ j →
      rootMoment4 d4Roots i = 3 * rootMoment22 d4Roots i j ∧ rootMoment4 d4Roots i = 12 := by
  decide

/-- Cubic anisotropy ratio A = sum x^4 / (3 sum x^2 y^2), computed from the D4 root list. -/
def d4AnisotropyRatio : RatQ :=
  RatQ.ofInt (rootMoment4 d4Roots 0) / RatQ.ofInt (3 * rootMoment22 d4Roots 0 1)

theorem d4AnisotropyRatio_eq_one : d4AnisotropyRatio = 1 := by decide

/-- Isotropic 4-design fixed point: the D4 anisotropy ratio, computed from the roots, is 1. -/
def fourDesignFixedPointTower : ContinuumTower :=
  certifiedFixedPointTower .sphericalPeriodRing (fun _ => d4AnisotropyRatio) 1
    (fun _ => d4AnisotropyRatio_eq_one)

/-- Indefinite (Krein) form of signature (1, 1) in light-cone coordinates: K(x, y) = x * y. -/
def kreinForm (v : RatQ × RatQ) : RatQ := v.1 * v.2

/-- The Krein form is indefinite: it takes both signs. -/
theorem kreinForm_indefinite : kreinForm (1, 1) = 1 ∧ kreinForm (1, -1) = -1 := by decide

/-- Light-cone boost (x, y) -> (lam * x, y / lam). -/
def kreinBoost (lam : RatQ) (v : RatQ × RatQ) : RatQ × RatQ := (lam * v.1, v.2 / lam)

/-- n-fold boost. -/
def kreinBoostIter (lam : RatQ) : Nat → RatQ × RatQ → RatQ × RatQ
  | 0, v => v
  | n + 1, v => kreinBoost lam (kreinBoostIter lam n v)

/-- Every boost with lam ≠ 0 is an isometry of the Krein form. -/
theorem kreinForm_boost (lam : RatQ) (hlam : lam ≠ 0) (v : RatQ × RatQ) :
    kreinForm (kreinBoost lam v) = kreinForm v := by
  change (lam * v.1) * (v.2 * RatQ.inv lam) = v.1 * v.2
  rw [RatQ.mul_comm lam v.1, RatQ.mul_assoc, RatQ.mul_left_comm lam v.2,
    RatQ.mul_inv_cancel hlam, RatQ.mul_one]

/-- The Krein form is invariant along the whole boost orbit. -/
theorem kreinForm_boostIter (lam : RatQ) (hlam : lam ≠ 0) (v : RatQ × RatQ) :
    ∀ n, kreinForm (kreinBoostIter lam n v) = kreinForm v
  | 0 => rfl
  | n + 1 => by
    show kreinForm (kreinBoost lam (kreinBoostIter lam n v)) = kreinForm v
    rw [kreinForm_boost lam hlam, kreinForm_boostIter lam hlam v n]

/-- The boost orbit genuinely moves: one boost by 2 sends (1, 1) to (2, 1/2). -/
theorem kreinBoost_moves : kreinBoostIter 2 1 (1, 1) = (2, RatQ.mk 1 2) ∧
    kreinBoostIter 2 1 (1, 1) ≠ (1, 1) := by
  decide

/-- Real Krein tower: the indefinite form evaluated along a boost orbit, proved constant. -/
def kreinRealTower (lam : RatQ) (hlam : lam ≠ 0) (v : RatQ × RatQ) : ContinuumTower :=
  certifiedFixedPointTower .kreinQ (fun n => kreinForm (kreinBoostIter lam n v)) (kreinForm v)
    (kreinForm_boostIter lam hlam v)

/-- Plücker/Lagrange defect of two 2-mode vectors given by 8 rational coordinates:
    (g00 * g11 - |<w0, w1>|^2) - |w0_0 w1_1 - w0_1 w1_0|^2. -/
def kahlerPluckerDefect (w : Fin 8 → RatQ) : RatQ :=
  let a0 := w 0
  let b0 := w 1
  let c0 := w 2
  let d0 := w 3
  let a1 := w 4
  let b1 := w 5
  let c1 := w 6
  let d1 := w 7
  ((a0 * a0 + b0 * b0 + c0 * c0 + d0 * d0) * (a1 * a1 + b1 * b1 + c1 * c1 + d1 * d1) -
    (((a0 * a1 + b0 * b1) + (c0 * c1 + d0 * d1)) * ((a0 * a1 + b0 * b1) + (c0 * c1 + d0 * d1)) +
     ((a0 * b1 - b0 * a1) + (c0 * d1 - d0 * c1)) * ((a0 * b1 - b0 * a1) + (c0 * d1 - d0 * c1)))) -
  (((a0 * c1 - b0 * d1) - (c0 * a1 - d0 * b1)) * ((a0 * c1 - b0 * d1) - (c0 * a1 - d0 * b1)) +
   ((a0 * d1 + b0 * c1) - (c0 * b1 + d0 * a1)) * ((a0 * d1 + b0 * c1) - (c0 * b1 + d0 * a1)))

/-- The Plücker/Lagrange defect vanishes identically (by the SOS identity). -/
theorem kahlerPluckerDefect_zero (w : Fin 8 → RatQ) : kahlerPluckerDefect w = 0 := by
  have h := (kahler_lagrange_plucker_sos_2d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)).1
  show _ - _ = 0
  rw [h, RatQ.sub_self]

/-- Kähler tower: the Plücker defect of an arbitrary sequence of 2-mode vector pairs, proved 0. -/
def kahlerPTKreinTower (w : Nat → Fin 8 → RatQ) : ContinuumTower :=
  certifiedFixedPointTower .ptKreinQI (fun n => kahlerPluckerDefect (w n)) 0
    (fun n => kahlerPluckerDefect_zero (w n))

/-- Bruhat-Tits subcritical Schur recurrence (0 <= rho < p, R_L -> p/(p - rho)). -/
def bruhatTitsSubcriticalTower (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hrho0 : 0 ≤ rho) (hrho : rho < RatQ.ofNat p) : ContinuumTower where
  category := .ultrametricTreeRG
  regime := .constructiveCauchy
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun n _ => ⟨schurRes p rho n, schurResInf p rho, schurRes_le_inf p hp rho hrho0 hrho n⟩
  defect := fun n _ => schurResInf p rho - schurRes p rho n
  defectNonneg := fun n _ => RatQ.sub_nonneg_iff.mpr (schurRes_le_inf p hp rho hrho0 hrho n)
  towerTarget := some (RegReal.ofRat (schurResInf p rho))
  limitProof := fun L hL _ _ eps heps => by
    cases hL
    obtain ⟨L0, hL0⟩ := bruhat_tits_resistance_limit_constructive p hp rho eps hrho0 hrho heps
    refine ⟨L0, ?_⟩
    intro n hn _ _
    change RatQ.abs (schurRes p rho n - schurResInf p rho) ≤ eps ∧
           RatQ.abs (schurResInf p rho - schurResInf p rho) ≤ eps
    refine ⟨hL0 n hn, ?_⟩
    rw [RatQ.sub_self, RatQ.abs_zero]
    exact RatQ.le_of_lt heps
  regimeCert := ⟨_, rfl⟩

/-- Bruhat-Tits critical/supercritical Schur recurrence (rho >= p): R_L >= L is unbounded. -/
def bruhatTitsPinchTower (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hge : RatQ.ofNat p ≤ rho) : ContinuumTower where
  category := .ultrametricTreeRG
  regime := .criticalPinchCollapse
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun n _ => RatInterval.point (schurRes p rho n)
  defect := fun n _ => schurRes p rho n
  defectNonneg := fun n _ =>
    RatQ.le_trans (RatQ.ofNat_le_ofNat (Nat.zero_le n))
      (bruhat_tits_critical_lower p hp rho hge n)
  towerTarget := none
  limitProof := fun _ h => by cases h
  regimeCert := ⟨rfl, fun B => by
    obtain ⟨K, hK⟩ := RatQ.archimedean_nat B
    exact ⟨K, fun n hn _ => RatQ.le_trans (RatQ.le_of_lt hK)
      (RatQ.le_trans (RatQ.ofNat_le_ofNat hn) (bruhat_tits_critical_lower p hp rho hge n))⟩⟩

/-- No finite RegReal limit exists for the pinch tower. -/
theorem bruhatTitsPinchTower_no_limit (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hge : RatQ.ofNat p ≤ rho) (L : RegReal) :
    ¬ TrajConvergesTo (bruhatTitsPinchTower p hp rho hge) (fun _ => ()) L := by
  intro hconv
  obtain ⟨N0, hN0⟩ := hconv 1 (by decide)
  have hbound : ∀ n : Nat, N0 ≤ n → schurRes p rho n ≤ L.approx N0 + 1 := by
    intro n hn
    have hlo : RatQ.abs (schurRes p rho n - L.approx N0) ≤ 1 :=
      (hN0 n hn N0 (Nat.le_refl N0)).1
    have hle := (RatQ.abs_le_iff.mp hlo).2
    have hadd := RatQ.add_le_add_right hle (L.approx N0)
    rwa [RatQ.sub_add_cancel, RatQ.add_comm 1] at hadd
  obtain ⟨K, hK⟩ := RatQ.archimedean_nat (L.approx N0 + 1)
  let N := Nat.max N0 K
  have h1 := bruhat_tits_critical_lower p hp rho hge N
  have h2 := hbound N (Nat.le_max_left N0 K)
  have h3 : RatQ.ofNat K ≤ RatQ.ofNat N := RatQ.ofNat_le_ofNat (Nat.le_max_right N0 K)
  exact RatQ.not_lt_of_le (RatQ.le_trans (RatQ.le_trans h3 h1) h2) hK

/-- Finite hitting-tail contraction [0, 1/(n+1)] for an operational semiring observable. -/
def strassenOperationalTower : ContinuumTower where
  category := .operationalSemiring
  regime := .constructiveCauchy
  State := fun _ => Unit
  proj := fun _ _ => ()
  obs := fun n _ => ⟨0, RatQ.invNat (n + 1), RatQ.invNat_nonneg (Nat.succ_pos n)⟩
  defect := fun n _ => RatQ.invNat (n + 1)
  defectNonneg := fun n _ => RatQ.invNat_nonneg (Nat.succ_pos n)
  towerTarget := some (RegReal.ofRat 0)
  limitProof := fun L hL _ _ eps heps => by
    cases hL
    let M := RatQ.ceilNat (RatQ.inv eps)
    refine ⟨M, ?_⟩
    intro n hn _ _
    change RatQ.abs ((0 : RatQ) - 0) ≤ eps ∧ RatQ.abs (RatQ.invNat (n + 1) - 0) ≤ eps
    refine ⟨by rw [RatQ.sub_self, RatQ.abs_zero]; exact RatQ.le_of_lt heps, ?_⟩
    rw [RatQ.sub_zero, RatQ.abs_of_nonneg (RatQ.invNat_nonneg (Nat.succ_pos n))]
    have h1 : RatQ.invNat (n + 1) ≤ RatQ.invNat (M + 1) :=
      RatQ.invNat_le_invNat (Nat.succ_pos M) (Nat.succ_le_succ hn)
    exact RatQ.le_trans h1 (RatQ.invNat_le_of_pos heps)
  regimeCert := ⟨_, rfl⟩

/-- Total lifting defect after k steps: the sum over the 4 states of
    |k-step lifted evolution - lift of the k-step quotient evolution|. -/
def lumpDefect (P : Fin 4 → Fin 4 → RatQ) (r s : RatQ) (st : RatQ × RatQ) (k : Nat) : RatQ :=
  RatQ.abs (chainIter P k (blockLift st) 0 - blockLift (lumpIter2 r s k st) 0) +
  RatQ.abs (chainIter P k (blockLift st) 1 - blockLift (lumpIter2 r s k st) 1) +
  RatQ.abs (chainIter P k (blockLift st) 2 - blockLift (lumpIter2 r s k st) 2) +
  RatQ.abs (chainIter P k (blockLift st) 3 - blockLift (lumpIter2 r s k st) 3)

/-- For a lumpable chain the lifting defect is zero after every number of steps. -/
theorem lumpDefect_zero (P : Fin 4 → Fin 4 → RatQ) (r s : RatQ) (h : IsLumpable2 P r s)
    (st : RatQ × RatQ) (k : Nat) : lumpDefect P r s st k = 0 := by
  unfold lumpDefect
  rw [two_block_markov_lumpability_exact P r s h st k]
  simp only [RatQ.sub_self, RatQ.abs_zero, RatQ.add_zero]

/-- Lumpable Boltzmann tower: the k-step lifting defect of the concrete 4-state chain,
    computed at every level and proved to be 0. -/
def boltzmannLumpabilityTower (st : RatQ × RatQ) : ContinuumTower :=
  certifiedFixedPointTower .quotientMarkovBoltz
    (fun k => lumpDefect exampleLumpableChain (RatQ.mk 1 4) (RatQ.mk 1 3) st k) 0
    (lumpDefect_zero _ _ _ exampleLumpableChain_lumpable st)

/-- Three-way partition of spherical codes and root shells by rationality of pi-periods. -/
inductive PiDichotomyClass where
  | dualPiRational                 -- S^1 with N in {4,6,8,12}, A_2, D_4, E_8
  | packingRationalCoveringDefect  -- icosahedral shells V_120, V_600, V_720
  | dualPiDefect                   -- N = 10 decagon (cos(pi/5) irrational)
  deriving DecidableEq, Repr

def piDichotomyRegime : PiDichotomyClass → LimitRegime
  | .dualPiRational => .exactFixedPoint
  | .packingRationalCoveringDefect => .algebraicObstruction
  | .dualPiDefect => .algebraicObstruction

theorem piDichotomy_exhaustive (c : PiDichotomyClass) :
    piDichotomyRegime c = .exactFixedPoint ∨ piDichotomyRegime c = .algebraicObstruction := by
  cases c <;> simp [piDichotomyRegime]

/-- Axiom-tier rank invariant of a declared axiom profile. -/
def axiomTierRankTower (axs : List AxiomKind) : ContinuumTower :=
  exactFixedPointTower .metaReductionGraph (RatQ.ofNat (tierRank (classifyProfile axs)))

/-! ### Part 6: Semantic regime theorem and coverage -/

/-- What each limit regime asserts along a particular trajectory. -/
abbrev RegimeHoldsAlong (T : ContinuumTower) (traj : (n : Nat) → T.State n) : Prop :=
  match T.regime with
  | .exactFixedPoint => ∃ c : RatQ, ∀ n, T.obs n (traj n) = RatInterval.point c
  | .constructiveCauchy => ∃ L : RegReal, TrajConvergesTo T traj L
  | .criticalPinchCollapse => ∀ L : RegReal, ¬ TrajConvergesTo T traj L
  | .algebraicObstruction => ∃ b c : Int, (∀ q : RatQ, quadEval b c q ≠ 0) ∧
      ∀ n, quadEval b c (T.obs n (traj n)).lo ≤ 0 ∧ 0 ≤ quadEval b c (T.obs n (traj n)).hi

/-- Every tower satisfies the semantics of its declared regime along every coherent
    trajectory: fixed points are constant, Cauchy towers converge, pinch towers have no
    limit, and obstruction towers bracket an irrational quadratic root. -/
theorem regime_holds_along (T : ContinuumTower) (traj : (n : Nat) → T.State n)
    (htraj : IsProjectiveTraj T traj) : RegimeHoldsAlong T traj := by
  have hc := T.regimeCert
  have hlim := T.limitProof
  unfold RegimeHoldsAlong
  revert hc
  generalize T.regime = r
  intro hc
  cases r with
  | exactFixedPoint =>
    obtain ⟨c, hcst⟩ := hc
    exact ⟨c, fun n => hcst n (traj n)⟩
  | constructiveCauchy =>
    obtain ⟨L, hL⟩ := hc
    exact ⟨L, hlim L hL traj htraj⟩
  | criticalPinchCollapse =>
    obtain ⟨_, hub⟩ := hc
    intro L hconv
    obtain ⟨N0, hN0⟩ := hconv 1 (by decide)
    obtain ⟨n0, hn0⟩ := hub (L.approx N0 + 1 + 1)
    let n := Nat.max N0 n0
    have h1 : RatQ.abs ((T.obs n (traj n)).lo - L.approx N0) ≤ 1 :=
      (hN0 n (Nat.le_max_left N0 n0) N0 (Nat.le_refl N0)).1
    have hle := (RatQ.abs_le_iff.mp h1).2
    have hadd := RatQ.add_le_add_right hle (L.approx N0)
    rw [RatQ.sub_add_cancel, RatQ.add_comm 1] at hadd
    have h2 := hn0 n (Nat.le_max_right N0 n0) (traj n)
    have hlt : L.approx N0 + 1 < L.approx N0 + 1 + 1 := by
      have := RatQ.add_lt_add_left (by decide : (0 : RatQ) < 1) (L.approx N0 + 1)
      rwa [RatQ.add_zero] at this
    exact RatQ.not_lt_of_le (RatQ.le_trans h2 hadd) hlt
  | algebraicObstruction =>
    obtain ⟨_, b, c, hno, hbr⟩ := hc
    exact ⟨b, c, hno, fun n => hbr n (traj n)⟩

private theorem inhabit_with (T : ContinuumTower) (traj : (n : Nat) → T.State n)
    (htraj : IsProjectiveTraj T traj) :
    ∃ traj : (n : Nat) → T.State n, IsProjectiveTraj T traj ∧ RegimeHoldsAlong T traj :=
  ⟨traj, htraj, regime_holds_along T traj htraj⟩

/-- Coverage theorem: every observer category and every limit regime is inhabited by a
    concrete tower with a coherent trajectory along which the regime's semantics hold
    (convergence, divergence, constancy or an irrational-root bracket). -/
theorem all_categories_and_regimes_inhabited :
    (∀ cat : ObserverCategory, ∃ T : ContinuumTower, T.category = cat ∧
      ∃ traj : (n : Nat) → T.State n, IsProjectiveTraj T traj ∧ RegimeHoldsAlong T traj) ∧
    (∀ reg : LimitRegime, ∃ T : ContinuumTower, T.regime = reg ∧
      ∃ traj : (n : Nat) → T.State n, IsProjectiveTraj T traj ∧ RegimeHoldsAlong T traj) := by
  constructor
  · intro cat
    cases cat with
    | sphericalPeriodRing =>
      exact ⟨steklovRieszTower 1 (Nat.le_refl 1), rfl,
        inhabit_with _ piLoCandidates (fun _ => rfl)⟩
    | kreinQ =>
      exact ⟨kreinRealTower 2 (by decide) (1, 1), rfl,
        inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
    | ptKreinQI =>
      exact ⟨kahlerPTKreinTower (fun n i => RatQ.ofNat (n + i.val)), rfl,
        inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
    | ultrametricTreeRG =>
      exact ⟨bruhatTitsSubcriticalTower 2 (Nat.le_refl 2) 1 (by decide) (by decide), rfl,
        inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
    | operationalSemiring =>
      exact ⟨strassenOperationalTower, rfl, inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
    | quotientMarkovBoltz =>
      exact ⟨boltzmannLumpabilityTower (RatQ.mk 3 5, RatQ.mk 7 11), rfl,
        inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
    | metaReductionGraph =>
      exact ⟨axiomTierRankTower [.propextKind, .quotSoundKind], rfl,
        inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
  · intro reg
    cases reg with
    | exactFixedPoint =>
      exact ⟨fourDesignFixedPointTower, rfl, inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
    | constructiveCauchy =>
      exact ⟨steklovRieszTower 1 (Nat.le_refl 1), rfl,
        inhabit_with _ piHiCandidates (fun _ => rfl)⟩
    | criticalPinchCollapse =>
      exact ⟨bruhatTitsPinchTower 2 (Nat.le_refl 2) 2 (by decide), rfl,
        inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩
    | algebraicObstruction =>
      exact ⟨steklovN10ObstructionTower, rfl, inhabit_with _ (fun _ => ()) (fun _ => rfl)⟩

end ContinuumCore.ContinuumBridge
