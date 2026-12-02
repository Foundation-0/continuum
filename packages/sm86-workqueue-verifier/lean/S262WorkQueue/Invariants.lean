/-
SPDX-License-Identifier: Apache-2.0
Ampere sm_86 Persistent Work-Queue Verifier — Parametric Universal Safety, Conservation, No-Double-Claim,
Last-Arriver Uniqueness, Deadlock-Freedom, and Bounded Existential Progress Proofs
for ALL capacities `cap >= 1` and ALL persistent CTA counts `w >= 1`.
-/

import S262WorkQueue.Model

namespace S262WorkQueue

/-- Every currently in-flight claimed ticket is strictly below `bound`. -/
def AllClaimedLt (ws : List WorkerPhase) (bound : Nat) : Prop :=
  ∀ i t, getWorker ws i = some (WorkerPhase.claimed t) → t < bound

/-- No two distinct persistent CTAs ever hold the same in-flight ticket. -/
def NoDoubleClaim (ws : List WorkerPhase) : Prop :=
  ∀ i j t1 t2,
    getWorker ws i = some (WorkerPhase.claimed t1) →
    getWorker ws j = some (WorkerPhase.claimed t2) →
    t1 = t2 → i = j

/-- Master inductive safety invariant of the lock-free persistent GPU work-queue. -/
structure SafeInv (cap w : Nat) (s : QueueState) : Prop where
  capEq : s.capacity = cap
  workersLen : s.workers.length = w
  ticketLeCap : s.nextTicket ≤ s.capacity
  conservation : s.completedCount + countClaimed s.workers = s.nextTicket
  completedLeCount : countCompleted s.workers ≤ s.completedCount
  fencePublished : s.publishedCount = s.completedCount
  epochAligned : s.drainedEpochs = s.epoch
  claimedLt : AllClaimedLt s.workers s.nextTicket
  noDoubleClaim : NoDoubleClaim s.workers

/-- Base case: `initState cap w` satisfies `SafeInv cap w`. -/
theorem initState_safe (cap w : Nat) : SafeInv cap w (initState cap w) := by
  refine
    { capEq := rfl
      workersLen := initWorkers_length w
      ticketLeCap := Nat.zero_le cap
      conservation := ?_
      completedLeCount := ?_
      fencePublished := rfl
      epochAligned := rfl
      claimedLt := ?_
      noDoubleClaim := ?_ }
  · change 0 + countClaimed (initWorkers w) = 0
    rw [countClaimed_initWorkers w]
  · change countCompleted (initWorkers w) ≤ 0
    rw [countCompleted_initWorkers w]
    exact Nat.le_refl 0
  · intro i t hGet
    change getWorker (initWorkers w) i = some (WorkerPhase.claimed t) at hGet
    rcases getWorker_initWorkers_none_or_idle w i with hNone | hIdle
    · rw [hNone] at hGet
      cases hGet
    · rw [hIdle] at hGet
      cases hGet
  · intro i j t1 t2 h1 _ _
    change getWorker (initWorkers w) i = some (WorkerPhase.claimed t1) at h1
    rcases getWorker_initWorkers_none_or_idle w i with hNone | hIdle
    · rw [hNone] at h1
      cases h1
    · rw [hIdle] at h1
      cases h1

/-- Preservation of `SafeInv cap w` under every atomic `Step`. -/
theorem step_preserves_safe (cap w : Nat) (s s' : QueueState) (a : Action)
    (hSafe : SafeInv cap w s) (hStep : Step s a s') :
    SafeInv cap w s' := by
  cases hStep with
  | claim wid hIdle hLt =>
    refine
      { capEq := hSafe.capEq
        workersLen := ?_
        ticketLeCap := hLt
        conservation := ?_
        completedLeCount := ?_
        fencePublished := hSafe.fencePublished
        epochAligned := hSafe.epochAligned
        claimedLt := ?_
        noDoubleClaim := ?_ }
    · exact Eq.trans (setWorker_length s.workers wid (WorkerPhase.claimed s.nextTicket)) hSafe.workersLen
    · change s.completedCount + countClaimed (setWorker s.workers wid (WorkerPhase.claimed s.nextTicket)) =
        s.nextTicket + 1
      rw [countClaimed_setWorker_idle_to_claimed s.workers wid s.nextTicket hIdle]
      have hCons := hSafe.conservation
      omega
    · change countCompleted (setWorker s.workers wid (WorkerPhase.claimed s.nextTicket)) ≤ s.completedCount
      rw [countCompleted_setWorker_idle_to_claimed s.workers wid s.nextTicket hIdle]
      exact hSafe.completedLeCount
    · intro i t hGet
      if hEq : wid = i then
        rw [← hEq] at hGet
        have hSame := getWorker_setWorker_same s.workers wid WorkerPhase.idle (WorkerPhase.claimed s.nextTicket) hIdle
        rw [hSame] at hGet
        injection hGet with hPhase
        injection hPhase with hT
        rw [← hT]
        exact Nat.lt_succ_self s.nextTicket
      else
        have hNe := getWorker_setWorker_ne s.workers wid i (WorkerPhase.claimed s.nextTicket) hEq
        rw [hNe] at hGet
        exact Nat.lt_succ_of_lt (hSafe.claimedLt i t hGet)
    · intro i j t1 t2 h1 h2 hT
      if hi : wid = i then
        if hj : wid = j then
          exact Eq.trans hi.symm hj
        else
          rw [← hi] at h1
          have hSame := getWorker_setWorker_same s.workers wid WorkerPhase.idle (WorkerPhase.claimed s.nextTicket) hIdle
          rw [hSame] at h1
          injection h1 with hP1
          injection hP1 with hT1
          have hNeJ := getWorker_setWorker_ne s.workers wid j (WorkerPhase.claimed s.nextTicket) hj
          rw [hNeJ] at h2
          have hLt2 : t2 < s.nextTicket := hSafe.claimedLt j t2 h2
          rw [← hT, ← hT1] at hLt2
          exact False.elim (Nat.lt_irrefl s.nextTicket hLt2)
      else
        if hj : wid = j then
          rw [← hj] at h2
          have hSame := getWorker_setWorker_same s.workers wid WorkerPhase.idle (WorkerPhase.claimed s.nextTicket) hIdle
          rw [hSame] at h2
          injection h2 with hP2
          injection hP2 with hT2
          have hNeI := getWorker_setWorker_ne s.workers wid i (WorkerPhase.claimed s.nextTicket) hi
          rw [hNeI] at h1
          have hLt1 : t1 < s.nextTicket := hSafe.claimedLt i t1 h1
          rw [hT, ← hT2] at hLt1
          exact False.elim (Nat.lt_irrefl s.nextTicket hLt1)
        else
          have hNeI := getWorker_setWorker_ne s.workers wid i (WorkerPhase.claimed s.nextTicket) hi
          have hNeJ := getWorker_setWorker_ne s.workers wid j (WorkerPhase.claimed s.nextTicket) hj
          rw [hNeI] at h1
          rw [hNeJ] at h2
          exact hSafe.noDoubleClaim i j t1 t2 h1 h2 hT
  | finish wid t hClaimed =>
    refine
      { capEq := hSafe.capEq
        workersLen := ?_
        ticketLeCap := hSafe.ticketLeCap
        conservation := ?_
        completedLeCount := ?_
        fencePublished := ?_
        epochAligned := hSafe.epochAligned
        claimedLt := ?_
        noDoubleClaim := ?_ }
    · exact Eq.trans (setWorker_length s.workers wid (WorkerPhase.completed t)) hSafe.workersLen
    · change (s.completedCount + 1) + countClaimed (setWorker s.workers wid (WorkerPhase.completed t)) = s.nextTicket
      have hDec := countClaimed_setWorker_claimed_to_completed s.workers wid t hClaimed
      have hCons := hSafe.conservation
      omega
    · change countCompleted (setWorker s.workers wid (WorkerPhase.completed t)) ≤ s.completedCount + 1
      rw [countCompleted_setWorker_claimed_to_completed s.workers wid t hClaimed]
      have hCompLe := hSafe.completedLeCount
      omega
    · change s.publishedCount + 1 = s.completedCount + 1
      rw [hSafe.fencePublished]
    · intro i t' hGet
      if hEq : wid = i then
        rw [← hEq] at hGet
        have hSame := getWorker_setWorker_same s.workers wid (WorkerPhase.claimed t) (WorkerPhase.completed t) hClaimed
        rw [hSame] at hGet
        cases hGet
      else
        have hNe := getWorker_setWorker_ne s.workers wid i (WorkerPhase.completed t) hEq
        rw [hNe] at hGet
        exact hSafe.claimedLt i t' hGet
    · intro i j t1 t2 h1 h2 hT
      if hi : wid = i then
        rw [← hi] at h1
        have hSame := getWorker_setWorker_same s.workers wid (WorkerPhase.claimed t) (WorkerPhase.completed t) hClaimed
        rw [hSame] at h1
        cases h1
      else if hj : wid = j then
        rw [← hj] at h2
        have hSame := getWorker_setWorker_same s.workers wid (WorkerPhase.claimed t) (WorkerPhase.completed t) hClaimed
        rw [hSame] at h2
        cases h2
      else
        have hNeI := getWorker_setWorker_ne s.workers wid i (WorkerPhase.completed t) hi
        have hNeJ := getWorker_setWorker_ne s.workers wid j (WorkerPhase.completed t) hj
        rw [hNeI] at h1
        rw [hNeJ] at h2
        exact hSafe.noDoubleClaim i j t1 t2 h1 h2 hT
  | retire wid t hComp =>
    refine
      { capEq := hSafe.capEq
        workersLen := ?_
        ticketLeCap := hSafe.ticketLeCap
        conservation := ?_
        completedLeCount := ?_
        fencePublished := hSafe.fencePublished
        epochAligned := hSafe.epochAligned
        claimedLt := ?_
        noDoubleClaim := ?_ }
    · exact Eq.trans (setWorker_length s.workers wid WorkerPhase.idle) hSafe.workersLen
    · change s.completedCount + countClaimed (setWorker s.workers wid WorkerPhase.idle) = s.nextTicket
      rw [countClaimed_setWorker_completed_to_idle s.workers wid t hComp]
      exact hSafe.conservation
    · change countCompleted (setWorker s.workers wid WorkerPhase.idle) ≤ s.completedCount
      have hDec := countCompleted_setWorker_completed_to_idle s.workers wid t hComp
      have hCompLe := hSafe.completedLeCount
      omega
    · intro i t' hGet
      if hEq : wid = i then
        rw [← hEq] at hGet
        have hSame := getWorker_setWorker_same s.workers wid (WorkerPhase.completed t) WorkerPhase.idle hComp
        rw [hSame] at hGet
        cases hGet
      else
        have hNe := getWorker_setWorker_ne s.workers wid i WorkerPhase.idle hEq
        rw [hNe] at hGet
        exact hSafe.claimedLt i t' hGet
    · intro i j t1 t2 h1 h2 hT
      if hi : wid = i then
        rw [← hi] at h1
        have hSame := getWorker_setWorker_same s.workers wid (WorkerPhase.completed t) WorkerPhase.idle hComp
        rw [hSame] at h1
        cases h1
      else if hj : wid = j then
        rw [← hj] at h2
        have hSame := getWorker_setWorker_same s.workers wid (WorkerPhase.completed t) WorkerPhase.idle hComp
        rw [hSame] at h2
        cases h2
      else
        have hNeI := getWorker_setWorker_ne s.workers wid i WorkerPhase.idle hi
        have hNeJ := getWorker_setWorker_ne s.workers wid j WorkerPhase.idle hj
        rw [hNeI] at h1
        rw [hNeJ] at h2
        exact hSafe.noDoubleClaim i j t1 t2 h1 h2 hT
  | drainAdvance _ _ _ _ hZero =>
    refine
      { capEq := hSafe.capEq
        workersLen := ?_
        ticketLeCap := Nat.zero_le s.capacity
        conservation := ?_
        completedLeCount := ?_
        fencePublished := rfl
        epochAligned := ?_
        claimedLt := ?_
        noDoubleClaim := ?_ }
    · exact Eq.trans (resetWorkers_length s.workers) hSafe.workersLen
    · change 0 + countClaimed (resetWorkers s.workers) = 0
      rw [countClaimed_resetWorkers s.workers, hZero]
    · change countCompleted (resetWorkers s.workers) ≤ 0
      rw [countCompleted_resetWorkers s.workers]
      exact Nat.le_refl 0
    · change s.drainedEpochs + 1 = s.epoch + 1
      rw [hSafe.epochAligned]
    · intro i t hGet
      have hOld := getWorker_resetWorkers_claimed s.workers i t hGet
      exact False.elim (countClaimed_eq_zero_no_claimed s.workers hZero i t hOld)
    · intro i j t1 t2 h1 _ _
      have hOld := getWorker_resetWorkers_claimed s.workers i t1 h1
      exact False.elim (countClaimed_eq_zero_no_claimed s.workers hZero i t1 hOld)

/-- Master reachability theorem: EVERY reachable state satisfies `SafeInv cap w`. -/
theorem reachable_safe (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) :
    SafeInv cap w s := by
  induction hReach with
  | refl => exact initState_safe cap w
  | tail _ hStep ih => exact step_preserves_safe cap w _ _ _ ih hStep

-- Named Safety Corollaries

theorem reachable_workers_length (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) : s.workers.length = w :=
  (reachable_safe cap w s hReach).workersLen

theorem reachable_nextTicket_le_capacity (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) : s.nextTicket ≤ s.capacity :=
  (reachable_safe cap w s hReach).ticketLeCap

theorem reachable_completed_le_nextTicket (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) : s.completedCount ≤ s.nextTicket := by
  have hCons := (reachable_safe cap w s hReach).conservation
  omega

theorem reachable_completed_le_capacity (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) : s.completedCount ≤ s.capacity := by
  have hSafe := reachable_safe cap w s hReach
  have h1 := hSafe.conservation
  have h2 := hSafe.ticketLeCap
  omega

theorem reachable_conservation_law (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) :
    s.completedCount + countClaimed s.workers = s.nextTicket :=
  (reachable_safe cap w s hReach).conservation

theorem reachable_fence_published_eq_completed (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) :
    s.publishedCount = s.completedCount :=
  (reachable_safe cap w s hReach).fencePublished

theorem reachable_no_double_claim (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) :
    NoDoubleClaim s.workers :=
  (reachable_safe cap w s hReach).noDoubleClaim

theorem reachable_claimed_ticket_lt_nextTicket (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) :
    AllClaimedLt s.workers s.nextTicket :=
  (reachable_safe cap w s hReach).claimedLt

theorem reachable_epoch_eq_drained (cap w : Nat) (s : QueueState)
    (hReach : Reachable (initState cap w) s) :
    s.drainedEpochs = s.epoch :=
  (reachable_safe cap w s hReach).epochAligned

-- Monotonicity, Drain Safety, & Last-Arriver Uniqueness

/-- Global epoch counter never decreases on any transition. -/
theorem step_epoch_monotonic (s s' : QueueState) (a : Action) (hStep : Step s a s') :
    s.epoch ≤ s'.epoch := by
  cases hStep with
  | claim _ _ _ => exact Nat.le_refl _
  | finish _ _ _ => exact Nat.le_refl _
  | retire _ _ _ => exact Nat.le_refl _
  | drainAdvance _ _ _ _ _ => exact Nat.le_succ _

/-- Global epoch counter is monotonic across arbitrary reachable traces. -/
theorem reachable_epoch_monotonic (s1 s2 : QueueState) (hReach : Reachable s1 s2) :
    s1.epoch ≤ s2.epoch := by
  induction hReach with
  | refl => exact Nat.le_refl _
  | tail _ hStep ih => exact Nat.le_trans ih (step_epoch_monotonic _ _ _ hStep)

/-- Within any single epoch, the atomic ticket counter `nextTicket` is monotonic. -/
theorem intra_epoch_ticket_monotonic (s s' : QueueState) (a : Action)
    (hStep : Step s a s') (hSameEpoch : s'.epoch = s.epoch) :
    s.nextTicket ≤ s'.nextTicket := by
  cases hStep with
  | claim _ _ _ => exact Nat.le_succ _
  | finish _ _ _ => exact Nat.le_refl _
  | retire _ _ _ => exact Nat.le_refl _
  | drainAdvance _ _ _ _ _ =>
    change s.epoch + 1 = s.epoch at hSameEpoch
    omega

/-- Within any single epoch, `completedCount` is monotonic. -/
theorem intra_epoch_completed_monotonic (s s' : QueueState) (a : Action)
    (hStep : Step s a s') (hSameEpoch : s'.epoch = s.epoch) :
    s.completedCount ≤ s'.completedCount := by
  cases hStep with
  | claim _ _ _ => exact Nat.le_refl _
  | finish _ _ _ => exact Nat.le_succ _
  | retire _ _ _ => exact Nat.le_refl _
  | drainAdvance _ _ _ _ _ =>
    change s.epoch + 1 = s.epoch at hSameEpoch
    omega

/-- Drain transition strictly requires full issue, full completion, full fence publish, and 0 in-flight CTAs. -/
theorem drain_requires_full_completion_and_zero_inflight (s s' : QueueState)
    (hDrain : Step s Action.drainAdvance s') :
    s.nextTicket = s.capacity ∧
    s.completedCount = s.capacity ∧
    s.publishedCount = s.capacity ∧
    countClaimed s.workers = 0 := by
  cases hDrain with
  | drainAdvance _ hNext hComp hPub hZero =>
    exact ⟨hNext, hComp, hPub, hZero⟩

/-- Last-arriver uniqueness: when a CTA's `finish` reaches `completedCount = capacity`,
    it was uniquely the `(capacity - 1 -> capacity)` arriver, zero in-flight CTAs remain,
    and no second CTA can execute `finish` in the same epoch. -/
theorem last_arriver_unique (cap w : Nat) (s s' : QueueState) (wid : Nat)
    (hSafe : SafeInv cap w s)
    (hFin : Step s (Action.finish wid) s')
    (hLast : s'.completedCount = s.capacity) :
    s.completedCount + 1 = s.capacity ∧
    countClaimed s'.workers = 0 ∧
    (∀ wid2 s2, ¬ Step s' (Action.finish wid2) s2) := by
  have hSafe' := step_preserves_safe cap w s s' (Action.finish wid) hSafe hFin
  match hFin with
  | Step.finish _ _ t _ =>
    have hCons' := hSafe'.conservation
    have hLe := hSafe.ticketLeCap
    have hZero : countClaimed (setWorker s.workers wid (WorkerPhase.completed t)) = 0 := by
      change (s.completedCount + 1) + countClaimed (setWorker s.workers wid (WorkerPhase.completed t)) =
        s.nextTicket at hCons'
      change s.completedCount + 1 = s.capacity at hLast
      omega
    refine ⟨hLast, hZero, ?_⟩
    intro wid2 s2 hFin2
    match hFin2 with
    | Step.finish _ _ t2 hClaimed2 =>
      exact countClaimed_eq_zero_no_claimed _ hZero wid2 t2 hClaimed2

-- Exact Lyapunov Progress Measure, Deadlock Freedom, & Bounded Existential Progress

/-- Exact intra-epoch Lyapunov progress potential:
    strictly drops by 1 on every `claim`, `finish`, or `retire` step;
    equals 0 iff every ticket is completed & retired and `drainAdvance` is enabled. -/
def workMeasure (s : QueueState) : Nat :=
  3 * (s.capacity - s.nextTicket) + 2 * countClaimed s.workers + countCompleted s.workers

/-- Every intra-epoch transition strictly decreases `workMeasure` by exactly 1. -/
theorem intra_epoch_step_decreases_workMeasure (s s' : QueueState) (a : Action)
    (hStep : Step s a s') (hSameEpoch : s'.epoch = s.epoch) :
    workMeasure s' + 1 = workMeasure s := by
  cases hStep with
  | claim wid hIdle hLt =>
    unfold workMeasure
    have hC := countClaimed_setWorker_idle_to_claimed s.workers wid s.nextTicket hIdle
    have hD := countCompleted_setWorker_idle_to_claimed s.workers wid s.nextTicket hIdle
    change 3 * (s.capacity - (s.nextTicket + 1)) +
      2 * countClaimed (setWorker s.workers wid (WorkerPhase.claimed s.nextTicket)) +
      countCompleted (setWorker s.workers wid (WorkerPhase.claimed s.nextTicket)) + 1 =
      3 * (s.capacity - s.nextTicket) + 2 * countClaimed s.workers + countCompleted s.workers
    rw [hC, hD]
    omega
  | finish wid t hClaimed =>
    unfold workMeasure
    have hC := countClaimed_setWorker_claimed_to_completed s.workers wid t hClaimed
    have hD := countCompleted_setWorker_claimed_to_completed s.workers wid t hClaimed
    change 3 * (s.capacity - s.nextTicket) +
      2 * countClaimed (setWorker s.workers wid (WorkerPhase.completed t)) +
      countCompleted (setWorker s.workers wid (WorkerPhase.completed t)) + 1 =
      3 * (s.capacity - s.nextTicket) + 2 * countClaimed s.workers + countCompleted s.workers
    omega
  | retire wid t hComp =>
    unfold workMeasure
    have hC := countClaimed_setWorker_completed_to_idle s.workers wid t hComp
    have hD := countCompleted_setWorker_completed_to_idle s.workers wid t hComp
    change 3 * (s.capacity - s.nextTicket) +
      2 * countClaimed (setWorker s.workers wid WorkerPhase.idle) +
      countCompleted (setWorker s.workers wid WorkerPhase.idle) + 1 =
      3 * (s.capacity - s.nextTicket) + 2 * countClaimed s.workers + countCompleted s.workers
    rw [hC]
    omega
  | drainAdvance _ _ _ _ _ =>
    change s.epoch + 1 = s.epoch at hSameEpoch
    omega

/-- Tight upper bound: for any safe state, `workMeasure s ≤ 3 * s.capacity`. -/
theorem workMeasure_le_three_cap (cap w : Nat) (s : QueueState)
    (hSafe : SafeInv cap w s) :
    workMeasure s ≤ 3 * s.capacity := by
  unfold workMeasure
  have hCompLe := hSafe.completedLeCount
  have hCons := hSafe.conservation
  have hLe := hSafe.ticketLeCap
  omega

/-- Stronger exact bound when all workers are idle at start of epoch: `workMeasure (initState cap w) = 3 * cap`. -/
theorem workMeasure_initState (cap w : Nat) :
    workMeasure (initState cap w) = 3 * cap := by
  unfold workMeasure
  change 3 * (cap - 0) + 2 * countClaimed (initWorkers w) + countCompleted (initWorkers w) = 3 * cap
  rw [countClaimed_initWorkers w, countCompleted_initWorkers w]
  omega

/-- When `workMeasure s = 0` in a safe state with `0 < cap`, `drainAdvance` is enabled. -/
theorem workMeasure_zero_enables_drain (cap w : Nat) (s : QueueState)
    (hSafe : SafeInv cap w s) (hCap : 0 < cap) (hZeroM : workMeasure s = 0) :
    ∃ s', Step s Action.drainAdvance s' := by
  unfold workMeasure at hZeroM
  have hCapEq := hSafe.capEq
  have hLe := hSafe.ticketLeCap
  have hCons := hSafe.conservation
  have hPub := hSafe.fencePublished
  have hCapPos : 0 < s.capacity := by omega
  have hNext : s.nextTicket = s.capacity := by omega
  have hZeroC : countClaimed s.workers = 0 := by omega
  have hComp : s.completedCount = s.capacity := by omega
  have hPubEq : s.publishedCount = s.capacity := by omega
  exact ⟨_, Step.drainAdvance s hCapPos hNext hComp hPubEq hZeroC⟩

/-- Whenever `0 < workMeasure s` in a safe state with `0 < w`, there is an enabled intra-epoch step
    that drops `workMeasure` by 1 while keeping `epoch` unchanged. -/
theorem positive_workMeasure_has_intra_epoch_step (cap w : Nat) (s : QueueState)
    (hSafe : SafeInv cap w s) (hW : 0 < w) (hPosM : 0 < workMeasure s) :
    ∃ a s', Step s a s' ∧ s'.epoch = s.epoch ∧ workMeasure s' + 1 = workMeasure s := by
  if hC : 0 < countClaimed s.workers then
    rcases exists_claimed_of_countClaimed_pos s.workers hC with ⟨wid, t, hGet⟩
    have hStep := Step.finish s wid t hGet
    have hDec := intra_epoch_step_decreases_workMeasure s _ (Action.finish wid) hStep rfl
    exact ⟨Action.finish wid, _, hStep, rfl, hDec⟩
  else if hD : 0 < countCompleted s.workers then
    rcases exists_completed_of_countCompleted_pos s.workers hD with ⟨wid, t, hGet⟩
    have hStep := Step.retire s wid t hGet
    have hDec := intra_epoch_step_decreases_workMeasure s _ (Action.retire wid) hStep rfl
    exact ⟨Action.retire wid, _, hStep, rfl, hDec⟩
  else
    have hPart := count_partition s.workers
    have hLen := hSafe.workersLen
    have hIdlePos : 0 < countIdle s.workers := by omega
    rcases exists_idle_of_countIdle_pos s.workers hIdlePos with ⟨wid, hGet⟩
    have hLt : s.nextTicket < s.capacity := by
      unfold workMeasure at hPosM
      omega
    have hStep := Step.claim s wid hGet hLt
    have hDec := intra_epoch_step_decreases_workMeasure s _ (Action.claim wid) hStep rfl
    exact ⟨Action.claim wid, _, hStep, rfl, hDec⟩

/-- Deadlock freedom for any safe state with `cap > 0` and `w > 0`. -/
theorem no_deadlock_of_safe (cap w : Nat) (s : QueueState)
    (hSafe : SafeInv cap w s) (hCap : 0 < cap) (hW : 0 < w) :
    ∃ a s', Step s a s' := by
  if hM : workMeasure s = 0 then
    rcases workMeasure_zero_enables_drain cap w s hSafe hCap hM with ⟨s', hDrain⟩
    exact ⟨Action.drainAdvance, s', hDrain⟩
  else
    have hPosM : 0 < workMeasure s := Nat.pos_of_ne_zero hM
    rcases positive_workMeasure_has_intra_epoch_step cap w s hSafe hW hPosM with ⟨a, s', hStep, _, _⟩
    exact ⟨a, s', hStep⟩

/-- Deadlock freedom for EVERY reachable state with `cap > 0` and `w > 0`. -/
theorem no_deadlock_reachable (cap w : Nat) (s : QueueState)
    (hCap : 0 < cap) (hW : 0 < w) (hReach : Reachable (initState cap w) s) :
    ∃ a s', Step s a s' :=
  no_deadlock_of_safe cap w s (reachable_safe cap w s hReach) hCap hW

/-- 1-step claim enabledness: any idle CTA has an enabled `claim` transition whenever tickets remain
    (single-step availability; does not assume fair scheduling across individual CTAs). -/
theorem idle_worker_claim_enabled (s : QueueState) (wid : Nat)
    (hIdle : getWorker s.workers wid = some WorkerPhase.idle)
    (hLt : s.nextTicket < s.capacity) :
    ∃ s', Step s (Action.claim wid) s' :=
  ⟨_, Step.claim s wid hIdle hLt⟩

/-- 1-step finish enabledness: any CTA holding a claimed ticket has an enabled `finish` transition. -/
theorem claimed_worker_can_finish (s : QueueState) (wid t : Nat)
    (hClaimed : getWorker s.workers wid = some (WorkerPhase.claimed t)) :
    ∃ s', Step s (Action.finish wid) s' :=
  ⟨_, Step.finish s wid t hClaimed⟩

/-- Bounded existential epoch-drain reachability (`EF` within `workMeasure s + 1 <= 3*cap + 1` steps):
    from ANY safe state `s` with `cap > 0, w > 0`, there EXISTS a valid trace of length
    `workMeasure s + 1` reaching `epoch = s.epoch + 1` (existential `EF` progress from every
    safe state; does not assume fair scheduling across individual CTAs). -/
theorem epoch_drain_within_workMeasure (cap w : Nat) (hCap : 0 < cap) (hW : 0 < w) :
    ∀ n s, SafeInv cap w s → workMeasure s = n →
      ∃ sDrain, ReachableWithin (n + 1) s sDrain ∧ sDrain.epoch = s.epoch + 1 := by
  intro n
  induction n with
  | zero =>
    intro s hSafe hZero
    rcases workMeasure_zero_enables_drain cap w s hSafe hCap hZero with ⟨s', hDrain⟩
    have hEp : s'.epoch = s.epoch + 1 := by
      cases hDrain
      rfl
    exact ⟨s', ReachableWithin.step hDrain (ReachableWithin.zero s'), hEp⟩
  | succ k ih =>
    intro s hSafe hEq
    have hPosM : 0 < workMeasure s := by omega
    rcases positive_workMeasure_has_intra_epoch_step cap w s hSafe hW hPosM with
      ⟨a, s1, hStep, hSameEp, hDec⟩
    have hSafe1 := step_preserves_safe cap w s s1 a hSafe hStep
    have hM1 : workMeasure s1 = k := by omega
    rcases ih s1 hSafe1 hM1 with ⟨sDrain, hWithin, hEpDrain⟩
    have hEpFinal : sDrain.epoch = s.epoch + 1 := by omega
    exact ⟨sDrain, ReachableWithin.step hStep hWithin, hEpFinal⟩

/-- Universal bounded progress corollary for EVERY reachable state. -/
theorem reachable_can_drain_epoch (cap w : Nat) (s : QueueState)
    (hCap : 0 < cap) (hW : 0 < w) (hReach : Reachable (initState cap w) s) :
    ∃ sDrain, ReachableWithin (workMeasure s + 1) s sDrain ∧ sDrain.epoch = s.epoch + 1 :=
  epoch_drain_within_workMeasure cap w hCap hW (workMeasure s) s (reachable_safe cap w s hReach) rfl

/-- Exact 3T+1 step bound from the start of epoch 0 to completion of epoch 1. -/
theorem initState_drains_in_three_cap_plus_one (cap w : Nat)
    (hCap : 0 < cap) (hW : 0 < w) :
    ∃ sDrain, ReachableWithin (3 * cap + 1) (initState cap w) sDrain ∧ sDrain.epoch = 1 := by
  have h := epoch_drain_within_workMeasure cap w hCap hW (3 * cap) (initState cap w)
    (initState_safe cap w) (workMeasure_initState cap w)
  exact h

end S262WorkQueue
