/-
SPDX-License-Identifier: Apache-2.0
Ampere sm_86 Persistent Work-Queue Verifier — `everystate`-Inspired Broken-Protocol & Deadlock Mutation Suite
in Pure-Init Lean 4.36.0.

Directly mirrors `mattzcarey/everystate`'s broken/deadlock mutation methodology:
each mutation disables one critical GPU concurrency safeguard (`atom.global.acq_rel.gpu.add.u32`,
`MEMBAR.ALL.GPU` + `STG.E.STRONG.GPU`, last-arriver drain guard, capacity saturation check,
monotonic epoch increment, or unconditional CTA barrier) and proves constructively that the
mutated protocol reaches a state violating the corresponding safety or liveness theorem.
-/

import S262WorkQueue.Model
import S262WorkQueue.Invariants
import S262WorkQueue.FiniteExhaustive

namespace S262WorkQueue

-- Mutation 1: Non-atomic claim (omitting `atom.global.acq_rel.gpu.add.u32`)
-- Two idle CTAs read the same `nextTicket` simultaneously and both claim ticket 0.

def mut1_NonAtomicDualClaim (s : QueueState) (w1 w2 : Nat) : Option QueueState :=
  match getWorker s.workers w1, getWorker s.workers w2 with
  | some WorkerPhase.idle, some WorkerPhase.idle =>
    if s.nextTicket < s.capacity then
      let ws1 := setWorker s.workers w1 (WorkerPhase.claimed s.nextTicket)
      let ws2 := setWorker ws1 w2 (WorkerPhase.claimed s.nextTicket)
      some { s with nextTicket := s.nextTicket + 1, workers := ws2 }
    else none
  | _, _ => none

def mut1_witness : QueueState :=
  { capacity := 2
    epoch := 0
    nextTicket := 1
    completedCount := 0
    publishedCount := 0
    drainedEpochs := 0
    workers := [WorkerPhase.claimed 0, WorkerPhase.claimed 0] }

theorem mut1_reachable_from_init :
    mut1_NonAtomicDualClaim (initState 2 2) 0 1 = some mut1_witness := by rfl

theorem mut1_violates_no_double_claim :
    ¬ NoDoubleClaim mut1_witness.workers := by
  intro hNoDup
  have h01 : (0 : Nat) = 1 := hNoDup 0 1 0 0 rfl rfl rfl
  cases h01

theorem mut1_caught_by_checker :
    checkStateSafeBool 2 2 mut1_witness = false := by decide

-- Mutation 2: Missing release fence (`MEMBAR.ALL.GPU` / `STG.E.STRONG.GPU` omitted on finish)
-- Increments `completedCount` without incrementing `publishedCount`.

def mut2_UnfencedFinish (s : QueueState) (wid : Nat) : Option QueueState :=
  match getWorker s.workers wid with
  | some (WorkerPhase.claimed t) =>
    some
      { s with
        completedCount := s.completedCount + 1
        workers := setWorker s.workers wid (WorkerPhase.completed t) }
  | _ => none

def mut2_afterClaim : QueueState :=
  { capacity := 2
    epoch := 0
    nextTicket := 1
    completedCount := 0
    publishedCount := 0
    drainedEpochs := 0
    workers := [WorkerPhase.claimed 0, WorkerPhase.idle] }

def mut2_witness : QueueState :=
  { capacity := 2
    epoch := 0
    nextTicket := 1
    completedCount := 1
    publishedCount := 0
    drainedEpochs := 0
    workers := [WorkerPhase.completed 0, WorkerPhase.idle] }

theorem mut2_reachable_from_init :
    step? (initState 2 2) (Action.claim 0) = some mut2_afterClaim ∧
    mut2_UnfencedFinish mut2_afterClaim 0 = some mut2_witness := by
  exact ⟨rfl, rfl⟩

theorem mut2_violates_fence_published :
    mut2_witness.publishedCount ≠ mut2_witness.completedCount := by
  intro h
  cases h

theorem mut2_caught_by_checker :
    checkStateSafeBool 2 2 mut2_witness = false := by decide

-- Mutation 3: Premature epoch drain (draining when `nextTicket == capacity` without waiting
-- for `completedCount == capacity` / `countClaimed == 0`, stranding an in-flight CTA).

def mut3_PrematureDrain (s : QueueState) : Option QueueState :=
  if 0 < s.capacity && Nat.beq s.nextTicket s.capacity then
    some
      { capacity := s.capacity
        epoch := s.epoch + 1
        nextTicket := 0
        completedCount := 0
        publishedCount := 0
        drainedEpochs := s.drainedEpochs + 1
        workers := resetWorkers s.workers }
  else none

def mut3_preDrain : QueueState :=
  { capacity := 1
    epoch := 0
    nextTicket := 1
    completedCount := 0
    publishedCount := 0
    drainedEpochs := 0
    workers := [WorkerPhase.claimed 0, WorkerPhase.idle] }

def mut3_witness : QueueState :=
  { capacity := 1
    epoch := 1
    nextTicket := 0
    completedCount := 0
    publishedCount := 0
    drainedEpochs := 1
    workers := [WorkerPhase.claimed 0, WorkerPhase.idle] }

theorem mut3_reachable_from_init :
    step? (initState 1 2) (Action.claim 0) = some mut3_preDrain ∧
    mut3_PrematureDrain mut3_preDrain = some mut3_witness := by
  exact ⟨rfl, rfl⟩

theorem mut3_violates_conservation :
    mut3_witness.completedCount + countClaimed mut3_witness.workers ≠ mut3_witness.nextTicket := by
  intro h
  cases h

theorem mut3_caught_by_checker :
    checkStateSafeBool 1 2 mut3_witness = false := by decide

-- Mutation 4: Unbounded ticket claim (omitting `nextTicket < capacity` saturation guard).

def mut4_UnboundedClaim (s : QueueState) (wid : Nat) : Option QueueState :=
  match getWorker s.workers wid with
  | some WorkerPhase.idle =>
    some
      { s with
        nextTicket := s.nextTicket + 1
        workers := setWorker s.workers wid (WorkerPhase.claimed s.nextTicket) }
  | _ => none

def mut4_witness : QueueState :=
  { capacity := 1
    epoch := 0
    nextTicket := 2
    completedCount := 0
    publishedCount := 0
    drainedEpochs := 0
    workers := [WorkerPhase.claimed 0, WorkerPhase.claimed 1] }

theorem mut4_reachable_from_init :
    step? (initState 1 2) (Action.claim 0) = some mut3_preDrain ∧
    mut4_UnboundedClaim mut3_preDrain 1 = some mut4_witness := by
  exact ⟨rfl, rfl⟩

theorem mut4_violates_ticket_bound :
    ¬ (mut4_witness.nextTicket ≤ mut4_witness.capacity) := by
  decide

theorem mut4_caught_by_checker :
    checkStateSafeBool 1 2 mut4_witness = false := by decide

-- Mutation 5: Non-monotonic ABA epoch reset (resetting `epoch := 0` instead of `epoch + 1`).

def mut5_NonMonotonicDrain (s : QueueState) : Option QueueState :=
  if 0 < s.capacity &&
     Nat.beq s.nextTicket s.capacity &&
     Nat.beq s.completedCount s.capacity &&
     Nat.beq s.publishedCount s.capacity &&
     Nat.beq (countClaimed s.workers) 0 then
    some
      { capacity := s.capacity
        epoch := 0
        nextTicket := 0
        completedCount := 0
        publishedCount := 0
        drainedEpochs := s.drainedEpochs + 1
        workers := resetWorkers s.workers }
  else none

def mut5_readyAtEpoch1 : QueueState :=
  { capacity := 1
    epoch := 1
    nextTicket := 1
    completedCount := 1
    publishedCount := 1
    drainedEpochs := 1
    workers := [WorkerPhase.idle, WorkerPhase.idle] }

def mut5_witness : QueueState :=
  { capacity := 1
    epoch := 0
    nextTicket := 0
    completedCount := 0
    publishedCount := 0
    drainedEpochs := 2
    workers := [WorkerPhase.idle, WorkerPhase.idle] }

theorem mut5_reachable_from_init :
    Reachable (initState 1 2) mut5_readyAtEpoch1 := by
  let s1 : QueueState :=
    { capacity := 1, epoch := 0, nextTicket := 1, completedCount := 0,
      publishedCount := 0, drainedEpochs := 0,
      workers := [WorkerPhase.claimed 0, WorkerPhase.idle] }
  let s2 : QueueState :=
    { capacity := 1, epoch := 0, nextTicket := 1, completedCount := 1,
      publishedCount := 1, drainedEpochs := 0,
      workers := [WorkerPhase.completed 0, WorkerPhase.idle] }
  let s3 : QueueState :=
    { capacity := 1, epoch := 0, nextTicket := 1, completedCount := 1,
      publishedCount := 1, drainedEpochs := 0,
      workers := [WorkerPhase.idle, WorkerPhase.idle] }
  let s4 : QueueState :=
    { capacity := 1, epoch := 1, nextTicket := 0, completedCount := 0,
      publishedCount := 0, drainedEpochs := 1,
      workers := [WorkerPhase.idle, WorkerPhase.idle] }
  let s5 : QueueState :=
    { capacity := 1, epoch := 1, nextTicket := 1, completedCount := 0,
      publishedCount := 0, drainedEpochs := 1,
      workers := [WorkerPhase.claimed 0, WorkerPhase.idle] }
  let s6 : QueueState :=
    { capacity := 1, epoch := 1, nextTicket := 1, completedCount := 1,
      publishedCount := 1, drainedEpochs := 1,
      workers := [WorkerPhase.completed 0, WorkerPhase.idle] }
  have h1 : Step (initState 1 2) (Action.claim 0) s1 := step?_sound _ _ _ rfl
  have h2 : Step s1 (Action.finish 0) s2 := step?_sound _ _ _ rfl
  have h3 : Step s2 (Action.retire 0) s3 := step?_sound _ _ _ rfl
  have h4 : Step s3 Action.drainAdvance s4 := step?_sound _ _ _ rfl
  have h5 : Step s4 (Action.claim 0) s5 := step?_sound _ _ _ rfl
  have h6 : Step s5 (Action.finish 0) s6 := step?_sound _ _ _ rfl
  have h7 : Step s6 (Action.retire 0) mut5_readyAtEpoch1 := step?_sound _ _ _ rfl
  exact Reachable.tail
    (Reachable.tail
      (Reachable.tail
        (Reachable.tail
          (Reachable.tail
            (Reachable.tail
              (Reachable.tail (Reachable.refl (initState 1 2)) h1)
              h2)
            h3)
          h4)
        h5)
      h6)
    h7

theorem mut5_step_from_ready :
    mut5_NonMonotonicDrain mut5_readyAtEpoch1 = some mut5_witness := by rfl

theorem mut5_violates_epoch_monotonic_and_alignment :
    ¬ (mut5_readyAtEpoch1.epoch ≤ mut5_witness.epoch) ∧
    mut5_witness.drainedEpochs ≠ mut5_witness.epoch := by
  constructor
  · decide
  · intro h
    cases h

theorem mut5_caught_by_checker :
    checkStateSafeBool 1 2 mut5_witness = false := by decide

-- Mutation 6: Predicated-barrier deadlock (`@P0 BAR.SYNC` hazard).
-- A broken kernel guards `finish` on all workers simultaneously being `claimed`,
-- while `capacity = 1` prevents the second idle worker from claiming: total deadlock!

def mut6_PredicatedBarrierStep (s : QueueState) (a : Action) : Option QueueState :=
  match a with
  | Action.finish wid =>
    if Nat.beq (countIdle s.workers) 0 then
      step? s (Action.finish wid)
    else
      none
  | other => step? s other

def mut6_deadlockState : QueueState := mut3_preDrain

theorem mut6_reachable_from_init :
    mut6_PredicatedBarrierStep (initState 1 2) (Action.claim 0) = some mut6_deadlockState := by rfl

theorem mut6_causes_total_deadlock :
    ∀ a s', mut6_PredicatedBarrierStep mut6_deadlockState a ≠ some s' := by
  intro a s' h
  cases a with
  | claim wid =>
    unfold mut6_PredicatedBarrierStep step? mut6_deadlockState mut3_preDrain at h
    cases wid with
    | zero => cases h
    | succ m =>
      cases m with
      | zero => cases h
      | succ _ => cases h
  | finish wid =>
    unfold mut6_PredicatedBarrierStep mut6_deadlockState mut3_preDrain at h
    cases h
  | retire wid =>
    unfold mut6_PredicatedBarrierStep step? mut6_deadlockState mut3_preDrain at h
    cases wid with
    | zero => cases h
    | succ m =>
      cases m with
      | zero => cases h
      | succ _ => cases h
  | drainAdvance =>
    unfold mut6_PredicatedBarrierStep step? mut6_deadlockState mut3_preDrain at h
    cases h

/-- Master non-vacuity summary: all 6 broken/deadlock mutations are reachable from `initState`
    and constructively caught by the safety checker or total-deadlock proof. -/
theorem all_six_everystate_mutations_caught :
    (mut1_NonAtomicDualClaim (initState 2 2) 0 1 = some mut1_witness ∧
      checkStateSafeBool 2 2 mut1_witness = false) ∧
    (step? (initState 2 2) (Action.claim 0) = some mut2_afterClaim ∧
      mut2_UnfencedFinish mut2_afterClaim 0 = some mut2_witness ∧
      checkStateSafeBool 2 2 mut2_witness = false) ∧
    (step? (initState 1 2) (Action.claim 0) = some mut3_preDrain ∧
      mut3_PrematureDrain mut3_preDrain = some mut3_witness ∧
      checkStateSafeBool 1 2 mut3_witness = false) ∧
    (step? (initState 1 2) (Action.claim 0) = some mut3_preDrain ∧
      mut4_UnboundedClaim mut3_preDrain 1 = some mut4_witness ∧
      checkStateSafeBool 1 2 mut4_witness = false) ∧
    (Reachable (initState 1 2) mut5_readyAtEpoch1 ∧
      mut5_NonMonotonicDrain mut5_readyAtEpoch1 = some mut5_witness ∧
      checkStateSafeBool 1 2 mut5_witness = false) ∧
    (mut6_PredicatedBarrierStep (initState 1 2) (Action.claim 0) = some mut6_deadlockState ∧
      (∀ a s', mut6_PredicatedBarrierStep mut6_deadlockState a ≠ some s')) :=
  ⟨⟨mut1_reachable_from_init, mut1_caught_by_checker⟩,
   ⟨mut2_reachable_from_init.1, mut2_reachable_from_init.2, mut2_caught_by_checker⟩,
   ⟨mut3_reachable_from_init.1, mut3_reachable_from_init.2, mut3_caught_by_checker⟩,
   ⟨mut4_reachable_from_init.1, mut4_reachable_from_init.2, mut4_caught_by_checker⟩,
   ⟨mut5_reachable_from_init, mut5_step_from_ready, mut5_caught_by_checker⟩,
   ⟨mut6_reachable_from_init, mut6_causes_total_deadlock⟩⟩

end S262WorkQueue
