/-
SPDX-License-Identifier: Apache-2.0
Ampere sm_86 Persistent Work-Queue Verifier — `everystate`-Inspired Exhaustive Finite-State Model Checker
in Pure-Init Lean 4.36.0 (kernel `decide`, zero `native_decide`, zero Mathlib).

Enumerates complete reachable state graphs via fuel-verified BFS using direct structural
recursion (fast in the Lean kernel reducer) and certifies:
  1. Exhaustive BFS fixed-point completeness (0 unexplored frontier states),
  2. Exact reachable state counts matching concrete `(T, W, maxEpochs)` grids,
  3. Full `SafeInv` + deadlock-freedom on every reachable finite state,
  4. Constructive bounded-step existential (`EF`) epoch-drain reachability from every reachable state,
  5. Exact soundness bridge from the boolean state checker to `SafeInv`.
-/

import S262WorkQueue.Model
import S262WorkQueue.Invariants

namespace S262WorkQueue

/-- Direct structural-recursive boolean `all` (fast in kernel reduction). -/
def listAll {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  match xs with
  | [] => true
  | x :: rest => if p x then listAll p rest else false

/-- Direct structural-recursive boolean `any`. -/
def listAny {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  match xs with
  | [] => false
  | x :: rest => if p x then true else listAny p rest

/-- Build worker actions `[claim 0..w-1, finish 0..w-1, retire 0..w-1, drainAdvance]`. -/
def addWorkerActions (w : Nat) (acc : List Action) : List Action :=
  match w with
  | 0 => acc
  | n + 1 =>
    addWorkerActions n
      (Action.claim n :: Action.finish n :: Action.retire n :: acc)

/-- All candidate actions for a `w`-CTA persistent kernel. -/
def allActions (w : Nat) : List Action :=
  addWorkerActions w [Action.drainAdvance]

/-- Fast kernel-reducible one-step evaluator mirroring `step?` via `Nat.blt` / `Nat.beq`. -/
def stepFast (s : QueueState) (a : Action) : Option QueueState :=
  match a with
  | Action.claim wid =>
    match getWorker s.workers wid with
    | some WorkerPhase.idle =>
      if Nat.blt s.nextTicket s.capacity then
        some
          { s with
            nextTicket := s.nextTicket + 1
            workers := setWorker s.workers wid (WorkerPhase.claimed s.nextTicket) }
      else
        none
    | _ => none
  | Action.finish wid =>
    match getWorker s.workers wid with
    | some (WorkerPhase.claimed t) =>
      some
        { s with
          completedCount := s.completedCount + 1
          publishedCount := s.publishedCount + 1
          workers := setWorker s.workers wid (WorkerPhase.completed t) }
    | _ => none
  | Action.retire wid =>
    match getWorker s.workers wid with
    | some (WorkerPhase.completed _) =>
      some { s with workers := setWorker s.workers wid WorkerPhase.idle }
    | _ => none
  | Action.drainAdvance =>
    if Nat.blt 0 s.capacity &&
       Nat.beq s.nextTicket s.capacity &&
       Nat.beq s.completedCount s.capacity &&
       Nat.beq s.publishedCount s.capacity &&
       Nat.beq (countClaimed s.workers) 0 then
      some
        { capacity := s.capacity
          epoch := s.epoch + 1
          nextTicket := 0
          completedCount := 0
          publishedCount := 0
          drainedEpochs := s.drainedEpochs + 1
          workers := resetWorkers s.workers }
    else
      none

/-- Exact equality between `stepFast` and `step?` on every state and action. -/
theorem stepFast_eq_step? (s : QueueState) (a : Action) :
    stepFast s a = step? s a := by
  cases a with
  | claim wid =>
    cases hGet : getWorker s.workers wid with
    | none =>
      change (match getWorker s.workers wid with
        | some WorkerPhase.idle =>
          if Nat.blt s.nextTicket s.capacity then
            some { s with nextTicket := s.nextTicket + 1, workers := setWorker s.workers wid (WorkerPhase.claimed s.nextTicket) }
          else none
        | _ => none) = stepClaim s wid
      unfold stepClaim
      rw [hGet]
    | some p =>
      change (match getWorker s.workers wid with
        | some WorkerPhase.idle =>
          if Nat.blt s.nextTicket s.capacity then
            some { s with nextTicket := s.nextTicket + 1, workers := setWorker s.workers wid (WorkerPhase.claimed s.nextTicket) }
          else none
        | _ => none) = stepClaim s wid
      unfold stepClaim
      rw [hGet]
      cases p with
      | idle =>
        if hLt : s.nextTicket < s.capacity then
          have hB : Nat.blt s.nextTicket s.capacity = true := Nat.blt_eq.mpr hLt
          rw [hB, ite_eq_left_of_eq_true _ _ (eq_true hLt)]
          rfl
        else
          have hB : Nat.blt s.nextTicket s.capacity = false := by
            cases hV : Nat.blt s.nextTicket s.capacity with
            | false => rfl
            | true => exact False.elim (hLt (Nat.blt_eq.mp hV))
          rw [hB, ite_eq_right_of_eq_false _ _ (eq_false hLt)]
          rfl
      | claimed _ => rfl
      | completed _ => rfl
  | finish wid => rfl
  | retire wid => rfl
  | drainAdvance =>
    change (if Nat.blt 0 s.capacity &&
        Nat.beq s.nextTicket s.capacity &&
        Nat.beq s.completedCount s.capacity &&
        Nat.beq s.publishedCount s.capacity &&
        Nat.beq (countClaimed s.workers) 0 then
      some
        { capacity := s.capacity
          epoch := s.epoch + 1
          nextTicket := 0
          completedCount := 0
          publishedCount := 0
          drainedEpochs := s.drainedEpochs + 1
          workers := resetWorkers s.workers }
      else none) = stepDrain s
    unfold stepDrain
    if hCap : 0 < s.capacity then
      have hB : Nat.blt 0 s.capacity = true := Nat.blt_eq.mpr hCap
      have hD : decide (0 < s.capacity) = true := decide_eq_true hCap
      rw [hB, hD]
    else
      have hB : Nat.blt 0 s.capacity = false := by
        cases hV : Nat.blt 0 s.capacity with
        | false => rfl
        | true => exact False.elim (hCap (Nat.blt_eq.mp hV))
      have hD : decide (0 < s.capacity) = false := decide_eq_false hCap
      rw [hB, hD]

/-- Membership check in a list of states using `QueueState.beq`. -/
def stateMem (s : QueueState) (xs : List QueueState) : Bool :=
  match xs with
  | [] => false
  | x :: rest => if QueueState.beq s x then true else stateMem s rest

/-- Collect valid one-step successors of `s` across `actions` directly into `(frontier, visited)`. -/
def expandActions (maxEpochs : Nat) (s : QueueState) (actions : List Action)
    (nextF visited : List QueueState) : List QueueState × List QueueState :=
  match actions with
  | [] => (nextF, visited)
  | a :: rest =>
    match stepFast s a with
    | some s' =>
      if Nat.ble s'.epoch maxEpochs then
        if stateMem s' visited then
          expandActions maxEpochs s rest nextF visited
        else
          expandActions maxEpochs s rest (s' :: nextF) (s' :: visited)
      else
        expandActions maxEpochs s rest nextF visited
    | none => expandActions maxEpochs s rest nextF visited

/-- Expand one frontier layer of the BFS state graph. -/
def bfsLayer (maxEpochs : Nat) (actions : List Action)
    (frontier nextF visited : List QueueState) : List QueueState × List QueueState :=
  match frontier with
  | [] => (nextF, visited)
  | s :: rest =>
    if Nat.ble maxEpochs s.epoch then
      bfsLayer maxEpochs actions rest nextF visited
    else
      let (nf1, v1) := expandActions maxEpochs s actions nextF visited
      bfsLayer maxEpochs actions rest nf1 v1

/-- Fuel-bounded BFS returning `(visitedStates, isCompleteFixedPoint)`. -/
def bfsLoop (fuel maxEpochs : Nat) (actions : List Action)
    (frontier visited : List QueueState) : List QueueState × Bool :=
  match frontier with
  | [] => (visited, true)
  | _ :: _ =>
    match fuel with
    | 0 => (visited, false)
    | k + 1 =>
      let (nextF, nextV) := bfsLayer maxEpochs actions frontier [] visited
      bfsLoop k maxEpochs actions nextF nextV

/-- Complete finite-state exploration from `initState cap w` up to `maxEpochs`. -/
def exploreFinite (cap w maxEpochs fuel : Nat) : List QueueState × Bool :=
  let s0 := initState cap w
  bfsLoop fuel maxEpochs (allActions w) [s0] [s0]

/-- Boolean checker for `AllClaimedLt`. -/
def checkAllClaimedLtBool (ws : List WorkerPhase) (bound : Nat) : Bool :=
  match ws with
  | [] => true
  | WorkerPhase.claimed t :: rest => Nat.blt t bound && checkAllClaimedLtBool rest bound
  | _ :: rest => checkAllClaimedLtBool rest bound

/-- Boolean check that ticket `t` is not claimed anywhere in `ws`. -/
def ticketNotClaimedBool (t : Nat) (ws : List WorkerPhase) : Bool :=
  match ws with
  | [] => true
  | WorkerPhase.claimed t' :: rest => (!Nat.beq t t') && ticketNotClaimedBool t rest
  | _ :: rest => ticketNotClaimedBool t rest

/-- Boolean checker for `NoDoubleClaim`. -/
def checkNoDoubleClaimBool (ws : List WorkerPhase) : Bool :=
  match ws with
  | [] => true
  | WorkerPhase.claimed t :: rest =>
    ticketNotClaimedBool t rest && checkNoDoubleClaimBool rest
  | _ :: rest => checkNoDoubleClaimBool rest

/-- Boolean deadlock-freedom check: at least one action is enabled in `s`. -/
def checkEnabledBool (s : QueueState) : Bool :=
  listAny (fun a => match stepFast s a with | some _ => true | none => false)
    (allActions s.workers.length)

/-- Complete boolean safety + deadlock-freedom checker for a single `QueueState`. -/
def checkStateSafeBool (cap w : Nat) (s : QueueState) : Bool :=
  Nat.beq s.capacity cap &&
  Nat.beq s.workers.length w &&
  Nat.ble s.nextTicket s.capacity &&
  Nat.beq (s.completedCount + countClaimed s.workers) s.nextTicket &&
  Nat.ble (countCompleted s.workers) s.completedCount &&
  Nat.beq s.publishedCount s.completedCount &&
  Nat.beq s.drainedEpochs s.epoch &&
  checkAllClaimedLtBool s.workers s.nextTicket &&
  checkNoDoubleClaimBool s.workers &&
  checkEnabledBool s

-- Soundness bridge: boolean finite-state checker implies `SafeInv`

theorem checkAllClaimedLtBool_sound (ws : List WorkerPhase) (bound : Nat)
    (h : checkAllClaimedLtBool ws bound = true) :
    AllClaimedLt ws bound := by
  induction ws with
  | nil =>
    intro i t hGet
    cases hGet
  | cons q rest ih =>
    intro i t hGet
    cases i with
    | zero =>
      cases q with
      | idle => cases hGet
      | claimed t0 =>
        injection hGet with hP
        injection hP with hEq
        unfold checkAllClaimedLtBool at h
        have hAnd := Bool.and_eq_true_iff.mp h
        rw [← hEq]
        exact Nat.blt_eq.mp hAnd.1
      | completed _ => cases hGet
    | succ m =>
      cases q with
      | idle => exact ih h m t hGet
      | claimed _ =>
        unfold checkAllClaimedLtBool at h
        have hAnd := Bool.and_eq_true_iff.mp h
        exact ih hAnd.2 m t hGet
      | completed _ => exact ih h m t hGet

theorem ticketNotClaimedBool_sound (t : Nat) (ws : List WorkerPhase)
    (h : ticketNotClaimedBool t ws = true) :
    ∀ i t', getWorker ws i = some (WorkerPhase.claimed t') → t ≠ t' := by
  induction ws with
  | nil =>
    intro i t' hGet
    cases hGet
  | cons q rest ih =>
    intro i t' hGet
    cases i with
    | zero =>
      cases q with
      | idle => cases hGet
      | claimed t0 =>
        injection hGet with hP
        injection hP with hEq
        unfold ticketNotClaimedBool at h
        have hAnd := Bool.and_eq_true_iff.mp h
        intro hEqT
        rw [hEq, ← hEqT] at hAnd
        have hRefl : Nat.beq t t = true := Nat.beq_refl t
        rw [hRefl] at hAnd
        cases hAnd.1
      | completed _ => cases hGet
    | succ m =>
      cases q with
      | idle => exact ih h m t' hGet
      | claimed _ =>
        unfold ticketNotClaimedBool at h
        have hAnd := Bool.and_eq_true_iff.mp h
        exact ih hAnd.2 m t' hGet
      | completed _ => exact ih h m t' hGet

theorem checkNoDoubleClaimBool_sound (ws : List WorkerPhase)
    (h : checkNoDoubleClaimBool ws = true) :
    NoDoubleClaim ws := by
  induction ws with
  | nil =>
    intro i _ _ _ h1 _ _
    cases h1
  | cons q rest ih =>
    intro i j t1 t2 h1 h2 hT
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ m =>
        cases q with
        | idle => cases h1
        | claimed t0 =>
          injection h1 with hP
          injection hP with hEq
          unfold checkNoDoubleClaimBool at h
          have hAnd := Bool.and_eq_true_iff.mp h
          have hNot := ticketNotClaimedBool_sound t0 rest hAnd.1 m t2 h2
          exact False.elim (hNot (Eq.trans hEq hT))
        | completed _ => cases h1
    | succ n =>
      cases j with
      | zero =>
        cases q with
        | idle => cases h2
        | claimed t0 =>
          injection h2 with hP
          injection hP with hEq
          unfold checkNoDoubleClaimBool at h
          have hAnd := Bool.and_eq_true_iff.mp h
          have hNot := ticketNotClaimedBool_sound t0 rest hAnd.1 n t1 h1
          exact False.elim (hNot (Eq.trans hEq hT.symm))
        | completed _ => cases h2
      | succ m =>
        have hSub : NoDoubleClaim rest := by
          cases q with
          | idle => exact ih h
          | claimed _ =>
            unfold checkNoDoubleClaimBool at h
            exact ih (Bool.and_eq_true_iff.mp h).2
          | completed _ => exact ih h
        exact congrArg Nat.succ (hSub n m t1 t2 h1 h2 hT)

/-- Exact soundness bridge: passing `checkStateSafeBool cap w s = true` implies `SafeInv cap w s`. -/
theorem checkStateSafeBool_sound (cap w : Nat) (s : QueueState)
    (h : checkStateSafeBool cap w s = true) :
    SafeInv cap w s := by
  unfold checkStateSafeBool at h
  have h9 := Bool.and_eq_true_iff.mp h
  have h8 := Bool.and_eq_true_iff.mp h9.1
  have h7 := Bool.and_eq_true_iff.mp h8.1
  have h6 := Bool.and_eq_true_iff.mp h7.1
  have h5 := Bool.and_eq_true_iff.mp h6.1
  have h4 := Bool.and_eq_true_iff.mp h5.1
  have h3 := Bool.and_eq_true_iff.mp h4.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  exact
    { capEq := Nat.eq_of_beq_eq_true h1.1
      workersLen := Nat.eq_of_beq_eq_true h1.2
      ticketLeCap := Nat.le_of_ble_eq_true h2.2
      conservation := Nat.eq_of_beq_eq_true h3.2
      completedLeCount := Nat.le_of_ble_eq_true h4.2
      fencePublished := Nat.eq_of_beq_eq_true h5.2
      epochAligned := Nat.eq_of_beq_eq_true h6.2
      claimedLt := checkAllClaimedLtBool_sound s.workers s.nextTicket h7.2
      noDoubleClaim := checkNoDoubleClaimBool_sound s.workers h8.2 }

-- Constructive bounded-liveness simulator for exhaustive BFS check

/-- Find first worker index matching a `claimed` phase (zero closure allocation). -/
def findClaimedIdx (ws : List WorkerPhase) (offset : Nat) : Option Nat :=
  match ws with
  | [] => none
  | WorkerPhase.claimed _ :: _ => some offset
  | _ :: rest => findClaimedIdx rest (offset + 1)

/-- Find first worker index matching a `completed` phase. -/
def findCompletedIdx (ws : List WorkerPhase) (offset : Nat) : Option Nat :=
  match ws with
  | [] => none
  | WorkerPhase.completed _ :: _ => some offset
  | _ :: rest => findCompletedIdx rest (offset + 1)

/-- Find first worker index matching an `idle` phase. -/
def findIdleIdx (ws : List WorkerPhase) (offset : Nat) : Option Nat :=
  match ws with
  | [] => none
  | WorkerPhase.idle :: _ => some offset
  | _ :: rest => findIdleIdx rest (offset + 1)

/-- Deterministic Lyapunov progress witness action matching `Invariants.lean`. -/
def progressAction (s : QueueState) : Action :=
  match findClaimedIdx s.workers 0 with
  | some wid => Action.finish wid
  | none =>
    match findCompletedIdx s.workers 0 with
    | some wid => Action.retire wid
    | none =>
      if Nat.blt s.nextTicket s.capacity then
        match findIdleIdx s.workers 0 with
        | some wid => Action.claim wid
        | none => Action.drainAdvance
      else
        Action.drainAdvance

/-- Verify constructively that `s` reaches `epoch = targetEpoch` within `steps` valid `stepFast` transitions. -/
def canReachNextEpoch (steps targetEpoch : Nat) (s : QueueState) : Bool :=
  match steps with
  | 0 => Nat.beq s.epoch targetEpoch
  | k + 1 =>
    if Nat.beq s.epoch targetEpoch then
      true
    else
      match stepFast s (progressAction s) with
      | some s' => canReachNextEpoch k targetEpoch s'
      | none => false

/-- Check complete BFS fixed point, exact state count, safety, deadlock-freedom, and bounded existential (`EF`) drain reachability from every reachable state. -/
def checkExploredSuite (cap w expectedCount : Nat) (res : List QueueState × Bool) : Bool :=
  match res with
  | (states, complete) =>
    complete &&
    Nat.beq states.length expectedCount &&
    listAll (fun s => checkStateSafeBool cap w s && canReachNextEpoch (3 * cap + 1) (s.epoch + 1) s) states

/-- Single-call finite-state model-check suite for `(cap, w, maxEpochs, fuel, expectedCount)`. -/
def verifyFiniteSuite (cap w maxEpochs fuel expectedCount : Nat) : Bool :=
  checkExploredSuite cap w expectedCount (exploreFinite cap w maxEpochs fuel)

-- Kernel-verified exhaustive finite-state theorems (`by decide`, zero `native_decide`!)

/-- `T=1, W=2, 2 epochs`: all 13 reachable states complete, safe, deadlock-free, and drain within 4 steps. -/
theorem exhaustive_T1_W2_two_epochs_verified :
    verifyFiniteSuite 1 2 2 10 13 = true := by decide

/-- `T=2, W=1, 2 epochs`: all 15 reachable states complete, safe, deadlock-free, and drain within 7 steps. -/
theorem exhaustive_T2_W1_two_epochs_verified :
    verifyFiniteSuite 2 1 2 16 15 = true := by decide

/-- `T=2, W=2, 1 epoch`: all 24 reachable states complete, safe, deadlock-free, and drain within 7 steps. -/
theorem exhaustive_T2_W2_verified :
    verifyFiniteSuite 2 2 1 10 24 = true := by decide

/-- `T=3, W=1, 1 epoch`: all 11 reachable states complete, safe, deadlock-free, and drain within 10 steps. -/
theorem exhaustive_T3_W1_verified :
    verifyFiniteSuite 3 1 1 12 11 = true := by decide

/-- `T=2, W=3, 1 epoch`: all 46 reachable states complete, safe, deadlock-free, and drain within 7 steps. -/
theorem exhaustive_T2_W3_verified :
    verifyFiniteSuite 2 3 1 10 46 = true := by decide

/-- `T=3, W=2, 1 epoch`: all 53 reachable states complete, safe, deadlock-free, and drain within 10 steps. -/
theorem exhaustive_T3_W2_verified :
    verifyFiniteSuite 3 2 1 12 53 = true := by decide

end S262WorkQueue
