/-
SPDX-License-Identifier: Apache-2.0
Ampere sm_86 Persistent Work-Queue Verifier — Pure-Init Lean 4.36.0 Model of an Ampere sm_86
Lock-Free Persistent GPU Work-Queue & Last-Arriver Epoch-Drain Protocol.

Maps directly to Ampere PTX 7.5+ / sm_86 SASS primitives:
  * Action.claim        <-> atom.global.acq_rel.gpu.add.u32 (ATOMG.E.ADD.STRONG.GPU)
  * Action.finish       <-> MEMBAR.ALL.GPU + STG.E.STRONG.GPU + ATOMG.E.ADD.STRONG.GPU
  * Action.retire       <-> persistent CTA loop return to idle state
  * Action.drainAdvance <-> unique last-arriver epoch reset (zero host relaunch)
-/

namespace S262WorkQueue

/-- Per-CTA persistent execution phase in a single work epoch. -/
inductive WorkerPhase where
  | idle : WorkerPhase
  | claimed : Nat → WorkerPhase
  | completed : Nat → WorkerPhase

/-- Boolean equality on `WorkerPhase` (pure kernel reduction, zero axioms). -/
def WorkerPhase.beq (a b : WorkerPhase) : Bool :=
  match a, b with
  | WorkerPhase.idle, WorkerPhase.idle => true
  | WorkerPhase.claimed t1, WorkerPhase.claimed t2 => Nat.beq t1 t2
  | WorkerPhase.completed t1, WorkerPhase.completed t2 => Nat.beq t1 t2
  | _, _ => false

/-- Correctness of `WorkerPhase.beq`. -/
theorem WorkerPhase.beq_true_iff (a b : WorkerPhase) :
    WorkerPhase.beq a b = true ↔ a = b := by
  cases a with
  | idle =>
    cases b with
    | idle => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | claimed _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | completed _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | claimed t1 =>
    cases b with
    | idle => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | claimed t2 =>
      constructor
      · intro h
        have heq : t1 = t2 := Nat.eq_of_beq_eq_true h
        rw [heq]
      · intro h
        cases h
        exact Nat.beq_refl t1
    | completed _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | completed t1 =>
    cases b with
    | idle => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | claimed _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | completed t2 =>
      constructor
      · intro h
        have heq : t1 = t2 := Nat.eq_of_beq_eq_true h
        rw [heq]
      · intro h
        cases h
        exact Nat.beq_refl t1

/-- Boolean equality on worker phase lists. -/
def workersBeq (xs ys : List WorkerPhase) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => WorkerPhase.beq x y && workersBeq xs' ys'
  | _, _ => false

/-- Global persistent GPU work-queue state. -/
structure QueueState where
  capacity : Nat
  epoch : Nat
  nextTicket : Nat
  completedCount : Nat
  publishedCount : Nat
  drainedEpochs : Nat
  workers : List WorkerPhase

/-- Boolean equality on `QueueState`. -/
def QueueState.beq (a b : QueueState) : Bool :=
  Nat.beq a.capacity b.capacity &&
  Nat.beq a.epoch b.epoch &&
  Nat.beq a.nextTicket b.nextTicket &&
  Nat.beq a.completedCount b.completedCount &&
  Nat.beq a.publishedCount b.publishedCount &&
  Nat.beq a.drainedEpochs b.drainedEpochs &&
  workersBeq a.workers b.workers

/-- Create `w` idle persistent CTAs. -/
def initWorkers (w : Nat) : List WorkerPhase :=
  match w with
  | 0 => []
  | n + 1 => WorkerPhase.idle :: initWorkers n

/-- Initial persistent GPU work-queue state for epoch 0 with capacity `cap` and `w` CTAs. -/
def initState (cap w : Nat) : QueueState :=
  { capacity := cap
    epoch := 0
    nextTicket := 0
    completedCount := 0
    publishedCount := 0
    drainedEpochs := 0
    workers := initWorkers w }

/-- Total list lookup by CTA index `i`. -/
def getWorker (ws : List WorkerPhase) (i : Nat) : Option WorkerPhase :=
  match ws, i with
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: rest, n + 1 => getWorker rest n

/-- Total functional update at CTA index `i`. -/
def setWorker (ws : List WorkerPhase) (i : Nat) (p : WorkerPhase) : List WorkerPhase :=
  match ws, i with
  | [], _ => []
  | _ :: rest, 0 => p :: rest
  | q :: rest, n + 1 => q :: setWorker rest n p

/-- Count of currently `idle` CTAs. -/
def countIdle (ws : List WorkerPhase) : Nat :=
  match ws with
  | [] => 0
  | WorkerPhase.idle :: rest => countIdle rest + 1
  | _ :: rest => countIdle rest

/-- Count of currently in-flight `claimed` CTAs. -/
def countClaimed (ws : List WorkerPhase) : Nat :=
  match ws with
  | [] => 0
  | WorkerPhase.claimed _ :: rest => countClaimed rest + 1
  | _ :: rest => countClaimed rest

/-- Count of currently `completed` (not yet retired) CTAs. -/
def countCompleted (ws : List WorkerPhase) : Nat :=
  match ws with
  | [] => 0
  | WorkerPhase.completed _ :: rest => countCompleted rest + 1
  | _ :: rest => countCompleted rest

/-- Epoch-drain worker reset: clears `completed` phases back to `idle` while preserving any `claimed`. -/
def resetWorkers (ws : List WorkerPhase) : List WorkerPhase :=
  match ws with
  | [] => []
  | WorkerPhase.completed _ :: rest => WorkerPhase.idle :: resetWorkers rest
  | p :: rest => p :: resetWorkers rest

/-- Atomic transition actions of the persistent GPU work-queue. -/
inductive Action where
  | claim : Nat → Action
  | finish : Nat → Action
  | retire : Nat → Action
  | drainAdvance : Action

/-- Inductive one-step transition relation `Step s a s'`. -/
inductive Step : QueueState → Action → QueueState → Prop where
  | claim (s : QueueState) (wid : Nat)
      (hIdle : getWorker s.workers wid = some WorkerPhase.idle)
      (hLt : s.nextTicket < s.capacity) :
      Step s (Action.claim wid)
        { s with
          nextTicket := s.nextTicket + 1
          workers := setWorker s.workers wid (WorkerPhase.claimed s.nextTicket) }
  | finish (s : QueueState) (wid t : Nat)
      (hClaimed : getWorker s.workers wid = some (WorkerPhase.claimed t)) :
      Step s (Action.finish wid)
        { s with
          completedCount := s.completedCount + 1
          publishedCount := s.publishedCount + 1
          workers := setWorker s.workers wid (WorkerPhase.completed t) }
  | retire (s : QueueState) (wid t : Nat)
      (hComp : getWorker s.workers wid = some (WorkerPhase.completed t)) :
      Step s (Action.retire wid)
        { s with
          workers := setWorker s.workers wid WorkerPhase.idle }
  | drainAdvance (s : QueueState)
      (hCap : 0 < s.capacity)
      (hNext : s.nextTicket = s.capacity)
      (hComp : s.completedCount = s.capacity)
      (hPub : s.publishedCount = s.capacity)
      (hZero : countClaimed s.workers = 0) :
      Step s Action.drainAdvance
        { capacity := s.capacity
          epoch := s.epoch + 1
          nextTicket := 0
          completedCount := 0
          publishedCount := 0
          drainedEpochs := s.drainedEpochs + 1
          workers := resetWorkers s.workers }

/-- Executable `claim` transition (`atom.global.acq_rel.gpu.add.u32`). -/
def stepClaim (s : QueueState) (wid : Nat) : Option QueueState :=
  match getWorker s.workers wid with
  | some WorkerPhase.idle =>
    if s.nextTicket < s.capacity then
      some
        { s with
          nextTicket := s.nextTicket + 1
          workers := setWorker s.workers wid (WorkerPhase.claimed s.nextTicket) }
    else
      none
  | _ => none

/-- Executable `finish` transition (`MEMBAR.ALL.GPU` + `STG.E.STRONG.GPU` + `ATOMG.E.ADD.STRONG.GPU`). -/
def stepFinish (s : QueueState) (wid : Nat) : Option QueueState :=
  match getWorker s.workers wid with
  | some (WorkerPhase.claimed t) =>
    some
      { s with
        completedCount := s.completedCount + 1
        publishedCount := s.publishedCount + 1
        workers := setWorker s.workers wid (WorkerPhase.completed t) }
  | _ => none

/-- Executable `retire` transition (CTA returns to idle). -/
def stepRetire (s : QueueState) (wid : Nat) : Option QueueState :=
  match getWorker s.workers wid with
  | some (WorkerPhase.completed _) =>
    some { s with workers := setWorker s.workers wid WorkerPhase.idle }
  | _ => none

/-- Executable `drainAdvance` transition (unique last-arriver epoch advance). -/
def stepDrain (s : QueueState) : Option QueueState :=
  if 0 < s.capacity &&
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

/-- Executable deterministic transition function matching `Step`. -/
def step? (s : QueueState) (a : Action) : Option QueueState :=
  match a with
  | Action.claim wid => stepClaim s wid
  | Action.finish wid => stepFinish s wid
  | Action.retire wid => stepRetire s wid
  | Action.drainAdvance => stepDrain s

/-- Reflexive-transitive reachability closure of `Step`. -/
inductive Reachable : QueueState → QueueState → Prop where
  | refl (s : QueueState) : Reachable s s
  | tail {s0 s1 s2 : QueueState} {a : Action} :
      Reachable s0 s1 → Step s1 a s2 → Reachable s0 s2

/-- Step-bounded reachability within at most `k` transitions. -/
inductive ReachableWithin : Nat → QueueState → QueueState → Prop where
  | zero (s : QueueState) : ReachableWithin 0 s s
  | step {k : Nat} {s0 s1 s2 : QueueState} {a : Action} :
      Step s0 a s1 → ReachableWithin k s1 s2 → ReachableWithin (k + 1) s0 s2

/-- Transitivity of `Reachable`. -/
theorem Reachable.trans {s0 s1 s2 : QueueState}
    (h1 : Reachable s0 s1) (h2 : Reachable s1 s2) : Reachable s0 s2 := by
  induction h2 with
  | refl => exact h1
  | tail _ hStep ih => exact Reachable.tail ih hStep

/-- Every bounded reachability trace is a `Reachable` trace. -/
theorem reachable_of_within {k : Nat} {s0 s1 : QueueState} :
    ReachableWithin k s0 s1 → Reachable s0 s1 := by
  intro h
  induction h with
  | zero s => exact Reachable.refl s
  | step hStep _ ih =>
    exact Reachable.trans (Reachable.tail (Reachable.refl _) hStep) ih

-- Structural list & counter lemmas

theorem initWorkers_length (w : Nat) : (initWorkers w).length = w := by
  induction w with
  | zero => rfl
  | succ n ih =>
    change (initWorkers n).length + 1 = n + 1
    rw [ih]

theorem getWorker_initWorkers_none_or_idle (w i : Nat) :
    getWorker (initWorkers w) i = none ∨ getWorker (initWorkers w) i = some WorkerPhase.idle := by
  induction w generalizing i with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases i with
    | zero => exact Or.inr rfl
    | succ m => exact ih m

theorem countClaimed_initWorkers (w : Nat) : countClaimed (initWorkers w) = 0 := by
  induction w with
  | zero => rfl
  | succ n ih => exact ih

theorem countCompleted_initWorkers (w : Nat) : countCompleted (initWorkers w) = 0 := by
  induction w with
  | zero => rfl
  | succ n ih => exact ih

theorem countIdle_initWorkers (w : Nat) : countIdle (initWorkers w) = w := by
  induction w with
  | zero => rfl
  | succ n ih =>
    change countIdle (initWorkers n) + 1 = n + 1
    rw [ih]

theorem setWorker_length (ws : List WorkerPhase) (i : Nat) (p : WorkerPhase) :
    (setWorker ws i p).length = ws.length := by
  induction ws generalizing i with
  | nil => rfl
  | cons q rest ih =>
    cases i with
    | zero => rfl
    | succ m =>
      change (setWorker rest m p).length + 1 = rest.length + 1
      rw [ih m]

theorem resetWorkers_length (ws : List WorkerPhase) :
    (resetWorkers ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons q rest ih =>
    cases q with
    | idle =>
      change (resetWorkers rest).length + 1 = rest.length + 1
      rw [ih]
    | claimed _ =>
      change (resetWorkers rest).length + 1 = rest.length + 1
      rw [ih]
    | completed _ =>
      change (resetWorkers rest).length + 1 = rest.length + 1
      rw [ih]

theorem countClaimed_resetWorkers (ws : List WorkerPhase) :
    countClaimed (resetWorkers ws) = countClaimed ws := by
  induction ws with
  | nil => rfl
  | cons q rest ih =>
    cases q with
    | idle => exact ih
    | claimed _ =>
      change countClaimed (resetWorkers rest) + 1 = countClaimed rest + 1
      rw [ih]
    | completed _ => exact ih

theorem countCompleted_resetWorkers (ws : List WorkerPhase) :
    countCompleted (resetWorkers ws) = 0 := by
  induction ws with
  | nil => rfl
  | cons q rest ih =>
    cases q with
    | idle => exact ih
    | claimed _ => exact ih
    | completed _ => exact ih

theorem getWorker_resetWorkers_claimed (ws : List WorkerPhase) (i t : Nat) :
    getWorker (resetWorkers ws) i = some (WorkerPhase.claimed t) →
    getWorker ws i = some (WorkerPhase.claimed t) := by
  induction ws generalizing i with
  | nil =>
    intro h
    cases h
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => intro h; cases h
      | claimed _ => intro h; exact h
      | completed _ => intro h; cases h
    | succ m =>
      cases q with
      | idle => exact ih m
      | claimed _ => exact ih m
      | completed _ => exact ih m

theorem getWorker_setWorker_same (ws : List WorkerPhase) (i : Nat) (old p : WorkerPhase)
    (hGet : getWorker ws i = some old) :
    getWorker (setWorker ws i p) i = some p := by
  induction ws generalizing i with
  | nil => cases hGet
  | cons q rest ih =>
    cases i with
    | zero => rfl
    | succ m => exact ih m hGet

theorem getWorker_setWorker_ne (ws : List WorkerPhase) (i j : Nat) (p : WorkerPhase)
    (hNe : i ≠ j) :
    getWorker (setWorker ws i p) j = getWorker ws j := by
  induction ws generalizing i j with
  | nil => rfl
  | cons q rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hNe rfl)
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m =>
        have hNe' : n ≠ m := fun h => hNe (congrArg Nat.succ h)
        exact ih n m hNe'

theorem count_partition (ws : List WorkerPhase) :
    countIdle ws + countClaimed ws + countCompleted ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons q rest ih =>
    cases q with
    | idle =>
      change (countIdle rest + 1) + countClaimed rest + countCompleted rest = rest.length + 1
      omega
    | claimed _ =>
      change countIdle rest + (countClaimed rest + 1) + countCompleted rest = rest.length + 1
      omega
    | completed _ =>
      change countIdle rest + countClaimed rest + (countCompleted rest + 1) = rest.length + 1
      omega

theorem countClaimed_setWorker_idle_to_claimed (ws : List WorkerPhase) (i t : Nat)
    (hIdle : getWorker ws i = some WorkerPhase.idle) :
    countClaimed (setWorker ws i (WorkerPhase.claimed t)) = countClaimed ws + 1 := by
  induction ws generalizing i with
  | nil => cases hIdle
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => rfl
      | claimed _ => cases hIdle
      | completed _ => cases hIdle
    | succ m =>
      have hSub := ih m hIdle
      cases q with
      | idle => exact hSub
      | claimed _ =>
        change countClaimed (setWorker rest m (WorkerPhase.claimed t)) + 1 = (countClaimed rest + 1) + 1
        omega
      | completed _ => exact hSub

theorem countCompleted_setWorker_idle_to_claimed (ws : List WorkerPhase) (i t : Nat)
    (hIdle : getWorker ws i = some WorkerPhase.idle) :
    countCompleted (setWorker ws i (WorkerPhase.claimed t)) = countCompleted ws := by
  induction ws generalizing i with
  | nil => cases hIdle
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => rfl
      | claimed _ => cases hIdle
      | completed _ => cases hIdle
    | succ m =>
      have hSub := ih m hIdle
      cases q with
      | idle => exact hSub
      | claimed _ => exact hSub
      | completed _ =>
        change countCompleted (setWorker rest m (WorkerPhase.claimed t)) + 1 = countCompleted rest + 1
        rw [hSub]

theorem countClaimed_setWorker_claimed_to_completed (ws : List WorkerPhase) (i t : Nat)
    (hClaimed : getWorker ws i = some (WorkerPhase.claimed t)) :
    countClaimed (setWorker ws i (WorkerPhase.completed t)) + 1 = countClaimed ws := by
  induction ws generalizing i with
  | nil => cases hClaimed
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => cases hClaimed
      | claimed _ => rfl
      | completed _ => cases hClaimed
    | succ m =>
      have hSub := ih m hClaimed
      cases q with
      | idle => exact hSub
      | claimed _ =>
        change (countClaimed (setWorker rest m (WorkerPhase.completed t)) + 1) + 1 = countClaimed rest + 1
        omega
      | completed _ => exact hSub

theorem countCompleted_setWorker_claimed_to_completed (ws : List WorkerPhase) (i t : Nat)
    (hClaimed : getWorker ws i = some (WorkerPhase.claimed t)) :
    countCompleted (setWorker ws i (WorkerPhase.completed t)) = countCompleted ws + 1 := by
  induction ws generalizing i with
  | nil => cases hClaimed
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => cases hClaimed
      | claimed _ => rfl
      | completed _ => cases hClaimed
    | succ m =>
      have hSub := ih m hClaimed
      cases q with
      | idle => exact hSub
      | claimed _ => exact hSub
      | completed _ =>
        change countCompleted (setWorker rest m (WorkerPhase.completed t)) + 1 = (countCompleted rest + 1) + 1
        omega

theorem countClaimed_setWorker_completed_to_idle (ws : List WorkerPhase) (i t : Nat)
    (hComp : getWorker ws i = some (WorkerPhase.completed t)) :
    countClaimed (setWorker ws i WorkerPhase.idle) = countClaimed ws := by
  induction ws generalizing i with
  | nil => cases hComp
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => cases hComp
      | claimed _ => cases hComp
      | completed _ => rfl
    | succ m =>
      have hSub := ih m hComp
      cases q with
      | idle => exact hSub
      | claimed _ =>
        change countClaimed (setWorker rest m WorkerPhase.idle) + 1 = countClaimed rest + 1
        rw [hSub]
      | completed _ => exact hSub

theorem countCompleted_setWorker_completed_to_idle (ws : List WorkerPhase) (i t : Nat)
    (hComp : getWorker ws i = some (WorkerPhase.completed t)) :
    countCompleted (setWorker ws i WorkerPhase.idle) + 1 = countCompleted ws := by
  induction ws generalizing i with
  | nil => cases hComp
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => cases hComp
      | claimed _ => cases hComp
      | completed _ => rfl
    | succ m =>
      have hSub := ih m hComp
      cases q with
      | idle => exact hSub
      | claimed _ => exact hSub
      | completed _ =>
        change (countCompleted (setWorker rest m WorkerPhase.idle) + 1) + 1 = countCompleted rest + 1
        omega

theorem exists_claimed_of_countClaimed_pos (ws : List WorkerPhase)
    (hPos : 0 < countClaimed ws) :
    ∃ i t, getWorker ws i = some (WorkerPhase.claimed t) := by
  induction ws with
  | nil => exact False.elim (Nat.not_lt_zero 0 hPos)
  | cons q rest ih =>
    cases q with
    | idle =>
      rcases ih hPos with ⟨i, t, hi⟩
      exact ⟨i + 1, t, hi⟩
    | claimed t =>
      exact ⟨0, t, rfl⟩
    | completed _ =>
      rcases ih hPos with ⟨i, t, hi⟩
      exact ⟨i + 1, t, hi⟩

theorem exists_completed_of_countCompleted_pos (ws : List WorkerPhase)
    (hPos : 0 < countCompleted ws) :
    ∃ i t, getWorker ws i = some (WorkerPhase.completed t) := by
  induction ws with
  | nil => exact False.elim (Nat.not_lt_zero 0 hPos)
  | cons q rest ih =>
    cases q with
    | idle =>
      rcases ih hPos with ⟨i, t, hi⟩
      exact ⟨i + 1, t, hi⟩
    | claimed _ =>
      rcases ih hPos with ⟨i, t, hi⟩
      exact ⟨i + 1, t, hi⟩
    | completed t =>
      exact ⟨0, t, rfl⟩

theorem exists_idle_of_countIdle_pos (ws : List WorkerPhase)
    (hPos : 0 < countIdle ws) :
    ∃ i, getWorker ws i = some WorkerPhase.idle := by
  induction ws with
  | nil => exact False.elim (Nat.not_lt_zero 0 hPos)
  | cons q rest ih =>
    cases q with
    | idle => exact ⟨0, rfl⟩
    | claimed _ =>
      rcases ih hPos with ⟨i, hi⟩
      exact ⟨i + 1, hi⟩
    | completed _ =>
      rcases ih hPos with ⟨i, hi⟩
      exact ⟨i + 1, hi⟩

theorem countClaimed_eq_zero_no_claimed (ws : List WorkerPhase)
    (hZero : countClaimed ws = 0) (i t : Nat) :
    getWorker ws i ≠ some (WorkerPhase.claimed t) := by
  induction ws generalizing i with
  | nil => intro h; cases h
  | cons q rest ih =>
    cases i with
    | zero =>
      cases q with
      | idle => intro h; cases h
      | claimed _ =>
        change countClaimed rest + 1 = 0 at hZero
        omega
      | completed _ => intro h; cases h
    | succ m =>
      cases q with
      | idle => exact ih hZero m
      | claimed _ =>
        change countClaimed rest + 1 = 0 at hZero
        omega
      | completed _ => exact ih hZero m

/-- Soundness of executable `step?` with respect to relational `Step`. -/
theorem step?_sound (s s' : QueueState) (a : Action) (h : step? s a = some s') :
    Step s a s' := by
  cases a with
  | claim wid =>
    change stepClaim s wid = some s' at h
    unfold stepClaim at h
    cases hGet : getWorker s.workers wid with
    | none =>
      rw [hGet] at h
      cases h
    | some p =>
      rw [hGet] at h
      cases p with
      | idle =>
        if hLt : s.nextTicket < s.capacity then
          rw [ite_eq_left_of_eq_true _ _ (eq_true hLt)] at h
          cases h
          exact Step.claim s wid hGet hLt
        else
          rw [ite_eq_right_of_eq_false _ _ (eq_false hLt)] at h
          cases h
      | claimed _ => cases h
      | completed _ => cases h
  | finish wid =>
    change stepFinish s wid = some s' at h
    unfold stepFinish at h
    cases hGet : getWorker s.workers wid with
    | none =>
      rw [hGet] at h
      cases h
    | some p =>
      rw [hGet] at h
      cases p with
      | idle => cases h
      | claimed t =>
        cases h
        exact Step.finish s wid t hGet
      | completed _ => cases h
  | retire wid =>
    change stepRetire s wid = some s' at h
    unfold stepRetire at h
    cases hGet : getWorker s.workers wid with
    | none =>
      rw [hGet] at h
      cases h
    | some p =>
      rw [hGet] at h
      cases p with
      | idle => cases h
      | claimed _ => cases h
      | completed t =>
        cases h
        exact Step.retire s wid t hGet
  | drainAdvance =>
    change stepDrain s = some s' at h
    unfold stepDrain at h
    if hCond : (0 < s.capacity &&
        Nat.beq s.nextTicket s.capacity &&
        Nat.beq s.completedCount s.capacity &&
        Nat.beq s.publishedCount s.capacity &&
        Nat.beq (countClaimed s.workers) 0) = true then
      rw [ite_eq_left_of_eq_true _ _ (eq_true hCond)] at h
      cases h
      have h1 : (0 < s.capacity &&
          Nat.beq s.nextTicket s.capacity &&
          Nat.beq s.completedCount s.capacity &&
          Nat.beq s.publishedCount s.capacity) = true ∧
          Nat.beq (countClaimed s.workers) 0 = true := Bool.and_eq_true_iff.mp hCond
      have h2 : (0 < s.capacity &&
          Nat.beq s.nextTicket s.capacity &&
          Nat.beq s.completedCount s.capacity) = true ∧
          Nat.beq s.publishedCount s.capacity = true := Bool.and_eq_true_iff.mp h1.1
      have h3 : (0 < s.capacity &&
          Nat.beq s.nextTicket s.capacity) = true ∧
          Nat.beq s.completedCount s.capacity = true := Bool.and_eq_true_iff.mp h2.1
      have h4 : decide (0 < s.capacity) = true ∧
          Nat.beq s.nextTicket s.capacity = true := Bool.and_eq_true_iff.mp h3.1
      exact Step.drainAdvance s
        (of_decide_eq_true h4.1)
        (Nat.eq_of_beq_eq_true h4.2)
        (Nat.eq_of_beq_eq_true h3.2)
        (Nat.eq_of_beq_eq_true h2.2)
        (Nat.eq_of_beq_eq_true h1.2)
    else
      rw [ite_eq_right_of_eq_false _ _ (eq_false hCond)] at h
      cases h

/-- Completeness of executable `step?` with respect to relational `Step`. -/
theorem step?_complete (s s' : QueueState) (a : Action) (h : Step s a s') :
    step? s a = some s' := by
  cases h with
  | claim wid hIdle hLt =>
    change stepClaim s wid = _
    unfold stepClaim
    rw [hIdle, ite_eq_left_of_eq_true _ _ (eq_true hLt)]
  | finish wid t hClaimed =>
    change stepFinish s wid = _
    unfold stepFinish
    rw [hClaimed]
  | retire wid t hComp =>
    change stepRetire s wid = _
    unfold stepRetire
    rw [hComp]
  | drainAdvance hCap hNext hComp hPub hZero =>
    change stepDrain s = _
    unfold stepDrain
    have hCapB : decide (0 < s.capacity) = true := decide_eq_true hCap
    have hNextB : Nat.beq s.nextTicket s.capacity = true := by rw [hNext]; exact Nat.beq_refl s.capacity
    have hCompB : Nat.beq s.completedCount s.capacity = true := by rw [hComp]; exact Nat.beq_refl s.capacity
    have hPubB : Nat.beq s.publishedCount s.capacity = true := by rw [hPub]; exact Nat.beq_refl s.capacity
    have hZeroB : Nat.beq (countClaimed s.workers) 0 = true := by rw [hZero]; rfl
    have hAll : (0 < s.capacity &&
        Nat.beq s.nextTicket s.capacity &&
        Nat.beq s.completedCount s.capacity &&
        Nat.beq s.publishedCount s.capacity &&
        Nat.beq (countClaimed s.workers) 0) = true := by
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff]
      exact ⟨⟨⟨⟨hCapB, hNextB⟩, hCompB⟩, hPubB⟩, hZeroB⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hAll)]

/-- Exact equivalence between `step?` and `Step`. -/
theorem step?_iff_Step (s s' : QueueState) (a : Action) :
    step? s a = some s' ↔ Step s a s' :=
  ⟨step?_sound s s' a, step?_complete s s' a⟩

end S262WorkQueue
