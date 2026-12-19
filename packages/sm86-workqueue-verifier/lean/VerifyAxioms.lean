/-
SPDX-License-Identifier: Apache-2.0
VerifyAxioms.lean — Live Axiom Audit for S262WorkQueue (Ampere sm_86 Persistent Work-Queue Verifier).

One `#print axioms` line for every public declaration (inductive, structure, def, theorem)
across Model.lean, Invariants.lean, FiniteExhaustive.lean, and Mutations.lean (152 decls).
Permitted axioms: subset of `{propext, Quot.sound}` only (zero Classical.choice,
zero sorryAx, zero Lean.ofReduceBool / Lean.ofReduceNat / Lean.trustCompiler, zero Mathlib).
-/

import S262WorkQueue

-- S262WorkQueue/Model.lean (51 decls)
#print axioms S262WorkQueue.WorkerPhase
#print axioms S262WorkQueue.WorkerPhase.beq
#print axioms S262WorkQueue.WorkerPhase.beq_true_iff
#print axioms S262WorkQueue.workersBeq
#print axioms S262WorkQueue.QueueState
#print axioms S262WorkQueue.QueueState.beq
#print axioms S262WorkQueue.initWorkers
#print axioms S262WorkQueue.initState
#print axioms S262WorkQueue.getWorker
#print axioms S262WorkQueue.setWorker
#print axioms S262WorkQueue.countIdle
#print axioms S262WorkQueue.countClaimed
#print axioms S262WorkQueue.countCompleted
#print axioms S262WorkQueue.resetWorkers
#print axioms S262WorkQueue.Action
#print axioms S262WorkQueue.Step
#print axioms S262WorkQueue.stepClaim
#print axioms S262WorkQueue.stepFinish
#print axioms S262WorkQueue.stepRetire
#print axioms S262WorkQueue.stepDrain
#print axioms S262WorkQueue.step?
#print axioms S262WorkQueue.Reachable
#print axioms S262WorkQueue.ReachableWithin
#print axioms S262WorkQueue.Reachable.trans
#print axioms S262WorkQueue.reachable_of_within
#print axioms S262WorkQueue.initWorkers_length
#print axioms S262WorkQueue.getWorker_initWorkers_none_or_idle
#print axioms S262WorkQueue.countClaimed_initWorkers
#print axioms S262WorkQueue.countCompleted_initWorkers
#print axioms S262WorkQueue.countIdle_initWorkers
#print axioms S262WorkQueue.setWorker_length
#print axioms S262WorkQueue.resetWorkers_length
#print axioms S262WorkQueue.countClaimed_resetWorkers
#print axioms S262WorkQueue.countCompleted_resetWorkers
#print axioms S262WorkQueue.getWorker_resetWorkers_claimed
#print axioms S262WorkQueue.getWorker_setWorker_same
#print axioms S262WorkQueue.getWorker_setWorker_ne
#print axioms S262WorkQueue.count_partition
#print axioms S262WorkQueue.countClaimed_setWorker_idle_to_claimed
#print axioms S262WorkQueue.countCompleted_setWorker_idle_to_claimed
#print axioms S262WorkQueue.countClaimed_setWorker_claimed_to_completed
#print axioms S262WorkQueue.countCompleted_setWorker_claimed_to_completed
#print axioms S262WorkQueue.countClaimed_setWorker_completed_to_idle
#print axioms S262WorkQueue.countCompleted_setWorker_completed_to_idle
#print axioms S262WorkQueue.exists_claimed_of_countClaimed_pos
#print axioms S262WorkQueue.exists_completed_of_countCompleted_pos
#print axioms S262WorkQueue.exists_idle_of_countIdle_pos
#print axioms S262WorkQueue.countClaimed_eq_zero_no_claimed
#print axioms S262WorkQueue.step?_sound
#print axioms S262WorkQueue.step?_complete
#print axioms S262WorkQueue.step?_iff_Step

-- S262WorkQueue/Invariants.lean (34 decls)
#print axioms S262WorkQueue.AllClaimedLt
#print axioms S262WorkQueue.NoDoubleClaim
#print axioms S262WorkQueue.SafeInv
#print axioms S262WorkQueue.initState_safe
#print axioms S262WorkQueue.step_preserves_safe
#print axioms S262WorkQueue.reachable_safe
#print axioms S262WorkQueue.reachable_workers_length
#print axioms S262WorkQueue.reachable_nextTicket_le_capacity
#print axioms S262WorkQueue.reachable_completed_le_nextTicket
#print axioms S262WorkQueue.reachable_completed_le_capacity
#print axioms S262WorkQueue.reachable_conservation_law
#print axioms S262WorkQueue.reachable_fence_published_eq_completed
#print axioms S262WorkQueue.reachable_no_double_claim
#print axioms S262WorkQueue.reachable_claimed_ticket_lt_nextTicket
#print axioms S262WorkQueue.reachable_epoch_eq_drained
#print axioms S262WorkQueue.step_epoch_monotonic
#print axioms S262WorkQueue.reachable_epoch_monotonic
#print axioms S262WorkQueue.intra_epoch_ticket_monotonic
#print axioms S262WorkQueue.intra_epoch_completed_monotonic
#print axioms S262WorkQueue.drain_requires_full_completion_and_zero_inflight
#print axioms S262WorkQueue.last_arriver_unique
#print axioms S262WorkQueue.workMeasure
#print axioms S262WorkQueue.intra_epoch_step_decreases_workMeasure
#print axioms S262WorkQueue.workMeasure_le_three_cap
#print axioms S262WorkQueue.workMeasure_initState
#print axioms S262WorkQueue.workMeasure_zero_enables_drain
#print axioms S262WorkQueue.positive_workMeasure_has_intra_epoch_step
#print axioms S262WorkQueue.no_deadlock_of_safe
#print axioms S262WorkQueue.no_deadlock_reachable
#print axioms S262WorkQueue.idle_worker_claim_enabled
#print axioms S262WorkQueue.claimed_worker_can_finish
#print axioms S262WorkQueue.epoch_drain_within_workMeasure
#print axioms S262WorkQueue.reachable_can_drain_epoch
#print axioms S262WorkQueue.initState_drains_in_three_cap_plus_one

-- S262WorkQueue/FiniteExhaustive.lean (33 decls)
#print axioms S262WorkQueue.listAll
#print axioms S262WorkQueue.listAny
#print axioms S262WorkQueue.addWorkerActions
#print axioms S262WorkQueue.allActions
#print axioms S262WorkQueue.stepFast
#print axioms S262WorkQueue.stepFast_eq_step?
#print axioms S262WorkQueue.stateMem
#print axioms S262WorkQueue.expandActions
#print axioms S262WorkQueue.bfsLayer
#print axioms S262WorkQueue.bfsLoop
#print axioms S262WorkQueue.exploreFinite
#print axioms S262WorkQueue.checkAllClaimedLtBool
#print axioms S262WorkQueue.ticketNotClaimedBool
#print axioms S262WorkQueue.checkNoDoubleClaimBool
#print axioms S262WorkQueue.checkEnabledBool
#print axioms S262WorkQueue.checkStateSafeBool
#print axioms S262WorkQueue.checkAllClaimedLtBool_sound
#print axioms S262WorkQueue.ticketNotClaimedBool_sound
#print axioms S262WorkQueue.checkNoDoubleClaimBool_sound
#print axioms S262WorkQueue.checkStateSafeBool_sound
#print axioms S262WorkQueue.findClaimedIdx
#print axioms S262WorkQueue.findCompletedIdx
#print axioms S262WorkQueue.findIdleIdx
#print axioms S262WorkQueue.progressAction
#print axioms S262WorkQueue.canReachNextEpoch
#print axioms S262WorkQueue.checkExploredSuite
#print axioms S262WorkQueue.verifyFiniteSuite
#print axioms S262WorkQueue.exhaustive_T1_W2_two_epochs_verified
#print axioms S262WorkQueue.exhaustive_T2_W1_two_epochs_verified
#print axioms S262WorkQueue.exhaustive_T2_W2_verified
#print axioms S262WorkQueue.exhaustive_T3_W1_verified
#print axioms S262WorkQueue.exhaustive_T2_W3_verified
#print axioms S262WorkQueue.exhaustive_T3_W2_verified

-- S262WorkQueue/Mutations.lean (34 decls)
#print axioms S262WorkQueue.mut1_NonAtomicDualClaim
#print axioms S262WorkQueue.mut1_witness
#print axioms S262WorkQueue.mut1_reachable_from_init
#print axioms S262WorkQueue.mut1_violates_no_double_claim
#print axioms S262WorkQueue.mut1_caught_by_checker
#print axioms S262WorkQueue.mut2_UnfencedFinish
#print axioms S262WorkQueue.mut2_afterClaim
#print axioms S262WorkQueue.mut2_witness
#print axioms S262WorkQueue.mut2_reachable_from_init
#print axioms S262WorkQueue.mut2_violates_fence_published
#print axioms S262WorkQueue.mut2_caught_by_checker
#print axioms S262WorkQueue.mut3_PrematureDrain
#print axioms S262WorkQueue.mut3_preDrain
#print axioms S262WorkQueue.mut3_witness
#print axioms S262WorkQueue.mut3_reachable_from_init
#print axioms S262WorkQueue.mut3_violates_conservation
#print axioms S262WorkQueue.mut3_caught_by_checker
#print axioms S262WorkQueue.mut4_UnboundedClaim
#print axioms S262WorkQueue.mut4_witness
#print axioms S262WorkQueue.mut4_reachable_from_init
#print axioms S262WorkQueue.mut4_violates_ticket_bound
#print axioms S262WorkQueue.mut4_caught_by_checker
#print axioms S262WorkQueue.mut5_NonMonotonicDrain
#print axioms S262WorkQueue.mut5_readyAtEpoch1
#print axioms S262WorkQueue.mut5_witness
#print axioms S262WorkQueue.mut5_reachable_from_init
#print axioms S262WorkQueue.mut5_step_from_ready
#print axioms S262WorkQueue.mut5_violates_epoch_monotonic_and_alignment
#print axioms S262WorkQueue.mut5_caught_by_checker
#print axioms S262WorkQueue.mut6_PredicatedBarrierStep
#print axioms S262WorkQueue.mut6_deadlockState
#print axioms S262WorkQueue.mut6_reachable_from_init
#print axioms S262WorkQueue.mut6_causes_total_deadlock
#print axioms S262WorkQueue.all_six_everystate_mutations_caught
