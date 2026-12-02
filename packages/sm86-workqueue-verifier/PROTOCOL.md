# Verification Protocol: Ampere `sm_86` Exact Static SASS Auditor & Pure-`Init` Lean `4.36.0` Persistent Work-Queue Verifier

- **Package ID:** `sm86-workqueue-verifier`
- **Date Locked:** `2026-12-02`
- **Epistemic / Novelty Classification (`Law 4`):** `N1` (engineering synthesis, regex blind-spot remediation, and pure-`Init` Lean `4.36.0` formalization grounded in `tobi/dgx-station-autoresearch` `main @ c0de06e6` and `mattzcarey/everystate` `MIT`, targeting NVIDIA Ampere `sm_86` persistent kernels).
- **Execution Mode:** **Strictly CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, `0` model weights, `0` `.lake`/`__pycache__`/ELF artifacts retained). Offline `ptxas -arch=sm_86` / `cuobjdump --dump-sass` reference syntax verification was performed in an isolated temporary directory with zero cubin/ELF artifacts retained. Live RTX 3080 `sm_86` throughput/EDP Pareto execution is explicitly outside this static/formal package.

---

## 1. Target Surfaces

Persistent GPU inference and fused-kernel engines on NVIDIA Ampere `sm_86` rely on two guarantees:

1. **Static Machine-Code & Register-Spill Fidelity (`SASS` / `PTX`):**
   Upstream `tobi/dgx-station-autoresearch` (`sm103_static_audit.ts`) demonstrated both the value of static SASS auditing (catching `ffn_router_hc_megakernel_16` spilling `Stack 8 B, Spill S/L 8/8` despite a zero-spill source banner) and three static-audit regex blind-spot classes closed here for Ampere `sm_86`:
   - **Blind Spot 1 — GPU-Scope Strong Atomics/Stores & Tensor MMA:** Isolates `STG.E.STRONG.GPU` / `STG.E.STRONG.SYS` / `LDG.E.STRONG.GPU`, `ATOMG.E.ADD.STRONG.GPU` / `ATOMG.E.CAS.STRONG.GPU` / `RED.E.ADD.STRONG.GPU`, and Ampere Tensor Core `HMMA`/`IMMA`/`DMMA`/`BMMA` + PTX `mma.sync.aligned.m16n8k16`.
   - **Blind Spot 2 — Register-Bank Conflicts, Local Spills (`LDL`/`STL`), & Matrix/Async Load Separation:** Guards local-memory spills (`LDL*`/`STL*`), `ptxas` stack/spill metadata vs. source zero-spill banner contradictions, Ampere 4-bank GPR source conflicts (`R0..R255` mod 4, including `.64`/`.128` wide register-pair expansion with exact telemetry by default and fail-closed `REGISTER_BANK_CONFLICT` gating when an explicit `--max-bank-conflicts` budget is supplied), and strictly separates `LDSM`/`ldmatrix` vs. `LDGSTS`/`cp.async` vs. `TMA` (`UTMALDG`/`UTMASTG`).
   - **Blind Spot 3 — Predicated / Dual-Issue Barriers & Orthogonal Cache Hints:** Separates CTA execution barriers (`BAR.SYNC`, `BAR.SYNC.DEFER_BLOCKING`, `BAR.ARV`, `WARPSYNC`) from memory fences (`MEMBAR.*`, `FENCE.*`), error/dependency barriers (`ERRBAR`, `LDGDEPBAR`, `DEPBAR.*`), and `SYNCS.*`; unpacks dual-issue bundles `{ INST1 ; INST2 ; }` (flagging malformed missing-`;` bundles as `MALFORMED_BUNDLE`); distinguishes live predicated hazards (`@P0 BAR.SYNC`) from `ptxas`-emitted dead-predicated padding (`@!PT LDS RZ, [RZ] ;`); and classifies Ampere streaming cache hints (`LDG.E.NA.LTC256B.CONSTANT` / `LDG.E.EF.LTC256B` / `LDG.E.EL` / `STG.E.CG` / `STG.E.WT` and PTX `ld.global.nc.L1::no_allocate.L2::256B`, `st.global.cg`) orthogonally from memory-ordering scopes (`STRONG.GPU` / `.release.gpu`).
   - **Multi-Metric Pareto Gate (`#54/#55` Governance Lesson):** Replaces single-scalar gating with an exact-rational (`Fraction`/`int`) multi-metric Pareto frontier evaluator + mandatory measured-negatives ledger inside `sm_86_sass_audit.py`.

2. **Formal Concurrency Verification (`everystate`-Inspired Pure-`Init` Lean `4.36.0`):**
   Inspired by `mattzcarey/everystate` (`MIT`), `S262WorkQueue` formalizes the lock-free persistent GPU work-queue and last-arriver epoch-drain protocol (`atom.global.acq_rel.gpu.add.u32` + `MEMBAR.ALL.GPU` + `STG.E.STRONG.GPU`) directly in **Pure-`Init` Lean `4.36.0`** (`packages = []`, `0` Mathlib, `<= [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`):
   - **Parametric universal safety, conservation, no-double-claim, epoch monotonicity, drain safety, last-arriver uniqueness, deadlock freedom, 1-step CTA claim/finish enabledness, and bounded existential (`EF`) epoch drain within $3T+1$ steps** (`workMeasure s <= 3 * s.capacity`) for ALL capacities $T \ge 1$ and worker counts $W \ge 1$ by structural induction (without claiming fair-scheduled per-CTA starvation freedom under an adversarial scheduler);
   - **Exhaustive finite-state BFS safety, deadlock freedom, and bounded existential (`EF`) epoch-drain reachability within $3T+1$ steps from every reachable state** over concrete $(T, W)$ state graphs verified by pure kernel `decide` (zero `native_decide`); and
   - **6 explicit broken/deadlock protocol mutations**, each with BOTH a kernel-checked reachability proof from `initState` and a counterexample proof demonstrating non-vacuous detection of missing GPU atomics, missing release fences, premature epoch drain, unbounded ticket claims, ABA epoch resets, and predicated-barrier deadlocks.

---

## 2. Locked Verification Gates

| Gate ID | Name | Verification Scope | Exact Pass Criterion |
| :--- | :--- | :--- | :--- |
| `G1` | `SASS_BLINDSPOT_CLOSURE` | `in_script` | Exact classification (`100%` precision & recall) across all 15 blind-spot controls spanning all 3 blind-spot families. |
| `G2` | `R5_ADVERSARIAL_AND_MUTATION_SUITE` | `in_script` | `>= 18` (`23/23`) synthetic + adversarial controls PASS: all 3 blind spots, zero-spill banner contradiction, dual-issue hidden `STL`, predicated `BAR.SYNC` hazard, dead-pred `@!PT LDS` non-FP, `ptxas`-13.4 `sm_86` reference SASS fixture, `O_NOFOLLOW` symlink/FIFO/ancestor rejection, strict JSON matrix, Lean lexer/tamper tests, and `#54/#55` exact-`Fraction` Pareto gate. |
| `G3` | `PURE_INIT_LEAN436_WORKQUEUE` | `in_script` (`--live-lean` default) | Pure-`Init` Lean `4.36.0` package `S262WorkQueue` (`packages = []`, `0` Mathlib): isolated `/tmp` `lake build` `RC=0`; `152` public declarations; `6/6` broken/deadlock mutations caught and proved reachable from `initState`. |
| `G4` | `AXIOM_HYGIENE_AND_GROUND0_READY` | `in_script` (`--live-lean` default) | `VerifyAxioms.lean` covers `100%` (`152/152`) of public declarations in `S262WorkQueue` via live `#print axioms`: permitted axioms `<= {propext, Quot.sound}`; `0` `Classical.choice`, `0` `sorryAx`, `0` compiler-trust axioms. |
| `G5` | `TRIPLE_ISOLATED_PARITY` | `external_cli_gates_required` + `in_script` hygiene | Bit-identical canonical JSON output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`0` warnings); recursive `os.walk(..., followlinks=False)` hygiene clean (`0` `.lake`/`__pycache__`/ELF/CRLF/symlinks/home leaks). |
| `G6` | `EXTERNAL_AUDIT_CHECK_PASS` | `external_cli_gates_required` | External static hygiene + Lean pure-`Init` audit gate exits `0` (`PASS`). |

---

## 3. Immutable Locked Parameters

```json
{
  "schema": "protocol_sm86_workqueue.v1",
  "package_id": "sm86-workqueue-verifier",
  "suite_id": "sm86-sass-workqueue-v1",
  "target_arch": "sm_86",
  "novelty_class": "N1",
  "cpu_only_stage1": true,
  "max_regs_zero_spill_budget": 48,
  "max_spill_bytes": 0,
  "max_stack_frame_bytes": 0,
  "min_r5_controls": 18,
  "min_lean_broken_mutations": 6,
  "allowed_lean_axioms": ["propext", "Quot.sound"],
  "lean_toolchain": "leanprover/lean4:v4.36.0",
  "lean_library_name": "S262WorkQueue"
}
```

---

## 4. Non-Claims & Honest Scope Boundary

- This package does **not** claim live RTX 3080 silicon speedup or NVML energy measurements; all claims are strictly static (`sm_86` SASS/PTX analysis + offline `ptxas`/`cuobjdump` reference syntax) and mathematical (Pure-`Init` Lean `4.36.0` kernel-checked proofs).
- This package does **not** claim an `N2` novel concurrency primitive; it is a `Law 4: N1` pure-`Init` formalization and static-verifier hardening grounded in credited prior art (`tobi/dgx-station-autoresearch` and `mattzcarey/everystate`).
