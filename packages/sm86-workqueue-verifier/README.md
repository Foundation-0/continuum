# sm86-workqueue-verifier (`S262WorkQueue` + Ampere `sm_86` Static SASS Auditor)

Self-contained, Pure-`Init` Lean `4.36.0` formalization (`152` explicit public declarations; `0` Mathlib, `packages = []`, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`, axioms strictly bounded by `[propext, Quot.sound]`) paired with a zero-dependency Python static SASS/PTX auditor (`sm_86_sass_audit.py`) and `23`-control adversarial/mutation verification suite targeting NVIDIA Ampere `sm_86` persistent GPU kernels.

## Formal & Static Verification Scope

1. **Pure-`Init` Lean `4.36.0` Work-Queue Suite (`lean/S262WorkQueue/`, `152` public declarations):**
   - `S262WorkQueue/Model.lean` (`51` decls): Lock-free persistent GPU work-queue & last-arriver epoch-drain state machine (`WorkState`, `Action`, relational `Step`, executable `step?`, and `step?_iff_Step` equivalence).
   - `S262WorkQueue/Invariants.lean` (`34` decls): Universal parametric induction across all capacities `T >= 1` and workers `W >= 1` (`SafeInv`, conservation, no-double-claim, epoch monotonicity, drain safety, last-arriver uniqueness, deadlock freedom, 1-step CTA claim/finish enabledness, and bounded existential `EF` epoch drain within `3T + 1` steps via tight Lyapunov measure `workMeasure s <= 3 * s.capacity`).
   - `S262WorkQueue/FiniteExhaustive.lean` (`33` decls): `stepFast_eq_step?`, sound Boolean invariant checker `checkStateSafeBool_sound`, and `6` kernel `decide` (zero `native_decide`) exhaustive finite-state BFS suites.
   - `S262WorkQueue/Mutations.lean` (`34` decls): `6/6` broken/deadlock protocol mutations (missing GPU atomic, missing release fence, premature epoch drain, unbounded ticket claim, ABA epoch reset, predicated-barrier deadlock), each with BOTH a kernel-checked `mutN_reachable_from_init` proof and a safety/deadlock counterexample.
   - `VerifyAxioms.lean`: Live 1-to-1 `#print axioms` sweep over all `152` public declarations (`31` zero-axiom, `91` `[propext]`, `30` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` compiler-trust axioms).

2. **Exact Ampere `sm_86` Static SASS/PTX Auditor (`sm_86_sass_audit.py`, `23/23` R5 controls):**
   - Closes three static-audit blind-spot classes empirically anchored to `ptxas -arch=sm_86` (`CUDA 13.4 V13.4.92`) / `cuobjdump --dump-sass`:
     1. Strong GPU-scope atomics/stores (`ATOMG.E.ADD.STRONG.GPU`, `ATOMG.E.CAS.STRONG.GPU`, `STG.E.STRONG.GPU`, `STG.E.STRONG.SYS`) and Tensor Core MMA (`HMMA`/`IMMA`/`DMMA`/`BMMA`, `mma.sync.aligned.m16n8k16`).
     2. Local-memory spills (`LDL*`/`STL*`), `ptxas` zero-spill banner contradictions, Ampere 4-bank GPR read-port conflicts (including `.64`/`.128` register-pair expansion & optional `--max-bank-conflicts` gating), and strict `LDSM`/`ldmatrix` vs. `LDGSTS`/`cp.async` vs. `TMA` separation.
     3. Strict `BAR.*` vs. `MEMBAR.*`/`FENCE.*` vs. `SYNCS.*` vs. `ERRBAR`/`DEPBAR` separation, dual-issue `{ ... }` unpacking (including missing-`;` `MALFORMED_BUNDLE` splitting), live `@P0 BAR.SYNC` deadlock hazard detection vs. dead `@!PT` padding filtering, orthogonal cache hints (`LDG.E.NA.LTC256B.CONSTANT`, `.cg`/`.wt`) vs. ordering scopes, and exact-`Fraction` multi-metric Pareto frontier gating.

## Honest Scope Boundaries

- All claims are strictly static (`sm_86` SASS/PTX analysis) and mathematical (Pure-`Init` Lean `4.36.0` transition-system proofs); no live GPU silicon speedup or NVML energy measurements are claimed.
- Universal liveness proves 1-step claim/finish enabledness and bounded existential (`EF`) epoch drain within `3T + 1` steps rather than fair-scheduled per-CTA starvation freedom under an adversarial scheduler.
- Headerless PTX snippets lacking `.version`/`.entry` headers are a documented non-blocking parser edge.

## Standalone Verification

```bash
# 1. Build and audit Lean axioms directly
cd lean
lake build
lake env lean VerifyAxioms.lean

# 2. Run 3x isolated deterministic parity check & 23-control test suite
cd ..
PYTHONDONTWRITEBYTECODE=1 python3 -I -B sm_86_sass_audit.py --check --test > /tmp/wq1.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B sm_86_sass_audit.py --check --test > /tmp/wq2.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error sm_86_sass_audit.py --check --test > /tmp/wq3.json
cmp /tmp/wq1.json /tmp/wq2.json && cmp /tmp/wq2.json /tmp/wq3.json
rm -f /tmp/wq1.json /tmp/wq2.json /tmp/wq3.json
```

## References

- **Lütke, T. (`tobi/dgx-station-autoresearch`, `main @ c0de06e6`):** Lock-free GPU-scope persistent work-queue atomics, streaming cache hints, multi-metric Pareto lessons, and static SASS auditing (`sm103_static_audit.ts`).
- **Carey, M. (`mattzcarey/everystate`, `MIT`):** High-performance TLA+ model checking and broken/deadlock protocol mutation discipline.

## License

Licensed under the **Apache License, Version 2.0** (`SPDX-License-Identifier: Apache-2.0`). See [`LICENSE`](LICENSE).
