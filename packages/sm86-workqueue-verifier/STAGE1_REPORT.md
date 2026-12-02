# Stage-1 Verification Report: Ampere `sm_86` SASS Auditor & Pure-`Init` Lean `4.36.0` Work-Queue Verifier

- **Schema:** `sm86_workqueue_verdict.v1`
- **Package ID:** `sm86-workqueue-verifier` (`sm86-sass-workqueue-v1`)
- **Novelty Classification (`Law 4`):** `N1`
- **Execution Mode:** `CPU-only` (`0` GPU launches, `0` model weights, `0` `.lake`/`__pycache__`/ELF retained)
- **Lean Verification Mode:** `live_lean_436`
- **Overall In-Script Pass:** `True`
- **Payload SHA-256:** `11ea74934bb112307a85222c38002b4f7d420c4749df448695e3aa98d14352ff`

## 1. Kill-Gate Ledger

| Gate ID | Scope | Status | Summary |
| :--- | :--- | :--- | :--- |
| `G1` | `in_script` | `PASS` | 15/15 blind-spot controls PASS |
| `G2` | `in_script` | `PASS` | 23/23 R5 controls PASS (min 18) |
| `G3` | `in_script` | `PASS` | 152 decls, 6/6 caught & 6/6 reachable, lake_rc=0 |
| `G4` | `in_script` | `PASS` | 152/152 decls <= [propext, Quot.sound] |
| `G5` | `external_cli_gates_required` | `PENDING_3X_CLI` | in-script hygiene_ok=True; external 3x -I CLI parity run required |
| `G6` | `external_cli_gates_required` | `EXTERNAL_CLI_REQUIRED` | verified externally via `python3 -B -m aletheia audit-check --lean-audit --strict-ancestors` |

## 2. Ampere `sm_86` Static SASS Auditor & R5 Suite

- **R5 Controls Passed:** `23/23` (`all_pass=True`)
- **Closed Upstream Blind Spots (`tobi/dgx-station-autoresearch` / `sm103_static_audit.ts`):**
  1. Strong GPU-scope atomics/stores (`ATOMG.E.ADD.STRONG.GPU`, `ATOMG.E.CAS.STRONG.GPU`, `STG.E.STRONG.GPU`, `STG.E.STRONG.SYS`) & Tensor MMA (`HMMA.16816.F32`, PTX `mma.sync.aligned.m16n8k16`).
  2. Local-memory spills (`LDL*`/`STL*`), `ptxas` zero-spill banner contradiction (`ffn_router`-class `Stack 8 B / Spill 8/8`), Ampere 4-bank GPR read-port conflicts (including `.64`/`.128` register-pair expansion & explicit `--max-bank-conflicts` gating), and strict `LDSM`/`ldmatrix` vs `LDGSTS`/`cp.async` vs `TMA` separation.
  3. Strict `BAR.*` vs `MEMBAR.*`/`FENCE.*` vs `SYNCS.*` vs `ERRBAR`/`DEPBAR` separation, dual-issue `{ ... }` bundle unpacking (including missing-`;` `MALFORMED_BUNDLE` splitting), live `@P0 BAR.SYNC` deadlock hazard detection vs dead `@!PT LDS` filtering, and orthogonal PTX/SASS cache hints (`LDG.E.NA.LTC256B.CONSTANT`, `.cg`/`.wt`) vs ordering scopes (`STRONG.GPU`/`.release.gpu`).
- **Multi-Metric Pareto Gate (`#54/#55`):** Exact-rational (`Fraction`) non-domination + measured-negatives ledger verified (`R5_13_PARETO_54_55_GOVERNANCE`).

## 3. Pure-`Init` Lean `4.36.0` Work-Queue Suite (`S262WorkQueue`)

- **Toolchain / Packages:** `leanprover/lean4:v4.36.0` (`packages = []`, count `0`, `0` Mathlib)
- **Public Declarations:** `152` (`VerifyAxioms.lean` 1-to-1 coverage: `152`)
- **Broken/Deadlock Protocol Mutations Proved Caught & Reachable from `initState`:** `6/6` caught, `6/6` reachable
- **Per-Module Declarations:** `{"FiniteExhaustive.lean": 33, "Invariants.lean": 34, "Model.lean": 51, "Mutations.lean": 34}`
- **Live `/tmp` `lake build` RC:** `0`
- **Live `/tmp` `VerifyAxioms.lean` RC:** `0`
- **Live Audited Decls:** `152/152`
- **Live Axiom Ledger (permitted `<= [propext, Quot.sound]`):** `{"Quot.sound,propext": 30, "none": 31, "propext": 91}` (`0` `Classical.choice`, `0` `sorryAx`, `0` compiler-trust axioms)

## 4. Workspace Hygiene & Anchor SHA-256 Ledger

- **Hygiene Clean (`os.walk(followlinks=False)`):** `True` (`forbidden_dirs=0`, `symlinks=0`, `elf=0`, `crlf=0`, `home_leaks=0`)
- **`PROTOCOL.md`:** `ec33ae8a13d4ee07179b3d113802cffb18f636e45875fcc53c8d35a4ce79d8bd`
- **`PRIOR_ART.md`:** `9f8edaa624602ae1a59b10a01a4528691f51f17a357d3a1202d30fe11609a2f5`
- **`sm_86_sass_audit.py`:** `02eb23f2329c738c67f88c87898cf47627f6fef75401541dd7c3334ff575fa52`
