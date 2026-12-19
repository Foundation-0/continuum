# ISPPureInit Pure-`Init` Lean 4.36.0 Verification Report

- **Schema:** `isp_pure_init_stage1_verdict.v1`
- **Package:** `ISPPureInit` (`CPU_ONLY`, `0` Mathlib, `packages = []`)
- **Anchor Verification Mode:** `standalone` (`parent_anchors_verified=false`)
- **Axiom Verification Mode:** `live_lean_isolated_tmp`
- **Overall Pass:** `true`
- **Canonical Payload SHA-256:** `f903a98a5a16d3b4bb408e18b404e586815ff774074cdc78b4ea326128b00321`

## Strict Scope Disclosure

ISPPureInit formalizes constructive finite-dimensional rational vector spaces (Vec n, Mat m n over RatQ) and the finitely-supported rational sequence space c_00(Q) (SeqQ := Quot PreSeqQ.eqv) using only {propext, Quot.sound} with zero Classical.choice. It makes zero claim of infinite-dimensional l^2 Hilbert-space completeness, Enflo/Read Banach-space counterexamples, or FTA over C.

## Lean 4.36.0 Package Summary

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Public Declarations:** `542` (`376` theorems)
- **Permitted Axioms:** `Quot.sound, propext` (`0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`/`ofReduceBool`)
- **Isolated `/tmp` `lake build`:** `RC=0` (`0` warnings)
- **1-to-1 `VerifyAxioms.lean`:** `RC=0` (`542/542` verified: `58` zero-axiom, `11` `propext`-only, `7` `Quot.sound`-only, `466` `propext+Quot.sound`, `0` forbidden)
- **Full-Environment `Lean.collectAxioms`:** `906` constants audited, `0` forbidden, `0` unaudited public declarations, `0` unexpected constants
- **Live Kernel-Pinned Milestone Types:** `31/31` passed

| Module | Public Decls | Theorems | SHA-256 |
|---|---:|---:|---|
| `ISPPureInit/RatQ.lean` | 258 | 178 | `d2d6877047779c79530c7403ab5b52ee9b7a40566c646a9e974c1b56fe11822e` |
| `ISPPureInit/InvariantSubspaceLattice.lean` | 92 | 66 | `9ec85ebff2c5885508cdc5e9ff9c210ee33eb54c366cd992f9cea8d025241f78` |
| `ISPPureInit/CyclicKrylovObstruction.lean` | 82 | 61 | `b3c03b106749cebe82df10680d3849de201e9549c1fc008e67eb88f278022298` |
| `ISPPureInit/ShiftSequenceOperator.lean` | 110 | 71 | `cb14d917248b3a85d19f17771fef6131ffd2cee9676a8ea78c956e39a5becd45` |

## Independent Exact-`Q` Oracles (`int`/`Fraction`, `0` floats)

- **InvariantSubspaceLattice:** `exact_pass=true`, `basis_det_p=3`, `t_lower_left_20=-67/18`, `split_pos_00=49/4`, `split_neg_00=25/4`, `rot2_probes=6`, `rot2_min_krylov_det=13/36`
- **CyclicKrylovObstruction:** `exact_pass=true`, `ch2_tr=19/10`, `ch2_det=211/60`, `companion3_krylov_det=1`, `jordan3_henrici_sq=2`, `jordan3_e2_krylov_det=-1`, `diag3_henrici_sq=0`, `diag3_distinct_invariants=8`
- **ShiftSequenceOperator:** `exact_pass=true`, `adj_dot_rx_y=117/20`, `norm_sq_x=75973/7056`, `commutator_coord0=3/2`, `weighted_commutator_coord0=6`, `weighted_commutator_coord1=5/4`, `min_r_eigen_residual_sq=294185/28224`

## Kill-Gate Status

| Gate | Scope | Status |
|---|---|---|
| `KG_1_live_pure_init_lean_axioms` | `in_script` | `PASS` |
| `KG_2_invariant_subspace_lattice` | `in_script` | `PASS` |
| `KG_3_cyclic_krylov_obstruction` | `in_script` | `PASS` |
| `KG_4_shift_sequence_operator` | `in_script` | `PASS` |
| `KG_5_hygiene_and_controls` | `in_script_plus_external_cli_gates_required` | `PASS` |

## Hygiene & External CLI Gates

- **AST Nodes Audited:** `21862` (`0` float literals, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`)
- **Files Scanned:** `12` (`crlf=0`, `elf=0`, `symlinks=0`, `stray_dirs=0`)
- **External CLI Gate Required:** `3x -I bit-identical parity (-I -B, -I -O -B, -I -B -W error) on --check --test`
- **External CLI Gate Required:** `audit-check --scripts verify_isp_pure_init.py --lean-audit --allow-project-import ISPPureInit --strict-ancestors --safety-scan --include-host-hygiene`
