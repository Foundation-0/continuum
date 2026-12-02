# NimbusSheaf Pure-`Init` Lean 4.36.0 Verification Report

- **Schema:** `nimbus_sheaf_stage1_verdict.v1`
- **Package:** `NimbusSheaf` (`CPU_ONLY`, `0` Mathlib, `packages = []`)
- **Anchor Verification Mode:** `standalone` (`parent_anchors_verified=false`)
- **Axiom Verification Mode:** `live_lean_isolated_tmp`
- **Overall Pass:** `true`
- **Canonical Payload SHA-256:** `e673207099baf200eac699063f416e8e7d531a9b5ebed818579cf5e629552eef`

## Strict Scope Disclosure

StepanovWeilToy formalizes finite-dimensional rational quadratic forms, 2x2 Gram determinants, Kronecker tensor powers, and finite-signature obstructions over RatQ only (zero claim of analytic RH). CellularSheafNormality covers finite-graph rational sheaves and matrices. NimbusVietaCollapse is derived 100% clean-room from standard elementary symmetric polynomial algebra.

## Lean 4.36.0 Package Summary

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Public Declarations:** `435` (`300` theorems)
- **Permitted Axioms:** `Quot.sound, propext` (`0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`/`ofReduceBool`)
- **Isolated `/tmp` `lake build`:** `RC=0` (`0` warnings)
- **1-to-1 `VerifyAxioms.lean`:** `RC=0` (`435/435` verified: `61` zero-axiom, `6` `propext`-only, `2` `Quot.sound`-only, `366` `propext+Quot.sound`, `0` forbidden)
- **Full-Environment `Lean.collectAxioms`:** `742` constants audited, `0` forbidden, `0` unaudited public declarations
- **Live Kernel-Pinned Milestone Types:** `18/18` passed

| Module | Public Decls | Theorems | SHA-256 |
|---|---:|---:|---|
| `NimbusSheaf/RatQ.lean` | 271 | 187 | `e71bf0179b5183f2bd9e4c4fdc4857b4bba459dabcdc2ef1928f8c0fb12349c4` |
| `NimbusSheaf/NimbusVietaCollapse.lean` | 63 | 44 | `488fce826956e005bc13bc94a2d7c50cd9f85c74added701b90ed975cd95932f` |
| `NimbusSheaf/CellularSheafNormality.lean` | 60 | 42 | `1e34e919d1cd85f0978c3743cb01c3e1515365f807fc94ee2716b5eca42eee87` |
| `NimbusSheaf/StepanovWeilToy.lean` | 41 | 27 | `82e7b94b6a0b8e2df43851f3b480869398e4645770ca5788c034b53940a18aec` |

## Independent Exact-`Q` Oracles (`int`/`Fraction`, `0` floats)

- **NimbusVietaCollapse:** `exact_pass=true`, `vieta_collapse_checks=20`, `delta2_edge_midpoint_val=1`, `delta2_centroid_val=7/3`
- **CellularSheafNormality:** `exact_pass=true`, `symm_henrici_sq=0`, `jordan_shear2_henrici_sq=32`, `chain3_norms_sq=['1', '4', '16', '0']`, `c3_nonflat_defect_sq=968/125`, `c4_mobius_defect_sq=8`
- **StepanovWeilToy:** `exact_pass=true`, `kron_det2=['4', '48', '448']`, `offline_crossing_k_star=49`, `sig12_det2=-7`, `sig22_lead3_minor=-1`, `sig22_det2=-13`

## Kill-Gate Status

| Gate | Scope | Status |
|---|---|---|
| `KG_1_live_pure_init_lean_axioms` | `in_script` | `PASS` |
| `KG_2_nimbus_vieta_collapse` | `in_script` | `PASS` |
| `KG_3_cellular_sheaf_normality` | `in_script` | `PASS` |
| `KG_4_stepanov_weil_toy` | `in_script` | `PASS` |
| `KG_5_hygiene_and_controls` | `in_script_plus_external_cli_gates_required` | `PASS` |

## Hygiene & External CLI Gates

- **AST Nodes Audited:** `19719` (`0` float literals, `0` `ast.Div`, `0` bare `assert`)
- **Files Scanned:** `12` (`crlf=0`, `elf=0`, `symlinks=0`, `stray_dirs=0`)
- **External CLI Gate Required:** `3x -I bit-identical parity (-I -B, -I -O -B, -I -B -W error) on --standalone --check --test`
- **External CLI Gate Required:** `audit-check --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene`
