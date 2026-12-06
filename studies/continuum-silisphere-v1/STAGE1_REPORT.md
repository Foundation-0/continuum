# Stage-1 Report: `EXP-CONTSPH-V1` — Extranumeric `Continuum-SiliSphere` POC & Pure-`Init` Lean `4.36.0` Theory

- **Verdict:** **`PARTIAL`** (`overall_pass=False`)
- **Axiom Verification Mode:** `LIVE_LEAN_LITERAL_EMPTY`
- **Preregistration SHA-256:** `PREREGISTRATION.md` `e4138cce6269342ca8c907dbb03ff7438b2d399215421b2cd65b71143c69c957` | `prereg_continuum_silisphere_v1.json` `125a4095949a761c2f840a90e92b4a30e6b5e9bfd615282634ea67c4cbd79b93`
- **Verdict Envelope `payload_sha256`:** `3bd0b7e4dee21ed3021fa6078830300129c663be17b8c9b0614ebce5a83c2dd4` (`canonical_json_bytes=4020`)
- **Exact-Q Oracle `payload_sha256`:** `39ac1fef9d2553f50d7ab11abf1d4e7a1a47ba84e2e07c9fe9677b3f79b043be` (`62` exact checks, `0` floats in AST)
- **Compute / Spend / Scope (`Law 4`):** `CPU_ONLY`, `$0.00` cloud spend, `0` legacy `Qwen2.5`/`SmolLM2`, `energy_power_status=CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS`, `B2` (`google/gemma-4-E2B-it`) = `DEFERRED_STAGE2_HOST_RAM_LT_12GIB_K06`.

---

## 1. Pre-Committed Kill Gates (`PREREGISTRATION.md` Verbatim Binding)

| Gate | Result | Evidence |
|---|---|---|
| `KG-CS-1` | `True` | LIVE VERIFIED (`lake build` `RC=0`, `0` warnings; `leanchecker --fresh` `RC=0`; `203 / 203` literal `[]` axioms, `0 B` stderr) |
| `KG-CS-2` | `False` | `T2` OOD mean `0.8701` vs `B0` `0.3288` (`+0.5413`), `B1` `0.2635` (`+0.6066`); min task `0.6104`; param ratio `1.1606x` |
| `KG-CS-3` | `True` | `T2` OOD orbit drift `0.001199` vs `B0` `0.352322` (`ratio=0.0034`) & `B1` `0.301861` (`ratio=0.0040`) |
| `KG-CS-4` | `True` | `T2` `E4a` max null acc `0.2771` (`<= 0.35`); `E4b` min `r_eff=4.6529`, max `|cos|=0.4321`; collapse ctrl caught; sphere drift `1.79e-07`, Cayley drift `1.19e-07` |
| `KG-CS-5` | `True` | Exact-Q oracle `62` checks `PASS` (`0` floats AST), hygiene `13` files scanned (`0` leaks/symlinks/pycache/.lake) |

---

## 2. Pure-`Init` Lean `4.36.0` Theory (`lean/ContinuumExtranumeric.lean`, Ready for `Foundation-0/ground0`)

- **File:** `lean/ContinuumExtranumeric.lean` (`sha256:b3740b9a470c48d88ac66bdcfe36704428b834894ebaf36b0f5653d710b7efc0`), `lean/VerifyAxioms.lean` (`sha256:65997effdbdf51c86190c48c302a2d91f0a534d7482925c0fe59f3be5bfc834b`)
- **Status:** LIVE VERIFIED (`lake build` `RC=0`, `0` warnings; `leanchecker --fresh` `RC=0`; `203 / 203` literal `[]` axioms, `0 B` stderr)
- **Covered Pillars:**
  1. **Gauge-Group Action & Quotient Universality (`G_gauge`):** `GaugeAction`, `SameOrbit`, `IsGaugeQuotient`, constructive `quotient_universality_constructive`, Reynolds involution invariance, `signGaugeAction`, `switchTriAction`.
  2. **Discrete-Tokenization & Fixed-Grid Aliasing Obstructions:** `radix_slicing_aliasing_dichotomy_base3/7/13`, `radix_zero_drift_forces_collapse`, `fixed_grid_scale_obstruction_step2`, `fixed_grid_ratio_obstruction_step3`, `fixed_grid_monotone_warp_breaks_invariance`, constructive `finite_token_bucket_aliasing_obstruction`.
  3. **`SiliSphere` Core & Continuum Relational Lifts:** `cayley2D_normSq_exact`, `cayleySU2_unit_norm_exact`, arbitrary-dimension `cayley_implicit_midpoint_normSq_exact` & `cayley_woodbury_rank1_normSq_exact`, `had4_is_scaled_orth`, `had16_is_scaled_orth`, `had16_spike_dispersion_16x`, `coincLift_injective_invariant` + separation, `crossRatio_affine_invariant_cleared` + separation, `strictOrderLift_monotone_invariant` + separation, `signedCycle_switch_invariant` + non-orbit separation.
  4. **`PC-WSC` & `PlatonicGaugeBridge` Compatibility (`L`-Layer):** `benignNullspace_preserved_by_had16`, `dualGramQuad_scaled_orth_invariance`, `dualGramQuad_had16_invariance`, `multilayer_pcwsc_drift_sum_bound`, `multilayer_continuum_zero_orbit_drift`, `multilayer_sphere_normSq_preservation`, `multilayer_benign_nullspace_preserved`.

---

## 3. Ground-Up Extranumeric POC Results (`3` Seeds: `101, 202, 303`)

### 3.1 Overall Summary Across Held-Out Gauge Shifts (`E1, E2, E3`)

| Model | Params (Min..Max) | Val ID Acc | OOD Acc Mean | OOD Min Task | Orbit Drift (TV) | Pred Flip Rate | E4a Max Null Acc | E4b Min `r_eff` | E4b Max `|cos|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0` | `91716..91716` | `0.6132` | `0.3288` | `0.2313` | `0.352322` | `0.4538` | `0.2687` | `1.4462` | `0.8803` |
| `B1` | `88676..89252` | `0.6486` | `0.2635` | `0.2479` | `0.301861` | `0.4212` | `0.2604` | `1.2388` | `0.9586` |
| `T1` | `102343..102919` | `0.6333` | `0.2750` | `0.2542` | `0.340801` | `0.3924` | `0.2604` | `1.9386` | `0.8178` |
| `T2` | `99951..100631` | `0.9569` | `0.8701` | `0.6104` | `0.001199` | `0.0014` | `0.2771` | `4.6529` | `0.4321` |

### 3.2 Per-Task Breakdown (ID Acc / Held-Out OOD Acc / OOD Gauge-Orbit Drift TV)

| Task | `B0` (Discrete Tok) | `B1` (Euclidean Cont) | `T1` (`SiliSphere-Core`) | `T2` (`Continuum-SiliSphere`) |
|---|---|---|---|---|
| E1 (Unseen Radices `{3,7,13}` + Symbol Bijections) | `0.208` / **`0.251`** / `0.3210` | `0.552` / **`0.291`** / `0.1269` | `0.529` / **`0.310`** / `0.3290` | `0.871` / **`0.610`** / `0.0036` |
| E2 (Scales `[1e-3,1e3]` + `O(4)` + Radial Warp) | `0.838` / **`0.231`** / `0.6653` | `1.000` / **`0.252`** / `0.4993` | `1.000` / **`0.260`** / `0.5044` | `1.000` / **`1.000`** / `0.0000` |
| E3 (Signed-Cycle / Betti + `S_6` + Monotone Warp) | `0.794` / **`0.504`** / `0.0707` | `0.394` / **`0.248`** / `0.2794` | `0.371` / **`0.254`** / `0.1890` | `1.000` / **`1.000`** / `0.0000` |

---

## 4. Scope, Limitations & Stage-2 Path (`Law 4`)

- **Matched-Parameter Fairness:** All 4 architectures share `d_model=64, n_layers=2, n_heads=4` with parameter ratio `1.1606x` (`<= 1.25x`), identical training splits, identical epochs, and `3` deterministic CPU seeds.
- **Ablation Clarity (`T1` vs `T2`):** `T1` isolates pure `SiliSphere` unit-sphere/Cayley/Had geometry on raw coordinates (bounded norm `<= 1.2e-7`, zero outlier explosion, higher `r_eff` than `B1`), while `T2` adds the task-agnostic `Foundation-0/continuum` relational/spectral gauge-quotient lift + in-domain-only orbit/isotropy regularization (zero OOD leakage).
- **Honest `Law 4` Diagnosis on `E1` (`PARTIAL` on `KG-CS-2` per-task floor):** While `T2` achieves `1.000` OOD accuracy & `0.0000` orbit drift on both `E2` and `E3`, and achieves `99.66%` lower mean orbit drift overall (`0.0012` vs `B0` `0.3523` / `B1` `0.3019`, with `E1` drift `0.0036` & flip `0.42%`), `T2` reaches `0.6104` OOD on `E1` (`+0.359` over `B0`, `+0.320` over `B1`, but below the preregistered `0.80` per-task floor). Because `E1` orbit drift is near zero (`0.0036`), the deficit is **not** radix/symbol gauge leakage; it reflects a genuine **2-layer pairwise relational-attention expressivity limit on 3-way associativity** over held-out unseen algebraic families — a concrete Stage-2 target for 3-way/simplicial `SiliSphere` relational blocks.
- **Stage-2 Frontier LLM Contrast (`B2`):** `DEFERRED_STAGE2_HOST_RAM_LT_12GIB_K06` (zero legacy `Qwen2.5`/`SmolLM2` used; `google/gemma-4-E2B-it` zero-shot comparison deferred until host free RAM `>= 12 GiB`).
