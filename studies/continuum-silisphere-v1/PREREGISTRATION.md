# Preregistration: `EXP-CONTSPH-V1` — Extranumeric `Continuum-SiliSphere` Ground-Up POC & Pure-`Init` Lean `4.36.0` Theory

- **Experiment ID:** `EXP-CONTSPH-V1`
- **Date (UTC):** `2026-12-06T11:18:00Z`
- **Research Motivation:** Investigating ground-up continuum architectures (`SiliSphere` + `Foundation-0/continuum`) for detecting **extranumeric patterns** (Stage A $\to$ Stage B), testing whether discrete-token architectures suffer structural gauge-aliasing obstructions compared to coordinate-/radix-/unit-free hyperspherical relational operators.
- **Budget & Compute Policy:** **`$0.00` cloud spend** (strictly local CPU PyTorch + Pure-`Init` Lean `4.36.0`, `< 1 GiB` RAM, `< 120 s` CPU training/eval, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `ZERO` legacy `Qwen2.5`/`SmolLM2`).
- **Energy / Power Scope (Honest Scope):** `CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS`.

---

## 1. Excavated Upstream Primitives (Prior Continuum & Spherical Primitives)

Every operator formalized and tested here builds directly on verified repository primitives (zero reinvention):

1. **`Foundation-0/continuum` (`main`, `thesis/continuum.md`, `periodic-table-invariants/`, `packages/*`, PR `#34`):**
   - `thesis/continuum.md` §I–§IV: cardinality mismatch $\aleph_0 < \mathfrak{c}$ (countable discrete nets vs. uncountable continuum), observer gauge group $G_{\mathrm{obs}}$ acting on readouts $F$ with invariant fixed-point categorical limit and Reynolds average $\bar F = \int_{G_{\mathrm{obs}}} (F \circ g)\,d\mu(g)$, emergence/commutation defect $\delta_{\mathrm{emg}} \to 0$, and the four imperatives (compute in continuous geometry before digitizing; operator-to-operator gauge-equivariant learning; periodic table of invariants).
   - `periodic-table-invariants/`: 4-class $\aleph_0 \to \mathfrak{c}$ Finite-Net Obstruction Taxonomy (Class A Diophantine incommensurability, Class B subtractive cancellation, Class C topological winding / `C1P` / $\mathbb{Z}_2$ twisted sheaf $\check{H}^1$, Class D commutation/Markov lumpability defect $\delta_{\mathrm{emg}} > 0$) + `16`-entry Periodic Table (`PT-01..PT-16`).
   - `continuum-core` (`ContinuumCore/{RatQ,ConstructiveReal,SinEnclosure,ContinuumBridge}.lean`, `444` Pure-`Init` declarations): `ContinuumTower`, `ObserverCategory`, `LimitRegime`, `AxiomTier` firewall, multi-step Kemeny–Snell Markov lumpability `two_block_markov_lumpability_exact`, `d4_fourth_moment_isotropic`, and `kahler_lagrange_plucker_sos_2d`.
2. **`SiliSphere` (hyperspherical architecture lineage):**
   - Unit hypersphere $\mathbb{S}^{d-1}$ manifold projection `safe_unit_norm(x) = x / sqrt(||x||^2 + eps^2)` (`modeling_silisphere_v2.py:241`).
   - Rational `Cayley-SU(2)` quaternion map `cayley_su2(w) = ((1 - ||w||^2)/(1 + ||w||^2), 2w/(1 + ||w||^2))` (`modeling_silisphere_v2.py:290`) and skew-symmetric low-rank **`CayleyWoodburyR4`** orthogonal transport `U=[B,-A], V=[A,B], y = x + alpha * U (I - 0.5*alpha*V^T U)^{-1} V^T x` (`modeling_silisphere_v2.py:620`), preserving $\|y\|_2 = \|x\|_2$ identically on $\mathbb{S}^{d-1}$.
   - Isotropic Hadamard mixing (`FWHT`, `H_2 x (H_256 x bent4)`, `Sloane Had.16.3`) eliminating axis-aligned outlier spikes and input symbol aliases (isotropic Hadamard rotation lineage).
   - Non-collapse representation isotropy telemetry (`r_eff`, `v_cos` non-collapse isotropy and log-det metrics).
3. **Cross-Track Formal Interfaces (`studies/pc-wsc-v1`, `studies/platonic-wsp-interp`):**
   - `PCWSCCompositionCert.lean` (`275` literal `[]` theorems): `pcwsc_layer_cert_valid`, `pcwsc_multi_layer_sum_bound`, benign-nullspace projection drift bounds across $L$ layers.
   - `PlatonicGaugeBridge.lean` (`literal []` theorems): `IsScaledOrth`, `had163_is_scaled_orth`, `had163_preserves_dot`, `had163_spike_concentration_drop_16x`, `dualGramQuad_scaled_orth_invariance`, `gramQuadForm_core_annihilates_nuis`.

---

## 2. Cross-Domain Operator Interposition & 7-Pillar Braiding

Executed `portal_ingest_interpose.py --title "PI-Insight Continuum-SiliSphere Extranumeric POC" --json` (`pillars_hit = 3/7` automated keyword hits + full 7-pillar operator audit):

| Pillar | Automated Hit | Exact-Operator Transfer or Obstruction Audit |
|---|---|---|
| 1. Architecture & Silicon (`HoloSphere`/`SiliSphere`) | **HIT (score 4)** | **EXACT OPERATOR:** `safe_unit_norm`, `CayleyWoodburyR4`, `cayley_su2`, `FWHT`/`Had163` isotropic mixing transfer directly as norm-preserving gauge-equivariant hyperspherical transport. |
| 2. Biological & Connectome (Signed Topology) | **HIT (score 2)** | **EXACT OPERATOR (Signed Topology Only):** Signed-cycle frustration parity ($\check{H}^1$, signed Laplacian $L_S = D_U - S$) transfers cleanly to Task E3; **`NO_FORCED_BRIDGE`** to biological spike kinetics (`spikes` keyword hit is accidental overlap with activation outlier spikes). |
| 3. Optimization & Quantization (`SiliQuant`/`PC-WSC`) | **HIT (score 2)** | **EXACT OPERATOR:** `Had163` `16x` outlier dispersion + `PC-WSC` benign-nullspace orthogonal projection (`dualGramQuad_scaled_orth_invariance`) compose with continuum gauge-invariant layers across $L$ layers without breaking invariance. |
| 4. Pure Math & Formal Proofs (`ground0`/`math0`) | Explicit Audit | **EXACT OPERATOR:** Standalone Pure-`Init` Lean `4.36.0` library (`ContinuumExtranumeric.lean`, `>= 100` literal `[]` theorems, `0` Mathlib) staged directly for `Foundation-0/ground0`. |
| 5. Historical Heritage (Classical Exact-Operator Precedents) | Explicit Audit | **STRUCTURAL PRECEDENT (`N0`):** `Al-Kashi` fixed-radix precision wall (fixed-radix boundary), `Al-Tusi` $S^2$/$SO(2)$ exact cancellation (exact cancellation), and `Panini C1P` zero-defect partition (`delta_emg = 0`) anchor the discrete-aliasing obstruction taxonomy. |
| 6. Physical & Manufacturing (`OptiFab`) | Explicit Audit | **`NO_FORCED_BRIDGE`** to `OptiFab` CAD/hardware; dimensionless Buckingham $\Pi$-group scale invariance informs Task E2 abstractly only. |
| 7. Verification & Swarm (`Aletheia`) | Explicit Audit | **EXACT OPERATOR:** Closed-world exact-$\mathbb{Q}$ AST verification, `3x -I` bit-exact determinism, `leanchecker --fresh`, and `R5` matched-null / constant-collapse falsification controls. |

**Explicit Cross-Study Braiding:**
- **`EXP-SGQ4-V1` (Qwen4 Pure-`Init` Prover):** Supplies Pure-`Init` literal-`[]` constructive theorem patterns (`ContinuumExtranumeric.lean`) compatible with `Foundation-0/ground0` zero-axiom verification harnesses, while diagnosing discrete-tokenization aliasing limits of autoregressive discrete provers on extranumeric structures.
- **`EXP-MATH2STAT-WSP-V1` (Math-to-Stat WSP):** Contrasts discrete-basis weight-space shifts against gauge-invariant spherical quotients; orthogonal `Cayley`/`Had` conjugation preserves Dual-Gram / benign-nullspace energy identically.
- **`EXP-PLATONIC-WSP-INTERP-V1` (`PlatonicGaugeBridge`):** Shares exact scaled-orthogonal conjugation (`IsScaledOrth`, `Had163` `16x` outlier dispersion, `dualGramQuad_scaled_orth_invariance`), extending cross-model orthogonal gauge equivalence to multi-gauge extranumeric quotients (radix, symbol, scale, rotation, monotone warp, vertex permutation).

---

## 3. Formal Pure-`Init` Lean `4.36.0` Theory (`lean/ContinuumExtranumeric.lean`)

Target: standalone Pure-`Init` Lean `4.36.0` package (`0` Mathlib, `lake-manifest.json` `"packages": []`, whitelisted `lakefile.toml`, `0` `sorry`, `0` `axiom`, `0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `funext` — **literal `[]` axioms on EVERY public theorem** via `VerifyAxioms.lean` + `leanchecker --fresh RC=0`).

Minimum **`>= 100`** substantive literal `[]` theorems across 4 pillars:
1. **Gauge-Group Action & Extranumeric Invariant Quotient (`G_gauge`):** Exact algebraic `GaugeAction` laws, quotient map `IsGaugeQuotient`, **Quotient Universality** (a predictor is $\mathcal{G}$-invariant iff it factors uniquely through the invariant quotient), invariance composition, orbit equivalence reflexivity/symmetry/transitivity.
2. **Discrete-Tokenization / Fixed-Grid Aliasing Obstruction:** Constructive theorems proving that any fixed-radix digit-slicing encoder failing to commute with radix change (`base 10` vs `base 2`/`base 3`/`base 7`) OR any fixed-threshold quantization encoder under positive integer scale / strictly-monotone gauge MUST either incur strictly nonzero orbit drift OR collapse distinct extranumeric invariants — with explicit concrete counterexample witnesses proved by kernel arithmetic.
3. **Spherical / Relational Gauge-Equivariant Operator Preservation (`SiliSphere` Core):** Exact-$\mathbb{Z}$ / cleared-denominator rational formulation of:
   - Rational stereographic `Cayley-SU(2)` & `2D` rational Cayley orthogonal map (exact squared-norm preservation `(a^2 - b^2)^2 + (2ab)^2 = (a^2 + b^2)^2`, `Cayley` 4D quaternion norm conservation, skew-symmetric bilinear annihilation `x^T K x = 0`),
   - Exact `Had4` and `Sloane Had.16.3` scaled-orthogonal matrices (`H^T H = d I`), exact Parseval / inner-product / cosine-ratio preservation, and `16x` single-coordinate spike dispersion,
   - Pairwise coincidence relational lift (radix- & symbol-bijection invariant), cleared-denominator projective cross-ratio invariance under scaling & translation & inversion, strict order-type invariance under strictly-increasing warps, and signed-cycle frustration parity invariance under vertex switching/relabeling — proving BOTH **exact zero orbit-drift** AND **explicit non-collapse separation witnesses**!
4. **Exact Compatibility with `PC-WSC` & `PlatonicGaugeBridge`:** Multi-layer (`L`-layer inductive) preservation of gauge invariance, benign-nullspace orthogonality (`x_benign^T delta_w = 0`), scaled-orthogonal conjugation of Dual-Gram quadratic forms, and cumulative drift-bound additivity across $L$ composed continuum-SiliSphere layers.

---

## 4. Ground-Up `Continuum-SiliSphere` Empirical POC (`studies/continuum-silisphere-v1/`)

### 4.1 Four Exact-Oracle Extranumeric Tasks (Strict Held-Out Gauge Shifts)
- **Task E1 (`radix_symbol_algebraic_law`, `K=4` classes):** Classify exact order-4 finite magma algebraic invariant classes (`0`: Commutative+Associative, `1`: Commutative+Non-Associative, `2`: Non-Commutative+Associative, `3`: Non-Commutative+Non-Associative) from 16 `(a, b, a*b)` triples.
  - **Train Gauge:** Symbol codes in `[10, 99]`, rendered in **radices `{2, 10}`** (8-char zero-padded strings).
  - **Held-Out OOD Gauge:** Strictly unseen symbol codes in `[100, 249]`, rendered in **strictly unseen radices `{3, 7, 13}`** + independent symbol bijections.
- **Task E2 (`scale_rot_crossratio_law`, `K=4` classes):** Classify exact 6-point 4D dimensionless geometric/conservation invariant classes (`0`: Harmonic Constant-Radius Rotor Shell, `1`: Exact Geometric Scale Cascade $\Pi$-group, `2`: Split Two-Shell Antipodal Bipartite, `3`: Rank-2 Planar Alternating Cross-Ratio).
  - **Train Gauge:** Positive scale $s \in [0.5, 2.0]$, canonical frame $Q = I_4$ (tiny jitter), exponent $\gamma = 1.0$.
  - **Held-Out OOD Gauge:** Strictly unseen scales $s \in [10^{-3}, 10^3]$ (`6` orders of magnitude!), Haar-random $Q \in O(4)$, AND nonlinear strictly-monotone radial power warps $p_i \mapsto s \|p_i\|^\gamma \hat{p}_i$ with $\gamma \in [0.5, 2.0]$.
- **Task E3 (`topological_signed_cycle_order`, `K=4` classes):** Classify exact 6-node signed topological/order-type invariant classes (`0`: Spanning Tree $\beta_1=0$, `1`: Unicyclic Balanced / Even Negative $\beta_1=1, \check{H}^1=0$, `2`: Unicyclic Frustrated / Odd Negative $\beta_1=1, \check{H}^1=1$, `3`: Bicyclic High-Betti $\beta_1 \ge 2$).
  - **Train Gauge:** Canonical vertex order `0..5`, edge magnitudes in `[0.5, 2.0]`, linear node coordinates.
  - **Held-Out OOD Gauge:** Full uniform random vertex relabeling $\pi \in S_6$, arbitrary strictly-monotone odd-symmetric edge magnitude distortion $w_{uv} \mapsto \operatorname{sign}(w_{uv}) \cdot c_{uv} |w_{uv}|^p$ ($c_{uv} \in [0.05, 50.0], p \in [0.5, 2.0]$), and nonlinear strictly-monotone node coordinate warp $\psi(z) = a \operatorname{asinh}(b z) + c + d z^3$.
- **Task E4 (`r5_matched_null_and_collapse`):**
  - `E4a`: Matched gauge-destroying / label-shuffled null controls on exact OOD test inputs (all models MUST fall near 4-class chance `0.25`, threshold `<= 0.35`).
  - `E4b`: Representation isotropy (`r_eff`, `mean_abs_cos`, `logdet_iso`) on `T1`/`T2` hidden states + adversarial constant-vector collapse negative control (detector MUST flag `collapse_detected == True` with `r_eff <= 1.01`).

### 4.2 Matched-Parameter / Matched-Compute Models (`3` Deterministic Seeds: `101, 202, 303`)
All 4 models share `d_model = 64`, `n_layers = 2`, `n_heads = 4`, matched parameter budget `[64_000, 300_000]` with `max_params / min_params <= 1.25`, identical data split (`N_train = 640`, `N_val_id = 160`, `N_test_ood = 320` per task), identical AdamW optimizer, epochs, batch size, and CPU deterministic seeding:
- **`B0` (Discrete-Token Transformer):** Discrete character/digit tokenizer + learned embeddings + 2 Pre-LN Transformer blocks.
- **`B1` (Euclidean Continuous Transformer):** Continuous linear projection of raw numeric inputs + 2 standard Euclidean Pre-LN Transformer blocks.
- **`T1` (`SiliSphere-Core`):** Continuous projection onto $\mathbb{S}^{d-1}$ (`safe_unit_norm`) + `FWHT`/`Had_64` isotropic mixing + 2 spherical `CayleyWoodburyR4` (`rank=4`) + spherical cosine-attention + spherical residual blocks.
- **`T2` (`Continuum-SiliSphere`):** Identical `SiliSphere-Core` backbone preceded by the generic task-agnostic **`Foundation-0/continuum` relational/spectral gauge-quotient lift** (E1: universal pairwise string-coincidence matrix; E2: pairwise directional cosine Gram + normalized log-radius profile + Gram singular spectrum; E3: signed/unsigned Laplacian spectra + sorted degree/ordinal-rank statistics) + **in-domain-only** gauge-orbit consistency & anti-collapse isotropy regularizer (ZERO OOD gauge leakage!).
- **`B2` (Optional 2026 Frontier Discrete LLM Contrast — `google/gemma-4-E2B-it`):** Conditionally enabled **ONLY** if host available RAM has `>= 12 GiB` available RAM. Current host check (`free -h` at preregistration time) reports `4.0 GiB` available RAM (`26 GiB / 31 GiB` used by concurrent swarm workloads); therefore `B2` is preregistered as **`DEFERRED_STAGE2`** unless `>= 12 GiB` free RAM becomes available safely before evaluation. **ZERO legacy `Qwen2.5` or `SmolLM2` substitution permitted under any circumstance.**

---

## 5. Pre-Committed Quantitative Kill Gates & Verdict Policy (Pre-Committed Thresholds)

| Gate ID | Scope | Pre-Committed Pass Criterion |
|---|---|---|
| **`KG-CS-1`** | `in_script` + `live_lean` | Pure-`Init` Lean `4.36.0` `ContinuumExtranumeric.lean`: `>= 100` public theorems, `lake build` `RC=0` (`0` warnings, `0` external packages), `leanchecker --fresh` `RC=0`, `100%` literal `[]` axiom profile via `VerifyAxioms.lean`. |
| **`KG-CS-2`** | `in_script` | Mean OOD accuracy (across `E1, E2, E3`, 3 seeds): `T2 - B0 >= +0.15`, `T2 - B1 >= +0.15`, per-task `T2` OOD accuracy `>= 0.80` on all 3 tasks, and matched params `max/min <= 1.25` in `[64_000, 300_000]`. |
| **`KG-CS-3`** | `in_script` | Held-out gauge-orbit probability drift $\Delta_{\mathrm{orbit}}$ (mean over `E1, E2, E3`, 3 seeds): `T2 <= 0.50 * B0`, `T2 <= 0.50 * B1`, AND `T2 <= 0.02`. |
| **`KG-CS-4`** | `in_script` | R5 matched-null & non-collapse: `E4a` null accuracy `<= 0.35` on all 3 tasks for `T2`; `E4b` isotropy `r_eff >= 4.0` & `mean_abs_cos <= 0.85` on all 3 tasks; adversarial constant-collapse control caught (`collapse_detected == True`, `r_eff <= 1.01`); `T1/T2` unit-sphere norm drift `<= 1e-4` & `CayleyWoodburyR4` drift `<= 1e-5`. |
| **`KG-CS-5`** | `in_script` + `external_cli` | Exact-$\mathbb{Q}$ oracle (`extranumeric_oracle.py`, `0` floats AST, `0` bare asserts) `3x -I` bit-exact PASS + `payload_sha256`; `>= 10` R5 negative-control unittests passing `3x -I`; `SHA256SUMS` 100% PASS; `0` `.lake/`/`__pycache__`/binaries/weights/home-path leaks; `aletheia audit-check` PASS. |

- **Verdict Rule:** `CONFIRMED` iff all 5 kill gates (`KG-CS-1..5`) pass; `PARTIAL` iff `KG-CS-1` and `KG-CS-5` pass but one or more empirical gates (`KG-CS-2..4`) partially fail; `FALSIFIED` iff the core extranumeric advantage (`KG-CS-2` or `KG-CS-3`) fails outright. Zero post-hoc threshold modifications permitted.
