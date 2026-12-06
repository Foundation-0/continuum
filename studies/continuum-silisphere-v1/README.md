<!-- SPDX-License-Identifier: Apache-2.0 -->
# Extranumeric `Continuum-SiliSphere` Ground-Up POC & Pure-`Init` Lean `4.36.0` Theory

Discrete tokenizers slice continuous relationships along arbitrary radix and coordinate grids, so changing the number base, rescaling a vector space, or applying a monotone warp fractures an identical underlying structure into incompatible token sequences. This study builds a small ground-up PyTorch proof-of-concept (`Continuum-SiliSphere`, `T2`) that pairs a task-agnostic gauge-quotient relational lift with unit-hypersphere (`SiliSphere`) Cayley and Walsh-Hadamard (`Had16`) operators, then tests it head-to-head against matched-parameter discrete-token (`B0`), Euclidean continuous (`B1`), and raw-coordinate `SiliSphere-Core` (`T1`) baselines under held-out gauge shifts.

Every core algebraic invariance and discrete-aliasing obstruction is certified independently in standalone Pure-`Init` Lean `4.36.0` (`lean/ContinuumExtranumeric.lean`, `203/203 []` zero-axiom theorems, zero Mathlib, `leanchecker --fresh` exit `0`) and cross-checked by a zero-float exact-$\mathbb{Q}$ Python oracle (`62` checks) plus `11/11` adversarial negative-control tests.

## Headline Results (`3` Deterministic CPU Seeds: `101, 202, 303`)

All four models share `d_model = 64`, `n_layers = 2`, `n_heads = 4` (parameter ratio `1.1606x <= 1.25x`), identical training splits, and identical epoch budgets.

| Model | Params (Min..Max) | Val ID Acc | OOD Acc Mean | OOD Min Task | Orbit Drift (TV) | Pred Flip Rate | `E4a` Max Null Acc | `E4b` Min `r_eff` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0` (Discrete Tokenizer) | `91,716..91,716` | `0.6132` | `0.3288` | `0.2313` | `0.352322` | `0.4538` | `0.2687` | `1.4462` |
| `B1` (Euclidean Continuous) | `88,676..89,252` | `0.6486` | `0.2635` | `0.2479` | `0.301861` | `0.4212` | `0.2604` | `1.2388` |
| `T1` (`SiliSphere-Core`) | `102,343..102,919` | `0.6333` | `0.2750` | `0.2542` | `0.340801` | `0.3924` | `0.2604` | `1.9386` |
| **`T2` (`Continuum-SiliSphere`)** | **`99,951..100,631`** | **`0.9569`** | **`0.8701`** | **`0.6104`** | **`0.001199`** | **`0.0014`** | **`0.2771`** | **`4.6529`** |

- **OOD Generalization (`+54.13 pp` vs. `B0`, `+60.66 pp` vs. `B1`):** `T2` reaches **`1.000`** OOD accuracy with **`0.0000`** gauge-orbit drift on both `E2` (scale `[1e-3, 1e3]`, `O(4)` rotation, radial warp) and `E3` (signed-cycle frustration / Betti topology under `S_6` relabelling and monotone warp), where `B0`/`B1`/`T1` collapse to `0.231–0.504`.
- **Gauge-Orbit Stability (`-99.66%` Drift Reduction):** Mean held-out gauge-orbit total-variation drift drops from `0.352322` (`B0`) and `0.301861` (`B1`) to **`0.001199`** (`T2`, `0.34%` of `B0`), with prediction flip rate `0.0014` (`0.14%` vs. `45.38%` on `B0`).
- **Ablation (`T1` vs. `T2`):** `T1` isolates hypersphere/Cayley/`Had16` geometry on raw coordinates (sphere norm drift `<= 1.79e-7`, Cayley drift `<= 1.19e-7`, higher `r_eff` than `B1`), whereas adding the continuum gauge-quotient lift in `T2` is what drives both OOD generalization and orbit invariance.

## Honest Scope & the `E1` Expressivity Wall (`PARTIAL` Verdict)

The preregistered overall verdict is **`PARTIAL`** (`4/5` kill gates pass; `KG-CS-2` fails its `>= 0.80` per-task OOD floor on `E1`):

- On `E1` (unseen radices `{3, 7, 13}` and symbol bijections), `T2` still beats every baseline by a wide margin (`0.6104` vs. `B0` `0.251`, `B1` `0.291`, `T1` `0.310`) while keeping gauge-orbit drift near zero (`0.0036`, flip rate `0.42%`).
- Because orbit drift is near zero, the remaining `E1` gap is **not** radix or symbol gauge leakage — it is a genuine **2-layer pairwise relational-attention expressivity limit on 3-way associativity** across held-out algebraic families, pointing directly toward 3-way / simplicial `SiliSphere` relational blocks in Stage 2.
- All runs are CPU-only (`$0.00` cloud spend, no GPU/energy claims). Zero-shot frontier LLM comparison (`B2`, `google/gemma-4-E2B-it`) was deferred to Stage 2 while host free RAM was below `12 GiB`.

## Pure-`Init` Lean `4.36.0` Theory (`lean/ContinuumExtranumeric.lean`, `203/203 []`)

- **Gauge Actions & Quotient Universality:** `GaugeAction`, `SameOrbit`, `IsGaugeQuotient`, `quotient_universality_constructive`, Reynolds involution invariance, sign-gauge and switching actions.
- **Discrete-Token & Fixed-Grid Obstructions:** Radix-slicing aliasing dichotomies across bases `{3, 7, 13}`, zero-drift radix collapse, fixed-grid scale/ratio/monotone-warp obstructions, and finite token-bucket aliasing.
- **Spherical & Relational Operators:** Exact rational `Cayley-2D`, `Cayley-SU(2)`, arbitrary-dimension cleared-denominator implicit-midpoint and rank-1 Woodbury Cayley norm-squared conservation, `Had4`/`Had16` scaled orthogonality (`16x` 1-sparse spike dispersion), and injective coincidence, affine cross-ratio, monotone order, and signed-cycle lifts.
- **Multi-Layer `PC-WSC` Compatibility:** Preservation of benign nullspaces and dual-Gram quadratics under `Had16` and scaled-orthogonal transforms, plus depth-$L$ drift sums and sphere norm preservation.

## Verification

```bash
cd studies/continuum-silisphere-v1
# Exact-Q oracle & 11-test negative-control suite (3-mode isolated parity)
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags extranumeric_oracle.py > /dev/null
  PYTHONDONTWRITEBYTECODE=1 python3 $flags test_continuum_silisphere_r5.py -v
done

# Live Lean 4.36.0 + leanchecker --fresh + parity check against disk artifacts
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_continuum_silisphere.py --check
sha256sum -c SHA256SUMS
```
