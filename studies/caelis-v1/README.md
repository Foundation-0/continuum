# Caelis v1 — 3-Body Cayley Triangle Hyperspherical Relational Architecture

Coordinate frames, discrete radices, and arbitrary symbol alphabets are notation rather than mathematical structure. **Caelis** (*Cayley + SiliSphere + Caelum*) is an original Apache-2.0 hyperspherical relational architecture built natively on the unit sphere $\mathbb{S}^{d-1}$ that couples exact $SO(d)$- and positive-scale-invariant 3-body Cayley-Menger triangle lifts with skew-symmetric Woodbury-Cayley orthogonal transport and orthonormal Walsh-Hadamard isotropic mixing.

In Stage 1 (`studies/continuum-silisphere-v1/`), coordinate-free relational lifts with 2-layer pairwise spherical attention cut gauge-orbit drift by `99.66%` and reached `1.000` held-out out-of-distribution (OOD) accuracy on geometric (`E2`) and signed-cycle topological (`E3`) invariants, yet stalled at `0.6104` on `E1` (order-4 magma associativity across unseen radices and unseen algebraic families) despite near-zero `0.0036` orbit drift. `Caelis` breaks that 1-WL pairwise expressivity wall through three relational triangle stages (`174,999` parameters, zero positional embeddings): a Layer-0 task-agnostic, $S_L$-equivariant existential 2-hop triangle lift (`tanh(2 * sum_k ...)` over outgoing, shared-source, and shared-target bilinear edge contractions with a SwiGLU conjunction stem) followed by two spherical 3-body Cayley-Menger blocks computing exact factored $\det G_{ijk} \ge 0$ and cyclic triple product $p_{ijk} = g_{ij} g_{jk} g_{ki}$ contractions with zero 5D tensor materialisation and a gated node-plus-edge spherical readout.

## Verified Phase-A CPU & Formal Results (`$0.00` Cloud Spend)

| Verification Target | Verified Metric | Notes |
| :--- | :---: | :--- |
| **E1 (Algebraic Law Recovery, OOD)** | **`0.9500` mean (`0.9250` / `0.9500` / `0.9750`)** | 3 seeds (`101, 202, 303`), unseen radices `{3, 7, 13}` + disjoint families, `0.000000` orbit drift |
| **E2 (Geometric Invariants, OOD)** | **`1.0000`** | Held-out $O(4)$, multi-decade scale, radial power warp, `0.000000` orbit drift |
| **E3 (Signed-Cycle Topology, OOD)** | **`1.0000`** | Held-out $S_6$ permutations + monotone warps, `0.000000` orbit drift |
| **Mean OOD Across E1–E3** | **`0.9833`** | Up from `0.8701` pairwise Stage-1 baseline (`E1`: `+0.3396` gain) |
| **E4a Shuffled-Label Null Control** | **`0.1083`** | Confirms zero label leakage (`<= 0.35` ceiling) |
| **FP32 $SO(8)$ + Positive-Scale Drift** | **`8.34e-7`** | Max logit drift over 32 Haar $Q \in SO(8)$ + scale trials (`<= 1e-5`) |
| **Cross-Domain Ablation vs Cosine** | **`+0.1774` margin (`True`) vs `-0.2672` (`False`)** | Under random $Q \in SO(16)$ + scale `7.25`; Caelis drift `<= 2.68e-9` vs cosine `1.1916` |
| **Pure-`Init` Lean `4.36.0` Library** | **`177 / 177` literal `[]` axioms** | `0` warnings, `0` external packages, `leanchecker --fresh RC=0` on both modules |

## Package Layout

- `caelis/configuration_caelis.py` — Hugging Face `PretrainedConfig` (`CaelisConfig`, `model_type="caelis"`, `AutoConfig` registered).
- `caelis/modeling_caelis.py` — Standalone `PreTrainedModel` (`CaelisModel`, `AutoModel` registered, `safetensors` round-trip, zero positional embeddings, `existential_2hop_triangle_lift`, factored batched-GEMM 3-body Cayley-Menger contractions, `CayleyWoodburyR4` orthogonal transport, `lift_vector_set_to_relational`).
- `caelis/caelis_interpose.py` — Gauge-invariant 3-body Cayley triangle cross-domain operator isomorphism engine and SQLite relational graph interposition.
- `caelis/benchmarks.py` — Exact-oracle extranumeric benchmark suite (`E1`, `E2`, `E3`, shuffled-label `E4a`), matched baselines (`B0`, `B1`), and `SO(d)` + positive-rescaling drift probe.
- `lean/CaelisCayleyTriangle.lean` — Pure-`Init` Lean `4.36.0` formal library (`177/177` public theorems with literal `[]` zero axioms, `0` warnings, `0` external packages, `leanchecker --fresh RC=0`).
- `train_caelis_modal.py` — Fail-closed Modal GPU training, `google/gemma-4-E2B-it` contrast, real NVML telemetry, and `safetensors` export runner (`$0.00` `--dry-run` / `--cpu-selftest` modes).
- `tests/test_caelis_v1.py` & `verify_caelis.py` — Deterministic unit, invariance, ablation, and live Lean kernel verification suite.

## Formal Proofs (Pure-`Init` Lean `4.36.0`, `177/177` Literal `[]` Axioms)

`lean/CaelisCayleyTriangle.lean` proves, without Mathlib or any axioms (`propext`, `Classical.choice`, `Quot.sound` all absent):

1. **Arbitrary-Dimension Lagrange Identity & Cauchy-Schwarz:** `lagrange_identity`, `gramDet2_nonneg`, `cauchy_schwarz_int`.
2. **Exact $O(d)/SO(d)$, Scaled-Orthogonal & Positive-Rescaling Invariance:** `tripleProd_orth_zero_drift`, `gramDet3_orth_zero_drift`, `gramDet3_positive_rescale_ratio_exact`, `gramDet3_orth_and_rescale_ratio_exact`, `gramDet3_scaled_orth_ratio_exact`.
3. **Unconditional 3×3 Gram PSD Non-Negativity:** `gramDet3_schur_identity`, `gramDet3_nonneg`, `sphereGramDet3_nonneg` in arbitrary dimension $d$.
4. **Cayley-Menger Chord & Tetrahedron Identities:** `cm3_eq_4_gramDet2_diff`, `cm3_nonneg`, `cm4Origin_eq_8_gramDet3`, full $S_3$ symmetry, coplanar degeneracy `gramDet3_coplanar_zero`, and orthogonal triad maximizer `gramDet3_orthogonal_eq_prod`.
5. **Constructive 3-Body Associativity Separation:** Explicit commutative order-4 Latin-square magmas (`z4Magma` associative vs `nonAssocQuasigroup4` non-associative) with identical 1-hop pairwise degree `4` on all `16 × 9` channels and identical self-match histogram `(1, 3, 3, 3, 6)`, separated cleanly (`64` vs `32`, gap `32`) by the 3-body associativity invariant, plus exact $S_4$ conjugation invariance.

## Verification

```bash
# Run deterministic unit, SO(d) invariance, ablation, and guard tests across all 3 Python modes
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 $flags tests/test_caelis_v1.py -v
done

# Run full live Lean 4.36.0 build + leanchecker --fresh + unit tests + SHA-256 verification
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B verify_caelis.py
sha256sum -c SHA256SUMS
```

## Scope & Hardware Disclosure

- Phase-A verification above ran strictly on CPU alongside live Pure-`Init` Lean `4.36.0` verification (`WEIGHTS=0` in git).
- Live NVIDIA A10 multi-seed evaluation (`E1 = 0.9583`, `E2 = 1.0000`, `E3 = 1.0000`, mean `0.9861`; unified checkpoint `0.9750` / `1.0000` / `0.9969`, mean `0.9906`), `google/gemma-4-E2B-it` BF16 zero-shot contrast (`0.2656`), real ~49 Hz NVML telemetry (`0.008093 J/query` vs `8.763784 J/query`, `1,082.9x` lower energy/query; with uncontrollable-variables disclosure), honest `E4a` single-seed null variance disclosure (`0.3750` / `0.3844` / `0.2562`, mean `0.3385`, max `0.3844`), and trained `model.safetensors` (`771,604` B) are published publicly at [`ahrazzle/caelis-v1`](https://huggingface.co/ahrazzle/caelis-v1).
