# Immutable Preregistration: `EXP-CONTSPH-V2` (`Caelis-v1`) — 3-Body Cayley Triangle Relational Hyperspherical Architecture

- **Experiment ID:** `EXP-CONTSPH-V2` (`Caelis-v1`, Stage-2 successor to `EXP-CONTSPH-V1` `Continuum-SiliSphere`)
- **Timestamp (UTC):** `2026-12-06T16:13:16Z`
- **Architecture Name:** `Caelis` (Cayley + SiliSphere + Caelum; target public Hugging Face release `ahrazzle/caelis-v1`, confirmed zero namespace collision)
- **Prior Stage-1 Anchor (`EXP-CONTSPH-V1`):** `PREREGISTRATION.md` `sha256:e0d9b2573104edc5f87886ef16501979a097f1b03b05d4b7cdb38a5d094963b7` (`STAGE1_VERDICT=PARTIAL`: `T2` achieved `1.000` OOD on `E2`/`E3`, `-99.66%` orbit drift, but hit a `0.6104` 2-layer pairwise attention associativity ceiling on `E1` while maintaining near-zero `0.0036` orbit drift).
- **Phase A Budget:** `$0.00` cloud spend (lightweight CPU smoke tests `< 500 MiB` RAM + Pure-`Init` Lean `4.36.0` proofs serialized via `poolboy` guard).
- **Phase B Modal Budget (Gated on `[GO-MODAL]` + Blinded H4 `CLEAR_FOR_LIVE_SPEND (0|0)`):** Modal profile `--profile ahraz-arifuddin` ONLY (fail-closed refusal of `mlabs` or any other profile), single GPU (`L4`, `A10G`, or `H200`), hard spend ceiling `<= $2.50` USD (projected `$0.30-$0.80`), real NVML telemetry (`<= 0.1s` sampling interval, calibration disclaimer preserved).
- **Zero Legacy Models:** Frontier baseline contrast uses `google/gemma-4-E2B-it` (`B2`) ONLY (zero `Qwen2.5`, zero `SmolLM2`, zero Claude models under strict H4).

---

## 1. Scientific Hypothesis & Architectural Upgrade

Stage 1 (`EXP-CONTSPH-V1`) demonstrated that pairing a coordinate-/radix-/unit-free relational lift with hyperspherical `SiliSphere` transport eliminates `99.66%` of gauge-orbit drift (`0.0012` vs `0.3523` discrete Transformer `B0`), achieving `1.000` OOD accuracy on `E2` (scale/rotation/radial-warp geometric laws) and `E3` (signed-cycle/order-type topology). Its lone failure (`E1` OOD `0.6104 < 0.80` despite `0.0036` orbit drift) isolated a genuine 1-WL / pairwise-attention expressivity obstruction: verifying algebraic associativity $(a * b) * c = a * (b * c)$ over unseen radices and symbol bijections requires composing **3-body relational triangles** across pairs of operation triples.

`Caelis-v1` upgrades the `SiliSphere` block with a task-agnostic, exact $SO(d)$-invariant **3-Body Cayley Triangle Relational Lift**:
1. **Pairwise Spherical Gram Invariants:** $g_{ij} = \langle u_i, u_j \rangle \in [-1, 1]$ on $\mathbb{S}^{d-1}$.
2. **3-Body Cayley-Menger Triangle Gram Determinants & Cyclic Triple Products:**
   $$p_{ijk} = g_{ij} g_{jk} g_{ki}, \qquad \det G_{ijk} = 1 + 2 g_{ij} g_{jk} g_{ki} - g_{ij}^2 - g_{jk}^2 - g_{ki}^2 \ge 0$$
   which vanish identically iff $(u_i, u_j, u_k)$ are coplanar/linearly dependent and remain strictly invariant under all $Q \in O(d)$ and positive rescalings $r_i > 0$.
3. **Invariant Cayley-Orthogonal Triangle Composition (2-WL Multiplicative Edge Update):**
   Each pair state $e_{ij} \in \mathbb{S}^{d_e - 1}$ aggregates directed triangle compositions over all intermediate vertices $k \in \{1, \dots, L\}$, modulated by the exact 3-body spherical Cayley-Menger observables $(g_{ij}, g_{ik}, g_{kj}, p_{ijk}, \det G_{ijk})$, followed by skew-symmetric `CayleyWoodburyR4` orthogonal transport and `Had` isotropic mixing on $\mathbb{S}^{d-1}$.

---

## 2. Falsifiable Pre-Committed Kill Gates (`K1`..`K4`)

| Gate | Requirement | Pass Criterion | Failure Condition |
|---|---|---|---|
| **`K1`** | **Associativity Breakthrough on `E1`** | 3-body Cayley triangle relational lift raises `E1` OOD accuracy from Stage-1 `0.6104` to **`>= 0.92`** (target `>= 0.95`) while keeping `E2` **`>= 0.99`**, `E3` **`>= 0.99`**, and overall mean OOD **`>= 0.95`** (held-out unseen radices `{3,7,13}`, disjoint symbol bijections, unseen scales/rotations/warps, zero OOD leakage). | Any held-out OOD metric below threshold (`E1 < 0.92`, `E2 < 0.99`, `E3 < 0.99`, or mean `< 0.95`) or any `E4a` null-control leakage (`> 0.35`). |
| **`K2`** | **Exact $SO(d)$ Gauge Invariance & Pure-`Init` Lean `4.36.0` Proofs** | Empirical max orbit drift across random orthogonal rotations $Q \in SO(d)$ and positive rescalings **`<= 1e-5`** (FP32) AND exact algebraic residual **`0`** proved in Pure-`Init` Lean `4.36.0` (`CaelisCayleyTriangle.lean`: $SO(d)$ invariance of $g_{ij}, p_{ijk}, \det G_{ijk}$; Gram PSD non-negativity $\det G_{ijk} \ge 0$ via Cauchy-Schwarz Schur identity; Cayley-Menger chord identity; 3-body associativity / triangle separation; `0` sorry, `0` axioms, `100%` literal `[]` axioms, `lake build RC=0` `0` warnings, `leanchecker --fresh RC=0`). | FP32 max drift `> 1e-5`, non-empty axiom set, any Lean warning/sorry, or `leanchecker --fresh RC != 0`. |
| **`K3`** | **Out-of-Family Baseline Contrast & Real NVML Telemetry** | On identical held-out seeds and OOD gauge-orbit shifts (Modal GPU Phase B), `Caelis-v1` beats discrete Transformer (`B0`), Euclidean Transformer (`B1`), AND 2026 frontier **`google/gemma-4-E2B-it` (`B2`, zero-shot/few-shot relational probe)** on OOD gauge-invariant relational generalization AND energy efficiency (`J/query` measured via real NVML `<= 0.1s` sampling over compute windows, with mandatory calibration disclaimer). | Fails to exceed `B0`, `B1`, or `B2` on OOD accuracy or measured `J/query`, or missing/fabricated NVML telemetry. |
| **`K4`** | **Live Workflow Utility & Reusable Package** | Live integration into `tools/caelis_interpose.py` (Law-5 domain-stripped operator similarity/matching over `epistemic_rag.sqlite` / `OPERATOR_CARD_V1`) AND reusable Hugging-Face-compatible `caelis` Python package (`AutoConfig`/`AutoModel` + `safetensors` + `from_pretrained`), passing deterministic unit, $SO(d)$ invariance, and ablation tests vs Euclidean cosine baseline on real cross-domain pairs (Harrison MTE <-> PC-WSC curvature, Omni-Roller <-> PC-WSC nullspace, Brocot <-> SiliQuant scales). | Failing deterministic/invariance tests, cosine baseline parity failure under orthogonal basis rotation / triad composition, or weight files left in git (`WEIGHTS > 0`). |

---

## 3. Staging, Licensing, Hygiene & Release Discipline

- **License:** Original from-scratch architecture and Lean proofs under **Apache-2.0**.
- **Repository Hygiene:** `WEIGHTS=0`, `PYCACHE=0`, `0 .lake/`, `0` secrets, `0` host-path literals, `0` internal IDs in public Hugging Face cards/receipts.
- **Public HF Staging Root:** Outside repository workspace under `hf-releases/caelis-v1/`, published only after Modal Phase B weights + real NVML metrics + `SHA256SUMS` + `apros` prose check + blinded H4 pre-HF audit (`0|0`).
