# Prior Art & Gap Audit: Ampere `sm_86` Static SASS Auditor & Persistent Work-Queue Verifier (`Law 4: N1`)

- **Package:** `sm86-workqueue-verifier` (`S262WorkQueue`)
- **Primary Upstream Anchors:** `github.com/tobi/dgx-station-autoresearch` (`main @ c0de06e6`, `Apache-2.0` in `Cargo.toml:21`, no root `LICENSE`) and `github.com/mattzcarey/everystate` (`MIT`)
- **Local Sibling Ecosystem:** `SiliKernels` (`Moissanite-Labs/silikernels`), `Silqing`, `Weft`, and `HoloEmit` (`Moissanite-Labs/holoemit`) on NVIDIA Ampere `sm_86`
- **Novelty Ledger (`Law 4`):** **`N1`** (engineering adaptation, regex blind-spot remediation, and pure-`Init` Lean `4.36.0` formalization of published GPU persistence & TLA+-style mutation-testing patterns; zero `N2` claim)

---

## 1. Verified Upstream Prior Art

### 1.1 `tobi/dgx-station-autoresearch` (`main @ c0de06e6`)

1. **Ampere-Portable GPU Persistence Primitives:**
   - **Lock-Free GPU-Scope Last-Arriver Reduction:** Uses PTX 7.0+ `atom.global.acq_rel.gpu.add.u32` (fully supported on Ampere `sm_86` PTX 7.5+) paired with release-scope global stores (`st.global.release.gpu` / `st.global.cg`) so persistent CTAs can claim work tickets and coordinate epoch-drain reductions without host-side kernel relaunches.
   - **Streaming Cache Hints:** Uses `ld.global.nc.L1::no_allocate.L2::256B` and `st.global.cg` to prevent streaming weight/activation fetches from thrashing the L1 cache while requesting 256-byte L2 sector prefetching.
   - **Pointer-Table Expert Hot-Swap & Governance:** Replaced Copy-Engine HOL stalls (`+0.50–0.70 ms/step`, `#48`) with compute-kernel pointer swaps. Crucially, single-scalar gating (`decode_tps_c1`) wrongly discarded best TTFT (`1,837 ms`) and concurrency (`C=16 599.6 agg`) runs `#54/#55` — motivating an explicit multi-metric Pareto gate + measured-negatives ledger.

2. **Verified `sm103_static_audit.ts` Blind Spots (`sm103-kernels-and-audit.md`):**
   - Already proved high value by catching `ffn_router_hc_megakernel_16` spilling `Stack 8 B, Spill S/L 8/8` despite a zero-spill source banner.
   - However, upstream `sm103_static_audit.ts` exhibited **three structural blind spots** that must be fixed prior to Ampere `sm_86` deployment:
     1. **Strong GPU Atomics/Stores & MMA Misses:** `MMA` regex missed `mma.sync.aligned.m16n8k16` (and Ampere `HMMA`/`IMMA`/`DMMA`/`BMMA` forms), and naive global-op classification failed to isolate GPU-scope strong persistence ops (`STG.E.STRONG.GPU`, `ATOMG.E.ADD.STRONG.GPU`, `ATOMG.E.CAS.STRONG.GPU`).
     2. **Matrix/Async Load Conflation & Spill/Register-Bank Coverage:** `LDGSTS`/`TMA` regex missed `ldmatrix` (`LDSM.*` on `sm_86`), and static checks must pair `ptxas` stack/spill accounting (`LDL`/`STL`) with Ampere 4-bank GPR read-port conflict auditing and zero-spill banner contradiction detection.
     3. **Barrier/Fence Conflation, Predication/Dual-Issue, & Streaming Cache Hints:** `BAR` regex conflated CTA barriers (`BAR.SYNC`) with memory fences (`MEMBAR`/`FENCE`) and `SYNCS`/`ERRBAR`/`DEPBAR`; did not unpack dual-issue bundles `{ INST1 ; INST2 ; }` or distinguish dangerous live predicated CTA barriers (`@P0 BAR.SYNC`) from `ptxas`-generated dead-predicated padding (`@!PT LDS RZ, [RZ] ;`); and did not classify Ampere `L1::no_allocate.L2::256B` SASS lowerings.

### 1.2 `mattzcarey/everystate` (`MIT`)

- Established a disciplined finite-state concurrency methodology: **`16` TLA+ modules, `23` safety+liveness specifications (`16` safety + `7` liveness), and `27` broken/deadlock mutations** (`scripts/verify_specs.sh`) verified alongside executable conformance tests.
- **Key Methodological Takeaway:** Proving safety invariants alone can pass vacuously if transition guards are overly restrictive or invariants are tautological; pairing every protocol proof with **explicit broken/deadlock protocol mutations** that MUST fail safety or liveness guarantees non-vacuity.

---

## 2. Empirically Verified Ampere `sm_86` Lowering Table (`ptxas` V13.4.92)

To avoid guessing NVIDIA `sm_86` SASS mnemonics, we ran offline CPU-only `ptxas -arch=sm_86 -v` + `cuobjdump --dump-sass` (CUDA `13.4, V13.4.92`) in an ephemeral `/tmp` sandbox (zero cubin/ELF retained in this repository). Exact verified lowerings:

| PTX 7.5+ Source Primitive | Verified Ampere `sm_86` SASS (`cuobjdump --dump-sass`) | Audit Class in `sm_86_sass_audit.py` |
| :--- | :--- | :--- |
| `ld.global.nc.L1::no_allocate.L2::256B.u32` | `LDG.E.NA.LTC256B.CONSTANT R7, [R4.64] ;` | `cache_hint: l1_no_allocate_l2_256b` |
| `ld.global.L1::evict_first.L2::256B.u32` | `LDG.E.EF.LTC256B R9, [R4.64+0x4] ;` | `cache_hint: l1_evict_first_l2_256b` |
| `ld.global.L1::evict_last.u32` | `LDG.E.EL R11, [R4.64+0x8] ;` | `cache_hint: l1_evict_last` |
| `st.global.release.gpu.u32` (and `ptxas`-lowered `st.global.cg.u32`) | `STG.E.STRONG.GPU [R2.64], R7 ;` (+ `MEMBAR.ALL.GPU` + `ERRBAR`) | `strong_gpu_store` (SASS ordering scope; explicit `.cg`/`.CG` cache hint tracked orthogonally as `l1_bypass_cg_store`) |
| `st.global.release.sys.u32` (and `ptxas`-lowered `st.global.wt.u32`) | `STG.E.STRONG.SYS [R2.64+0x4], R9 ;` | `strong_gpu_store` (SASS ordering scope; explicit `.wt`/`.WT` cache hint tracked orthogonally as `write_through_wt_store`) |
| `ld.global.acquire.gpu.u32` | `LDG.E.STRONG.GPU R7, [R6.64+0x8] ;` + `CCTL.IVALL ;` | `strong_gpu_load` + `cache_invalidation` |
| `atom.global.acq_rel.gpu.add.u32` | `@P0 ATOMG.E.ADD.STRONG.GPU PT, R15, [R6.64], R15 ;` (warp-aggregated) | `strong_gpu_atomic` (`op=ADD`, live pred `@P0`) |
| `atom.global.acq_rel.gpu.cas.b32` | `ATOMG.E.CAS.STRONG.GPU PT, R9, [R6+0x4], R8, R9 ;` | `strong_gpu_atomic` (`op=CAS`) |
| `bar.sync 0` | `BAR.SYNC.DEFER_BLOCKING 0x0 ;` + `4x @!PT LDS RZ, [RZ] ;` | `cta_barrier` + `dead_predicated_ops` (`@!PT`) |
| `fence.acq_rel.gpu` / `fence.sc.cta` / `membar.gl` | `MEMBAR.ALL.GPU ;` / `MEMBAR.SC.CTA ;` / `MEMBAR.SC.GPU ;` + `ERRBAR ;` | `memory_fence` (strictly != `cta_barrier`) + `dep_or_err_barrier` |
| `cp.async.ca/cg.shared.global` | `LDGSTS.E.128` / `LDGSTS.E.BYPASS.128` + `LDGDEPBAR` + `DEPBAR.LE` | `ldgsts_async` + `dep_or_err_barrier` |
| `ldmatrix.sync.aligned.m8n8.x4.shared.b16` | `LDSM.16.M88.4 R16, [RZ] ;` | `matrix_load_ldsm` (strictly != `ldgsts_async`/`tma_bulk`) |
| `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32` | `HMMA.16816.F32 R16, R16, R16, R4 ;` | `tensor_mma` |
| Local spill load / store | `LDL*` / `STL*` (+ `ptxas` `stack frame` / `spill stores` / `spill loads`) | `local_spill_load` / `local_spill_store` (`0` budget) |

---

## 3. Gap Closure in `sm86-workqueue-verifier`

| Gap Identified in Prior Art | `sm86-workqueue-verifier` Closure |
| :--- | :--- |
| `sm103_static_audit.ts` 3 regex blind spots (`MMA`, `ldmatrix`, `BAR` vs `MEMBAR/FENCE/SYNCS`) + `sm_86` `STRONG.GPU` / `LDL`/`STL` / `NA.LTC256B` / dual-issue / predication | Zero-dependency Python auditor `sm_86_sass_audit.py` with structured instruction lexer, dual-issue `{ ... }` unpacker, `@!PT` dead-pred filter, live `@P0 BAR.SYNC` hazard detector, 4-bank GPR conflict check, `ptxas` banner-contradiction detector, and `>= 18` R5 mutation/negative controls. |
| Single-scalar gating discarding `#54/#55` optimal TTFT & concurrency runs | Exact-rational (`Fraction`/`int`) multi-metric Pareto frontier evaluator + mandatory measured-negatives ledger in `sm_86_sass_audit.py`. |
| Bounded TLA+ model checking only (requires Java/TLC runtime; finite parameter instances only) | **Pure-`Init` Lean `4.36.0` (`S262WorkQueue`)** combining **universal parametric induction** (ALL $T \ge 1, W \ge 1$, 1-step claim/finish enabledness & bounded existential (`EF`) epoch drain within $3T+1$ steps) + **exhaustive kernel `decide` finite-state BFS** + **6 formal broken/deadlock mutation counterexamples (all 6 reachable from `initState`)**, `<= [propext, Quot.sound]`, `0` Mathlib, `Foundation-0/ground0` ready. |
