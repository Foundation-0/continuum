# Binary64 Cliff Atlas Wave 2: Adaptive Fast-Float-to-Exact Escalation & 10,600-Case Observable Audit

Running three independent floating-point linear algebra solvers and taking their majority vote feels like redundancy, yet when a symmetric matrix sits inside its IEEE-754 binary64 Wilkinson discriminant tube—where the smallest eigenvalue falls inside the backward-error envelope $O(n u \|A\|_F)$—`dsyevd`, `dsyevr`, and `dpotrf` do not fail independently; they routinely agree on the wrong sign. Paying arbitrary-precision cost on every matrix is the opposite mistake, because well-conditioned interior states dominate operational workloads. This study implements and benchmarks an **adaptive two-tier guard** in pure ISO C11 (`exact_cliff_guard.c` + `exact_tier2_core.{h,c}`) paired with an independent zero-float Python verifier (`exact_cliff_guard.py`): Tier 1 executes a fast binary64 Rump shifted-Cholesky check (with a certified Rayleigh negative witness) in roughly 1.5 microseconds per $29 \times 29$ matrix, and escalates to a zero-float, zero-heap exact rational certifier (Tier 2) **only** when the input cannot be proven clear of the singularity manifold $\Sigma$.

Across **10,600 deterministic exact IEEE-754 binary64 cases** (`154,374` matrix, network, and trajectory entries verified with zero rounding between the exact rational specification and `float64`), the adaptive guard achieves **0 / 10,600 silent sign flips** (`0.000%`), **0 / 2,000 unnecessary escalations** on matched interior and DC M-matrix controls, and **+2.177% median amortized latency overhead** over raw unguarded C11 Cholesky on a 1,000-state $29 \times 29$ operational power-grid stream (22.29× / 3.29× faster than calling SciPy `dsyevd` / `dpotrf` once per matrix from Python; that baseline includes interpreter and wrapper overhead and is not a LAPACK-kernel comparison), while eliminating all 13 unanimous LAPACK silent flips on that stream.

## Architecture of the Adaptive Two-Tier Guard

1. **Tier 1 (Fast Certified Binary64 Filter, `exact_cliff_guard.c`):**
   - *Dense symmetric & Kron-reduced power grids:* First performs an exact $O(n)$ diagonal check (any $A_{ii} < 0$, or $A_{ii} = 0$ with a nonzero off-diagonal $A_{ij}$, certifies indefiniteness with zero rounding). For positive diagonals with trace $\operatorname{tr}(A)$, computes $\alpha = 8(n+2)u\operatorname{tr}(A)$ ($u = 2^{-53}$) and runs unpivoted Cholesky on $A - \alpha I$. By Rump's Lemma 2.1, completion with strictly positive pivots guarantees $\|L\|_F^2 \le (1+2nu)\operatorname{tr}(A)$ and certifies $A \succ 0$ without inspecting $L$'s norm. If $A - \alpha I$ breaks down at step $k$, Tier 1 extracts a candidate witness vector $v$ and checks the certified Rayleigh inequality $v^\top A v < -16(n+2)u\,|v|^\top |A|\,|v|$; if satisfied, $A$ is rigorously indefinite. Matrices that pass neither certificate—those residing inside the Wilkinson discriminant tube—escalate directly to Tier 2.
   - *2-bus rectangular AC power flow:* Evaluates the exact quadratic existence discriminant in `float64` with a conservative backward-error margin derived from $|V_1^2|$, $|P|$, $|Q|$, $|G|$, $|B|$; inputs strictly outside the margin return immediately, while near-nose loads escalate to exact integer arithmetic.
   - *Continuous-time orbital conjunction:* Evaluates a certified 4-subinterval Bernstein polynomial enclosure of $P(t) = r(t)^\top \Sigma^{-1} r(t) - \tau^2$ on $[t_0, t_1]$ plus an interior sample check; trajectories that cannot be certified strictly positive or strictly breached escalate to exact Sturm–Habicht root counting.
2. **Tier 2 (Zero-Float, Zero-Heap Exact Rational Certifier, `exact_tier2_core.{h,c}`):**
   - Compiles with strictly zero `float`/`double` types, zero `<math.h>`, zero `malloc`/`free`, and zero compiler-extension integer types (`__int128`).
   - Implements fixed-limb big-integer exact $LDL^\top$ inertia (with $2 \times 2$ Bunch–Kaufman pivots when diagonal pivots vanish), exact Kron/Rank-1 resistance verification ($1 + w R_{\mathrm{eff}}$ verified against spanning-tree connectivity and $L x = e_u - e_v$), exact discriminant testing for rectangular 2-bus AC power flow, and exact Sturm–Habicht continuous-time root isolation on $[t_0, t_1]$.

## Headline Empirical Results (`10,600` Exact Binary64 Cases)

All measurements below come verbatim from [`w2_10600_benchmark_report.json`](w2_10600_benchmark_report.json) (Python 3.12.16, NumPy 2.5.5, SciPy 1.18.1, x86_64; full 10,600-case verdict digest `05d3f33656a4d2f735b5b3263004b0bd6cfa7e1b2abddc894596abde3a3f6d37`, wall time `29.63 s`).

### Observable 1 — Unanimous 3/3 LAPACK Ensemble Blindspot & 12-Bin Wilkinson Tube (`S1`, `1,600` cases)

Every matrix in `S1` is evaluated independently by SciPy `dsyevd`, `dsyevr`, and `dpotrf` (Cholesky). A **Unanimous 3/3 Blindspot** means all three routines agree on the wrong definiteness sign.

| Suite (`n`, structure) | Cases | `dsyevd` flips | `dsyevr` flips | `dpotrf` flips | Any flip | **Unanimous 3/3 Blindspot** | Guard flips |
|---|---:|---:|---:|---:|---:|---:|---:|
| `S1_SCHUR3` ($3\times 3$ graded rank-1 + Schur) | 400 | 49.50% (198) | 49.50% (198) | 34.50% (138) | 67.75% (271) | **16.25% (65: 31 FA / 34 FS)** | **0** |
| `S1_HAD4` ($4\times 4$ ungraded Hadamard-conjugated) | 300 | 54.00% (162) | 54.00% (162) | 50.33% (151) | 76.33% (229) | **28.00% (84: 59 FA / 25 FS)** | **0** |
| `S1_COUP5` ($5\times 5$ graded tridiagonal Schur) | 300 | 8.33% (25) | 8.33% (25) | 2.00% (6) | 9.33% (28) | **1.00% (3: 2 FA / 1 FS)** | **0** |
| **`S1_CORE_1000` (combined core)** | **1,000** | **38.50% (385)** | **38.50% (385)** | **29.50% (295)** | **52.80% (528)** | **15.20% (152: 92 FA / 60 FS)** | **0** |
| `S1_TUBE` ($4\times 4$, 12 log-spaced bins) | 600 | 13.50% (81) | 13.50% (81) | 8.00% (48) | 18.33% (110) | **3.17% (19: 14 FA / 5 FS)** | **0** |

The `S1_HAD4` family is notable because Hadamard conjugation $(H_4/2)\,M\,(H_4/2)$ destroys coordinate grading: every entry has magnitude $\approx 2^{48}$ and fits in 52 bits, yet a coupled $(2,3)$ block hides a $\pm 1/(1+k^2)$ eigenvalue deep inside $u \|A\|_F$, causing all three LAPACK routines to vote unanimously for the wrong sign on **28.0%** of matrices (`25` false-safe unstable matrices declared SPD, `59` false alarms).

Across the 12-bin Wilkinson tube (`S1_TUBE`, 50 cases/bin, $\delta$ swept from $2^{-20}$ to $2^{10}$), LAPACK flips peak at `70%` any-flip / `16%` unanimous 3/3 in `B00` ($\delta = 2^{-20}$), decay smoothly to `8%` / `0%` by `B04` ($\delta = 2^{-16}$), and reach `0%` from `B05` onward. Tier-2 escalation stays at `100%` across `B00–B09`, transitions through `62%` at `B10` ($\delta = 256$), and drops cleanly to **`0%` at `B11` ($\delta = 1024$)**—confirming that the entire LAPACK failure core sits strictly inside the certified Rump escalation tube.

### Observable 2 — Power-Grid "MW-Before-Collapse" Blind Zones & AC-PF Phantom Convergence (`S2`, `1,000` cases)

We sweep 200-step Kuramoto corridor loading curves across exact collapse thresholds $w^\star = -1/R_{\mathrm{eff}}$ on canonical IEEE 14/30 topologies and deterministic 57/118-bus meshed corridors (each carrying a $2^{24}\,\mathrm{pu}$ stiff substation tie one hop off the stressed corridor), plus 200 steps across the exact irrational nose $P_{\max} = (-61 + 65\sqrt{57})/128 \approx 3.35752\,\mathrm{pu}$ of a 2-bus rectangular AC power-flow system ($V_1^2=1, G=1, B=8, Q=1/4$).

| Power-Grid Suite | Dim | Base Load | Any LAPACK Flip | Unanimous 3/3 | False-Safe Blind Zone (MW-equiv / rel) | Guard Esc. / Flips |
|---|---:|---:|---:|---:|---|---:|
| `S2_IEEE14` (canonical 20-branch) | $13\times 13$ | 259.0 MW | 19.5% (39) | 0.0% (0) | Cholesky FS: $3.40\times 10^{-9}$ MW ($1.31\times 10^{-11}$) | 53.0% / **0** |
| `S2_IEEE30` (canonical 41-branch) | $29\times 29$ | 283.4 MW | 5.5% (11) | 3.0% (6 FA) | Unanimous 3/3: $7.67\times 10^{-12}$ MW ($2.70\times 10^{-14}$) | 45.5% / **0** |
| `S2_IEEE57` (meshed 57-bus) | $56\times 56$ | 1,250.8 MW | 14.5% (29) | **5.0% (10 FS)** | **Unanimous 3/3 FS:** $1.38\times 10^{-9}$ MW (`evd` FS $1.52\times 10^{-8}$ MW) | 54.5% / **0** |
| `S2_IEEE118` (meshed 118-bus) | $117\times 117$ | 4,242.0 MW | 18.0% (36) | 3.0% (6 FA) | `evd` FS: $2.38\times 10^{-8}$ MW ($5.61\times 10^{-12}$) | 65.5% / **0** |

On `S2_IEEE57`, **all three LAPACK solvers unanimously certify 10 genuinely unstable post-collapse states as stable**. On `S2_ACPF2` (100 pre-nose, 100 past-nose), live rectangular Newton–Raphson phantom-converges to spurious iterates on states strictly past $P_{\max}$ where no real voltage equilibrium exists: **51 / 100** at tolerance `1e-8` (up to $9.99 \times 10^{-9}\,\mathrm{pu}$ past $P_{\max}$), **36 / 100** at `1e-10` ($9.92 \times 10^{-11}\,\mathrm{pu}$), and **21 / 100** at `1e-12` ($9.86 \times 10^{-13}\,\mathrm{pu}$), while the adaptive guard records **0 / 200 errors** with only `12.0%` (`24/200`) Tier-2 escalation.

### Observable 3 — 5,000-Trajectory Orbital Conjunction Audit (`S3`, LEO/MEO/GEO, deg-2 & deg-4)

Across 5,000 exact binary64 trajectories (`2,000` LEO, `1,500` MEO, `1,500` GEO; `2,500` linear degree-2 and `2,500` gravity-curved degree-4; `2,500` safe and `2,500` true breaches spanning clear, sub-second interior, and grazing anisotropic $\kappa \approx 10^{14}$ covariance ellipsoids):

| Pipeline | Missed Breaches (FN) | False Alarms (FP) | Total Errors | Notes |
|---|---:|---:|---:|---|
| `grid_1hz_exact_rel` (1 Hz exact eval) | **1,267 / 2,500 (50.68%)** | 0 / 2,500 (0.00%) | 1,267 (25.34%) | Misses 100% of `ST2` sub-second breaches + 53.4% of `ST4` |
| `f64_rel_solve_1hz` (1 Hz float64 solve) | **1,267 / 2,500 (50.68%)** | 0 / 2,500 (0.00%) | 1,267 (25.34%) | Identical discrete-time aliasing across LEO/MEO/GEO |
| `f64_eci_inv_201pt` (201-pt explicit `inv(Sigma)`) | **18 / 2,500 (0.72%)** | **483 / 2,500 (19.32%)** | **501 (10.02%)** | 96.6% FP on grazing `ST3`; 3.6% missed breaches on `ST4` |
| `f64_eci_solve_201pt` / `f64_rel_solve_201pt` | 0 / 2,500 (0.00%) | 0 / 2,500 (0.00%) | 0 (0.00%) | Clean on midpoint-aligned `k + 1/2` trajectories |
| **C11 Adaptive Guard (Bernstein + Sturm–Habicht)** | **0 / 2,500 (0.00%)** | **0 / 2,500 (0.00%)** | **0 (0.00%)** | Continuous-time certificate for all $t \in [0, 10]$ (52.0% esc.) |

The sharp split between `f64_eci_inv_201pt` (`501` errors) and `f64_eci_solve_201pt` (`0` errors) isolates a concrete operational mechanism: explicitly forming $\Sigma^{-1}$ on a pancake orbital covariance ellipsoid ($\kappa \approx 10^{14}$) destroys the radial safety margin even when the temporal sampling grid hits the exact closest-approach time, whereas continuous-time Sturm–Habicht eliminates both discrete aliasing and inverse-covariance cancellation simultaneously.

### Observables 4 & 5 — Matched Null Controls (`S4`, `2,000`) and Operational Latency (`S5`, `1,000`)

- **Matched Null Controls (`S4`, `2,000` cases = 1,000 well-conditioned SPD + 800 indefinite + 200 positive-weight DC M-matrix power-grid Laplacians):** `0 / 2,000` false positives (`0.000%`), `0 / 2,000` unnecessary Tier-2 escalations (`0.000%`), and `0 / 2,000` LAPACK flips.
- **Operational Latency Stream (`S5_LATENCY`, `1,000` $29 \times 29$ IEEE-30 states = 975 interior + 25 Wilkinson-tube cliffs, 80 repetitions, median of 3 interleaved trials):**
  - Raw unguarded C11 Cholesky: `1,495.90 ns/mat` with **13 / 1,000 silent sign flips** (live SciPy `dsyevd`, `dsyevr`, and `dpotrf` unanimously make the exact same 13 flips).
  - **C11 Adaptive Two-Tier Guard:** **`1,528.47 ns/mat` (+2.177% median overhead; 3-trial spread 2.050% / 2.177% / 2.276%)**, **`2.500%` (`25/1,000`) escalation rate**, and **0 / 1,000 silent flips**. The S5 escalation path uses the cached exact rank-1 `R_eff` sign test (H0 certified SPD, det ratio `1 + w R_eff`), not a full dense Tier-2 `LDL^T`; the `+498.2%` figure below is the full re-verification cost.
  - Live SciPy LAPACK baselines on the same 1,000 matrices, called once per matrix from Python: `dpotrf` `5,034.73 ns/mat` and `dsyevd` `34,063.12 ns/mat`. The ratios (**3.29× / 22.29×**) compare against those per-call wrappers, including interpreter and wrapper overhead, not against raw LAPACK kernels.
  - Re-verifying the full grid topology certificate on every cliff rather than reusing the cached `GRIDDEF` certificate raises amortized cost to `8,949.12 ns/mat` (`+498.2%`), which demonstrates why separating static topology verification from dynamic corridor updates is essential in practice.

## Historical Note on Exact Discriminants vs Fixed-Place Truncation

The split between fast fixed-precision approximation and exact rational boundary certification has a precise antecedent in classical algebraic analysis, though its domain differs cleanly from floating-point matrix algebra. In *al-Mu'adalat*, Sharaf al-Din al-Tusi isolated positive-root existence for cubic equations by testing the exact algebraic discriminant at the stationary point—a direct structural ancestor of testing the exact quadratic existence discriminant in `S2_ACPF2` and Sturm–Habicht root-counting in `S3_ORB` rather than trusting an iterative root-finder near a double root. Al-Samaw'al (*al-Bahir*) developed exact rational polynomial manipulation, while Jamshid al-Kashi (*Miftah al-Hisab*) worked explicitly across the boundary between exact rational expressions and truncated sexagesimal/decimal fixed-place representations. The boundary of that parallel should be kept explicit: classical treatises did not formulate IEEE-754 binary64 backward-error envelopes, Householder tridiagonalization rounding, or Rump's shifted-Cholesky matrix tube; those belong to modern numerical linear algebra.

## Scope, Limitations, and Off-Host Cloud Execution Manifests

- **Grid topologies:** `S2_IEEE14` and `S2_IEEE30` use the canonical 20-branch and 41-branch IEEE topologies augmented with one stiff substation tie; `S2_IEEE57` and `S2_IEEE118` use deterministic meshed 57-bus and 118-bus corridor graphs rather than full MATPOWER branch tables (tagged explicitly in `w2_10600_benchmark_report.json`).
- **Orbital grid alignment:** Because `ST2` and `ST4` place closest approach at half-integer ticks $k + 1/2$, a 201-point uniform grid on $[0, 10]$ (step `0.05 s`) samples $t^\star$ directly, which is why `f64_eci_solve_201pt` records zero errors here; shifting $t^\star$ off-grid reproduces discrete misses on any finite uniform sample grid, whereas continuous-time Sturm–Habicht remains exact for arbitrary rational $t^\star \in [t_0, t_1]$.
- **Tier-1 margin coverage:** the committed 10,600-case corpus exercises the dense-symmetric shift/witness margins; the ACPF2 and orbital Tier-1 error margins are not exercised by it, so "0 / 10,600 silent flips" is not evidence about those bounds.

## Reproduction

```bash
cd studies/binary64-cliff-atlas-w2
./check.sh          # SHA256SUMS, static AST/C11 hygiene, 5-way parity (168 + 10,600), 36 mutants, 16-shard dry run
./check.sh --scipy  # Additionally runs live NumPy/SciPy differential benchmark across all 10,600 cases
```

## Files

- `exact_tier2_core.h`, `exact_tier2_core.c` — Zero-float, zero-heap ISO C11 arbitrary-precision exact rational certifier ($LDL^\top$/Bunch–Kaufman, Kron/DC M-matrix, 2-bus AC-PF, Sturm–Habicht).
- `exact_cliff_guard.c` — Adaptive two-tier C11 guard (Tier 1 Rump/Bernstein fast float64 filter + Tier 2 exact escalation) and latency benchmark harness.
- `exact_cliff_guard.py` — Independent stdlib-only, zero-float generator and exact verifier for all 10,600 cases (`golden_w2_certificate.txt` + full + shards).
- `compare_scipy_w2.py` — Live NumPy/SciPy observable audit (`dsyevd`, `dsyevr`, `dpotrf`, Newton–Raphson, 5 orbital pipelines, latency) with fail-closed kill gates.
- `test_mutations_w2.py` — 36-mutant adversarial suite verifying 100% kill rate across 3 isolated Python modes, C11 `-O3`, and C11 ASan/UBSan.
- `golden_w2_certificate.txt` — 168-case stratified golden manifest across all 14 sub-suites.
- `w2_10600_benchmark_report.json` — Committed machine-readable report from the verified 10,600-case live run.
- `check.sh`, `SHA256SUMS` — End-to-end verification driver and cryptographic file digests.
