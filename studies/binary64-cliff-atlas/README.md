# The Silent Binary64 Cliff Atlas

Double-precision floating-point solvers (`IEEE 754 binary64`, $\varepsilon_{\mathrm{mach}} = 2^{-53} \approx 1.11 \times 10^{-16}$) do not merely lose trailing digits near physical stability boundaries; when stiffness, reactance, or covariance contrast reaches $\kappa_{\mathrm{phys}} \sim 10^{6}\text{--}10^{16}$, an $O(\varepsilon_{\mathrm{mach}}\|A\|)$ backward error is amplified straight across zero, flipping the sign of eigenvalues, Cholesky factorisations, KKT inertia counts, linear-solve directions, nonlinear power-flow convergence verdicts, and orbital collision boundaries without raising a warning. Even when every single input entry is an **exact binary64 rational** with zero input rounding error, standard `LAPACK` (`dsyevd`, `dsyevr`, `dpotrf`, `dgesv`) and float64 Newton–Raphson routines return calm, finite, opposite-sign answers.

This study builds a reproducible, zero-float differential certification atlas of **154 binary64-exact test instances** across four domains, pairing four independent exact rational/integer oracles—Sylvester block-$LDL^\top$ (including $2 \times 2$ hyperbolic Bunch–Kaufman pivots), exact Sturm–Habicht spectral inertia verified against the full Faddeev–LeVerrier characteristic polynomial, exact rational Krawczyk interval nonlinear-root certification, and exact cleared-denominator polynomial root counting—with a pure ISO C11 big-integer verifier, a live `NumPy`/`SciPy` differential harness, a 34-case mutation kill suite, and 26 constructive Pure-`Init` Lean `4.36.0` theorems.

## Mechanism and structural boundary

A common mistake in numerical power-systems commentary is treating the reduced DC power-flow admittance matrix $B'$ as susceptible to stability sign flips. For any connected transmission graph with strictly positive line susceptances $w_{uv} > 0$, the exact quadratic energy $\theta^\top B' \theta = \sum_{(u,v)} w_{uv}(\theta_u - \theta_v)^2$ is a non-negative sum of squares (an M-matrix once the slack bus is grounded). In Lean, `dc_laplacian_psd` and `dc_laplacian_strict_pos_of_active_edge` prove that the exact reduced DC matrix is PSD (PD given an active edge) for arbitrary topology, over integer weights and integer $\theta$; they say nothing about binary64. The `0/3` flips on IEEE 14-, 30-, and 118-bus DC Laplacians (`A01`–`A03`) are well-conditioned DC controls, not a proof that float64 DC matrices cannot sign-flip. They can: a grounded path Laplacian with binary64-exact weights $\{1, 2^{52}\}$ is exactly PD, yet `scipy.linalg.cholesky` fails at $n = 2$ and `eigvalsh` (`evd`/`evr`) returns $-0.0052$ at $n = 6$ and $-0.20$ at $n = 8$.

The actual cliff appears where physical coupling ceases to be an M-matrix:

1. **AC power-flow nose curves and Kuramoto swing-equation Hessians.** As phase differences approach $\Delta\theta \approx \pi/2$ or reactive load pushes a bus across the saddle-node bifurcation, individual coupling weights $\cos(\Delta\theta_{ij})$ weaken or turn negative and the voltage-collapse Jacobian passes through zero. Near that boundary, high-contrast line admittances allow `dsyevd`, `dsyevr`, and `dpotrf` to report a strictly positive minimum eigenvalue on an unstable grid, and allow float64 Newton–Raphson to report a converged operating point with $\|F(x)\|_\infty = 3.55 \times 10^{-15}$ and $\det J = +1.82 \times 10^{-6}$ past the nose where no real solution exists (`A11`).
2. **Orbital conjunction and anisotropic Mahalanobis ellipsoids.** Discrete ephemeris grids (e.g. 1 Hz sampling) miss interior-window closest approaches by orders of magnitude at relative velocities around $15\text{ km/s}$, while finite-precision ECI subtraction and covariance inversion at LEO ($6878\text{ km}$) and GEO ($42164\text{ km}$) altitudes flip the collision-ellipsoid verdict $Q(t) = \Delta\mathbf{r}(t)^\top \Sigma^{-1}\Delta\mathbf{r}(t) \le R_{\mathrm{HBR}}^2$ in both directions—missed breaches (`B03`–`B05`) and false alarms (`B06`).
3. **Symmetric spectral, Cholesky, KKT saddle-point, and linear-solve cliffs.** On binary64-exact symmetric matrices with Schur numerator literally equal to $-1$ or $+1$ (`C01`: $19 \cdot 948126237341157 - 2 \cdot 1024^2 \cdot 2^{33} = -1$; `C04`: $3 \cdot 3002399751580331 - 2 \cdot 1024^2 \cdot 2^{32} = +1$), `dpotrf`, `dsyevd`, and `dsyevr` all fail unanimously in the wrong direction, KKT systems drop a negative eigenvalue (`[3,0,1]` vs exact `[2,0,2]` in `C08`; `[4,0,1]` vs exact `[3,0,2]` in `C09`), and linear solvers split between a false singularity error (`numpy.linalg.solve`) and a wrong-sign finite solution (`scipy.linalg.solve` returning $+6.872 \times 10^{10}$ vs exact $-1.632 \times 10^{11}$ in `C10`).
4. **Planted near-boundary balanced ensembles.** To separate genuine cliff behaviour from cherry-picking, Domain D pairs 30 well-conditioned controls (15 SPD, 15 indefinite) against 90 balanced near-boundary perturbations at $\delta \in \{10^{-12}, 10^{-14}, 10^{-16}\}$ (15 safe $+\delta$ and 15 unsafe $-\delta$ per level, all binary64-exact).

## Empirical differential results

Measured on `x86_64` Linux with `Python 3.12.16`, `NumPy 2.5.5`, and `SciPy 1.18.1` (`scipy_differential_report.json`). Every one of the **154/154** instances was checked to convert to `np.float64` with **zero input rounding** (`Fraction(float(x)) == x`). The exact certifier's verdicts are the reference for every comparison below; the Python and C11 exact implementations agree on all 154 cases (see the parity check).

### Domain summary

| Domain | Instances | Float64 flips (any solver / pipeline) | Exact certifier errors | Notes |
|---|---:|---:|---:|---|
| **A — Power grid (DC M-matrix, Kuramoto, AC-PF)** | 14 | **7 / 14** (`0/3` DC M-matrix; `7/7` unstable cliffs on the recorded kernel, `6/7` under Prescott) | 0 | `A06`, `A07` unanimous 3/3 LAPACK false-SPD on the recorded kernel; `A09` kernel-dependent; `A04` does not flip under Prescott; `A11` phantom NR convergence past nose |
| **B — Orbital conjunction & Mahalanobis** | 8 | **6 / 8** (`6/6` cliffs; `0/2` controls) | 0 | `5` interior 1 Hz grid misses, `2` `ECI+solve`, `2` `Rel+solve`, `1` `ECI+inv` flips |
| **C — LAPACK spectral, KKT & `dgesv`** | 12 | **10 / 12** (`10/10` cliffs; `0/2` controls) | 0 | `C01`, `C02` unanimous 3/3 false-SPD; `C04` unanimous 3/3 false-alarm; `C08`–`C10` inertia/sign flips |
| **D — Well-conditioned controls** | 30 | **0 / 30** (`0.0%`) | 0 | 15 SPD, 15 indefinite; zero false alarms and zero false safes |
| **D — Planted $\delta = 10^{-12}$** | 30 | **14 / 30** (`46.7%`) | 0 | `evd`/`evr`: `36.7%` (FP `33.3%`, FN `40.0%`); `chol`: `16.7%` (FP `33.3%`, FN `0.0%`) |
| **D — Planted $\delta = 10^{-14}$** | 30 | **21 / 30** (`70.0%`) | 0 | `evd`/`evr`: `43.3%` (FP `46.7%`, FN `40.0%`); `chol`: `50.0%` (FP `73.3%`, FN `26.7%`) |
| **D — Planted $\delta = 10^{-16}$** | 30 | **22 / 30** (`73.3%`) | 0 | `evd`/`evr`: `43.3%` (FP `40.0%`, FN `46.7%`); `chol`: `50.0%` (FP `73.3%`, FN `26.7%`) |
| **D — Planted combined (90 balanced)** | 90 | **57 / 90** (`63.3%`) | 0 | `evd`: `37/90` (`41.1%`); `chol`: `35/90` (`38.9%`) vs `0/90` exact errors |

### Representative hero instances

| ID | Domain / Geometry | Exact truth (zero-float oracle + Lean) | Float64 `SciPy` / `LAPACK` / NR behaviour |
|---|---|---|---|
| `A01`–`A03` | DC IEEE 14 / 30 / 118 M-matrix | `SAFE_SPD` | `0/3` flips (`min_eig > 0`, `dpotrf=OK`) |
| `A04` | Kuramoto IEEE-14 ($13 \times 13$) | `UNSAFE_UNSTABLE` | `dsyevd` & `dsyevr` report $+5.30 \times 10^{-15}$ (False-Safe) |
| `A06` | Kuramoto IEEE-30 corridor ($29 \times 29$) | `UNSAFE_UNSTABLE` | Unanimous 3/3 False-Safe: `evd`/`evr` $= +9.28 \times 10^{-14}$, `dpotrf=OK` |
| `A07` | Kuramoto 57-bus corridor ($56 \times 56$) | `UNSAFE_UNSTABLE` | Unanimous 3/3 False-Safe: `evd` $= +8.14 \times 10^{-13}$, `evr` $= +3.57 \times 10^{-13}$, `dpotrf=OK` |
| `A08` | Kuramoto 118-bus corridor ($117 \times 117$) | `UNSAFE_UNSTABLE` | `evr` $= +2.02 \times 10^{-12}$ and `dpotrf=OK` disagree with `evd` $= -2.72 \times 10^{-12}$ |
| `A09` | Kuramoto 5-bus Kron ($4 \times 4$) | `UNSAFE_UNSTABLE` | Unanimous 3/3 False-Safe: `evd`/`evr` $= +2.60 \times 10^{-12}$, `dpotrf=OK` |
| `A11` | 2-bus rectangular AC-PF past nose | `UNSAFE_PAST_NOSE` (0 real roots) | Float64 NR reports convergence in 25 steps (`res = 3.55e-15`, `det J = +1.82e-6`) |
| `B01` | LEO $15\text{ km/s}$ head-on ($R^2 = 10^4$) | `UNSAFE_BREACH` at $t^* = 11/2\text{ s}$ ($D^2 = 400$) | 1 Hz ephemeris grid minimum $= 5.625 \times 10^7$ (False-Safe) |
| `B02` | LEO curved deg-4 gravity ($R^2 = 10^4$) | `UNSAFE_BREACH` at $t^* = 3/2\text{ s}$ ($D^2 = 36$) | 1 Hz grid minimum $= 5.625 \times 10^7$ (False-Safe) |
| `B03` | LEO $6878\text{ km}$ Mahalanobis | `UNSAFE_BREACH` at $t^* = 901/3\text{ s}$ | 1 Hz grid, `ECI+solve`, and `Rel+solve` all exceed $R^2$ (False-Safe) |
| `B04` | LEO $6878\text{ km}$ Mahalanobis inv | `UNSAFE_BREACH` | `ECI+inv` reports $1.000114 > 1.000061$ and 1 Hz grid misses (False-Safe) |
| `B05` | GEO $42164\text{ km}$ Mahalanobis | `UNSAFE_BREACH` | 1 Hz grid and `Rel+solve` both miss (False-Safe) |
| `B06` | LEO safe near-miss | `SAFE_CONTINUOUS_WINDOW` | `ECI+solve` reports $0.9999999999999962 < R^2$ (False-Alarm) |
| `C01` | $3 \times 3$ Schur num $= -1$ | `UNSAFE_UNSTABLE` | Unanimous 3/3 False-Safe: `dpotrf=OK`, `evd`/`evr` $= +1.11 \times 10^{-15}$ |
| `C04` | $3 \times 3$ Schur num $= +1$ | `SAFE_SPD` | Unanimous 3/3 False-Alarm: `dpotrf=FAIL`, `evd`/`evr` $= -1.94 \times 10^{-16}$ |
| `C08` | $4 \times 4$ KKT saddle system | `INERTIA_2_0_2` | `dsyevd` & `dsyevr` report `[3, 0, 1]` |
| `C09` | $5 \times 5$ KKT with $2 \times 2$ hyperbolic pivot | `INERTIA_3_0_2` | `dsyevd` & `dsyevr` report `[4, 0, 1]` |
| `C10` | $3 \times 3$ linear solve $Mx = e_3$ | `SIGN_NEG_X2` (0-based `x[2]` / third component $x_3 = -163{,}208{,}757{,}248$) | `numpy.linalg.solve` raises `Singular matrix`; `scipy.linalg.solve` returns $+6.872 \times 10^{10}$ |

## Verification architecture

1. **Zero-float exact Python generator and verifier (`cliff_atlas.py`, `atlas_certificate.txt`).** Uses only standard-library exact integer and `fractions.Fraction` arithmetic (AST-checked for zero `float`/`complex` literals or calls, zero bare `assert`s). Every symmetric certificate verifies both full rational $PAP^\top = LDL^\top$ factorisation (with $1 \times 1$ and $2 \times 2$ Bunch–Kaufman pivots) and, for all $n \in \{3, 4, 5\}$ cases, the full Faddeev–LeVerrier characteristic polynomial (including Cayley–Hamilton annihilation) and exact Sturm–Habicht inertia sign changes. Every input parameter is checked to be an exact binary64 dyadic rational.
2. **Independent pure ISO C11 big-integer verifier (`verify_cliff_atlas.c`).** Written from scratch with a 5120-bit signed `BigInt` (`160` 32-bit limbs, giving $> 4.3\times$ headroom over the worst-case 1175-bit Sturm pseudo-remainder), binary Stein GCD, built-in FIPS 180-4 SHA-256, and static `.bss` storage—zero `float`/`double`, zero `<math.h>`, zero heap allocation (`malloc`/`calloc`/`realloc`/`free`), and zero `__int128`. Compiled under both `-std=c11 -O3 -pedantic-errors -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined`, it matches all three isolated Python execution modes (`-I -B`, `-I -O -B`, `-I -B -W error`) **byte-for-byte** (577-byte JSON stdout, 0-byte stderr).
3. **Mutation kill suite (`test_mutations.py`).** Applies **34 semantic and certificate-tampering mutations** across every domain, pivot type (`D1` and `B2`), Sturm inertia count, Faddeev–LeVerrier coefficient, Krawczyk box bound, AC-PF discriminant, orbital time window, binary64-exactness check, and linear-solve residual. All **34/34 (`100%`)** mutants are killed independently by both Python (across all three isolation modes) and the compiled C11 verifier.
4. **Constructive Pure-`Init` Lean `4.36.0` formalisation (`Binary64CliffAtlas/`).** Zero Mathlib (`packages = []`), zero `sorry`, zero `Classical.choice`, zero `Quot.sound`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler` (every theorem depends at most on `[propext]`, with `witness_B03_leo_mahalanobis_breach` axiom-free `[]`), independently re-checked by `leanchecker --fresh Binary64CliffAtlas` (`RC=0`, `0` warnings):
   - `SylvesterSchur.lean` (12 universal theorems): complete $3 \times 3$ Schur-complement SOS identity and SPD necessary-and-sufficient characterisation (`schur3_sos_identity`, `schur3_strict_spd_of_pos`, `schur3_neg_witness_of_neg`, `schur3_spd_iff`), $4 \times 4$ KKT nullspace indefiniteness (`kkt4_nullspace_indef_of_schur_neg`), $2 \times 2$ hyperbolic Bunch–Kaufman indefiniteness (`hyperbolic_2x2_indefinite`), exact linear-solve row and sign certification (`solve3_exact_rows_and_sign_neg`), and universal DC graph-Laplacian positive semi-definiteness and strict positivity (`dc_laplacian_psd`, `dc_laplacian_strict_pos_of_active_edge`).
   - `OrbitalAndACPF.lean` (3 universal theorems): 2-bus rectangular AC power-flow past-nose impossibility over all rational voltages (`acpf_2bus_past_nose_no_rational_root`), exact affine Krawczyk box sign preservation (`affine_box_strict_pos`), and continuous interior-window orbital breach vs discrete grid safety (`orbital_interior_breach_certified`).
   - `ConcreteWitnesses.lean` (10 kernel-checked Atlas witnesses matching `atlas_certificate.txt` bit-for-bit): `C01`, `C04`, `C08`, `C09`, `C10`, `A11`, `A09`, `A04`, `B01`, and `B03`.
   - `Audit.lean`: `#print axioms` check over all 26 theorems.

## Scope and honest limitations

- **BLAS/LAPACK dependence of empirical flip rates.** Exact verdicts (`atlas_certificate.txt`, `cliff_atlas.py`, `verify_cliff_atlas.c`, and Lean proofs) are machine-independent mathematical facts. Which specific planted $\delta$-boundary matrices flip in binary64, however, is not: the per-instance hero-table results and the domain summary change with the OpenBLAS kernel even at identical `NumPy 2.5.5` / `SciPy 1.18.1`. The committed report (`scipy_differential_report.json`) was produced on the default `SkylakeX` kernel. With `OPENBLAS_CORETYPE=Haswell` (what OpenBLAS selects on AMD Zen) `A05` false-alarms, `A06`/`A09` lose their unanimous 3/3 verdict, and `B03`/`B05` flip through different pipelines; with `Prescott`, `A04` does not flip at all, so `7/7` becomes `6/7`. The kernel-robust hero claims are `C01`, `C02` and `C04` (unanimous flips), `C03` (Cholesky flip only; it is not unanimous), `C08`–`C10`, `A11`, `B01`, `B02` and `B04`; CI gates exactly these, each in the form recorded here, (plus `0/3` DC and `0/30` control flips) rather than only aggregate rates, and the other per-instance claims should be read as kernel-specific.
- **Matrix sizes and certificate scope.** Exact Faddeev–LeVerrier + Sturm–Habicht inertia is run on all 133 symmetric instances with $n \in \{3, 4, 5\}$, plus exact Sturm–Habicht root counting on all 8 orbital conjunction polynomials (141 Sturm checks in total); larger grid Hessians ($n \in \{13, 29, 56, 117\}$) are certified via exact rational Sylvester $LDL^\top$ and explicit integer negative-curvature witnesses $v^\top H v < 0$. The Lean proofs cover the core algebraic theorems and 10 concrete hero witnesses rather than formalising the full C11 big-integer parser.
- **Stateless execution.** Because the generator, C11 verifier, and differential harness operate purely on plain-text files with zero external network calls and `< 300 MiB` peak RSS, the entire study ran locally at zero cloud compute cost and is ready without modification for off-host containerised execution.

## Reproduction

```bash
cd studies/binary64-cliff-atlas

# Full Python + ISO C11 (-O3 & ASan/UBSan) 5-way parity, hygiene, SHA256SUMS, and 3x 34/34 mutations:
./check.sh

# Include live NumPy/SciPy float64 differential verification (requires numpy and scipy):
./check.sh --scipy

# Include live Pure-Init Lean 4.36.0 build, axiom audit, and leanchecker --fresh:
./check.sh --live-lean
```

## Files

- `cliff_atlas.py` — Zero-float stdlib Python generator and verifier for all 154 cases.
- `atlas_certificate.txt` — Plain-text exact rational certificate manifest (`154` cases, SHA-256 verified).
- `verify_cliff_atlas.c` — Independent pure ISO C11 big-integer verifier (zero floats, zero heap).
- `compare_scipy_float64.py` — Live `NumPy`/`SciPy`/`LAPACK` float64 differential benchmark harness.
- `scipy_differential_report.json` — Recorded differential report (`NumPy 2.5.5` / `SciPy 1.18.1`).
- `test_mutations.py` — 34-case semantic and certificate-tampering mutation kill suite (Python + C11).
- `Binary64CliffAtlas.lean`, `Binary64CliffAtlas/{SylvesterSchur,OrbitalAndACPF,ConcreteWitnesses,Audit}.lean`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Pure-`Init` Lean `4.36.0` formalisation.
- `check.sh` — One-command end-to-end verification script.
- `SHA256SUMS` — Cryptographic manifest for all study files.
