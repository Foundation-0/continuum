<!-- SPDX-License-Identifier: MIT -->
# Verification Receipt: `KahlerSchurPTKrein`

**Scope:** a pure-`Init` Lean `4.36.0` formalization (no external packages, axioms limited to `[propext, Quot.sound]`) with an independent exact-$\mathbb{Q}(i)$ Python cross-check (`verify_kahler_schur_ptkrein.py`) and its R5 test suite (`test_kahler_schur_ptkrein_r5.py`). License: MIT (`LICENSE`, `ATTRIBUTION.md`).

---

## 1. Gates

| Gate | Command / method | Result |
| :--- | :--- | :--- |
| Lean build | `lake build` (from a clean `.lake/build`) | PASS (14/14 jobs, 0 errors, 0 warnings) |
| Axiom audit | `lake env lean VerifyAxioms.lean` | PASS (266/266 public theorems; each depends only on axioms within `{propext, Quot.sound}`, 39 on none; 0 `sorryAx`, 0 `Classical.choice`, 0 `Lean.ofReduceBool`) |
| Theorem coverage | `verify_kahler_schur_ptkrein.py` | PASS (static inventory of every non-private `theorem` in the library = `#print axioms` targets = names reported by Lean, as exact sets; count pinned at 266) |
| Python cross-check | `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on both Python files | PASS in all 3 modes (0 bare `assert`, no `__pycache__`; zero float arithmetic anywhere in the verifier or the tests — the only float in the bundle is the single deliberate refusal-test input `FLOAT_PROBE = float(1)` in `test_kahler_schur_ptkrein_r5.py`, which is only ever passed to guards that must reject it) |
| Mutation | AST guard/boundary mutation suite over `verify_kahler_schur_ptkrein.py` against `python3 -I -B test_kahler_schur_ptkrein_r5.py` | PASS (157/157 mutants killed, 100%, 0 survivors; null mutant passes) |
| Static audit | Automated static Lean 4 & public-hygiene check (safety scan, host-path hygiene, Lean forbidden-construct audit, project-import allowlist `KahlerSchurPTKrein`), run on a copy without `.lake/` | PASS (0 findings) |
| Bundle hygiene | `verify_bundle_hygiene` over every file | PASS (exact 15-file manifest, safe ASCII filenames, suffix allowlist, UTF-8, no CRLF, no host paths, SPDX headers, no forbidden Lean constructs in code, project-only imports) |

The live axiom audit runs `lake build` first and refuses on a non-zero exit code or any warning. The mutation suite mutates, one at a time, every `require(...)` guard (argument set to `True`), every refusal branch (`if ...: raise` / `return False`, forced off), every refusal `except` handler, and every comparison inside those guards (`<`/`<=`, `>`/`>=`, `==`/`!=` flipped). A mutant is killed when the test command exits non-zero.

---

## 2. Formalized content

"PSD" throughout means non-negativity of the quadratic form on **integer** test vectors: `IsHermIntPSD` and `IsBlockHermIntPSD` quantify over $\mathbb{Z}[i]^n$, and `quadFormInt` over $\mathbb{Z}^n$. The extension to $\mathbb{C}^n$ or $\mathbb{R}^n$ by homogeneity and density is true but not formalized.

### Part A(1): $\mathbb{Z}[i]$ Kähler–Schur (`KahlerSchurPTKrein/GaussInt.lean`, `KahlerSchur.lean`)
- `kahler_split_sym_skew`, `kahler_uncertainty_2x2_psd`: for 2×2 Hermitian integer-PSD $G$ over $\mathbb{Z}[i]$, $4(g_{00}g_{11}-g_{01}^2) \ge \Omega_{01}^2$.
- `kahler_schur_lagrange_sos_universal` / `kahler_saturation_iff_plucker_zero`: Lagrange SOS identity with un-conjugated Plücker minors; equality holds iff every minor vanishes.
- `herm_schur_congruence_cleared`, `herm_schur_psd_iff`, `dark_mode_correction_psd`: cleared-denominator Schur congruence $d^2 Q_G = d\,Q_{S_d} + Q_D(dy + D_{\mathrm{adj}}B^*x)$; $G \succeq 0 \iff S_d \succeq 0$; $d A = S_d + L_{\mathrm{dark}}$ with $L_{\mathrm{dark}} \succeq 0$.
- `kahler_dark_mode_split_bound`: $\Omega_{S_d}^2 + \Omega_{\mathrm{dark}}^2 \le 4d^2\det g_A$. **This is not a strengthening.** The standard bound gives $(\Omega_{S_d}+\Omega_{\mathrm{dark}})^2 \le 4d^2\det g_A$; the two are incomparable, and the split form is weaker whenever $\Omega_{S_d}\Omega_{\mathrm{dark}} > 0$.
- `octahedron_bargmann_product`: the 8 listed octahedral triangles each have Bargmann invariant (Bargmann 1964) $1+i$, with $\prod_4 = -4$ and $\prod_8 = 16$. This is a finite $\mathbb{Z}[i]$ product identity only. **No Chern number is formalized.**

### Part A(2): singular Schur associator (`SingularAssociator.lean`)
- `nested_schur_eq_banachiewicz`, `banachiewicz_schur_defect_identity`, `singular_schur_associator_closed_form`, `singular_schur_associator_zero_of_no_dark_cross`: these hold over any `StarCommRing`, for all $(n_A,n_C,n_D)$, with reflexive $D^+$ and range-inclusion hypotheses.
- `ratqi_singular_schur_associator_closed_form`: the closed form instantiated at the constructive field `RatQI` $=\mathbb{Q}(i)$ via its `SimpleStarField` instance, so that instance (and `RatQI.mul_inv_cancel`) is covered by `#print axioms`. No PSD notion is defined over $\mathbb{Q}(i)$.
- `singular_herm_schur_congruence`, `…_psd_and_dark_correction`: stated over $\mathbb{Z}[i]$ and need an **integral** reflexive $D^+$.
- `dark_mode_berry_leakage_witness_4x4`: $M_{DD}=0$, $M_{BB}=\sigma_x$; the associator is $\begin{pmatrix}0&-i\\ i&0\end{pmatrix}$, so $\Delta g = 0$ and $\Delta\Omega_{01}=-2$. The witness does **not** use the Krein signature. No Lean witness exercises the closed form with $U \ne 0$; the Python check does.

### Part B: Scaled LDLᵀ / diagonal-dominance certificates (`CholeskyDD.lean`)
- `scaled_ldlt_dd_psd_sound`, `herm_scaled_ldlt_dd_psd_sound`: if $d>0$, $D_k \ge 0$, and $R = dM - L\,\mathrm{diag}(D)L^{T}$ (or $L\,\mathrm{diag}(D)L^{*}$) is diagonally dominant (ℓ₁ in the Hermitian case), then $M$ is integer-PSD. All $n, r$.
- `cleared_ldlt_psd_sound`: the zero-residual case $dM = L\,\mathrm{diag}(D)L^T$. These theorems prove **soundness of a supplied certificate**; no Bareiss or other elimination algorithm is formalized.
- `checkCholeskyDD n r d Z L D` / `checkHermCholeskyDD n r d M L D`: computable checkers for arbitrary scale $d$ and arbitrary non-negative diagonal $D$, with soundness theorems `cholesky_dd_psd_sound` / `herm_cholesky_dd_psd_sound` and `decide` witnesses `nonvacuity_cholesky_dd_4x4`, `nonvacuity_herm_cholesky_dd_4x4`, `nonvacuity_scaled_ldlt_2x2` ($d=2$, $D=(1,3)$).

### Part C: PTKrein (`PTKrein.lean`)
- Krein conservation, eigen-pairing, orthogonality of real distinct eigenvalues, and broken-PT null norm, for all $n$.
- `ep2_jordan_null_norm` (all $n$) and `ep2_jordan_obstruction_2d` (2×2 only; the cross-pairing can vanish for $n \ge 4$).
- `ep2_hamiltonian_defective`: at $\gamma=\kappa\ne0$, $H^2=0$ and $H\ne0$, so the EP2 Hamiltonian is a single 2×2 Jordan block (not diagonalizable).
- `ptkrein_schur_preserves_intertwining`: for all $(m,k)$, cleared Schur elimination preserves $\eta$-pseudo-Hermitian intertwining. This is one identity; no categorical functor (composition or identity laws) is claimed.
- `parityEta2_involutive_hermitian` and the 2×2 PT phase diagram: unbroken PD, broken indefinite, EP2 metric kernel $v=(i,1)$.

### Hypothesis hygiene
All previously unused or redundant hypotheses were removed: `_hk` (`ep2_metric_dark_mode_noncongruence`), `_hInvL` (`ptkrein_schur_preserves_intertwining`), `_hD` (`herm_schur_congruence_cleared`), `hG` (`kahler_dark_mode_split_bound`, now taken from `hBlockPSD.1`), and the duplicate scale hypothesis of `cholesky_dd_psd_sound` (positivity now comes from the Boolean check). The build reports 0 unused-variable warnings.

---

## 3. Prior art and novelty classification

| Component | Prior art | Tag |
| :--- | :--- | :---: |
| 2×2 Kähler/QGT bound, SOS & Plücker saturation | Provost–Vallee (1980) | `N0` result / `N1` formalization |
| Octahedron Bargmann-invariant product | Bargmann (1964) | `N0` result / `N1` formalization |
| Generalized Schur quotient, Banachiewicz–Schur defect & associator | Ostrowski's quotient formula; Crabtree–Haynsworth (1969); Carlson–Haynsworth–Markham (1974); Yongge Tian (2004–2010) | `N1` |
| Berry-leakage associator ($\Delta g=0$, $\Delta\Omega\ne0$) | Classical failure of the quotient formula when $\ker M_{DD}\not\subseteq\ker M_{CD}$; automatic inclusion for PSD $M$ (Albert 1969), hence absent for shorted operators (Anderson–Trapp 1975); Tian (2004–2010) | `N1` |
| Scaled LDLᵀ / diagonal-dominance certificates | Gershgorin / diagonal-dominance SOS; Bareiss (1968) as background only | `N1` |
| Schur intertwining preservation + EP2 obstruction | Mostafazadeh (2002); Bognár (1974); Albert (1969); Anderson–Trapp (1975); Tian (2004–2010) | `N1` |

No component is claimed as `N2`.

---

## 4. Python cross-check (`verify_kahler_schur_ptkrein.py`)

- All arithmetic is exact (`Fraction` / exact $\mathbb{Q}(i)$). Each gated predicate is named `ok_*`. Within `verify_kahler_schur_ptkrein.py`, every `ok_*` predicate call is a direct argument of `require(...)` (the unit test suite `test_kahler_schur_ptkrein_r5.py` calls predicates via `expect`/`expect_refusal`); no predicate calls another (shared logic lives in non-`ok_` helpers such as `is_ldlt_exact` and `qi_vec_eq`), and every verifier call site is covered by `GATE_MANIFEST`. Every integer entry point refuses `bool`, `float` and `Fraction` entries with `VerificationError`: `check_cholesky_dd_int` refuses a non-square `Z` (every row must have length `n`) and type-checks every entry of `Z`, `L` and `D` and `d` (including `L` entries multiplied by a zero `D_k`); `check_herm_cholesky_dd_zi` refuses a non-square `M` and requires every `M` entry (before the Hermitian test) and every `L` entry to be a `QI` with exact integer real and imaginary parts (`check_gauss_int`); `rational_ldlt_cleared_int` also refuses non-square and non-symmetric input (`LDLT_NOT_SQUARE`, `LDLT_NOT_SYMMETRIC`) before eliminating.
- Part A(1): Lagrange SOS on 100 cases; block Schur congruence, split bound and Berry split on 45 cases; the 8 Bargmann plaquettes.
- Part A(2), 1,000 seeded random 3-block Hermitian matrices, with **exact** counts asserted by the verifier: 852 range-included (all match the closed form exactly), 293 `DarkCrossZero` (all with vanishing associator), 557 nonzero leakage, 2 isotropic cancellations. The 4×4 witness is checked as a Krein Gram matrix $V^*\operatorname{diag}(2,2,1,-3)V$ with $\det V=-1/2$, so its inertia is (3,1).
- Part B: rational $LDL^T$ (denominators cleared afterwards; plain rational elimination) produces *computed* certificates for the 6×6 Hankel matrix and for $A^TA+I$ at $n\in\{4,8,16,24\}$. The $Z = LL^T + R_{\mathrm{dd}}$ (real, $n\in\{4,8,16,24\}$) and $L\,\mathrm{diag}(D)L^* + R_{\mathrm{dd}}$ (Hermitian, $n\in\{4,8,12\}$) stress matrices **pass by construction**: they are **runtime benchmarks** (integer-nanosecond timings, reported under `runtime_benchmark_us_not_a_proof`), not independent proofs.
- Part C: the 3 PT regimes, EP2 nilpotent-and-nonzero check, and 45 Schur intertwining cases at $(m,k)\in\{(2,2),(3,2),(2,3)\}$.

### R5 must-fail controls (genuinely failing inputs, real verifiers)

| ID | Input | Verified refusal |
| :--- | :--- | :--- |
| R5-1 | Real 4×4 witness with $Z_{03}=7$. **Not PSD**: $x=(1,0,0,-1)$ gives $x^TZx=-2$ | `check_cholesky_dd_int` refuses; the LDLᵀ certificate builder refuses (non-positive pivot) |
| R5-2 | Hermitian 4×4 witness with $M_{01}=2+8i$. **Not PSD**: $x=(1,i,0,0)$ gives $x^*Mx=-2$ | `check_herm_cholesky_dd_zi` refuses |
| R5-3a | 4×4 Berry witness with $M_{CD}=M_{DC}=0$, so $M_{BB}=0$ and range inclusion fails | `ok_associator_closed_form` refuses |
| R5-3b | 4×4 Berry witness: the claims "`DarkCrossZero`" and "associator $=0$" | both refused |
| R5-4 | Broken PT $(\gamma,\kappa)=(5,3)$ | PD check refuses; witness $(5i,3)$ has negative norm |
| R5-5 | Indefinite $\begin{pmatrix}1&2i\\-2i&-1\end{pmatrix}$, $x=(0,1)$ gives $-1$ | Kähler bound check refuses |
| R5-6 | EP2 metric $G_{PT}(4,4)$ (kernel $(i,1)$) | strict-PD check refuses |

---

## 5. R5 test suite (`test_kahler_schur_ptkrein_r5.py`)

The suite bundles two independent kinds of negative testing, both runnable with only the bundle and `python3`:

- **Direct refusal tests** call every guard with genuinely failing inputs and tight boundary cases (DD row with equality, $D_k=0$, $d=0$, wrong shapes, `bool`/`float`/`Fraction` entries in every argument including each `L` entry (non-Gaussian-integer `QI` for the Hermitian checker), asymmetric input to the LDLᵀ builder, unpinned Part A(2) case counts, wrong pinned counts). The single deliberate float, `FLOAT_PROBE = float(1)`, exists only as a refusal-test input; no float arithmetic occurs anywhere in the verifier or the tests.
- **Gate injection:** each `require(ok_*(…))` call site in each of the 5 suites is located at run time, then inverted one at a time; the suite must raise `VerificationError`. `GATE_MANIFEST` pins, per suite, the **exact ordered sequence** of sites (15 / 10 / 9 / 23 / 15), and the test also checks the per-predicate counts and that sites appear in source order, so an added, deleted, reordered or neutralised gate fails.
- **Lexer, hygiene and audit fixtures:** nested comments of depth 3, doc comments, strings with escaped quotes and comment markers, char literals, primes in identifiers and unterminated comments/strings; every forbidden Lean word and import; host paths, CRLF, non-UTF-8, missing SPDX, unsafe filenames, disallowed suffixes, extra or missing files; namespace/section scope tracking and duplicate theorems; axiom-output parsing (wrapped lines, both output forms), coverage mismatches, forbidden axioms, and build failures or warnings.

---

## 6. Artifact SHA-256 manifest (paths relative to the bundle root)

| File | Lines | SHA-256 |
| :--- | :---: | :--- |
| `LICENSE` | 21 | `0be7df46fb794a72d585ddcbed9580393069051f28cbabd506b0ee1dc093cb10` |
| `ATTRIBUTION.md` | 20 | `0f14c407f437fb73c49f3437f698c039ea13f03cb4bcd907286e70100b7c7f4b` |
| `lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | 8 | `3c5d10e38cbb51238e95fcd495371699673c103e416ff80ea2cbf494049264c4` |
| `lake-manifest.json` | 6 | `a20a8b86d87e2010a4d7f17c54de2bcc6e259a547be9b2e8a74ccfcfea394d11` |
| `KahlerSchurPTKrein.lean` | 22 | `b8bc250615891e80a037a96059b4c7c305e09d1dc5e66c13f07bf03674070257` |
| `KahlerSchurPTKrein/GaussInt.lean` | 865 | `73d551cc924ac5e3ee0ac4d8d955aed5047c0e26b151f76ad5c6bd8a1ca0433d` |
| `KahlerSchurPTKrein/KahlerSchur.lean` | 781 | `1fdcfa1ab289e44ca47fba86e1ef024547c68485b7d3b5f9e33a59343a8c483f` |
| `KahlerSchurPTKrein/SingularAssociator.lean` | 1286 | `b004e7ff2eb2dd8047eb27d028f0e36027988d89d1ed89642c9079d9fd6eeb9f` |
| `KahlerSchurPTKrein/CholeskyDD.lean` | 795 | `7a0ef8e13193cd32c5b6d5702d7babd083bb240ac4ea9ea01365d8f5a681155b` |
| `KahlerSchurPTKrein/PTKrein.lean` | 552 | `04ee32694b1d7fb3454416acafe3549b44fe9017211c0546b4a68052178a512b` |
| `VerifyAxioms.lean` | 287 | `e096981aa3ac748d808b3268565d9761117de0ee9ffa506bd6f6d6d84a9bd098` |
| `verify_kahler_schur_ptkrein.py` | 1256 | `d3f7690e10944d359d025494e44622e4fc2de1e45eed97241309ca3095cade89` |
| `test_kahler_schur_ptkrein_r5.py` | 533 | `5d92ebf98e347f35ede105fb3901fd95dfadcff2d796a1c5ed32e18d4da8ce5b` |

(This receipt is excluded from its own manifest.)
