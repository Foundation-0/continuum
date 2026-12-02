# Verification Receipt: `ContinuumCore` (`Tier-0 Pure-Init` $\hookrightarrow$ Isolated `Tier-1` Spec)

- **License:** `Apache-2.0` (`SPDX-License-Identifier: Apache-2.0`; 100% clean-room `The ContinuumCore Authors`, zero code copied from external repositories)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`core/lake-manifest.json` has `"packages": []`, zero external requires, zero Mathlib)
- **Axiom Profile (`core/VerifyAxioms.lean`):** `444 / 444` public declarations live-audited (`213` `RatQ` + `122` `ConstructiveReal` + `18` `SinEnclosure` + `91` `ContinuumBridge`):
  - `40` declarations depend on **no axioms (`[]`)**
  - `18` declarations depend only on **`[propext]`**
  - `1` declaration depends only on **`[Quot.sound]`**
  - `385` declarations depend only on **`[propext, Quot.sound]`**
  - **`0`** `Classical.choice`, **`0`** `sorryAx`, **`0`** `Lean.ofReduceBool`, **`0`** `Lean.ofReduceNat`, **`0`** `Lean.trustCompiler`, **`0`** custom axioms
- **Exact-$\mathbb{Q}$ Oracle (`core/verify_continuum_core.py` -> imports `core/continuum_core_gate.py`):** `3x -I` byte-identical PASS (`-I -B`, `-I -O -B`, `-I -B -W error`, `stdout_sha256: fa11832abcd22cdfc97e435051a4490194f2603a6466ce151c574221eb17473b`), `0` floats, `0` bare `assert`s, `14 / 14` domain-valid adversarial negative controls caught with exact semantic error codes, isolated live Lean 4.36.0 build + `444 / 444` exact declaration name-set audit
- **Trust-Core Mutation Hardening (`core/continuum_core_gate.py`):** Uncapped `mutate --max-mutants 0` via `core/test_continuum_core_gate.py` = **`176 / 176` (`100.0%`, `0` survivors)**; `3x -I` `PASS`
- **Static Lean + Hygiene Audit:** `PASS` (`0` Lean findings across `6` files, `0` leaks, `0` bare asserts, `0` syntax/JSON errors, `0` `.lake/` or `__pycache__` directories, `0` binaries)

---

## 1. Two-Tier Architecture & Scope Boundaries

Every result below strictly separates machine-checked pure-`Init` Lean `4.36.0` kernel theorems in `core/` from zero-shared-code exact-$\mathbb{Q}$ Python oracle checks, and isolates `analytic-bridge/` as a **specification-only** Tier-1 companion pending pinned Mathlib `v4.36.0` activation. All classical mathematical prior art is cited explicitly as background literature.

### 1.1 `core/ContinuumCore/RatQ.lean` — Canonical Constructive Ordered Field $\mathbb{Q}$ (`213` Public Declarations)

- **Prior Art:** Standard quotient construction of $\mathbb{Q}$ over $\mathbb{Z} \times \mathbb{N}_{>0}$, Bishop's constructive epsilon-squeeze, and Bernoulli's inequality.
- **Constructive Formalization:** Quotient field `ContinuumCore.RatQ` (`⊆ [propext, Quot.sound]`) with constructive `Bool`-lifted `DecidableEq`, `DecidableLE`, `DecidableLT`, exact field/order/abs/min/max/power/sum laws, computable `ceilNat` with invariance proof `PreRat.ceilNat_resp`, constructive Bishop squeeze `le_of_forall_add_invNat`, and `bernoulli_ineq`.

### 1.2 `core/ContinuumCore/ConstructiveReal.lean` (`122` Public Declarations) & `core/ContinuumCore/SinEnclosure.lean` (`18` Public Declarations)

- **Prior Art:** Moore interval arithmetic, Bishop modulated regular Cauchy reals (1967), Madhava–Gregory–Leibniz arctangent and sine Maclaurin series, Machin's formula $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ (1706), Archimedes' bracket $223/71 < \pi < 22/7$, Euler–Steklov asymptotic $\frac{2}{N^2\sin^2(\pi d/N)} \to \frac{2}{\pi^2 d^2}$, and geometric-series Schur recurrences.
- **Verified Pure-`Init` Deliverables:**
  - **`RatInterval`:** Exact rational intervals with soundness proofs `iadd_sound`, `ineg_sound`, `isub_sound`, `iscalePos_sound`, 4-corner `imul_sound`, positive-domain `iinv_sound` / `idiv_sound`, sign-aware `isq_sound` / `isq_nonneg`, and `midpoint_mem`.
  - **`RegReal` & `CReal`:** Modulated Bishop regular reals (`|approx m - approx n| <= 1/(m+1) + 1/(n+1)`) with constructive equivalence transitivity (`equiv_trans` via `equiv_of_forall_eps`), computable `neg`, `add`, `sub`, uniform bound `boundNat`, computable `mul`, and quotient `CReal := Quot RegReal.equiv` (`add_comm`, `add_zero`, `add_neg_cancel`, `mul_comm`).
  - **`NestedTower` & Machin Rational Interval Tower:** `NestedTower.toRegReal` + `toRegReal_equiv_hi`; exact nested alternating-series `arctanInterval` and `piMachinInterval` with proved nesting (`piMachinInterval_nested`), shrinkage rate `(piMachinInterval (n + 1)).width <= 1/(n+1)` (`piMachinInterval_rate`), kernel-certified Archimedes bounds `223/71 < (piMachinInterval 2).lo` and `(piMachinInterval 2).hi < 22/7` (`piMachin_nested_and_archimedes`), and 5-decimal-digit bracket `314159/100000 < lo, hi < 31416/10000` (`piMachin_five_digits`), yielding `piMachinTower` and `piCReal`. *Scope note:* "pi" here denotes the Machin rational interval tower; equivalence with real $\pi$ is classical prior art deferred to Tier-1 `AnalyticBridge.SteklovRealBridge.piCReal_toReal_eq_real_pi`.
  - **Constructive Sine & Steklov Coupling Enclosure (`SinEnclosure.lean` + `ConstructiveReal.lean`):** Defines `altSum`, `sinTerm`, Maclaurin partial sum `sinPartial`, and Bishop-regular `sinReg`, proves `altSum_bracket`, `altSum_cauchy`, `sinPartial_bracket` ($x - x^3/6 \le S_{n+2}(x) \le x - x^3/6 + x^5/120$ for $0 \le x, x^2 \le 1$), and `sinPartial_sq_sandwich_hyps` (discharging all hypotheses of `steklov_defect_ratio_sandwich`). Defines `steklovCouplingAt d N p n = 2 / (N^2 * S_n(p d / N)^2)` and proves **`steklovCouplingAt_mem`** (for every $p$ in `piMachinTower.iv k` and $n \ge 0$, `steklovCouplingAt d N p (n + 2)` lies inside `steklovCouplingInterval d N k`), **`steklov_continuum_limit_constructive`**, **`steklov_interval_converges_to_rieszCReal`**, and **`steklov_coupling_converges_constructive`** with explicit computable modulus `steklovModulus d eps = max (4 * d) (ceilNat (4 / eps) + 1)`.
  - **Schur Recurrence Limit & Pinch Divergence:** Proves `schurRes_cleared_closed_form`, `schurRes_subcritical_limit_gap`, and `bruhat_tits_resistance_limit_constructive` ($R_L(p,\rho) \to \frac{p}{p-\rho}$ for $0 \le \rho < p, p \ge 2$) with explicit Bernoulli modulus `bruhatModulus`, paired with `bruhat_tits_critical_diverges` ($\rho \ge p \implies \neg\exists M, \forall L, R_L \le M$). *Scope note:* $R_L(p,\rho)$ is the rational Schur recurrence; physical effective-resistance correspondence is external prior art.

### 1.3 `core/ContinuumCore/ContinuumBridge.lean` — Unified `ContinuumTower`, Formal Firewall Model & Structural Theorems (`91` Public Declarations)

- **Projective Tower Interface & Semantic Non-Vacuity:** 7-tag `ObserverCategory`, 4-tag `LimitRegime`, `RegimeCertificate` (carrying explicit machine-checked constancy, convergence, unboundedness, or irrational-quadratic-bracket proofs for each regime), `ContinuumTower`, `tower_limit_unique`, `tower_target_width_vanishes`, `observerCategory_disjoint`, `certifiedFixedPointTower`, `steklovRieszTower_distinct_trajectories` (nontrivial coherent trajectories), `regime_holds_along`, and `all_categories_and_regimes_inhabited`.
- **Two-Tier Firewall Formal Model:** `AxiomTier` lattice (`Tier0_PureConstructive < Tier1_Classical < Rejected_Unsound`), `classifyProfile_tier0_iff`, `classifyProfile_not_rejected_iff`, `tier_conflation_rejected`, `ValidImportChain`, `firewall_transitive_closure`, `ImportGraph.tier0_closed`, `coreModuleNames`, `coreImportTable`, `coreImportGraph_closed`, `coreImportGraph_edges_allowed`, and `core_root_reachable_tier0`. *Scope note:* `ImportGraph` is a formal model of the import policy; actual source-file `import` lines and Lake packages are verified mechanically against `coreModuleNames` / `coreImportTable` by `core/continuum_core_gate.py`.
- **Exact Algebraic Obstructions, Plücker SOS & Multi-Step Markov Lumpability:**
  - `n10_golden_no_rational_root` ($x^2 - x - 1 \neq 0$ over $\mathbb{Q}$), `v120_icosahedral_no_rational_root` ($4x^2 - 2x - 1 \neq 0$ over $\mathbb{Q}$), `steklovN10ObstructionTower`, `zenerDnTower`, `d4_fourth_moment_isotropic`, `fourDesignFixedPointTower`, `PiDichotomyClass`, `piDichotomy_exhaustive`.
  - `kreinForm_boostIter`, `kreinRealTower`, `kahler_lagrange_plucker_sos_2d`, `kahlerPluckerDefect_zero`, `kahlerPTKreinTower`.
  - `bruhatTitsSubcriticalTower`, `bruhatTitsPinchTower`, `bruhatTitsPinchTower_no_limit`, `strassenOperationalTower`.
  - **Multi-step Kemeny–Snell Lumpability:** `IsLumpable2`, `lumpable_step_commutes`, **`two_block_markov_lumpability_exact`** (proved by induction on `k` for ALL $k \in \mathbb{N}$), `exampleLumpableChain_lumpable`, `lumpDefect_zero`, and `boltzmannLumpabilityTower`.

### 1.4 Strictly Isolated `analytic-bridge/` Tier-1 Spec (Zero Leak Into `core/`)

- Contains ONLY specification and manifest artifacts: `lean-toolchain`, `TIER1_MANIFEST.json` (`continuum_core.lean_tier_manifest.v1`, `"lifecycle_stage": "SPEC_ONLY_PENDING_PINNED_MATHLIB_BUILD"`, `pinned_revisions.mathlib = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`), `lakefile.toml.spec` (40-hex commit rev matching `TIER1_MANIFEST.json`), `README.md`, and `BRIDGE_SPEC.md`.
- **Strict Scope Boundary:** No Mathlib package is downloaded or compiled in this directory; `analytic-bridge/` contains zero `.lean` files and zero back-references exist anywhere inside `core/`.

---

## 2. Live Verification Commands & Results

1. **Isolated Tier-0 Lean Build (`lake build` inside clean temporary directory):** `PASS` (`12 / 12` jobs, `0` errors, `0` warnings, `"packages": []`, zero `.lake/` left in `core/`).
2. **Live Axiom Sweep (`lake env lean VerifyAxioms.lean` inside clean temporary directory):** `PASS` — `444 / 444` declarations audited (`40 [] + 18 [propext] + 1 [Quot.sound] + 385 [propext, Quot.sound]`), `0` forbidden axioms, `0` stderr.
3. **Single-Source-of-Truth Exact-$\mathbb{Q}$ Oracle (`3x -I`):**
   - `python3 -I -B core/verify_continuum_core.py` $\to$ `RC=0` (`PASS`)
   - `python3 -I -O -B core/verify_continuum_core.py` $\to$ `RC=0` (`PASS`)
   - `python3 -I -B -W error core/verify_continuum_core.py` $\to$ `RC=0` (`PASS`)
   - Byte-identical stdout across all 3 modes (`sha256: fa11832abcd22cdfc97e435051a4490194f2603a6466ce151c574221eb17473b`); `225` interval pairs + `RegReal` regularity checks, `7` Machin $\pi$ levels (`k=2` Archimedes + 5 digits; `k=6` 17 exact digits), `15` `sinPartial_bracket` + `18` Steklov sandwich + `80` modulus checks (`k=2,3,4` + `k >= N0`) + `324` `steklovCouplingAt_mem` checks, `20` subcritical + `40` pinch checks, `328` obstruction grid points + `64` Plücker SOS tuples + `8`-step Markov lumpability + `24` $D_4$ roots + `6` Krein boost steps, exact `444`-decl static & live Lean verification + import-graph parity, and `14 / 14` adversarial negative controls caught.
4. **Uncapped Trust-Core Mutation Gate (`core/continuum_core_gate.py` via `core/test_continuum_core_gate.py`):**
   - `mutate --max-mutants 0` $\to$ **`PASS` (`176 / 176` killed, `0` survivors, `100.0%`)**; `test_continuum_core_gate.py` `3x -I` `PASS`.
5. **Static Lean & Hygiene Audit (`audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import ContinuumCore`):**
   - **`PASS`** (`files_scanned: 20`, `lean_files_checked: 6`, `lean_findings_count: 0`, `safety_findings_count: 0`, `leak_count: 0`, `bare_assert_count: 0`, `syntax_error_count: 0`, `json_error_count: 0`, `crlf_count: 0`, `pycache_count: 0`, `symlink_count: 0`).

---

## 3. File Manifest & SHA-256 Checksums

| Relative Path | Lines | SHA-256 |
| :--- | ---: | :--- |
| `LICENSE` | 201 | `e8864336f32867f1800455e589bc37cfdd497abb552990609b2d2edb9d8e6582` |
| `README.md` | 39 | `5048e267397e3a3460a8265a96a804f7c1e2ab161ea35254505884d67e343bf5` |
| `analytic-bridge/BRIDGE_SPEC.md` | 119 | `8cd4550c2e59da015a24ab0f3c9183c7df3b0d5160459ee0c6a7caf53b6ded82` |
| `analytic-bridge/README.md` | 28 | `eee1d26e47331252e44679f09d72dc720758754e2e38855da5e15ea1ff0f6eb4` |
| `analytic-bridge/TIER1_MANIFEST.json` | 57 | `0e230419b0f4a47c44851f3754acabd28c98761a56896455bd6d6f4f245437c0` |
| `analytic-bridge/lakefile.toml.spec` | 23 | `e64293d44bff7f42871c23408a6a94807fcab01ee7d786f6445448b12bc50563` |
| `analytic-bridge/lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `core/ContinuumCore.lean` | 6 | `37f8a7debfd0400c535838728d3f92d32a1034c8e7086f8471a2838d18d932be` |
| `core/ContinuumCore/ConstructiveReal.lean` | 1877 | `5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0` |
| `core/ContinuumCore/ContinuumBridge.lean` | 1320 | `a872dd097de500836124d233452419512c8cac9a0efff75dea1c0e7c7c2036cc` |
| `core/ContinuumCore/RatQ.lean` | 1618 | `3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143` |
| `core/ContinuumCore/SinEnclosure.lean` | 487 | `a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e` |
| `core/VerifyAxioms.lean` | 464 | `2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195` |
| `core/continuum_core_gate.py` | 677 | `e241c451723a374d7f31a6bbdb663ef2dcb8ea440948d6dec086e635325e1d22` |
| `core/lake-manifest.json` | 6 | `5411bb03a60e43a287235d2c81cfa4b176900478ddfd0d7a69f4af16141ebe97` |
| `core/lakefile.toml` | 7 | `06cdcdf94378cc74ca6fc1fcf55e37602e0d029b52d6d56de3ab4e79d9ca592f` |
| `core/lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `core/test_continuum_core_gate.py` | 512 | `7bb3e8eff772b2182085cbf91dc761c06068ec46748c1f9123a66018872de3d3` |
| `core/verify_continuum_core.py` | 670 | `a75c0e6e7b3e18efd9e7f2c9e8ce335ab3725a146f468bfd97f8b33d86b56daa` |
