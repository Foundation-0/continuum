# Verification Receipt: `LatticeIsotropy` + `SchurLatticeUpgrade`

- **Toolchain:** `leanprover/lean4:v4.36.0` (Pure-`Init`, `"packages": []` in `lake-manifest.json`, zero Mathlib, zero external Lake downloads)
- **Workspace Hygiene:** `0` `.lake/`, `0` `__pycache__/`, `0` `.pyc`/`.olean`/`.ilean`/ELF binaries, `0` symlinks, `0` CRLF bytes, `0` host-path leaks
- **Live Audited Public Declarations:** **`639`** total (`449` `LatticeIsotropy` [`259` theorems + `190` defs/types] + `190` `SchurLatticeUpgrade` [`153` theorems + `37` defs/types])
- **Upstream Read-Only Mirrors (`deps/`):** `16` files (`TrigCReal` `9` files + `SchurSteklov` `7` files), SHA-256 pinned and excluded from the `639` count.

---

## 1. Live Axiom Ledger (`lake build` + `lake env lean VerifyAxioms.lean` in Isolated `/tmp`)

- **Build:** `lake build` (`55/55` jobs, `RC=0`, `0` errors, `0` warnings)
- **Axiom Enforcement:** `lake env lean VerifyAxioms.lean` (`RC=0`, `0` diagnostics, `639/639` exact 1-to-1 bijection with exported public declarations; permitted axioms strictly `<= {propext, Quot.sound}`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`**):
  - **`LatticeIsotropy` (`449` public decls; `259` theorems):** `247` `[]`, `40` `[propext]`, `1` `[Quot.sound]`, `161` `[propext, Quot.sound]`.
  - **`SchurLatticeUpgrade` (`190` public decls; `153` theorems):** `1` `[propext]`, `189` `[propext, Quot.sound]`.

---

## 2. Exact-Arithmetic Python Verifier & Negative-Control Results

- **Self-Audit (`verify_lattice_isotropy.py` + `test_lattice_isotropy.py`):** `0` floats, `0` true-division `/` operators, `0` bare `assert`s, `0` float/network/unsafe imports, `0` duplicate definitions, `0` host-path leaks.
- **Part A ($V_{120}$ / $V_{600}$ Geometry & Algebraic Obstructions):**
  - `120` distinct vertices of $2V_{120}$ (`norm^2 = 4`, kissing degree `12`, nearest-neighbor dot $\le 2\phi$); `600` regular tetrahedral cells ($\cos^2 = (2+3\phi)/8$, exact Voronoi optimality with `4` ties each); `600` dual vertices set-equal to the 8-orbit construction (`24+64+64+64+96+96+96+96`); `120` regular dodecahedral cells (`20` vertices, cubic, `12` pentagons, uniform membership `4`); algebraic $\pi/6$ duality identities; primitive non-monic quadratics $4y^2 \pm 2y - 11$ with finite denominator spot-check $q = 1..30$ (all-$q$ proved in Lean).
- **Part B (Fourth-Moment Balance & Zener Isotropy):**
  - Concrete $D_n$ ($n = 3..10$, all-$n$ concrete `dnRootList n` moment bridge + degrees 1–4 proved in Lean; isotropic iff $n = 4$), $2V_{120}$ ($\alpha = 240, \beta = 80$, directional degrees 1–4 proved in Lean), $2E_8$ (`240` distinct vectors, `twoE8Shell_nodup`, combined `e8_odd_moment_zero`, directional degrees 1–4 proved in Lean, $\alpha = 576, \beta = 192$), extended binary Golay code $G_{24}$ (`4,096` words, `759` octads, $\lambda_1 = 253, \lambda_2 = 77$), and explicit enumeration of all `196,560` Conway-Sloane minimal vectors of $\sqrt{8}\Lambda_{24}$ ($\|\cdot\|^2 = 32$, $\alpha = 967{,}680 = 3 \times 322{,}560 = 3\beta$, sign-flip invariance proved across all `1,059` unsigned classes and `17,250` odd monomials, plus direct summation on `3` representative odd monomials).
- **Part C ($V_{720} = V_{120} \cup V_{600}$ $H_4$ Chamber Covering & Angle Enclosure):**
  - $H_4$ simple roots and Cartan Gram matrix, reflection closure of both $V_{120}$ and $V_{600}$, chamber ray Voronoi optimality (tie counts `[1, 20, 2, 5, 3, 2, 4, 1]`), entrywise nonnegative certificates $M^{(0)}$ (`4 x 4`) and $M^{(3)}$ (`6 x 6`) tight at $W_1$, `255` finite chamber samples (all-chamber $\mathbb{Z}[\phi, \sqrt{2}]_{\ge 0}$ bound + nonnegative winning inner products proved in Lean), annihilating primitive quartic $151t^4 + 582t^3 + 89t^2 - 1822t - 1759 = 0$, mod-151 residue spot-check $q = 1..24$ (all-$q$ proved in Lean), and Machin/Taylor alternating-series angle enclosure $\theta_{\mathrm{cov}}(V_{720}) \in (13.8922784356^\circ, 13.8922784357^\circ)$ with in-code decreasing-term and positive-cosine checks.
- **Negative Controls & Pytest Suite:** `14/14` top-level negative controls rejected with exact codes; `5/5` zero-arg `pytest` test groups passing (`0` warnings, `0` dead setups, explicit guard isolation on `CERT_M3_NEGATIVE`, live subprocess coverage of `default_run_cmd`, real `build_leech_min_vectors` negative paths).
- **3x `-I` Live Determinism Parity (`--check --test` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`):** All 3 runs exit `RC=0` with byte-identical stdout (`sha256 = 2bfa2cd0be128235dd7774294b62ef39e14020017377fc4e24ebec07ffdf1d6a`).

---

## 3. Hardening & Scope Alignment Summary

| Scope | Verification / Design Guarantee |
| :--- | :--- |
| Algebraic vs. real/global theorem naming | `LatticeIsotropy` theorem names explicitly reflect their exact algebraic/finite-chamber scope (`v720_chamber_cone_covering_bound`, `v720_cov_double_annihilating_quartic`, `v120_v600_algebraic_complementarity_identities`, `v120_packing_vs_covering_chebyshev_obstruction`, `v120_covering_gap_and_annihilating_quad_exact`, `v120_single_circumcenter_voronoi_optimality`, `partC_v720_chamber_tight_and_chebyshev_obstruction`), aligned in lockstep with `SchurLatticeUpgrade/LatticeUpgrade.lean`. |
| Non-degenerate Zener & moment-balance predicates | `FourthMomentBalance` requires `1 <= n`, `0 < S_card`, `0 < R2`, `0 < beta`; `zenerNum`/`zenerDen` make the Cauchy-Born Zener ratio explicit, `zener_balance_iff_moment_proportions` captures moment-ratio equivalence, and `cauchy_born_zener_eq_one_iff` excludes `0/0`. |
| `E_8` nodup/odd-moment & Leech scope | `twoE8Shell_nodup`, combined `e8_odd_moment_zero`, `e8_shell_moments`, `e8_quartic_isotropic`, and `e8_degrees_1_2_3` are proved directly in Lean; Leech and combined Part B theorems (`leech24_conway_sloane_shape_eval_from_golay`, `partB_shell_balance_and_finite_checks`) state their exact algebraic/finite-shell hypotheses. |
| Axiom enforcement, `V720` shell, & all-$n$ `D_n`/`V120` | `VerifyAxioms.lean` enforces `#print axioms` live on all `639` exported public declarations and `--static-lean` explicitly reports `STATIC_SKIPPED_AXIOM_EXECUTION`; `v720S2` (`v720S2_card_nodup_and_norm`) and `v720_chamber_cone_dots_nonneg` strengthen Part C; `shellMoment4_dnRootList`, `dn_shell_moments_all_n`, `dn_quartic_sum_exact`, `dn_degrees_1_2_3`, `v120_degrees_1_2_3`, and `v120_quartic_isotropic` close all-$n$ `D_n` and `V120` directional moment identities. |
| Exact-arithmetic verifier, angle enclosure, & test suite | Includes in-code alternating-series/Machin/positive-cosine checks, explicit Golay weight-4 absence check (with no dead Leech `n4` branch), strict `zvec` integrality and vector-length validation, exported `ZPhi`/`ZPhiSqrt2` `conj`/`norm` homomorphisms, explicit `CERT_M3_NEGATIVE` guard isolation, and `5/5` zero-arg `pytest` test groups covering real `build_leech_min_vectors` and live `default_run_cmd` paths. |

---

## 4. File SHA-256 Manifest (`35` Source/Config/Doc Files, Excluding This Receipt)

| File | Lines | SHA-256 |
| :--- | ---: | :--- |
| `ATTRIBUTION.md` | 30 | `587945355a801d30422ab75a488d9ab0d54b788a48cd8fdc4b17e82388c8baf0` |
| `LICENSE` | 21 | `b92d58f45d310566a03fb0d3a8fcd020725e23de8bd5d7604d3f4606007c2f0b` |
| `README.md` | 51 | `b1027b0d9157740298d1de2121b591e63799f76da29aeb51f777097a5cdb2709` |
| `lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | 21 | `9d720ed57d0bb11e89da836b1a8f2a326495428a16b52ea2a394846bc9568a20` |
| `lake-manifest.json` | 6 | `dcd5ccaf164c87f2faedc66a978af954e3b0cbddb88d2070e59c85c31ba5e0a1` |
| `LatticeIsotropy.lean` | 6 | `586bf39cbf2ba4f21e41d58205bfd887f73b3340362ee6f9066befcf5cc2715f` |
| `LatticeIsotropy/ZPhi.lean` | 1678 | `5ba4af824355290bd071a5c261ffdea426e1cf0d59a7b3bb03477c54c4db71f1` |
| `LatticeIsotropy/ChebyshevObstruction.lean` | 1045 | `0a09743ccc07544b46f416177cae8dc5e67f843c8893bdcd835ac1495a2c4e64` |
| `LatticeIsotropy/V120Geometry.lean` | 808 | `5cc8096e75ab23acc20c8ea7fad0ec54fae8d39f49a3cd84d0b541775e05d908` |
| `LatticeIsotropy/FourDesignIsotropy.lean` | 2923 | `d11f1400d653f77e9a8b2b8336127a0baa263d2f272a10ab071bce306035f508` |
| `LatticeIsotropy/V720Covering.lean` | 988 | `33377eb6fb596631072a451a9ced8c85ac5ee7037453a2ee10319df35f76a1e8` |
| `SchurLatticeUpgrade.lean` | 12 | `b167f7cf8a56ed0716a3b3396d0ee67baa0ae4e4d24db243954bf14ec0a0f90d` |
| `SchurLatticeUpgrade/CRealComplexCore.lean` | 1589 | `a2337ac55de3c42d8542a5cf7bf69870b8f099addb93bcc82f47edfb05551584` |
| `SchurLatticeUpgrade/SchurUpgrade.lean` | 2958 | `463b7f9c7853431ebecc78372188686552c0600f4075c8a516220abf26e5eacf` |
| `SchurLatticeUpgrade/LatticeUpgrade.lean` | 1854 | `3c84acc77a5455d3575b75a25e8cca10f8f711a2cd1ac8d05cb8d47a0a254b2a` |
| `VerifyAxioms.lean` | 670 | `9687ab1845d416cfe7be2ce30f3ed9f5417aa84bb6874dcc85d75973d2fa0b8c` |
| `verify_lattice_isotropy.py` | 1814 | `cbf9caef1e7836fff1dd1403aa9aabd222742900daa4262a6f2b8c12c1e4a321` |
| `test_lattice_isotropy.py` | 492 | `9eb9dfae5fc2632f28e402a37d9e17a6329caaf6f1dde5ba99b07e0ac955af6b` |
| `deps/trig-creal/TrigCReal.lean` | 8 | `55fcf3d58945df4c1ab0a81813083ffa61b86a6e7eef4bf507e5ee6d51a55e19` |
| `deps/trig-creal/TrigCReal/RatQ.lean` | 1369 | `837fcc99cb7a2012507dd07aeb8fb23f971efe122cd6ca4de23ed46813e9d51c` |
| `deps/trig-creal/TrigCReal/ConstructiveReal.lean` | 1203 | `a84cbd6cbcde6bfc936b2b72ce5c851629e5c307e7ff631a3652759486fd7824` |
| `deps/trig-creal/TrigCReal/TrigSeries.lean` | 2881 | `b3e88281ab2e22e32c899634b2ae1a20773e391d1dea586f3815c5fd3b8182c4` |
| `deps/trig-creal/TrigCReal/SqrtCReal.lean` | 1500 | `76d409a88950c33dc4187642e181af124a9e05c538a25b61b95e67dbefc85037` |
| `deps/trig-creal/TrigCReal/ChebyshevNiven.lean` | 1617 | `e0ec1131aa64949166734e1ba558f9d037479c7420f72dae39c0e5039b6efc9e` |
| `deps/trig-creal/TrigCReal/UniversalArccos.lean` | 2220 | `fd76abc7aed9da2171cd4380044d17e2f8490624f75456e6b28f19a4efea899f` |
| `deps/trig-creal/TrigCReal/AlgebraicBridge.lean` | 2144 | `631988520da761b15fd407181f394dd44545c37cff64ed0e78cd7763d79c5bf2` |
| `deps/trig-creal/TrigCReal/RationalControls.lean` | 579 | `44905345e70b71859a30e8916a4c50a5ec165ba2fbbbaca71323f37b5ffa230c` |
| `deps/schur-steklov-galois/SchurSteklov.lean` | 11 | `54539d3c3e79032c54538dc45cd448b58f5fe448da7b825413450c560ce7bc6b` |
| `deps/schur-steklov-galois/SchurSteklov/PolyIdentity.lean` | 1858 | `efc15d20f11e3bf4582b705514e2c5964253bd59adb40f11c3207f8675182d0c` |
| `deps/schur-steklov-galois/SchurSteklov/AquariusA2.lean` | 390 | `e593662db8f8ccb988558c90c99aa499e85c1bf596cff9ac8ec2c24c97afa259` |
| `deps/schur-steklov-galois/SchurSteklov/TaylorJet7A12.lean` | 3112 | `8e77d4ebb804f0dec3f74a8b55e4e009b4b6f0482d4c40e85e45fe9ff52334c7` |
| `deps/schur-steklov-galois/SchurSteklov/GaloisDescent.lean` | 1311 | `24d4d08fa4b55eb23053ebf9f81c45d97ad60248c52f38003723fa22f5315368` |
| `deps/schur-steklov-galois/SchurSteklov/ConcreteRings.lean` | 1133 | `42535cd1567e0d3b412e6ff89a783e81f8a041d5feabf2844d07f7268a0b4e03` |
| `deps/schur-steklov-galois/SchurSteklov/SteklovEnvelope.lean` | 1172 | `de191123f4dc86e7de6a429a03e3ed69b44776057de4ca43865303b940aea4f7` |
