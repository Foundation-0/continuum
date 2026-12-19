# LatticeIsotropy + SchurLatticeUpgrade: Pure-`Init` Lean 4.36.0 Formalization

Unified, self-contained pure-`Init` Lean `4.36.0` package (zero Mathlib, zero external Lake packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`, zero `sorryAx`) comprising **639** public declarations audited by `VerifyAxioms.lean` and built by CI ([`verify-lattice-isotropy-upgrade.yml`](../../.github/workflows/verify-lattice-isotropy-upgrade.yml)) across two libraries:

- **`LatticeIsotropy` (`449` public declarations; `259` theorems):** Algebraic $V_{120}/V_{600}/V_{720}$ geometry in $\mathbb{Z}[\phi]$ and $\mathbb{Z}[\phi, \sqrt{2}]$, non-degenerate fourth-moment Cauchy-Born Zener isotropy across all $D_n$ ($n \ge 3$), $2V_{120}$, $2E_8$, and $G_{24}$-parametrized Leech shape formulas, entrywise-nonnegative $H_4$ chamber covering certificates, and Chebyshev/mod-151 algebraic obstructions.
- **`SchurLatticeUpgrade` (`190` public declarations; `153` theorems):** Unconditional constructive real (`TrigCReal.CReal`) analytic upgrades discharging all transcendental $\pi$, $\cos$, $\sin$, $\arccos$, and Niven irrationality bridges for both `SchurSteklov` (Steklov-Schur Galois descent, concrete cyclotomic rings $N \in \{2,4,6,8,10,12\}$, Archimedes/Basel envelopes) and `LatticeIsotropy` ($\theta_{\mathrm{pack}}(V_{120}) = \pi/10$, $\theta_{\mathrm{cov}}(V_{120}) + \theta_{\mathrm{pack}}(V_{600}) = \pi/6$, $\theta_{\mathrm{cov}}(V_{120})/\pi \notin \mathbb{Q}$, $\theta_{\mathrm{pack}}(V_{600})/\pi \notin \mathbb{Q}$, $\theta_{\mathrm{cov}}(V_{720})/\pi \notin \mathbb{Q}$, and `CReal` chamber covering bounds).

Pristine read-only mirrors of the published pure-`Init` upstream libraries `TrigCReal` (`deps/trig-creal/`) and `SchurSteklov` (`deps/schur-steklov-galois/`) are bundled strictly as SHA-256-pinned local source dependencies (`[[lean_lib]]` with `srcDir`) and are excluded from the 639-declaration total.

## Overview of Modules

| Module | Scope | Public Decls (Theorems) |
| :--- | :--- | ---: |
| [`LatticeIsotropy/ZPhi.lean`](LatticeIsotropy/ZPhi.lean) | Constructive ordered integral domains $\mathbb{Z}[\phi]$ (`ZPhi`) and $\mathbb{Z}[\phi, \sqrt{2}]$ (`ZPhiSqrt2`) with exported `conj`/`norm` homomorphisms (`conj_add`, `conj_mul`, `mul_conj`, `norm_mul`) and 4D vector spaces `Vec4ZPhi`, `Vec4S2`. | 181 (132) |
| [`LatticeIsotropy/ChebyshevObstruction.lean`](LatticeIsotropy/ChebyshevObstruction.lean) | Monic Chebyshev polynomials $C_n$, Gauss-Lemma content obstruction for primitive non-monic quadratics, $\mathbb{Z}[\phi]/(2) \cong \mathbb{F}_4$ unit obstruction, $\mathbb{Z}/151\mathbb{Z}$ ring homomorphism $\psi_{151}$, and the annihilating primitive quartic `v720_cov_double_annihilating_quartic`. | 50 (27) |
| [`LatticeIsotropy/V120Geometry.lean`](LatticeIsotropy/V120Geometry.lean) | Exact 120-vertex $2V_{120} \subset \mathbb{Z}[\phi]^4$ (`Nodup`), binary icosahedral group $2I$ orthogonal transitivity, kissing degree $12$, packing Chebyshev identities, single regular tetrahedral cell circumcenter witness (`v120_single_circumcenter_voronoi_optimality`), algebraic complementarity identities (`v120_v600_algebraic_complementarity_identities`), and packing-vs-covering Chebyshev obstruction (`v120_packing_vs_covering_chebyshev_obstruction`). | 36 (16) |
| [`LatticeIsotropy/FourDesignIsotropy.lean`](LatticeIsotropy/FourDesignIsotropy.lean) | Non-degenerate `FourthMomentBalance` (`beta > 0`, excluding `0/0`) and cleared Zener ratio (`zenerNum`/`zenerDen`), explicit finite-shell quartic bridge (`shell_quartic_sum`), all-$n$ concrete `dnRootList n` moment-tensor bridge (`shellMoment4_dnRootList`, `dn_shell_moments_all_n`, `dn_quartic_sum_exact`, degrees 1–3), explicit directional 4-design degrees 1–4 for $2V_{120}$ and $2E_8$ (with `twoE8Shell_nodup` and combined `e8_odd_moment_zero`), and $G_{24}$ ($\lambda_1=253, \lambda_2=77$) Conway-Sloane shape evaluation (`leech24_conway_sloane_shape_eval_from_golay`). | 106 (51) |
| [`LatticeIsotropy/V720Covering.lean`](LatticeIsotropy/V720Covering.lean) | Exact $H_4$ simple roots, reflection preservation & involutivity on $V_{120}$, duplicate-free 8-orbit 600-vertex $V_{600}$ (`24+64+64+64+96+96+96+96`), combined 720-vertex `v720S2` (`v720S2_card_nodup_and_norm`), fundamental chamber Voronoi optimality, entrywise nonnegative certificate matrices $M^{(0)}$ ($4\times 4$) and $M^{(3)}$ ($6\times 6$), chamber cone covering bound with explicit nonnegative winning inner products (`v720_chamber_cone_covering_bound`), tight bisector witness $W_1$, and mod-151 Chebyshev obstruction. | 76 (33) |
| [`SchurLatticeUpgrade/CRealComplexCore.lean`](SchurLatticeUpgrade/CRealComplexCore.lean) | Constructive `CReal` reciprocal `crealInvPos`, continuity-lifted `sinCReal` Taylor sandwiches and lower bounds on $(0, \pi)$, and constructive complex ring `CComplex` with De Moivre's theorem. | 64 (49) |
| [`SchurLatticeUpgrade/SchurUpgrade.lean`](SchurLatticeUpgrade/SchurUpgrade.lean) | Unconditional `CReal` upgrades of `SchurSteklov.GaloisDescent` (10 theorems), `SchurSteklov.ConcreteRings` (10 theorems, including constructive irrationality of $S_{10}(0,1)$), and `SchurSteklov.SteklovEnvelope` (8 theorems via Archimedes $\pi$ brackets). | 70 (57) |
| [`SchurLatticeUpgrade/LatticeUpgrade.lean`](SchurLatticeUpgrade/LatticeUpgrade.lean) | Injective order-preserving embeddings of `ZPhi` and `ZPhiSqrt2` into `CReal`, exact `arccosCReal` angles, unconditional $\theta_{\mathrm{cov}}(V_{120}) + \theta_{\mathrm{pack}}(V_{600}) = \pi/6$, unconditional Niven irrationality ($\neg\mathrm{IsRealPiRational}$), and `CReal` lifting of the $V_{720}$ chamber cone covering bound and tightness. | 56 (47) |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Exhaustive `#print axioms` audit across all 639 public declarations (`<= [propext, Quot.sound]`, enforced live by `verify_lattice_isotropy.py`). | 639 audited |

## Honest Scope Boundaries

- **Algebraic Layer vs. Constructive Real Layer:** `LatticeIsotropy` is purely algebraic over `Int`, `Z[phi]`, and `Z[phi, sqrt(2)]` (certifying Chebyshev/mod-151 obstructions and annihilating polynomials without claiming irreducibility of the quartic in Lean). `SchurLatticeUpgrade.LatticeUpgrade` discharges the constructive `CReal` $\pi$, $\cos$, $\arccos$, complementarity, and Niven $\theta/\pi \notin \mathbb{Q}$ theorems unconditionally inside pure-`Init` Lean `4.36.0`.
- **Single-Cell vs. Global $S^3$ Tiling:** In `V120Geometry.lean`, Lean proves single-circumcenter Voronoi optimality over all 120 vertices of $2V_{120}$; [`verify_lattice_isotropy.py`](verify_lattice_isotropy.py) verifies all 600 tetrahedral $K_4$-cliques of $V_{120}$ and all 120 dodecahedral cells of $V_{600}$, while global $S^3$ Coxeter tiling rests on classical polytope geometry (Coxeter 1948/1973). Likewise, `v720_chamber_cone_covering_bound` certifies all $\mathbb{Z}[\phi, \sqrt{2}]_{\ge 0}$ cone combinations in the fundamental $H_4$ chamber (extending to $\mathbb{R}_{\ge 0}$ by entrywise nonnegativity and bilinearity of $M^{(0)}, M^{(3)}$; $H_4$ reflection invariance of both $V_{120}$ and $V_{600}$ is checked in Python).
- **Leech Minimal Shell $\Lambda_{24}(4)$:** In `FourDesignIsotropy.lean`, Lean verifies the concrete 4,096-codeword Golay code $G_{24}$ ($\lambda_1 = 253$, $\lambda_2 = 77$) and evaluates the Conway-Sloane 3-shape formulas (`leech24_conway_sloane_shape_eval_from_golay`). Explicit enumeration of all 196,560 constructed minimal vectors, norm/residue checks, $\alpha/\beta$ summation, sign-flip invariance across all 1,059 unsigned classes and 17,250 odd monomials, and 3 direct odd-monomial spot-check sums live in [`verify_lattice_isotropy.py`](verify_lattice_isotropy.py).
- **Finite Python Spot-Checks vs. Universal Lean Proofs:** Python checks Chebyshev denominators for $q \le 30$, mod-151 residues for $q \le 24$, and 255 finite chamber cone samples; universal $\forall q \ge 1$ and all-chamber $\mathbb{Z}[\phi, \sqrt{2}]_{\ge 0}$ quantifiers are proved in Lean.

## Reproduction

```bash
# 1. Full deterministic exact-arithmetic verification + isolated /tmp live Lean 4.36.0 build & axiom audit + R5 controls + test suite
python3 -I -B verify_lattice_isotropy.py --check --test
python3 -I -O -B verify_lattice_isotropy.py --check --test
python3 -I -B -W error verify_lattice_isotropy.py --check --test

# 2. Standalone pytest execution (zero warnings)
pytest -q test_lattice_isotropy.py

# 3. Direct Lean 4.36.0 build (recommended in an isolated copy to keep workspace free of .lake/)
lake build
lake env lean VerifyAxioms.lean
```

## License and Attribution

- Licensed under the [MIT License](LICENSE).
- Classical mathematical sources are recorded in [ATTRIBUTION.md](ATTRIBUTION.md).
- Complete verification results, axiom ledger, and SHA-256 digests are recorded in [VERIFICATION_RECEIPT.md](VERIFICATION_RECEIPT.md).
