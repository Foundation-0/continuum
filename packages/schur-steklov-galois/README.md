# SchurSteklov: All-Even-$N$ Schur–Steklov–$\pi$ Galois-Descent Formalization

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero external Lean dependencies, `"packages": []` in `lake-manifest.json`) paired with a zero-shared-code exact-$\mathbb{Q}$ Python verifier and boundary and negative-control test suite.

## Overview of Modules

| Module | Theorems | Scope |
| :--- | :---: | :--- |
| [`SchurSteklov/PolyIdentity.lean`](SchurSteklov/PolyIdentity.lean) | 66 | All-even-$N$ ($N = 2M$, $M \ge 1$) odd-harmonic polynomial identities, sum rule, exact odd DFT spectrum, scalar block-solve consistency check (`schur_block_solve`, using $A_{OO} = M(M+1)I$), and closed-form Schur matrix entries over any `CRing R`. |
| [`SchurSteklov/GaloisDescent.lean`](SchurSteklov/GaloisDescent.lean) | 28 | Constructive Niven–Chebyshev finiteness (`ExactChebOrder`), exact algebraic matrix-level Schur rationality iff (`schur_matrix_rational_iff_1_2_3_4_6`), odd-ring rationality iff (`odd_ring_couplings_rational_iff_1_2_3`), and strict Galois descent iff (`strict_schur_galois_descent_iff_8_or_12`, isolating $N \in \{8, 12\}$). |
| [`SchurSteklov/ConcreteRings.lean`](SchurSteklov/ConcreteRings.lean) | 27 | Concrete torsion-free cyclotomic rings ($\mathbb{Z}$, $\mathbb{Z}[i]$, $\mathbb{Z}[\zeta_6]$, $\mathbb{Z}[\zeta_8]$, $\mathbb{Z}[\zeta_{12}]$, $\mathbb{Z}[\zeta_{10}]$), explicit quadratic ring embeddings $\mathbb{Z}[\sqrt{D}] \hookrightarrow \mathbb{Z}[\zeta_N]$, non-vacuous instantiation of Theorem A1.6 (`concrete_sum_rule_instances`), derived odd couplings and matrix Schur verification for $N \in \{2, 4, 6, 8, 12\}$ (yielding $S_{12} = [109/21, -8/7, -8/21, -2/7, -8/21, -8/7]$), and explicit $N = 10$ ($\sqrt{5}$) obstruction. |
| [`SchurSteklov/SteklovEnvelope.lean`](SchurSteklov/SteklovEnvelope.lean) | 31 | Constructive `QRat` Steklov defect-ratio sandwich $1 + t/3 \le t/s \le 1 + t/(3 - t)$, Archimedes rational bracket envelope on $2/(\pi_Q^2 d^2)$ for $\pi_Q \in [223/71, 22/7]$, uniform continuum Schur symbol convergence $4\xi(1-2\xi)$, concrete all-$K$ Euler odd-Basel Archimedes rational sandwich (`euler_odd_basel_archimedes_sandwich_all_K` for $K \ge 1$ and asymptotic bracket for $K \ge 450$), and $N = 4$ finite-sum order-lemma instantiation. |
| [`SchurSteklov/AquariusA2.lean`](SchurSteklov/AquariusA2.lean) | 10 | Constructive counterexample family ($C \neq -1$) at the boundary apex $(u, w) = (1, 0)$, exact interior equivalence ($w \neq 0$), and constructive rational sequential-continuity repair at $u = 1$ (zero `Classical.choice`, zero `by_cases`). |
| [`SchurSteklov/TaylorJet7A12.lean`](SchurSteklov/TaylorJet7A12.lean) | 68 | Order-7 jet ring `Ser7`, formal calculus ring `DiffIntRing R`, polymorphic `Jet7 R`, coupled 7-step Picard ODE solver (`solveA12Ode7`), exact fixed-point theorem, first-principles derivation of the A12(a) order-5/6/7 expansion, quartic isolation at $\alpha^7$, cubic parity break at $\alpha^5$, unshifted bath cancellation, variational ODE identities, and concrete instantiation on formal rational power series `QSeries`. |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | 230/230 | Live `#print axioms` audit covering every single exported public theorem across all six modules. |

## Honest Scope Boundaries

- **Algebraic vs. Complex Trigonometric Specialization:** The Lean classification `schur_matrix_rational_iff_1_2_3_4_6` proves the exact algebraic equivalence over any torsion-free nontrivial commutative ring containing a primitive $(2M)$-th root $\zeta$ with odd couplings $(1 - r_j)^2 c_j = -4 r_j$. Identifying $c_j = \csc^2(\pi(2j+1)/(2M))$ via the analytic embedding $\zeta = e^{i\pi/M} \in \mathbb{C}$ lies outside pure-`Init` Lean (no $\mathbb{R}$, $\mathbb{C}$, or $\sin$).
- **Rational $\pi$ Approximations:** The Archimedes envelopes in `SteklovEnvelope.lean` are proved constructively over `QRat` for rational $\pi_Q \in [223/71, 22/7]$ and concrete odd-Basel partial sums $B_K = \sum_{j=0}^{K-1}(2j+1)^{-2}$ without axiomatizing real transcendental $\pi$.

## Reproduction

```bash
# 1. Build all six pure-Init Lean 4.36.0 modules (0 warnings, 0 errors)
lake build

# 2. Run live axiom audit across all 230 exported public theorems
#    Permitted axioms ONLY: [], [propext], [propext, Quot.sound]
lake env lean VerifyAxioms.lean

# 3. Run exact-Q verifier in 3x isolated mode (byte-identical JSON output)
python3 -I -B verify_schur_steklov.py
python3 -I -O -B verify_schur_steklov.py
python3 -I -B -W error verify_schur_steklov.py

# 4. Run full boundary & negative-control test suite
python3 -I -B test_schur_steklov_controls.py
python3 -I -O -B test_schur_steklov_controls.py
python3 -I -B -W error test_schur_steklov_controls.py
```

## License and Attribution

- Code and proofs in this repository are licensed under the [MIT License](LICENSE).
- Full classical prior-art credits and clean-room attribution to `aquariuslab/aquarius` (CC BY 4.0 paper statements) are recorded in [ATTRIBUTION.md](ATTRIBUTION.md).
- Detailed verification evidence, theorem summaries, and SHA-256 digests are recorded in [VERIFICATION_RECEIPT.md](VERIFICATION_RECEIPT.md).
