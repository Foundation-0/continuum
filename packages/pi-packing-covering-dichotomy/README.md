# PiDichotomy: Packing-vs-Covering $\pi$-Rationality Dichotomy

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`) paired with a zero-float exact-arithmetic Python verifier and dedicated boundary/negative-control test suite.

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`PiDichotomy/ChebyshevObstruction.lean`](PiDichotomy/ChebyshevObstruction.lean) | Homogenized Chebyshev polynomial `chebHom`, complete degree-1 and degree-2 Niven rational iff theorems, rational-square trap, $\mathbb{Z}[\phi]$ and $\mathbb{Z}[\phi, \sqrt{2}]$ norm obstructions, and ordered $\mathbb{Z}[\sqrt{2}]$ Galois-escape proofs (`monicDeg2Witness`, `monicDeg4Witness`). |
| [`PiDichotomy/Polytopes.lean`](PiDichotomy/Polytopes.lean) | Algebraic dichotomy for regular $N$-gons ($N \ge 3$), all-$d$ regular families $\alpha_d, \beta_d, \gamma_d$ (isolating $\{\beta_4, \gamma_4, D_4\}$ on $S^3$ for $d \ge 3$), Platonic solids, cuboctahedron ($A_3$), $A_4$, and $H_4$ shells ($V_{120}, V_{600}, V_{720}$). |
| [`PiDichotomy/RootSystems.lean`](PiDichotomy/RootSystems.lean) | Simply-laced root-shell covering dichotomy from the alcove formula $t_{\mathrm{cov}}^2 = \min_k 2 m_k^2 / (A^{-1})_{kk}$ (isolating exactly $\{A_2, A_3, D_4, A_7, D_8, E_8\}$ as Class I), verified Cartan inverses and node minima for $E_6, E_7, E_8$, and the $E_8$ deep ($D_8$, $\pi/4$) vs shallow ($A_8$, $t = 3/2$) split. |
| [`PiDichotomy/LeechDecoupling.lean`](PiDichotomy/LeechDecoupling.lean) | Degree-9 spherical-design polynomial certificate ($\mathbb{E}_{S^{23}}[f] = 5/4368 > 0$), representative inner products for Type-3 $(5, 1^{23})$ and deep-hole $(4, 0^{23})$ witnesses, rational-square trap $(1, 3/2]$, and conditional Euclidean-vs-spherical decoupling theorem for $\Lambda_{24}(4)$. |
| [`PiDichotomy/UniversalTheorem.lean`](PiDichotomy/UniversalTheorem.lean) | Unified atlas theorem (`universal_packing_vs_covering_pi_dichotomy`) and non-vacuity witness (`nonvacuity_pi_dichotomy`). |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 203 exported public theorems (strictly `<= [propext, Quot.sound]`). |

## Honest Scope Boundaries

- **Algebraic vs. Geometric Derivation:** In pure `Init` Lean (without $\mathbb{R}$, $\mathbb{C}$, or $\arccos$), Lean formalizes the exact algebraic Niven–Chebyshev / norm / Galois-conjugate obstruction theory, all-$n$ $A_n$/$D_n$ alcove-formula classifications, $E_6/E_7/E_8$ Cartan inverse minima, and the Leech degree-9 certificate + rational-square trap applied to the algebraic parameters. The geometric derivation of packing/covering cosines from explicit vertex coordinates, complete gift-wrapped convex-hull facet enumeration (including all 600 facets of $V_{120}$ and all 120 facets of $V_{600}$), root/hole enumeration, and full 196,560-vector Leech shell histograms is performed independently in exact arithmetic by [`verify_pi_dichotomy.py`](verify_pi_dichotomy.py).
- **External Classical Bridges:**
  - Connecting $2\cos(\theta)$ algebraic integrality to $\theta/\pi \in \mathbb{Q}$ uses Niven's criterion ($\theta/\pi \in \mathbb{Q} \implies 2\cos(\theta)$ is an algebraic integer with all conjugates in $[-2, 2]$).
  - $S^1$ $N$-gon angle rationality (`IsRationalPiAngle`) is a rational-multiple specification (cross-checked via Chebyshev polynomials for $N \in \{3, 4, 6\}$).
  - All-$n$ $A_n$ and $D_n$ classifications in [`PiDichotomy/RootSystems.lean`](PiDichotomy/RootSystems.lean) prove exact minimality and integrality dichotomies for the closed-form alcove covering formulas derived from $t_{\mathrm{cov}}(\Phi)^2 = \min_k 2m_k^2/(A^{-1})_{kk}$ and the classical closed-form Cartan inverses (independently verified in [`verify_pi_dichotomy.py`](verify_pi_dichotomy.py) via exact Gauss–Jordan matrix inversion for $n \le 20$ and closed-form consistency checks for $21 \le n \le 40$).
  - Reducing $V_{720}$ spherical covering on $S^3$ to the simplicial fundamental chamber $\Delta$ relies on the classical Coxeter fundamental-domain theorem for $H_4$ (while [`verify_pi_dichotomy.py`](verify_pi_dichotomy.py) directly checks the $H_4$ Coxeter relations, reflection invariance of $V_{120}$ and $V_{600}$, and exact in-chamber optimization).
  - Applying the degree-9 polynomial certificate to $\Lambda_{24}(4)$ relies on spherical 11-design distance invariance (checked through degree 10 on a shell vector in Python), Fazekas–Levenshtein linear programming, and rationality of spherical Voronoi facet normals in $\frac{1}{\sqrt{32}}\mathbb{Z}^{24}$.

## Reproduction

```bash
# 1. Build all pure-Init Lean 4.36.0 modules (0 errors, 0 warnings)
lake build

# 2. Run live axiom audit across all 203 exported public theorems
#    Permitted axioms ONLY: [], [propext], [Quot.sound], [propext, Quot.sound]
lake env lean VerifyAxioms.lean

# 3. Run exact-arithmetic verifier in 3x isolated mode
python3 -I -B verify_pi_dichotomy.py
python3 -I -O -B verify_pi_dichotomy.py
python3 -I -B -W error verify_pi_dichotomy.py

# 4. Run full boundary & negative-control test suite
python3 -I -B test_pi_dichotomy_r5.py
python3 -I -O -B test_pi_dichotomy_r5.py
python3 -I -B -W error test_pi_dichotomy_r5.py
```

## License

- Licensed under the [MIT License](LICENSE).
