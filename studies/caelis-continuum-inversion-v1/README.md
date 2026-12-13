# Caelis Continuum Inversion (`caelis-continuum-inversion-v1`)

Enumerating discrete $3$-body Cayley–Menger simplices across $N$ points appears to force an $O(N^3)$ wall — and $O(N^p)$ for $p$-simplices — only because the calculation is written in the vertex-index basis $\{1, \dots, N\}^p$ rather than in the ambient operator algebra of $\mathbb{R}^d$. Once the empirical spherical measure $\mu = \sum_{j=1}^N w_j \delta_{u_j}$ is pushed forward to its rank-$\le d$ second-moment operator $S = \sum_{j=1}^N w_j u_j u_j^\top \in \mathrm{Sym}_+(d)$, Cauchy–Binet and the Faddeev–LeVerrier adjugate recurrence $B_m(S) = e_m(S) I_d - S B_{m-1}(S)$ collapse every global $p$-simplex volume and every per-node $(m+1)$-simplex marginal into $d \times d$ matrix traces and quadratic forms:

$$\frac{1}{p!} \sum_{i_1, \dots, i_p = 1}^N w_{i_1}\cdots w_{i_p} \det G(u_{i_1}, \dots, u_{i_p}) = e_p(S) = [\lambda^p]\det(I_d + \lambda S),$$

$$\frac{1}{m!} \sum_{j_1, \dots, j_m = 1}^N w_{j_1}\cdots w_{j_m} \det G(u, u_{j_1}, \dots, u_{j_m}) = u^\top B_m(S)\, u \qquad (0 \le m \le d - 1).$$

Both identities run in $O(N d^2 + d^3)$ time and $O(N d + d^2)$ memory — strictly linear in $N$ across all simplex orders $p \le d$ simultaneously, while $e_p(S) \equiv 0$ for $p > d$ certifies dimensional collapse directly. Clearing denominators in the bordered block matrix $\begin{pmatrix} I_d + \lambda S & u \\ u^\top & \|u\|^2 \end{pmatrix}$ shows that the continuum Thomson–Schur Dirichlet-to-Neumann leverage score is the exact normalised generating function of the entire Cayley–Menger hierarchy:

$$\det(I_d + \lambda S)\, u^\top (I_d + \lambda S)^{-1} u = u^\top \operatorname{adj}(I_d + \lambda S)\, u = \sum_{m=0}^{d-1} \lambda^m\, u^\top B_m(S)\, u.$$

## Inverting the Remaining Anomalies

Treating each empirical surprise in `Caelis-v1` as an algebraic clue rather than noise exposes three further structures:

1. **Signed $SO(d)$ chirality in linear time (`O(d)` reflection blindness $\to$ `O(N d^3)` Cross-Covariance Jacobian).** Because $\det G_{ijk} = \|u_i \wedge u_j \wedge u_k\|^2$ squares away orientation, every purely Gram-based model is invariant under improper reflections $R \in O(d) \setminus SO(d)$ (`0.0` logit separation between enantiomers, capping chiral OOD accuracy at `0.4625` $\le 0.50$). Naively restoring orientation via $\binom{N}{d}$ determinants $\det[u_{i_1}, \dots, u_{i_d}]$ costs $O(N^d)$ and breaks $S_N$ permutation invariance. Constructing an $O(d)$-invariant, $S_N$-equivariant scalar feature bank $F(X) \in \mathbb{R}^{N \times C}$ — augmented by third-order symmetric tensor cumulants $\mathcal{T}_3 = \frac{1}{N}\sum_{m=1}^N \hat{u}_m^{\otimes 3}$ so isotropic covariances $S \propto I_d$ do not collapse the Krylov subspace — reduces all $\binom{N}{d}$ oriented $d$-simplices via Cauchy–Binet to $d \times d$ minors of $M(X) = \frac{1}{N}\hat{U}^\top F(X)$ in $O(N d^3)$ time. Every resulting minor is $S_N$-invariant, $SO(d)$-invariant (`4.77e-7` drift under Haar $SO(4)$, $[10^{-3}, 10^3]$ scaling, and power warps), and flips sign under improper reflections, lifting `E2_chiral` OOD accuracy from `0.4625` to `1.0000` (`3/3` seeds).
2. **Quotient-collapse null distortion (`E4a = 0.1083` and false alarms `> 0.35`).** A gauge-invariant encoder maps every gauge view of true class $c \in \{0, \dots, K-1\}$ to a single cluster before classification. Training on uniformly shuffled labels therefore fits a discrete cluster-argmax map $f: \{0, \dots, K-1\} \to \{0, \dots, K-1\}$ whose accuracy on true OOD labels has exact expectation $1/K = 0.25$ but $O(1)$ variance $\frac{K-1}{K^3} = \frac{3}{64}$ (or $\frac{1}{K^2} = \frac{1}{16}$ over $S_4$) that never shrinks with $N_{\mathrm{ood}}$. At $K = 4$, `81/256 = 31.64%` (`9/24 = 37.50%`) of maps have zero fixed points (producing sub-chance accuracy such as `0.1083`), while `67/256 = 26.17%` (`7/24 = 29.17%`) have $\ge 2$ fixed points (`>= 0.50 > 0.35` false alarms without leakage). Evaluating OOD predictions against $B$ independent label permutations restores concentration around `0.2497` (`max 0.2543`, `0/12` false alarms).
3. **4-node critical-pair chords on `E1` and radial vacuum gating.** On the 16-triple magma incidence graph, associativity $(a * b) * c = a * (b * c)$ forms a 4-node $K_4$ diamond $(t_1, t_2, t_3, t_4)$; omitting the middle-operand chord $R(t_1) = L(t_3)$ triggers `192` false violations even on $\mathbb{Z}_4$, whereas enforcing the chord yields zero violations if and only if the magma is associative. On spherical triad retrieval, gating by $\prod_{f=1}^3 \tanh(\|v_{f,\mathrm{raw}}\|_2)$ removes the origin projection singularity that otherwise maps zero-hit vectors with orthogonal tie-breakers onto $I_3$ ($\det G = 1 \to 0$).

## Empirical & Formal Summary

| Gate | Scope | Verified Result |
| :--- | :--- | :--- |
| **`K1` Exact-$\mathbb{Q}$ & SymPy Oracle** | `scripts/exact_q_continuum_oracle.py` (`0` floats in AST, `0` bare `assert`s) | **`664 / 664` exact checks PASS** (`3`-mode `-I` parity) |
| **`K2` Asymptotic CPU Scaling** | $N \in \{16 \dots 2048\}$, $d \in \{8, 16\}$ (`float64`, `393.3 MiB` VmHWM) | **`2,505,262x` speedup** at $N=2048, d=8$ (`0.238 ms` vs `597.3 s`); **`1,085,382x`** at $d=16$; **`522,240x` RAM cut** (`64 GiB -> 0.126 MiB`); max diff **`6.66e-16`** |
| **`K3` Pure-`Init` Lean `4.36.0`** | `lean/CaelisContinuumInversion.lean` (`packages = []`, `0` sorry/axioms) | **`206 / 206` literal `[]` axiom theorems**, `0` warnings, `leanchecker --fresh RC=0` |
| **`K4` CPU Ablation Suite** | `scripts/ablation_k4_benchmarks.py` (`455.7 MiB` workload RAM delta) | `E2_chiral` OOD **`0.4625 -> 1.0000`** (`3/3` seeds); `E2`/`E3` **`1.0000`**; `E4a` multi-perm null **`0.2497`** (`0/12` false alarms vs `5/12` single-seed); vacuum gate **`1.0 -> 0.0`** |

## Reproducing Locally

```bash
python3 -I -B scripts/exact_q_continuum_oracle.py
python3 -I -B scripts/benchmark_k2_scaling.py
python3 -I -B verify_caelis_continuum_inversion.py
```

## License

Apache-2.0.
