# Orthogonal-Polynomial Preconditioning and Zero-Float Two-Mode $x^2y^2$ (Matinyan–Savvidy) Quantum Bootstrap

The 2D model studied here is the two-degree-of-freedom $x^2y^2$ (Matinyan–Savvidy) model, a two-mode truncation of spatially homogeneous $SU(2)$ Yang–Mills matrix quantum mechanics. It is neither 1+1-dimensional Yang–Mills gauge theory nor the full 9-degree-of-freedom matrix model with its Gauss-law constraint.

In monomial coordinates, high-order quantum bootstrap Hankel matrices hit an exponential condition-number wall: by depth $K = 18$–$22$, standard `binary64` eigensolvers (`eigvalsh`) suffer silent positive-semidefinite (PSD) sign flips on $14.5\%$–$51.5\%$ of frontier points near the true energy island. Those flips are not an intrinsic pathology of the moment relaxation itself. They are an artefact of writing the operator algebra in the raw monomial basis $\{1, x, x^2, \dots\}$.

Transforming any moment matrix $H$ by an exact rational invertible change of basis $M = C H C^\top$ leaves Sylvester inertia and strict positive definiteness mathematically invariant, whilst reshaping the numerical spectrum by up to $13$ orders of magnitude. Paired with exact rational dual sum-of-squares (KMS-SDP) factorisations, exact Borwein–Wolkowicz diagonal facial reduction for flat-valley potentials, and a zero-shared-code ISO C11 / Python exact verifier, this study quantifies how far orthogonal-polynomial congruences suppress the Wilkinson cliff across 1D anharmonic oscillators and 2D spatially homogeneous $SU(2)$ Yang–Mills quantum mechanics, and identifies exactly where compact-support bases fail.

## Scope and Prior Art

- **Established foundations (`N0`):** The quantum-mechanical bootstrap via Hankel/moment positivity and Heisenberg commutator recursions follows Han, Hartnoll, and Kruthoff (2020) and Berenstein and Hulsey (2021–2023). The two-mode $x^2y^2$ truncation of the spatially homogeneous $SU(2)$ Yang–Mills Hamiltonian, $H = p_x^2 + p_y^2 + m^2(x^2 + y^2) + g x^2 y^2$, is the classic Matinyan–Savvidy (1981) system, whose purely massless ($m=0$) flat-valley confinement spectrum was proved discrete by Simon (1983). Rational sum-of-squares dual certification follows Peyrl and Parrilo (2008), and facial reduction for degenerate semidefinite cones follows Borwein and Wolkowicz (1981).
- **Contributions of this study (`N1`):**
  1. Controlled exact-$\mathbb{Q}$ ground-truth audit of `binary64` `eigvalsh` PSD flips across monomial, dyadic-normalised Hermite, `isqrt`-normalised Hermite, Chebyshev, and Legendre congruences on 1D quartic and double-well oscillators ($3{,}600$ frontier evaluations, $K \in \{6, \dots, 22\}$) and massive and pure massless two-mode $x^2y^2$ (Matinyan–Savvidy) position-moment matrices ($600$ frontier evaluations, $D \in \{4, \dots, 8\}$), with paired McNemar and Fisher exact Holm-adjusted tests and matched well-conditioned controls.
  2. Empirical and structural identification of **support-matching bifurcation**: compact-support Chebyshev and Legendre congruences eliminate flips even at $K = 22$ on the confined 1D double well ($0/200$ vs $16/200$ monomial and $1/200$ dyadic Hermite), yet *fail catastrophically* on the unconfined pure massless ($m=0$) two-mode $x^2y^2$ (Matinyan–Savvidy) model ($24/60 = 40.0\%$ flips at $D = 8$, worse than monomial $23/60 = 38.3\%$), where heavy wavefunction tails along the flat valleys $x = 0$ and $y = 0$ drive $T_n(x/R)$ outside $[-R, R]$, whereas unbounded-support 2D tensor Hermite achieves $0/300$ flips with $11.44$ orders of magnitude lower condition number.
  3. **Graded diagonal congruence** ($D_{\mathrm{grad}} M D_{\mathrm{grad}}$ via minimum integer square cover) for exact fraction-free Bareiss certification: naive global-LCM clearing actually *worsens* integer bit-width and runtime under orthogonal congruences (up to $2.70\times$ slower in C11 for `herm_isqrt` at $K = 20$: $6031$ vs $2235\;\mu\text{s}$; $2.46\times$ in Python), whereas graded diagonal clearing strips per-row normalisation denominators whilst preserving inertia identically, cutting max Bareiss pivot width by $39.2\%$–$63.9\%$ and giving a $3.40\times$–$8.53\times$ C11 speedup at $K = 20$.
  4. Zero-float unconditional rational ground-state energy brackets $[E_{\min}, E_{\max}]$ for both massive ($m=1, g=1$) and pure massless ($m=0, g=1$) two-mode $x^2y^2$ (Matinyan–Savvidy) quantum mechanics (the latter requiring exact 2-step Borwein–Wolkowicz diagonal facial reduction over flat-valley recession rays), verified byte-for-byte across pure Python (`Fraction`/`int`) and an independent zero-shared-code ISO C11 BigInt/BigRat implementation, plus 18 Pure-`Init` Lean `4.36.0` theorems (`axioms ⊆ {propext}`, `leanchecker --fresh RC=0`).

## 1. Orthogonal Preconditioning vs the 1D Wilkinson Cliff

For $H = p^2 + \mu x^2 + g x^4$, even/odd Hankel matrices $H_K(E, \langle x^2 \rangle)$ are tested over identical calibrated search boxes around the ground-state island across $K \in \{6, 8, 10, 12, 14, 16, 18, 20, 22\}$ ($200$ frontier points per $(system, K)$, $3{,}600$ points total). Every exact $\mathbb{Q}$ congruence $M_K = C_K H_K C_K^\top$ agreed with exact monomial Bareiss on **$3{,}600/3{,}600$ ($100.00\%$, $0$ mismatches)**, and all well-conditioned shifted controls ($H + I$, $K = 10$) had $0$ `binary64` flips.

### `quartic_g1` ($\mu = 1, g = 1$, $1{,}800$ frontier points)

| $K$ | Exact Feas. | Monomial Flips ($\operatorname{med}\log_{10}\kappa$) | `herm_dyadic` ($\log_{10}\kappa$, $p_{\text{Holm}}$) | `herm_isqrt` ($\log_{10}\kappa$, $p_{\text{Holm}}$) | `cheb` ($\log_{10}\kappa$, $p_{\text{Holm}}$) | `leg` ($\log_{10}\kappa$, $p_{\text{Holm}}$) |
|---:|---:|---:|---:|---:|---:|---:|
| 6–18 | 59–84/200 | 0/200 (3.01–13.96) | 0 (0.78–3.52, 1.00) | 0 (0.73–3.55, 1.00) | 0 (4.93–6.03, 1.00) | 0 (4.60–5.62, 1.00) |
| 20 | 95/200 | 1/200 (16.18) | 0 (4.37, 1.00) | 0 (4.38, 1.00) | 0 (6.37, 1.00) | 0 (5.71, 1.00) |
| 22 | 52/200 | **29/200 = 14.5%** (18.05) | **0** (5.01, `2.38e-07`) | **0** (5.02, `2.38e-07`) | **0** (7.58, `2.38e-07`) | **0** (6.41, `2.38e-07`) |
| **Pooled** | — | **30/1800 (1.67%)** | **0/1800** (`1.86e-09`) | **0/1800** (`1.86e-09`) | **0/1800** (`1.86e-09`) | **0/1800** (`1.86e-09`) |

At $K = 22$, monomial `eigvalsh` silently flips $29/200$ points ($5$ false positives and $24$ false negatives — discarding nearly half of all truly feasible points), whilst dyadic Hermite reduces median $\log_{10}\kappa$ by **$13.04$ orders of magnitude** ($18.05 \to 5.01$) and all four orthogonal bases record $0/200$ flips (Holm-adjusted exact McNemar $p = 2.38 \times 10^{-7}$, Fisher $p = 7.98 \times 10^{-8}$).

### `double_well_mu-5` ($\mu = -5, g = 1$, $1{,}800$ frontier points)

| $K$ | Exact Feas. | Monomial Flips ($\operatorname{med}\log_{10}\kappa$) | `herm_dyadic` ($\log_{10}\kappa$, $p_{\text{Holm}}$) | `herm_isqrt` ($\log_{10}\kappa$, $p_{\text{Holm}}$) | `cheb` ($\log_{10}\kappa$, $p_{\text{Holm}}$) | `leg` ($\log_{10}\kappa$, $p_{\text{Holm}}$) |
|---:|---:|---:|---:|---:|---:|---:|
| 6–16 | 197–200/200 | 0/200 (4.74–15.07) | 0 (2.48–10.91, 1.00) | 0 (2.59–11.22, 1.00) | 0 (5.26–10.74, 1.00) | 0 (5.06–10.36, 1.00) |
| 18 | 141/200 | **66/200 = 33.0%** (17.30) | **0** (12.82, `1.84e-18`) | **0** (13.07, `1.84e-18`) | **0** (11.47, `1.84e-18`) | **0** (11.05, `1.84e-18`) |
| 20 | 107/200 | **103/200 = 51.5%** (18.96) | **0** (14.66, `1.42e-29`) | **0** (14.82, `1.42e-29`) | **0** (12.03, `1.42e-29`) | **0** (11.60, `1.42e-29`) |
| 22 | 7/200 | **16/200 = 8.0%** (21.48) | 1 (16.67, `1.59e-02`) | 4 (16.45, `2.38e-01`) | **0** (12.40, `1.83e-03`) | **0** (11.95, `1.83e-03`) |
| **Pooled** | — | **185/1800 (10.28%)** | **1/1800** (`3.81e-54`) | **4/1800** (`7.02e-52`) | **0/1800** (`4.08e-56`) | **0/1800** (`4.08e-56`) |

At $K = 22$, the bimodal double-well wavefunction is tightly localised near $x \approx \pm\sqrt{5/2}$, so compact-support Chebyshev and Legendre bases hold $\log_{10}\kappa \approx 12.0$ with $0/200$ flips even after both Hermite scalings begin crossing $\log_{10}\kappa \approx 16.5$.

## 2. Exact C11 Bareiss Bit-Widths and Graded Diagonal Congruence

Naively clearing all rational entries of $M_K = C_K H_K C_K^\top$ by a single matrix-wide LCM before running fraction-free Bareiss elimination suffers an unexpected inversion: non-dyadic row normalisations (such as `1/isqrt(2^n n!)` or `1/R^n`) inflate the shared denominator across every row, making orthogonal bases *slower* than raw monomials in exact arithmetic. Replacing global-LCM scaling by exact graded diagonal congruence $D_{\mathrm{grad}} M_K D_{\mathrm{grad}}$ — where $d_i \in \mathbb{Z}_{>0}$ is the minimal per-row integer square-cover clearing all entry denominators via $d_i d_j$ — leaves Sylvester inertia strictly unchanged and eliminates diagonal basis overhead completely (verified on $K = 20$ ground-state points with `ym_ortho_cert_o2 --bench-c11`):

| System ($K = 20$) | Basis | Global LCM Max Pivot Bits | Graded Diag Max Pivot Bits | Bit Reduction | C11 Global ($\mu\text{s}$) | C11 Graded ($\mu\text{s}$) | Speedup |
|---|---|---:|---:|---:|---:|---:|---:|
| `quartic_g1` | `mono` | 3100 | 1841 | -40.6% | 2145 | 631 | **3.40x** |
| `quartic_g1` | `herm_dyadic` | 3274 | 1859 | -43.2% | 2361 | 618 | **3.82x** |
| `quartic_g1` | `herm_isqrt` | 5089 | 1859 | -63.5% | 5244 | 661 | **7.93x** |
| `quartic_g1` | `cheb` | 3403 | 1945 | -42.8% | 2547 | 719 | **3.54x** |
| `quartic_g1` | `leg` | 3728 | 1982 | -46.8% | 2982 | 695 | **4.29x** |
| `double_well_mu-5` | `mono` | 3213 | 1953 | -39.2% | 2235 | 658 | **3.40x** |
| `double_well_mu-5` | `herm_dyadic` | 3563 | 1947 | -45.4% | 2865 | 668 | **4.29x** |
| `double_well_mu-5` | `herm_isqrt` | 5400 | 1947 | -63.9% | 6031 | 707 | **8.53x** |
| `double_well_mu-5` | `cheb` | 3413 | 1953 | -42.8% | 2605 | 673 | **3.87x** |
| `double_well_mu-5` | `leg` | 3943 | 2080 | -47.2% | 3278 | 688 | **4.76x** |

Notice that `herm_none`, `herm_dyadic`, and `herm_isqrt` collapse to identical graded pivot widths (`1859` bits on `quartic_g1`, `1947` bits on `double_well_mu-5`) because per-row diagonal clearing factors out any diagonal row scaling of $C_K$.

## 3. Two-Mode $x^2y^2$ (Matinyan–Savvidy) Quantum Bootstrap

For the two-mode $x^2y^2$ (Matinyan–Savvidy) model, a 2-degree-of-freedom truncation of the spatially homogeneous $SU(2)$ Yang–Mills oscillator (not 1+1D Yang–Mills and not the full 9-dof matrix model with Gauss law),
$$H = p_x^2 + p_y^2 + m^2(x^2 + y^2) + g x^2 y^2,$$

We work directly in the real Weyl algebra generated by $x, y, D_x = \partial_x, D_y = \partial_y$ ($p_x = -i D_x$, $[D_x, x] = 1$) with exact $D_4$ symmetry reduction (5 irreps: $A_1, B_1, B_2, A_2, E_x$) and both moment-matrix blocks $M$ ($\langle \mathcal{O}^\dagger \mathcal{O} \rangle \succeq 0$) and KMS commutator blocks $K$ ($\langle \mathcal{O}^\dagger [H, \mathcal{O}] \rangle \ge 0$ for the ground state, giving 10 blocks per relaxation). The labels `massive_YM_*` and `pure_YM_*` denote $m=1$ and $m=0$ respectively.

The dilation commutator $[H, x D_x + y D_y] = -2(D_x^2 + D_y^2) - 2 m^2(x^2 + y^2) - 4 g x^2 y^2$ yields the exact Virial identity $E = 2 m^2(\langle x^2 \rangle + \langle y^2 \rangle) + 3 g \langle x^2 y^2 \rangle$, which collapses at $m = 0$ to $E = 3 g \langle x^2 y^2 \rangle$. In the massless case ($m = 0$), the classical potential $x^2 y^2$ vanishes identically along the coordinate axes $x = 0$ and $y = 0$, creating exact zero-cost primal recession rays in the naive SDP (highest pure-coordinate moments $\langle y^{10} \rangle$ and $\langle y^8 \rangle$ with zero dual support in the $M$ blocks). Running 2-step exact zero-float Borwein–Wolkowicz diagonal facial reduction eliminates those flat-valley rays (`(0, 10, 0, 0)` dropping 1 block entry and `(0, 8, 0, 0)` dropping 6 block entries; free basis dimension $r: 15 \to 13$) so the reduced dual has a strictly interior rational solution verified via exact triangular congruence and exact rational $LDL^\top$.

### 2D `binary64` Cliff Audit and Support-Matching Bifurcation ($D \in \{4, \dots, 8\}$, $600$ frontier points)

Every exact $\mathbb{Q}$ 2D $D_4$ position-moment congruence agreed with exact monomial $LDL^\top$ on **$600/600$ ($100.00\%$, $0$ mismatches)** at generation time (all $600$ points are checked exactly by the generator; `check.sh` and CI replay $67$ 1D and $9$ 2D representative points), and all well-conditioned shifted controls ($H_{2D} + I$, $D = 4$) had $0$ flips.

| System | $D$ (dim) | Exact Feas. | Monomial Flips ($\operatorname{med}\log_{10}\kappa$) | 2D `herm_dyadic` ($\log_{10}\kappa$, $p_{\text{Holm}}$) | 2D `cheb` ($\log_{10}\kappa$, $p_{\text{Holm}}$) |
|---|---:|---:|---:|---:|---:|
| `massive_YM_m1_g1` | 4–8 (9–25) | 30/60 each | 0/60 (6.55–17.26) | 0 (2.69–**6.43**, 1.00) | 0 (7.13–14.18, 1.00) |
| `pure_YM_m0_g1` | 4–6 (9–16) | 30/60 each | 0/60 (8.48–14.80) | 0 (4.09–7.20, 1.00) | 0 (8.58–14.47, 1.00) |
| `pure_YM_m0_g1` | 7 (20) | 30/60 | **9/60 = 15.0%** (17.96) | **0** (8.45, `7.42e-02`) | **13/60 = 21.7%** (17.03, 1.00) |
| `pure_YM_m0_g1` | 8 (25) | 30/60 | **23/60 = 38.3%** (21.45) | **0** (10.01, `4.77e-06`) | **24/60 = 40.0%** (18.00, 1.00) |
| **`pure_YM` Pooled** | — | — | **32/300 (10.67%)** | **0/300** (`4.66e-10`) | **37/300 (12.33%)** (`0.51`) |

On the 10/10 $D_4$ Weyl KMS-SDP dual blocks themselves, the exact triangular congruence stored in each certificate is a whitening (inverse-Cholesky) transform, so it compresses block conditioning from raw monomial $\log_{10}\kappa \in [2.89, 9.53]$ down to $\log_{10}\kappa \in [0.000, 0.030]$ (the congruence is the dyadic rounding of $L^{-1}$ at the numerical primal optimum $y^*$, so $\kappa \approx 1$ holds by construction and is not evidence for orthogonal preconditioning; the Hermite/Chebyshev comparisons above are separate) across all three 2D certificates (`massive LM3/LK4`, `massive LM4/LK5`, `pure LM5/LK5`).

## 4. Exact Certified Rational Energy Brackets

All lower bounds are exact rational KMS-SDP dual sum-of-squares proofs (verified without floating point via exact triangular congruence + exact $LDL^\top$ + exact dual polynomial identity); all upper bounds are exact rational Rayleigh–Ritz expectation values in an exact zero-sqrt dyadic Hermite basis. Independent high-precision diagonalisation references lie strictly inside every certified bracket. Printed bracket edges are rounded outward at 12 decimal places, lower edges toward negative infinity and upper edges toward positive infinity, so each printed bracket contains the exact rational bracket.

| System | Observable | Exact Certified Bracket $[E_{\min}, E_{\max}]$ | Width | High-Precision Ref. | Scope |
|---|---|---|---:|---:|---|
| 1D `quartic_g1` | $E_0$ | $[1.392349042879,\; 1.392351641532]$ | $2.60 \times 10^{-6}$ | $1.392351641530$ | Unconditional (KMS `LM=5, LK=6` + Hermite RR `D=14`) |
| 1D `double_well_mu-5` | $E_0$ | $[-3.410148764604,\; -3.410142761167]$ | $6.00 \times 10^{-6}$ | $-3.410142761239$ | Unconditional (KMS `LM=7, LK=7` + even RR `D=16`) |
| 1D `double_well_mu-5` | $E_1$ upper | $\le -3.250675362279$ | — | $-3.250675362288$ | Unconditional (odd Hermite RR `D=16`) |
| 1D `double_well_mu-5` | $\Delta E = E_1 - E_0$ upper | $\le 0.159473402325$ | — | $0.159467398951$ | Unconditional ($E_0$ bracket + odd Hermite RR `D=16`); the $K = 22$ island edge $E_{1,\text{lo}} = -3.252$ is heuristic (see Caveats) |
| 2D `massive_YM_m1_g1` | $E_0$ | $[2.195860271577,\; 2.195918085301]$ | $5.78 \times 10^{-5}$ | $2.195918085200$ | Unconditional (10/10 $D_4$ KMS `LM=4, LK=5` + 2D RR `D=10`) |
| 2D `pure_YM_m0_g1` | $E_0$ | $[1.108148309128,\; 1.108224539611]$ | $7.62 \times 10^{-5}$ | $1.108223157593$ | Unconditional (10/10 $D_4$ KMS `LM=5, LK=5` + 2-step facial reduction + 2D RR `D=12`) |

The Python and C11 certificate drivers bind every reported dual and Rayleigh–Ritz certificate to the declared Hamiltonian (dimension, quadratic coefficient and coupling as applicable) and the even/odd 1D Rayleigh–Ritz observable. The replay also requires the committed sample, benchmark and witness counts. These checks do not extend the energy statements to other Hamiltonians.

## 5. Pure-`Init` Lean `4.36.0` Certificates

`lean/YangMillsOrthoCerts.lean` formalises **18 theorems** over `Int` using Lean `4.36.0` `Init` alone (no Mathlib, no `sorry`, no `admit`, no `axiom`, no `native_decide`, zero `omega`, zero `Classical.choice`, zero `Quot.sound`):
- **Arbitrary-dimension integer congruence identities and invariance for integer invertible (unimodular) changes of basis (Theorems 1–7):** `congruence_quadForm_eq`, `congruence_psd_preserve`, `invertible_congruence_psd_iff`, `invertible_congruence_pd_iff`, `diag_congruence_quadForm_eq`, `diag_congruence_psd_iff`, `diag_congruence_pd_iff`.
- **Virial rearrangement, facial reduction, and dual SDP soundness (Theorems 8–14):** the virial theorems take $2 K_{\mathrm{kin}} - 2 m_2 (m_{20}+m_{02}) - 4 g m_{22} = 0$ as a hypothesis and rearrange it over `Int`; the physics step $\langle [H, x D_x + y D_y] \rangle = 0$ is not formalised, and the certificate checking is done by the Python/C11 verifiers, not Lean: `ym_2d_virial_from_dilation`, `ym_2d_energy_virial_elim`, `pure_ym_2d_virial_exact`, `pure_ym_2d_energy_positive`, `ym_2d_d4_virial_exact`, `exact_diagonal_facial_reduction_soundness`, `dual_sdp_lower_bound_soundness`.
- **Exact $2\times 2$ and $3\times 3$ Hankel–Sylvester certificates and explicit infeasibility witnesses (Theorems 15–18):** `hankel_2x2_sylvester_nonneg`, `hankel_2x2_negative_witness`, `hankel_3x3_sylvester_identity`, `hankel_3x3_sylvester_nonneg_and_witness`.

Every theorem passes `leanchecker --fresh` with exit code `0` and has `axioms ⊆ {propext}` (checked by `lean/VerifyAxioms.lean`).

## 6. Reproducing and Auditing

Run the complete zero-float verification suite (compiles `c/ym_ortho_cert.c` under `-O2` and ASan/UBSan, checks 5-way byte-for-byte parity across Python `-I -B`, `-I -O -B`, `-I -B -W error`, C11 `-O2`, and C11 ASan/UBSan, executes all 24 strict mutations/checks against both Python and C11, verifies `SHA256SUMS`, and enforces repository hygiene):

```bash
cd studies/yangmills_orthogonal_bootstrap
bash check.sh
```

To benchmark C11 global-LCM vs graded-diagonal Bareiss timings directly:

```bash
cc -std=c11 -O2 -Wall -Wextra -Werror -o /var/tmp/ym_ortho_cert c/ym_ortho_cert.c
/var/tmp/ym_ortho_cert --bench-c11 results
```

To verify the Lean `4.36.0` proofs in an isolated build directory:

```bash
cp -r lean /var/tmp/lean_ym_check && cd /var/tmp/lean_ym_check
lake build
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh YangMillsOrthoCerts
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh VerifyAxioms
LEAN_PATH="$PWD/.lake/build/lib/lean" lean VerifyAxioms.lean
```

## Caveats and Scope Limits

1. **Double-well tunneling gap lower bound ($E_{1,\text{lo}}$):** The ground-state brackets for `quartic_g1`, `double_well_mu-5` ($E_0$), `massive_YM_m1_g1`, and `pure_YM_m0_g1`, plus the odd-parity upper bound $E_{1,\text{hi}}$ for `double_well_mu-5`, are **unconditional** exact operator proofs. There is no certified lower bound for $E_1$: $E_{1,\text{lo}} = -3.252$ is simply the lowest energy at which the $K = 22$ relaxation was found feasible on a finite rational scan, i.e. a heuristic island edge. Feasibility at an energy cannot lower-bound $E_1$, and the $K = 20$ gap-ridge witnesses are one $(E, m_2)$ point per energy, so they exclude no energy interval. Accordingly the table reports only the unconditional $\Delta E \le 0.159473402325$; certifying $E_1$ from below would require a separate odd-sector spectral-gap dual (e.g., orthogonalising against an exact ground-state enclosure).
2. **2D flip-audit sampling geometry:** The 2D position-moment cliff audit perturbs high-precision ground-state moments along a calibrated $\mathbb{Q}$ ray in the $D_4$ symmetric moment cone (`30` strictly interior feasible and `30` strictly infeasible points per $(system, D)$) rather than solving a full 2D non-linear moment search box, because the 2D moment cone at $D = 8$ has $25$-dimensional blocks and multiple free moments. All $600/600$ exact $\mathbb{Q}$ feasibility labels and congruence invariances are certified without floating point.
3. **Zero-float separation:** `python/ym_ortho_exact.py`, `python/run_study.py`, `c/ym_ortho_cert.c`, and `tests/test_ym_ortho_mutations.py` contain zero floating-point arithmetic, zero external numerical libraries, and zero bare `assert` statements. Floating-point `numpy`/`scipy` routines are strictly confined to the empirical `binary64` cliff-audit generator `python/fp64_cliff_audit.py`.
