# Technical Report: Schur Scheme Invariance, $\mathbb{Q}(\sqrt{3})$ Hagedorn Witness, & $-\frac{4}{3}$ Cutoff Counterterm

- **Study Slug:** `schur-hagedorn-cutoff-counterterm`
- **Execution Profile:** `cpu_only_pure_z_q_stdlib` (`0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s)
- **Epistemic Status:** `VERIFIED (exact Z/Q arithmetic)` across all in-module witnesses, finite exhaustive scans, rational series brackets, and `13/13` adversarial tamper-refusal controls.
- **Payload SHA-256:** `7ea11fe92290942e865b5395e513d9be4ba166a72e75a1aca37864f5a8adf1cd`
- **Certificate SHA-256:** `df3b1962f72fae426f865946987017d739ed500fef2a3c7302f10576e2f045aa`

---

## 1. Exact $\mathbb{Z}/\mathbb{Q}$ Witnesses (`VERIFIED (exact Z/Q arithmetic)`)

### 1.1 Cyclotomic Eighth-Turn $R_8$ and Scaled $\mathbb{Z}[\sqrt{2}]$ Rotation
- **Epistemic Label:** `VERIFIED (exact Z/Q arithmetic)`
- **Witness:** Companion matrix $R_8 \in \mathbb{Z}^{4 \times 4}$ of $\Phi_8(x) = x^4 + 1$:
  $$R_8 = \begin{pmatrix} 0 & 0 & 0 & -1 \\ 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \end{pmatrix}.$$
- **Checked Properties:**
  - $R_8^4 = -I_4$, $R_8^8 = I_4$, and minimal multiplicative order `8` ($R_8^k \neq I_4$ for all $1 \le k \le 7$).
  - Exact orthogonality $R_8^\top R_8 = I_4$ and inner-product preservation $\langle R_8 u, R_8 v \rangle = \langle u, v \rangle$ across standard basis vectors and integer test vectors.
  - Scaled 2D eighth-turn $2 R_{\pi/4} = \begin{pmatrix} \sqrt{2} & -\sqrt{2} \\ \sqrt{2} & \sqrt{2} \end{pmatrix}$ over $\mathbb{Z}[\sqrt{2}]$: $(2 R_{\pi/4})^4 = -16 I_2$ (`-16`), $(2 R_{\pi/4})^8 = 256 I_2$ (`256`), and norm-scaling identity $\| (2 R_{\pi/4}) w \|^2 = 4 \|w\|^2$ over the test grid.

### 1.2 $\mathbb{Q}(\sqrt{3})$ Hawking–Page Hagedorn Transition (`z(x_H) = 1`)
- **Epistemic Label:** `VERIFIED (exact Z/Q arithmetic)`
- **Witness:** Algebraic integer $y_H = 2 - \sqrt{3}$ (`[2, -1]`) and squared fugacity $x_H = y_H^2 = 7 - 4\sqrt{3}$ (`[7, -4]`) in $\mathbb{Z}[\sqrt{3}]$.
- **Checked Properties:**
  - Unit norm $N(y_H) = 2^2 - 3(-1)^2 = 1$, $N(x_H) = 7^2 - 3(-4)^2 = 1$, exact conjugate inverses $y_H (2 + \sqrt{3}) = 1$ and $x_H (7 + 4\sqrt{3}) = 1$, and norm multiplicativity $N(u \cdot v) = N(u) N(v)$ over the sample grid.
  - Cleared-denominator single-letter Hagedorn equation $2 x_H (3 - y_H) = (1 - y_H)^3$ and boson-plus-fermion numerator sum $(6 x_H + 12 x_H^2 - 2 x_H^3) + 16 x_H y_H = (1 - x_H)^3$ with nonzero denominator $N((1 - x_H)^3) \neq 0$, verifying $z(x_H) = 1$ in $\mathbb{Q}(\sqrt{3})$.
  - Rational interval enclosure using $\lfloor \sqrt{3} \cdot 10^6 \rfloor = 1732050$:
    - $y_H \in [`267949/1000000`, `5359/20000`] \subset (0, 1)$, separating the physical branch $2 - \sqrt{3}$ from its conjugate $2 + \sqrt{3} > 1$.
    - Degree-12 rational Taylor prefix $q_{4a}(y_H) \in \left[`-4768814011125800403409106793420971759185866759292481/6553600000000000000000000000000000000000000000000000`, `-3492683854139216585791455368863873490760208785417942097348789841682832403/4800000000000000000000000000000000000000000000000000000000000000000000000`\right] \subset (-74/100, -72/100)$.

### 1.3 `PT-13` Schur-Complement Completion & Operator-Ordering Scheme Invariance
- **Epistemic Label:** `VERIFIED (exact Z/Q arithmetic)`
- **Relation to Periodic Table `PT-13`:** Extends the exact Schur block elimination and inertia separation in [`periodic-table-invariants/`](../../periodic-table-invariants/README.md) (`PT-13`) to weak-coupling quartic/cubic effective potentials.
- **Checked Properties:**
  - Quadratic Schur completion identity:
    $$m_2^2 \left(m_2^2 u_2^2 + 2\kappa u_1^2 u_2 + \tilde{b} u_1^4\right) = \left(m_2^2 u_2 + \kappa u_1^2\right)^2 + \left(m_2^2 \tilde{b} - \kappa^2\right) u_1^4,$$
    evaluating identically on the parametric test grid and concrete witness $(m_2^2, \kappa, \tilde{b}, u_1, u_2) = (5, 3, -7, 2, -1)$ (`lhs = rhs = -655`, Schur discriminant `m_2^2 \tilde{b} - \kappa^2 = -44 < 0` vs positive-definite discriminant `5*2 - 3^2 = 1 > 0`).
  - Operator-ordering scheme invariance under $c_3 \mapsto c_3 + \Delta c_3$, $A_2 Q_4 \mapsto A_2 Q_4 - 4 \Delta c_3 (2 c_3 + \Delta c_3)$:
    $$A_2 Q_4 + 4 c_3^2 = 317 \quad \left(I = \frac{1}{2} Q_4 + \frac{2 c_3^2}{A_2} = 317/22\right)$$
    for $(A_2, Q_4, c_3, \Delta c_3) = (11, 23, 4, -5)$ and across the shift test grid.

### 1.4 Appendix G Row 8 Rational Enclosure & Hexagonal $A_2$ Lattice Shells
- **Epistemic Label:** `VERIFIED (exact Z/Q arithmetic)`
- **Integral Enclosure ($I(0) = 4 - 3\ln 3 + 4\ln 2$):**
  - Hyperbolic-series lower bound for $\ln 2 = 2\operatorname{atanh}(1/3)$ (`4` terms): $L_2 = `53056/76545`$.
  - Hyperbolic-series + geometric-tail upper bound for $\ln 3 = 2\operatorname{atanh}(1/2)$ (`6` terms plus $\frac{4}{3}$ tail): $U_3 = `25337363/23063040`$.
  - Certified pure-$\mathbb{Q}$ lower bound:
    $$I(0) > 4 + 4 L_2 - 3 U_3 = `19484529637/5604318720` > `869/250` \quad (= 3476/1000).$$
- **Hexagonal $A_2$ Eisenstein Lattice:**
  - Exact quadratic completion $4(m^2 + mn + n^2) = (2m + n)^2 + 3 n^2 \ge 0$ and $\mathbb{Z}[\omega]$ norm multiplicativity verified on grid and witness points.
  - Because $4(m^2 + mn + n^2) \le 28 \implies |n| \le 3$ and $|m| \le 4$, scanning $[-5, 5]^2$ with verified perimeter exclusion (`> 7`) yields exhaustive shell counts over all $\mathbb{Z}^2$:
    - `1`: `6`
    - `3`: `6`
    - `4`: `6`
    - `7`: `12`

### 1.5 Mode-Cutoff Counterterm ($-4/3$) Cancellation & Omission Bias
- **Epistemic Label:** `VERIFIED (exact Z/Q arithmetic)`
- **Additive & Multiplicative Cancellation:**
  - With $h_2 = 30$, $h_4 = -107/10$, and bare fourth-order coefficient $h_{4,\mathrm{bare}} = h_4 + \frac{4}{3} h_2 = `293/10`$, adding the counterterm `-4/3` $\cdot h_2$ restores `renorm_o4 = -107/10` identically.
  - Multiplicative kernel cancellation $(1 + \frac{4}{3} g^2)(1 - \frac{4}{3} g^2) = 1 - \frac{16}{9} g^4$ (`209/225` at $g^2 = 1/5$, and verified across the test grid).
- **Discrete UV Shell Telescoping ($1 \le J \le 16$):**
  - Partial sum $S(J) = \sum_{j=1}^J \frac{4}{3 j (j+1)} = \frac{4 J}{3(J+1)}$ yields $S(16) = `64/51`$.
  - Adding the `-4/3` counterterm gives exact $O(1/J)$ decay $S(J) - \frac{4}{3} = -\frac{4}{3(J+1)}$, with `final_residual_q = -4/51` at $J=16$.
  - Omitting the counterterm leaves a persistent $O(1)$ lower-bound bias $S(J) \ge `2/3`$ for all $1 \le J \le 16$ (`omission_floor_q = 2/3`).

---

## 2. Scope Boundaries & Honest Non-Claims

1. **Cross-Domain Scope Guard (`VERIFIED (exact policy predicate)`):** Only the abstract structural observation that shared truncated bases can hide symmetry-breaking bias (`truncated_basis_symmetry_defect_abstract_analogy`) is admitted. Conflating numerical `-4/3` Coulomb counterterms with optical refractive-index ratios (`al_farisi_rainbow_4_3_isomorphic_to_coulomb`), direct CFT strip transfers (`virasoro_strip_direct_transfer_d8`), or unverified thermal/truss conflations (`thermal_hawking_page_truss_transfer`) is explicitly rejected.
2. **Scope of Certification:** This directory certifies pure-$\mathbb{Z}/\mathbb{Q}$ Python arithmetic and AST/hygiene checks only. Universal quantified Lean 4 theorems and empirical hardware/model evaluations are not executed or claimed by this bundle.

---

## 3. R5 Negative Controls & Logic-Mutation Tamper Refusal

- **In-Module Adversarial Controls:** `13/13` killed (`0` survived). Every control invokes a live verification function (`verify_eighth_turn`, `verify_zsqrt3_hawking_page`, `verify_pt13_schur`, `verify_app_g_row8`, `verify_hex_lattice`, `verify_cutoff_counterterm`, `verify_scope_guard`) with adversarial inputs (including an orthogonal order-4 rotation failing `R^4 = -I` and a non-orthogonal shear conjugate $P R_8 P^{-1}$ passing $M^4 = -I$ and $M^8 = I$ while failing Gram orthogonality).
- **Logic-Mutation Suite ([`test_schur_hagedorn.py`](test_schur_hagedorn.py)):** Exercises both in-process primitive perturbations and source-level mutations (formula perturbations and guard removals on temporary copies of [`verify_schur_hagedorn.py`](verify_schur_hagedorn.py)), verifying fail-closed refusal (`RC != 0`) and `0` stdout bytes across `-I -B`, `-I -O -B`, and `-I -B -W error`.
