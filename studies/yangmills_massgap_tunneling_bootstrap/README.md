# Exact Rational Spectral Brackets for the $x^2y^2$ Yang–Mills Quantum-Mechanics Model and the 1D Double Well

**Scope.** This is a two-degree-of-freedom quantum-mechanical model. It is not a quantum field theory, it is not 1+1-dimensional Yang–Mills gauge theory, and it says nothing about the 4D Clay Millennium Yang–Mills mass-gap problem. Strict positivity of the gap for this operator is already known (compact resolvent, Simon 1983; non-degenerate ground state by Perron–Frobenius). The new result here is the rigorous rational spectral bracket, and it is conditional on standard but unformalised functional analysis (see the Lean scope note).

Non-compact flat valleys and exponentially small barrier splittings break floating-point spectral solvers from opposite ends. In the spatially homogeneous two-dimensional $SU(2)$ Yang–Mills mechanics Hamiltonian
$$H_{\mathrm{YM}} = p_x^2 + p_y^2 + x^2 y^2,$$
the potential vanishes along the entire $x$- and $y$-axes, yet quantum confinement forces a purely discrete spectrum with a strictly positive mass gap $\Delta E = E_1 - E_0 > 0$ (Simon 1983). In the one-dimensional symmetric double-well
$$H_{\mathrm{DW}}(a) = p^2 + (x^2 - a^2)^2,$$
instanton tunnelling splits the even ground state $E_0^{(+)}$ and the odd first excited state $E_1^{(-)}$ by $\Delta E_{\mathrm{tun}}(a) \sim e^{-4 a^3 / 3}$; by $a = 3$, the splitting sits at $4.49 \times 10^{-14}$ against eigenvalues near $5.94$, so standard IEEE-754 double precision loses almost all significant digits and frequently flips the sign of $E_1^{(-)} - E_0^{(+)}$ altogether.

This study provides self-contained, zero-float exact rational ($\mathbb{Q}$) spectral certificates for both Hamiltonians, verified bit-for-bit identically across two independent zero-float implementations (pure-stdlib Python and standalone ISO C11 with zero `<math.h>` or floating-point types), backed by an exact Graded Diagonal Congruence Bareiss criterion, a 1,200-instance adversarial numerical audit, 22 strict mutation tests, and 25 formalised Pure-`Init` Lean `4.36.0` theorems.

## Certified Brackets

### 1. Certified Spectral Bracket for the $x^2y^2$ Yang–Mills Quantum-Mechanics Model ($H_{\mathrm{YM}} = p_x^2 + p_y^2 + x^2 y^2$)

Under the dihedral symmetry group $D_4$ acting on $(x, y)$, $L^2(\mathbb{R}^2)$ decomposes into five irreducible representations: $A_1$ (even–even, $x \leftrightarrow y$ symmetric), $A_2$ (odd–odd, antisymmetric), $B_1$ (even–even, antisymmetric), $B_2$ (odd–odd, symmetric), and the doubly degenerate vector sector $E$ (odd–even $\oplus$ even–odd). An unconditional proof of the global mass gap must certify not only that $E_0(A_1) < E_0(E)$, but also that every other sector floor and the first excited state within $A_1$ lie strictly above $E_0^{\mathrm{UB}}(E)$.

| Spectral quantity | Exact certified lower bound | Exact certified upper bound | Certification mechanism |
| :--- | :--- | :--- | :--- |
| $E_0(A_1)$ | `1.1081659965` | `1.1082240760` | Hermite–Galerkin Rayleigh–Ritz + Temple–Kato (seeded by $E_1(A_1) > 21/8$) |
| $E_0(E)$ | `2.3767983456` | `2.3786777750` | Exact Weyl-algebra dual PSD (`8` blocks, `0` residual) + Hermite Rayleigh–Ritz |
| $E_1(A_1)$ | `3.3428152404` (`> 21/8`) | `3.5234375000` (`451/128`) | Boxed Bazley–Fox deflation + Kato 1949 interior dichotomy + $2\times 2$ Courant–Fischer |
| $E_0(B_1)$ | `3.0411249248` | `3.0564026695` | Exact Weyl-algebra dual PSD (`10` blocks, covers $\min(E_0(B_1), E_0(A_2))$) |
| $E_0(B_2)$ | `5.0097481785` | `5.0112812186` | Exact Weyl-algebra dual PSD (`10` blocks, covers $\min(E_0(B_2), E_0(A_2))$) |
| **Global spectral gap $\Delta E = E_1 - E_0$** | **`1.2685742696`** | **`1.2705117785`** | **Certified across all $D_4$ irreps (`38/38` Weyl blocks PD)** |

All four Weyl-algebra dual sectors (`A1_O1xO1`, `E_O3xO1`, `B1_O3xO3`, `B2_O3xO3`) close with zero residual terms across all `38` facial-reduction blocks (`Y = Q Y_t Q^T`), while boxed Bazley–Fox Dirichlet–Neumann confinement on $[-L, L]^2$ certifies the strip floor $h_{\mathrm{strip}} > 15/4$, $E_1(A_1) > 21/8 = 2.625 > E_0^{\mathrm{UB}}(E)$, and $E_2(A_1) > 15/4$. Combining $\beta = 15/4 \le E_2(A_1)$ with the Kato 1949 interior dichotomy (formalised without requiring orthogonality to $E_0$) sharpens $E_1(A_1)$ from $21/8$ to $3.3428152404$.

### 2. 1D Double-Well Instanton Tunnelling ($H_{\mathrm{DW}}(a) = p^2 + (x^2 - a^2)^2$)

Parity $x \mapsto -x$ decouples the even and odd subspaces identically; boxed Bazley–Fox lower bounds certify excited floors $\beta^{(+)} \le E_2^{(+)}$ and $\beta^{(-)} \le E_3^{(-)}$ in each parity sector, and Temple–Kato paired with exact rational Hermite–Galerkin trial vectors certifies strictly positive tunnelling splittings across 14 orders of magnitude:

| Barrier $a$ | $\beta^{(+)} / \beta^{(-)}$ | $E_0^{(+)}$ certified bracket | $E_1^{(-)}$ certified bracket | Certified $\Delta E_{\mathrm{tun}} = E_1^{(-)} - E_0^{(+)}$ |
| :---: | :---: | :---: | :---: | :---: |
| `1` | `4 / 7` | `[1.1377858481, 1.1377858482]` | `[2.7130278977, 2.7130278978]` | `[1.575242049579e+00, 1.575242049580e+00]` |
| `3/2` | `5 / 7` | `[2.5830258609, 2.5830258610]` | `[2.8656607527, 2.8656607528]` | `[2.826348917622e-01, 2.826348917623e-01]` |
| `2` | `9 / 9` | `[3.8636692793, 3.8636692794]` | `[3.8651856547, 3.8651856548]` | `[1.516375420613e-03, 1.516375420614e-03]` |
| `5/2` | `12 / 12` | `[4.9168620795, 4.9168620796]` | `[4.9168621869, 4.9168621870]` | `[1.074831781410e-07, 1.074831781411e-07]` |
| `3` | `14 / 14` | `[5.9432302823, 5.9432302824]` | `[5.9432302823, 5.9432302824]` | `[4.487224860236e-14, 4.487224860238e-14]` |

At $a = 3$, the first ten decimal digits of $E_0^{(+)}$ and $E_1^{(-)}$ are identical, yet exact rational arithmetic separates the two brackets cleanly with a width of $2 \times 10^{-26}$ relative to the eigenvalue scale.

## Graded Diagonal Congruence Bareiss and the Wilkinson–Tunnelling Cliff

On high-degree polynomial moment matrices, clearing denominators row-by-row multiplies entries by massive common factors, causing intermediate Bareiss determinant bit-widths to explode as monomial degree increases. Because positive diagonal congruence $M \mapsto D M D$ ($D = \operatorname{diag}(d_0, \dots, d_{n-1})$, $d_i > 0$) preserves Sylvester inertia identically — every leading principal minor transforms as $\det((DMD)_k) = (\prod_{i<k} d_i)^2 \det(M_k)$ — scaling each row and column by exact powers of two matching its diagonal scale and GCD-normalising rational rows eliminates artificial bit growth without changing the exact positivity decision.

Across the 16 benchmark graded Hankel/Gram matrices bundled in `results/wilkinson_tunneling_cliff.json`:

- **Exact agreement:** `16/16` positive-definiteness decisions identical between raw Bareiss and Graded Diagonal Congruence Bareiss.
- **Peak integer bit-width reduction:** `1,224.81` bits (raw) down to `41.38` bits (graded) — a **`29.60×`** reduction.
- **Runtime speedup:** **`9.08×`** in standalone C11 (`47.9 ms` raw vs `5.27 ms` graded) and **`4.19×`** in pure Python.

Across the **two adversarial families with an exact-$\mathbb{Q}$ counterpart** (`800` instances; `python/wilkinson_tunneling_audit.py --verify-only --results-dir results` checks the stored counters, re-runs `24` stored challenge matrices plus the `16` benchmark matrices, and does not regenerate or re-score the instances), standard IEEE-754 double precision fails `263/800` times against `0/800` exact-$\mathbb{Q}$ errors (pooled exact McNemar $\log_{10} p = -78.87$). A third `400`-instance deep-barrier family is a **binary64-only failure census**: no exact counterpart solves the same problem, so it carries no exact-error or McNemar statistic.

| Adversarial family | Instances | `f64` errors | Exact-$\mathbb{Q}$ errors | Holm-adjusted $\log_{10} p$ | Failure mode |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `dw_monomial_hankel_wilkinson` | 400 | 187 (`88` false non-PD, `99` false PD) | 0 | `-55.69` | Monomial Hankel conditioning ($\kappa \approx 7.88 \times 10^{19}$) |
| `dw_instanton_tunneling_signflip` | 400 | 165 (`100` monomial + `65` Hermite sign flips) | n/a (census) | n/a | Deep-barrier cancellation ($a \approx 3.02$: `f64` reports $-3.46 \times 10^{-14}$ vs a rounded-vector Rayleigh estimate $+2.21 \times 10^{-14}$) |
| `ym_2d_graded_gram_wilkinson` | 400 | 76 (`75` false non-PD, `1` false PD) | 0 | `-22.58` | High-degree 2D graded Weyl Gram near-singularity |
| **Pooled (families with exact counterpart)** | **800** | **263** | **0** | **`-78.87`** | **Zero exact rational misclassifications in the compared families** |

## Formal Verification Scope (Pure-`Init` Lean `4.36.0`)

`lean/MassGapTunnelingCerts.lean` formalises **25 theorems** directly over Lean `4.36.0` `Init` with zero Mathlib imports, zero `sorry`, zero `axiom`, zero `omega`, and zero `native_decide`. Every theorem is checked by `lean/VerifyAxioms.lean` and replayed independently via `leanchecker --fresh` to depend at most on `propext` (with `d4_a2_dual_coverage` axiom-free `[]`, and zero `Classical.choice`, `Quot.sound`, `sorryAx`, or `Lean.ofReduceBool`):

- **Spectral bounds & parity decoupling (Theorems 1–11):** Temple–Kato pointwise and finite-sum identities, ground-state lower bound, Kato 1949 interior eigenvalue dichotomy (without assuming orthogonality to lower eigenstates), exact even/odd parity decoupling, min-max gap positivity, all-sector $D_4$ ordering (the Lean name `d4_unconditional_sector_ordering` means only that no sector-ordering assumption is made), and dual $B_1/B_2$ coverage of $A_2$.
- **Graded diagonal congruence & Sylvester/Bareiss algebra (Theorems 12–19):** Exact quadratic-form congruence, forward and division-free converse PD preservation ($M \succ 0 \iff D M D \succ 0$), exact $2\times 2$ and $3\times 3$ congruence determinant laws, facial-reduction Cholesky congruence ($Q Y_t Q^T \succeq 0$), exact $2\times 2$ Bareiss–Sylvester criterion, and $2\times 2$ Courant–Fischer upper bound certification.
- **Operator enclosure, deflation & Weyl duality (Theorems 20–25):** Division-free Newton–Schulz inverse lower bound ($G^{-1} \succeq 2K - K G K$), Gershgorin diagonal dominance PSD enclosure, rank-1 and rank-2 Weyl deflation positivity, Weyl-algebra dual certificate soundness, and symmetrised KMS contraction identity.

Scope note: the Lean development proves the underlying exact finite-dimensional algebraic, congruence, deflation, and spectral-ordering laws over $\mathbb{Z}$; the infinite-dimensional continuum bridge (self-adjointness, $D_4$ decomposition, Dirichlet–Neumann bracketing on $[-L, L]^2$, and standard Weyl-algebra operator representation) follows established functional-analytic results (Simon 1983; Kato 1949; Bazley & Fox 1961), while every rational certificate matrix and polynomial identity is audited exactly by the Python/C11 verifiers. The certified bracket is therefore a computer-assisted rigorous result conditional on that unformalised operator theory.ited directly by the independent zero-float Python and C11 verifiers.

## Reproducing Everything Locally

Run the full self-contained verification harness from the repository root:

```bash
bash studies/yangmills_massgap_tunneling_bootstrap/check.sh
```

`check.sh` executes seven gates in sequence without leaving build artefacts inside the repository:
1. Static hygiene (file sizes `< 700 KiB`, zero CRLF, zero symlinks, zero bare `assert`s via AST walk, zero `float`/`double`/`<math.h>` in the C11 verifier, zero floating-point imports in the Python verifier).
2. Cryptographic manifest check (`sha256sum -c SHA256SUMS`).
3. Compilation of `c/ym_massgap_cert.c` under both `-std=c11 -O2 -Wall -Wextra -Werror` and `-std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror`.
4. **5-way byte-for-byte parity** (`cmp -s`) across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, C11 `-O2`, and C11 `ASan/UBSan`.
5. C11 Graded Diagonal Congruence Bareiss benchmark (`16/16` PD agreement, `>= 3×` speedup and bit-width reduction).
6. **22-mutation adversarial test suite** (`tests/test_massgap_mutations.py`, `22/22` killed across all three isolated Python modes and C11) plus `--verify-only` internal-consistency checking of the Wilkinson–tunnelling cliff counters and re-run of `24` stored challenge matrices.
7. Pure-`Init` Lean `4.36.0` build (`lake build MassGapTunnelingCerts && lake build VerifyAxioms`), external kernel verification (`leanchecker --fresh`), and strict axiom check (`VerifyAxioms.lean`).

## Directory Layout

- `python/generate_certs.py` — deterministic certificate generator producing `results/ym_massgap_certs.json` and `results/dw_tunneling_certs.json`.
- `python/ym_massgap_exact.py` — zero-float, pure-stdlib Python verifier (`--verify-all`).
- `python/wilkinson_tunneling_audit.py` — generator for the 1,200-instance Wilkinson–tunnelling cliff audit and `--verify-only` consistency checker for its stored results.
- `c/ym_massgap_cert.c` — standalone zero-float ISO C11 verifier (`--verify-all`, `--bench-graded`) with custom arbitrary-precision integer and rational arithmetic.
- `lean/MassGapTunnelingCerts.lean`, `lean/VerifyAxioms.lean`, `lean/lakefile.toml`, `lean/lean-toolchain` — 25 Pure-`Init` Lean `4.36.0` theorems and axiom audit.
- `tests/test_massgap_mutations.py` — 22 strict semantic mutations across Python and C11.
- `results/{ym_massgap_certs.json,dw_tunneling_certs.json,wilkinson_tunneling_cliff.json}` — verified exact rational certificates and numerical cliff dataset.
- `check.sh` and `SHA256SUMS` — one-command verification suite and SHA-256 manifest.
