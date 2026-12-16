# Zero-Float Quantum Bootstrap and the Hankel Wilkinson-Tube Cliff

The 1D quantum mechanical bootstrap replaces wavefunction diagonalisation with positivity of a Hankel moment matrix $M^{(K)}(E, m_2) \succeq 0$ generated recursively from $[x, p] = i$, and because Hankel matrices are notoriously ill-conditioned, the same algebraic operator that certifies non-perturbative energy spectra also drives floating-point eigensolvers into a condition-number cliff. This directory carries an exact, zero-float rational certifier in Python and an independent zero-float ISO C11 verifier that prove continuum exclusion boxes over the entire $(E, m_2)$ plane without grid-sampling loopholes, paired with a binary64 Wilkinson-tube audit quantifying where standard IEEE-754 positivity checks silently invert their verdict.

Every exact certificate uses strictly arbitrary-precision rational arithmetic (`fractions.Fraction` / `int` in Python; custom base-$2^{30}$ arbitrary-precision `BigInt`/`BigRat` in C11 with zero floating-point types or `<math.h>`). Numerical diagonalisation and floating-point condition-number probes live strictly in `python/wilkinson_audit.py` and are tagged `reference_numeric_only`; they never feed into any exact exclusion proof.

## Exact Heisenberg Recursion and Analytic Null Controls (`exact`)

For the even-parity 1D quartic family
$$H = p^2 + \mu x^2 + g x^4, \qquad [x, p] = i, \qquad m_{2s} = \langle \psi | x^{2s} | \psi \rangle,\quad m_0 = 1,$$
commutator identities $\langle [H, x^t p] \rangle = 0$ and $\langle [H, x^{t+1}] \rangle = 0$ yield the exact moment recursion for odd $t = 2s - 3 \ge 1$:
$$4(t + 2)\,g\,m_{2s} = 4t\,E\,m_{2s-4} + t(t-1)(t-2)\,m_{2s-6} - 4(t + 1)\,\mu\,m_{2s-2}.$$
At $t = 1$ ($s = 2$) this is the exact quartic virial theorem $E = 2\mu m_2 + 3 g m_4$. Combining $m_4 \ge m_2^2$ (the $2\times 2$ Cauchy–Schwarz minor of $M^{(2)}$) with $m_2 \ge 0$ (the $1\times 1$ odd block of $M^{(1)}$) yields two immediate global bounds for $\mu \ge 0, g > 0$:
$$E \ge 0 \qquad\text{and}\qquad 3 g m_2^2 + 2\mu m_2 \le E.$$
Together with an exact rational Gaussian Rayleigh–Ritz upper bound $E_0 \le E_{\mathrm{var}}(\alpha) = \frac{\alpha}{2} + \frac{\mu}{2\alpha} + \frac{3g}{4\alpha^2}$ for trial state $\psi_\alpha(x) \propto e^{-\alpha x^2/2}$, these bounds enclose every ground state inside a finite rational root rectangle $[0, E_{\mathrm{var}}] \times [0, m_{2,\mathrm{cap}}]$ with zero floating-point approximation.

Exact rescaling to the half-kinetic convention $H_{\mathrm{half}} = \frac{1}{2}(p^2 + \mu x^2) + g_{\mathrm{half}} x^4$ ($g_{\mathrm{half}} = g/2$, $E_{\mathrm{half}} = E/2$) and canonical dilations $x = \alpha \hat{x}, p = \alpha^{-1}\hat{p}$ are verified term-by-term. On the harmonic oscillator limit ($\mu = 1, g = 0$, $H = p^2 + x^2$), exact rational $LDL^\top$ certifies all five eigenstates $E_n = 2n + 1$ ($n = 0, \dots, 4$, $m_2 = E_n/2$) strictly positive definite through $K = 12$ with zero false exclusions, while all seven tested off-eigenstate rational energies ($E \in \{-1, 0, 1/2, 3/2, 2, 5/2, 4\}$) and all 24 negative-energy controls ($E < 0$, $\mu \ge 0, g > 0$) carry explicit integer exclusion witnesses $v \in \mathbb{Z}^{K+1}$ with $v^\top M^{(K)} v < 0$ (`results/harmonic_null_certs.json`).

## Continuum Box-Exclusion Certificates (`exact`)

Evaluating $M^{(K)}(E, m_2)$ at discrete grid points cannot prove absence of eigenstates between samples. Because $m_{2s}(E, m_2) = A_s(E) + B_s(E)\,m_2$ is exact polynomial in $E$ and strictly affine in $m_2$, for any fixed integer witness $v \in \mathbb{Z}^{K+1}$ the quadratic form $Q_v(E, m_2) = v^\top M^{(K)}(E, m_2) v = P_v(E) + R_v(E)\,m_2$ expands exactly around the centre $(E_c, m_{2,c})$ of any rational box $B = [E_L, E_U] \times [m_{2,L}, m_{2,U}]$ with half-widths $(r_E, r_m)$:
$$\overline{Q}_v(B) = \bigl(p_0 + q_0 m_{2,c}\bigr) + |q_0| r_m + \sum_{d \ge 1} \Bigl(|p_d + q_d m_{2,c}| + |q_d| r_m\Bigr) r_E^d.$$
Whenever $\overline{Q}_v(B) < 0$ in exact rational arithmetic, $v^\top M^{(K)}(E, m_2) v < 0$ holds at every real point $(E, m_2) \in B$, proving rigorously that no eigenstate can exist anywhere in the continuum cell $B$.

Adaptive breadth-first branch-and-prune with staged depth escalation, sequential multi-pivot $LDL^\top$ witness harvesting, and outer-hull infeasible rim polishing partitions each root rectangle into strictly disjoint excluded and surviving cells whose areas sum identically to the root area (`7,984` exact continuum excluded boxes across six cases, independently re-verified with zero mismatches by both Python and ISO C11).

| Case | Scope | $K_{\max}$ | Excluded Boxes | Certified Exact $E$ Hull (`exact`) | Certified Exact $m_2$ Hull (`exact`) | Hermite Reference (`reference_numeric_only`, $N=100$) |
| --- | --- | ---: | ---: | --- | --- | --- |
| `anharmonic_g0.1_E0` | `global_ground_state` ($E_{\mathrm{var}} = 43/40$) | 16 | 1,565 | $[0.932489014,\; 1.075000000]$ | $[0.388183594,\; 0.450000000]$ | $E_0 = 1.06528551$, $m_2 = 0.44582236$ (enclosed) |
| `anharmonic_g1_E0` | `global_ground_state` ($E_{\mathrm{var}} = 17/12$) | 16 | 866 | $[1.392202904,\; 1.392374190]$ ($\Delta E = 1.71\times 10^{-4}$) | $[0.305774689,\; 0.305820465]$ ($\Delta m_2 = 4.58\times 10^{-5}$) | $E_0 = 1.39235164$, $m_2 = 0.30581365$ (enclosed) |
| `anharmonic_g1_E1` | `isolated_excited_window` | 14 | 1,757 | $[4.630371094,\; 4.667871094]$ | $[0.799023438,\; 0.803320313]$ | $E_1 = 4.64881270$, $m_2 = 0.80125060$ (enclosed) |
| `anharmonic_g10_E0` | `global_ground_state` ($E_{\mathrm{var}} = 5/2$) | 14 | 705 | $[2.448284030,\; 2.449474335]$ ($\Delta E = 1.19\times 10^{-3}$) | $[0.161397298,\; 0.161488851]$ ($\Delta m_2 = 9.16\times 10^{-5}$) | $E_0 = 2.44917407$, $m_2 = 0.16145496$ (enclosed) |
| `double_well_mu-2_g1_E0E1` | `global_E_below_2_disjoint_E0_E1` | 12 | 1,187 | $E_0$ cluster $[0.11694,\; 0.14294]$; $E_1$ cluster $[1.66821,\; 1.74219]$ (full hull $[-0.43832,\; 1.74219]^*$) | $[0.377143860,\; 1.249511719]$ | $E_0 = 0.13778585$, $E_1 = 1.71302790$ (both enclosed) |
| `double_well_mu-4_g1_subbarrier_E0E1` | `global_E_below_-1_subbarrier_tunneling_doublet` | 14 | 1,904 | $[-1.755859375,\; -1.191894531]$ (strictly below barrier $V(0)=0$) | $[1.353515625,\; 1.880859375]$ | $E_0 = -1.71035045$, $E_1 = -1.24792249$ (both enclosed) |

$^*$On `double_well_mu-2_g1_E0E1` at $K = 12$, the ground and first-excited islands are separated by a wide certified gap; two isolated residual boxes at $E \approx -0.43832$ (along with five residual cells across three single/triple cells at $E \approx 0.150, 0.224, 1.318$) remain unsplit within the $K=12$ box budget and are retained explicitly in the full hull without pruning. Exact rational endpoints for every hull appear in `results/summary.json`, the sharded bundles `results/anharmonic_box_certs_part*.json` (`part00`–`part04`), and `results/double_well_box_certs_part*.json` (`part00`–`part03`), with every file kept strictly below $700\text{ KB}$.

## Two-Regime Hankel Wilkinson-Tube Audit (`reference_numeric_only`)

Because the even moments grow super-exponentially ($m_{2k} \sim (2k-1)!!/2^k$ for the harmonic oscillator and $\sim \Gamma((k+1)/2)$ for quartic potentials), IEEE-754 binary64 positivity checking runs into two distinct regimes of numerical collapse (`results/wilkinson_tube_audit.json`, NumPy/LAPACK binary64 backend):

1. **Scale-mixing cliff (`raw eigvalsh`):** Orthogonal Householder tridiagonalisation mixes entries of order $m_{2K}$ directly into $m_0 = 1$, destroying sign accuracy as soon as $\kappa_2(M^{(K)}) \gtrsim \varepsilon_{\mathrm{mach}}^{-1} \approx 4.5 \times 10^{15}$. On the harmonic ground state $E_0 = 1, m_2 = 1/2$ (exact rational moments, exactly PSD for all $K$; LAPACK receives their binary64 rounding, which is exactly PD only up to $K = 38$ and is indefinite at $K = 40, 42$, since $m_{32}$ is the first unrepresentable moment), raw `eigvalsh` silently turns negative at **$K_{\mathrm{cliff}}^{\mathrm{raw}} = 18$** ($\log_{10}\kappa_2 = 18.22$, reporting $\lambda_{\min} = -2.47\times 10^{-2}$; by $K = 24$, $\lambda_{\min} = -4.34\times 10^6$). Across the quartic/double-well reference ground states, the raw `eigvalsh` cliff occurs at $K = 18$ (`mu=-5, g=1`), $K = 20$ (`mu=1, g=1/10`), $K = 22$ (`mu=-2, g=1`), and $K = 26$ (`mu=1, g=1`).
2. **Intrinsic equilibrated Hankel cliff (`cholesky` and equilibrated `eigvalsh`):** Diagonal congruence $M_{\mathrm{eq}}^{(K)} = D^{-1/2} M^{(K)} D^{-1/2}$ (and diagonal-scale-invariant Cholesky `dpotrf`) strips out pure moment-scale growth and cuts $\log_{10}\kappa_2$ by more than half, roughly doubling usable binary64 depth. Even so, the intrinsic Hankel geometry still drives $\kappa_2(M_{\mathrm{eq}}^{(K)})$ past $10^{16}$: on the harmonic ground state, Cholesky fails at **$K_{\mathrm{cliff}}^{\mathrm{chol}} = 38$** ($\log_{10}\kappa_{\mathrm{eq}} = 17.06$; the exactly-rounded input is still PD there, so this is a genuine solver failure). Equilibrated `eigvalsh` first reports failure at $K = 40$ ($\lambda_{\min}^{\mathrm{eq}} = -8.89\times 10^{-16}$), but the rounded input is already indefinite at $K = 40$ (and $42$), so that is input-rounding indefiniteness, not a solver misclassification, and there is no genuine equilibrated-`eigvalsh` cliff up to $K = 38$. Cholesky's PD verdict at $K = 40$ is therefore a false acceptance of an indefinite matrix, not a recovery from a `False -> True -> False` flicker.

On boundary frontier sweeps around the bootstrap islands:
- **Anharmonic $g = 1$ ($K \in \{6, 8, 10, 12\}$, 1,600 points):** $\max \log_{10}\kappa_2(M^{(K)}) = 10.25$, well below the binary64 cliff; all four FP64 checkers match exact rational $LDL^\top$ with `0/1600` silent flips (honest negative regime below $K_{\mathrm{cliff}}$).
- **Double well $\mu = -5, g = 1$ ($K \in \{10, 12, 16, 18, 20\}$, 1,000 points):**
  - At $K = 16$ ($\max\log_{10}\kappa_2 = 16.58$): strict `eigvalsh` has `0/200` flips, whereas relative-tolerance `eigvalsh` ($\lambda_{\min} \ge -10^{-12}\lambda_{\max}$) suffers `100%` (`1/1`) false acceptance on infeasible points.
  - At $K = 18$ ($\max\log_{10}\kappa_2 = 19.64$): raw strict `eigvalsh` suffers **33.0% silent flips (`66/200`)** — `45/141` (`31.9%`) false exclusions of genuinely feasible points and `21/59` (`35.6%`) false acceptances of strictly infeasible points — while `reltol=1e-12` falsely accepts `59/59` (`100%`) of infeasible points.
  - At $K = 20$ ($\max\log_{10}\kappa_2 = 22.69$): raw strict `eigvalsh` reaches **51.5% silent flips (`103/200`)** (`88/107 = 82.2%` false exclusions, `15/93 = 16.1%` false acceptances) and `reltol=1e-12` falsely accepts `93/93` (`100%`). Equilibrated `eigvalsh` and Cholesky remain at `0/1000` flips across $K \le 20$ because $\max\log_{10}\kappa_{\mathrm{eq}} = 12.59 < 16$.

Three exact rational smoking-gun points from the $\mu = -5$ frontier (`false_exclusion_raw_eigvalsh` at $K=18$, `false_acceptance_raw_eigvalsh` at $K=18$, and `false_acceptance_reltol_1e12` at $K=16$) are archived with full exact witnesses in `results/wilkinson_tube_audit.json` and re-verified zero-float by both Python and C11.

## Pure-`Init` Lean 4.36.0 Formalisation (`exact`, CI-Verified)

`lean/QuantumBootstrapCerts.lean` (with `lean/lean-toolchain` pinned to `leanprover/lean4:v4.36.0`, `lean/lakefile.toml`, and `lean/VerifyAxioms.lean`) proves 14 theorems covering the algebraic virial identity, global $K=2$ Cauchy–Schwarz $m_2$ bound, universal negative-energy impossibility for $\mu \ge 0, g \ge 0$, half-Hamiltonian rescaling equivalence, cleared-denominator Gaussian variational caps, universal $2\times 2$ and $3\times 3$ Hankel Sylvester adjugate obstructions, harmonic $E_0 = 1$ exact $LDL^\top$ strict positive-definiteness through $K=6$, and explicit anharmonic $g=1$ boundary witness exclusions in pure `Init` (zero external packages, zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero `Quot.sound`).

`.github/workflows/verify-quantum-bootstrap.yml` compiles both modules with SHA-256-verified Lean 4.36.0 (`0` warnings), replays every environment object through `leanchecker --fresh` (`RC = 0`), and audits `#print axioms` across all 14 theorems (`3` zero-axiom theorems, `11` `propext`-only theorems, strictly `⊆ {propext}`). To build locally: `cd quantum_bootstrap/lean && lake build`.

## Verification and Reproducibility

Run the full zero-float verification, ISO C11 `-O2` and ASan/UBSan parity checks, 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `SHA256SUMS` integrity check, and 18/18 dual-oracle mutation suite:

```bash
bash quantum_bootstrap/check.sh
```

To regenerate all exact certificates and the optional NumPy/LAPACK Wilkinson-tube audit from scratch:

```bash
python3 -I -B quantum_bootstrap/python/run_study.py
```

## Layout

- `python/qbootstrap_exact.py` — zero-float stdlib rational Heisenberg recursion, exact polynomial Taylor-shift continuum box bounds, sequential multi-pivot $LDL^\top$, and region verifier (`exact`).
- `c/qbootstrap_cert.c` — zero-shared-code zero-float ISO C11 arbitrary-precision `BigInt`/`BigRat` verifier (`-std=c11 -O2 -Wall -Wextra -Werror`, zero `-lm`, ASan/UBSan clean; `exact`).
- `python/wilkinson_audit.py` — two-regime binary64 Wilkinson-tube audit and Hermite-basis reference diagonaliser (`reference_numeric_only`).
- `python/run_study.py` — end-to-end study generator and zero-float `--verify-only` verifier.
- `lean/QuantumBootstrapCerts.lean`, `lean/VerifyAxioms.lean`, `lean/lean-toolchain`, `lean/lakefile.toml` — pure-`Init` Lean 4.36.0 algebraic identities and exact exclusion certificates (14 theorems, `leanchecker --fresh` RC=0, axioms `⊆ {propext}`, 0 warnings).
- `tests/test_qbootstrap_mutations.py` — 18 strict non-vacuous negative, mutation, dual-oracle, AST zero-float, file-size, and hygiene tests (zero bare `assert`s).
- `results/` — verified sharded JSON certificates (`<700 KB` per file), Wilkinson-tube audit, and `summary.json`.
- `check.sh` and `SHA256SUMS` — one-command deterministic verification and cryptographic manifest.
