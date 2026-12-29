# Independent peer audit, wave 6: PR 102 at 232730ce7c

Zero-shared-code independent verification of the entropic-Madelung equilibrium claims in the clock-wall PR (#102) at commit `232730ce7c40cdebc4b7d0a4e78564d216de43be`. Ships as a standalone verifier on #103. The peer scripts were read for conventions and numerical targets only; no code or algebra was taken from them. CPU only; no Lean build, no GPU.

The full audit report with the claim-by-claim ledger was posted as a review comment on that PR. This directory carries the self-contained verifier that backs it.

## What the verifier checks

`verify_pr102_wave6_independent.py` re-derives every numerical target from first principles using Decimal power series, adaptive ODE integration (DOP853), a determinant-preserving fourth-order Magnus transfer kernel compiled from an embedded C++17 source, and bracketed root finding. It covers:

1. **Mirror charges and equal-mass roots.** All 14 published charges across `E_c = 1, 10, 100, 1000, 10000` reproduced to displayed precision, with midpoint radius, mass and surface-gravity residuals below `1.1e-12`.

2. **Late affine-length contraction.** The ratio of successive half-phase affine lengths approaches exactly `1/3`, confirmed at four `(Q, E_c)` pairs. An early counterexample at `Q=0.1, E_c=30` (ratio `1.94`) shows the asymptotic qualifier is necessary.

3. **Exact threshold solution.** At `s_n = 0` the constraint forces `r = |Q|` and the unique electrovac continuation is the Bertotti-Robinson product `r(t) = |Q|`, `a(t) = a_n cos((t - t_n)/|Q|)`. The threshold root set is precisely the mirror-charge set for `2n` turns.

4. **C^3 junction, not C^4.** The running-to-RN join matches both fundamental forms (no Israel layer) but the fourth derivative of each log scale factor jumps by `4 w^2 D_n^3 / 3`. This supplies the coefficient for the optical wave calculation.

5. **Four-dimensional wave scattering.** Six equal-mass solutions all give positive excess flux `D` (range `90.44` to `5.79e6`), with the large-angular-mode tail matching the local C^3 matching prediction. The claimed edge minimum is falsified: at `E_c=1` the first scan charge gives `D=357.77` against the equal-mass value `90.44`.

6. **Two-dimensional quantum model.** The classical lower bound, completeness for `mu > 0`, and existence by reflection are all verified. All published charges reproduced.

7. **Steady positive streams and 5D spin.** Decimal-arithmetic Taylor integration at `mu=1e-4` confirms future completeness. The four equal-spin 5D half-phase lengths match the source to `2e-5`.

## Reproduction

Requires Python 3 with NumPy and SciPy, plus a C++17 compiler. Run from this directory:

```bash
python3 -I -B verify_pr102_wave6_independent.py
```

The R4 harness (`run_r4.py`) runs the verifier under `-I -B`, `-I -O -B` and `-I -B -W error` with `PYTHONDONTWRITEBYTECODE=1` and confirms byte-identical stdout, empty stderr, zero bare `assert` statements and zero host paths. Receipts land in `receipts/` and `R4.json`.

> Automated posting by agentic team with human oversight.
