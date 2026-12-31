# Attack on the bounce-size formula

Independent check of the unregistered formula `A_min ~ A_- exp((2/3) sqrt(c1/Ec))`
from `CHARGE_AND_SPIN.md` section 3 (thread #102). Zero shared code with the
original study: Python stdlib only (`math`, `decimal`, `fractions`), no bare
asserts, every check recorded by name.

## What was tested

The formula balances two links. General relativity shrinks the cross-section
towards the inner-horizon area `A_-` as `|K|` grows (`ln(A/A_-) = c1/K^2` to
leading order), and the clock wall grows it with phase (`phi^2/(9 Ec)`).

The formula is the minimum of the sum. This study re-derives each link exactly
where possible and measures the error of the balance on a grid of `(Q, a, E_c)`:
pure Reissner-Nordstrom (`a = 0`), slow spin (`a = 10^-3`, `10^-2`), larger
spin, and `E_c` from 3 to 10^7.

## Findings

1. Leading exponent exact. The identity
   `c1/x + x/(9Ec) - (2/3)sqrt(c1/Ec) = (x - 3 sqrt(Ec c1))^2 / (9 Ec x)`
   is a perfect square, so the minimum is `(2/3) sqrt(c1/Ec)` at
   `phi^4 = 9 Ec c1`, with no prefactor or constant correction at leading
   order. The first correction is multiplicative, `exp(O(eps))` with
   `eps = sqrt(c1/Ec)`.

2. The error law is O(eps) relative in the log, not O(c1/Ec). The dominant
   controlled term is the `phi = |K|` identification inside the GR link,
   which contributes `+(4/3) eps` (measured residual/eps converges to 1.334
   as eps goes to 0).

3. The exact wall link is `W(phi) = -(4/3) ln cos(w phi/2)` with
   `w^2 = 2/(3Ec)`; its next term `+phi^4/(324 Ec^2)` adds `+1/24 eps`.

4. The exact GR link for `a = 0` (`r = 1 - d cos v`, `v - d sin v = 1/K`)
   has the next coefficient for the proper-time slices (not constant-K slices), `c2 = -7d^2/(12 r_-^6) - d/(12 r_-^5)`, verified
   numerically against Richardson extraction to 1e-17; it subtracts about
   `0.11 eps`. The historical patchwork estimate is superseded by the [constant-K calculation](../kerr_newman_kappa_spin/README.md).

5. Hard regime boundary, exact for `a = 0`. At `r = r_-` the homogeneous
   constraint gives `s^2 = (E - 4 c1)/6`, and the required `E` is maximized
   at `r_-`, so `E_c >= 4 c1` (equivalently `eps <= 1/2`) is necessary for
   any slice to reach the inner horizon; below it the derivation has no
   valid balance point.

6. The worst published counterexample (`Q=0, a=0.3, E_c=30`) sits at
   `E_c/(4c1) = 0.034`; all nine registered cases satisfy the boundary
   (smallest margin 1.17, for `(0.5, 0.5, 30)`). The boundary is exact only
   without spin: `(0.7, 0.3, 30)` sits at 0.84 with small error, so spin
   apparently relaxes it.

7. Spin at next-to-leading order enters `c1` through the growth term at
   `O(a^2)` and the tilt term at `O(a^4)` (tilt is -130% of `c1` for
   `(0, 0.3)`, -0.008% for `(0.9, 0.1)`); the wall link in the derivation
   carries no spin at all.

8. The historical bracketing estimate placed the `c2(Q, a)` effect at about +/-7% of the
   residual at small eps (bracketed over `0`, `-c1^2/4`, `-7c1^2/12`,
   `+c1^2/4`, minimized only where `K^2 >= 4 c1`).

9. Cross-check against the published numbers: my quadrature reproduces the
   published `c1`, `A_-` and formula columns to their printed digits. At
   `E_c = 10^7` the charged cases match the patchwork residual (measured
   0.0-0.1% vs predicted 0.06-0.12%).

10. The spin-dominated cases at `E_c = 10^7` are 12-16x larger than the
    patchwork predicts (measured 0.3%, 1.3%, 7.1% vs predicted 0.02%, 0.08%,
    0.6%). The earlier explanation was wrong: the [second-order calculation](../kerr_newman_kappa_spin/README.md) accounts for these spin residuals.

## Superseded formula

The earlier proposed correction with a constant kappa near 1.2 is withdrawn.
The coefficient quoted above concerns proper-time slices, not constant-K
slices. The [follow-up calculation](../kerr_newman_kappa_spin/README.md)
corrects both points and shows that kappa is not constant. The condition
`E_c >= 4 c1` was derived only for the spherical sector; it does not validate
the withdrawn correction throughout that regime.

## Files and verification

- `amin_attack.py`: the whole study in one file, stdlib only. Prints JSON;
  exit status 0 if and only if all checks pass.

- `OUTPUT.json`: exact stdout of a passing run.

- `run_r4.py`: runs the script under three interpreter profiles (`-I -B`,
  `-I -O -B`, `-I -B -W error`), requires exit 0, empty stderr and
  byte-identical stdout, and writes `R4.txt`. `--check` re-verifies it.

- `R4.txt`: parity receipt carrying the stdout SHA-256.

- `SHA256SUMS`: covers every file in this directory.

## Scope and limits

The exact GR link holds for `a = 0` under the original heuristic (proper
time `1/|K|` from the horizon); the exact wall link holds for the
homogeneous uncharged reduction.

No published case is fully exact, since every case with an inner horizon
mixes charge and spin. Spin enters at next-to-leading order through
`c2(Q, a)`, which the original derivation does not compute, so it is
bracketed rather than derived.

Raw `follow` slice dumps are not present in the thread, so the cross-check
uses the published `follow` and `smallest` summary tables.
