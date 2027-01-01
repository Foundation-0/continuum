# Hurwitz Kreiss constants, dyadic entropy horizons and the viscous shell-flux obstruction

This study proves exact closed forms for the Kreiss constant of every stable real two-by-two matrix. It gives the asymptotic law for strictly upper-triangular generators in any dimension. It separates three phenomena often conflated: transient amplification, lattice coarse-graining entropy, and instrument bin escape. It corrects the viscous shell-flux identity, source-free only at zero viscosity.

All arithmetic is exact. Two independent Python programs verify every claim: one uses float resolvent grids, the other uses only integer and rational arithmetic with zero shared code.

## The general two-by-two Hurwitz Kreiss constant

Take a real stable matrix `L = [[-p, c], [e, -q]]` with `p, q > 0` and determinant `D = pq - ce > 0`. Write `m = p + q`, `b = |c - e|`, and `delta = hypot(p - q, c + e)`. The entry and operator Kreiss constants are:

```
K_12 = |c| / (m + 2 sqrt(D))

K_op = 1                              if delta <= m
     = (m^2 + b^2) / (2 b sqrt(D) + m delta)   otherwise
```

The condition `delta <= m` is exactly the condition that the numerical abscissa is non-positive, which is exactly `K_op = 1`. When `e = 0` the formulas reduce to `b = |c|`, `delta = hypot(p - q, c)`, and `delta <= m` becomes `c^2 <= 4pq`.

The entry law holds for every stable real two-by-two matrix, including reverse-coupled draws where `ce < 0`.

The proof reduces the complex resolvent supremum to the real axis. For the entry, the squared determinant modulus at `z = x + iy` is minimised at `y = 0` on the relevant branch, and `x |c| / (x^2 + mx + D)` attains its maximum at `x = sqrt(D)`.

For the full norm, the smaller eigenvalue of the Gram matrix `(zI - L)*(zI - L)` is minimised on the real axis, and `1/K_op` becomes the infimum over `h >= 0` of the smallest singular value of `I - hL`, a convex scalar function whose minimum gives the closed form.

## The n-by-n strictly upper-triangular asymptotic law

For a strictly upper-triangular nilpotent `S` and positive diagonal `A`, write `L = S - nu A` and `B = (zeta I + A)^{-1}` for `Re(zeta) > 0`. The weighted resolvent at `z = nu zeta` expands as a finite sum of terms `nu^{-j} Re(zeta) B (S B)^j`.

Let `h` be the largest index `j` for which `B (S B)^j` is not identically zero after all signed paths are summed. Then `nu^h K` tends to `sup_{Re(zeta) > 0} Re(zeta) ||B (S B)^h||` as `nu` tends to zero.

The leading constant is strictly positive. For `A = a I` and `h >= 1` this constant equals `||S^h|| h^h / (a^h (h+1)^{h+1})`, attained at `zeta = a/h`.

Graph depth alone can overestimate the exponent: a signed diamond with paths `1 -> 2 -> 4` and `1 -> 3 -> 4` of opposite unit products has `S^2 = 0`, so equal middle rates give `h = 1` while unequal middle rates give `h = 2` with the same shear.

## Rational-minor certification of gain windows

For a shear `U = I + s E_12` and diagonal contraction `D = diag(x, y)` with `x != y`, the retracing `R = U^{-1} D U` expands in spectral norm exactly when `s^2` exceeds `Q_R = (1 - x^2)(1 - y^2) / (x - y)^2`.

The two-pass map `M = R D` expands exactly when `s^2` exceeds `Q_M = Q_R (1 + x^2)(1 + y^2) / y^2`.

At `x = 1/2`, `y = 1/4` these are `Q_R = 45/4` and `Q_M = 3825/16`. The witness `s = 3` gives `s^2 = 9 < 45/4` so `R` contracts, while `s = 15` gives `s^2 = 225` with `45/4 < 225 < 3825/16` so `R` expands but `M` contracts. Non-normality alone does not force growth; the exact threshold decides.

For the planar family with rates `(a, b) = (9, 1)`, damping `v = 99/100`, and shear `s = 4/3`, the two-pass gain exceeds one exactly on the band `k = 4..17`. Swapping to `(a, b) = (1, 9)` with the same `|s|` is safe on `k = 1..24`.

For the triple family `exp((7/3) N)` with rates `(11, 4, 1)` and `v_0 = 32/33`, gain occurs exactly on `{2} union {8..13}`. The weight-4 norm crosses one between dwell 31 and dwell 32. All of these windows are certified by exact rational minor determinants, not floating-point sampling.

## Separation of transient amplification from lattice entropy and instrument cliffs

Three different mechanisms produce apparent growth or entropy, and they must not be conflated.

**Kreiss transient amplification.** For `L = [[-nu a, sigma], [0, -nu b]]` the spectrum stays in the left half-plane for every `nu > 0`, yet the numerical abscissa is positive iff `nu < sigma / (2 sqrt(ab))`. The transient peak scales as `1/nu` with locked product `nu * off_* = (sigma/b) (a/b)^{a/(b-a)}`. The entry Kreiss constant scales as `1/nu` with `nu * K_12 = sigma / (sqrt(a) + sqrt(b))^2`.

**Exact-lattice 2-adic coarse-graining entropy.** On `Z / 2^m Z` with hidden subgroup of size `2^r` and shear `(x, y) -> (x + s y, y)`, the one-step image has exactly `(m - r - v_2(s))_+` bits, where `v_2(s)` is the 2-adic valuation of `s`. The first step is unambiguous iff `r >= m - v_2(s)`, and then every later step is also safe.

The odd part of `s` is invisible to this law: `s = 128 = 2^7` gives fewer bits than `s = 1` or `s = 129` at the same `r`. There is no `B/Gamma` clock; the horizon is zero steps or infinite.

**Continuous ULP bin-escape cliff.** A round-to-nearest ball of radius `2^{-(B+1)}` centred in a unit bin, stretched by a factor `Gamma`, meets more than one bin iff `Gamma * 2^{-B} > 1`. The constant in front of `Gamma 2^{-B}` is exactly `1`.

At `Gamma = 9.449407874211548` the switch occurs between `B = 3` and `B = 4`. Past `B = log2(Gamma)` the loss interval is empty: the peak itself stays in one bin. This is a hard horizon, not a slow leak.

The lattice law depends only on `v_2(s)` and never sees viscosity. The instrument cliff moves when viscosity inflates `Gamma`. The Kreiss transient lives in the continuous generator. These are independent observables.

## The corrected viscous shell-flux identity

On shells `sigma = log k` with energy density `rho` and flux `Pi`, the viscous balance reads `d rho / dt + d Pi / d sigma = -2 nu e^{2 alpha sigma} rho`. The right-hand side is multiplication by a function of `sigma`. It is zero for all `rho` iff `nu = 0`. A flux that does not depend on `nu` cannot cancel it.

The corrected flux carries a plus sign:

```
Pi_nu = Pi + integral^sigma 2 nu e^{2 alpha s} rho ds
```

Differentiating the integral cancels the sink. A minus sign would double it. The correction depends on `nu` and on the profile below `sigma`, and it changes the outgoing boundary flux.

No local counterterm vanishing at both endpoints of an interval can cancel the source for positive mass and positive viscosity, by integration. The identity is source-free if and only if `nu = 0`.

## Verification

`verify_hurwitz_kreiss_horizon.py` replays every formula above using float resolvent grids and exact rational minor determinants. `independent_oracle_hurwitz_kreiss.py` re-derives every result using only `fractions.Fraction` and integer arithmetic, sharing zero code with the verifier.

Both programs produce byte-identical stdout under three interpreter profiles: `-I -B`, `-I -O -B`, and `-I -B -W error`. Neither file contains a bare `assert` statement. `SHA256SUMS.txt` covers every file in this directory.

## Context

This study responds to the entropic equilibrium thread in #101, the curvature and clock wall results in #102, the saturation exponent and coarse-graining bound in #104, the finite-observation equilibrium study in #110, the resolution horizon study in #111, and the Navier-Stokes certificate audit suite in #115.

The separation of Kreiss transient amplification from 2-adic lattice entropy and from the ULP bin-escape cliff gives each of those threads a precise boundary: what the continuous generator explains, what the lattice valuation explains, and what the instrument resolution explains.
