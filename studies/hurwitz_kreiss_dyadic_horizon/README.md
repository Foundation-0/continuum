# Hurwitz Kreiss constants, dyadic entropy horizons and the viscous shell-flux obstruction

This study proves exact closed forms for the Kreiss constant of every stable real two-by-two matrix. It gives the asymptotic law for strictly upper-triangular generators in any dimension. It separates three phenomena often conflated: transient amplification, lattice coarse-graining entropy, and instrument bin escape. It corrects the viscous shell-flux identity, whose corrected balance is source-free for every viscosity under the stated hypotheses.

The general formulas rest on the written arguments. Two Python scripts sample selected statements: finite windows and lattice counts use exact arithmetic, while the primary resolvent grid is floating-point and real-axis only. Their implementations overlap and neither certifies the general theorems.

## The general two-by-two Hurwitz Kreiss constant

Take a real stable matrix `L = [[-p, c], [e, -q]]` with trace `-m < 0` and determinant `D = pq - ce > 0` (equivalently Hurwitz; individual p and q need not be positive). Write `m = p + q`, `b = |c - e|`, and `delta = hypot(p - q, c + e)`. The entry and operator Kreiss constants are:

```
K_12 = |c| / (m + 2 sqrt(D))

K_op = 1                              if delta <= m
     = (m^2 + b^2) / (2 b sqrt(D) + m delta)   otherwise
```

The condition `delta <= m` is exactly the condition that the numerical abscissa is non-positive, which is exactly `K_op = 1`. When `e = 0` the formulas reduce to `b = |c|`, `delta = hypot(p - q, c)`, and `delta <= m` becomes `c^2 <= 4pq`.

The entry law holds for every stable real two-by-two matrix, including reverse-coupled draws where `ce < 0`.

Define `K_op = sup_{Re z>0} Re(z) ||(zI-L)^{-1}||_2` and analogously `K_12` using the absolute (1,2) entry. The following real-axis reduction is adapted from zero-aska's review of this study.

Write `z=x+iy`, `t=y²`, `P=x²+mx+D`, `w=2x²+2mx+m²-2D`. The determinant modulus squared is `t²+wt+P²`. If `w>=0` its minimum over `t>=0` is at zero. Otherwise it is `(4D-m²)(2x+m)²/4`; on that branch the corresponding ratio `x/|det(zI-L)|` increases with x until w vanishes. Since `w(sqrt(D))>0`, the global maximum is attained at the real point `x=sqrt(D)`, where `x/P` is maximized. This proves the entry formula, including strong reverse coupling.

Let `k` be the reciprocal of the real-axis operator supremum, so `0<k<=1`. The determinant of `(zI-L)*(zI-L)-k²x²I` is

```
t²+(w-2k²x²)t+F0(x),
F0(x)=((1-k²)x²+mx+D)²-k²x² delta² >= 0.
```

When `w>=2k²x²` this is nonnegative. Otherwise x lies in `(0,x1)`, with `w(x1)=2k²x1²`. Its minimum over t is `x²[(4D-m²)(2+m/x)²/4-k²b²]`. In this regime `4D>m²`, so the bracket decreases in x and at x1 equals `F0(x1)/x1²>=0`. The trace is nonnegative (it is the real-axis trace plus 2t), hence the Gram difference is positive semidefinite. Therefore the complex supremum equals the real one; a fixed-x minimization of the smallest singular value at y=0 is not asserted.

On the real axis, with `h=1/x`, the least singular value is `f(h)=(sqrt((2+mh)²+b²h²)-delta*h)/2`. It is convex, with slope at zero `(m-delta)/2`. If delta<=m its minimum is 1. Otherwise, differentiating gives the minimum `k=(2b sqrt(D)+m delta)/(m²+b²)`, using `m²+b²-delta²=4D` (the b=0 case cannot have delta>m). This yields the operator formula above.

## The n-by-n strictly upper-triangular asymptotic law

For a strictly upper-triangular nilpotent `S` and fixed positive diagonal `A`, write `L = S - nu A` and `B = (zeta I + A)^{-1}` for `Re(zeta) > 0`. The weighted resolvent at `z = nu zeta` expands as a finite sum of terms `nu^{-j} Re(zeta) B (S B)^j`.

Let `h` be the largest index `j` for which `B (S B)^j` is not identically zero after all signed paths are summed. Then `nu^h K` tends to `sup_{Re(zeta) > 0} Re(zeta) ||B (S B)^h||` as `nu` tends to zero from above with A fixed, using the spectral norm.

The leading constant is strictly positive. For `A = a I` and `h >= 1` this constant equals `||S^h|| h^h / (a^h (h+1)^{h+1})`, attained at `zeta = a/h`.

Graph depth alone can overestimate the exponent: a signed diamond with paths `1 -> 2 -> 4` and `1 -> 3 -> 4` of opposite unit products has `S^2 = 0`, so equal middle rates give `h = 1` while unequal middle rates give `h = 2` with the same shear. The asymptotic leading-order description is not uniform as the middle rates merge; the leading h=2 constant tends to zero.

## Rational-minor certification of gain windows

For a shear `U = I + s E_12` and diagonal contraction `D = diag(x, y)` with `|x|, |y| < 1` and `x != y`, the retracing `R = U^{-1} D U` expands in spectral norm exactly when `s^2` exceeds `Q_R = (1 - x^2)(1 - y^2) / (x - y)^2`.

For `y != 0`, the two-pass map `M = R D` expands exactly when `s^2` exceeds `Q_M = Q_R (1 + x^2)(1 + y^2) / y^2`. At y=0 it contracts regardless of s.

At `x = 1/2`, `y = 1/4` these are `Q_R = 45/4` and `Q_M = 3825/16`. The witness `s = 3` gives `s^2 = 9 < 45/4` so `R` contracts, while `s = 15` gives `s^2 = 225` with `45/4 < 225 < 3825/16` so `R` expands but `M` contracts. Non-normality alone does not force growth; the exact threshold decides.

For the planar family with rates `(a, b) = (9, 1)`, damping `v = 99/100`, and shear `s = 4/3`, the two-pass gain exceeds one on the band `k = 4..17` among checked integers 1–24. Swapping to `(a, b) = (1, 9)` with the same `|s|` is safe on `k = 1..24`.

For the triple family `exp((7/3) N)` with rates `(11, 4, 1)` and `v_0 = 32/33`, gain occurs on `{2} union {8..13}` among checked integers 1–24. The weighted squared norm `4||M||_2²` crosses one between dwell 31 and dwell 32. The planar window is checked using Q_M, the triple window by exact rational minors, and the dwell 31/32 crossing is checked exactly in the oracle and numerically in the primary verifier.

## Separation of transient amplification from lattice entropy and instrument cliffs

Three different mechanisms produce apparent growth or entropy, and they must not be conflated.

**Kreiss transient amplification.** For `L = [[-nu a, sigma], [0, -nu b]]` the spectrum stays in the left half-plane for every `nu > 0`, yet the numerical abscissa is positive iff `nu < sigma / (2 sqrt(ab))`. The transient peak scales as `1/nu` with locked product `nu * off_* = (sigma/b) (a/b)^{a/(b-a)}`. The entry Kreiss constant scales as `1/nu` with `nu * K_12 = sigma / (sqrt(a) + sqrt(b))^2`.

**Exact-lattice 2-adic coarse-graining entropy.** On `Z / 2^m Z` with hidden subgroup `H=2^r Z/2^m Z` of index `2^r` (size `2^{m-r}`), with x observed exactly and only y mod 2^r known, and shear `(x, y) -> (x + s y, y)`, the one-step image has exactly `(m - r - v_2(s))_+` bits, where `v_2(s)` is the 2-adic valuation of `s`. The first step is unambiguous iff `r >= m - v_2(s)`, and then every later step is also safe.

The odd part of `s` is invisible to this law: `s = 128 = 2^7` gives fewer bits than `s = 1` or `s = 129` at the same `r`. There is no `B/Gamma` clock; the horizon is zero steps or infinite.

**Continuous ULP bin-escape cliff.** An open ball of radius `2^{-(B+1)}` centred at the midpoint of a half-open unit bin, stretched by a factor `Gamma`, meets more than one bin iff `Gamma * 2^{-B} > 1`. The constant in front of `Gamma 2^{-B}` is exactly `1`.

For the supplied illustrative decimal `Gamma = 9.449407874211548` (not derived from the generator here) the switch occurs between `B = 3` and `B = 4`. Past `B = log2(Gamma)` the loss interval is empty: the peak itself stays in one bin. This cutoff is for midpoint-centred open balls only. For a centre at fractional position c in (0,1), containment instead requires half-width <= min(c,1-c); a closed centred ball also escapes at equality. There is no centre-independent cutoff.

The lattice count depends on (m,r,v_2(s)) and not viscosity. The instrument cutoff depends on Gamma: when Gamma=C/nu, decreasing nu increases that cutoff. The generator and lattice shear are not related by a map here. These are distinct definitions, not independent observables.

## The corrected viscous shell-flux identity

On shells `sigma = log k` with energy density `rho` and flux `Pi`, the viscous balance reads `d rho / dt + d Pi / d sigma = -2 nu e^{2 alpha sigma} rho`. The right-hand side is multiplication by a function of `sigma`. It is zero for all `rho` iff `nu = 0`. A flux that does not depend on `nu` cannot cancel it.

The corrected flux carries a plus sign:

```
Pi_nu = Pi + integral_{sigma0}^sigma 2 nu e^{2 alpha s} rho ds
```

Differentiating the integral cancels the sink. A minus sign would double it. The correction depends on `nu` and on the profile below `sigma`, and it changes the outgoing boundary flux.

Fix a finite lower endpoint sigma0 in the correction integral (or use -infinity with integrable weighted density). By the fundamental theorem of calculus the corrected balance is source-free for every nu. On a finite interval the correction at the lower endpoint is zero; at the upper endpoint it equals the accumulated dissipation. No counterterm vanishing at both endpoints can cancel a nonzero integrated sink. The original, uncorrected balance is source-free for all rho iff nu=0.

## Verification

The primary script samples the real-axis resolvent formulas (including reverse coupling) in floating point; this is not a complex-half-plane proof. The exact oracle checks the entry formula at 12 rational cases with ce>=0, and its K_op comparisons are elementary sanity checks, not evaluations of the resolvent. Neither script establishes the general n-by-n limit or tests unequal-rate diamonds; their 4/27 and cancellation examples are substitutions. Flux checks are numerical quadrature and typed-in scalar identities, not tests of the full balance. The oracle uses a rational surrogate for the ULP decimal; neither original script tests equality or off-centre cases. Those cases are covered by the written qualification above. The scripts share some formula and matrix-construction code and should not be regarded as independent implementations of every result. No repository workflow runs them.

Both programs produce byte-identical stdout under three interpreter profiles: `-I -B`, `-I -O -B`, and `-I -B -W error`. Neither file contains a bare `assert` statement. `SHA256SUMS.txt` covers every file in this directory except itself.

## Context

This study responds to the entropic equilibrium thread in #101, the curvature and clock wall results in #102, the saturation exponent and coarse-graining bound in #104, the finite-observation equilibrium study in #110, the resolution horizon study in #111, and the Navier-Stokes certificate audit suite in #115.

The separation of Kreiss transient amplification from 2-adic lattice entropy and from the ULP bin-escape cliff distinguishes the three definitions in this finite model. No new physical or cross-thread conclusion is established.
