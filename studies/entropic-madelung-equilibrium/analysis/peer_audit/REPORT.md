# Independent peer audit: multi-resolution evolution and symbolic verification

This folder holds a zero-shared-code independent audit of two peer branches: the rotation PR (#102) at commit `23d10fd` and the connections PR (#104) at commit `91db554`. No peer code was imported, executed or copied, and no peer output was used as an initial condition. The shared inputs are the equations, the model parameters and the twist interval.

Everything ran on CPU, with no Lean and no package installs. Claim references point at those two snapshots; the newer peer commits are acknowledged at the end.

Headline verdicts: the characteristic-evolution claims are PARTIAL, with the asymptotic rates supported and the scope corrections listed below; the rotation claims are CONFIRMED under the specified twist action; the operator and vacuum claims are CONFIRMED for the tested identities, with qualifications and extensions.

The most consequential correction is an exact neutral two-horizon counterexample to an unrestricted sentence in section 2.5 of the connections PR. The most consequential positive result is a first-principles quadratic tensor variation on the second vacuum.

## Claim ledger

CONFIRMED means the stated algebra checks exactly or the specified numerical trend survives the tests described. PARTIAL marks an extrapolation, limited coverage or a necessary qualification. DISCREPANCY marks a mismatch under an identified reading. FALSIFIED includes an explicit counterexample. No numerical test establishes global existence, differentiability to every order, nonlinear stability or cosmic censorship.

| Source and claim | Verdict | Evidence and scope |
|---|---|---|
| Rotation PR REPAIRED_WALL_PROOF steps 0-4, common limiting M_v | CONFIRMED | Power tails, two backgrounds and three interior rays each. Limit agrees to 0.047% at v = 9600. |
| Strictly affine M at finite v | FALSIFIED | M_v varies with v. The theorem itself asserts a limit. |
| Rotation PR smooth extension and connections PR section 2.2 exponential suppression | PARTIAL | Rates confirmed, very small log-frame curvature, finite limiting-radius evidence. Smooth extension to all orders relies on the written proof. |
| Rotation PR corollary and connections PR section 2.3, P - N ladder | CONFIRMED | N = 2, 3, 4, 5. Includes growth, decay and a slowly settling zero exponent. |
| Connections PR section 2.5, soft exponents for 0 < sigma < 1 | CONFIRMED | Both exponents approach the predicted values. Literal asymptotic constants remain conditional on the dynamical limits. |
| Soft sigma = 1 as a pure-power extension | DISCREPANCY | Logarithmic factors appear. The connections PR soft formula explicitly stops below 1. |
| Connections PR section 2.5, a soft wall needs charge for an inner horizon | FALSIFIED | At sigma = 1/2 an exact neutral counterexample exists. The monotone-T restriction matters. |
| Connections PR section 2.4 bounded windows | CONFIRMED | Rates on both sides of both thresholds, including a change of sign between rays at gamma/kappa = 0.5003. Outside hypothesis B. |
| Connections PR section 2.5 and rotation PR PARTICLES section 3, charged derivative, strict threshold and example | CONFIRMED | Exact maximum, three numerical parameter sets straddling the threshold, two example roots. |
| Rotation PR ROTATION 3.1 and 3.3 | CONFIRMED | Integral comparison and large-H contradiction, plus exact static and double-null coefficient checks. |
| Rotation PR 3.2, Sturm-Liouville equation and three quoted growth factors | CONFIRMED | Flux elimination, positive-coefficient comparison, transfer matrices and two adaptive solvers. |
| Rotation PR 3.4, sign, relabelling and growth | CONFIRMED | Local twist action, invariant matter and regular metric ratio. Off-diagonal equation included. |
| Connections PR section 3, spherical eigenvalue and static repaired domain | CONFIRMED | Direct curvature components, including vanishing mixing. Pair-sum convention. |
| Connections PR section 3, Kerr ring and cuts | PARTIAL | Exact cubic and simple zero given the quoted Kerr eigenvalues. Additional rings can occur in the other sector. No new computation of the full Kerr tensor. |
| Connections PR section 4.1, flat weighted spectrum | CONFIRMED | Independent homogeneous Hessian in double-sum convention, denominators nonzero. |
| Connections PR section 4.2, f', f'' positive guarantee no tachyon everywhere | FALSIFIED | The scalar branch in section 4.3 itself supplies the counterexample. |
| Connections PR section 4.2, massless Palatini collapse | CONFIRMED | Exact on a smooth connected real positive branch with symmetric Ricci and torsion-free connection. |
| Connections PR massive Palatini conjecture | CONFIRMED | Still isotropic in matrix indices, generally a field-dependent conformal metric and modified potential. Branch caveat below. |
| Connections PR section 4.3, second vacuum, both scalar masses, hilltop | CONFIRMED | Independent lapse variation, root checked by two high-precision methods. |
| Connections PR section 4.3, spin-2 `HAND` claim | CONFIRMED | First-principles quadratic variation and curvature-shift check. |
| Connections PR section 5, Lorentzian unboundedness | CONFIRMED | The displayed rotation alone is bounded. A second explicit path goes to minus infinity. |
| Connections PR section 6.1, join identity, chain rule, Pinsker, 0.45 mean | CONFIRMED | Exact deterministic identity, probability-profile version for kernels, sharp constant. Mean is ensemble dependent. |
| Stochastic support-only refinement | FALSIFIED | Two different transition probabilities with identical support suffice. |

The ledger has 17 CONFIRMED, 2 PARTIAL, 1 DISCREPANCY and 4 FALSIFIED rows.

## Multi-resolution characteristic evolution

The evolution puts u = x^3 on 0 <= x <= 1 with 20, 40 or 80 uniform intervals, giving interior rays at x = 1/4, 1/2, 1. The transport state is (r, M, ln F, ln p), with the two outgoing constraints combined to cancel K.

Classical RK4 and adaptive DOP853 (rtol 2e-12, atol 1e-14) share the same spatial right-hand side, and a second NumPy right-hand side uses a sliding ten-node interpolant with five-point Gauss integration on each interval. In total 31 cases x 3 grids x 2 solvers = 186 integrations, plus eight alternate spatial solves.

Initial data at v = 12 keep every sampled radius at least 0.010 above the inner root.

For the repaired logarithm the common limiting M_v agrees to 0.047% at v = 9600 across two backgrounds (m = 1 and m = 1.2) and three interior rays. On background A the final M_v is 0.3600922074, 0.3600922074 and 0.3600922076 on rays a, b, c. No exponential mass inflation appears for the repaired log wall with the specified power tails; every fixed tested power loses to the exponential.

Finite-v M_v still varies with v, so strict affinity at finite time is falsified while the asymptotic theorem, which asserts a limit, stands. The predicted leading correction 1 - P/(kappa v) matches the measured drift.

The P - N ladder is confirmed for N = 2, 3, 4, 5, including growth, decay and a slowly settling zero exponent at equality. Soft exponents for 0 < sigma < 1 approach the predicted values on both backgrounds:

| sigma | M target | M fit, rays a, b, c (background A) | R target | R fit, rays a, b, c (background A) |
|---|---:|---|---:|---|
| 1/4 | 4 | 4.03314, 4.03122, 4.02754 | 9 | 9.04306, 9.04066, 9.03607 |
| 1/3 | 3 | 3.02730, 3.02577, 3.02289 | 7 | 7.02904, 7.02751, 7.02463 |
| 1/2 | 2 | 2.02388, 2.02272, 2.02060 | 5 | 5.01442, 5.01384, 5.01277 |
| 2/3 | 1.5 | 1.53679, 1.53578, 1.53398 | 4 | 4.01477, 4.01476, 4.01474 |
| 1 | 1 with logs | 1.14750, 1.14648, 1.14473 | 3 with logs | 3.08413, 3.08493, 3.08629 |

At sigma = 1 the pure-power extension fails because logarithmic factors appear (M ~ C v ln v, verified by a frozen-coefficient ODE whose instantaneous slopes approach (1, 3)). This is a DISCREPANCY only against a pure-power reading, since the connections PR soft formula explicitly stops below 1.

Bounded windows for exponential tails are confirmed on both sides of both thresholds, including a change of sign between rays at gamma/kappa = 0.5003, so the threshold is ray-dependent. These exponential-tail tests sit outside hypothesis B. Excluding resonance, the largest absolute errors against the predicted mu and W rates are 4.89e-10 and 5.30e-10.

| z = gamma/kappa | Measured R rate, rays a, b, c | Reading |
|---:|---|---|
| 0.2 | -0.60000054, -0.60003372, -0.60188986 | decay |
| 0.5 | -0.00000034, -0.00002113, -0.00118661 | weak decay |
| 0.5003 | 0.00059966, 0.00057888, -0.00058590 | opposite signs across rays |
| 1 | 0.99999995, 0.99999962, 0.99999657 | growth, resonant |
| 1.5 | 0.5, 0.5, 0.5 | growth despite bounded mass trend |
| 2.5 | -0.5, -0.5, -0.5 | decay |

Resolved median RK4 orders are 4.008, 3.990, 3.987 and 4.005 for the log, algebraic, soft and exponential groups. The empirical spread excludes finite-time bias and gives no rigorous continuum enclosure.

The whole-grid transverse mass diagnostic fails badly in the shrinking layer next to x = 0, so the grid evidence is fixed-ray evidence only; the alternate quadrature resolves the sampled derivative issue in the worst cases while preserving the reported rates.

For fixed local mass m and H > 0 the charged derivative is d ln T/d ln r = 1 - sigma(H)[3 - Q^2/(2mr - Q^2)]. Maximizing d(r) = (6mr - 4Q^2)/r^4 gives a unique maximum at r = 8Q^2/(9m) with exact value (2187/1024) m^4/Q^6, so positivity everywhere requires the strict inequality Q^6 > (2187/1024) beta m^4; equality has a zero.

Numerical minimization of 1 - beta d at threshold ratios 0.99, 1 and 1.01 gives -0.01010101, zero to rounding and +0.00990099. For (m, beta, Q) = (1, 0.2, 0.9) the two roots are 0.758359965 and 1.284797267 with minimum 0.196244856. This checks a coefficient, with no general claim of coupled Maxwell stability.

## Rotation theorems

Theorems 3.1 and 3.3 are confirmed by integral comparison and a large-H contradiction, plus exact static and double-null coefficient checks. The interval hypothesis matters: the value of T' at a single point is insufficient, and the printed extremality threshold 0.763 rounds the implicit root y = 0.7626885608503, so the strict inequality fails sufficiently close to extremality if taken literally.

For Theorem 3.2 the flux elimination gives the Sturm-Liouville equation (P Q')' = lambda S Q with P = f/(r^2 T'), S = 1/(h' r^4) and lambda = (ell - 1)(ell + 2), and a positive-coefficient comparison bounds Q below by a cosh.

At M = 1, beta = 0.5 the inward transfer over r = 1.413 to 0.753 gives the log10 growth factors below, computed with midpoint transfer matrices, Radau and DOP853, independently of the peer's code:

| ell | Quoted | Transfer matrix, Richardson | Radau rtol 1e-12 | DOP853 rtol 1e-12 |
|---:|---:|---:|---:|---:|
| 5 | 5.2 | 5.216948725 | 5.216948726186 | 5.216948726190 |
| 10 | 10.0 | 9.968297927 | 9.968297931580 | 9.968297931580 |
| 20 | 19.3 | 19.300044408 | 19.300044432474 | 19.300044432474 |

The confirmed values are log10 = 5.216948726, 9.968297932 and 19.300044432 for ell = 5, 10, 20. The two adaptive solvers agree to 3.23e-12 at rtol 1e-12, and the extrapolated transfer values agree with tight Radau to 2.48e-8. The GR ell = 20 control keeps max |Q| = 1. The computation differentiates T analytically; it does not test the peer's entire implementation or derive a new action.

For Theorem 3.4, under the local twist action t_old = t + v phi the mixed component is -A G^tt, and substitution yields exactly (sqrt(B/A) Z r^4 (A/r^2)')' = -2 sqrt(A/B) G^t_t. For the log static model the undifferentiated bracket is 6M - 4Q^2/r - 2T, with the charge term removed for a neutral field; in Schwarzschild its derivative is -2.

At two simple zeros enclosing A < 0 the bracket changes from negative to positive, so an interior positive derivative forces G^t_t < 0, and locally G^t_t/A > 0, giving the same comparison argument for regular lambda > 0. No sign reversal is needed.

The argument assumes a local angular equation extending to the singular relabelling away from the axis, invariant other fields and the stated ell-independent quadratic form; it says nothing general about extra twist modes, higher derivatives or the existence of a stationary rotating solution.

## Exact counterexamples to the connections PR

Section 2.5, read as the unrestricted sentence that a soft wall needs charge for an inner horizon, is FALSIFIED. At sigma = 1/2, M = 1, beta = 0.1 and Q = 0 the wall function is F = 20r^2(sqrt(1 + 1/(5r^3)) - 1) - 1. The horizon equation squares without sign ambiguity to 40r^2 - 80r + 1 = 0, giving two horizons at r = 1 +/- sqrt(390)/20, numerically 0.0125791170934 and 1.987420882907.

F is positive at r = 1 and approaches -1 at both ends, and both roots are simple. T' changes sign in this example, so the monotone-T restriction in rotation PR Theorem 3.1 is exactly what excludes it; the charge-necessity claim needs that restriction.

Section 4.2, read as the claim that f' > 0 and f'' > 0 guarantee no tachyon everywhere, is FALSIFIED. The scalar branch of section 4.3 itself supplies the counterexample: at the second vacuum the hilltop masses are negative (below) while f' and f'' are positive on that branch. Positivity of f' and f'' alone does not ensure positive mass on this background.

## Confirmations and upgrades for the connections PR

For section 4.3, with X = beta lambda the dimensionless vacuum equation is -2 ln(1 - X) - X/(1 - X) = 0, whose derivative (1 - 2X)/(1 - X)^2 has maximum 2 ln 2 - 1 at X = 1/2. An independent 90-decimal root solve and the closed form 1 + 1/(2 LambertW_{-1}(-1/(2 sqrt e))) agree to better than 1e-80, with uniqueness on (1/2, 1) from monotonicity:

    beta lambda_* = 0.71533186295916153831977432323028086901349732941495
    W_* = 1 - beta lambda_* = 0.28466813704083846168022567676971913098650267058505

Both scalar hilltop masses are verified by an independent lapse variation: beta m^2 = 1 - 2X = -0.4306637259183231 on the Ricci branch and (1 - 2X)/3 = -0.1435545753061077 on the scalar-only branch. Both are unstable.

A first-principles quadratic tensor variation inserts a trace-free shear a_i = exp(Ht + eps u), exp(Ht - eps u), exp(Ht) with fixed volume.

Expanding the Ricci log action through eps^2 gives the quadratic density L_2 = 2u'^2/W + beta (Du)^2/W^2 with W = 1 - beta lambda and D = d^2/dt^2 + 3H d/dt, hence the Euler operator (2 beta/W^2) D(D - 2W/beta) and the spin-2 mass m_2^2 = -2(1 - beta lambda)/beta. At the second vacuum beta m_2^2 = -0.56933627408167692336045135353943826197300534117009.

A covariant check on de Sitter transverse-traceless modes separates the background curvature shift (box - 2 lambda/3) from the mass (box - 2 lambda/3 + 2W/beta).

The section 9 open item, massive Palatini with m != 0, is resolved. Isotropy in matrix indices survives the matter coupling, so Y = W I with a density-dependent W. The metric equation then gives a field-dependent conformal metric q = g/W and a modified potential V = (a - W)W/beta, with Ric(q) = (alpha/beta) sum dphi_i (x) dphi_i + V q and box_q phi_i - 4 m^2 W phi_i = 0.

On a regular branch dV/da = 2W/beta. Branch caveat: the fold da/dW = -1 - 2 ln W - beta Lambda = 0 occurs at W = exp(-(1 + beta Lambda)/2), the maximum allowed a on the positive branch is twice that W, and for Lambda = 0 with alpha > 0 this imposes alpha m^2 sum phi_i^2 <= 2/sqrt(e) - 1. One cannot assume a global single-valued inverse across the fold.

When m = 0, a = 1 and W is constant on a connected smooth branch, which recovers the claimed massless GR reduction. This derivation does not cover a nonsymmetric Ricci theory with unconstrained torsion.

Other confirmations: the section 3 spherical eigenvalue and static repaired domain check out by direct curvature components, including vanishing mixing, in pair-sum convention (the largest repaired gap is 2.57950744242052 at y = 1 + sqrt(7)/3, and Schwarzschild first hits the wall at r^3 = 2 beta M).

The section 4.1 flat weighted spectrum is confirmed with an independent homogeneous Hessian in double-sum convention. The section 4.2 massless Palatini collapse is exact. Section 5 Lorentzian unboundedness is confirmed: the displayed plane rotation stays in [-4, 0], and a second explicit Lorentz-self-adjoint block path gives -2W - 2 - ln(1 + W^2) tending to minus infinity.

The Kerr ring and cuts remain PARTIAL: an exact cubic and simple zero given the quoted Kerr eigenvalues, with additional rings possible in the other sector and no new computation of the full Kerr tensor.

## Join refinement and the Pi_vee bound

The deterministic join identity D(mu || Pi mu) = D(mu || J mu) + D(J mu || Pi mu) is exact, with the observable bound ||R mu||_1^2 / 2 <= D(C mu || C Pi mu) <= D(J mu || Pi mu) <= D(mu || Pi mu) by Pinsker followed by data processing.

For kernels, grouping states by possible destinations alone fails: with blocks {0, 1}, {2}, two rows that send (3/4, 1/4) and (1/4, 3/4) to the same destinations give a true defect of norm 1 where a support-only refinement gives zero. Support-only refinement is therefore FALSIFIED and the probability-profile version is the correct one.

All 2,100 trials pass (seed 104102, 300 per ensemble across 7 ensembles): the projection and residual identities hold exactly in rational arithmetic, the largest absolute chain-rule residual is 3.34e-16, and the sharp constant holds. The binary swap family drives the sharpness ratio to 1 from below (0.99999999666666663 at delta = 1e-4, with gap 3.33e-51 at delta = 1e-25 in 100-decimal arithmetic).

| Ensemble | Mean D(Pi_vee mu || Pi mu) / D(mu || Pi mu) | 10th pct | Median | 90th pct |
|---|---:|---:|---:|---:|
| Random partition and permutation | 0.441734 | 0.10053 | 0.43015 | 0.75718 |
| Random partition and map | 0.435035 | 0.12260 | 0.42598 | 0.75783 |
| Cyclic shift | 0.270209 | 0.07627 | 0.20792 | 0.58791 |
| Block-lumpable | 0 | 0 | 0 | 0 |
| Grid transpose | 1 | 1 | 1 | 1 |
| Random partition and kernel | 0.890450 | 0.59887 | 1 | 1 |
| Structured kernel | 0.260057 | 0.06672 | 0.19307 | 0.55255 |

The mean ratio spans [0, 1] across ensembles, so the quoted 0.45 is ensemble-dependent and should be reported together with its sampling law.

## Latest peer commits and next targets

The rotation PR has moved to `89289def`. DIRAC.md (`865c28ef`) replaces the scalar wave with a Dirac field (g = 2, spin 1/2, no vortex), proves that a hole of the transcript class cannot hold a stationary massive Dirac wave (the |R_1|^2 - |R_2|^2 invariance plus a Gronwall argument), and bounds gravitationally bound Dirac pairs near 1.17 Planck masses.

TORSION.md (`89289def`) shows the Einstein-Cartan contact force does not stop mass inflation: the measured growth rate 0.5663-0.5664 is unchanged for couplings up to +/-1000, because the contact pressure reaches the mass only through factors that vanish at the Cauchy horizon. Both negative results are consistent with the obstruction package in this analysis.

The connections PR has moved to `fafe9d18`. A sum rule integrates the rotation identity to integral sqrt(A/B)(-G^t_t) dr = kappa_+ Z_+ r_+^2 + kappa_- Z_- r_-^2, so an extremal inner horizon does not escape.

The same commit adds a de Sitter window 4 kappa_c / kappa_- <= 0.28 for M >= 1.6 sqrt(beta) and a new Lean module RefinedDefect.lean (five axiom-free theorems) importing EntropicMadelung.FiniteResolutionEquilibrium.

It also records an independent rebuild of our 315-theorem Lean 4.36.0 package at `59ac112` (`lake build --wfail` with 28 jobs, `leanchecker --fresh` exit 0, all 315 axiom receipts matching, no sorry).

Next audit targets queued on our side: DIRAC.md section 3 (the |R_1|^2 - |R_2|^2 invariance plus Gronwall argument), the TORSION.md mean-field bounds, and the connections PR sum rule and de Sitter window. The quantum vacuum energy evolution track announced on the rotation PR (arXiv:2011.07331) is left to that branch.

## Verification and reproduction

Every script in this folder is standalone and portable: all paths are relative to the script's own location. The scripts were re-run inside this folder under Python 3.12.16 (NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0, mpmath 1.3.0) in three modes, `-I -B`, `-I -O -B` and `-I -B -W error`, with byte-identical stdout, identical JSON digests and empty stderr in every mode.

Each of `operators.py`, `coarse.py`, `twist.py`, `limits.py`, `horizon.py`, `refine.py` and `tables.py` passes 3/3, and the stdout and JSON digests match the original audit receipts bit for bit, which is the portability check. `horizon.py` compiles `transport.c` locally with `gcc -O3 -fPIC -shared -Wall -Werror` in a temporary directory next to the script and removes it afterwards.

`R4.json` records the per-script digests and `SHA256SUMS` covers every file in this folder.

```bash
# run from this folder; Python 3.12 with numpy, scipy, sympy, mpmath
python3 -I -B horizon.py    # compiles transport.c locally; writes horizon.json
python3 -I -B refine.py     # alternate quadrature on 8 cases; writes refine.json
python3 -I -B limits.py     # reads horizon.json; writes limits.json
python3 -I -B tables.py     # reads horizon.json and refine.json; writes tables.json and grid.md
python3 -I -B operators.py  # writes operators.json
python3 -I -B coarse.py     # writes coarse.json
python3 -I -B twist.py      # writes twist.json
sha256sum -c SHA256SUMS
```

Scope limits: the audit does not test the peer's full covariant action engine, particle dipole calculations, a quantum extension, a multi-step closure theorem or empirical ML transfer, and it makes no literature or priority assessment. Generated JSON outputs (including the large `horizon.json`) are reproducible by the commands above and are not committed.
