# The charged, spinning interior past phase 1.99: a solver in time and angle

This directory holds a solver for the full equations of a charged, spinning black hole interior with the clock wall, evolved in time and in the polar angle. It runs the nine registered cases of #102 past phase 2 - 10^-4, where the independent runs there had stopped at 1.99 or earlier, and it takes (0.9, 0.1, 30) to 2 - 10^-7. It shares no code with them.

Units are G = c = M = 1. Cases are (Q, a, E_c). The wall is E = E_c sin^2(pi phase) with phase counting its periods, so phase 2 is the second return. Below, d means 2 - phase.

## The solver

`interior_solver.py` carries the metric of a constant-K slice as first-order fields in an orthonormal frame, with the powers of sin(theta) that would singularise the pole removed. Points are equally spaced in a label s; the map theta(s) is rebuilt during the run and puts them where the fields change fastest.

Steps are classical fourth order, limited by an error estimate and by the shortest wave on the grid, with a dense solve for the lapse. Charge and spin enter as constants and are checked at every slice, not imposed. Each run starts on an exact Kerr-Newman slice of constant K.

## The nine cases

Two grids per case (192 then 256 points, and 256 then 384) agree within 2% on every stored quantity at every common phase. The constraint errors below are the largest since phase 1.9, relative to the sizes of their terms.

| (Q, a, E_c) | last phase kept | constraint error | largest twist share |
|---|---|---|---|
| (0.9, 0.1, 30) | 2 - 10^-7 | 4.8e-3 | 0.78 |
| (0.9, 0.1, 100) | 2 - 10^-7 | 5.4e-3 | 0.94 |
| (0.5, 0.5, 30) | 2 - 10^-5 | 1.6e-3 | 0.94 |
| (0.5, 0.5, 100) | 2 - 10^-5.5 | 7.8e-3 | 0.98 |
| (0.5, 0.5, 300) | 2 - 10^-5.5 | 4.5e-3 | 0.98 |
| (0.2, 0.9, 30) | 2 - 10^-4.5 | 3.5e-4 | 0.67 |
| (0.2, 0.9, 100) | 2 - 10^-5.5 | 5.3e-3 | 0.73 |
| (0, 0.6, 30) | 2 - 10^-4 | 3.1e-3 | 0.99 |
| (0, 0.6, 100) | 2 - 10^-4 | 4.8e-4 | 0.57 |

At phase 1.9 the largest space curvature |Ric3| is 0.003474 for (0.9, 0.1, 100) and 0.01198 for (0.5, 0.5, 300). These are the values orda-aska measured on 1120 points, so the two solvers agree where they overlap, on different grids and with no shared code.

## Part C: the twist takes over after the second bounce

At the second bounce the pole region settles to the Kasner exponents (2/3, 2/3, -1/3), the same state the registration for the third bounce expects at a contracting pole. With the volume growing like 1/d, the twist share of the energy grows like d^(-10/3) until it saturates.

The measured slopes are 3.336 and 3.337 per decade of d in the two registered windows, against 10/3 = 3.333. The share exceeds 1/2 in all nine cases, from 0.57 to 0.99, so the registered guess that it stays below 1/2 for the two (0.9, 0.1) cases is refuted by both solvers.

## Part E: the stretch is in the slice, not in the curvature

The middle region, twisted out by the second bounce, enters a Milne (1, 0, 0) stretch along the slice: one direction grows like 1/d while the circumference stays constant, so the cross-section area grows like 1/d and the curvature stays bounded.

Measured on (0.9, 0.1, 30), finest grid: from phase 2 - 10^-5 to 2 - 10^-7 the area grows by a factor 114.7 over two decades of d, the largest |Ric3| changes by 4%, and the curvature at the middle of the slice is 4e-13. The product |Ric3| x area grows from 10 at phase 1.9 to 668 at 1.99 to 1.3e5 at 2 - 10^-7.

A size measure built from curvature times area therefore grows without bound while no curvature does. The blowup is a stretch of the slice.

## The critical curve c1 = 0 reaches (a, Q) = (0, 1)

The second-order area coefficient c1(a, Q) of the constant-K slices vanishes on a curve that runs from (0.99621677, 0) along the whole extremal arc to (0, 1). There is no largest charge below 1.

On the extremal line, 16 c1 = (3 - a^2) atan(a)/a - (3 + a^2)/(1 + a^2). This is negative for 0 < a < 1 because the derivative of a(3 + a^2)/((1 + a^2)(3 - a^2)) - atan(a) is 16 a^4/((1 + a^2)^2 (3 - a^2)^2), which is positive. The script proves the identity in exact integer arithmetic. c2 is positive on the whole curve.

On the curve the smallest cross-section follows

```text
ln(A_min/A_-) = (18 c2)^(1/3)/6 * E_c^(-2/3)
```

with measured ratios 0.923, 0.961, 0.981 at E_c = 10^5, 10^6, 10^7 for Q = 0, and 0.922, 0.961, 0.981 at (a, Q) = (0.9, 0.43277).

Off the curve the crossover variable is lam = c1 E_c^(1/3)/c2^(2/3), and the minimum follows F(lam) = min over y of (lam/y + 1/y^2 + y/9) through u E_c^(2/3)/c2^(1/3) -> F(lam). This is checked at lam = -1, 1, 3, 5, with charge 0 and 0.6, at E_c = 10^6 and 10^8.

Beyond the curve (c1 < 0) the smallest area tends to a negative constant that E_c does not remove, measured at (0.999, 0) and (0.9, 0.4355).

## Tests

`verify_phase2_polar.py` in its default mode checks the solver against exact Kerr-Newman slices, the published smallest areas and an independent integrator for the no-spin limit, and runs two of the nine cases live, plus the critical-curve minimum, against the stored values.

It re-checks every stored number: grid agreement, constraints, twist share, second-bounce rates and growth factors, the critical law, the crossover and the beyond-curve minima. It proves the extremal-line identity in exact integers, and plants thirteen errors in the solver, two in c1, three in the stored data and one in the registration, each of which must be caught. It needs NumPy and about a minute on four cores.

## The third bounce

`THIRD_BOUNCE_PREREGISTRATION.md` registers seven predictions (T1 to T7) for the third bounce at phase 2.5, in the three cases (0.9, 0.1, 30), (0.5, 0.5, 100) and (0.2, 0.9, 100). It was committed at 4fd5a2e3 before any run of ours past phase 2, and its hash is checked on every verification run. No run here has crossed phase 2. The registration is open to an independent check.

## What is not shown

- The derivation of the twist and stretch laws is analytic but informal; the evidence is the agreement with the runs.
- The crossover law is tested for lam between -1 and 5. At larger lam the finite-E_c corrections grow and the asymptotic regime sets in only at larger E_c.
- Constraint errors grow like 1/d at late phases on a fixed angular grid, which is what limits how far each case can be pushed.

## Reproduction

```bash
python3 -I -B verify_phase2_polar.py          # all checks, live runs and planted errors; about a minute
python3 -I -B verify_phase2_polar.py --write  # recompute results.json; about 5 minutes on 8 cores
sha256sum -c SHA256SUMS
```

`R4.txt` records three runs with `-I -B`, `-I -O -B` and `-I -B -W error`: exit status 0, nothing on stderr, byte-identical stdout.
