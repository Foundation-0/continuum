# How small the first bounce gets: the next order, with spin

This study answers a question left open in the thread on #102. A charged, spinning black hole interior with the clock wall shrinks, bounces and grows again. How small does its cross-section get?

The leading answer was known. This is the next order, for charge and spin together. It is derived with nothing fitted and tested against an independent solution of the full equations.

Units are G = c = M = 1. The inner horizon is at `r = r_-`, `d = sqrt(1 - a^2 - Q^2)` and `A = r^2 + a^2`. The clock is `phi`, and `K = -phi` is the expansion rate of a slice in general relativity.

## Result

```text
ln(A_min/A_-) = (2/3) e (1 + kappa e + ...),      e = sqrt(c1/E_c)
kappa         = C(a,Q) + S(a,Q) ln(E_c/c1)
```

- **The leading law survives spin while c1 > 0.** It fails close to extremal spin, where `c1` changes sign. Without charge that happens at a = 0.99621677.

- **The logarithm has a closed form with spin.** At a = 0 it is (3d − 1)/(24d), as orda-aska found. Without charge it is −1/(24 r_- c1), which is always negative.

- **C has a closed form up to one number.** That number, `I0`, is an integral over the constant-K slices of general relativity. At a = 0 it is elementary.

- **The large spin residual is mainly general relativity, not the wall.** It comes from the shape of the slices next to the ring of the Kerr black hole.

## Formulas

`B` is the average of `1/Sigma` over cos(theta), with `Sigma = r^2 + a^2 cos^2(theta)`.

```text
B  = atan(a/r)/(a r)

c1 = B [ (1 - r^2)/(2A) + 1/4 - A/(16 r^2) ] - d^2/(2A^2) - 1/(8A) - 1/(16 r^2)

h  = d [ Q^2 (B + 1/A) - 4 r^2/A ] / (4 r^2)

S  = h/(12 d c1) = [ Q^2 (B + 1/A) - 4 r^2/A ] / (48 r^2 c1)

C  = -1/8 + c2/(6 c1^2) + h (1 + ln(3 c1))/(6 d c1) + I0/(3 d c1)
```

This `c1` equals the angular average in `CHARGE_AND_SPIN.md`, section 3. The other three quantities describe the constant-K slices of Kerr-Newman at large `phi`:

```text
ln(area/A_-)  = c1/phi^2 + c2/phi^4 + ...
volume/(4 pi) = d/phi + h/phi^3 + ...
I0 = limit of  integral_0^phi phi^2 (volume/4 pi) dphi  -  d phi^2/2  -  h ln(phi)
```

`c2` is elementary as well. The script holds the terms of `U` and `V` as the tables `U2` and `V2`.

```text
c2 = U + V B - c1^2/2

U = 377 A/(2048 r^6) - 25/(256 r^5) - 15/(64 r^4 A) - 361/(3072 r^4) + 3/(16 r^3 A^2) + 35/(384 r^3 A)
    - 1/(16 r^2 A^3) + 7/(32 r^2 A^2) + 109/(480 r^2 A) - 1/(8 r A^3) - 67/(96 r A^2) - 1/(8 A^4)
    + 9/(8 A^3) - 287/(1920 A^2) + r/(2 A^4) - 113 r/(48 A^3) - 3 r^2/(4 A^4) + 839 r^2/(480 A^3)
    + r^3/(2 A^4) - r^4/(8 A^4)

V = 377 A^2/(2048 r^6) - 25 A/(256 r^5) - 15/(64 r^4) - 123 A/(512 r^4) + 3/(16 r^3 A) + 5/(32 r^3)
    - 1/(16 r^2 A^2) + 3/(8 r^2 A) + 37/(128 r^2) - 1/(4 r A^2) - 3/(4 r A) + 1/(4 A^3) + 3/(4 A^2)
    + 3/(16 A) - r/(2 A^3) - r/(2 A^2) + r^2/(16 A^2) + r^3/(2 A^3) - r^4/(4 A^3)
```

**The sign of the logarithm.** It changes where `Q^2 (1 + A B) = 4 r^2`. At a = 0 this is Q² = 8/9, or d = 1/3. With spin the slope is positive only in a window of charge, for example 0.029 < Q < 0.887 at a = 0.3. The window closes at a = 0.670, and above that the slope is always negative.

### Without spin

Here `r = 1 - d`, `R = 1 + d`, `q = Q^2`, `s = (3 + sqrt(1 + 8 d^2))/4`, and

```text
c1 = d/r^3,   c2 = 3d(2d - 1)/(4 r^6),   h = d(3d - 1)/(2 r^3)

C(Q) = -(1 - d)/(8d) + (3d - 1)(1 + ln(3 c1))/(12 d) + r^3 I0/(3 d^2)

I0 = - d^2/(4 r^2 (s - r)) + d^2/(4 R^2 (R - s)) - (d^2/(4 r^2)) (2/r - 3/(2d)) - d/(8 R^2)
     + d(3d - 1)/(4 r^3) ln(2 r^2 (s - r)/d) + d(3d + 1)/(4 R^3) ln((R - s)/(2d)) + T(s) - T(r)

T(y) = - 4 (1-q)^2/q^3 ln(y) - (6 + 5/q - 3/q^2)/y + (22 + 2/q)/(2 y^2)
       - (19 + 7q)/(3 y^3) + 3 q/y^4 - 2 q^2/(5 y^5)
```

## Where it comes from

1. **The wall acts like a fluid.** Compare the wall with general relativity on a slice of the same K. The difference is a fluid at rest on the slices, with 16π × density = −E²/E_c.

2. **A flux law fixes its effect.** The translation along the inner horizon gives a conserved flux, as in the first law of black hole mechanics. The pressure of the fluid changes it. The result needs only the volume V of the slices in general relativity: the flux is −(4/(9 E_c)) [φ³V + ∫φ²V dφ].

3. **Close to the inner horizon the flux gives the area.** Matching the orders φ², ln φ and 1 gives the first-order change of ln(area) as

```text
( phi^2/9 + h ln(phi^2)/(9d) + (2 I0 + h)/(9d) - c1/9 ) / E_c
```

4. **The second order in 1/E_c** adds only φ⁴/(324 E_c²) here. The minimum of the sum lies at φ² ≈ 3 sqrt(c1 E_c), and its value is the result above.

The logarithm is therefore set by `h`, the first correction to the volume of the slices. The constant remembers the whole way in, through `I0`.

## Tests

The solver treats the full equations in time and angle. It starts on the K = 0 slice of Kerr-Newman and uses only the standard library. It shares no code with `verify_charge_and_spin.py` and imposes no constraint after the start.

**It reproduces the published runs.** All nine smallest areas agree with the four digits given there, and so do the six values of ln(A_min/A_-) over its leading order at E_c = 10⁷:

| a | Q | Published | Full equations | Next order | Exact slices |
|---|---|---|---|---|---|
| 0.1 | 0.9 | 1.000 | 1.00009 | 1.00009 | 1.00009 |
| 0.3 | 0.7 | 1.001 | 1.00086 | 1.00086 | 1.00086 |
| 0.5 | 0.5 | 1.001 | 1.00084 | 1.00085 | 1.00084 |
| 0.9 | 0.2 | 1.002 | 1.00165 | 1.00170 | 1.00165 |
| 0.6 | 0 | 1.013 | 1.01316 | 1.01498 | 1.01315 |
| 0.3 | 0 | 1.071 | 1.07098 | 1.15910 | 1.07117 |

**Kappa from the full equations, against C + S ln(E_c/c1):**

| (a, Q) | c1 | S | C | E_c/c1 = | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ |
|---|---|---|---|---|---|---|---|---|---|
| (0.3, 0) | 218.62 | −0.00414 | 34.0708 | full equations | 10.106 | 17.986 | 25.589 | 30.498 | 32.739 |
| | | | | C + S ln(E_c/c1) | 34.033 | 34.023 | 34.014 | 34.004 | 33.995 |
| | | | | exact slices | 10.218 | 18.007 | 25.583 | 30.491 | 32.743 |
| (0.6, 0) | 4.7122 | −0.04421 | 22.4629 | full equations | 9.085 | 14.253 | 18.285 | 20.397 | 21.190 |
| | | | | C + S ln(E_c/c1) | 22.056 | 21.954 | 21.852 | 21.750 | 21.649 |
| | | | | exact slices | 9.128 | 14.243 | 18.271 | 20.389 | 21.186 |
| (0.9, 0) | 0.2764 | −0.26726 | 19.8534 | full equations | 7.288 | 11.220 | 13.764 | 14.677 | 14.642 |
| | | | | C + S ln(E_c/c1) | 17.392 | 16.776 | 16.161 | 15.546 | 14.930 |
| | | | | exact slices | 7.238 | 11.165 | 13.731 | 14.662 | 14.636 |
| (0.3, 0.5) | 45.9552 | 0.06915 | 0.1103 | full equations | 0.7245 | 0.8964 | 1.0613 | 1.2231 | 1.3835 |
| | | | | C + S ln(E_c/c1) | 0.7472 | 0.9064 | 1.0656 | 1.2248 | 1.3840 |
| | | | | exact slices | 0.7457 | 0.9059 | 1.0654 | 1.2248 | 1.3840 |
| (0.6, 0.5) | 2.5049 | 0.02924 | 0.6456 | full equations | 0.7217 | 0.9026 | 1.0205 | 1.1068 | 1.1811 |
| | | | | C + S ln(E_c/c1) | 0.9149 | 0.9823 | 1.0496 | 1.1169 | 1.1843 |
| | | | | exact slices | 0.7443 | 0.9129 | 1.0253 | 1.1089 | 1.1817 |

The distance falls by a factor of about two per decade of E_c at first and about three at the end. A next term of order `e` would give 3.2, up to logarithms. With other grids and step sizes kappa changes by up to 0.02 at 10⁸, and by less than 0.0003 up to 10⁶.

**A fit to the runs alone** gives the slope as 0.0693 for (0.3, 0.5) and 0.0294 for (0.6, 0.5). The derived values are 0.0691 and 0.0292.

**Without spin** the ordinary equations give these distances from the formula:

| Q | C(Q) | S | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ |
|---|---|---|---|---|---|---|---|
| 0.5 | 0.396859 | 0.076887 | −0.00745 | −0.00272 | −0.00098 | −0.00035 | −0.00012 |
| 0.9 | −0.177032 | 0.029410 | −0.00392 | −0.00143 | −0.00051 | −0.00018 | −0.00006 |
| 0.99 | −1.150849 | −0.170367 | 0.02490 | 0.00987 | 0.00377 | 0.00140 | 0.00051 |

## Why the spin residual is large

At (0.6, 0) the constant is C = 22.46, and `c2/(6 c1^2)` alone is 21.50 of it. At (0.3, 0) it is 33.11 of 34.07. This term is the second-order area of the slices in general relativity.

Practically all of it comes from the band |cos θ| < r_-/a around the equator. There `Sigma` is as small as r_-², and the slice stands off the horizon by d/(2 Sigma φ²).

So the ring matters, as orda-aska suspected, through the shape of the slices. The logarithm is small and negative at these points: S = −0.044 and −0.004.

**A better formula for moderate E_c.** The expansion in 1/φ² is slow near the ring. Using the exact area of the slices instead removes most of the error. The formula is then the smallest value over φ of

```text
ln(A_GR(phi)/A_-) + ( phi^2/9 + h ln(phi^2)/(9d) + (2 I0 + h)/(9d) - c1/9 )/E_c + phi^4/(324 E_c^2)
```

The column "exact slices" uses it. At (0.6, 0) and E_c = 10⁴ c1 it is off by 0.04 in kappa, and the plain expansion by 13.

## Predictions for the registered points

`PREREGISTRATION_QUIET_STRETCH_SPIN.md` lists the nine cases of `CHARGE_AND_SPIN.md`. Its questions concern phases 1.9 to 2. Kappa describes the first bounce, so **it predicts nothing about parts A to E**.

What it does say about these nine runs is their smallest cross-section on the way. The four-digit values were public before, so the longer ones are a finer check and no blind prediction.

| a | Q | E_c | Full equations | Published | Exact slices | Next order | Leading order |
|---|---|---|---|---|---|---|---|
| 0.1 | 0.9 | 30 | 0.404628 | 0.4046 | 0.4050 | 0.4056 | 0.4082 |
| 0.1 | 0.9 | 100 | 0.375808 | 0.3758 | 0.3759 | 0.3760 | 0.3766 |
| 0.5 | 0.5 | 30 | 0.451748 | 0.4517 | 0.4624 | 0.4790 | 0.4568 |
| 0.5 | 0.5 | 100 | 0.398010 | 0.3980 | 0.4006 | 0.4043 | 0.3975 |
| 0.5 | 0.5 | 300 | 0.370890 | 0.3709 | 0.3716 | 0.3726 | 0.3701 |
| 0.9 | 0.2 | 30 | 1.261455 | 1.2615 | 1.2630 | does not apply | 1.2571 |
| 0.9 | 0.2 | 100 | 1.227382 | 1.2274 | 1.2276 | does not apply | 1.2241 |
| 0.6 | 0 | 30 | 0.538225 | 0.5382 | 0.5913 | does not apply | 0.5210 |
| 0.6 | 0 | 100 | 0.474218 | 0.4742 | 0.4851 | does not apply | 0.4623 |

**At these small E_c the higher orders do not always help.** The leading formula is closer to the full equations than "exact slices" at (a, Q) = (0.5, 0.5) for E_c = 30 and 100, and at (0.6, 0) for E_c = 30.

"Next order" is left out where `kappa e` exceeds 0.2, because the expansion does not apply there. For larger E_c I found no published value of kappa. These are predictions for whoever runs them:

| a | Q | E_c | kappa, exact slices | kappa, next order | kappa, full equations | area/4π, exact slices |
|---|---|---|---|---|---|---|
| 0.1 | 0.9 | 10⁸ | 0.263 | 0.263 | 0.263 | 0.3415053 |
| 0.1 | 0.9 | 10⁹ | 0.324 | 0.324 | not run | 0.3414824 |
| 0.5 | 0.5 | 10⁸ | 1.187 | 1.189 | 1.185 | 0.3358431 |
| 0.5 | 0.5 | 10⁹ | 1.319 | 1.320 | not run | 0.3358043 |
| 0.9 | 0.2 | 10⁸ | 10.392 | 10.493 | 10.395 | 1.1854415 |
| 0.9 | 0.2 | 10⁹ | 9.822 | 9.854 | not run | 1.1854154 |
| 0.6 | 0 | 10⁸ | 20.752 | 21.717 | 20.759 | 0.4000582 |
| 0.6 | 0 | 10⁹ | 21.294 | 21.615 | not run | 0.4000183 |

`predictions.json` holds all numbers with more digits.

## Close to extremal spin

Beyond c1 = 0 the slices of general relativity get smaller than the inner horizon before they approach it. The bounce then has a different law.

| Spin (Q = 0) | Law for large E_c | Full equations |
|---|---|---|
| c1 > 0, a < 0.99621677 | (2/3) sqrt(c1/E_c) | see above |
| c1 = 0 | (18 c2)^(1/3)/6 × E_c^(−2/3) | 0.923, 0.961, 0.981 of it at E_c = 10⁵, 10⁶, 10⁷ |
| c1 < 0, here a = 0.999 | tends to a negative constant, −1.509·10⁻⁴ | 1.330·10⁻⁴, −1.127·10⁻⁴, −1.468·10⁻⁴ at E_c = 10⁴, 10⁵, 10⁶ |

So for a = 0.999 the bounce is smaller than the inner horizon, by a fixed amount that E_c does not remove. The change of sign needs a/a_max above 0.996 for every charge tried, up to Q = 0.8.

## Corrections to `amin_attack`

- The value of `c2` given there, −7d²/(12 r_-⁶) − d/(12 r_-⁵), belongs to slices at proper time 1/|K| from the horizon. For the slices of constant K it is 3d(2d − 1)/(4 r_-⁶).

- Kappa is not a constant near 1.2.

- The statement that the derivation cannot produce the spin residuals was wrong. Its own second order does.

## What is not shown

- The derivation is a formal expansion. There is no bound on the error, only the tests.

- For Q = 0 the slope is small or hidden by the slow approach. A fit to the runs alone does not resolve it there. The test is the agreement with the version that uses exact slices.

- `I0` with spin is computed, not given in closed form.

- For E_c below about (d/r_-³)²/(9 c1) the slices near the ring are not close to the horizon. The plain expansion is then useless, however small `e` is.

## Reproduction

```bash
python3 -I -B verify_kerr_newman_kappa_spin.py           # all checks, 20 live runs, 18 planted errors; about 20 s
python3 -I -B verify_kerr_newman_kappa_spin.py --full    # recompute every stored value
sha256sum -c SHA256SUMS
```

The default run uses four processes. The planted errors include a missing wall coupling, a wrong sign of the spin term, a wrong limit at a = 0, a misplaced change of sign and a tampered data file. Each runs in its own process and must end with exit status 1.

`R4.txt` records three runs with `-I -B`, `-I -O -B` and `-I -B -W error`: exit status 0, nothing on stderr, identical output.
