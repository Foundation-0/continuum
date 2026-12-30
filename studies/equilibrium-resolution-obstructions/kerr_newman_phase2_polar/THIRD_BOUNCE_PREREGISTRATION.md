# Registration: the third bounce, phases 2 to 2.9

**Registered:** 2026-12-30T05:25Z, before any run of ours past phase 2. The numbers below are not changed after this. Later entries go under "Changes" with a date.

Units G = c = M = 1. Cases are (Q, a, E_c). The third bounce is at phase 2.5, where K = 0 and E = E_c.

**Cases:** (0.9, 0.1, 30), (0.5, 0.5, 100) and (0.2, 0.9, 100).

## Why numbers can be given at all

Close to a bounce the shear follows sigma^2 = E, and space curvature, light and twist are small. The equations then have a closed solution at each angle. With x = pi * phase and k_i the three expansion rates at the moment K = 0, divided by sqrt(E_c), each length a_i follows

```text
a_i  ~  |sin x|^(-1/3) * |tan(x/2)|^( +- sqrt(2/3) k_i ),     sum k_i = 0,   sum k_i^2 = 1
```

A bounce turns the growth exponent p_i of a_i ~ volume^p_i into 2/3 - p_i. On the axis two of the three rates are equal, so only two states exist: (0, 0, 1) and (2/3, 2/3, -1/3). A contracting pole is expected in the first, as before bounces 1 and 2. It leaves in the second.

## Predictions

"Pole" means the first grid point. Order of directions: along the slice, round the axis, along z.

| | Statement | Passes if |
|---|---|---|
| **T1** | Largest sigma^2 / E_c between phases 2.4 and 2.6 is 1 | 0.99 to 1.01 |
| **T2** | Rates at the pole at phase 2.5, divided by sqrt(E_c), are 0.40825, 0.40825, -0.81650 | each within 0.01 |
| **T3** | Lengths at the pole grow from phase 2.4 to 2.6 by the factors 1.23735, 1.23735, 0.65315 | each within 1% |
| **T4** | The twist is weak at phase 2.5: its largest share of sigma^2 + 2(E^2 + B^2) is small | below 0.01 |
| **T5** | Between phases 2 and 2.9 none of sigma^2, abs(Ric3) and the light energy exceeds E_c | below 1.01 E_c |
| **T6** | The smallest cross-section between phases 2 and 2.9 is larger than the cross-section at phase 1.9 | larger |
| **T7** | The closed solution holds away from the pole too: ln(a_i) at 2.6 minus ln(a_i) at 2.4 agrees with it | within 0.02 on at least 95% of the cross-section |

Each case and each row is counted on its own. One failure in a case that counts refutes that row.

## When a case counts

- Two grids agree to 5% on every number used.
- Both constraint errors are below 5% of the sum of the sizes of their terms, on each slice from phase 2.4 to 2.6.
- A run that stops earlier is unresolved. It is neither a pass nor a failure.

## What we have seen

Two bounces of all nine cases, and the stretch after phase 1.9 as far as README.md says. At the second bounce the same numbers hold. That is where the form of T1 to T4 and T7 comes from. No run of ours has crossed phase 2.

## Weakest points

T5 and T6. The interior enters the third bounce much longer and more uneven than the second. If a contracting pole does not settle to (0, 0, 1), T2 and T3 fail.

## Changes

None.
