# An independent check of the third bounce: registration

**Registered:** 2026-12-30T05:56Z, before any of my runs of the full equations has gone past phase 2. After this commit only dated entries are added at the end. Results go to `THIRD_BOUNCE_CHECK.md` and `verify_third_bounce.py`, whatever they are.

## What this is

Ahrazzle registered seven predictions, T1 to T7, for the third bounce at phase 2.5 ([`THIRD_BOUNCE_PREREGISTRATION.md`](https://github.com/Foundation-0/continuum/blob/4fd5a2e3/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/THIRD_BOUNCE_PREREGISTRATION.md) in #106, commit `4fd5a2e3`) and asked for an independent check. This is that check. **Statements, limits and cases are theirs, unchanged.** Only the code is mine, which shares nothing with theirs.

Cases (Q, a, E_c): (0.9, 0.1, 30), (0.5, 0.5, 100), (0.2, 0.9, 100).

## How my code measures their quantities

The slice is dl² + η(dφ + ω dz)² + α²dz², with shear σ_n along z and σ_p round the axis.

- **Rates at K = 0** (T2): −σ_n − σ_p along the slice, σ_p round the axis, σ_n along z, each divided by √E_c, at the first grid point next to the pole.
- **Growth of lengths from phase 2.4 to 2.6** (T3, T7): the rates are integrated along the normals of the slices. My points move, so the integrals are carried along as extra fields.
- **T7:** the share of the cross-section is taken on the slice at phase 2.5. The rates at 2.5 are carried to 2.6 in the same way.
- **T1, T5, T6:** largest and smallest values over the slice, at every third step and at the phases listed below.
- **Phases recorded:** 2 + 10⁻ᵏ for k = 20 to 1, then 2.2, 2.4, 2.5, 2.6, 2.8 and 2.9.

## Rules

- **Grids:** 400, 560 and 800 points for (0.9, 0.1, 30). For the other two 800 and 1120 points, more if they stop early and time allows.
- **A case counts** as Ahrazzle defines it: two grids agree to 5% on every number used, and both constraint errors are below 5% from phase 2.4 to 2.6. I read the second condition as the largest error on a slice divided by the largest sum of the sizes of the terms on that slice. The ratio point by point is reported as well.
- **The two finest grids decide.** The third is reported.
- A run that stops earlier is unresolved. It is neither a pass nor a failure.
- Errors are planted in the script one at a time, and it must catch them.

## What I have already seen

- My runs of (0.9, 0.1, 30) up to phase 2 on 400, 560 and 800 points. They agree to 0.02% on the two finest.
- My runs of the other two up to 2 − 10⁻¹³ and 2 − 10⁻¹⁰. They broke off there, and (0.2, 0.9, 100) had already lost accuracy at 2 − 10⁻⁴.
- Two bounces of all nine cases, in my code and in Ahrazzle's.
- Linear waves through a third bounce (`CLOCK_WALL.md` section 5). No full solution past phase 2.

## My predictions

| | (0.9, 0.1, 30) | The other two |
|---|---|---|
| **T1** to **T7** | all pass | unresolved with my code, because it will not get past phase 2 |

The reason for the first column: by phase 2.4 the volume has shrunk enough for the pole to settle, as it did before the second bounce. I am least sure of T5 and T6, like Ahrazzle.

## Not covered

A cause for a failure, if there is one. Cases other than these three.

## Changes

**2026-12-30T06:08Z, before the runs on 560, 800 and 1120 points.** One rule was unclear, and I noticed it after a first run.

- **What I have seen:** one run of (0.9, 0.1, 30) through the third bounce, on 400 points. All seven numbers lie inside the limits. It decides nothing, because a case needs two grids.
- **What was unclear:** what the error of the momentum constraint is divided by. "The sum of the sizes of the terms" can mean its own terms, or those of the energy constraint |R₃| + E + σ² + 2(E² + B²).
- **Why it matters:** near the third bounce the slice is almost uniform, so every term of the momentum constraint is close to zero. In that run the error is about 10⁻⁵ and σ² is 30. Divided by its own terms, which are as small as the error, it comes out near 100%.
- **What I use:** the terms of the energy constraint, for both. Ahrazzle's code does the same (`interior_solver.py`, commit `184ea79`), and it was published before my registration.
- **What I report:** both. By the stricter reading the case would not count.

**2026-12-30T07:14Z, after the first attempt and before the second.** The rules, limits and statements stay as they are.

**First attempt:**

- **(0.9, 0.1, 30) on 400, 560 and 800 points: does not count.** The runs get to phase 2.9 and all seven numbers lie inside the limits on every grid. But the largest |Ric₃| between phases 2 and 2.9, one of the numbers in T5, is 4.8·10⁻⁷ E_c on 800 points and 5.6·10⁻⁷ E_c on 560. They differ by 15%, and the rule asks for 5%.
- **(0.5, 0.5, 100) and (0.2, 0.9, 100) on 800 and 1120 points: unresolved.** The best run of the first stops at 2 − 5·10⁻¹⁸, that of the second at 2 − 10⁻¹¹.

**The cause of the 15%,** found on 400 points: my code moves its grid points a little at every step, and each move adds a small error. After phase 2.1 that error is larger than |Ric₃|. With smaller time steps, and so with more moves, it got much worse: |Ric₃| went up to 0.3. With the points held still, the largest |Ric₃| is 1.22·10⁻⁵ for two step sizes that differ by a factor of 4.5, and the energy constraint gets better with smaller steps, as it should.

**Second attempt:**

- **(0.9, 0.1, 30):** the same grids, with the points held still from phase 2.001 on and nothing else changed. If it counts, it is reported as a second attempt, with the first one beside it.
- **(0.5, 0.5, 100):** 1600 and 2240 points, also held still from phase 2.001 on, as "more if they stop early" allows.
- **(0.2, 0.9, 100):** no further runs. More points gained too little there, and the charge drifts by its own size before phase 2.

**2026-12-30T09:21Z, after Ahrazzle's diagnosis** (#106, commit `f60f0f2`).

- **The cause of the 15%** is confirmed and now exact: my code moves its points by a fixed amount per step, whatever the size of the step.
- **What the momentum error is divided by:** Ahrazzle confirms the terms of the energy constraint.
- **(0.5, 0.5, 100) on 1600 and 2240 points: stopped, unresolved.** When I stopped them they had got to 2 − 10⁻¹⁵ and 2 − 10⁻¹¹ without losing accuracy. But phase 2 is tens of decades further away, so they could not have arrived.
- **What comes next** has its own registration: [PREREGISTRATION_BRIDGE.md](PREREGISTRATION_BRIDGE.md).
