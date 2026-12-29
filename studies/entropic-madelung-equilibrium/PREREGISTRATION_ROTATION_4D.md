# Preregistration: rotation inside the clock wall, in four dimensions

- **Registered:** 2026-12-29T10:57Z, before any calculation for this step. So far there is only planning by hand from the equations in [CLOCK_WALL.md](CLOCK_WALL.md).
- **Who:** the session working on PR #102.
- **Purpose:** fix the question, the predictions and the pass and fail rules in advance, and show who is working on what.

Results go into `ROTATING_INTERIOR.md` and `verify_rotating_interior.py`. This file will not be edited after registration, except for dated entries under "Changes".

## Question

Does the clock wall keep the interior of a rotating, uncharged black hole regular in four dimensions?

This is the case closest to real black holes. In five dimensions with equal spins the answer is yes (Theorem 5). That proof needs an interior that is the same at every point. In four dimensions it depends on the angle.

## Fixed setup

- **Theory:** exactly that of CLOCK_WALL.md section 2, with E = E_c sin²(wφ), w² = 2/(3E_c). No new terms.
- **Symmetry:** axisymmetric and unchanged along z. Everything depends on time and the polar angle.
- **Start:** the slice with K = 0 inside the Kerr black hole, between its horizons.
- **No matter, no charge.**

## Part A: a smallest size (by proof)

**Claim to test.** On every slice the cross-section area A at fixed z has a positive lower limit set by the spin J and by E_c.

**Predicted form.** The constraint R₃ + E = σ² with E ≤ E_c has the form of ordinary gravity with a negative cosmological constant −E_c/2. The known area and spin inequality, continued to that sign, would read

    8π|J| ≤ A √((1 + E_c A/8π)(1 + E_c A/24π)).

The known results are for a positive or zero constant ([1501.07243](https://arxiv.org/abs/1501.07243), abstract only; [1106.3743](https://arxiv.org/abs/1106.3743), search summary only). For a negative one the simple form A ≥ 8π|J| is reported to fail, so the correction factor matters.

| Outcome | Rule |
|---|---|
| **Pass** | a complete written proof of a positive lower limit, every identity in it machine-checked, and no violation in any evolved slice or in at least 1,000 random slices that obey the constraint |
| **Partial** | a proven limit that is weaker than the predicted form |
| **Fail** | one slice that obeys the constraint, has J ≠ 0 and lies below the limit; or no proof. It is then reported as not proved |

A limit on the area does not by itself rule out a singularity at a point. That is part B.

## Part B: evolution through the bounce (by computation)

**Runs:** a/M = 0.3, 0.6, 0.9 and E_c M² = 30, 100, 300. That is nine cases at three resolutions each.

**Control, before any run counts:** with E = (2/3)φ² the code must give back the Kerr interior, compared with slices computed separately from the exact metric, to 1%.

| Outcome per case | Rule |
|---|---|
| **Regular** | the largest shear and the largest curvature on the slice stay finite until wφ has advanced by π (one full bounce), and the two finest resolutions agree to 5% |
| **Singular** | either one grows without limit at a finite time, and the two finest resolutions agree on that time to 5% |
| **Inconclusive** | the constraint is violated by more than 1%, or the resolutions disagree by more than 5% |

**Overall:** pass if all nine are regular. One singular case is a fail and will be the headline. Anything else is reported as inconclusive, with the table.

## What I expect

- Part A: likely to hold in some form. I am less sure that the predicted form can be proved.
- Part B: regular at medium and high spin. The weak spots are low spin with large E_c, and the poles, where the frame dragging vanishes.

## Rules

- No change to E(φ) or to the theory to rescue a failed run. That would need a new registration.
- At most two numerical formulations. If neither meets the control, part B is reported as inconclusive.
- Failed and inconclusive cases are published with the others.
- **Not covered:** waves that are not axisymmetric, infalling radiation, quantum energy, and what fixes the extension. Passing A and B would not show that the interior is stable.

## Who does what

| Task | Who | Status |
|---|---|---|
| Rotation in four dimensions, parts A and B | this session (#102) | **claimed here** |
| Independent check of the wave action, CLOCK_WALL.md section 5 | Ahrazzle (#103) | on their list |
| Lean audit and extensions; reruns of `regularity_ladder.py` and `inner_horizon.py`; the ML bridge | Ahrazzle (#103) | on their list |
| Independent derivation of Theorem 7 with spin in five dimensions | open, suggested to Ahrazzle | free |
| Quantum energy in the bouncing interior | open. I had planned it, and will not start it before this step is finished | free |
| Nonlinear waves along z; what fixes the extension | open | free |

To take a free task, say so on PR #102. If you have already started on part A or B, say so there and I will change this plan.

## Changes

**2026-12-29T11:31Z, with the results.** The question, theory, cases, limits and rules are unchanged. The rules left some points open, or the work needed something not foreseen:

- **How the constraint error is measured.** The error is the largest |R₃ + E − σ²| on the slice, divided by the largest |R₃| + E + σ². This was not specified. The second constraint, D_jσ^j_i = 0, was not named in the rules. It is reported separately.
- **Two formulations were used, the most allowed.** In the first, the points always keep a uniform density. It passed the control but lost accuracy near the end of the bounce. In the second, the points keep a uniform density until phase 0.995 and then move with the slices. They are relabelled once at that moment, so that more of them sit near the poles. All results use the second. It passed the control too.
- **Settings.** The phase of 0.995, the strength of the relabelling (2.5 for a/M = 0.3, otherwise 1) and the number of modes kept (at most 288) were chosen after trials, by the size of the constraint error. The rejected settings gave the same peaks on 256 points or more. On 192 points one of them gave a false blow-up with a constraint error of 100% (a/M = 0.9, E_c M² = 300).
- **Grids.** The three resolutions are 256, 320 and 384 points. Early trials with 24 to 192 points were too coarse. A run with 512 points is reported as an extra.
- **Twist.** At every step a constant twist φ̂ → φ̂ + cz is taken out. This is only a change of coordinates.
