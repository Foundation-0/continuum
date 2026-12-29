# Preregistration: does the charged interior survive a deformation?

**Registered:** 2026-12-29T14:02Z, before any code for this question was written. Results go to `DEFORMED_CHARGE.md` and `verify_deformed_charge.py`, whatever they are. After this commit only dated entries under "Changes" are added.

## Why

The audit in #103 showed that very long twist waves in the charged clock-wall interior do not fade. In the linear treatment the wave with k = 0, ℓ = 2 grows by 1.5·10⁵ (CLOCK_WALL.md, section 5). So a small deformation becomes large, and the linear equations no longer apply. Theorem 10 says that the cross-section cannot close whatever the shape. It does not say that the curvature stays bounded at each point.

## Question

Start with the exact charged interior at K = 0, add a twist of finite size, and solve the full equations. What happens through two bounces?

## Setup

Theory and clock as in CLOCK_WALL.md. The interior is the same along z and round the axis, and depends on time and the polar angle θ. The metric is that of ROTATING_INTERIOR.md, with total spin J = 0 and flux 4πQ. The light field has the two components A_z and A_φ. The starting twist is the ℓ = 2 wave, with amplitude ε measured as its share of the total shear energy at its largest point on the first slice. The constraints are solved again after it is added.

Cases, with M = 1: (Q, E_c) = (0.9, 30), (0.5, 100), (0.2, 300), each with ε = 10⁻⁴, 10⁻² and 0.1.

## Parts and predictions

| Part | Statement | Pass | Fail | My prediction |
|---|---|---|---|---|
| **A** | The smallest cross-section obeys Theorem 10 | area ≥ 4πr_min² at all times | any converged violation. Then the theorem or the code is wrong | true |
| **B** | The curvature stays bounded through **one** bounce | converged, and its largest value is below 100 times that of the undisturbed interior | above that, or growing with each finer grid | true for all nine |
| **C** | The same through **two** bounces | as in B | as in B | false for some case with ε = 0.1; I have no firm view on the others |
| **D** | The growth stops at a finite size | the share of the twist in the shear energy levels off below ½ | it exceeds ½ | false: I expect the twist to take over in at least one case |

"Curvature" means the largest over θ of σ², |Ric₃| and the energy of light, on the slices.

## Rules

- For tiny ε the code must reproduce the linear growth of `verify_clock_wall.py` to 2%.
- Three grids in θ and two step sizes. A value counts only if the two finest agree to 5%.
- The constraints are not used to correct the evolution. Their error is reported.
- If a run stops because the code fails, the case is reported as unresolved, not as a singularity.
- Errors are planted in the script one at a time, and it must catch them.

## Not covered

Deformations that vary along z or have no axis, more than two bounces, quantum effects, and other matter.

## Changes

**2026-12-29T14:18Z, before any run of the nonlinear code.** Two gaps in the text above, found while deriving the equations.

- **Part D needs a better measure.** In the undisturbed interior the shear itself passes through zero once. At that moment any twist, however small, is all of the shear. So the share is taken of σ² + 2(E² + B²), the whole right side of the constraint, which never vanishes. The limit of ½ and the prediction stay. The share of σ² alone is reported as well.
- **The growth quoted under "Why"** was not converged. The correct value is 2.4·10⁵, not 1.5·10⁵.
- **The starting twist** is put into the shear, with the slice still undeformed: μσ^z_φ ∝ sin²θ cosθ. This satisfies the momentum constraint for any amplitude. The other constraint is then solved for a conformal factor.
