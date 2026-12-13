# What can a transport grid miss?

Every point on a $64\times64$ grid passes both a spectral test and a positivity test. Between the points a step coupling two temperatures in each of three cells has a multiplier below $-1$. Replacing the floating calculation with exact arithmetic on the same grid still misses it.

On a second line Newton reports a zero residual on the high-gradient branch after the branch has disappeared. Even the exact rational number represented by the solver's input admits **only the low profile**.

| Question | Result |
|---|---|
| Where does a frozen step fail? | Two [continuous boxes](BOXES.md) contain strictly unstable neighbourhoods. Reducing $h$ from $3/4$ to $64/231$ certifies both closed boxes with $\rho(G)<31/32$. |
| How much of that reduction is necessary? | The smallest diagonal of the explicit side first touches zero at $64/231$. The [solved update](THRESHOLD.md) preserves positivity up to the unique positive root of a quartic. |
| Which temperature profiles coexist? | [Two fold systems](FOLDS.md) isolate the transitions at $16/3$ and $7\sqrt{7/3}/2$. A $C^1$ floor puts a curvature jump at the lower fold. |
| What survives a conservative crash? | [Both conductance endpoints](MIX.md) recover the exact gap 1 on a four-cell line. On a different line two decaying modes give a mixed multiplier $-7/5$. |

## From the radial equation to the matrices

The reference is TORAX v2.0.0, commit `8a8ee8336fe54aaeb4048ad0d449f8da2bc80eed`. The following paths are relative to `torax/_src/` at that revision.

| Reference | Operation retained here |
|---|---|
| `fvm/diffusion_terms.py`, `fvm/discrete_system.py` | A face flux contributes with opposite signs to its adjacent cells. Constant volume and spacing reduce the diffusion block to a weighted line Laplacian. |
| `sources/qei_source.py` | Equal and opposite heat exchange between electron and ion fields. Dividing by unequal heat capacities gives a nonsymmetric pair of rates. |
| `fvm/residual_and_loss.py`, `fvm/newton_raphson_solve_block.py` | Collect the two time levels of the flux balance into a block tridiagonal pencil, or solve a nonlinear residual for a profile. |
| `transport_model/critical_gradient.py`, `transport_model/transport_model.py` | Allow the face coefficient to depend on the drive and impose a transport floor. The rational enhancement, shear suppression and smooth join in this study are constructed examples. The tagged coefficient limiter uses `clip`. |
| `mhd/sawtooth/flatten_profile.py` | Retain conservation of the density-weighted temperature integral. Equal fixed densities and volumes and a fully flat core give a projection. We omit the transition spline and prescribe the crash times. |

In dimensionless coordinates let $B$ take cell differences and let $D$ contain frozen face conductances. Absorb the geometry and capacity factors into the rates. The diffusive loss is built from $B^\top D B$. Adding exchange and a sink gives a loss $A$ and, for a frozen source $s$, the step

$$
\underbrace{(I+\theta h A)}_M T^{n+1}
=\underbrace{(I-(1-\theta)h A)}_N T^n+h s,
\qquad G=M^{-1}N .
$$

Freezing the nonlinear coefficient from the old state leaves a linear implicit solve. The first example analyses that frozen pencil. The second retains the nonlinear face when solving the steady balance. The third removes the sink and compares perturbations with equal total heat. These are separate reductions. All claims concern the stated rational one-dimensional finite-volume operators. They give neither a reactor forecast nor a JAX runtime measurement, and the counterexamples make no claim of a defect in the reference implementation.

## Reproduce

Run from the repository root on Linux with Python 3.11 or later and a C11 compiler with address and undefined behaviour sanitizers.

```sh
sh studies/exact-torax-transport-boxes/check.sh
```

[The check](check.sh) uses only the Python standard library and the local compiler. It runs each proof under `-I -B`, `-I -O -B` and `-I -B -W error`, compares their outputs byte for byte with `-O3` and `-O1 -g -fsanitize=address,undefined` builds and exercises rejection controls. The proof scripts use integers and `Fraction`. [Grid sampling](grids.py) and [Newton continuation](newton.py) run separately in binary64 and supply no inputs to the proofs.

The throughput gate counts 1,048,576 closed boxes in one thread, including unresolved outcomes. It requires at least one million boxes per second in the optimised C kernel. [The workload and certificate format](BOXES.md#replay) distinguish this timing from the profile sweep, compilation and independent replay. All generated files stay in a temporary directory.
