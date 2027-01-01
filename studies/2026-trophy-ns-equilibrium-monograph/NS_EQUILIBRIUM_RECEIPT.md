# Verification receipt for finite dwell and the resolution horizon

## Contents and scope

The [monograph](NS_EQUILIBRIUM_RESOLUTION_HORIZON_MONOGRAPH.md) proves the finite, symbolic and continuous scalar statements. The [recursive tests](RECURSIVE_WHY_PEEL_NS_EQUILIBRIUM.md) trace their hypotheses. The [adversarial audit](NS_EQUILIBRIUM_ADVERSARIAL_AUDIT.md) reconstructs the arithmetic independently.

The [formal source](ResolutionHorizonEquilibrium.lean) has status **uncompiled_source**. The two scripts, these five files and the study README form the eight entries of [the checksum manifest](SHA256SUMS.txt). The manifest excludes itself.


**NO_FORCED_LINK.** No assertion of an unconditional solution of the three-dimensional Navier-Stokes Millennium regularity problem follows. The error charged per unresolved bit is a specified coupling in the monograph. It is not derived from a fluid equation.


## Reproduction

Run these commands from the study directory. For either verifier alone, a copy of its script and the adjacent Lean source suffices. No source collection, external package, network, compiler invocation or cache is needed for the arithmetic checks.


```sh
sha256sum --check SHA256SUMS.txt
for script in verify_ns_equilibrium_monograph.py verify_ns_equilibrium_monograph_independent.py
do
  python3 -I -B "$script"
  python3 -I -O -B "$script"
  python3 -I -B -W error "$script"
done
```

Each script was tested in its own fresh directory containing only that script and the source. For each script the three standard output streams matched byte for byte. Every exit code was zero with 0 B of standard error, PYCACHE=0 and no extra files. The two different scripts report their results in their own words.


| Script | Standard output | SHA256 of standard output in every mode |
|---|---:|---|
| Primary | 216 B | 6ce72637c03ddfda5356d5cd4e6099eb2562c366b5e2c4df1d51b54f2a3effae |
| Independent | 223 B | 748ff3ce2c3e7721a055ef0b2ab8a59d004da87ce1421b04e013e62b22f4ceb9 |

The primary verifier uses exact integers and fractions. It expands the weighted determinant by squared minors, checks all transformed coefficients, tests shifted tail pivots and verifies the rational identities behind the sharp estimates. It also tests stack edits, clock bounds, information counts, recurrence, averaging and the precision budget.

The three minimal failures are tested at weight five, link $-9/8$ and noise $5/81$. Eight isolated mutations were rejected under optimisation. They changed an import, a proof token, the formal threshold, a sign run, each of the three failures in turn and the prefix width. The reviewed source digest supplements the lexical checks.


## Formal verification boundary

The source was checked in memory under Lean 4.34.1 with matching pre-existing Mathlib libraries on the search path. The strict command was


```sh
lean -DwarningAsError=true --stdin < ResolutionHorizonEquilibrium.lean
```

It returned zero with no diagnostics. No project build or compiled module was produced. There are eight explicit imports and 26 public theorems. The scripts verify the reviewed bytes and source hygiene. They do not replace elaboration and kernel checking.


| Formal result | Domain and boundary |
|---|---|
| dwell_threshold, early_gain, weight_five | Exact weighted quadratic forms on rational triples for all natural dwells. Continuous contact is proved in the text. |
| ratio_witness, ratio_approach, ratio_infimum | The greatest nonnegative rational lower bound on the unsquared ratio via the rational scores. The text derives the scores and covers positive real rates. |
| endpoint_ceiling, unique_radius, endpoint_invariant | The rational radius criterion and invariance on the lower branch. The continuous path argument justifies the reduction. |
| path_kernel, exact_horizon, horizon_monotonicity, information_conservation | Actual modular shears, annihilator widths, refinement, path growth and the bit balance. Uniform counting identifies the entropy. |
| transfer_conservation, signed_balance | The section product and signed energy identity. The text treats the clock limit and the computation. |

The gap enclosures, tensor interpretation, symbolic machine and equilibrium law are analytic or arithmetic results outside the formal module. Finite sampling alone makes no claim about unbounded dimensions or arbitrary infinite trajectories.


## Source ledger

The three supplied study manifests passed before synthesis. The following fingerprints identify the specific texts cited in the monograph, in bibliography order.


| Title | SHA256 |
|---|---|
| What survives retracing? | b09d345b9c4814843ab99f616f51409da0302451fd04ee384700172916c61463 |
| From analytic estimates to finite operator tests | b86636df6c7c593ef5b01e485e421ffd755999fa29d1b97ceb218136db8dd369 |
| Shear, bounded transfer and the resolution of a cascade | 841485cda1ccfea3ae568fcec67cddfdc3aa53223d8bd1418b00f67886b1d8ed |
