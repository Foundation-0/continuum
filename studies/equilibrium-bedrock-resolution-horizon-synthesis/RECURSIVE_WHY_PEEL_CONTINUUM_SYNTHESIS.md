# Why the finite conclusions stop here

Use this false-bedrock sieve with [C1, C2 and C3](CONTINUUM_EQUILIBRIUM_RESOLUTION_SYNTHESIS.md).
The four tests follow the operational headings “Error or bug | Change of basis or ansatz | Dual or inverse view | Certificate”.
Each pass asks why the preceding explanation survived.
A changed answer under a legitimate relabeling signals a calculation error.

A changed answer under a new metric, observation or target specifies a dependency that must remain in the theorem.

## T1. Error or bug

1. **C1. Why does a reversible motion appear random?** In `Observation` count one weighted edge per state and compare both margins to $p$. Reject a repeated image, a zero mass and unequal masses on a cycle. Compute the impurity a second way by summing the residual squares on label indicators. If the answers disagree, stop before interpreting any entropy.

2. **C2. Why can the tail change the sign?** In `planar_tests` multiply the factors in their declared order. Solve the entire tridiagonal system on its first column and compare with the reciprocal recurrence. At each endpoint shift every diagonal of the full matrix. Require the direct determinant to equal the reduced determinant times the squared shifted tail determinant.

3. **C3. Why is information missing at equilibrium?** In `test_decoders` check normalization, the unchanged observed marginal and the next deviation for $1+Bf$. Reject a construction that changes the present observation. In `prefix_tests` repeat the closure test separately on each invariant slice $d=0,1$.

## T2. Change of basis or ansatz

* **C1.** Apply the fixed translations checked in `measurement_controls`.
  Verify bijectivity for all pairs of residues modulo 32 and compare the defects under every translation.
  Compare this with changing the counting unit in the paired measurement example.
  The paired example changes $1/2$ to zero.

  Changing the resolution by inserting a constant sensor gives zero before the split, so arbitrary refinement alone cannot give a single threshold.

* **C2.** In `packet` compute the raw output at the next site and multiply its energy by four. Require agreement with the doubled row in unweighted coordinates. At three tails omitting the weight changes the planar test to a pass. At dwell 31 weight one also passes for the triple. The named metric and the order of damping are essential.

* **C3.** Change only the target or the observed bits. An observer of $(a,d)$ knows $d$ despite a split. An observer of $(a,b,c)$ tracks the labels exactly but cannot know $d$. The proposed unrestricted equivalence for a scalar fails in both directions. Test the cycle mean over laws and the phase label separately.

## T3. Dual or inverse view

* **C1.** Decode predecessors column by column.
  Compare the zero set with forward row splitting on all permutations and partitions through size four, under uniform weights and weights proportional to one plus the least state index on each cycle.
  The seven-cycle labeled $0001012$ gives predecessor error $2/7$ and forward error $3/7$, exposing a swapped decoding direction.

  The cycle labeled $0001$ separates the values $1/3$ and $1/4$.
  The cycle labeled $001$ separates uncertainty from current.
  A plain matrix transpose fails the weighted Gram identity on that example.

* **C2.** Complete the square in the tail variables and reverse the test by feeding the adjoint packet into the actual edge.
  Its energy change is negative at depth two and positive at three.
  This establishes a realizable gain.
  Checking just the eigenvalues of the local response would miss it.

  In `dwell_tests` reject determinant-only safety at dwell one and recompute the transformed signs from 65 rational samples plus a separate evaluation point.

* **C3.** Test differences between point laws in the same cell over the whole period. They span the kernel of the marginal map. The squared deviation can factor through the current marginal only if every such difference stays invisible. In the phase formulation run the label backward and advance the clock forward. Phase $-1$ must give the next ordinary label.

### Rejection record

In the reported one-off manual mutation run (no harness shipped), in the [primary verifier](verify_continuum_synthesis.py) each row below was changed separately in memory with optimization enabled. Each change reached the named failing check. The on-disk verifier contains the unmodified expressions.

| Single change | First rejection |
|---|---|
| Halve row impurity | `entropy` |
| Minimize correct predecessor mass in each column | `split signs` |
| Replace column maxima by row maxima | `decoder orientation` |
| Halve the perturbation only in the input density | `transported deviation` |
| Use positive time in the phase label | `phase conservation` |
| Duplicate the second bit in place of the rotated first bit | `permutation` |
| Drop the planar right damping | `ordered product` |
| Shift only the head in the full matrix | `shift all blocks` |
| Give the destination site unit weight | `site scaling` |
| Replace triple rate 11 by 10 | `Descartes runs` |
| Use weight 4 instead of $128/31$ in the second certificate | `Descartes runs` |
| Mask the translated bank index to four bits | `fixed translation` |

## T4. Certificate and stopping rule

| Question | Accept exactly when | What remains outside the certificate |
|---|---|---|
| Does observation preserve deterministic tracking? | Every occupied fiber has one successor. For consecutive windows the first equality of successive cell counts certifies stabilization. In the four-bit family $R^*=3$. | A thermodynamic arrow or increasing stationary entropy |
| Does the shell response dissipate strictly? | The Schur form is positive definite. The scalar modified tail is neutral at $c=1$. The full planar gaps straddle zero at depths 2 and 3. Both determinant polynomials exhaust their three sign variations, certifying triple dwell 32 and the whole later tail. | Attraction of the underlying permutation or a universal physical bath |
| Can a conserved quantity be recovered? | For a specified scalar require fiber constancy. For the conserved cycle mean on all laws, or the conserved label with visible phase, require quotient commutation. | Universal access to unknown hidden invariants |

**NO_FORCED_LINK.** A finite counterexample ends the corresponding universal claim. An exact certificate stays with its specified operator, metric, measurement and target. A physical identification would require independent equations and estimates. No conclusion about cosmology, quantum gravity or global three-dimensional fluid regularity enters the tests.
