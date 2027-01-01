# Adversarial audit of finite equilibrium under observation

The claims audited here are the [three finite theorems](CONTINUUM_EQUILIBRIUM_RESOLUTION_SYNTHESIS.md).
The [independent verifier](verify_continuum_synthesis_independent.py) was implemented from the mathematical data before reviewing the other implementation.
It imports only standard library modules.
Its calculations read no source code, external coefficients, test outputs or witness files.

Optional text checks follow the arithmetic.

## C1. Which entropy and which resolution?

* Full support on the chosen invariant slice matters. With it, a positive cell of the joint table is equivalent to an actual edge. Invariance gives both margins, so one occupied cell in every row forces one in every column and conversely. A stochastic right inverse would require disjoint supports of the rows by extremality of the point masses. A split rules it out.

* The verifier counts ordered pairs of states with different next labels within a cell of size $s$ and divides by $|X|s$. This gives the stated conditional quadratic entropy at uniform measure. It minimizes predecessor mistakes separately in each incoming cell. The two zeros agree, but on the four-cycle labeled $0001$ their values are $1/3$ and $1/4$. They do not generally agree numerically.

* An orientation mutation initially survived the primary tests. On the seven-cycle $0001012$, the joint numerator has rows $(2,2,0),(1,0,1),(1,0,0)$. The column maxima sum to five and the row maxima to four. This gives predecessor error $2/7$ versus forward error $3/7$. The conditional quadratic entropies for the forward and inverse permutations are $3/7$ and $5/14$. Both verifiers now reject this mutation.

* The window horizon is the length by which every distinguishable pair has separated.
  The first equality in two successive cell counts precludes later splitting, since the word successor is then a function.
  This gives the bound $|X|-|s(X)|+1$ by counting strict refinements.
  The prefix witness rotates three bits and fixes the fourth.

  The code checks the inverse on every word and gets fiber sizes $8,4,2,1$, with both errors $1/2,1/2,0,0$.
  Hence $R^*=3$.
  The fourth prefix is an extra sensor refinement.
  Prepending a constant partition defeats monotonicity for arbitrary refinements.

* Conditional averaging of lifted indicators on the 16 states gives (1) and (2) on this witness.
  The sum uses **unnormalized** indicators.
  In the first two resolutions, averaging after every step loses all label information by step $R$, while the actual permutation returns at step three.
  The stationary law remains stationary.
  Closure gives a reducing subspace because the fine operator is finite and unitary.

  The matrix unit example verifies why arbitrary operators need a separate check.

## C2. Which gap controls which observation?

In the scaled metric the response row is $F=(2M,\beta B^*,0,\ldots)$.
Taking its adjoint in the tail metric inserts $C_n^{-1}e_1$.
The two positive terms in $FF^*$ act on separate tensor factors, so maximizing product vectors attain the stated sum.
Different edges have orthogonal ranges.
Deletion at the boundary keeps the transfer transient.

Completion of the square preserves negative index and nullity because $C_n\ge I/2$.
A negative test on $u$ produces growth from $F^*u$ by Cauchy-Schwarz.
The choice of the response and of the metric is a model assumption.
A positive margin allows the hidden input within the energy budget even when the observation fails to close.

The independent computation accumulates signed minors by assigning one unused column per row.
It recovers the first inverse column by cofactors and checks the full tail equation, the recurrence's closed form through depth nine and the scalar neutral case at tail diagonal one.

For the plane it multiplies the frame factors, checks non-normality and constructs the complete $6$ and $8$ dimensional forms on the indicated reducing subspace.
Both mode coordinates are retained.
The full determinant divided by $\det(C_n)^2$ reproduces the reduced one.

| Depth | Response | Reduced determinant | Leading minor signs at zero | Bracket for full gap in millionths |
|---|---|---|---|---|
| 2 | $10/21$ | $925/112896$ | ++++++ | $(12548,12549)$ |
| 3 | $42/85$ | $-1891/1849600$ | ++++++-- | $(-1569,-1568)$ |

Every lower endpoint passes all leading minors after shifting **every** diagonal.
Every upper endpoint gives negative determinant.
The lower tests extend from this subspace by $D_R\le I$, and the upper tests use the attained eigenvalue one of $D_R$.
At fixed zero shift, varying the coefficient of $MM^\top$ in place of 4 gives critical brackets $(4125015,4125016)$ and $(3983838,3983839)$ in millionths.

The head-only shift fails the full gap brackets.

For the signed last visible bit $v$ and $u=v(8,1)^\top$, the dual margins are $1387/1344$ and $-145/1088$.
I evaluated the actual adjoint packet on all microstates, including adjacent tail cross terms, then applied the response row.
Outgoing minus incoming squared norm is respectively $-1834423/1806336$ and $790773/5918720$ at both split resolutions.
This checks growth directly.

For either closed resolution the residual is zero.

### Three modes

I expanded each minor of $U^{-1}\Lambda U\Lambda$ by its intermediate index set, then squared and summed with weights $(-b)^r$ for minors of size $r$.
The ordered damping factors cap the degree after squaring at 64.
Direct numerical substitutions here use rational powers only.
The transformed coefficients have alternating run lengths starting positive of $(26,30,8,1)$ at $4$ and $(25,31,8,1)$ at $128/31$.

Both give the reported leading minor signs at dwells $0,1,10,31,32$.
The three determinant crossings exhaust the three sign variations.
Simplicity makes each change of negative index at most one.
The drop from three to zero requires all three changes.
A positive determinant at dwell one still admits gain.

A separate integer proof checks $4\|M e_3\|^2>1$ directly at each dwell from 1 through 31.
At dwell 32, $z=(32/33)^{32}<3/8$.
On $0<z\le3/8$ the three off-diagonal magnitudes are positive constants times $z^8-z^{15},z^2-z^5,z^2-2z^5+z^{12}$.
Their derivatives have signs given by $8-15z^7,2-5z^3,2-10z^3+12z^{10}$, all positive.
The diagonal magnitudes increase too.
The verifier checks $(128/31)\|M(3/8)\|_F^2<1$.

Thus even the upper bound on the return cost, $1/32$, leaves strict contraction for the entire tail of integer dwells.
The direct sum passes at $(n,\tau)=(2,32)$ and fails at $(3,32)$ and $(2,31)$.

## C3. Scope of the equivalence

The cycle mean of the visible chi-square deviation is conserved by reindexing.
A quotient permutes labels with their weights.
It therefore preserves the visible squared deviation and gives reconstruction from the current marginal.
Conversely $1+Bf$ for an indicator has nonnegative entries and the same marginal as equilibrium.
When $Bf\ne0$ the next deviation $B^*Bf$ cannot vanish.

This proves necessity even on rational laws.
I checked the perturbation with unequal label sizes and with a nonuniform invariant law represented by equal copies.
The hidden-bit tests return $1/3,2/3$ versus zero.
In the phase formulation the clock must be visible, and phase $-1$ supplies the successor.

A fixed conserved scalar descends precisely when constant on each observed fiber. The unrestricted scalar biconditional would be false. Reading $(a,d)$ recovers $d$ while the next label can split. Reading $(a,b,c)$ gives a commuting quotient while hiding $d$. The same two obstructions occur with a single three-cycle and with a merged pair under the identity, respectively.

The verifier enumerates permutations and partitions by choosing the block of the least remaining state.
For sizes one through five the numbers of systems are $1,4,30,360,6240$, of which $1,4,18,120,840$ close.
As a counting cross-check, each partition shape contributes $n!$ closed pairs by orbit-stabilizer.

For each system I tested forward and backward decoding, consecutive windows, the explicit phase permutation, binary invariants, joint targets and law separation.
Unit transfers inside cells span the marginal kernel, so they test whether any initially hidden perturbation becomes visible.
The first split occurs at size three.
The cycle with labels $001$ has both defects $1/3$ and symmetric flow.

Simultaneous split and current require at least three labels and four states.
The cycle $0012$ attains these minima with defects $1/4$ and current $3/4$.

## Adversarial controls

Each built-in rejection requires a specific failure. In a reported one-off optimized run (without a shipped mutation harness) I changed one expression at a time in memory in the independent verifier. All thirteen changes reached a failing arithmetic check.

| Mutation | Rejecting test |
|---|---|
| Rotate into the wrong bit | Permutation |
| Divide pair counts by the full population twice | Prefix threshold |
| Maximize predecessor mistakes | Unequal defect values |
| Optimize forward predictions instead of predecessors | Predecessor direction |
| Reverse the phase sign | Lifted conservation |
| Move the density index with the observed index | Conserved average |
| Omit the right damping | Ordered product |
| Shift only the head | Spectral bracket |
| Link adjacent coordinates instead of corresponding modes | Schur sign |
| Reverse feedback on the prepared packet | Actual energy change |
| Change rate 11 to 10 | Polynomial signs |
| Substitute 4 for the reserve weight | Polynomial signs |
| Give the triple unit squared transmission | Direct sum |

## Operational sieve and reproduction

I checked the [four tests](RECURSIVE_WHY_PEEL_CONTINUUM_SYNTHESIS.md) against the four operational headings and reported a separate manual replay of the twelve primary mutations under optimization; each failed at the named test. This historical run is not repeated by the repository-only commands.

* **T1** checked invalid dynamics and measures, both invariant bit slices, the indicator perturbation, the tridiagonal solve and the full spectral shift.

* **T2** separated fixed relabelings from changing the counting unit. Every fixed bank translation is a permutation. The paired count changes from $1/2$ to zero. The raw output with destination weight four agrees with the doubled row. Removing that weight changes the depth-three decision.

* **T3** tested the reverse decoder, the weighted adjoint, the energy of a prepared packet, the phase label and the kernel of the law projection. The primary determinant interpolation and the independent minor expansion agree on both sign strings.

* **T4** gives separate decisions for label closure, strict dissipation and each conservation target. The minimal split, the zero-margin scalar, the failing third tail and the scalar counterexamples enforce the boundaries.

For each program I compared raw stdout bytes under `-I -B`, `-I -O -B` and `-I -B -W error` in this folder, which ships without the optional reference directory. Each of the six runs exited zero with 0 B stderr and `PYCACHE=0`. The three modes agree byte for byte for each program. The optional source-quotation checks skip when that directory is absent. All mathematical tests run regardless.

| Program | Bytes | SHA256 of stdout |
|---|---|---|
| Primary | 436 | `b35586c8c6850ea19841f594fddb23a3b21c6f13888562bc60e81a95dc315a57` |
| Independent | 261 | `64bee5a1bc3803d4153df4d03f56d483e35dd0a6c7edfdfc4430f52e735a3578` |

Both syntax trees are free of assertion statements, floating-point and complex literals. I instrumented division in memory. Every arithmetic division returned a fraction. Other uses of the division operator joined paths. The release integrity check is `sha256sum -c SHA256SUMS.txt` on every file in this folder except the checksum file, including this audit.

**NO_FORCED_LINK.** The proofs certify a finite permutation, its observations, and a separately chosen shell response. They supply no physical arrow of time, cosmological model, quantum gravity result, or conclusion on global three-dimensional Navier-Stokes regularity or blowup.
