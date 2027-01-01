# Why the finite bounds stop where they do

This T1-T4 false-bedrock sieve asks four questions of each result. What did the source actually give? Which change of representation makes the claim testable? What breaks at the boundary? Which conclusion survives without the source narrative?

## T1 · Source and prototype

| Question | Raw input | First unsupported inference |
|---|---|---|
| H · Does exact resolution closure prevent escape? | The local continuum comparison, lines 21-46, gives a closure example. The weighted cutoff in 388 IV controls an exterior norm, and V explicitly loses high frequencies | Setting the single feedback block to zero implies commuting projections or no lost energy |
| B · Does a positive head imply a gap? | 388 III gives a compressed Hermitian part on a fixed-margin strip. Its gate computation separately certifies nonzero minors | Ignoring the unresolved tail, interpreting the asymptotic remainder as a known error ball, or taking a modular residue as conditioning |
| C · Are adjacent pair tests enough? | Two-Pass Sections 4.1, 4.3 and 4.4 give a coupling term, a symmetric square and two dwell windows. The 390 IV filtration has at most two strict transitions | Inferring a specific tensor symmetry or a finite bound on the number of windows from a transition count |
| D · Does a scalar peak inequality imply attraction? | 390 IV gives both a terminal and a supremum inequality, followed by continuity and a smallness choice | Taking the smaller root without controlling intermediate values, or claiming an actual numerical basin for an unspecified constant |

[388 source notes](NS388_SOURCE_NOTES.md) and [390 source notes](GR390_SOURCE_NOTES.md) preserve the precise raw file and line ranges, including the 390 I finite-flight advice and 390 V cap restrictions. `SOURCE_SHA256SUMS.txt` fingerprints the eleven TeX inputs and both local comparisons. The audit independently checks the cited passages. 

The operative distinction in 390 II is the distance from compact maps.
Adding a rank-one gain of two to the zero operator keeps essential norm zero and changes the full norm to two.

## T2 · Representation and discrimination

**H.** Resolve shell and Haar level before estimating. Orthogonality makes the cost of the two possible omissions a maximum. Alternating the whole link with its transpose realizes the bound. The program walks scalar inputs through every cutoff for a grid containing all regimes of $G$. 

It compares the actual position and discarded amplitude with the closed formula.
The same matrix repeated twice gives a strict countercase to free alignment.

**B.** Put the chosen $M$ in a square-zero dilation. Use transpose inside and Hermitian part outside. Scalarization by lengths is sharp because one common singular direction realizes equality. The verifier compares direct block determinants to the eliminated one with its tail factor, then shifts every diagonal for a full gap. The independent audit has a separate cofactor formula.

**C.** Count paths on the symmetric tensor basis and keep its metric. An unnormalized binomial lift would change the first link. For unequal gaps use the output congruence polynomial and the whole sign string. Its value at one half is checked through the original conjugation. Interpolate the dependence on squared connector from four exact values. 

The audit independently works with both variables.
Rounding the damping down alone would not order these matrices. The two-sided norm allowance is essential.

**D.** Maximize the admissible end after a continuous excursion. The executable minimizes prefix slack over the full interval actually visited. That tests the branch selection independently of solving the quadratic for the peak. The peak is allowed to exceed the invariant endpoint radius.

Eight one-change mutations were run in memory against `verify_ns388_gr390_frontier.py`. Each was required to reach a failed arithmetic check. No mutant file is an input to the proofs.

| Change made in isolation | First rejecting check |
|---|---|
| Omit right damping in the two-pass product | H two-pass |
| Ignore the Gram weight | H shear |
| Drop the last retained shell one step early | H cutoff |
| Reverse the spectral shift on tail diagonals | B lower |
| Zero the connector | C support |
| Replace the fastest rate 176 by 175 | C transformed signs |
| Check the peak inequality only at the maximum | D jump |
| Replace the peak by the start in the terminal allowance | D equality |

The connector mutation matters even though its integer windows persist at zero. A check limited to window endpoints would miss a disconnected example.

## T3 · Boundary and smallest failures

| Result | Equality or limit | What defeats the tempting stronger claim |
|---|---|---|
| H | $G=1$ preserves the energy of an aligned packet all the way past any finite cutoff | One scalar packet suffices. One absent input penalty leaves unit error at time zero. Two cells suffice to turn a detail into the mean. Two coordinates suffice for closure without commutation |
| H, weighted triple | First safety contact lies strictly between dwells 31 and 32 | Earlier determinant zeros still have expanding directions. A positive determinant at dwell one hides two of them |
| B | At head $1/2$ all depths pass and the limiting gap vanishes | A geometric vector witnesses the limit. One tail defeats the test when its diagonal, link or head budget is relaxed. A skipped edge first occurs with two tails |
| C | The dimension-free ratio approaches $1/2$ without attaining it. Odd powers attain their fixed-dimension minimum at a tie | The three-mode $7/9$ case defeats pairwise sufficiency. Unequal gaps already give two windows in three modes. A full interval of nonzero connectors permits four in six |
| D | At $C=1,p=1/5$ the optimum is $4/81$, the endpoint $10/81$ and the peak $2/9$ | End $11/81$ works at $5/81$. A jump, a missing prefix bound, a missing end bound and the neutral coefficient each fail already in a scalar window |

Further read-through found two necessary qualifications. The double root in D removes the forbidden interval altogether. Also $C<1$ can make the peak bound alone decisive, and negative $p$ can move the worst start away from the proposed radius. The [main proof](NS388_GR390_ANALYTIC_FRONTIER.md) gives paths and parameters. 

The normalization of shell units and the choice of coordinates define models.
Minimality here refers to the failing mechanism, without a claim of minimal dimension for four bands.

## T4 · Exact stopping criterion

* H stops at the weighted one-way shift and its Galerkin limits. It proves no extension of a field beyond the accumulation time.
* B stops at the stated matrix uncertainty class. A sharper truncation needs a new estimate on the discarded directions. Rank alone cannot supply that estimate.

* C stops after polynomial root counts, enclosure of the parameter interval and a continuity proof for a fixed finite number of triples. The latter supplies no universal connector size.
* D stops at a universal implication for admissible scalar windows. The preprint's constants, persistence of regularity and compatibility of successive solutions require separate analysis.

**NO_FORCED_LINK.** Neither the finite checks nor the analytic proofs here establish or disprove global PDE regularity, blowup, spacetime stability or censorship. The two exact programs are independent of the preprint files at runtime. The source fingerprints check provenance separately.
