# Adversarial audit of the resolution horizon

The integer dwell threshold is 32 at weight 4. The full coercivity gap changes sign between two and three tail blocks in the specified planar example. The sharp lower limit of the unsquared threshold ratio is $1/2$. The endpoint noise ceiling is $4/81$ for the stated scalar tests. These four conclusions have different hypotheses.

A common observation schedule can use them together only when each test has its own justification.


**NO_FORCED_LINK.** The results concern exact finite operators, prescribed scalar inequalities, a switched return and a partially observed permutation. They give no conclusion on global regularity or singularity formation for the unforced three-dimensional Navier-Stokes equations. The Millennium problem remains outside the scope of every certificate here.


## Source reconciliation

I checked the three supplied studies against their manifests, including all 22 listed files. The additional source manifest for the finite operator study also passed. The following locations refer to one-based lines in the supplied texts. The titles, sections and mathematical conditions identify the sources independently of the directory layout.


| Study and location | What the argument uses | Restriction checked |
|---|---|---|
| *What survives retracing?*, A1, lines 25 to 39, and A2, lines 41 to 61 | $R=U^{-1}DU$, the metric test, and the two triangular passes $RD^j$ | A large singular value of a retrace with strict damping is compatible with decay of its powers. The second damping changes the off-diagonal entry. |
| Same study, A4, lines 94 to 115 | The positive-time planar test and its small-time limit | The threshold $16\alpha\beta/(\beta-\alpha)^2$ is squared and presumes $0<\alpha<\beta$. Lines 117 to 128 distinguish reversed rates. |
| *From analytic estimates to finite operator tests*, Stage A, lines 23 to 33, and H, lines 35 to 76 | Two-pass entries, one-way projection, energy weight and the triple | The weighted gain is $b\lVert M\rVert_2^2$. Dwell inside a link and number of links are separate variables. Forward closure alone does not imply commutation. |
| Same study, B, lines 78 to 110 | The uncertainty class, the scalar comparison chain, sharp gaps and first edge failure | Ordinary transpose occurs inside the complex shear product. Compression is orthogonal. The scalar reduction requires the stated bound on every link and excludes skipped edges. |
| Same study, C1, lines 114 to 161, and C2, lines 177 to 194 | Normalised symmetric power, pair thresholds and the coefficient transformation | The maximum of the squared scores corresponds to the minimum adjacent threshold. The degree 64 row belongs to the weighted triple at $b=4$. |
| Same study, D, lines 215 to 247, and horizon map, lines 251 to 261 | Sharp radius criterion and its scope | Every prefix is controlled and the trajectory is continuous. The conclusion is about endpoints. |
| *Shear, bounded transfer and the resolution of a cascade*, Theorem 1, lines 68 to 112 and 143 to 154 | Prescribed handoff, pulse, product law, signed balance and clock | The section has $AJ=1$. Finite accumulation needs an infinite run and the chosen decreasing time steps. |
| Same study, Theorem 1, lines 156 to 201 | Discounted dual update and exact two-stack simulation | The second dual component alone suffices. A finite table acts on exact rationals whose denominators need not be bounded. |
| Same study, Theorem 2, lines 209 to 269 | Kernel index, low-bit observations, binary calibration, conditional averaging and recurrence | The driving word is known and independent of the unresolved variable. The entropy formula uses uniform conditional sampling. |
| Same study, Theorem 3, lines 271 to 285 | Obstruction to descent of a physical predicate | Auxiliary histories with the same record can obey different differential laws. Only the dissipative shear obeys the specified positive-viscosity equation. |

The proposed price per unresolved bit is an extra modelling assumption. None of these sources measures such a price in a fluid.


## Independent operator checks

### Weighted dwell

The independent calculation applies $D,U,D,U^{-1}$ in that order to each coordinate vector, solving the final triangular system from the bottom row. Write $C=18M$ for the resulting scaled matrix. With $z=w/(1+w)$ form


$$
Q(w)=(1+w)^{64}\det(324I-4C^\top C).
$$


To see why 65 evaluations suffice, expand the original determinant in squared minors. Each minor of $U^{-1}DUD$ uses two sets of distinct damping indices. Each set contributes at most $11+4+1=16$ to the degree. Squaring therefore gives degree at most 64. I recovered $Q$ from the values at the integers 0 through 64 using forward differences in the falling factorial basis.

Checks at $-3$ and $87$ lie outside the interpolation grid. The coefficient signs, in increasing order, have runs $+26,-30,+8,-1$, where the numbers count coefficients.


The leading signs at dwells $0,1,10,31,32$ are respectively $-+-$, $--+$, $++-$, $++-$ and $+++$. Inertia follows from successive ratios of leading determinants, starting with determinant one. The negative counts are $3,2,1,1,0$. Three sign-changing intervals exhaust the three variations allowed by Descartes' rule, counting multiplicities. The first two simple crossings leave growing directions.

The last, strictly between 31 and 32, is the only contact of the largest weighted singular value with one.


As a separate check, the last column gives strict gain at every integer dwell from 0 to 31. At 32 its squared length lies in $(230515,230516)/10^6$ and the squared Frobenius norm lies in $(230516,230517)/10^6$. From 33 onwards $z<4/11$. The absolute off-diagonal entries are bounded by $7z^8/3,7z^2/3,49z^2/18$.

Substituting $4/11$ into these bounds and the diagonal powers gives a squared Frobenius bound below $1/4$. The verifier also checks the separate rational bounds at $3/8$ and $48/125$ used by the formal proof.


### Full gap

For any admissible vector, replacing each block by its length gives the scalar Jacobi lower bound by Cauchy-Schwarz. Equality in the extremal problem is realised by negative identity links, least tail diagonals, worst head and a common top left singular vector. The isolated scalar tail determinants satisfy $d_0=1$, $d_1=5/2$ and $d_{n+1}=5d_n/2-d_{n-1}$. Hence $g_n=d_{n-1}/d_n$ for $n\ge1$.


I assembled the entire real symmetric matrix with head $I-4MM^\top$, $M=\left(\begin{smallmatrix}4&4\\0&1\end{smallmatrix}\right)/16$, and two-component tails. Its determinant divided by $d_n^2$ gives the head determinant below. The last column comes from shifting every diagonal of the original matrix.


| Tail depth | $g_n$ | Head determinant | Open interval for $10^6\lambda_{\min}$ |
|---|---|---|---|
| 2 | $10/21$ | $925/112896$ | $(12548,12549)$ |
| 3 | $42/85$ | $-1891/1849600$ | $(-1569,-1568)$ |

All leading determinants are positive at each lower shift. The full determinant is negative at each upper shift. These strict inequalities certify the brackets even when the lower shift is negative. At the limiting scalar head $1/2$, the vector with entries $2^{-j}$ gives quadratic value $4^{-n}/2$ and squared norm at least one. Strict finite positivity there cannot give a uniform positive gap.


### Ratio

For the ascending arithmetic rates the symmetric tensor lift uses a planar shear divided by $\sqrt m$. The normalised link coefficient is $\sqrt{(j+1)(m-j)/m}$. The operator norm on the symmetric subspace attains the tensor bound on a pure power of a maximising vector.

For the planar test, the factor multiplying the small-time limit exceeds one by log convexity and increase of $\sinh(t)/t$ for $t>0$. These steps justify using the rational threshold scores.


I checked the minimum pair threshold directly for orders 2 through 41. For a separate extremum check, consecutive scores exchange order at $x_j=m(j+1)/(m-2j)$ when $0<2j<m$. On an active piece the derivative has the sign of


$$
(2j+1-m)x^2+2j(j+1)x+mj(j+1).
$$


It cannot cross from negative to positive on the positive ray. At a switch write $v=j(m-j)$. The score $(v+m+1)/(4v+2m)$ decreases with $v$ and is strictly greater than $1/4$. The limits at zero and infinity are respectively one and $\max_j(j+1)(m-j)/m^2$. For even $m=2q$ the latter equals $1/4+1/(4q)$. Thus the infimum after taking square roots is $1/2$ and no finite instance attains it.

The alternative argument using $\lfloor mx/(m+2x)\rfloor$ and the sequence $x=m^2$ is also checked. At $x=64/17$ the order-two ratio is $7/9$ and the order-three squared ratio is $115/243$.


## Endpoint barrier and failures

Set $a=1-p$ and $B=C+a$. If $r+\delta\ge1/(4C^2)$, the prefix parabola allows a rise to an arbitrarily large end starting at $r$. A double root leaves no forbidden open interval. Otherwise continuity traps the running peak on the lower branch. At saturation, parametrise by peak $t$ and write $x=t/C-t^2-\delta$. The largest end $y=px+C(\delta+t^2)$ satisfies


$$
y-x=B\left[\left(t-\frac{a}{2CB}\right)^2+\delta-\left(\frac{a}{2CB}\right)^2\right].
$$


The peak and this end both increase weakly with the start on the allowed branch. A linear rise followed by a linear descent attains the bound. At $C=1,p=1/5$ the double contact in this last square occurs at $t=2/9$, $\delta=4/81$ and $r=10/81$. Here $r+\delta<1/4$. The endpoint can stay in the interval even when the peak exceeds its radius.


| Perturbation | Exact failure | Meaning of minimality |
|---|---|---|
| Increase the weight to 5 at dwell 32 | Five times the last column's squared length exceeds one. At weight 4 the Frobenius test passes. | Next integral weight for this triple. At fixed weight 4, dwell 31 is the immediately preceding failure. |
| Replace one scalar link $-1$ by $-9/8$ | With diagonals $1/2,5/2$ the determinant changes from $1/4$ to $-1/64$. The vector $(9/4,1)$ gives $-1/32$. | One tail and one coordinate per site are the smallest sizes for an edge violation. |
| Increase the noise to $5/81$ | The path $10/81\to2/9\to11/81$ passes every prefix since $z-z^2$ increases up to the peak. The end saturates its bound and escapes. | One scalar window and the next grid point in units of $1/81$. Arbitrarily small positive excess rules out a common radius by the square identity. |

## Resolution and conservation

The real transfer uses a handoff after the shear and selection. Its gains $5/3,13/5$ give pulse ratios $16/9,144/25$. Multiplying the amplitude and dividing the reservoir by the same gain preserves $AJ$. On the designated section $A^2-J^{-2}=0$. This is signed cancellation.

The increments $A^{-2}$ give geometric bounds $169/144$ and $25/16$ on $A_n^2(T-t_n)$, sharp for opposite constant continuations. A constant time step would remove finite accumulation.


The transpose divided by two multiplies its second component by $5/6$ or $13/10$. An infinite sequence of zeros gives decay and an eventual constant one gives divergence. The reduction uses a binary machine with a finite transition table, exact storage and the convention of continuing after a halt.

The two disjoint top-digit intervals permit a finite read rule, and each tape edit preserves the stack interpretation. The verifier compares both moves against direct sequences for both written symbols and every pair of stacks of length at most four, including empty stacks. This checks the local rules.

The impossibility of deciding the general divergence question follows from the reduction in the text.


In the dyadic register, fixing the low $r$ bits of the second coordinate leaves a translate of $2^rY$. Every observed history has a fibre of the same size because the differences form the kernel of a homomorphism. The least power of two annihilating every prefix also annihilates every letter by differencing. Conversely, annihilating every letter annihilates every prefix by summation.

Thus the path requirement $P_n$ is monotone. The single-time requirement can fall. For $m=5$ and repeated $8/3$ the first four snapshot requirements are $2,1,2,0$, with path requirement two throughout.


Under uniform sampling in one initial cell, observed path entropy plus remaining hidden ambiguity is $m-r$ bits. Full uniform sampling also allows the inverse conditional count by subtracting the shear. Repeated independent refilling averages each accessible coset in a moving frame and is idempotent. Keeping the original hidden value instead permits recurrence.

A one-bit example with shear one splits and returns in two steps.


The verifier counts complete histories for all pairs of residues through width four and for all 32 binary words of length five through width seven. It checks every retained width in each case. For the price rule $\delta=\delta_0+\lambda(P_n-r)_+$, $\lambda>0$, a baseline above $4/81$ precludes feasibility. Otherwise the least admissible width is


$$
\max\left(0,P_n-\left\lfloor(4/81-\delta_0)/\lambda\right\rfloor\right).
$$


Enumeration over opposite consecutive shears checks the floor, equality and saturation cases. In the simultaneous calibration, low-bit widths zero, one and two cost $6/81,4/81,2/81$ respectively. Only width two among these three gives reversible path tracking. For the opposite shears a price based only on the final snapshot would charge zero above baseline, even when the path splits.


## Formal scope and reproduction

The distributed module has status `uncompiled_source`. I checked the source in memory with Lean 4.34.1 via standard input, with implicit undeclared binders disabled and warnings treated as errors.

The eight imports cover rational floors, modular arithmetic and the six tactic modules for field simplification, generalised congruence, linear arithmetic, numeral normalisation, positivity and polynomial identities. A second pass with an explicit `Std` import also succeeded.

The 26 public proofs use only the standard foundations of propositional extensionality, choice and quotient soundness, or subsets thereof. The module contains no prohibited tokens. No compiled artefact is required or supplied.


| Formal section | Scope checked |
|---|---|
| Dwell | Rational vectors, positive squared length, strict energy contraction for all natural dwells from 32, earlier gain and the weight-five witness. |
| Ratio | The greatest nonnegative rational lower bound for the square roots of the maximum scores. The analytic derivation of the scores is a separate argument. |
| Barrier | Rational radius test, sharp ceiling, uniqueness, escape and endpoint invariance given the lower-branch hypothesis. Continuity supplies the branch in the written proof. |
| Horizon | Truncated natural subtraction, path monotonicity, information balance, actual shear permutation, least annihilating width, exact tracking equivalence, product and signed energy conservation. The entropy interpretation uses the counting argument above. |

The independent script uses integer and rational arithmetic. It reads the adjacent Lean source, checks the import and public theorem lists and matches the digest of the reviewed text. It neither imports the primary verifier nor consults the reference collection. The finite tests supplement the analytic arguments for continuous parameters and unbounded orders.


```sh
python3 -I -B verify_ns_equilibrium_monograph_independent.py
python3 -I -O -B verify_ns_equilibrium_monograph_independent.py
python3 -I -B -W error verify_ns_equilibrium_monograph_independent.py
```

In a fresh directory with just the independent script and the Lean source, all three modes returned zero, produced identical standard output, wrote zero bytes to standard error and left no bytecode cache. Separate negative tests changed an import, removed a theorem name, altered a rational constant or inserted a prohibited word. Each modified copy was rejected in optimised mode.
