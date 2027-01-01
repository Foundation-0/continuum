# From analytic estimates to finite operator tests

**Scope.** The theorems below concern explicitly defined matrices, Hilbert sums of those matrices and scalar inequalities. All constants in the examples are chosen here. The proofs use no conjectural existence, blowup or stability input. “New” refers to extensions derived here relative to the supplied notes. No claim of bibliographic priority is intended.

| Result | Exact decision |
|---|---|
| H · resolution | Worst error at every dyadic time and over all times, including the loss of uniform convergence at equality |
| B · coercivity | Sharp robust Schur and full eigenvalue thresholds. Two tail blocks pass and three fail in the same example |
| C · resonance | Sharp adjacent-pair penalty in every symmetric power. A connected six-mode shear has exactly four gain windows on an entire interval of couplings |
| D · return | Optimal input error for a common invariant interval of terminal values under a two-inequality barrier |

## Stage A · What enters the calculation

[Family 388 source notes](NS388_SOURCE_NOTES.md) and [Family 390 source notes](GR390_SOURCE_NOTES.md) are part of this report. They give the full raw `openai/math` file names, one-based lines, verbatim extracts, hypotheses and error terms for all eleven papers. The following crosswalk identifies exactly what survives the change of problem.

| Source step | Retained operation | Additional data we choose |
|---|---|---|
| 388 I isolated mode, II first-contact barriers, IV exterior weight and V high-frequency remainder | Split a controlled part from omitted directions, compare growth after weighting | Orthogonal Haar levels, one-way shell shift and specified penalty per level |
| 388 III isolated shear and compressed pressure equation | Hermitian part of an inverse times its ordinary transpose, followed by orthogonal compression | A nilpotent dilation and an explicit uncertainty class for the remainder and tail |
| 390 I optical comparison and refinements, II essential norm, III high damping, IV filtration, V inverse losses, VI compact and far energies | Keep endpoint signs, every amplification factor and distinct bounds on different blocks | Finite sweeps and explicit norm bounds. The papers supply no matrix entries for these sweeps |
| 390 IV terminal estimate | Couple a peak inequality to a smaller terminal coefficient | Require the first bound on every prefix with the same constant. Admit every continuous scalar trajectory satisfying the two tests |

The finite input is `refs/twopass_analytic/TWOPASS_ANALYTIC_THEOREMS.md`, especially Sections 2-3 and lines 198-239, 289-306, 318-349. 

Its conventions are
$$
 R=U^{-1}DU,\qquad M=RD,\qquad K=\|M\|_2^2 .
$$
Here $U$ is invertible and $D$ positive diagonal. For $U=I+sE_{12}$ and $D=\operatorname{diag}(r,t)$, the upper entry of $M$ is $st(r-t)$ and the diagonal is $(r^2,t^2)$. 

For $U=\exp(s(E_{12}+E_{23}))$ and $D=\operatorname{diag}(x,y,z)$ the three upper entries in order $12,23,13$ are $A=sy(x-y)$, $B=sz(y-z)$, $C=s^2z(x+z-2y)/2$.
At unit norm and $0<x,y,z<1$, putting $H=1-x^4,J=1-y^4,L=1-z^4$, the two adjacent slacks $HJ-A^2,JL-B^2$ must be nonnegative and their product must cover $(JC+y^2 AB)^2$. This is the prior three-mode test. We use the full Gram matrix at arbitrary weights.

The resolution input is `refs/ns388_p345_continuum/CONTINUUM_NS388_CONVERGENCE.md:13-17,21-46,60-79`. It reports a proposed commutation defect, a finite closure example and an obstruction to reading PDE conclusions off shell vocabulary. One statement there needs correction. 

For an orthogonal projection $P$,
$$
 PT-PTP=PT(I-P)=0
$$
is exact forward closure. Commutation **also** requires $(I-P)TP=0$. With $P=\operatorname{diag}(1,0)$ and $T=E_{21}$ the first block vanishes and the second equals $T$. This is the smallest nontrivial split. H quantifies what the missing block can cost.

## Stage B · Theorem H. A sharp resolution horizon

On shell $j\ge0$ of frequency $2^j$ take $x_j\in L^2([0,1];\mathbb R^d)$. Level $\ell=0$ is the constant subspace. Level $\ell\ge1$ is the orthogonal difference between functions constant on $2^\ell$ equal dyadic cells and those constant on $2^{\ell-1}$. Write $x_{j\ell}$ for that component. 

For $b>0$, $\eta,\theta\ge1$ use
$$
 E_b(x)=\sum_{j,\ell} b^j\|x_{j\ell}\|_2^2,\qquad
 E_+(x)=\sum_{j,\ell}(b\eta)^j\theta^\ell\|x_{j\ell}\|_2^2 .
$$
Take the Hilbert spaces of finite respective energy. The Galerkin projection $P=P_{N,L}$ keeps $j\le N$ and $\ell\le L$, of rank $(N+1)2^Ld$, $N,L\ge0$. The shell-only version uses constants throughout and drops the transverse error term.

Let $(Tx)_0=0$ and $(Tx)_{j+1}=B_jx_j$ pointwise with $B_j$ independent of position. Each link can be $M$ or $M^\top$ independently. One may enlarge this class to arbitrary spatially constant linear maps of operator norm at most $\sqrt K$ retaining these choices. The transposed **whole** two-pass map is an allowed link by definition. 

Merely transposing $R$ before the last damping would be different.
At $t_k=1-2^{-k}$, $k\ge0$, let $x^{(k)}=T^kx$ and $u^{(k)}=(PTP)^kPx$. Put $G=bK$. 

Then
$$
 \boxed{\sup_{B_j,\,E_+(x)\le1} E_b(x^{(k)}-u^{(k)})
 =G^k\max\{\eta^{-(N+1-k)_+},\theta^{-(L+1)}\}.}
 \tag{H1}
$$
Each occupied shell transfers at most $G$ times its weighted energy in one step. The exact worst energy of the finite evolution from its own $E_b$ unit ball is $G^k$ through $k=N$ and zero thereafter. 

Over all $k$ the worst error in (H1) is
$$
 \boxed{\max\{\max(G,\eta^{-1})^{N+1},\theta^{-(L+1)}\}}
 \quad(G\le1),\qquad +\infty\quad(G>1).
 

\tag{H2}
$$
Thus uniform convergence over data and times requires and suffices that $G<1,\eta>1,\theta>1$ as both cutoffs diverge. At a fixed time there is strong convergence for every fixed finite-$E_b$ input even with no extra regularity. For $G<1$ this strong convergence is uniform in time by the geometric bound on later steps. 

With $G=1$ even a single input at shell zero can retain unit error once $k=N+1$.
The grid only defines times below one.

**Proof.** There is neither a return from larger $j$ nor mixing of Haar levels. Hence $PT=PTP$ and induction gives $u^{(k)}=PT^kx$. On a block the energy ratio to its initial stronger weight is bounded by $G^k\eta^{-j}\theta^{-\ell}$. Different source blocks have orthogonal images. 

Omission means $j+k>N$ or $\ell>L$, so the two least expensive lost inputs have indices $((N+1-k)_+,0)$ and $(0,L+1)$.

Alternate $M,M^\top$ on successive edges. A unit maximizing right singular vector goes to $\sqrt K$ times a left one and returns scaled by $K$ after two steps. Start with the appropriate vector for the parity of the chosen shell and a normalized scalar function at the required level. 

This attains each bound without changing the link sequence with time.
Before $N+1$ the first term has consecutive ratio $G\eta$, thereafter $G$. The transverse term has ratio $G$ throughout. This proves (H2). Strong convergence follows from orthogonal expansion and density of finite dyadic steps.

**Calibrations and failures.** In two modes with $br^4,bt^4<1$ and $r\ne t$, Sylvester's test on $I-bM^\top M$ gives
$$
 G\le1\iff s^2\le\frac{(1-br^4)(1-bt^4)}{b t^2(r-t)^2}.
$$
At $(r,t,b)=(1/2,1/4,4)$ equality is $s^2=189/4$. Shears 6 and 7 straddle it. 

For $s=4$,
$$
 M=\frac1{16}\begin{pmatrix}4&4\\0&1\end{pmatrix},\quad
 K=\frac{33+\sqrt{1025}}{512}\in(126983,126984)/10^6 .
 \tag{1}
$$

Indeed the Gram trace is $33/256$ and determinant $1/4096$. For this $M$, $\|M^2\|^2<1/64<K^2$ by the same pivot test. Thus sharpness is a worst-case statement. Forcing the identical non-normal link everywhere can lose equality, first possible in dimension two over two edges. Shear 7 still has both eigenvalues inside the weighted unit disk after multiplication by $\sqrt b$, yet gives $G>1$.

A scalar shift with $b=4,M=1/2$ gives the critical failure, and $M=3/4$ gives divergence. Dropping either extra weight leaves unit initial error on the corresponding first omitted block. Allowing a return $E_{12}$ after $E_{21}$ recovers an erased component in two steps. 

Already on two half cells the multiplier $(1,-1)$ turns the mean-zero input $(1,-1)$ into the constant one.
Thus spatial dependence can destroy the closure used in (H1). Without a link bound a single scalar edge can violate it.

**Three modes.** Use the prior triple $(11,4,1)$ with $s=7/3$, $D=\operatorname{diag}(z^{11},z^4,z)$ and $z=(32/33)^\tau$. Here $\tau$ is the dwell **inside each link**, independent of the number $k$ of shell steps. At $b=1$ the integer dwells with $G>1$ are $2$ and $8$ through $13$. 

At $b=4$ there is exactly one norm-one contact for positive real dwell, in $(31,32)$.
All earlier dwells give gain and all later ones strict contraction. The integer threshold is **32**.

For the proof, use the coefficient transformation in C below. The degree-64 transformed determinant of $I-4M^\top M$ has signs $+$ on $0$-$25$, $-$ on $26$-$55$, $+$ on $56$-$63$, $-$ at $64$. Leading-minor signs at $\tau=0,1,10,31,32$ are respectively `-+-`, `--+`, `++-`, `++-`, `+++`. The three determinant crossings in $(0,1),(1,10),(31,32)$ exhaust the variations. 

Each simple root changes one inertia count.
The negative count must go from three to zero, hence falls at each crossing. At the first two contacts there is still a negative direction. This proves the claim, including the continuous tail.

## Theorem B. A worst-case gap with an unresolved tail

To retain the algebra of 388 III without treating its shear as a two-pass map, set
$$
 A=\begin{pmatrix}0&M\\0&0\end{pmatrix},\qquad U_h=I+ihA 

.
$$
For real $M,h$, $A^2=0$, so $U_h^{-1}=I-ihA$. The Hermitian part of $U_h^{-1}U_h^{-t}$ is $I-h^2AA^\top$. Orthogonal compression to the first block gives $I-h^2MM^\top$. The minus sign uses ordinary transpose inside the product. Here $h$ is a free parameter. This is an exact realization of the quadratic expression alone.

**Uncertainty class.** Take a symmetric block tridiagonal form with head $I-h^2MM^\top+E$, $\|E\|\le e$, $|h|\le H$, and $n$ more blocks of the same size. Each tail diagonal dominates $(5/2)I$ and each neighboring link has operator norm at most one, with transpose in the opposite position. Only the symmetric part of a quadratic remainder matters. 

Define
$$
 a=1-e-H^2K,\quad g_0=0,\quad
 g_{n+1}=\frac1{5/2-g_n},\qquad
 g_n=\frac{2(4^n-1)}{4^{n+1}-1}.
$$

* Every such form has a positive gap at depth $n$ iff $a>g_n$. At equality the worst member has a kernel. Below it a negative direction occurs. Thus the sharp critical $H^2$ for $K>0$ is $(1-e-g_n)/K$ when the numerator is positive. With a nonpositive numerator even zero shear parameter fails strict certification.

* The sharp lower eigenvalue over the class is the bottom eigenvalue of the scalar Jacobi matrix $J_n(a)$ with diagonal $(a,5/2,\ldots,5/2)$ and links $-1$. A trial gap $\lambda$ is strictly exceeded iff elimination from the last block gives positive pivots throughout, with $5/2$ replaced by $5/2-\lambda$ and head by $a-\lambda$.

* Uniform positive coercivity over **all** depths holds iff $a>1/2$. If $a=1/2$ every finite section passes, with no uniform gap. For $a<1/2$ the first failure is the smallest $n\ge0$ with $4^n(2-4a)\ge2-a$.

**Proof.** Replace each block vector by its length. Cauchy-Schwarz bounds the form from below by $J_n(a)$ on those lengths with the same squared norm. 

Equality of the optimal constants follows by taking $|h|=H,E=-eI$, minimal tail diagonals, links $-I$ and a fixed maximizing left singular vector on all sites, weighted by a minimizing scalar eigenvector.

Elimination of one positive scalar pivot subtracts its reciprocal from its neighbor, giving the recurrence and the shifted test. The closed form follows by substitution. Since $1-2g_n=3/(4^{n+1}-1)$, the depth test follows, including the direction of the inequality.

At $a=1/2$ use $(1,1/2,\ldots,2^{-n})$. Its quadratic value is $4^{-n}/2$, while its squared norm is at least one. For $a>1/2$, choose a small $\lambda>0$ with $5/2-\lambda>2$. The reciprocal iterates from zero are bounded above by the smaller root of $u^2-(5/2-\lambda)u+1=0$, continuous at $\lambda=0$ with value $1/2$. 

Choose $\lambda$ so this root is below $a-\lambda$.
The shifted pivots are then positive uniformly in depth.

**Exact enclosure.** Use (1), $e=0$. Each pair in the last two columns denotes an open interval with both endpoints divided by $10^6$. The last column is the smallest eigenvalue of the whole worst matrix at $H=2$, distinct from the Schur margin.

| $n$ | $g_n$ | Head Schur determinant at $H=2$ | Critical $H^2$ | Full gap |
|---|---|---|---|---|
| 2 | $10/21$ | $925/112896$ | $(4125015,4125016)$ | $(12548,12549)$ |
| 3 | $42/85$ | $-1891/1849600$ | $(3983838,3983839)$ | $(-1569,-1568)$ |

For the displayed determinants take $(1-g_n)I-4MM^\top$ at the extremizer. For both interval tests the lower endpoint has all positive leading minors and the upper endpoint has negative determinant. Monotonicity in the squared parameter or spectral shift proves the brackets. 

The uniform squared threshold $1/(2K)$ lies in $(3937515,3937516)/10^6$.
Even the whole box $|h|\le2$, $\|E\|\le1/100$ passes at depth two, since $1-1/100-4K>10/21$. Depth three already fails at $E=0,h=2$.

**Small counterexamples.** A scalar head $1/2$ with one tail $5/2$ and link $-1$ has determinant $1/4$. Lower the tail to $2$ or subtract an unbudgeted $1/10$ from the head and the determinant vanishes. A link $-9/8$ yields $-1/64$. With two tails the same chain passes, but adding a symmetric corner $-1/4$ gives determinant $-17/32$. 

These use the first possible sizes for an edge and for a skipped edge.

Already for $A=2E_{12},h=1$ the Hermitian part has determinant $-3$, whereas using adjoint inside gives a positive Gram matrix of determinant one. 

An oblique projection $\left(\begin{smallmatrix}1&-3\\0&0\end{smallmatrix}\right)$ applied after $\left(\begin{smallmatrix}1/2&1/4\\1/4&1/2\end{smallmatrix}\right)$ gives value $-1/4$ on the first unit vector despite the original lower bound $1/4$.
Both errors require two coordinates. No sign or commutativity assumption on the links was needed.

## Theorem C. When adjacent shear tests miss resonance

### C1. An exact dimension-dependent penalty

Let $m\ge2$, $d=m+1$, $a,h>0$, and index coordinates from $0$ to $m$. Let
$$
 D_{jj}=e^{-(a+jh)\tau},\qquad
 U=\exp(sN),\qquad N_{j,j+1}=\sqrt{(j+1)(m-j)/m}
$$
with all other generator entries zero. The first link coefficient is one. Let $S$ be the largest $|s|$ safe for every $\tau>0$, and $S_{\rm adj}$ the corresponding threshold if only the adjacent two-dimensional principal blocks are tested. 

With $x=a/h$,
$$
 S^2=\frac{16x(x+m)}{m},\qquad
 S_{\rm adj}^2=\min_{0\le j<m}\frac{16m(x+j)(x+j+1)}{(j+1)(m-j)}.
$$
The squared ratio $F=(S/S_{\rm adj})^2$ is the maximum of
$$
 F_j=\frac{(j+1)(m-j)x(x+m)}{m^2(x+j)(x+j+1)} .
$$
The maximizing index starts at zero and switches from $j-1$ to $j$ at
$$
 x_j=\frac{m(j+1)}{m-2j},\qquad 1\le j<m/2.
$$
Both indices tie there. 

With $q=\lfloor m/2\rfloor$,
$$
 \boxed{\inf_{x>0}F=\frac{(q+1)(m-q+1)}{2(2q(m-q)+m)}.}
$$
For odd $m$ the minimum occurs at $x_q$, for even $m$ only in the limit $x\to\infty$. The sharp dimension-free infimum of the **unsquared** ratio is $1/2$. Each finite example satisfies $1/2<S/S_{\rm adj}<1$.

**Proof.** Let $r=e^{-a\tau/m},t=e^{-(a/m+h)\tau}$. On the symmetric $m$th tensor power of the plane, use the normalized sum of binary words with $j$ second letters. Replacing one second letter by the first has coefficient $\sqrt{j(m-j+1)}$ toward level $j-1$. The induced shear from $I+(s/\sqrt m)E_{12}$ is exactly $U$, and the induced damping from $(r,t)$ is $D$. 

Products and inverses lift, so
$$
 \|M\|=\|M_2(r,t,s/\sqrt m)\|^m.
$$
The tensor upper bound is attained by the pure power of a maximizing right singular vector. In the rational basis of **averages** of words the squared metric is $1/\binom mj$ and the induced generator for planar shear $v$ has entries $jv$ toward $j-1$. This avoids rounding any square root in the certificate.

For planar ascending rates $0<\alpha<\beta$, the all-time squared threshold is $16\alpha\beta/(\beta-\alpha)^2$. Indeed divide $(1-r^4)(1-t^4)$ by $t^2(r-t)^2$ using the planar rates. 

The result is that constant times
$$
 e^{(\beta-\alpha)\tau}
 \frac{\mathcal S(2\alpha\tau)\mathcal S(2\beta\tau)}
 {\mathcal S((\beta-\alpha)\tau/2)^2},\qquad
 \mathcal S(y)=\sinh(y)/y.
$$

Here $\mathcal S$ is increasing on positive arguments by its series and log-convex by Cauchy-Schwarz on $\frac12\int_{-1}^1 e^{vy}dv$ (midpoint convexity and continuity). Thus the factor exceeds one and tends to one at zero. 

Applying this result to the lifted plane and each adjacent pair proves the thresholds.
For reversed arithmetic rates the same lift and the one-band result in the supplied Two-Pass Section 3 still give at most one gain band. The ascending threshold formula uses the stated order.

The sign of $F_j-F_{j-1}$ is that of $(m-2j)x-m(j+1)$. The positive switches increase, so no index is skipped. 

On each active piece the derivative has the sign of
$$
 (2j+1-m)x^2+2j(j+1)x+mj(j+1),
$$

which cannot give a strict interior minimum. At a switch the value is $(j+1)(m-j+1)/(2(2j(m-j)+m))$, decreasing with $j$ since $j(m-j)$ increases. At zero the limit is one. At infinity the limit is $\max_j (j+1)(m-j)/m^2$, equal to the displayed formula for even $m$ and strictly larger for odd $m$. 

This proves the infimum, which exceeds $1/4$ and tends to it.
For strict upper bound $F_j<1$, the difference of denominator and numerator has positive quadratic coefficient, positive linear coefficient since $m(2j+1)>(j+1)(m-j)$ for $j>0$, and positive constant for $j>0$. For $j=0$ the quadratic term alone suffices.

**Calibration.** At $a=64,h=17$ the $m=2$ thresholds are $224/17,288/17$, recovering $7/9$. For $m=3$ the squared ratio is $115/243$ and its minimum over $x$ is $3/7$ at $x=6$. The first example already disproves adjacent sufficiency, e.g. take $s=14$. In two dimensions the sole adjacent test is the entire test. 

The weights matter.
Doubling just the second generator link in the first example halves that pair's threshold, to $2\sqrt{81\cdot98}/17<224/17$. Removing strict rate separation by taking $h=0$ leaves scalar damping and infinite threshold. 

Taking $a=0<h$ forces threshold zero from the first row of a contraction.
In descending order the planar threshold is already smaller than the small-time one by the positive linear correction of the gain score in Two-Pass Section 3.

### C2. Four bands in a connected six-mode chain

Take
$$
 (a_1,\ldots,a_6)=(176,64,16,11,4,1),\quad
 z=(511/512)^\tau,\quad D_{ii}=z^{a_i},\quad U=\exp N,
$$
where the only generator entries are the consecutive superdiagonal
$(7/3,7/3,\varepsilon,7/3,7/3)$. For **every** $|\varepsilon|\le1/1024$, the positive real gain set has exactly four open components. Every nonzero connector makes the generator a single chain. 

The full positive integer gain set is
$$
 \boxed{\{2\}\ \cup\ [8,12]_{\mathbb Z}\ \cup\ [18,44]_{\mathbb Z}\ \cup\ [122,207]_{\mathbb Z}.}
$$
Each real boundary is strictly inside the unit gap next to the indicated endpoint. The eight lower ends of those gaps in increasing order are $1,2,7,12,17,44,121,207$.

**Coefficient proof.** For weight $b$ define
$$
 P_b(z)=\det(I-bM^\top M)=\det(UU^\top-b(DUD)(DUD)^\top).
$$
This uses $\det U=1$ and the output Gram matrix. 

The second determinant has entries
$\sum_k U_{ik}U_{jk}(1-bz^{a_i+a_j+2a_k})$. In the squared-minor expansion of the first determinant a minor of $M$ uses two index sets of dampings by Cauchy-Binet, each contributing degree at most $\sum a_i$. Hence $n=4\sum a_i$ suffices. 

For $P_b=\sum_i p_i z^i$ compute
$$
 B_j=[w^j](1+w)^nP_b(w/(1+w))=\sum_{i=0}^j p_i\binom{n-i}{j-i}.
$$
Descartes' rule counts roots on $0<z<1$ with multiplicities by at most the sign variations, ignoring zeros. The following complete run lengths start positive and alternate, followed by the separate terminal zero count.

| Problem | $n$ | Nonzero run lengths | Zeros |
|---|---|---|---|
| Prior triple $b=1$ | 64 | 41, 9, 8, 3, 1 | 3 |
| Weighted triple $b=4$ | 64 | 26, 30, 8, 1 | 0 |
| Six modes $b=1$ | 1088 | 724, 133, 139, 51, 12, 11, 8, 4, 1 | 6 |

For replication the verifier clears the common denominator of $U$, uses Laplace expansion over column subsets and restores the determinant scale. Starting with $p$, for $t=1,\ldots,n$ add position $j-1$ into $j$ for $j=t,t-1,\ldots,1$. A coefficient in position $i$ participates in $n-i$ Pascal steps, giving exactly $B$. 

At $\varepsilon=1/1024$ the original degree-1088 polynomial has 901 nonzero terms.
The calculation also checks evaluation at $z=1/2$ by direct conjugation.

**Why the signs hold on an interval.** Every entry across the split of the two triples in $U$ and $U^{-1}$ is linear in $\varepsilon$ by the unique path in the generator. The diagonal blocks are constant in that parameter, so the same holds in $M$. A nonzero minor has a fixed number of crossings (top rows minus left columns), at most three. 

Its square is a monomial in $u=(1024\varepsilon)^2$ of degree at most three.
Each $B_j$ is therefore cubic or lower. For values $A,B,C,D'$ at $u=0,1,4,9$ put
$$
 p=B-A,\quad q=((C-B)/3-p)/4,\quad
 r=(((D'-C)/5-(C-B)/3)/8-q)/9 .
$$
The coefficient polynomial is $A+(p-q+4r)u+(q-5r)u^2+ru^3$. 

For $0\le j\le1082$ the maximum over $j$ of
$$
 (|p-q+4r|+|q-5r|+|r|)/|A|
$$
occurs at $1059$ and lies strictly between $1/100$ and $1/64$. The final six polynomials vanish identically. These finite integer and rational comparisons prove uniform signs on $0\le u\le1$.

**Why every variation is used.** At the two ends $k,k+1$ of each listed gap the signs of safety alternate, starting with strict safety at $1$. We certify strict contraction at $|\varepsilon|=1/1024$ and gain at $\varepsilon=0$ for the respective samples. Changing the connector sign is orthogonal diagonal conjugation. 

The norm is convex in the connector by affinity, so the outer endpoint controls safety throughout.
The zero connector gives the maximum of the two diagonal block norms, a lower bound throughout. At $1/1024$ the gain samples also have negative determinant. For the prior triple with base $32/33$ the analogous gaps start at $1,2,7,13$. Both adjacent blocks are strictly safe at $2,8$ where the triple gains.

Round each $z^{a_i}$ down to a multiple of $2^{-80}$. Replacing four diagonal factors successively changes the output congruence matrix for $b=1$ by at most $4\|U\|_F^2\,2^{-80}$ in operator norm. Positive leading minors after subtracting this scalar times $I$ prove strict contraction. Negative determinant after adding it proves a negative direction. 

Between each opposite pair a singular value must cross one.
The variation bound now forces exactly one simple determinant root per gap and none elsewhere. Inertia stays fixed in every intervening interval. Continuity from a safe side gives norm one at the boundaries. This argument never assumes a positive determinant alone proves safety.

**Arbitrarily many bands.** For any $r\ge1$ take $r$ triples at rate scales $16^j$, $j=0,\ldots,r-1$, in decreasing order of scale with a common base $32/33$. Connect the generators as above. At connector zero the two bands per triple lie strictly between $1/16^j$ and $14/16^j$ in dwell. Those spans are disjoint. 

All $4r$ determinant roots are simple since the other blocks are strictly safe there.
At $z=1$ each Gram defect entry vanishes. After division by $(1-z)^{3r}$ the determinant is nonzero at one for zero connector, by the triple's three terminal zeros and the simple substitution $z\mapsto z^{16^j}$. At zero the determinant is one. 

The divided polynomial depends continuously on the connector in coefficients.

Choose disjoint small intervals around its interior roots on which the derivative has constant strict sign and the endpoint signs differ. Uniform continuity preserves this and the nonzero minimum of the absolute value off those intervals. 

Thus for all sufficiently small nonzero rational connectors there are exactly $2r$ gain components, preserving strict samples between roots.
The explicit interval above concerns $r=2$ only.

The unequal triple is already a minimal counterexample to removing arithmetic spacing from the symmetric one-band conclusion, by the prior planar one-band theorem. Connectivity alone imposes no one-band bound. We make no minimal-dimension claim for four bands.

## Theorem D. The exact return barrier from two scalar estimates

Fix $C\ge1$, $0\le p<1$ and $\delta\ge0$. For a continuous nonnegative path on a unit window let $x$ be its start, $y$ its end and $Z(t)$ its running maximum. 

Require
$$
 Z(t)\le C(x+\delta+Z(t)^2)\quad(0\le t\le1),\qquad
 y\le px+C(\delta+Z(1)^2).
$$
Only the **endpoints** must stay in the proposed interval under iteration. 

There exists a common finite radius $r>0$ such that every admissible window with $x\le r$ has $y\le r$ iff
$$
 \boxed{\delta\le\delta_*=\frac{(1-p)^2}{4C^2(C+1-p)^2}.}
$$
At equality the unique such radius is $r_*=(1-p)/(2C(C+1-p)^2)$ and the largest peak from that interval is $(C+1-p)r_*$. The same radius works for every smaller nonnegative error.

**Proof.** If $r+\delta\ge1/(4C^2)$, starting at $r$ leaves the peak inequality true for every size, even at a double root. A sufficiently large terminal value can be reached by a linear rise satisfying both bounds. 

Otherwise for all $0\le x\le r$ continuity confines the peak below or at
$$
 R(x)=\frac{1-\sqrt{1-4C^2(x+\delta)}}{2C}.
$$
Indeed $x\le C(x+\delta)\le R(x)$, and between this and the larger root there is a forbidden interval. 

The largest possible end is
$$
 Y(x)=px+C(\delta+R(x)^2)=R(x)-(C-p)x .
$$
It is nonnegative, at most $R(x)$ and nondecreasing by the first expression. Piecewise linear travel from $x$ to $R(x)$ and back to $Y(x)$ attains it. Thus $Y(r)\le r$ is necessary and sufficient.

Write $a=1-p$ and $B=C+a$. Since $r<1/(4C^2)$ and $B\le2C$, we have $Br<1/(2C)$. 

On this branch $R(r)\le Br$ is equivalent to
$$
 \delta\le (a/C)r-B^2r^2.
$$
The right side has its unique maximum $\delta_*$ at $r_*$. There $Br_*=a/(2CB)<1/(2C)$ and $r_*+\delta_*<1/(4C^2)$ by the root identity. This proves both necessity and attainability. For a prescribed radius the strict discriminant condition remains essential, for instance at $C=1,p=\delta=0,r=1/4$.

**Sharp scalar witnesses.** Take $p=1/5$ as in 390 IV and choose $C=1$ for the example. Then $\delta_*=4/81,r_*=10/81$, peak $2/9$. The path $10/81\to2/9\to10/81$ attains both bounds. Increasing the error to $5/81$ permits the end $11/81$ with the same peak. The proof excludes every alternative radius above the critical error.

* Without continuity, a jump from zero to one works at zero error and obeys the algebraic inequalities. With only a final peak test a continuous rise from zero to one does the same. Without the terminal bound one can finish at the critical peak $2/9$. Without the peak bound a sufficiently large excursion makes the terminal test vacuous.

* At $p=1,C=1,\delta=0$ any positive start $x$ can grow to $x+x^2$ by a linear rise. For example $1/8$ reaches $9/64$. Thus the extension to a neutral linear coefficient fails.

* Negative $p$ invalidates the monotonicity argument. At $p=-3,C=1,\delta=4/25$ the extrapolated budget is exactly met. The window $0\to1/5$ is allowed. From $1/5$ the discriminant is negative and any sufficiently large terminal value is possible, for instance 2. Thus no common invariant interval exists.

* Below $C=1$ the terminal cap by the peak can be decisive. For $C=1/2,p=3/4,\delta=3/16$ every start $x\le1/4$ is feasible since $x-x^2\le3/16$. The smaller peak root is at most $1/4$, giving invariance even though $3/16$ exceeds the extrapolated $1/9$. These are single-scalar examples, already the smallest nonempty state space.

## Horizon map · NO_FORCED_LINK

| Exact conclusion here | What is still missing for the manuscript problem |
|---|---|
| H computes all projection errors for a one-way, level-preserving transfer | A norm-compatible identification with the evolving fields, bounds on feedback, commutators and every omitted level, and a justified limit at the physical time |
| B realizes the sign of a compressed shear loss and certifies all allowed tails | An actual numerical bound for the strip remainder and the true compressed operators, with the claimed tail structure and all frequency, parameter and derivative dependencies |
| C classifies specified finite sweeps | A derivation of their rates, dwell, reorientation and coupling from a flow. Essential spectral control can leave finite-dimensional growth, and non-normal gain alone gives no nonlinear instability |
| D optimizes the logical content of two inequalities | Uniform prefix constants, existence on each window, a valid range for the smallness assumptions, and estimates propagating all regularity and constraints |
| Reported modular minors and refinable boxes | Quantitative conditioning for a real inverse and validated inputs with margins. Neither is furnished by a rank count or by the formal availability of refinements |

**NO_FORCED_LINK** to global regularity or singularity formation in unforced three-dimensional flow, stability or return of a particular profile, vacuum spacetime existence, horizon formation, or either cosmic censorship claim. No conclusion here affirms or refutes those claims. The exact links are the displayed identities and implications under the stated finite or scalar hypotheses.

## Reproduction

Run `python3 -I -B verify_ns388_gr390_frontier.py`. The independent calculation is `verify_ns388_gr390_independent.py`. The coefficient signs, rational brackets and failure cases are finite certificates. 

The proofs above handle unbounded dimensions, continuous dwell, arbitrary depths and the limiting statements.
See [the sieve](RECURSIVE_WHY_PEEL_PDE_FRONTIER.md), [independent audit](PDE_FRONTIER_ADVERSARIAL_AUDIT.md) and [receipt](PDE_FRONTIER_RECEIPT.md).

