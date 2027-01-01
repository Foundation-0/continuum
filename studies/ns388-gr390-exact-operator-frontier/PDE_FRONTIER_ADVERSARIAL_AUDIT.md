# Adversarial audit of weighted cascades, tail gaps and return windows

## Scope and method

**NO_FORCED_LINK.** The exact results concern the stipulated operators and scalar inequalities. The manuscript estimates are inputs to a comparison of structures. I checked the transcriptions and their local hypotheses, without certifying the preprints' proofs or inferring a singularity, regularity, or censorship result.

The independent verifier takes mathematical data directly. It imports no project code, reads no report, and uses no producer output as computational input. It tests equalities and strict countercases with integers and rational numbers. The arguments below justify the infinite quantifiers. A finite test grid alone would leave those quantifiers unresolved.

## T1 · Raw text

I checked 38 ranges (848 lines) in the eleven `build/main.tex` files under `refs/openai_dec31_preprints/`. The two source notes give the full relative names. All 15 displayed literal excerpts matched the cited bytes after removal of Markdown delimiters or four-space indentation. 

The table gives one-based inclusive lines and the first 16 hex digits of a SHA-256 fingerprint per row.
Concatenate the listed lines in order with one LF between consecutive lines, including across ranges, and no terminal LF.

| Paper | Lines | Fingerprint | Check most sensitive to transcription |
|---|---|---|---|
| 388 I | 16527-16555, 16562-16600, 16618-16634 | b61a671f541e6ce7 | Negative heat derivative. Weighted essential supremum with polynomial power six or exponential. The factor $(1/5)^j$ applies after removing the simple mode, for small enough contraction parameter. Fixed gain across cut products. |
| 388 II | 810-815, 854-870, 14829-14848 | 9c24ff18236f986e | Upper contact negative, lower positive, half-width attenuation with prefactor two. Total derivative along the guard, physical orientation and leading effective streams only. |
| 388 III | 12472-12486, 12749-12796 | e0ceba64184383d1 | Square-zero isolated increment on strip one. Ordinary transpose before Hermitian part gives the minus sign. Orthogonality in label space and real reference matter. No computable remainder radius follows. |
| 388 IV | 7463-7486, 7505-7518, 16998-17012, 17048-17073 | 991fd1b2ce116384 | The final-only cut has a power error for value and first derivative at zero. A cut every cycle gives a different exponential estimate. The integrated material derivative costs strictly less than a quarter. The weighted scalar term has positive gradient square and negative Laplacian. |
| 388 V | 873-894, 906-923, 931-934, 949-954, 990-991, 1014-1045, 1927-1967 | 7eeef9d668cc5e6a | Compact smooth family, solenoidal velocity, normalized circle measure. The quarter gap loses the squared high-frequency remainder. Norm decay has exponent one eighth. The return projection includes unit modulus and needs compactness at infinity. |
| 390 I | 21033-21074 | 4fff680a09b73d82 | Both future expansions nonpositive on a compact immersed spacelike surface without boundary. Earliest arrival, vacuum Ricci cancellation and same affine normalization. Positive terminal sign comes from decreasing conformal coordinate. |
| 390 II | 1614-1648, 2727-2737, 2788-2802 | 071db4112eabd5aa | Essential norm in the transformed endpoint norms. One-sided domains, hyperbolic extensions and derivative orders matter. Long-block decay quantifies over every surviving invariant measure including projective amplitude. |
| 390 III | 3908-3963 | 446506503baff099 | Spacetime frequency raised to the level minus one half. Damping is imposed. The residual includes a lower Sobolev norm. Uniform cylinder, overlap, coefficient and reduction bounds remain necessary inputs to the stated proposition. |
| 390 IV | 1224-1241, 1253-1264, 1469-1485, 1510-1534 | b032f1a8e602dae2 | Spatial frequency, positive sign for shrinking, negative for expansion. Take the maximum including gauge and constraint at shifted orders. The two-transition count supplies no matrix entries. Level-one stability and higher damping precede the window inequalities. |
| 390 V | 5459-5469, 6299-6330, 6365-6404, 6422 | e7cc405e6d210aee | Negative logarithmic valuation along a free ultrafilter. General loss scales as 207b/100, mixed loss is absolute 3/50. Separate linearized estimates and cap restriction. Prescribed radiation leaves a separate argument for self-generated radiation. |
| 390 VI | 8851-8859, 8875-8907, 8928-8951 | 46edb9cb12e21eed | Negative spatial order with two distinct time weights including first derivatives. The low estimate gains a radius power. Far energy in the acceleration estimate has only a bounded coefficient. Smooth finite slab, simultaneous estimates and vacuum initialization. |
| 388 III supplement | 3093-3146 | 4a944749ae7327e4 | Acceptance and pivot order determine the minor sign. The lower bound on rational rank carries no quantitative real gap. |
| 390 I supplement | 18798-18802, 18945-18957 | 17425a96ef6fbd5b | Undetuned patch at zero detuning, rational evaluations to arbitrary accuracy, spare derivatives, patch advice and a high-norm Lipschitz bound. A single subdivision may be inconclusive. |

I also used 388 III lines 3008-3026 and 3050-3092 (fingerprint `72d5bcb7ca176cf6`) to regenerate the finite gate calculation. 

I extracted the quadratic coefficient by rational series division, subtracted its normal-direction value, formed the ordered columns, then pivoted on successive rectangular Schur complements modulo 10007.

For widths 40, 300 and 324 the accepted ranks were 36, 88 and 90, with residues 4785, 2802 and 5721. The respective upper bounds are the 36 degree-seven monomials and the 91 degree-twelve monomials subject to three or one independent conditions at the pole. 

The products vanish through first order, the direct gates through value only.
A single residue certifies the lower bound, while the dimension argument supplies equality.

Three immediate tests prevent overextension. A swap between two coordinates returns a visible state after two steps, whereas a cut after each step erases it. At harmonic one, taking spatial frequency $-Nn$ makes the lifted symbol vanish. 

Nearby frequencies defeat a uniform gap without claiming a point-supported nonzero square-integrable state.
Finally, extending a measured scalar $1/2$ by a hidden diagonal entry $2$ changes stability. Repeating the latter entry indefinitely even changes the essential radius to two, while a finite-rank map has essential norm zero. These tests concern implications from the retained information.

## T2 and T3 · Independent proofs, sharpness and failures

### H · Spatial resolution and the last shell

Let $P$ retain shells through $N$ and dyadic levels through $L$. A spatially constant link sends each orthogonal Haar subspace to itself and moves shell $j$ to $j+1$. Thus $PT(I-P)=0$ and the iterated truncated evolution with initial projection is exactly the projected evolution. The stronger input weights penalize a unit component by $\eta^j\theta^\ell$. 

With $G=b\|M\|^2$, after $k$ links the maximum squared loss 

is
$$
G^k\max\{\eta^{-\max(0,N+1-k)},\theta^{-(L+1)}\}.
$$

The two extremizers occupy the first lost shell at level zero or the first lost detail at shell zero. Alternating $M,M^t$ along a singular pair attains the product bound. For $G\le1$, each term reaches its supremum at time zero or $N+1$, by geometric progression. For $G>1$ a single aligned initial mode gives unbounded worst loss. 

Fixed-time convergence on each state follows from the vanishing series tail.
At $G=1$ the initial constant mode escapes the cutoff at $N+1$ with undiminished energy. At fixed time zero omitting either extra weight leaves unit worst error as its cutoff grows. These are already scalar obstructions.

The planar link has squared singular values with sum $33/256$ and product $1/4096$. Its top square lies strictly between $126983/10^6$ and $126984/10^6$. With $b=4$ the shear boundary squared is $189/4$. Using the identical orientation twice gives squared norm below $1/64$, strictly below the independently aligned value. Two coordinates are necessary for this separation.

For the standard three-mode example the weighted determinant has degree 64. After mapping the open unit interval to the positive axis its sign runs have lengths $26,30,8,1$ starting positive. Inertia counts at dwells $0,1,10,31,32$ are $3,2,1,1,0$ for the defect. Three simple roots exhaust the variation bound. The first two contacts still leave expanding directions. 

The last contact lies strictly between 31 and 32.
Independently, integer dwells 1 through 5 have two negative squares and 6 through 31 have one. From 33 onward the Frobenius bound
$$
4\big[x^4+(1+s^2)y^4+(1+s^2+s^4/4)z^4\big]<1
$$
decreases, using $0<x<y<z$ and $|x+z-2y|\le z$. It does not certify 32, which needs the matrix test.

**Correction to the earlier continuum comparison.** Section 2 item 2 of `refs/ns388_p345_continuum/CONTINUUM_NS388_CONVERGENCE.md` needs qualification for general maps. With $P=\mathrm{diag}(1,0)$ and $A=((1,0),(1,1))$ in row notation, $PA(I-P)=0$ but $AP\ne PA$. 

In the opposite direction, multiplication by the sign on two half intervals sends the detail $(1,-1)$ to the mean $(1,1)$.
This defeats closure even with pointwise isometries. A proper nonzero projection requires at least two coordinates or cells.

### B · Tail loading and compression

For real symmetric quadratic forms bound each cross term from below by minus twice the product of the two block lengths. 

Simultaneous attainment uses a top left singular direction in the head, the most negative admissible error there, and aligned unit couplings on scalar tail directions.

A square-zero model for the pressure calculation places $M$ in the upper right block of a two-by-two block matrix with all other blocks zero. Replacing ordinary transpose by adjoint reverses the real quadratic correction. A two-coordinate shear with entry two gives head values $-3$ versus $5$.

After shifting every diagonal by $-\lambda$, put $d=5/2-\lambda$. 

The determinant of the scalar tail is
$$
D_n(d)=\sum_{j=0}^{\lfloor n/2\rfloor}(-1)^j\binom{n-j}{j}d^{n-2j}.
$$
Only disjoint adjacent transpositions survive the determinant expansion. Where the tail is positive definite, its first inverse entry is $D_{n-1}/D_n$ by cofactors, zero for an empty tail. This independently yields the Schur subtraction. 

At zero shift it is $2(4^n-1)/(4^{n+1}-1)$, increasing to $1/2$.
At head $1/2$, the vector with entries $2^{-j}$ gives energy $2^{-2n-1}$ while every finite section is positive definite. The limiting bound cannot be made strict. The same vector works for the infinite chain by passage in the square-summable norm.

For the planar head at $h^2=4$ and zero error, direct full-chain inertia and the cofactor calculation agree. The integer entries below are **lower numerators** of open intervals with denominator one million and upper numerator one greater.

| Tail blocks | Head Schur determinant | Critical $h^2$ | Full minimum eigenvalue |
|---|---|---|---|
| 2 | $925/112896$ | 4125015 | 12548 |
| 3 | $-1891/1849600$ | 3983838 | -1569 |
| uniform limit |  | 3937515 |  |

The endpoint $h^2=4,e=1/100$ still passes at length two. The verifier brackets the full gap by shifting the entire extremal matrix. A head-only shift generally computes a different quantity.

For a scalar head $1/2$, one tail $5/2$ and coupling $-1$, lowering the tail to two or subtracting $1/10$ from the head gives a zero determinant. Increasing the link magnitude to $9/8$ gives $-1/64$. With two tails a bypass of $-1/4$ changes the determinant to $-17/32$. One tail is the minimum for a link, and two for a bypass. 

For asymmetric links $-1,-3$ and diagonals $1,5/2$, the vector $(1,1)$ has negative energy.
An uncontrolled head error already fails in dimension one. A singular pivot cannot simply be removed, as shown by the swap matrix. On $I/2+\mathrm{swap}/4$ the oblique projection with first row $(1,-3)$ and second row zero gives $-1/4$ on the first coordinate. A one-dimensional space has no such oblique projection.

### C · Symmetric powers and connected windows

In the symmetric tensor power use the sum of binary words with $i$ second letters as basis vector $i$. Its squared length is $\binom mi$. For the planar shear $\alpha=s/\sqrt m$ absorb $\alpha^i$ into the coordinate, giving an upper Pascal matrix with entries $\binom{m-i}{j-i}$ and metric $\binom mi/\alpha^{2i}$ for nonzero shear. 

This realizes the exact irrational normalizations with rational arithmetic.
Products agree with lifting the planar two-pass matrix. The full tensor norm is attained on a pure power of a maximizing vector. The zero shear is diagonal by inspection.

For increasing arithmetic rates the planar endpoint rates are $a/m,(a+mh)/m$. The all-positive-time planar threshold follows by writing the squared threshold as the small-time limit times an increasing exponential and a hyperbolic quotient normalized to one at zero. Its log derivative apart from the exponential is positive by convexity and strict increase of $u\coth(ut)$ for $u>0$. This gives $S^2=16a(a+mh)/(mh^2)$.

For an independent small-time check put $A=\operatorname{diag}(a+jh)$ and $W=\operatorname{diag}(w_j)$ with $w_j=\binom mj/\alpha^{2j}$. In the positive Pascal basis $U=\exp N$, $N_{j,j+1}=m-j$. Since $AN-NA=-hN$, differentiating $M=U^{-1}DUD$ at zero gives $M'(0)=-U^{-1}AU-A=-2A+hN$. 

Thus the derivative of $W-M^\top WM$ has diagonal $4(a+jh)w_j$ and off-diagonal **$-h(m-j)w_j$**.
Conjugating by $\operatorname{diag}((-1)^j)$ reverses all link signs and preserves inertia. An inertia test alone cannot detect that change of basis.

At $s^2=S^2$ put $t_0=4a/(mh)$, so $\alpha^2=t_0(t_0+4)$. 

The derivative form is exactly
$$
\sum_{j=0}^{m-1}\frac{h(m-j)w_j}{t_0}(t_0 x_j-x_{j+1})^2 .
$$

Indeed $(m-j+1)w_{j-1}=j\alpha^2 w_j$ for $1\le j\le m$. The kernel is spanned by $x_j=t_0^j$. For larger shear magnitude the same vector gives negative value, since in each row the residual divided by $w_j t_0^j$ equals $hj(t_0+4-\alpha^2/t_0)$. 

The verifier differentiates both factors directly, compares every signed entry and tests both sides and exact contact for orders 1 through 12.
Finite-dwell lift tests run through order 8.

For $x=a/h$ the squared ratio to the strictest adjacent bound is the maximum over $0\le j<m$ of
$$
f_j(x)=\frac{x(x+m)(j+1)(m-j)}{m^2(x+j)(x+j+1)}.
$$
The sign of $f_j-f_{j-1}$ is that of $(m-2j)x-m(j+1)$. The positive crossing points are strictly increasing. 

On each winning interval the derivative has the sign of
$$
(2j+1-m)x^2+2j(j+1)x+mj(j+1),
$$

so the minimum is at an endpoint or a limit. The switch value at index $j$ is $(v+m+1)/(4v+2m)$ with $v=j(m-j)$, decreasing in $v$. The left limit at zero is one. At infinity the maximum of $(j+1)(m-j)/m^2$ gives the even-order infimum, or a value strictly above the last switch for odd order. Thus the unsquared infimum over orders is $1/2$, approached but never reached. 

At $m=3$ the minimum square is $3/7$ at $x=6$.
At $x=64/17$ the square is $115/243$ for $m=3$ versus $(7/9)^2$ for $m=2$. The latter compares $224/17$ to $288/17$. The verifier checks ties and both neighboring winners through order 64.

Descending planar rates $(9,1)$ at base $99/100$, dwell four, shear $4/3$ yield gain below the ascending threshold $3/2$. Equal rates annihilate the shear. Four coordinates are the first where the normalized generator has an interior link of different magnitude. 

Flattening that link gives a positive definite tangent at the proposed symmetric-power contact.
Unequal gaps already give two bands in dimension three, whereas the planar single-shear test has at most one. For descending rates $a>b>0$ use $z=e^{-(a-b)\tau}$ and $p=4b/(a-b)$. 

The planar determinant
$$
 (1-z^p)(1-z^{p+4})-s^2z^p(1-z)^2
$$

has at most four positive roots counted with multiplicity by the real-power sign rule. The root at one uses at least two of them. At $s^2=p(p+4)$ it uses three, as the coefficient of $(1-z)^3$ is then $-p(p+4)$. The verifier checks this triple root for $(9,1)$ at $s=3/2$. 

At most two interior roots remain even in the noncritical case, and the determinant starts positive at zero.
In ascending order the threshold is increasing.

**Independent interval certificate.** Use the congruence
$$
 U(I-MM^t)U^t=UU^t-(DUD)(DUD)^t 

.
$$
The determinant is unchanged for the unit upper transports here. In each minor of $M$ the two damping factors each cost at most the sum of the rates by the minor product formula. Hence the squared-minor expansion has degree at most four times that sum. 

The oracle instead forms the polynomial by partial column matchings with permutation parity.
With six rates $(176,64,16,11,4,1)$ it tags each use of the central bridge by a power of $w=1024\varepsilon$. The four resulting powers are exactly $0,2,4,6$. At $w=1$ there are 901 nonzero monomials in the degree-1088 polynomial.

Transform the time variable by Horner expansion of $(1+h)^{1088}P(1/(1+h))$ and read in reverse. 

For each resulting coefficient $a+bx+cx^2+dx^3$, $x=w^2$, the four entries
$$
a,\quad 3a+b,\quad 3a+2b+c,\quad a+b+c+d
$$

have the same sign, including identically zero rows. This is the positive-axis transformation of the entire coupling interval. The ratio $(|b|+|c|+|d|)/|a|$ on nonzero rows is maximal only at index 1059, strictly between $1/100$ and $1/64$. The sign starts positive and changes at 724, 857, 996, 1047, 1059, 1070, 1078, 1082, followed by zeros at 1083 through 1088.

For inertia, round each damping down on the grid $2^{-128}$. Each four-factor product moves by at most $4\cdot2^{-128}$. Cauchy-Schwarz and the row sum give the operator bound $4d\,2^{-128}\max_i\|U_{i,:}\|^2$. Subtract and add that multiple of the identity. Matching nonsingular inertia on the two sides certifies the unrounded decision. 

With base $511/512$ the eight simple contacts lie in $(j,j+1)$ 

for
$$
j=1,2,7,12,17,44,121,207.
$$
Both zero and maximal coupling were checked at both ends of each bracket. The triangular diagonal blocks guarantee gain throughout the parameter interval at the gain samples. The full map is affine in the single bridge, whose sign is reversed by orthogonal block conjugation. 

Convexity therefore preserves strict safety at the safe samples.
The eight crossings exhaust the sign budget, proving **exact integer gain at 2, 8-12, 18-44 and 122-207**, with no unseen contacts. At zero coupling the components separate. No connectivity claim includes zero.

Removing the connector bound altogether spoils safety at dwell one. With $\varepsilon=128$ and $z=511/512$, the crossing entry alone has magnitude $128z^{11}(z^{11}-z^{16})>1$. The fourth coordinate vector witnesses gain. This uses just the two coordinates of the link. The interval $|\varepsilon|\le 1/1024$ is certified without a claim of optimal width.

For any fixed number of triples, first separate the two-window examples by successive factors of 16. The outermost reference endpoints lie strictly between 1 and 14 in dwell units, so scaled windows are disjoint. The determinant of the direct sum has only simple interior roots. 

At the identity endpoint each diagonal block has exactly a triple determinant zero by its transformed signs.

Factoring out the universal endpoint power leaves a polynomial nonzero at both ends. Compactness off the isolated zeros and continuity of the polynomial and its derivative preserve the count under sufficiently small connecting links. The six-mode numerical interval does not propagate automatically to more triples. 

Two identical blocks at coincident rates instead give just two bands and a squared determinant.
Negative determinant is sufficient for gain and cannot be required.

### D · Endpoint barriers

For $C\ge1$, $0\le p<1$ and $\delta\ge0$, put $T=C+1-p$. At start $r>0$ a continuous trajectory to peak $z$ visits every intermediate running maximum. It is feasible for the prefix condition exactly when $C(r+\delta+u^2)-u$ is nonnegative on $[r,z]$. 

The minimum occurs at the projection of $1/(2C)$ onto that interval.
The verifier uses this independent test for piecewise linear paths from the start to the peak and then to the endpoint.

If $r+\delta\ge1/(4C^2)$ there is no forbidden interval and arbitrarily large peaks permit escape. Otherwise $r$ lies below the vertex, and the smaller root $z_-$ bounds the peak. The largest endpoint is $z_--(C-p)r$, realized by such a path. The same bound applies to every smaller start by monotonicity of the root and of the terminal allowance. 

Thus trapping is equivalent to $z_-\le Tr$.
Since $Tr<1/(2C)$ in this case, the test becomes
$$
\delta\le 

(1-p)r/C-T^2r^2.
$$
The right side touches the discriminant boundary only in the exceptional double-root case $C=1,p=0,r=1/4,\delta=0$, where the path to one escapes. Its maximum over positive radii is $(1-p)^2/(4C^2T^2)$ at $r=(1-p)/(2CT^2)$. This is a sharp endpoint criterion. Peak invariance is a stronger requirement.

For $C=1,p=1/5$, use $10/81\to2/9\to10/81$ at $\delta=4/81$ and $10/81\to2/9\to11/81$ at $5/81$. Omitting the endpoint bound allows stopping at the peak. With no continuity, jumping from zero to one passes both scalar inequalities at zero noise. With no prefix control a continuous excursion to one also passes the final tests. 

For $p=1$ any $r>0$ escapes to $r+r^2$ at zero noise and $C=1$.
For $p=-3,C=1,\delta=4/25$ the two consecutive paths $0\to1/5\to2$ show why endpoint monotonicity is needed. For $C=1/2,p=3/4,\delta=3/16$ every start through $1/4$ is admissible and the peak itself cannot pass $1/4$, although the proposed budget would be $1/9$. 

These are one-dimensional failures.
Parameter positivity, integrality conventions and normalizations defining a model do not each imply a separate mathematical necessity claim.

## T4 · Reproducibility and stopping point

The four parts of [the sieve](RECURSIVE_WHY_PEEL_PDE_FRONTIER.md) pass. T1 separates the source operators from the chosen data. T2 distinguishes close but false alternatives. 

After completing the independent implementation I replayed all eight one-change tests on in-memory copies of the other verifier.

Omitting right damping, dropping the weight, cutting early, reversing the tail shift, zeroing the bridge, changing the fastest rate, checking only the final peak and replacing the peak by the start all failed at the listed arithmetic checks. T3 includes equality, the limiting gap, the double root and smallest failing mechanisms. T4 leaves all global PDE and geometric claims outside the certificates.

Two additional mutations reversed the off-diagonal derivative signs in the independent verifier, one in the Pascal basis and one for the flattened generator. Both failed the entrywise derivative comparisons even though the inertia would be unchanged.

The independent enclosure replay used both the stated 80-bit damping grid with the Frobenius allowance and a separate 128-bit grid with a row bound. The two methods agreed at the bracket endpoints. Spatially constant **linear** links in H preserve Haar levels. 

Pointwise absolute value would send a sign detail to the constant one even without spatial variation.
This qualification and the distinction between closure and commutation are present in the final statement.

All three modes `-I -B`, `-I -O -B`, `-I -B -W error` returned success for both scripts, with identical bytes across modes for each script, 0 B stderr and PYCACHE=0. An independent syntax scan found no assertion statements, floating literals or complex literals. The text and executable outputs serve different purposes. The following hashes cover stdout alone.

| Verifier | Bytes | SHA-256 |
|---|---|---|
| Frontier | 224 | `3ebd2319c0354d5ecd2decf59e65d06cd3c2da440cd2f8e6d673065406e92e6d` |
| Independent | 502 | `2abcf185481ffbbf46bd0df4ef38ee5a6363b78d0c99b6f7763b1f05766fa751` |

The source manifest verified all 13 referenced inputs. The deliverable manifest includes this audit and must be checked after the files are frozen. **NO_FORCED_LINK** remains the decision for every unsupported transfer to a physical evolution.
