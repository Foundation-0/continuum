# When can the covering angle be a rational multiple of π?

Let $S$ consist of the minimal vectors of the Leech lattice in its usual normalisation. They have squared length four. The unit shell is $S/2$. Write

$$
c=\cos\theta_{\rm cov}=\min_{\|x\|=1}\max_{u\in S}\langle x,u/2\rangle.
$$

We will compute $4c^2$ twice, first as a rational extremum confined to a short interval and then exactly. Only the second argument needs the global Euclidean covering theorem.

## Establishing the moments

Use Conway and Sloane's integer coordinates $w=\sqrt8\,u$. Coordinates have common parity $m$. The positions congruent to $m+2$ modulo four form a binary Golay word and $\sum w_i\equiv4m\pmod8$. We use the standard even integral Leech lattice with minimum squared length four. The verifier takes the systematic generator from the [adjacent shell construction](../leech-unconditional-pi-defect/verify_leech_unconditional.py). Its 12 independent rows are mutually orthogonal over the binary field, so the code is self-dual. Enumerating all words gives weights $0,8,12,16,24$ with counts $1,759,2576,759,1$.

At squared length 32 the even coordinates allow two entries $\pm4$, or eight entries $\pm2$ on an octad with an even number of minus signs. Indeed a nonempty word has weight at least eight. For odd coordinates one absolute value is three and the rest are one. Start with all ones, replace one entry by $-3$, then flip the signs on a codeword. These three disjoint descriptions give $1104+97152+98304=196560$ vectors. In the last family the codeword and exceptional position are recoverable from the residues and magnitudes.

**Why can we check every direction with so few sums?** Distinct octads have at most four common coordinates by minimum distance. Since $759\binom85=\binom{24}5$, each five-set occurs once. By double counting, any $m\le5$ specified coordinates belong to $b_m=\binom{24-m}{5-m}/\binom{8-m}{5-m}$ octads.

For an even monomial with positive exponents $2a_1,\ldots,2a_m$ on distinct coordinates put $k=\sum a_i\le5$. Its sum over the three families is

$$
4\binom{24-m}{2-m}4^{2k}
+128 b_m 2^{2k}
+4096\left(24-m+\sum_i9^{a_i}\right)
$$

with the first term zero for $m>2$. Dividing by the population gives the sphere average

$$
32^k\frac{\prod_i(2a_i-1)!!}{\prod_{j=0}^{k-1}(24+2j)}.
$$

This formula follows by taking independent standard Gaussian coordinates and separating the radial moment from the uniform direction. The verifier checks each partition of $k$, including the constant.

If the set of odd exponents is nonempty, the coordinate pairs average to zero by independent signs. On an octad with even sign parity the only surviving nonempty odd support is that entire octad. In the last family the sign sum vanishes unless the support belongs to the dual code, again leaving only octads through degree eleven. For a surviving support the third family contributes $4096\sum_i(-3)^{e_i}$ with all 24 exponents $e_i$ included. Here $e_i$ denotes the exponent of coordinate $i$. At degree eight this is $-4096\cdot8$. At degree ten the extra square either falls inside the octad, giving $-4096\cdot32$, or outside, giving zero. The octad family cancels these contributions term by term. This proves the spherical 11-design identity by linearity. The degree-twelve coordinate sum differs from the sphere prediction by $101744640/17$.

## The interval and the missing rationality hypothesis

For any unit direction let $X=\langle x,u/2\rangle^2$. The polynomial

$$
g(X)=X(4X-1)(140X^2-23X+1)
$$

has mean $600/524160>0$ by the first four even moments. Its quadratic factor is strictly positive by the discriminant. Hence some $X>1/4$. Antipodality and compactness give $4c^2>1$ strictly.

In the integer coordinates let $P=\{q: |\langle q,w\rangle|\le1\text{ for every }w\}$. Coordinate pairs span, so $P$ is bounded. Its radial function in direction $x$ is the reciprocal of the largest integer-shell projection. Thus

$$
4c^2=\frac{1}{8\max_{q\in P}\|q\|^2}.
$$

Convexity bounds the squared norm of every convex combination by the largest vertex value. Each vertex solves a nonsingular system of 24 tight integer constraints, and is rational. This supplies the rationality that an interval cannot. The vector $q=(5,1^{23})/24$ has squared norm $1/12$. The maximum dot product of its numerator with the shell is 24 with 552 occurrences. The verifier counts these directly. Thus $1/12\le\max\|q\|^2<1/8$, giving exactly the [previous enclosure](../leech-unconditional-pi-defect/LeechUnconditionalPiDefect/MainTheorem.lean#L460-L475).

## Why the deep hole gives another angle

Take $h=4e_1/\sqrt8$. Its squared norm is two. For a lattice vector $v=w/\sqrt8$ of squared norm $n$ one has $\|v-h\|^2=2+n-w_1$. At $n=4$ the largest $w_1$ is four. At $n=6$ integrality and $w_1^2\le48$ give $w_1\le6$. At $n\ge8$ use $\sqrt{8n}\le n$. The origin attains distance $\sqrt2$, so this is a deep hole by the Conway–Parker–Sloane theorem that every point is within $\sqrt2$ of the lattice.

The unit direction $e_1$ has largest unit-shell projection $4/\sqrt{32}=1/\sqrt2$ with 46 contacts. The corresponding polar vector is $e_1/4$. This gives $4\cos^2\theta=2$ and $\theta=\pi/4$. The other polar witness already gives a larger angle.

## Forcing the sharp endpoint

Take a point $y$ on the sphere $\|y\|^2=8/3$. Suppose $\langle y,u\rangle\le2$ for every $u\in S$. We will show that $y=2v/3$ for a lattice vector of squared norm six. This also rules out strict inequality everywhere.

Let $v$ be a nearest lattice point. The Euclidean covering theorem gives $\|y-v\|^2\le2$. The origin is too far away and $(\sqrt{8/3}+\sqrt2)^2<10$. Evenness and the minimum leave $n=\|v\|^2\in\{4,6,8\}$. Thus $a=\langle y,v\rangle\ge(8/3+n-2)/2$. For $n=4$ this is $7/3>2$, a contradiction.

For $n=6,8$ define $S_v=\{u\in S:\langle u,v\rangle=n/2\}$. Each $u$ here has a partner $v-u\in S_v$ since $\|v-u\|^2=4$. Why should either slice be populated? Integrality and $\|v\pm u\|^2\ge4$ confine $t=\langle u,v\rangle$ to the integers from $-n/2$ to $n/2$. For $b=n/2$ the selector

$$
F_b(t)=\prod_{j=0}^{b-1}\frac{t^2-j^2}{b^2-j^2}
$$

picks out both extreme slices. Antipodality allows us to halve every even sum over them. With a unit vector $e\perp v$ put $z=\langle u,e\rangle$. For $2k+2j\le10$ the shell mean of $t^{2k}z^{2j}$ is

$$
n^k4^{k+j}\frac{(2k-1)!!(2j-1)!!}{\prod_{i=0}^{k+j-1}(24+2i)}.
$$

Expanding $F_b(t)z^{2j}$ gives the following unnormalised sums on the positive slice.

| $n$ | Count | $\sum z^2$ | $\sum z^4$ |
|---|---:|---:|---:|
| 6 | 552 | 60 | 18 |
| 8 | 46 | 4 | Requires degree twelve |

Consequently $a\le4$ by adding the two inequalities for a partner pair. This excludes $n=8$, where $a\ge13/3$.

At $n=6$ write $y=av/6+w$ with $w\perp v$. If $w\ne0$, take $e=w/\|w\|$. The partners give projections $a/2\pm\|w\|z$ of $y$ on the shell. Therefore

$$
(2-a/2)^2\ge\|w\|^2\max_{S_v}z^2
\ge\left(\frac83-\frac{a^2}6\right)\frac{18}{60}.
$$

The second inequality uses $\sum z^4\le(\max z^2)\sum z^2$. Subtract the left side from the right,

$$
\frac3{10}\left(\frac83-\frac{a^2}6\right)-(2-a/2)^2
=\frac{(4-a)(3a-8)}{10}.
$$

This is positive for $10/3\le a<4$, a contradiction. At four, $w=0$. Thus in every surviving case $y=2v/3$.

Conversely for every vector of squared length six, integrality and the minimum give $\langle v,u\rangle\le3$, with equality at all 552 contacts. Such a vector exists, for instance $(5,1^{23})/\sqrt8$. So $\min_y\max_u\langle y,u\rangle=2$ on the chosen sphere. Dividing by $2\sqrt{8/3}$ gives $c=\sqrt{3/8}$ and **$4c^2=3/2$**. The argument determines the directions as well as the value.

## Rational angles and every higher degree

Suppose $\theta=\pi k/n$ in lowest terms and set $\zeta=e^{2\pi i k/n}$. Then

$$
X=4\cos^2\theta=2+2\cos(2\theta)=2+\zeta+\zeta^{-1}.
$$

For $C_0(Y)=2$, $C_1(Y)=Y$ and $C_{j+1}=YC_j-C_{j-1}$ one has $C_n(X-2)=2$. This is a monic integer equation for $n\ge1$. A rational solution must be integral, hence one of $0,1,2,3,4$. All five occur at orders $2,3,4,6,1$ respectively. This proves the implication for **every rational $X$ in $(1,2)$**, with both endpoints sharp. Assuming rationality of $\cos\theta$ itself instead makes $2\cos\theta$ integral by the same root-of-unity argument and leaves only $0,1,4$ after squaring.

For $n>2$ the conjugates of $X$ are indexed by units $j$ modulo $n$ up to sign. Indeed $\zeta$ solves $Z^2-(X-2)Z+1=0$ and is nonreal, while $X$ is real. Hence $[\mathbb Q(X):\mathbb Q]=d=\varphi(n)/2$ by cyclotomic irreducibility. Its monic minimal polynomial $P_n$ is uniquely specified by

$$
\Phi_n(Z)=Z^dP_n(2+Z+Z^{-1}).
$$

For $2\cos(\pi k/n)$ use the order $2n/\gcd(k,2n)$ and translate the polynomial argument by two. Orders one and two give the linear endpoint cases separately.

Here is an exact classification in the interval, including unbounded orders. Reduce $k$ up to sign to $0<k<n/2$. List the coprime numerators $j<n/3$ in decreasing order. Their conjugates start just above one and increase strictly. Retain the first $V_{P_n}(1)-V_{P_n}(3/2)$ entries, where $V$ counts sign changes in the Sturm chain omitting zero entries. This picks precisely the values in $(1,3/2]$ since none equals $3/2$. For $n=1,2$ there are no hits. All hits have degree at least two. In fact $2^dP_n(3/2)$ is an odd integer, giving a norm obstruction at the sharp endpoint for every degree. More generally for a reduced nonintegral rational $p/q$, $q^dP_n(p/q)\equiv p^d\pmod q$.

The verifier constructs the cyclotomic polynomials by exact division and checks the real trace factorisation and Sturm counts through order 48. The general argument has no cutoff. At order ten, $P_{10}=X^2-5X+5$. Its smaller root $(5-\sqrt5)/2$ occurs at $3\pi/10$ and lies strictly inside the interval. This falsifies any argument that uses the interval alone.

## Neighbouring obstructions

* **Thresholds.** At degree twelve the coordinate moment fails. The degree-ten calculation suffices for the norm-six slice. At the other end, using only $60/552$ in the transverse bound gives margin $-14/621$ at $a=10/3$, where the fourth moment gives $2/15$.
* **Dual descriptions.** Reciprocating radial support in the polar is exact. Replacing the full Voronoi cell by its minimal-vector constraints enlarges it. The two displayed radii witness the obstruction.
* **Modes and signs.** The octad character survives the separate sign averages and cancels between families. Deleting an antipodal coordinate pair preserves odd cancellation but spoils the second moment.
* **First exception.** Order ten is the first rational-angle example inside the enclosure. Its conjugate lies outside. The two lie on the same irreducible quadratic.
* **What transfers.** The polar and a network reduction both admit exact elimination. Integrality of a cyclotomic trace has no consequence for a network resistance, and a finite shell calculation gives no count of equilibria of a point-charge system.

### A signed control for the network identity

The [existing network verifier](../thomson-schur-resistance-gram/verify.py#L324-L366) checks two-terminal reduction and Foster's sum on positive networks. For a connected graph ground one vertex and write $G=\sum c_e b_e b_e^T$ with reduced incidences. Then $R_e=b_e^TG^{-1}b_e$ and summing $c_e R_e$ gives $\operatorname{tr}(G^{-1}G)=n-1$. For positive conductances the rank-one term is bounded by $G$, so $0<c_e R_e\le1$ for non-loop edges. Eliminating the interior leaves a symmetric two-terminal matrix with zero row sums. Unit current gives voltage difference $R$, fixing that matrix to $R^{-1}\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$.

Take a triangle with $c_{02}=c_{12}=1$. Changing $c_{01}$ from $1/4$ to $-1/4$ keeps the grounded matrix positive definite. The three terms change from $(1/3,5/6,5/6)$ to $(-1,3/2,3/2)$. Both sums are two. All terminal reductions still agree with the inverse calculation. The missing assumption is positivity of the individual edge contributions.
