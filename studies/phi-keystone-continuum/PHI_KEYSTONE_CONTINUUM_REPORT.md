# Where the golden ratio changes the operator

**CPU-only pilot · N0 · exact arithmetic and bounded experiments**

**Verdict.** Use $\varphi$ for the recurrence $x_{n+2}=x_{n+1}+x_n$, when the criterion is the asymptotic Hurwitz constant, or when the codebook has 12 unit directions in three dimensions. Keep $\pi$ in the circle period and the even-zeta normalization. For an unrestricted eight-bit scalar weight on a known unit interval, uniform binary indexing attains the exact minimax bound. Phinary carries have bounded fractional growth and unbounded propagation. These statements refer to different observables.

## Source reconstruction and design

The following locators are relative to the original source checkouts. All commits are local Git objects. No remote publication is implied.

| Source and revision | What was actually there |
|---|---|
| `continuum` checkout `1f61088aae6cfa7eff5ad767bc5c8119c0cea06d` | The README, `studies/`, `packages/`, `src/`, `thesis/` and `expedition-synthesis/` were inspected first. The checked-out tree lacks the three-system study. `thesis/continuum.md:14–19,68` gives a modular flow hypothesis and the Fourier lattice of discrete scaling. `src/cell-layout.js:29` uses $\pi(3-\sqrt5)$, `src/aesthetic-mixer.js:46,57` converts hue to and from radians. `expedition-synthesis/SYNTHESIS_REPORT.md` section 1 and the first instrument describe observer quotients and residual potentials. The packing and Schur packages concern angle rationality and odd Basel sums. |
| `continuum` local `origin/main` at `0a660aac0707e7ff9b3ae9bef9e82e2b8be41161` | The original study appeared at `4e09797`. In `studies/arithmetic-places-and-pi-unit/README.md:122–150,152–213` the three systems are an **additive unit**, a **greedy radix** and a **fixed denominator**. Fourier duality is a separate construction. `verify_places_pi_unit.py:308–360,361–489,531–614` supplies the polynomial, digit, even-zeta and CF checks. This pilot replays the relevant numeric anchors, not the unrelated polynomial census or elliptic curves. |
| `continuum` feature commit `9c49071a45099b239d50fdbb11b567b3aa2c7449` | Prior work already exists. `packages/phi-keystone/EXPLORATION.md:30–46,93–149,214–223,259–272,374–405` includes the phase and Gaussian conventions, metallic-unit termination, the difference graph, return grids, projective iteration and spherical designs. The present Lean file and verifier were written separately. No priority claim. |
| `definition` checkout `214f420999fe87985c0e99fe037db1b4dcd6a8b6` | The two suggested expedition copies were absent. The sibling checkout has `DEFINITION.md:90,106,230`, `lean/Definition/PiBase.lean:20–50,98–156,178–200` and `PlaceLattices.lean:104–110` in the same Lean directory. These give rational rescaling, additive slack and local valuation. The feature revision `b41ba7281098793608afe41b054926e31f513470`, `explorations/docs/PHI_QUOTIENT_CONVERGENCE.md:15–31,58–84`, distinguishes the prime above five, lost information and a monotone score. |
| `expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` | Lines 111–127 give the quadratic-period and grid argument. Lines 156–167 and 202–215 give magnitude observations and the burst cost. Lines 421–434 specify bronze-dial beats. File SHA-256 `ebb662dca4c881f801ba9cc8b9bc9bc1e848ee2efd9a8b183674cc2961798eb1`. |
| `siliquant` at `a932382d3e77381f543d88db6f80d6d8c3da34d6` | `README.md:3–17` describes block codecs, gauges, bit accounting and wire headers. The test here isolates scalar precision, spherical separation and clock collisions. It makes no prediction about a trained model, vector-codec MSE, silicon area, energy or throughput. |

[DESIGN.md](DESIGN.md) fixes the comparisons after reading those sources and before this computation. Its SHA-256 is `9cbae64f1ce168ac5e2837a13f90d07e42ce5b3da008f4c4c3ff42b9e74edb2c`. The dynamic range column, spherical upper bound and sum census are additional analyses. The controls are mathematical contrasts, not independent random draws. In particular $\sqrt2$ and $1+\sqrt2$ are identical rotations in turns.

### Stage A to Stage B

Fix $\beta>1$. Keep the quantity being measured and the cost model fixed when changing the coordinate.

| Source action | Bare map and test |
|---|---|
| Count in units of $\pi$ | $U_\beta(n)=n\beta$. Addition transports exactly. Include $1$ when taking unital closure $A_\beta=\mathbb Z[\beta]$. Without adjoining $1$ the generated nonunital ring is $\beta A_\beta$. Test the kernel of polynomial evaluation and invertibility of multiplication by $\beta$. |
| Fix the denominator | $D_\beta(x)=x/\beta$, $D_{\beta,w}(x)=x/\beta^w$. Addition on $\beta^{-1}\mathbb Z$ is unchanged. Unital closure gives $\mathbb Z[\beta^{-1}]$ and allowing both directions gives $\mathbb Z[\beta,\beta^{-1}]$. Test the **same** $\zeta(2k)$ at weight $2k$. |
| Write a positional word | Greedily subtract the largest allowed multiples of $\beta^j$ from highest place down through units. For the fractional state $x\in[0,1)$ use $d=\lfloor\beta x\rfloor$, $T_\beta x=\beta x-d$. Digits are $0,\ldots,\lceil\beta\rceil-1$. Also start from the exceptional endpoint 1 to compute $d_\beta(1)$ using fractional places alone. |
| Close a phase or dilate | At a fixed turn use $C_\beta(x)=\exp(2i\beta x)$. For a unitary dilation on $L^2(\mathbb R)$ use $V_\beta f(x)=\sqrt\beta f(\beta x)$. The second formula follows by a change of integration variable. Multiplying a complex amplitude by $\beta$ alone has norm multiplier $\beta$. |
| Change a scale step | Put $s=\log x/\log\beta$. Scaling $x\mapsto\beta x$ gives $s\mapsto s+1$. A one-periodic modulation of $x^\gamma$ therefore has exponents $\gamma+2\pi i n/\log\beta$. The radix sets the step. The character supplies $2\pi$. |

## VERIFIED_ADVANTAGE

### Reversible arithmetic and the exact polynomial that selects gold

Write $A=\mathbb Z[\varphi]$ and $\psi=1-\varphi=-\varphi^{-1}$. If $a+b\sqrt5$ with rational coordinates is integral, its trace $u=2a$ and norm $N$ are integers. Then $5(2b)^2=u^2-4N$ is integral, so the denominator of $2b$ in lowest terms has square dividing 5. Thus $v=2b$ is integral and $u,v$ have equal parity modulo 2 by reducing the identity modulo 4. The element equals $(u-v)/2+v\varphi$. Conversely $\varphi$ is integral. Hence $A=\mathcal O_{\mathbb Q(\sqrt5)}$.

For $x=a+b\varphi$, the norm is $a^2+ab-b^2$. Multiplication by $\varphi$ sends $(a,b)$ to $(b,a+b)$ and division sends it to $(b-a,a)$. Both are integral. The positive units are generated by $\varphi$. Indeed a unit $1<u<\varphi$ would have conjugate $\pm1/u$. Its integral trace would lie in $(2,\sqrt5)$ for positive norm or $(0,1)$ for negative norm. Either is impossible. Divide any positive unit by a power of $\varphi$ to land in $[1,\varphi)$, then restore the sign. General field division still uses the nonzero norm. **Division by zero is undefined.**

| $\beta$ | Relation | $\beta^{-1}$ in its unital ring | Nonprincipal conjugate moduli | $d_\beta(1)$, finite or prefix | Greedy integers stopping by 30 fractional places among 1–10 |
|---|---|---|---|---|---|
| $\varphi$ | $X^2-X-1$ | $\beta-1$ | $1/\beta$ | `11` | all |
| $\pi$ | none | absent | none | `301102111002…` | 1, 2, 3 |
| $e$ | none | absent | none | `212111121200…` | 1, 2 |
| $\sqrt2$ | $X^2-2$ | absent | $\sqrt2$ | `100100000100…` | 1, 2, 4, 5, 8, 9, 10 |
| $1+\sqrt2$ | $X^2-2X-1$ | $\beta-2$ | $1/\beta$ | `21` | all |
| $\rho$ | $X^3-X-1$ | $\beta^2-1$ | $\beta^{-1/2}$ twice | `10001` | all |

The relations are irreducible by the rational-root test. The plastic cubic has one real root by its two negative extremal values, and its root product is 1. $\sqrt2$ has norm $-2$. For $\pi,e$ use their individual [classical transcendence theorems](https://encyclopediaofmath.org/wiki/Lindemann_theorem). Evaluation gives a copy of $\mathbb Z[X]$, where $XP(X)$ has zero constant term and cannot equal 1. Clearing negative powers proves the absence of nontrivial finite Laurent carries. An inverse can be adjoined separately.

The adjacent trade $\beta^2=\beta+1$ and the duplicate trade $2=\beta+\beta^{-2}$ each select gold for $\beta>1$. The latter clears to $(\beta-1)(\beta^2-\beta-1)=0$. Thus $2=10.01_\varphi$, whereas the plastic base gives $100.00001_\rho$. Closure itself is shared with silver and plastic. At the prime above 5 even the golden unit does nothing to the lattice. Multiplication by $2\varphi-1$ has matrix $[[-1,2],[2,1]]$, squares to $5I$ and has index 5. Its image is precisely $a+3b\equiv0\bmod 5$, as one sees by dividing that matrix by 5 to invert it. This is the local scale change in `definition`. Its symbol $\pi$ for a uniformizer has no circular significance.

### One matrix, several different observables

In the reversed basis $(\varphi,1)$ the action is $F=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$. With $F_0=0,F_1=1$ and $F_{n+2}=F_{n+1}+F_n$, induction gives

$$
F^n=\begin{pmatrix} F_{n+1}&F_n\\ F_n&F_{n-1}\end{pmatrix},\quad
\det F^n=(-1)^n,\quad
\operatorname{tr} F^n=L_n=\varphi^n+\psi^n\quad(n\ge1).
$$

Consequently $\varphi^n-L_n=(-1)^{n+1}\varphi^{-n}$, and $\|\varphi^n\|_{\mathbb R/\mathbb Z}=\varphi^{-n}$ for $n\ge2$. At $n=1$ the nearest integer is 2. Silver has the same trace law with its own reciprocal and contracts faster per step. For plastic the conjugate pair gives distance at most $2\rho^{-n/2}$ by the integral trace. This is a Pisot effect. No distribution conjecture for powers of $\pi$ or $e$ enters.

Projectivizing $F$ gives $x\mapsto1+1/x$. More generally $f_m(x)=m+1/x$ fixes $\beta$ and $\beta'=-1/\beta$ for $\beta^2=m\beta+1$. Substitution gives
$$
\frac{f_m(x)-\beta}{f_m(x)-\beta'}=-\beta^{-2}\frac{x-\beta}{x-\beta'} .
$$
This proves convergence from every positive start in the displayed coordinate. The derivative $-1/x^2$ precludes a uniform Euclidean contraction on the entire positive ray.

### Finite normalization and the precise carry bounds

For $m=1,2$ the digit $m$ forces the next digit 0 because the new state is below $1/\beta$. Conversely any finite word satisfying this rule has all fractional suffixes below one. Induct on length. A leading digit below $m$ gives less than $m/\beta$. A leading $m0$ gives less than $m/\beta+1/\beta^2=1$. Padding zeros handles endpoints. This also proves finite uniqueness by comparing the highest differing digit. At gold the closed shift forbids `11`. The endpoint `.11` represents 1. Taking the limit of greedy words as the input tends to 1 from below gives `.101010…`. The half-open greedy map excludes this word and all sequences ending in it, since such a suffix would have value 1. The language statement concerns the closure. See [Number representation and finite automata, section 2.3](https://perso.telecom-paristech.fr/jsaka/PUB/Files/CANT-NRFA.pdf#page=29).

For a nonnegative element of either metallic order, shift it into $[0,1)$ using the unit. Its conjugate follows $w\mapsto-w/\beta-d$. Each branch maps $[-\beta,1]$ into itself and contracts by $1/\beta$. Eventually $-\beta-1/2\le w\le3/2$. In $z=A+B\beta\in[0,1)$, the integer $B=(z-w)/(\beta+1/\beta)$ is therefore 0 or 1. The remaining states are $0$ and $\beta-m$, the latter mapping to zero. This proves finite greedy normalization. For field elements a fixed denominator lattice and bounded conjugates give eventual periodicity. For related results see [Frougny and Solomyak](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/finite-betaexpansions/E300693B74A59CA5E92E1A1A5F87A667).

Plastic also terminates on nonnegative ring elements. Here is a finite certificate. Each complex state eventually has modulus below 8 since $\rho^{-1/2}<7/8$ and the digits are binary. For $z=a+b\rho+c\rho^2\in[0,1)$ the integral traces of $z,\rho z,\rho^2 z$ then have absolute values at most $16,15,14$, respectively. Use $1+16$, $4/3+14$ and $16/9+16(7/8)^2$ as strict upper bounds. Their rows are $(3,0,2),(0,2,3),(2,3,2)$ with determinant $-23$. Inverting over every integer trace triple in the box leaves **124** real-strip candidates. `plastic_trap` checks all reach zero in at most **21** steps, attained at $(2,-8,5)$. The box overcounts possible histories, which is safe for this implication.

Three separate costs answer the carry question.

1. **Memory for verification.** For two padded binary inputs and a proposed sum read most significant digit first, update $E\leftarrow\varphi E+d$, with input sum minus output $d\in\{-1,0,1,2\}$. Start and finish at 0. Reading backward from zero bounds $|E|\le2\varphi$. Reading the conjugate forward bounds $|E'|\le2\varphi^2$. The two-embedding lattice meets this box finitely. Forward reachability and backward trimming give 16 states and 36 difference-labelled edges before any legality test.
2. **Leftward propagation.** Append a low 1 to a legal prefix, total width $n$, allowing a leading guard zero. Each `011 → 100` moves the active 1 two columns left. The unaffected prefix was legal and the trailing columns are now zero. Thus at most $\lfloor n/2\rfloor$ moves occur, achieved at $n=2k$ by `(10)` repeated $k-1$ times followed by `11`, and by left padding for odd lengths. A single low bit can change column $2k$. There is no uniform bound for canonical addition. [Parallel addition with redundant signed digits](https://arxiv.org/abs/1102.5683) has different input and output constraints.
3. **Rightward growth.** Each finite canonical integer-place word has conjugate in $(-1,\varphi)$ by summing negative odd and positive even powers of $\psi$. A sum therefore has conjugate in $(-2,2\varphi)$. If its lowest nonzero exponent is $-k$, factor out $\varphi^{-k}$. The remaining word ends in `01` with implicit padding. Its conjugate exceeds $1-\varphi^{-3}/(1-\varphi^{-2})=1/\varphi$. Odd $k\ge3$ would give a conjugate below $-\varphi^2$, even $k\ge4$ one above $\varphi^3$. Both are impossible. **Two extra places are necessary and sufficient**, attained at $1+1$. Of 3,025 ordered pairs of legal width-eight words, 2,233 need zero, 231 need one and 561 need two. The sum is below $2\varphi^8<\varphi^{10}$, so enumerating columns 9 through $-2$ covers every candidate.

### The Hurwitz maximum and its limits

Use $\|t\|=\min_{p\in\mathbb Z}|t-p|$ and $c(\alpha)=\liminf_{q\to\infty}q\|q\alpha\|$. This is an asymptotic, dimensionless choice of small-divisor criterion. Here is a direct proof of the sharp bound, consistent with the [classical approximation constant](https://mathworld.wolfram.com/BadlyApproximable.html).

For positive irrational $\alpha$, the continued-fraction step is $(p_n,q_n)=a_n(p_{n-1},q_{n-1})+(p_{n-2},q_{n-2})$ from $(p_{-2},q_{-2})=(0,1)$ and $(p_{-1},q_{-1})=(1,0)$. The determinant alternates between $\pm1$. Substituting the complete next quotient $t=[a_{n+1};a_{n+2},\ldots]$ into $(p_n t+p_{n-1})/(q_n t+q_{n-1})$ gives
$$
q_n|q_n\alpha-p_n|=\frac{1}{t+q_{n-1}/q_n}.
$$
Infinitely many digits at least 3 give $c\le1/3$. Otherwise the tail uses 1 and 2. Infinitely many 2s then give $t>2+1/3$ on a subsequence, so $c\le3/7<1/\sqrt5$. With an all-ones tail, $t=\varphi$ eventually and the backwards ratio tends to $1/\varphi$ by the same projective iteration. Thus $c\le1/\sqrt5$ universally.

For gold, $[1;1,\dots]$ gives convergents $F_{n+1}/F_n$ and $F_n\varphi-F_{n+1}=(-1)^{n+1}\varphi^{-n}$. Hence $F_n\varphi^{-n}\to1/\sqrt5$. Conversely for nearest $p$ to $q\varphi$, $\delta=|q\varphi-p|$ satisfies
$$
1\le |p^2-pq-q^2|\le\delta(\sqrt5q+\delta).
$$
Along any subsequence with bounded $q\delta$, $\delta\to0$, giving the lower bound $1/\sqrt5$. Equality follows. Integer translation already precludes uniqueness. The same norm argument and constant-tail convergents give $c(\sqrt2)=c(1+\sqrt2)=1/\sqrt8$. The finite $\pi$ result below uses $355/113$, with error strictly between $1/(294\cdot113^2)$ and $1/(292\cdot113^2)$. No asymptotic type for $\pi$ or $\rho$ is inferred.

For rigid rotations the Fourier divisor is $|e^{2\pi iq\alpha}-1|=2\sin(\pi\|q\alpha\|)$. Its $q$-weighted liminf is $2\pi c(\alpha)$ by the small-angle limit along resonant subsequences. All irrational rotations have uniform limiting occupation, since the time average of any nonconstant Fourier character is a bounded geometric sum divided by the sample size, and trigonometric polynomials approximate continuous functions. The angle in `cell-layout.js` is $2\pi/\varphi^2$, equivalent to **reversing** the $\varphi$ rotation. These results alone imply neither botanical optimality nor a universal oscillator threshold.

### Q2, a literal return grid, and its equilibrium

Let $\beta^2=m\beta+1$ for integral $m\ge1$ and put $U_0=0,U_1=1,U_{j+2}=mU_{j+1}+U_j$. Then $\beta^n=U_n\beta+U_{n-1}$. For reduced $x=p/q\in[0,1)$ the greedy state returns at step $n$ exactly when $q$ divides both coefficients of $\beta^n-1$. See [Schmidt's periodic expansion theorem](https://doi.org/10.1112/blms/12.4.269) and the local EIM-1 derivation cited above.

Necessity follows by unrolling the digit recurrence and cancelling $p$. For sufficiency let $y=T_\beta^n x$. The congruence gives $y-x=a+b\beta$ integral in the order. The conjugate stays in $(-\beta,1)$ since every branch preserves that open interval. Thus $b=(y-y')/(\beta+1/\beta)$ is 0 or 1. If 1, $a=-m-1$ violates the lower conjugate bound, while $a=-m$ gives $y'=x-\beta<1-\beta$. Only a preceding digit $m$ can do that, and it would force $y<1/\beta$, contradicting $y=x+1/\beta$. Hence $b=0$ and $y=x$. A return exists because a unit permutes the finite residue ring. The first return is its multiplicative order there.

Write $V_r=U_{r-1}+U_{r+1}$. The rational fixed set of $T_\beta^n$ is $\{j/g_n:0\le j<g_n\}$ with
$$
g_n=\gcd(U_n,U_{n-1}-1)=
\begin{cases}
V_r & n=2r,\ r\ \mathrm{odd},\\
\gcd(m,2)U_r & n=2r,\ r\ \mathrm{even},\\
2 & n\ \mathrm{odd},\ m\ \mathrm{odd},\ 3\mid n,\\
1 & \mathrm{otherwise}.
\end{cases}
$$
For even $n$ multiply by $\beta^{-r}$, which preserves coefficient gcd by unimodularity. The difference $\beta^r-\beta^{-r}$ is $V_r$ for odd $r$, $(2\beta-m)U_r$ for even $r$. For odd $n$, reducing the norm gives $-1\equiv1\bmod g_n$. Modulo 2 the free-basis relation gives order 3 for odd $m$ and 2 for even $m$. This proves all branches.

The replay checks 48 ages against all 179 reduced fractions with $2\le q\le24$ for each of gold and silver. At age 24 the grid sizes are **144** and **27,720**, respectively. $13/16$ and $137/144$ both have golden period 24. Plastic gives 126 pure returns out of 179, with periods 14 and 28 at $1/4$ and $3/4$. For $4/5$ the first four digits are transient before period 24. A unit by itself cannot determine the period from the denominator.

There is a precise equilibrium consequence. For gold the allowed-word adjacency matrix is $F$. With right eigenvector $r=(\varphi,1)$, form $P_{ij}=F_{ij}r_j/(\varphi r_i)$. The rows are $(\varphi^{-1},\varphi^{-2})$ and $(1,0)$, and stationary probabilities are $(\varphi^2,1)/(\varphi^2+1)$. Along allowed edges $-\log_2 P_{ij}=\log_2\varphi+\log_2 r_i-\log_2 r_j$. Stationarity cancels the last terms. The resulting entropy attains the word-count upper bound below. For the interval dynamics, the density proportional to $1+\beta^{-1}\mathbf1_{[0,1/\beta)}$ is invariant. Sum the $m$ full inverse branches and one partial branch with Jacobian $1/\beta$. Only the branch with digit zero sees the extra density. For the candidate density the constant term becomes $(m+1/\beta)/\beta=1$. This is an equilibrium of a specified transfer operator. No thermodynamic interpretation is needed.

### Packing with a sharp global certificate

Use all cyclic placements of $(0,\pm1,\pm\beta)/\sqrt{1+\beta^2}$. Across the 66 unordered pairs either a sign flip or a change of zero coordinate sets the minimum squared chord,
$$
D(\beta)=\min\left\{\frac4{1+\beta^2},\ 2-\frac{2\beta}{1+\beta^2}\right\}.
$$
The first curve decreases and the second increases for $\beta>1$. Equality is $\beta^2-\beta-1=0$. This selects gold uniquely in the family, with 30 contacts and $D=2-2/\sqrt5$.

In fact no 12 unit vectors in $\mathbb R^3$ beat this separation. For completeness, take $a=1/\sqrt5$, $f(t)=(t+1)(t+a)^2(t-a)$. It is nonpositive for $-1\le t\le a$. For $N$ points sum over ordered pairs with $t=x_i\cdot x_j$. One has
$$
\sum t^2\ge N^2/3,\qquad \sum t^4\ge N^2/5,\qquad
\sum(t^3-3t/5)\ge0,\qquad \sum t\ge0.
$$
For the even inequalities use the squared norm of $\sum x_i^{\otimes k}-N\,\mathbb E[u^{\otimes k}]$ for uniform $u$ on the sphere. The projection of $u$ along each fixed axis is uniform on $[-1,1]$ by the spherical area element. For the cubic subtract from $x_i^{\otimes3}$ the tensor $(x_{i,j}\delta_{kl}+x_{i,k}\delta_{jl}+x_{i,l}\delta_{jk})/5$ in indices $j,k,l$. Contracting two such trace-free tensors gives $t^3-3t/5$. The linear sum is the squared centroid sum.

Expanding gives $f=t^4+(1+a)(t^3-a^2t)+(a-a^2)t^2-a^3$. Hence $\sum f\ge N^2 c$ with $c=1/5+(a-a^2)/3-a^3>0$. If every off-diagonal inner product is at most $a$, then $\sum f\le N f(1)=12Nc$. At $N=12$ equality is forced. Strictly better separation would leave only $-1,-a$ as allowed off-diagonal roots, contradicting $\sum t\ge0$ since $1-11a<0$. This is a classical spherical-code result, given here with its proof. See also [Cohn and Kumar on universal optimality](https://arxiv.org/abs/math/0607446). It bounds separation, without asserting an optimal scalar covering error or optimal learned codebook.

## TRADEOFF/OBSTRUCTION

### The denominator, the unit and the Fourier period

The image of addition under $U_\beta$ or $D_\beta$ is always isomorphic to $\mathbb Z$. Changing both the object and its unit manufactures cancellation. Keep the object fixed. Euler's formula gives
$$
D_{\beta,2k}(\zeta(2k))=c_k(\pi/\beta)^{2k},\qquad
c_k=\frac{|B_{2k}|2^{2k-1}}{(2k)!}.
$$
For $k=1,\ldots,6$ the constants are $1/6,1/90,1/945,1/9450,1/93555,691/638512875$. Deleting the even terms at $k=1$ gives $1/8$ in $\pi^2$ units. The verifier derives the coefficients by Bernoulli recurrence and independently sandwiches the first three series after 400 terms using integral tails. The formula itself is classical. At every nonzero algebraic control including gold the displayed quotient is transcendental, since otherwise a positive integer power of $\pi$ would be algebraic. No classification of $\pi/e$ is required or claimed.

Decimals in this table and the register table truncate the lower endpoints to six places. Fractions and integers are exact. Full outward bounds for these and subsequent decimal tables are integer pairs in $10^{-9}$ units in [receipt.json](receipt.json). The endpoint brackets for the radices use $10^{-90}$ instead.

| $\beta$ | $1/\beta$ | $\zeta(2)/\beta^2$ | Period of $C_\beta$ | Minimum chord squared | Contacts |
|---|---:|---:|---:|---:|---:|
| $\varphi$ | .618033 | .628308 | 1.941611 | **1.105572** | 30 |
| $\pi$ | .318309 | $1/6$ | **1** | .367998 | 6 |
| $e$ | .367879 | .222617 | 1.155727 | .476811 | 6 |
| $\sqrt2$ | .707106 | .822467 | 2.221441 | 1.057190 | 24 |
| Silver | .414213 | .282226 | 1.301290 | .585786 | 6 |
| Plastic | .754877 | .937349 | 2.371518 | 1.038274 | 24 |

A unit-length string with Dirichlet endpoints has angular frequencies $n\pi$ in unit wave-speed coordinates, so a cutoff $\omega$ counts $\lfloor\omega/\pi\rfloor$ positive modes including the endpoint. Relabelling $\omega$ also relabels the spacing. With fixed radian and turn conventions $C_\beta$ descends to $\mathbb R/\mathbb Z$ iff $\beta/\pi$ is integral. Only $\pi$ among these six works. For $\varphi$ **no** nonzero integer harmonic fixes this. The missing conversion is $\pi/\varphi$ in the argument, or a change of the period lattice. On a flat torus chart using two such phases independently, wrap compatibility is required in each coordinate. Likewise a flux $2\pi k$ becomes $k\pi/\beta$ in $2\beta$ units, generally losing integer quantization.

Under kernel $\exp(-2\pi i x\cdot\xi)$ a Gaussian $\exp(-\beta|x|^2)$ transforms to $(\pi/\beta)^{d/2}\exp(-\pi^2|\xi|^2/\beta)$. The unique positive self-dual parameter is $\pi$. Replacing the kernel constant as well rescales the dual coordinate. In the symmetric zeta completion, replacing $\pi^{-s/2}$ by $\beta^{-s/2}$ multiplies the completed function by $(\pi/\beta)^{s/2}$, spoiling the same reflection identity unless $\beta=\pi$. The zero-count leading term $T\log(T/(2\pi e))/(2\pi)$ similarly changes if only the denominator is changed. These are convention-sensitive comparisons with the original spectral objects held fixed.

### Which numbers terminate or repeat?

In a unit base here every finite Laurent sum is an algebraic integer. Its rational values must be integers. The termination arguments above supply the converse for nonnegative integers. The same finite-conjugate argument gives eventual periodicity for any rational state in all three Pisot bases. For example, clear a fixed denominator, then bound every conjugate by its contracting recurrence. The Minkowski embedding of the order is a lattice, so a bounded orbit repeats. Full pure periodicity needs an additional argument such as Q2.

For $\sqrt2$, an eventually periodic rational word must agree with evaluation at $-\sqrt2$, since the recurring tail is a rational function and converges at both embeddings. Every odd-position contribution changes sign and all digits are nonnegative. Thus every odd position must vanish. Even positions are ordinary binary, so finite rational **representations** are precisely nonnegative dyadics. The greedy expansion additionally has to avoid every odd digit. For fractional $x\in[0,1)$ this means $\{2^j x\}<1/\sqrt2$ for every $j\ge0$, by grouping the recurrence in pairs. For example $1/2$ terminates and $3/4$ fails immediately. For the fractional-only expansion of 1 the first digit is 1, ruling out eventual periodicity.

At a transcendental base an eventually periodic fractional word sums to a rational function vanishing at infinity. It cannot be a nonzero rational at that base. Including an integer head forces its nonconstant coefficients to vanish as well. The only nonnegative rational eventual words are single allowed units digits with zero tail. The threshold is 4 at $\pi$ and 3 at $e$. In particular
$$
(2+2)_\pi=10.220122021121110301000010110010\ldots_\pi .
$$
This cannot be normalized to **any** finite or periodic answer. The replay also matches the source prefixes for 5, 7 and 10, the fractional endpoint and all 20 pinned continued-fraction digits. By the [sofic iff Parry criterion](https://orbi.uliege.be/bitstream/2268/289030/1/Bertrand.pdf#page=29), $\pi,e,\sqrt2$ have non-sofic shifts. For $\varphi$, silver and plastic the endpoint expansions terminate, giving shifts of finite type. Non-soficity rules out a finite automaton for the full admissible block language. Testing literal equality of two finite transcendental-base words is easy after padding.

### Eight physical bits, three distinct precision questions

For $x\in[0,1)$ truncation after $n$ places has residual $\beta^{-n}T_\beta^n x<\beta^{-n}$, a sharp supremum from the all-zero prefix. This is a bound on **absolute input-space error**. The forward map expands nearby states on the same branch by $\beta$ and can jump at a cut. It is the inverse branches that contract by $1/\beta$. For a prefix cylinder $T_\beta^n$ has image $[0,r)$, initially $r=1$. The next digit $d$ yields upper endpoint $\min(1,\beta r-d)$ if positive. The verifier counts these intervals, checks their total length and counts the same words by first departure from $d_\beta(1)$.

At eight storage bits charge $b=\lceil\log_2\lceil\beta\rceil\rceil$ bits per digit and take $n=\lfloor8/b\rfloor$. Use the midpoint of each actual cylinder. The worst error is exactly $1/(2\beta^n)$, attained on a full cylinder. The range column measures the largest **truncated** value divided by the smallest positive truncated value $\beta^{-n}$, using the same prefix set. It is not an exponent range. The last column allows arbitrary uniform scalar reconstruction with the same $M$ legal labels.

| Radix | $n$ | $M$ | Largest word | Range in least-place units | Midpoint error | Best with $M$ |
|---|---:|---:|---|---:|---:|---:|
| $\varphi$ | 8 | 55 | `10101010` | 45.978713 | .010643 | $1/110$ |
| $\pi$ | 4 | 129 | `3011` | 97.160422 | .005132 | $1/258$ |
| $e$ | 4 | 60 | `2121` | 53.996693 | .009157 | $1/120$ |
| $\sqrt2$ | 8 | 25 | `10010000` | 15.313708 | $1/32$ | $1/50$ |
| Silver | 4 | 41 | `2020` | 32.970562 | .014718 | $1/82$ |
| Plastic | 8 | 15 | `10000100` | 8.914068 | .052720 | $1/30$ |
| Binary | 8 | 256 | `11111111` | 255 | **$1/512$** | **$1/512$** |

For $M$ real reconstructions and error radius $r$, the $M$ intervals cover at most $2Mr$ of input length. Equal cells attain $r=1/(2M)$. This also follows locally from the `definition` fiber obstruction. Any two signals with one label force error at least half their separation. With arbitrary use of all eight bits any labeling of the 256 midpoints ties binary. No relabeling beats it. An actual interval of length $L$ multiplies every radius by $L$. Without a resolution or distortion constraint, dynamic range alone can be increased arbitrarily by moving a level toward zero.

A genuine Zeckendorf register uses $F_2,\dots,F_{n+1}$ weights. Leading 0 and leading 10 partition the represented integers into consecutive disjoint intervals starting at 0 and $F_{n+1}$ for $n\ge2$. The two base cases give exactly $[0,F_{n+2})\cap\mathbb Z$ by induction. The verifier enumerates all 2,584 length-16 labels, and Lean proves the statements at arbitrary width. At eight bits the integer range is 0–54. With uniform midpoint scaling this achieves $1/110$. Its entropy capacity per raw symbol is $\lim n^{-1}\log_2 F_{n+2}=\log_2\varphi\approx0.69424$. The same binary language with powers of $\varphi$ has different values. For example `100` is 3 under Zeckendorf weights and $\varphi^2$ under positional weights. The projected ring $\mathbb Z[\varphi]\subset\mathbb R$ is dense since it contains arbitrarily small positive $\varphi^{-n}$ and their integer multiples. Calling it a scalar lattice with free precision omits the coefficient or conjugate budget.

### Why Q5 costs twice the symbol rate

In the local drained queue start at zero, admit $a=0,\ldots,B$ with $B\ge2$, set $d=q+a-1$, $q'=\max(0,d)$ and retain $|d|$ with timestamps. A burst is a positive arrival slot. The question is the number of **additional bits per burst** needed to identify a history given that log, with a separate prefix code per log.

For a reset block $1^\ell0$ the burst generating polynomial is $H_\ell(y)=y+\sum_{j=1}^{\ell}y^j$. Either all ones are idle and a final singleton arrives, or a 2 starts a busy suffix of $j$ beats followed by $j-1$ singleton arrivals and final 0. The replay enumerates 29,523 possible arrival strings for $B=2$, $\ell=0,\ldots,8$. A jump to $h\ge2$ after the ones has factor at most $y(1+\sum_{j=1}^\ell y^j)$ since it costs one arrival if feasible. While busy the next magnitude forces the next arrival until reset. A final all-ones tail under drainage is idle.

At $y_0=(3-\sqrt5)/2=\varphi^{-2}$ we have $y_0+y_0/(1-y_0)=1$. Every block factor is at most one, so multiplying them gives a Kraft bound. Code lengths $\lceil-k\log_2 y_0\rceil$ suffice for $k$ bursts. Any smaller slope allows an intermediate $y>y_0$ with some $H_\ell(y)>1$. Repeating this reset yields exponential Kraft excess, defeating even uniform sublinear overhead. The sharp rate is $2\log_2\varphi$. The common root comes from $y^2-3y+1=0$, also the characteristic polynomial of $F^2$. The observation model fixes the cost. Recording the sign as well recovers every arrival and drops the extra cost to zero.

### Rigid phase, a rounded stride and the bronze dial

For $N$ points $j\beta\bmod1$ with $0\le j<N$ the minimum circular gap is $\min_{1\le q<N}\|q\beta\|$. These are lower endpoints in **billionths of a turn**, with upper endpoints one tick larger. The last two columns are the minimum of $q\|q\beta\|$ over $1\le q\le256$ in billionths and its minimizing denominator. Sorting all points and checking wrap gaps independently verifies the first calculation.

| Radix | 8 | 16 | 64 | 128 | 256 | Weighted min | $q$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\varphi$ | **90169943** | **34441853** | 8130618 | 5024998 | 1919378 | **381966011** | 1 |
| $\pi$ | 8851424 | 8851424 | 8851424 | 30144 | 30144 | 3406311 | 113 |
| $e$ | 27972799 | 27972799 | **12991309** | 1990179 | 1990179 | 141302737 | 71 |
| $\sqrt2$ | 71067811 | 29437251 | 12193308 | **5050633** | 2092041 | 343145750 | 2 |
| Silver | 71067811 | 29437251 | 12193308 | **5050633** | 2092041 | 343145750 | 2 |
| Plastic | 25846128 | 25846128 | 11281710 | 3282707 | **3282707** | 77538384 | 3 |

A rounded stride $s=\operatorname{round}(256\beta)\bmod256$ visits exactly $256/\gcd(s,256)$ slots before repeating, by the divisibility condition on $ks$. Independently, project the **unrounded** turns to buffers $\lfloor8\{j\beta\}\rfloor$ for $j=0,\ldots,63$. An EIM-1 beat is a contiguous nonempty block with no repeated buffer. Greedy longest distinct prefixes minimize the count because extending the first block can only shorten or delete later blocks. Dynamic programming verifies the result. The rotation-to-buffer map is a pilot choice.

| Radix | Stride | Distinct slots | Minimum beats |
|---|---:|---:|---:|
| $\varphi$ | 158 | 128 | 10 |
| $\pi$ | 36 | 64 | 9 |
| $e$ | 184 | 32 | 9 |
| $\sqrt2$ | 106 | 128 | 11 |
| Silver | 106 | 128 | 11 |
| Plastic | 83 | 256 | 19 |
| Integer round robin | 1 | 256 | 8 |

The baseline uses a unit step in each respective register. Forcing the stride to an odd integer always restores full coverage, regardless of the original radix, at the cost of phase error. In continuous turns every irrational step avoids exact repeat. Bronze-dial throughput asks a separate scheduling question.

## FALSIFIED_NUMEROLOGY

| Proposed inference | Decisive check | Surviving statement |
|---|---|---|
| A fixed irrational denominator improves an inequality. | Multiplying every dimensional term by $\kappa>0$ preserves the sign of the slack. Scaling one side only changes the problem. | Keep dimension counts fixed. The rational `PiBase.rescale_slope_iff` has the same order argument over the reals. Two downward-rounded right-hand terms losing at most $\delta$ each cost at most $2\delta$. Dividing by scale $N$ makes this at most $2\delta/N$, independently of the radix. |
| The ordinary fractional parts of $\varphi^n$ converge to zero. | At even $n\ge2$ they equal $1-\varphi^{-n}$, approaching one. At odd $n$ they equal $\varphi^{-n}$. | Distance to an integer decays. The sign in the difference from $L_n$ is $(-1)^{n+1}$. |
| Canonical gold is carry-free, or the golden recurrence is the only unit closure. | `011` changes a digit two places away. The cascade is unbounded. Silver and plastic have polynomial inverses too. | The two particular trades, the two-place fractional extension bound and the specified canonical alphabet have precise proofs. |
| A phase measured with $\varphi$ automatically closes a turn. | $e^{2i\varphi}\ne1$. | In a different role gold does occur **inside** a phase trace. For $z=e^{2\pi i/5}$, dividing $1+z+\cdots+z^4=0$ by $z^2$ gives $t^2+t-1=0$ for $t=z+z^{-1}>0$. Thus $2\cos(2\pi/5)=\varphi^{-1}$. The circle period remains $2\pi$. |
| Hurwitz extremality prevents mode locking. | Even the smooth phase difference model $\dot\theta=\omega-K\sin\theta$ locks for $\omega=\varphi$ and $K>\varphi$. The principal root has derivative $-K\cos\theta<0$ and persists for an open interval of detunings. | Small divisors control a specified perturbative regime. [KAM persistence](https://www.scholarpedia.org/article/KAM-theory) needs regularity, nondegeneracy and smallness assumptions. Neither device jitter nor biological selection follows. |
| A coarse record supplies an arrow of time. | Modulo two the invertible map $F$ cycles $(0,1)\to(1,0)\to(1,1)\to(0,1)$. Keeping only the first coordinate even sends the same observation at $(0,0),(0,1)$ to different next observations. | For a finite bijection preserving fibers the induced map is surjective on its finite quotient, hence a permutation. A nondecreasing score is constant on every returning cycle. A strict rise obstructs return. No physical time law is extracted. |
| Every appearance of $F$ identifies the dynamics. | $T_\varphi$ returns $1/2$ after 3 steps, whereas $x\mapsto x+\varphi\bmod1$ never returns. Scaling by $\varphi$ on the real ray never returns a positive point either. | A congruence, an interval map, a rigid rotation, a projective fixed point and a stationary shift require their own state spaces and observables. |

### Audit trail and limits

The expectation reversals above are retained here under Laws 2–5. The strongest repairs were tested before rejecting the broader claims.

* **T1, implementation versus capacity.** Give a decoder real-valued midpoints, exact arithmetic and unrestricted relabeling. Its best possible radius is still limited by the number of labels. Let the carry checker use all difference states and allow extra output places. The alternating input still changes arbitrarily distant digits.
* **T2, change the representation.** Compare the integral pair to an independent rational-radical implementation, greedy truncation to Zeckendorf indexing, ordinary fractions to circle distance, and real turns to rounded strides. Translation of a turn by one gives a built-in identity control.
* **T3, invert or quotient.** The same unit is reversible on the order, contracts one conjugate, preserves a local ideal, and can induce finite cycles. Moving the scale to the dual Fourier variable restores phase closure by changing the units. The stationary stochastic normalization restores a valid equilibrium with an explicitly specified measure.
* **T4, sharp stopping criteria.** The polynomial constant term, the norm inequality with Fibonacci witnesses, the two-place conjugate bound, the 12-point separation polynomial, the length-covering bound, the Kraft converse and the gcd of a stride all give exact obstructions under stated hypotheses. No stopping claim for physical hardware or broad KAM optimization is made.

**Evidence boundary.** [PhiKeystone.lean](PhiKeystone.lean) imports only `Init`. Its 34 named theorems include norm multiplicativity and zero-norm descent, the unit both ways, conservation after any prefix and suffix, the alternating cascade equality, Fibonacci matrix action on arbitrary vectors, Lucas trace, Cassini, convergents and their exact error identity, and the Zeckendorf grammar with range, existence and uniqueness up to padding. `FreeAt` is injectivity of polynomial evaluation modulo trailing zero coefficients. `transcendental_pi` and `not_polynomial_reciprocal` prove the obstruction **given** that property. Neither Lindemann's theorem nor the real embeddings are formalized here. The analytic limits, spectral arguments, matrix-to-equilibrium interpretations, full period theorem, minimax and packing proofs are mathematical prose. [lean_replay.txt](lean_replay.txt) records the kernel check and standard Lean axioms used.

**Computation boundary.** [verify_phi_keystone.py](verify_phi_keystone.py) uses only the Python standard library. Machin and Størmer arctangent bounds, a factorial tail for $e$, integer square roots and monotone cubic bisection produce the intervals. Polynomial reductions resolve exact ties before interval sign tests. Any unresolved nonzero sign fails. Gold also uses direct power descent in $\mathbb Q(\sqrt5)$, and $\pi,e$ have separate interval subtraction checks. All 60 integer words and six endpoint words have 30 fractional digits in the receipt. The raw finite observations are exact for the specified inputs. Prefix length alone proves no eventual property. The plastic termination proof additionally relies on the exhausted trace box. The replay rejects 20 changed witnesses, division by zero and an independently changed on-disk receipt. These are targeted checks, without an exhaustive source mutation or external peer-review claim.

