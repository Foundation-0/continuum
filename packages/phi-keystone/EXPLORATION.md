# What survives the move from π to φ?

## Start with a place-value puzzle

Can two ones in the same column be replaced by a few ones in other columns? In decimal we can wait for ten and write one place to the left. In a base just above 1, there may be only two allowed digits, 0 and 1. The replacement may need places **on both sides of the point**.

With $\varphi=(1+\sqrt5)/2$, one place to the left is worth $\varphi$ and two to the right are worth $\varphi^{-2}$. Together they make exactly 2. Thus $2=10.01_\varphi$. Two adjacent ones can also move left, since $\varphi+1=\varphi^2$. Both trades follow from one short equation.

A trade between distinct finite coefficient sequences (ignoring zero padding) in base $\pi$ would give an integer polynomial vanishing at $\pi$. No such polynomial exists. The digits 0, 1, 2 and 3 themselves still work in base $\pi$. **Four is the first missing nonnegative integer.**

Now keep accounts with two integer columns. The pair $(a,b)$ means $a+b\varphi$. Dividing by $\varphi$ simply changes the entries to $(b-a,a)$. You can undo the step without rounding. Dividing by 2 fails on $(1,0)$. An angle divided by $\pi$ works when the angle already contains that factor, as a half-turn does. There is no promise for an arbitrary angle.

Silver and bronze share the reversible arithmetic, short carries, finite integer expansions and rational period law. Only gold among the metallic means has the specific trade $2=t+t^{-2}$ and a binary greedy alphabet. The same equation selects the shape of a 12-point sphere rule. Silver beats gold on both spacing tests at 12 samples.

Over long legal strings, golden encoding also costs about **44.04% more raw positions** than the same information in unrestricted binary. These results give a way to decide when using $\varphi$ is justified.

### Eight tests at a glance

| Test | Verdict and decisive observation |
|---|---|
| F1 · Division | Unit inversion passes. The prime 2 survives intact. The sharp approximation constant is a limit, with finite counterexamples to a pointwise floor. |
| F2 · Uniqueness | Family claims survive. A fixed carry and a specified 12-point family single out gold. Silver, plastic and the smaller rotation groups defeat broad claims of superiority. |
| F3 · Coding | The count of legal words gives the width penalty exactly. Neither an error-correction guarantee nor a hardware win follows. |
| F4 · Sampling | All 60 antipodal pairs are essential to this equal-weight degree-11 rule. A 12-pair subset still gets degree 5. |
| F5 · Base control | $3/2$ and a Salem unit both fail on 2. Plastic succeeds on 2 and fails the denominator-only period test. Ordinary binary succeeds without unit inversion. |
| F6 · Lost information | Adjacency, prime powers, queue signs, network interiors and rotation order all have explicit collisions. Even the period cannot see reversal of a companion matrix. |
| F7 · Field test | The decagonal Schur row and the V120 covering trace both belong to $\mathbb Q(\varphi)$. The latter fails integrality. V720 needs a larger field. |
| F8 · Evidence | Exact predictions, negative controls, source-level fault tests, four isolated runs and a Lean axiom audit. No physical parameter fitting or historical inference. |

## 1. The operations being compared

**Denominators.** At radius 1, the volume and area are $V_{2k}=\pi^k/k!$ and $A_{2k-1}=2\pi^k/(k-1)!$, so $A/V=2k$. The per-coordinate ball moment in this unit-radius convention is $1/(d+2)$. An angle measured in turns is $\theta/(2\pi)$, and in half-turns it is $\theta/\pi$. The increment $2\pi$ becomes 1 or 2, respectively.

**Positional bases.** We test equality of finite Laurent words with conventional nonnegative digits $0,\ldots,\lceil t\rceil-1$. Changing the alphabet changes the problem.

**Unitary operations.** The Hopf chart $(\sqrt{1-u}\,e^{2\pi i v_1},\sqrt u\,e^{2\pi i v_2})$ has normalized Haar element $du\,dv_1\,dv_2$ and equal-volume cells of mass $1/N$. The Fourier convention $e^{-2\pi i x\cdot\xi}$ fixes the Gaussian $e^{-\pi\|x\|^2}$. The Chern normalization for quantized curvature is $\int\Omega/(2\pi)$.

Replacing the angle constant by $t$ changes the period. Under the fixed Fourier convention the Gaussian $e^{-t\|x\|^2}$ acquires prefactor $(\pi/t)^{d/2}$ and exponent coefficient $\pi^2/t$. Only $t=\pi$ is fixed.

The transfer below uses algebraic traces of unit quaternions, moments and boundary operators. A positive real larger than one is never a unit complex phase. A resistive ladder dissipates power.

**Geometric inputs.** The odd couplings and cleared row come from the decagonal formula. The covering facets and shell parameters come from the packing and covering package.

Here we recompute their arithmetic consequences. [Decagonal formula](../schur-steklov-galois/SchurSteklov/ConcreteRings.lean#L1111-L1120), [scale of the row](../schur-steklov-galois/verify_schur_steklov.py#L245-L287), [packing and covering verifier](../pi-packing-covering-dichotomy/verify_pi_dichotomy.py).

The controls are evaluated on the same predicates wherever defined. A prime splitting law for a quadratic order has no literal analogue as a quadratic splitting law in a transcendental polynomial ring. The common real tests below apply to every base, including $\pi,e$. The comparisons require no algebraic independence assumption on the pair $(\pi,e)$.

## 2. Operation 1 · Reversibility, primes and approximation

Write $t=\mu_m=(m+\sqrt{m^2+4})/2$, $m\in\mathbb Z$, $m\ge1$, $c=1/t=t-m$, $t'=-c$, $\Delta=t+c$. The two real embeddings of $\mathbb Z[t]$ send the generator to $t,t'$. Their product gives

$$
(a+bt)(d+et)=(ad+be)+(ae+bd+mbe)t,\qquad N(a+bt)=a^2+mab-b^2.
$$

Conjugation is multiplicative, so the norm is too. In the field divide by a nonzero element by multiplying by its conjugate and dividing by its norm. Since $N(t)=-1$, multiplication by $t$ sends $(a,b)$ to $(b,a+mb)$ and division to $(b-ma,a)$. This is an invertible **additive lattice map**. It generally moves 1 and does not preserve ring multiplication.

**Fundamental unit.** In $\mathbb Z[\varphi]$ take a unit with positive value $u>1$. Its other embedding is $\pm1/u$. For norm $-1$ the positive integer trace $u-1/u$ is at least 1, so $u\ge\varphi$. For norm $+1$ the trace $u+1/u$ is at least 3, giving $u\ge\varphi^2$. Reducing any positive unit by a power of $\varphi$ into $[1,\varphi)$ leaves 1. All units are $\pm\varphi^n$.

The argument with integral trace also makes $\varphi$ the smallest quadratic Pisot unit. It says nothing about cubic units smaller than $\varphi$.

**Prime obstruction.** Reduction gives $\mathbb F_p[X]/(X^2-X-1)$. For $p\ne5$ choose a primitive fifth root $\zeta$ in an algebraic closure. The two roots are $1+\zeta^j+\zeta^{-j}$ for $j=1,2$, by summing the fifth roots. They are distinct and a sum $z+z^{-1}$ determines the unordered pair $\{z,z^{-1}\}$ by a quadratic. Thus Frobenius fixes a root exactly when $p\equiv\pm1\bmod 5$.

Otherwise the quotient is a field, so $(p)$ is prime, including $p=2$. At 5 the polynomial has a double root and $(2\varphi-1)^2=5$ with norm of the factor $-5$. A second obstruction is $N(a+b\varphi)\equiv(a-2b)^2\bmod5$. The residues $0,1,4$ exclude all of $\pm2,\pm3$.

The verifier counts roots and norm-zero pairs modulo each prime. The counts of pairs are $1,2p-1,p$ for inert, split, ramified respectively. The inert list is $2,3,7,13,17,23$, the split list $11,19,29,31,41$. For the other metallic orders the discriminant changes to $m^2+4$. In particular 2 has a repeated root for $m=2,4$.

At $m=4$ this is an order of index two in the golden ring, so repeated roots there do not imply field ramification. The cubic column records roots of $X^3-X-1$, including the irreducible case modulo 2. These are distinct tests.

**What Hurwitz actually says.** Write $\|x\|_{\mathbb Z}$ for distance to the nearest integer. For every irrational $\alpha$ there are infinitely many $p/q$ with $q^2|\alpha-p/q|<1/\sqrt5$. The maximal value of $\liminf_{q\to\infty}q\|q\alpha\|_{\mathbb Z}$ is $1/\sqrt5$. For example $p/q=2/1$ already gives $2-\varphi<1/\sqrt5$.

For ordinary continued-fraction convergents, the determinant of consecutive columns is $\pm1$. Substituting the complete quotient $\xi=[a_{n+1};a_{n+2},\ldots]$ in $(p_n\xi+p_{n-1})/(q_n\xi+q_{n-1})$ gives

$$
(q_n^2|\alpha-p_n/q_n|)^{-1}
= a_{n+1}+[0;a_{n+2},\ldots]+q_{n-1}/q_n .
$$

Infinitely many digits at least 3 suffice. If eventually digits are at most 2 and infinitely often 2, both tails at late twos are at least $1/3$, giving at least $8/3>\sqrt5$. Otherwise the tail is all ones. The forward complete quotient is then $\varphi$, and the rational backward ratio iterates $x\mapsto1/(1+x)$, alternating strictly about $1/\varphi$ and converging there.

This proves the strict infinitely-often bound. For $\varphi$ itself,

$$
q^2|\varphi-p/q|=\frac{|p^2-pq-q^2|}{|p/q-\varphi'|}.
$$

The numerator is at least one. Any subsequence with bounded left side has $p/q\to\varphi$, so the limiting lower bound is $1/\sqrt5$. The convergents attain the limit. The same norm argument yields $1/\sqrt{m^2+4}$ for each metallic base, with equality in the limit by the power identity below. Translation by an integer preserves the constant.

Eventually-one tails share the golden extremum by unimodular change of variable (denominator scale and derivative cancel). In $(0,1)$ the separate criterion $\sup_{j\ge1}a_j=1$ uniquely selects $1/\varphi$. See [Hurwitz and the equivalence class](https://mathworld.wolfram.com/HurwitzsIrrationalNumberTheorem.html).

## 3. Operation 2 · Finite words, carries and their cost

### Why the greedy algorithm stops

Take $y\ge0$ in $\mathbb Z[t]$, for instance an ordinary integer. Shift to $z_0=t^{-K}y\in[0,1)$, which is still in the ring. Set

$$
d_{j+1}=\lfloor t z_j\rfloor,\quad z_{j+1}=t z_j-d_{j+1},\quad
w_{j+1}=-c w_j-d_{j+1}
$$

where $w_j$ is the conjugate. The digits lie in $0,\ldots,m$. A digit $m$ leaves $z_{j+1}<c$, so the next digit must be zero. Each conjugate branch maps $[-t,1]$ into itself and shrinks distances by $c<1$. Thus eventually $-t-1/2\le w_j\le3/2$. Write $z_j=A+Bt$. Then

$$
-3/2\le z_j-w_j=B\Delta<t+3/2<2\Delta.
$$

Since $\Delta\ge\sqrt5$, the integer $B$ is 0 or 1. The real strip $[0,1)$ now leaves only $0$ or $t-m=c$. The latter goes to zero next. This proves finiteness, including all nonnegative integers.

Any finite tail of a legal word after a radix point has value strictly below 1. Induct on length, padding by zeros. A first digit at most $m-1$ gives less than $m/t$. The alternative starts with $m0$ and gives less than $m/t+1/t^2=1$. Thus the highest differing digit dominates every lower tail, proving uniqueness up to zero padding.

At $m=1$ this is precisely the finite `11`-free Bergman expansion. Infinite alternative tails are excluded. Zeckendorf's theorem instead uses $F_2,F_3,\ldots$ as place weights. The shared adjacency rule never identifies these weights. Without it, $3=F_4=F_3+F_2$.

**Exact carry.** In every metallic order $t^2=mt+1$ and $m+1=t+(m-1)t^{-1}+t^{-2}$. Only $m=1$ gives $2=t+t^{-2}$, since $t+t^{-2}=1+m^2+(1-m)t$. In gold the two trades are `011 → 100` and `2 → 10.01`, both shiftable. A finite-state addition test can read two padded inputs and a candidate output simultaneously from the left.

Update $E\leftarrow tE+d$, where $d$ is the input digit sum minus the output digit. Start and finish at zero. For $|d|\le D$, reading back from the end gives $|E|\le D/(t-1)$, and forward conjugate contraction gives $|E'|\le D/(1-c)$. The lattice has only finitely many points in this rectangle.

For gold the trimmed difference graph has 16 states and 36 edges labeled by differences, before imposing legal-word constraints. The code accepts all 4,950 ordered sums $i+j\le100$ with positive inputs. This is a synchronous equality test. It does not establish that arbitrary local rewrite orders terminate.

See [Dekking on Bergman digits](https://www.fq.math.ca/Papers/58-1/dekking09102019rev.pdf) and [finite alternatives and uniqueness](https://fq.math.ca/Papers/62-2/dekking11102023.pdf).

### Matched base controls

| Base $t$ | Inverse in $\mathbb Z[t]$ | Finite 2 under the stated alphabet | Greedy rational behavior |
|---|---|---|---|
| $\varphi$ | $t-1$ | `10.01` | Pure, Pisano |
| $\mu_2,\mu_3,\mu_4$ | $t-m$ | digit `2` | Pure, companion order |
| $\rho^3=\rho+1$ | $\rho^2-1$ | `100.00001` | Same denominator can give different lengths |
| $3/2$ | No | Impossible | $1/q$ cannot be purely periodic for $q>1$ |
| $2$ | No | `10` | Odd denominator gives pure period, powers of 2 terminate |
| Salem example below | Yes | Impossible | No positive rational pure period |
| $\pi,e$ | No | digit `2` | No nonzero rational fractional expansion is eventually periodic |

* **Transcendental.** For $t=\pi,e$ the evaluation map $\mathbb Q[X]\to\mathbb Q[t]$ is injective. Multiplying a finite Laurent equality by a high power of $t$ shows that an integer is possible only as the digit in column zero. Any eventually periodic fractional word sums to a rational function tending to zero at infinity, so cannot equal a nonzero rational at a transcendental input.

  There is no nontrivial finite carry between integer-coefficient words. A nonzero algebraic $x$ gives transcendental $x/t$, whereas $(rt)/t=r$ for rational $r$.

* **Rational.** $\mathbb Z[3/2]=\mathbb Z[1/2]$ lacks $2/3$. For a binary finite Laurent sum equaling 2, clear denominators with $2^{\max(H,0)}3^{\max(-L,0)}$, where $H,L$ are highest and lowest occupied exponents. If $L<0$, only that lowest term survives modulo 3. If $H>0$, only the highest survives modulo 2. Both are impossible and the units digit alone is inadequate.

  Greedy starts with $3/2$ and remainder $1/2$, whose reduced denominator doubles at each fractional step. A pure period of length $k$ would give an even numerator over the odd denominator $3^k-2^k$, excluding reduced numerator 1.

* **Plastic.** $X^3-X-1$ is irreducible by the rational-root test and has one real root. The nonreal pair has modulus $\rho^{-1/2}$. The norm therefore gives the real sign exactly. Reducing powers gives $2=\rho^2+\rho^{-5}$. All integers 1 through 100 terminate here in the tested greedy scheme. The computation checks this finite range.

* **Salem.** Take $s>1$ solving $s^4-s^3-s^2-s+1=0$. The two possible values of $s+1/s$ are $(1\pm\sqrt{13})/2$. The larger exceeds 2, the smaller lies in $(-2,2)$. The quadratic discriminant $(s+1/s)^2-4$ has a negative conjugate, so is no square in that real quadratic field. Hence the quartic is irreducible, with conjugates $1/s$ and two on the unit circle. It is a unit with $1<s<2$.

  If $2=\sum s^i$, conjugate and add to get $4=\sum(s^i+s^{-i})$. Two different exponents already exceed 4, and one cannot give 2 in both embeddings. A positive rational pure period is also impossible, since $x(s^k-1)=\sum_{j=1}^k d_j s^{k-j}$ would have opposite signs after conjugation.

* **Baseline.** In ordinary binary the division algorithm gives finite integers. The period statement follows by doubling residues modulo the odd part of $q$. Contraction of conjugates helps bound carries, while the small set of possible terminal states in the metallic proof does additional work. We make no blanket assertion about every Pisot or non-Pisot radix.

### Counting positions

There are $F_{L+2}$ legal binary words of length $L$, by splitting on the first digit. Their asymptotic capacity per position is $\log_2\varphi$. A digit has two possible symbols, so “trit” would be misleading. Exact integer-power comparisons give

$$
2^{69424}<\varphi^{100000}<2^{69425},\qquad
\varphi^{144042}<2^{100000}<\varphi^{144043}.
$$

Consequently the rate is between 0.69424 and 0.69425 bits per position and the raw width factor between 1.44042 and 1.44043. The bound counts all legal words. It is not an exact storage formula for every integer with a two-sided point, nor an unavoidable penalty after entropy coding.

Adjacency catches some corruptions. `000` and `010` are both legal and differ in one place, so no general single-error detection follows.

## 4. The return theorem and its boundary

Let $x=p/q\in(0,1)$ be reduced. Here a period counts **digits**, and $P_m(q)$ denotes the first positive return for the greedy base $\mu_m$. Then

$$
P_m(q)=\operatorname{ord}_{(\mathbb Z[t]/q\mathbb Z[t])^\times}(t)
=\min\{n>0:(U_{n-1},U_n)\equiv(1,0)\pmod q\},
$$

where $U_0=0,U_1=1,U_{n+2}=mU_{n+1}+U_n$. In particular $P_\varphi(q)=P_1(q)=\pi_{\rm Fib}(q)$, the Pisano period. This is N0. See [Schmidt](https://doi.org/10.1112/blms/12.4.269), [Qu, Rao and Yang on recurrence periods](https://www.impan.pl/shop/en/publication/transaction/download/product/82162).

**Proof.** Start the greedy recurrence at $z_0=w_0=x$. The conjugate remains in $[-t,1]$. For $j\ge1$ the digit cancels in

$$
-1\le z_j-w_j=t z_{j-1}+c w_{j-1}<t+c=\Delta .
$$

At a modular return $t^j\equiv1\bmod q$, the digit recurrence gives $z_j-x=A+Bt$ with integral $A,B$. Thus $z_j-w_j=B\Delta$, forcing $B=0$ and then $A=0$. Conversely $z_j=x$ gives $p(t^j-1)\equiv0\bmod q$, and $p$ is invertible. A repeated tail determines its state by the convergent digit sum.

Even a later period must satisfy the same congruence after cancelling the starting power of the unit. The least period is therefore pure and exact. Finally $t^n=U_{n-1}+U_nt$ by induction. The multiplication matrix in basis $(1,t)$ is $B_m=\left(\begin{smallmatrix}0&1\\1&m\end{smallmatrix}\right)$, and a power fixing 1 also fixes $t$.

For $m=1$ this gives the Fibonacci matrix up to swapping coordinates.

| $q$ | Golden repetend, with leading zeros | $P_\varphi=\pi_{\rm Fib}$ | Silver | Bronze | $m=4$ | Plastic, numerator 1 |
|---|---|---:|---:|---:|---:|---:|
| 2 | `010` | 3 | 2 | 3 | 2 | 7 |
| 3 | `00101000` | 8 | 8 | 2 | 8 | 13 |
| 4 | `001000` | 6 | 4 | 6 | 2 | 14 |
| 5 | `00010010101001001000` | 20 | 12 | 12 | 20 | 24 |
| 7 | `0000101010100000` | 16 | 6 | 16 | 16 | 48 |
| 11 | `0000100000` | 10 | 24 | 8 | 10 | 120 |

Coprime moduli combine by least common multiple, by the Chinese remainder theorem. Repeating a prime is different, since $P_1(4)=6\ne\operatorname{lcm}(3,3)$. For plastic, $\rho^7=(1,2,2)$ and $\rho^{14}=(9,16,12)$ in the power basis. The order modulo 4 is 14 (check divisors 1, 2, 7). Yet $3/4$ goes after 14 steps to $(3+4\rho-4\rho^2)/4$ and returns at 28.

Its word is `0100001000010000001000010000`. The word at $1/4$ is `00001000000000`. The quadratic strip proof has no automatic cubic extension. Related higher-degree failures are known in [Periodicity of β-expansions for certain Pisot units](https://files.sciengine.com/pdfs/2267-3059/0E7C230C462C4022AC3407D01B38E8E6.pdf).

### Passing to a smaller order can change the period

For odd $h\ge1$ put $t=\varphi^h=F_{h-1}+F_h\varphi$, of norm $-1$ and trace $m=L_h=2F_{h-1}+F_h$. Thus $t=\mu_m$ and $\mathbb Z[t]$ has index $F_h$ inside $\mathbb Z[\varphi]$. Let $z(d)$ be the first positive index with $d\mid F_{z(d)}$. Then

$$
L=\operatorname{lcm}\big(\pi_{\rm Fib}(q),z(q F_h)\big),
\qquad \boxed{P_{L_h}(q)=L/\gcd(L,h)} .
$$

Indeed the modular return for $t^n$ first requires ambient return $\pi_{\rm Fib}(q)\mid hn$. In the smaller order the coefficient of $t$ is $F_{hn}/F_h$, so one further needs $qF_h\mid F_{hn}$. These two tests suffice by subtracting the resulting multiple of $qt$.

Fibonacci zeros modulo $d$ occur exactly at multiples of $z(d)$, since at a zero the matrix power is scalar and invertible, and scalar powers form a subgroup of the integer exponents. This proves the formula. If $\gcd(q,F_h)=1$ ambient return suffices.

The striking small case is $\mu_4=\varphi^3=1+2\varphi$. Modulo 2 the ambient order of this element is 1. In its own basis it is 2, and $1/2$ has the word `20`. For $h=5,m=11,q=5$ the correction is from 4 to 20. The program compares both bases for $h=1,3,5,7,9$ and $2\le q\le64$. This is a derived diagnostic using classical Fibonacci divisibility, without a priority claim.

### Rational return grids

The rational states returning after $n$ steps are the grid $j/g_n$ in $[0,1)$, with $g_n=\gcd(U_{n-1}-1,U_n)$. This is the coefficient content of $t^n-1$. Multiplying by a unit preserves content. For $n=2r$ remove $t^r$, leaving $t^r-t^{-r}$. For odd $r$ this is the trace $U_{r-1}+U_{r+1}$, and for even $r$ it is $(2t-m)U_r$, of content $\gcd(2,m)U_r$.

For odd $n$, $t^n\equiv1\bmod g_n$ and its norm $-1$ force $g_n\mid2$. Modulo 2 the order is 3 for odd $m$ and 2 for even $m$. Hence $g_{24}=F_{12}=144$ at $m=1$. The two examples $13/16,137/144$ both give 24 digits, or 16 letters when grouping `10` and `0`. This grouping changes the unit of length.

## 5. Finite spacing is a different optimization problem

Take the multiset $x_k=\{k\alpha\}$ for $1\le k\le N$. Measure the largest **circular** gap $G$ between distinct points, counting the wrap. Measure star discrepancy against the uniform distribution on $[0,1)$ with the original multiplicities. For sorted $x_{(i)}$,

$$
D_N^*=\sup_{0\le u\le1}\left|\frac{\#\{x_k<u\}}N-u\right|
=\max_i\{i/N-x_{(i)},\ x_{(i)}-(i-1)/N\}.
$$

The supremum occurs at a left or right limit of the empirical steps. The verifier also counts strict and weak inequalities directly. Let $a=\varphi^{-1}, b=\delta_S^{-1}, c_3=\mu_3^{-1}$.

| Rotation | $G$ at 8 | $D^*$ at 8 | $G$ at 12 | $D^*$ at 12 |
|---|---|---|---|---|
| $a$ | $2-3a$ | $a-1/2$ | $2-3a$ | $10a-73/12$ |
| $b$ | $1-2b$ | $21/8-6b$ | $3-7b$ | $b-1/3$ |
| $c_3$ | $4c_3-1$ | $3/4-2c_3$ | $7c_3-2$ | $15/4-12c_3$ |
| $1/2$ | $1/2$ | $1/2$ | $1/2$ | $1/2$ |
| $5/8$ | $1/8$ | $1/8$ | $1/8$ | $1/8$ |

Gold beats silver in both columns at 8. Silver wins both at 12. The rational grid even wins the gap at 8, but thereafter repeats. Among the 18 sizes in the certificate, silver's strict wins over gold are $7,12,29,32$ for $G$ and $3,7,12,24,29,64$ for $D^*$. These are finite comparisons. The Hurwitz extremum implies no ranking of these two statistics at each $N$.

For a geometric explanation of the [three-gap law](https://link.springer.com/article/10.1007/s00013-021-01683-0), translate the sample to indices $0,\ldots,N-1$. Let $u,v$ be indices of the nearest clockwise and counterclockwise neighbors of zero, at distances $A,B$. Assume distinct points and $N\ge3$.

Then $u+v\ge N$, since otherwise the sum index gives a closer neighbor or repeats zero. From index $k$ take the step $+u$ if available, else $-v$ if available, else $u-v$. The first two ranges are disjoint. The three image ranges $[u,N-1],[0,N-1-v],[N-v,u-1]$ partition the indices. The proposed forward lengths are $A,B,A+B$. Their sum is $vA+uB$.

To see directly that no intervening point occurs, in the first range a closer positive step contradicts minimality of $A$, while a closer negative step $-j$ makes index $u+j<N$ closer than $u$. The second range follows by reversing indices and swapping $u,v$. In the third range a positive step $i$ has $i<u$ and length at least $A$.

If its length were less than $A+B$, index $u-i$ would fall closer than $B$ on the other side. The negative case is symmetric. For repeated rational points the distinct support is already the full uniform grid. The verifier checks at most three positive lengths, the sum relation when all three occur, and total arc mass one.

The increments $\lfloor(k+1)\alpha\rfloor-\lfloor k\alpha\rfloor$ form the mechanical word, Sturmian for irrational $\alpha\in(0,1)$. Counts in equal-length blocks differ by at most one by telescoping. Rational words can pass balance too. For the metallic controls the ordinary continued fraction is $[0;\overline m]$. Its denominators obey $q_0=1,q_1=m,q_{i+1}=mq_i+q_{i-1}$.

Greedy Ostrowski digits for weights $q_i$ satisfy $b_0<m,\ b_i\le m$ and $b_i=m\Rightarrow b_{i-1}=0$, since taking $m q_i$ leaves less than $q_{i-1}$. Checked on 0 through 128, including the duplicated initial weight for gold.

**Exact comparisons.** Each output pair in the rotation section denotes $A+B\alpha$, never a rounded approximation. Keys denote inverse bases, including `2` for $1/2$ and `3/2` for $2/3$, with `5/8` used directly. The 11 rows include $\rho^{-1},\pi^{-1},e^{-1}$ and the Salem control. Polynomial bisection brackets the specified roots.

Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ uses alternating bounds after 32 terms. For $e$, the sum through $1/40!$ leaves less than $1/(40\cdot40!)$. Both endpoints certify the same floors, sorted order, maximizing forms and continued-fraction prefixes. A linear inequality true at both ends holds throughout.

No infinite continued-fraction property of $\pi$ or $e$ is inferred from a prefix.

## 6. Operation 3 · Fixed points, networks and information

### One step versus one cell

For $T_m(x)=m+1/x$ the only positive fixed point is $t$. Its derivative there is $-t^{-2}$, so $t^{-2}$ is the local absolute rate. There is no such global Lipschitz bound on $(0,\infty)$. In fact

$$
\frac{T_m(x)-t}{T_m(x)-t'}=-t^{-2}\frac{x-t}{x-t'} .
$$

This exact conjugacy proves convergence for every positive start. The matrix $B_m$ above with coordinates interchanged represents this Möbius transformation. Multiplication by the unit, stepping the ladder and computing the period use the same two-term recurrence in different spaces.

For gold let $r_0=1$, $r_{k+1}=T_1(r_k)$. With $F_0=0,F_1=1$,

$$
\varphi^n=F_{n-1}+F_n\varphi,\quad
N(\varphi^n)=F_{n+1}F_{n-1}-F_n^2=(-1)^n\quad(n\ge1).
$$

The first equality follows by multiplication and the second by the norm. Thus $r_k=F_{k+2}/F_{k+1}$ and

$$
r_n-r_{n-1}=\frac{(-1)^{n+1}}{F_n F_{n+1}}\quad(n\ge1),\qquad
r_k-\varphi=\frac{(-1)^{k+1}}{F_{k+1}\varphi^{k+1}}.
$$

The proposed $(-1)^n$ sign fails at $n=1$, since $2-1=1$. The second identity follows by conjugating the power formula. It gives $|r_k-\varphi|\le\varphi^{-2k}$ with equality **only at $k=1$**. Indeed $F_{k+1}\ge\varphi^{k-1}$ by the first two cases and the common recurrence, strictly at $k=0$ and from $k=2$ onward.

The passive cell is one unit in series with a parallel pair,

$$
C(x)=1+\frac{x}{1+x}=T_1^2(x),\qquad C^k(1)=F_{2k+2}/F_{2k+1}.
$$

Its local rate is $\varphi^{-4}$. The other cell $(2+x)/(3+x)$ tends to $\sqrt3-1$. For terminal resistance $w$, $Y=w^{-1}\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$. A single $w$, two series $w/2$, and two parallel $2w$ have identical $Y$. No boundary reading identifies the interior among these three.

Applying the Cayley map $(I-Y)(I+Y)^{-1}$ at $w=\varphi$ gives eigenvalues $1,(4\varphi-7)/5$. The second has $1-\lambda^2=8(\varphi-1)/5>0$. This is a passive response with no inferred mass gap.

### Coding rates depend on the queue observations

Take a queue with a fixed horizon that ends empty. Initially $q=0$. Arrivals $a\in\{0,\ldots,B\}$, $B\ge2$, give $d=q+a-1$, new backlog $\max(d,0)$, magnitude $|d|$ and dot $[d\ge0]$. A burst is one positive arrival slot. The histories $(0,1)$ and $(2,0)$ both give magnitudes $(1,0)$ and different dots. Both logs together determine $d$ and hence every arrival.

For a fixed magnitude log, weight each history by $y^k$ for $k$ bursts. Starting at reset, a block $1^\ell0$ contributes $y+\sum_{j=1}^\ell y^j$. Either the ones are idle with a final arrival 1, or a 2 starts a positive suffix of $j$ ones, followed by $j-1$ arrivals of 1 and a draining 0.

A jump to $h\ge2$ instead costs an additional burst after any admissible such suffix, or one burst from idle, giving at most $y/(1-y)$. Until reset the next nonnegative $d$ is determined by the magnitude whenever backlog is positive. A trailing run from reset must be idle by drainage. Thus each factor is at most one at

$$
y_0+y_0/(1-y_0)=1,\qquad y_0=(3-\sqrt5)/2=\varphi^{-2}.
$$

Kraft's inequality now allows a prefix code in each fiber with lengths $\lceil-k\log_2 y_0\rceil$. At any larger $y<1$, some finite block has mass above one, and repetitions give exponential excess, defeating even a sublinear surcharge at a smaller rate. Hence the sharp slope in bits per burst is $-\log_2 y_0=2\log_2\varphi=\log_2(\varphi+1)$.

The verifier enumerates 2,507 drained inputs across $(B,H)=(2,8),(3,6)$.

For dot-only observations at cap two the tree count gives $R_2=\log_2\min_{x>1}(x+x^2)/(x-1)$. Differentiating gives numerator $x^2-2x-1$. The minimum at $\delta_S$ is $\delta_S^2$, so $R_2=2\log_2\delta_S$. The observations differ even when the queue is the same. Neither rate is a hardware storage forecast.

### A shared polynomial with a precise scope

Set $t>1$, $y=t^{-2}$, $D=(t-t^{-1})^2-1$, $Q=t^2D=t^4-3t^2+1$. Three independently specified tests meet here. The shape of the family is essential, since the full set of spherical designs is much larger.

**Carry.** The carry residual $t^2(t+t^{-2}-2)=(t-1)(t^2-t-1)$ vanishes exactly at $\varphi$ in this range. Meanwhile $Q=(t^2-t-1)(t^2+t-1)$.

**Queue.** The queue residual is $y+y/(1-y)-1=-yD/(1-y)$. Its numerator after clearing the sign, $y^2-3y+1$, is also the characteristic polynomial of $B_1^2$, the two-step operator of determinant 1 and trace 3.

**Sphere.** Put equal weights on cyclic permutations of $(\pm1,\pm t,0)$ and divide by $\sqrt{1+t^2}$. The axial and mixed fourth-moment errors on $S^2$ are

$$
\frac{1+t^4}{3(1+t^2)^2}-\frac15=\frac{2D}{15(D+5)},\qquad
\frac{t^2}{3(1+t^2)^2}-\frac1{15}=-\frac{D}{15(D+5)}.
$$

Reflections kill every odd exponent, and cyclic symmetry gives the second moments. Hence **within this prescribed family** exactness through degree 5 is equivalent to the carry, for every real $t>1$. On metallic bases $D=m^2-1$. In particular the axial errors at $m=1,2,3,4$ are $0,1/20,16/195,1/10$.

Plastic and $3/2$ give negative residuals, whereas binary, Salem, $\pi$ and $e$ give positive ones. At the golden solution the sixth moment is $2/15\ne1/7$.

This identity survives a change of coordinates as a test of the full moment tensor, although individual components depend on axes. The common polynomial explains the coincidence under these specified choices. It does not turn a sphere rule into a coding theorem.

## 7. Decagonal descent and the two covering tests

**Schur–Steklov.** For $\zeta=e^{2\pi i/5}$, the fifth-root sum gives $u^2+u-1=0$ for $u=\zeta+\zeta^{-1}>0$. Thus $2\cos(2\pi/5)=\varphi-1$ and the positive half-angle gives $2\cos(\pi/5)=\varphi$. It is the real traces that close in $K=\mathbb Q(\varphi)$. The complex roots themselves need a nonreal extension.

Set $C_j=2\cos(j\pi/5)$, generated from $2,\varphi$ by $C_{j+1}=\varphi C_j-C_{j-1}$. For $M=5$, $c_j=4/(2-C_{2j+1})$ gives

$$
c=(6+2\sqrt5,\;6-2\sqrt5,\;1,\;6-2\sqrt5,\;6+2\sqrt5).
$$

The source uses scaled off-diagonal block $B$ formed by cyclic shifts of $c/5$. Eliminating the odd block gives $S=6I-BB^\top/6$ in that normalization. Hence, with cyclic indices,

$$
150 S_{0k}=900[k=0]-\sum_{j=0}^4 c_j c_{j-k},\qquad
150 S_{0*}=(675,-100-20\sqrt5,-100+20\sqrt5,-100+20\sqrt5,-100-20\sqrt5).
$$

The off-diagonal conjugate pair generates $K$ and has norm $16/45$. The least common **integer** clearing the row into $\mathbb Z[\varphi]$ is 30, from $9/2$ and $(-8-4\varphi)/15,(-12+4\varphi)/15$. Thus lifting to $K$ closes the entries, with denominators still required. The real Fourier sums $S_{00}+C_{2j}S_{01}+C_{4j}S_{02}$ give $11/6,9/2,35/6,35/6,9/2$.

Rational eigenvalues alone would hide the obstruction.

**V120.** The packing angle is $\pi/10$ from the nearest-neighbor cosine $\varphi/2$ and angle bisection. For the covering input $4\cos^2\theta=(2+3\varphi)/2$,

$$
y=2\cos(2\theta)=(3\sqrt5-1)/4=(3\varphi-2)/2
\in K,\qquad 4y^2+2y-11=0 .
$$

The numerator $3\varphi-2$ has odd $\varphi$ coefficient, so the inert 2 does not cancel. Its norm is $-11$, giving $N(y)=-11/4$. An algebraic integer has integral norm here. This proves nonintegrality independently of the nonmonic equation alone. If $\theta/\pi$ were rational, $y$ would be the sum of a root of unity and its inverse, an algebraic integer.

Thus the angle ratio is irrational. The trace is in $K$ and the angle argument concerns rationality of $\theta/\pi$. They answer different questions.

**V720.** In the source normalization $w=\|y_{\rm polar}\|^2/4=(7-\varphi)+(-2-\varphi)\sqrt2$. The coefficient of $\sqrt2$ is nonzero. Squaring $a+b\sqrt5$ with rational $a,b$ shows $\sqrt2\notin K$. The four independent sign choices on $\sqrt2,\sqrt5$ give four different conjugates, and the verifier evaluates $w^4-26w^3+221w^2-626w+151=0$. This is a genuine field obstruction.

**Matched fields.** Silver supplies $\sqrt2$ and bronze $\sqrt{13}$, neither supplying $\sqrt5$ by itself. The cubic plastic field cannot contain a quadratic subfield by the tower law. Binary and $3/2$ only supply rationals. For each transcendental $t$, an algebraic value of a rational function of $t$ with rational coefficients must be a constant in $\mathbb Q$.

In contrast $\mu_4$ supplies the whole golden field. This last control rules out uniqueness of a named generator for decagonal descent.

## 8. Finite unitary rules and their limits

### Separate the two spheres

The 12 signed cyclic triples live in $\mathbb Z[\varphi]^3$. Their common squared radius is $1+\varphi^2=2+\varphi$. Unit normalization may require a square root outside the field. The verifier cancels odd powers by independent sign symmetry and divides even moments by powers of the **squared** radius, so arithmetic stays in $K$.

In dimension $d$, the probability integral on the unit sphere of a monomial with any odd exponent vanishes, and otherwise

$$
\int_{S^{d-1}}\prod_i x_i^{2a_i}\,d\sigma
=\frac{\prod_i(2a_i-1)!!}{d(d+2)\cdots(d+2\sum_i a_i-2)}.
$$

Empty products are 1. This follows by integrating a rotationally invariant standard Gaussian in Cartesian coordinates and then radially. The even univariate moments obey the odd-factor recurrence by integration by parts, and the radial recurrence supplies the denominator. Checking monomials suffices by linearity.

See also [the classical spherical design formulation](https://www.sciencedirect.com/science/article/pii/S0378375800002974).

| Configuration | Sphere | Points | Exact degree | Monomials through that degree | First failure, axial sample vs sphere |
|---|---|---:|---:|---:|---|
| Octahedron | $S^2$ | 6 | 3 | 20 | $1/3$ vs $1/5$ |
| Cube | $S^2$ | 8 | 3 | 20 | $1/9$ vs $1/5$ |
| Icosahedron | $S^2$ | 12 | 5 | 56 | $2/15$ vs $1/7$ |
| $2T$ | $S^3$ | 24 | 5 | 126 | $3/32$ vs $5/64$ |
| $2O$ | $S^3$ | 48 | 7 | 330 | $15/256$ vs $7/128$ |
| $2I$ | $S^3$ | 120 | 11 | 1,365 | $133/4096$ vs $33/1024$ |

The 12-point result is sharp even among other point sets of that size. A degree-6 rule would have to evaluate every degree-at-most-3 polynomial on $S^2$ injectively, by applying it to the square. This space has dimension $\binom63-\binom43=16$. Conversely a degree-5 equal-weight rule needs at least 12 points. Take a node as pole and integrate $(1+z)(5z^2-1)^2\ge0$.

Its sphere average is $8/3$ and the pole contributes $32/N$.

**Construction and gap.** The 24 Hurwitz units are the eight axes and sixteen signed halves. Add the 96 signed even permutations of $(0,1,\varphi^{-1},\varphi)/2$ to get $2I$ in $\tfrac12\mathbb Z[\varphi]^4$. This choice of orientation matches $(1,\varphi,0)$ cyclically. Alternatively add the 24 signed placements of $(1,1,0,0)/\sqrt2$ to the Hurwitz units to get $2O$.

The verifier generates each full set from two elements by quaternion multiplication, checks unit norms and checks the $2I$ generators preserve the 12 triples by $v\mapsto qv\bar q$. The two signs have the same action. This gives the 60 rotations of the icosahedron.

The trace test uses $h(q)=3-|\operatorname{tr}q|^2=3-4q_0^2$. On $2I$ it has two negative values, no zero and 118 positive values. The largest noncentral $|2q_0|$ is $\varphi$, so the minimum positive margin is $3-\varphi^2=2-\varphi=\varphi^{-2}$, attained 24 times. This equals the absolute local derivative of $T_1$ and the queue threshold. It misses the spin sign.

$2O$ and $2T$ actually have **larger** positive margins, 1 and 2. The projective $2O$ action permutes the four unoriented cube diagonals as $S_4$. Its spinor quadratic $S^2+4S+2$ has roots $-2\pm\sqrt2$ with ratio $\delta_S^{-2}$. The trace comparison requires no new torsion classification.

For $U(x,y,z)=(y,z,x), L=\operatorname{diag}(3,6,3)/5$ and $M(A)=G-A^\top GA$, the diagonals of $25M(UL),25M(LU)$ are $(16,-11,16),(16,16,-11)$ at $G=I$. The matrices differ while their spectra and inertia coincide. Orthogonal conjugacy proves this blindness for any orthogonal $U$. At $G=\operatorname{diag}(3,1,1)$ the diagonals are $(66,-83,16),(66,-2,-11)$, now with distinct inertia.

### Why subsampling fails, and how far

If a proper nonempty equal-weight subset of $2I$ retained degree 11, subtracting its unnormalized moments from the full sums would make its complement a degree-11 design too. Each needs at least $\binom94-\binom74=91$ points, from injectivity on polynomials of degree at most 5 on $S^3$ by squaring.

Here and above the dimension subtracts the multiples of $\|x\|^2-1$, obtained by dividing out the last coordinate squared and evaluating on both hemispheres. Two such subsets cannot fit in 120. Thus all 60 antipodal pairs are essential for this equal-weight degree-11 rule. This proof makes no claim about arbitrary reweighting.

Deleting the two real poles gives mean $q_0^2=14/59\ne1/4$. Yet the $2T$ subset retains degree 5. Consequently the claim that *every* subsample destroys second moments is false. In ambient dimension $D$, $P$ antipodal pairs need $P\ge D$ for an isotropic second moment by rank and $P\ge D(D+1)/2$ for degree 4 by injectivity on quadratic forms. At $(64,60)$ even the first fails.

### Limits of the packing, encoding and rotation comparisons

In the specified lattice packing, the two branches after removing $\pi/6$ are $1+6\gamma^3$ and $(\sqrt2-1)^3(6+\gamma^{-3})$ on either side of $\gamma=\sqrt2-1$. One increases, the other decreases. They meet at $30\sqrt2-41$. Thus silver's reciprocal beats gold's for this structure. The same field occurs in the 4.8.8 geometry.

The 120-direction code wastes $8/128=1/16$ addresses in a seven-bit table. Reported encoding costs reached 150–304 multiply-adds per weight. Irrational coefficients obstructed the tested method that requires exact integer arithmetic without a lookup table.

In the earlier benchmark, the improvement over the $D_4$ baseline at 1.75 bits per weight was 6.95%, short of 15%. At 2 bits per weight the control won on the same benchmark. Angular exactness leaves the radial error unpaid.

For the reported quasi-Monte Carlo comparison at $(64,60)$, the winning rule used the root of $x^{65}=x+1$, which differs from the cubic $\rho$. This checks one dimension and sample size. The hardware and encoding benchmarks are inherited evidence. Rotation discrepancy supplies no evidence about a connectome, biology or historical intent.

## 9. What the comparisons establish

### Four layers

**Why does a carry appear?** A place-value trade is a Laurent polynomial identity. Transcendence removes all nontrivial trades. A unit makes the negative powers integral. The real and conjugate bounds explain when a finite normalization is guaranteed.

**Why does a period match Fibonacci?** Multiplication by $t$ acts by an integral companion matrix. Dropping digit offsets leaves a finite modular orbit. The conjugate strip upgrades modular return to actual return. Plastic separates these two steps.

**Why does the same number enter a network, a log and a spherical rule?** Eliminating the interior, summing reset histories and averaging fourth powers are three different operations. After elimination their stated thresholds reduce to $X^2-3X+1$, or its pullback by $X=t^2$ or $t^{-2}$. The equivalence requires the precise normalization and family.

**What remains if names are removed?** An integral lattice and its order, the embedding bounds, the observation retained after projection and the chosen symmetry orbit. Each matters. Changing the order, forgetting a sign, varying the weights or increasing dimension can invalidate a transfer.

### Checks on the assumptions

| Check | Intervention and outcome |
|---|---|
| Selection, bugs and prototype effects | The seven pillars were selected for known links. No frequency or significance claim follows. We recorded the wrong finite bound, ladder sign, physical step count, blanket base-$\pi$ statement and V120 field label before using repaired versions. Hardware results stay outside the exact proof. |
| Representation swap | Ring powers versus modular companion recurrence versus greedy-state replay. Schur entries versus Fourier eigenvalues. Normalized sphere moments versus cleared polynomial identities. Affine extrema versus strict and weak empirical counts. The Lean proofs use independent integer coordinates. |
| Inversion | Reverse the step, enlarge the order, switch the observation or drop a pair. All can preserve a summary while changing the original object. With $J$ the coordinate swap, $B_{-m}=J B_m^{-1}J$, so even the wrong sign of $m$ passes an order-only test. The second oriented iterate catches it. |
| Scope of proof and computation | The all-input proofs above settle metallic termination, uniqueness, period, suborder correction and the shape criterion. Lean covers the algebraic core specified below. Finite experiments certify their listed ranges. General cubic period classification, arbitrary weighted subsampling, and a hardware payoff remain outside this result. |

### How the checks were tested

* Two planted faults initially survived summary checks. The $m\mapsto-m$ recurrence kept the modular order. Dropping a CDF side still permitted some silver wins. The updated checks compare the oriented powers and both empirical limits at all 396 endpoints. All 15 targeted faults now fail at the expected gates.

* The network limit survives with two steps per cell, the approximation constant survives as a liminf and degree-11 completeness survives the degree-2 counterexample.

* Inputs to the arithmetic recomputations are exact. The verifier uses only `fractions.Fraction`, `json`, `hashlib` and built-ins. It rejects inexact scalar constructors. The separate fault harness edits source in memory and checks the specific exception for each fault. No exhaustive mutation score, external review service or full release qualification is claimed.

* The prior-art check spans beta numeration, Fibonacci divisibility, rotation gaps and spherical cubature. Existing results and repository claims remain N0, including when newly formalized here. The local tests below carry no priority claim.

* The shared operators are the companion action and its square, conjugation and norm, and the specified moment residual. The port stops at a different order, lost observations or a different integration space. A shared scalar alone has no causal interpretation.

| Level | Accounting |
|---|---|
| N0 | Classical units, prime splitting, Hurwitz, Bergman and Ostrowski numeration, quadratic return theorem, Cassini, [Pisano periods](https://mathworld.wolfram.com/PisanoPeriod.html), [Fibonacci zero indices](https://www.fq.math.ca/Scanned/24-4/wilcox.pdf), spherical designs and all inherited source results. New code proving prior identities stays here as mathematics. |
| N1 | Three local syntheses. (1) The explicit equivalence between the carry, queue threshold, two-step recurrence and fourth moment with all matched controls. (2) The change-of-order period correction and two counterexamples to using only the ambient field. (3) A common adversarial audit separating spectrum from entries, field from integers and moment strength from sampling and coding claims. |
| N2 | Zero. No claim of a new theorem in the literature, experimental breakthrough, or universal optimization principle. |

## 10. Reproduction and proof boundaries

The final JSON stores exact integers, fractional strings and power-basis arrays. Rotation pairs have the separate affine convention explained in section 5. Ring elements with distinct named bases must be explicitly converted, even for $\mu_4=\varphi^3$.

The `results_sha256` field hashes just the ASCII JSON of `results` with sorted string keys and compact separators.

The verifier and fault suite gave identical output with normal settings, optimization, warnings treated as errors, and both settings combined. [Reproduction commands](README.md#reproduction).

**Machine-checked scope.** The module uses `Init` alone. It implements the core `Lean.Grind.CommRing` interface directly. [Lean source](PhiKeystone.lean).

Its 54 named theorems and ring instance cover the norm, exact inverse, two carry forms, Fibonacci powers, Cassini, the rational ladder including the sign counterexample, cleared error, physical double step, all integer norm exclusions $\pm2,\pm3$, signed radii, metallic fourth-moment criterion, sixth defect, ramification of 5, V120 failure and the cleared Schur row from the supplied couplings.

The axiom audit covers all 55 results. The analytic sphere integrals, transcendence argument, general prime classification, greedy termination and period proof are given in mathematical prose. [Lean axiom audit](VerifyAxioms.lean).

**Computed scope.** The verifier gives all words for 1–100 across five algebraic bases, all reduced inputs of denominators 2–24 in four metallic bases, six selected cubic periods and the exceptional numerator. It checks 32-digit prefixes for five comparison bases at six denominators.

The certificate records 96 levels of each ladder and grid, 315 change-of-order cases, and the rotation, queue and group checks. [Verifier](verify_phi_keystone.py), [certificate](PHI_KEYSTONE_CERTIFICATE.json).

Prefixes alone never certify nontermination. The fault suite covers arithmetic, primes, orientation, suborders, carry, sign and error, the physical map, Schur, V120, both sharp design failures, the queue and CDF endpoints. [Fault suite](test_phi_keystone_faults.py).
