# Finite dwell and the resolution horizon of a reversible cascade

*Sharp thresholds for retraced damping, symbolic blowup and coarse equilibrium*


## Abstract

A finite observer can lose predictive information even when the motion it observes is invertible. We compute the least precision for tracking a dyadic shear, both at a specified time and along a path. We couple the same shear word to a programmable return with a finite accumulation time. Every programme has the same path threshold, although its discounted output can decay or diverge.

A separate averaging operation produces exact coarse equilibrium.


For a weighted three-mode return we prove that the first strictly contractive integer dwell is 32. A single column and a Frobenius estimate suffice. We isolate the full spectral gap on either side of a change from two to three unresolved blocks, and find the sharp dimension-free ratio between a global test and its adjacent restrictions.

Finally, a scalar barrier converts an explicit cost per unresolved bit into a minimum observation precision. Its largest admissible endpoint error is $4/81$. All constants belong to specified finite or scalar systems. The results leave the three-dimensional Navier-Stokes regularity question open.


## 1. The question and the joint result

How much of a return must be observed before a prediction can be iterated? There are two possible obstructions. A perturbation can grow even in a fully observed system. Alternatively, distinct initial states in one observed cell can lead to distinct observed successors. A singular value measures the first effect. A kernel index measures the second.


We use the Euclidean operator norm, counting probabilities on finite sets and base-two entropy. A dwell is a parameter **within** a matrix. A step is one application of an entire return. Precision is the number $r$ of low bits retained in a second coordinate, in addition to all $m$ bits of the first. We write $a_+=\max(0,a)$.


**Joint theorem.** In the system defined below the following statements hold.


1. For the triple in Section 2, $4\|M\|^2<1$ holds exactly at integer dwells $\tau\ge32$. In the distinct two-mode calibration of Section 3 the worst full gap is positive with two tails and negative with three. For the ascending symmetric powers of Section 4, the infimum of the unsquared global to adjacent threshold ratio is $1/2$.

2. Every infinite binary return in Section 5 has a finite accumulation time, preserves $AJ$ and has a constant signed energy on the isolated section. For a prescribed word, Section 6 gives the single-time resolution horizon $R^*(n)$ and the path horizon $P_n=\max_{0\le k\le n}R^*(k)$. The uncertainty of the observed path from one uniform cell is $(P_n-r)_+$ bits.

Reversible tracking requires and suffices that $r\ge P_n$.

3. Give each bit of path uncertainty an error allowance $\lambda>0$, with a background allowance $\delta_0\ge0$. For the scalar windows of Section 7 put $\delta=\delta_0+\lambda(P_n-r)_+$. If $\delta_0>4/81$ no precision gives a universal invariant endpoint interval. Otherwise the least precision giving such an interval is

$$
 r_{\min}=\left(P_n-\left\lfloor\frac{4/81-\delta_0}{\lambda}\right\rfloor\right)_+ .
$$

At that precision $[0,10/81]$ works. If exact tracking is also required, the minimum becomes $P_n$.


Part 3 is a coupling by a specified error rule. It makes no assertion that a bit has an intrinsic physical cost. The threshold is obtained by substituting the information identity into the sharp barrier, then solving an integer inequality. Sections 2 to 7 prove the ingredients. Section 8 gives a simultaneous example and three minimal failures. Section 9 states the limit of the inference.


## 2. Retracing, damping and the last expanding column

For invertible $U$ and positive diagonal $D\le I$ put

$$
 R=U^{-1}DU,\qquad M=RD,\qquad K=\|M\|^2.
$$

The order matters. With $H=U^{-T}U^{-1}$, multiplication gives $I-R^TR=U^T(H-DHD)U$. Thus retracing tests the sign of a quadratic form in a transported metric. Adding the second damping gives $I-DR^TRD$. In two modes, $U=I+sE_{12}$ and $D=\operatorname{diag}(r,t)$ give

$$
 M=\begin{pmatrix}r^2&st(r-t)\\0&t^2\end{pmatrix}.
$$

For $0<r,t<1$ the contraction test $\|M\|\le1$ is $s^2t^2(r-t)^2\le(1-r^4)(1-t^4)$, by the two leading minors. These identities underlie the retracing study [1, A1, A2, A4].


### 2.1 What the weight measures

Let shell $j\ge0$ carry a vector $u_j$, with energy $E_b=\sum_j b^j\|u_j\|^2$, $b>0$. A step sends shell $j$ to $j+1$ by $M$ or $M^T$, with zero entering shell zero. The largest one-step energy multiplier is $bK$. The largest $k$-step multiplier over link choices is $(bK)^k$. For equality start from a unit right singular vector of $M$ and alternate the two links.

The image alternates between the corresponding left and right singular directions. The transpose applies to the entire link.


If $P$ retains shells through $N$, then $PT=PTP$ for the shift $T$. Consequently $(PTP)^kP=PT^k$. A packet starting at zero disappears from the projection at step $N+1$. At $bK=1$ its full energy can still equal one. At $bK<1$ every fixed finite-energy input has uniformly vanishing truncation error as $N$ increases.

Indeed, first make the geometric bound small for all sufficiently late steps, then take the tails of the finitely many earlier square-summable states. This distinguishes closure of a readout from control of what leaves it [2, H].


### 2.2 The weighted triple

Take $s=7/3$, $U=\exp(s(E_{12}+E_{23}))$, $z=(32/33)^\tau$ and $D=\operatorname{diag}(z^{11},z^4,z)$. Write $f_d(z)=z^2-dz^5$. Expanding the finite exponential,

$$
 M=\begin{pmatrix}z^{22}&-a&c\\0&z^8&-b'\\0&0&z^2\end{pmatrix},
\quad a=\tfrac73(z^8-z^{15}),\quad b'=\tfrac73 f_1(z),\quad
 c=\tfrac{49}{18}(f_2(z)+z^{12}).
$$

Put $L=c^2+(b')^2+z^4$ and $F=z^{44}+a^2+z^{16}+L$. Testing the third coordinate and applying Cauchy-Schwarz to each row gives $L\le K\le F$.


**Integer dwell theorem.** At weight four, $4L>1$ through integer dwell 31, including zero, and $4F<1$ from integer dwell 32 onwards.


**Proof.** The following polynomial identity is useful because all factors on the right have controlled signs for $0\le x\le y$, $d\ge0$, $5dy^3\le2$.

$$
 2(f_d(y)-f_d(x))=(y^2-x^2)(2-5dy^3)
 +d(y-x)^2(3y^3+6xy^2+4x^2y+2x^3).
$$

Thus $f_1,f_2$ are nonnegative and increasing through $1/2$, and $f_1$ is increasing through $5/7$. Write $t=3/8$, $u=48/125$. Integer powering gives

$$
 (32/33)^{32}<t<u<(32/33)^{31}.
$$

For $0\le z\le t$, $0\le a\le7t^8/3$ and the remaining absolute entries are bounded at $t$. Direct rational substitution gives

$$
 F\le t^{44}+(7t^8/3)^2+t^{16}+L(t)<1/4.
$$

Here $L(t)$ means the full last-column expression evaluated at $t$. For $u\le z\le1/2$ discard the positive $z^{12}$ in $c$ to obtain

$$
 L\ge (49 f_2(u)/18)^2+(7f_1(u)/3)^2+u^4>1/4 .
$$

For $1/2\le z\le5/7$ one has $b'\ge49/96>1/2$. Above $5/7$ already $z^2>1/2$. This covers every integer dwell. $\square$


### 2.3 The continuous contact

For completeness we verify that no later real gain window is hidden by integer sampling. Let $Q(z)=\det(I-4M^TM)=\sum_i p_i z^i$. It has degree 64. For $0\le j\le64$ form

$$
 B_j=\sum_{i=0}^j p_i\binom{64-i}{j-i}.
$$

These are the coefficients of $(1+w)^{64}Q(w/(1+w))$. The complete signs, in ascending order, are 26 positive, 30 negative, 8 positive, 1 negative. The leading-minor signs of $I-4M^TM$ are as follows.


| Dwell | First | Second | Third |
|---:|:---:|:---:|:---:|
| 0 | $-$ | $+$ | $-$ |
| 1 | $-$ | $-$ | $+$ |
| 10 | $+$ | $+$ | $-$ |
| 31 | $+$ | $+$ | $-$ |
| 32 | $+$ | $+$ | $+$ |

The coefficient test is reproducible by expanding the determinant of the displayed triple, multiplying each coefficient by the indicated binomial and summing. Descartes' rule gives at most three positive roots in $w$, counted with multiplicity. The changes in determinant sign already give one in each of $(0,1),(1,10),(31,32)$ in dwell. Each is simple.

Starting at $-3I$ and ending positive definite, the number of negative directions must fall by one at each crossing. Only the last crossing gives norm contact $4K=1$. A positive determinant at dwell one conceals two negative directions [2, H and C2].


## 3. The price of a tail

Use the planar $M$ from Section 2 at $(r,t,s)=(1/2,1/4,4)$. Then

$$
 M=\tfrac1{16}\begin{pmatrix}4&4\\0&1\end{pmatrix},\qquad
 K=(33+\sqrt{1025})/512.
$$

The Gram trace is $33/256$ and its determinant is $1/4096$. Consider a symmetric block tridiagonal matrix with head $I-h^2MM^T$, $|h|\le2$, followed by $n$ diagonal blocks each at least $(5/2)I$. Each neighbouring block has norm at most one and its transpose occurs in the opposite position. There are no other links.

One origin of the head is the square-zero matrix $A=\left(\begin{smallmatrix}0&M\\0&0\end{smallmatrix}\right)$. In the product $(I+ihA)^{-1}(I+ihA)^{-T}$ the Hermitian part is $I-h^2AA^T$. The ordinary transpose inside the product fixes the sign.


**Full gap theorem.** The least possible bottom eigenvalue equals the bottom eigenvalue of the scalar tridiagonal matrix with diagonal $(a_0,5/2,\ldots,5/2)$, $a_0=1-4K$, and links $-1$.


**Proof.** Replace each block vector by its length. This preserves its total squared norm, and bounding each cross term from below gives the scalar quadratic form. Choose $h=2$, all tail diagonals minimal and links $-I$. Multiples of a common top eigenvector of $MM^T$ realise the scalar form exactly. This proves both inequalities.


At zero spectral shift, elimination from the far end subtracts $g_n$ from the head, where

$$
 g_0=0,\qquad g_{n+1}=(5/2-g_n)^{-1},\qquad
 g_n=\frac{2(4^n-1)}{4^{n+1}-1}.
$$

The formula follows by substitution and keeps all tail pivots positive. For a trial eigenvalue $\xi$, subtract $\xi$ from **every** diagonal, using $5/2-\xi$ in the recursion and $1-\xi$ in the matrix head. The full gap exceeds $\xi$ precisely when all pivots and the shifted head are positive definite. $\square$


| Tail count | $g_n$ | $\det((1-g_n)I-4MM^T)$ | Full gap, open interval in units of $10^{-6}$ |
|---:|---:|---:|---:|
| 2 | $10/21$ | $925/112896$ | $(12548,12549)$ |
| 3 | $42/85$ | $-1891/1849600$ | $(-1569,-1568)$ |

For each bracket take $g_0(\xi)=0$ and iterate the shifted recurrence. With $d=1-\xi-g_n(\xi)$ the head has first pivot $d-1/2$ and determinant $d^2-(33/64)d+1/256$. In both rows the lower endpoint gives a positive pivot and determinant, the upper a negative determinant. The tail pivots are positive throughout. These rational comparisons enclose the **full** eigenvalue [2, B].

Since $g_n$ increases, the third tail is the first failing depth in this family. The Schur determinant gives its sign but does not measure its size.


## 4. How much can adjacent tests miss?

Take an integer $m\ge2$, rates $\alpha+jh$ for $0\le j\le m$, $\alpha,h>0$, $D_{jj}=\exp(-(\alpha+jh)\tau)$ and $U=\exp(sN)$ with only $N_{j,j+1}=\sqrt{(j+1)(m-j)/m}$ nonzero. This section uses unit weight. Let $S$ be the largest $|s|$ giving $\|M\|\le1$ at every positive dwell, and $S_{\rm adj}$ the corresponding threshold for every adjacent principal pair. Write $x=\alpha/h$.


**Ratio theorem.** In every finite example $S/S_{\rm adj}>1/2$. Its infimum over the family is exactly $1/2$.


**Reduction.** In the plane with ascending rates $0<a<b$, the two-mode test gives a bound on $s^2$ equal to

$$
 \frac{16ab}{(b-a)^2}e^{(b-a)\tau}
 \frac{\mathcal S(2a\tau)\mathcal S(2b\tau)}
 {\mathcal S((b-a)\tau/2)^2},\qquad \mathcal S(y)=\frac{\sinh y}{y}.
$$

The series makes $\mathcal S$ increasing on the positive axis. Its integral representation $\frac12\int_{-1}^1 e^{vy}\,dv$ and Cauchy-Schwarz give midpoint log convexity. Thus the factor multiplying $16ab/(b-a)^2$ exceeds one and tends to one at zero. The infimum is the all-dwell squared threshold.


In the symmetric $m$th tensor power, use unit sums over words with $j$ second letters. Replacing one second letter by the first gives coefficient $\sqrt{j(m-j+1)}$ towards $j-1$, by counting the replacements and normalising both sums. The planar shear $s/\sqrt m$ and rates $\alpha/m,\alpha/m+h$ therefore induce $U,D$. Products and inverses lift.

The norm of the lifted two-pass map is the planar norm to the power $m$, since the tensor upper bound is attained on the pure power of a top right singular vector. Each adjacent restriction of the triangular product has the corresponding two-mode formula. Hence [2, C1]

$$
 S^2=\frac{16x(x+m)}m,\qquad
 S_{\rm adj}^2=\min_{0\le j<m}\frac{16m(x+j)(x+j+1)}{(j+1)(m-j)} .
$$


**A direct sharpness proof.** The squared ratio is the maximum of

$$
 F_j=\frac{x(x+m)}{m^2}\frac{j+1}{x+j+1}\frac{m-j}{x+j}.
$$

Set $t=mx/(m+2x)$ and $j=\lfloor t\rfloor$. Since $0<t<m$, this is an allowed pair. The first fraction involving $j$ is strictly greater than $t/(x+t)=m/(2(x+m))$. The second is at least $(m-t)/(x+t)=m/(2x)$. Thus this single pair proves $F_j>1/4$.


Conversely, let $x=m^2$. The bound $(j+1)(m-j)\le(m+1)^2/4$ and $(x+j)(x+j+1)\ge x^2$ give, simultaneously,

$$
 F_j\le\frac{(m+1)^3}{4m^3}<\left(\frac12+\frac1m\right)^2 .
$$

The last comparison reduces to $m^2+m>1$. Taking $m$ arbitrarily large proves sharpness without interchanging a limit with a maximum of growing size. The rational witnesses suffice even for the real infimum. For example $m=2,x=64/17$ gives $S=224/17$, $S_{\rm adj}=288/17$, ratio $7/9$. This family has prescribed spacing and weights. Its infimum is independent of the unequal triple in Section 2.


## 5. A programmable return in finite time

The next construction shares the shear and the order of retracing. It adds a rotation after **one** retraced damping. The two-mode readout in Section 3 and the weighted triple are separate tests. Neither supplies this rotation.


Take $U_s(x,y)=(x+sy,y)$, $D=\operatorname{diag}(1/2,1)$, $g=s/2$, $G^2=1+g^2$, $G>0$. The orthogonal handoff $O_g(x,y)=G^{-1}(x+gy,y-gx)$ gives

$$
 B_g=O_gU_{-s}DU_s=
 \begin{pmatrix}1/(2G)&0\\-g/(2G)&G\end{pmatrix}.
$$


| Letter | $s$ | $g$ | $G$ | $G^2-1$ | $G/2$ |
|---:|---:|---:|---:|---:|---:|
| 0 | $8/3$ | $4/3$ | $5/3$ | $16/9$ | $5/6$ |
| 1 | $24/5$ | $12/5$ | $13/5$ | $144/25$ | $13/10$ |

On the section $(0,A)$, $A>0$, update $A'=GA$, $J'=J/G$, $t'=t+A^{-2}$. With $AJ=1$ initially, $AJ$ stays one and $e+A^2-J^{-2}=e$ for any constant $e$. The two changing terms have opposite signs and unbounded magnitudes. The identity gives no positive bound for $A$. For an infinite word compare all future increments with the two geometric series. Its accumulation time $T$ satisfies

$$
 \frac{169}{144}\le A_n^2(T-t_n)\le\frac{25}{16}.
$$

Both endpoints are attained by constant continuations. Thus the piecewise constant amplitude diverges as $t\uparrow T$. This is symbolic blowup in the specified clock [3, Theorem 1].


**Computation.** A finite instruction table selects a letter and makes an edit if $(A'^2-A^2)/A^2\ge1$. Both pulses pass and a cut at three distinguishes the edit banks. Two exact rationals can store a binary tape. Encode a finite stack top first by $z=\sum_{i=1}^k d_i4^{-i}$ with digits $1,3$ and empty value zero. The two top intervals are $[1/4,1/2)$ and $[3/4,1)$.

Push by $(d+z)/4$ and pop by $4z-d$. Pop of empty leaves it empty, with blank digit 1. One stack holds the left tape in reverse order, the other begins at the head. To move right after writing, pop the old head and push the written digit onto the left. To move left, replace the head by the written digit and push the popped left digit onto it.

These identities preserve the represented tape by induction. The denominators may grow without bound.


Use letter 0 until a given binary machine halts, then freeze the tape and use 1 forever. The second component of a covector updated by $B_g^T/2$ is multiplied by $G/2$. Started at one it tends to zero on a nonhalting run and diverges after any finite halt. A decision procedure for this divergence would decide halting.

Indeed a supposed halting decider permits a programme which loops exactly when told it would halt on its own description, a contradiction on that description. No transition is evaluated beyond $T$. The tape controller need not be invertible. Reversibility below belongs to a separate register conditional on the word.


## 6. Counting the resolution horizon

### 6.1 Exact information balance

Fix the word independently of the hidden register. In $Y=\mathbb Z/2^m\mathbb Z$ update $(x,y)\mapsto(x+s_jy,y)$, interpreting odd denominators by their modular inverses. The observer sees $Z=(x,y+W)$, $W=2^rY$, $0\le r\le m$. The inverse subtracts the same shear, so counting volume and the entropy of any fine law are preserved. Let $C_k=\sum_{j<k}s_j$, with $C_0=0$.

Write $\nu_m(S)$ for the largest $v\le m$ such that $2^v$ divides a representative of $S$, with $\nu_m(0)=m$.


**Resolution theorem.** From a uniform initial cell, or conditionally under a uniform full prior,

$$
 R^*(k)=m-\nu_m(C_k),\qquad
 H(Z_k\mid Z_0)=(R^*(k)-r)_+ .
$$

For the observed path through $n$ the corresponding formula is

$$
 P_0=0,\quad P_n=\max_{0\le k\le n}R^*(k)
 =m-\min_{0\le j<n}\nu_m(s_j)\quad(n>0),\qquad
 H(Z_1,\ldots,Z_n\mid Z_0)=(P_n-r)_+ .
$$

The path threshold is nondecreasing in $n$. The loss is nonincreasing in $r$. If $B$ denotes the residual number of hidden bits after observing this path, then

$$
 B=m-\max(r,P_n),\qquad (P_n-r)_++B=m-r .
$$


**Proof.** Conditional on $Z_0$, write $y=y_0+w$ for uniform $w\in W$. For any set of times the output is a translate of the homomorphism $w\mapsto(C_kw)_k$. Each fibre is a coset of $W\cap\bigcap_k\ker C_k$. At a single time the image is $2^{\min(m,r+\nu_m(C_k))}Y$. The kernel requires divisibility by $2^{R^*(k)}$. For a tuple the strongest divisibility condition implies all others.

Hence the fibres have size $2^{m-\max(r,P_n)}$ for the entire path and the index gives the stated entropy. A common divisor of all the letters divides all prefixes and conversely, by taking consecutive differences. This proves the letter formula and both monotonicities.


An observed successor is well defined exactly when $C_kW=0$. Otherwise two representatives in one cell separate. When it is well defined, subtraction gives its inverse. Thus $r\ge R^*(k)$ is necessary and sufficient at a single time and $r\ge P_n$ along the path. Under the uniform full prior the inverse single-time conditional entropy is the same, by the kernel of $-C_k$.

General microstate recovery from one snapshot still needs $r=m$ [3, Theorem 2]. $\square$


### 6.2 One clock, several observations

With $k$ ones in the first $n$ letters of Section 5,

$$
 C_n=8(5n+4k)/15,\qquad A_n/A_0=(5/3)^{n-k}(13/5)^k .
$$

Each letter has clipped valuation $\min(m,3)$, hence $P_n=(m-3)_+$ for every nonempty path. The path threshold cannot distinguish the two outcomes of the computation. At $m=5$, constant letter 0 gives snapshot thresholds $2,1,2,0$ at steps one through four. At $r=1$ the path reveals one bit at the first step and no more. At step four the entire permutation has returned to the identity.

Snapshot loss alone is not monotone.


### 6.3 Which equilibrium?

For constant $s$, fix the observed residue $y_0+W$ and subtract the drift $nsy_0$ from the first coordinate. Consider a predictor that refreshes the hidden part uniformly and independently at every step. With $H=sW$ its action on a probability law $p$ is

$$
 (\mathcal A p)(x)=\frac1{|H|}\sum_{h\in H}p(x-h).
$$

Each group element in $H$ has exactly $|H|$ ordered representations as a sum of two members. Thus $\mathcal A^2=\mathcal A$. The fixed laws are exactly those constant on each coset of $H$. Starting at a point gives the uniform law on its coset after one update, with entropy $\log_2|H|$. For fixed coset masses entropy is maximal there by concavity of $-t\log_2t$ applied on each coset.

This is an equilibrium of conditional averaging.


The exact register reuses the same $w$. Its displacement instead lies uniformly in $nsW$. Recurrence can remove all marginal uncertainty. A globally uniform fine prior is stationary throughout, even with positive conditional entropy. The observer, prior and refresh operation are essential parts of any assertion of entropy production.


## 7. From unresolved bits to endpoint stability

Use a continuous nonnegative scalar path on $[0,1]$ with start $x$, end $y$ and running maximum $Z(t)$. For a fixed $\delta\ge0$ require

$$
 Z(t)\le x+\delta+Z(t)^2\quad(0\le t\le1),\qquad
 y\le x/5+\delta+Z(1)^2 .
$$

A radius $r_0>0$ is invariant if every such path with $x\le r_0$ ends at $y\le r_0$. Interior peaks may be larger.


**Sharp barrier theorem.** A radius exists if and only if $\delta\le4/81$. At equality the only radius is $10/81$ and the greatest peak is $2/9$.


**Proof.** If $r_0+\delta\ge1/4$, start at $r_0$. Since $z-z^2\le1/4$ for all $z$, a linear rise to any sufficiently large value passes both tests. Equality of the discriminant does not trap the peak. Otherwise for every $x\le r_0$ the smaller root

$$
 R(x)=\frac{1-\sqrt{1-4(x+\delta)}}2
$$

satisfies $x\le R(x)<1/2$. Between the two roots the prefix test fails. Continuity therefore forces $Z(t)\le R(x)$. The largest possible end is

$$
 Y(x)=x/5+\delta+R(x)^2=R(x)-4x/5 .
$$

It lies in $[0,R(x)]$ and is increasing by the first expression. Linear travel from $x$ to $R(x)$ and then to $Y(x)$ attains it. Invariance is equivalent to $R(r_0)\le9r_0/5$. Since $9r_0/5<1/2$, apply the increasing function $z-z^2$ on this branch. The result is

$$
 \delta\le\frac45r_0-\left(\frac95r_0\right)^2
 =\frac4{81}-\left(\frac95r_0-\frac29\right)^2 .
$$

At the unique maximiser $10/81$, the sum of radius and maximal allowance is $14/81<1/4$. The peak $2/9$ passes both tests with terminal value $10/81$. Decreasing the allowance preserves the same invariant interval [2, D]. $\square$


**Iteration.** With the rule of Section 1, all prefixes of a given path have allowance at most the final one. Whenever $r\ge r_{\min}$, induction on windows preserves the same endpoint interval. If $r<r_{\min}$ the final allowance alone rules out every common radius required to handle arbitrary starts in that interval at every window. This is a worst-case guarantee.

It says nothing about which paths a particular dynamical realisation can reach.


## 8. Simultaneous calibration and three minimal failures

Use the path register of Section 6 with $m=5$, a nonempty binary word, $\delta_0=2/81$ and $\lambda=2/81$. The precisions $r=0,1,2$ give allowances $6/81,4/81,2/81$ respectively. The least endpoint-safe precision is one. Reversible path tracking first holds at two. In parallel the weighted triple at dwell 32 contracts and the two-tail calibration has a positive gap.

These tests can coexist on a direct product carrying the same step count. No identification of the block dimensions or of the physical units is needed.


The following failures each change one assumption. Minimality is relative to the parameter or size indicated.


1. **Weight.** Keep the triple at dwell 32. Exact bounds in units of $10^{-6}$ place $L$ in $(230515,230516)$ and $F$ in $(230516,230517)$. Thus $4F<1<5L$. The third coordinate fails at the next integral weight, five. At fixed weight four a single dwell decrement to 31 also fails by Section 2.

2. **Tail link.** A scalar head $1/2$ with one tail $5/2$ and link $-1$ has determinant $1/4$. Change the link to $-9/8$. The determinant becomes $5/4-81/64=-1/64$. The two diagonal entries remain positive. Two scalar sites are the smallest possible test of a neighbouring link. Section 3 separately shows that even admissible links cannot justify ignoring one further tail.

3. **Endpoint noise.** In one scalar window increase the noise from $4/81$ to $5/81$. Travel linearly from $10/81$ to $2/9$ and back to $11/81$. The prefix slack is at least $1/81$ because $z-z^2$ increases up to the peak and there equals $14/81$. The terminal allowance is exactly $2/81+5/81+4/81=11/81$. One window already escapes.

More generally every increase $\epsilon\in(0,8/81]$ permits the end $10/81+\epsilon$ via the same peak. Section 7 excludes rescue by a different radius.


## 9. The physical boundary · NO_FORCED_LINK

A property can be inferred from a record alone only if it is constant on every fibre of the map that forgets the additional variables. Conversely, on realised records fibrewise constancy gives a well-defined property by taking the common value. This elementary criterion is useful when a finite return is proposed as evidence about an evolution equation [3, Theorem 3].


For example, keep every letter, gain, bit and clock reading fixed. Adjoin on the periodic three-torus the field $u=(a(t)\sin(ky),0,0)$ with integer $k>0$, $a(0)=1$ and constant pressure. Both $a'=-\nu k^2a$ and $a'=+\nu k^2a$ preserve incompressibility and give zero convection, but their energy derivatives have opposite signs for $\nu>0$. Only the first obeys the unforced viscous equation.

The second is an off-equation extension of the finite record. The pair shows why even enforcement of the equation cannot be deduced from the record. It gives no pair of contradictory solutions to the same Cauchy problem.


A transfer to the unforced three-dimensional Navier-Stokes equations would require a specified observation intertwining the flow with the return, estimates for discarded modes and their feedback, uniform existence and regularity on successive windows, and a comparison of the clocks up to the proposed limit. None is supplied by a singular value, a bit count or a signed energy identity.

The symbolic blowup, computation and equilibrium results imply neither global regularity nor singularity formation for the Millennium problem.


## Sources and verification

The following studies are identified by title and section so that their assumptions can be checked independently of the notation here.


1. *What survives retracing?* Sections A1, A2 and A4. Metric defect, planar shear and second damping.

2. *From analytic estimates to finite operator tests*. Stage A and Theorems H, B, C1, C2 and D. Shell weights, the triple, tail elimination, symmetric powers, the coefficient test and the scalar barrier.

3. *Shear, bounded transfer and the resolution of a cascade*. Theorems 1, 2 and 3. Switched transfer, finite computation, conditional entropy, equilibrium and the obstruction to physical inference.


The rational column proof, the choice of a single adjacent pair by a floor function and the explicit error rule permit direct verification of the joint result. The companion source formalises the rational and discrete statements. The continuous arguments, the tensor reduction, the spectral interpretation and the physical scope argument are proved in the text.

Finite arithmetic checks supplement those proofs.
