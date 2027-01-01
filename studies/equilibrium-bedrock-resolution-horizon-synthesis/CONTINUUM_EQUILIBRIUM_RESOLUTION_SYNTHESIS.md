# Equilibrium under finite observation

**A study for Foundation-0/continuum.** Which facts survive when an observer records a label instead of a state? Fix an invertible finite evolution and an equilibrium measure. One residual $B$, the part of a future observation invisible at present, answers three different questions.

| Decision | Exact test | Example |
|---|---|---|
| C1. Is one step of label tracking reversible? | $B=0$ | Three visible bits suffice out of four. Two give transition impurity and reverse error both $1/2$. |
| C2. Can hidden shells drive the resolved output above the input budget? | Sign of $I-4MM^\top-\beta^2g_n B^*B$, with tensor factors understood | Two tail blocks pass, three fail. A coupled three-mode link has first safe integer dwell 32. |
| C3. Is the conserved mean squared visible distance from equilibrium determined by today's marginal? | $B=0$ | Two laws with the same marginal can have cycle means $0$ and $2/3$. |

The equilibrium principle used here is invariance of a specified probability under time evolution.
It supplies a reference law, with no assumption of attraction.
C1 and C3 concern that same evolution.
C2 defines an additional linear response model and proves its energy test.
Its choice of response is explicit.

The static reconstruction of an arbitrary conserved scalar has a different criterion, proved and separated in C3.

## Source map

Quotations identify the inputs. The arguments below give the finite results independently.

* The research intake in PR #101 asks “can entropy be considered a local artifact of the equilibrium principle then” and describes “the boundary between what a system or observer can resolve and what is averaged out.” It calls this “exploratory source” and requests “the strongest proved statement, a counterexample, or the exact obstruction”.

* A companion verification note uses “the even lift” and compares a fine law with its block average. It includes “If it is monotone, it is constant.” Here we use a **pair** of observation times. A companion draft distinguishes “the Markov update” and “the initial hidden part”. C1 measures what repeated conditioning erases.

* A hardware measurement note reports “**64 B read beats** into **128 B SLC lines**” and `1 - (2*M_13) / (H_13 + M_13)`.
  As an ideal unit check, one hit and one miss give naive fraction $1/2$ and corrected fraction $0$.
  A kernel note gives the expression `(xs - (q << 3) - q - r) & 31`, a permutation modulo 32 for **fixed** $q,r$.
  The first example changes a counting convention.
  The second only relabels.

  C1 fixes the unit as one transition per weighted state and is invariant under relabeling.
  Neither hardware measurement is evidence for an entropy law.

* A companion two-pass analytic note specifies `$R=U^{-1}DU$ and $M=RD$`, retains the cross term `$J=KC+y^2AB$`, gives “two disjoint windows” and the unweighted triple, and treats the “analytic sufficiency step” as a norm bound. C3 proves information sufficiency separately, without attributing a fiber theorem to that source. We use $R$ for resolution and write out the matrix product.

* A companion analytic frontier note warns that “Commutation **also** requires” a second block, specifies the shell weight and the “transposed **whole** two-pass map”, gives the planar matrix and “The integer threshold is **32**.”, distinguishes the full gap “from the Schur margin”, and gives the coefficient transform and the weighted run lengths.

  C2 inserts a measured residual into the tail link and verifies the dwell threshold even with that feedback.

## C1. Exact emergence of apparent transition entropy

### One step at equilibrium

Let $T$ permute a nonempty finite set $X$. Use a strictly positive rational probability $\mu$ with $\mu(Tx)=\mu(x)$. Restriction to an invariant slice means taking a nonempty union of cycles, conditioning $\mu$ there and discarding unused labels. Let $\Pi=\Pi_R:X\to Y$ be onto. Define

$$
 J_{ij}=\sum_{\Pi x=i,\ \Pi Tx=j}\mu(x),\qquad
 p_i=\sum_j J_{ij}=\sum_j J_{ji},\qquad P_{ij}=J_{ij}/p_i .
$$

The column equality follows by changing variables under $T$. Thus $pP=p$ for row laws. Set

$$
 H_{\rm app}=\sum_i p_i\Big(1-\sum_j P_{ij}^2\Big),\qquad
 \Delta_{\rm rev}=\min_{r:Y\to Y}\Pr_\mu[r(\Pi Tx)\ne\Pi x]
 =1-\sum_j\max_i J_{ij}.
$$

The first is conditional quadratic entropy, the probability of unequal next labels from two independent conditional draws at the same present label, averaged over that label.
The draws define a counting experiment.
No random forcing acts on $X$.
The second is the least possible error of a deterministic predecessor decoder, by selecting the heaviest entry in each column.
It measures loss of invertibility at one step.

Detailed balance instead asks whether $J=J^\top$.

**Theorem C1.** Both quantities vanish exactly when every fiber has a single successor label. Otherwise both are strictly positive. At full resolution they vanish. The one-step prediction operator contracts squared norm by an exactly computable defect. For observations built from consecutive windows there is a sharp first faithful window length, which can occur before full state recovery.

**Proof.** A row contributes $\sum_{j\ne k}J_{ij}J_{ik}/p_i$. Thus zero entropy means one positive cell per row. Each column is occupied, so these cells trace a permutation of labels. Conversely zero reverse error requires one positive cell per column, which gives the same conclusion by counting rows. Full support converts positive cells into statements about whole fibers. In particular

$$
 H_{\rm app}=0\iff \Delta_{\rm rev}=0
 \iff \Pi T=\bar T\Pi\ \text{for some permutation }\bar T\text{ of }Y .
$$

An injective $\Pi$ gives the conjugate permutation.
The vanishing tests coincide, but the values can differ.
On a uniform four-cycle labeled $(0,0,0,1)$ the first row splits $2:1$, giving $H_{\rm app}=1/3$ and $\Delta_{\rm rev}=1/4$.
Even a stochastic inverse for a split row is impossible.

If $PQ=I$ with $Q$ stochastic, each positive entry in row $i$ of $P$ requires the corresponding row of $Q$ to equal the point mass at $i$.
Row supports of $P$ would be disjoint, hence singletons.

The orientation of the decoder matters. On a uniform seven-cycle labeled $(0,0,0,1,0,1,2)$,
$$
 7J=\begin{pmatrix}2&2&0\\1&0&1\\1&0&0\end{pmatrix}.
$$
The column maxima total five counts, so $\Delta_{\rm rev}=2/7$, whereas the row maxima total four and give forward prediction error $3/7$. The conditional quadratic entropies for $T$ and $T^{-1}$ are $3/7$ and $5/14$, respectively.

Use real function spaces with inner products weighted by $\mu$ and $p$. Define the pullback $Lf=f\circ\Pi$, the unitary $Wu=u\circ T$, and the orthogonal projection $E=LL^*$. Here $L^*u$ averages $u$ in each fiber with conditional weights $\mu(x)/p_i$, so $L^*L=I$ and $P=L^*WL$. Define

$$
 B=(I-E)WL,\quad D_R=B^*B=I-P^*P,\qquad
 \|f\|_p^2-\|Pf\|_p^2=\|Bf\|_\mu^2 .
 \tag{1}
$$

Indeed $WL=LP+B$ is an orthogonal splitting. Write $e_j$ for a label indicator, with squared norm $p_j$. Then

$$
 H_{\rm app}=\sum_j\|B e_j\|_\mu^2,\qquad 0\le D_R\le I .
 \tag{2}
$$

This follows by summing (1) on the indicators.
They are unnormalized, so the sum need not be an ordinary trace.
A split therefore gives strict loss in some observable.
Exact one-step closure means $W$ maps the lifted space into itself.
Finite dimension and unitarity make the restriction onto and the orthogonal complement invariant, hence $WE=EW$.
For a general linear operator this last implication fails.

For example $E=\operatorname{diag}(1,0)$ and the matrix unit $A=E_{12}$ give $AE=EAE=0$ while $EA=A$.

### A sharp resolution horizon

Given a finite sensor $s$, observe $R$ consecutive readings $(s(x),\ldots,s(T^{R-1}x))$, indexing a window by its first state.
Equivalently shift the time origin to the start of the recorded history.
The fibers refine with $R$.
The successor of an $R$-word is determined precisely when the next symbol is fixed in each fiber, that is, when the $R+1$ partition equals the $R$ partition.

Then the word update can be iterated forever, so all longer partitions are equal.
Every earlier refinement adds at least one cell.
Thus

$$
 R^*=\min\{R\ge1:\#Y_{R+1}=\#Y_R\}\le |X|-|s(X)|+1 .
$$

Exactly the lengths $R<R^*$ give strictly positive defects. This proves the window statement. An independent refinement after stabilization needs its own closure test. Even nested observations in general can go from zero to positive and back to zero. Prepending a constant label to the following family does exactly that.

### Four bits, with a hidden conserved bit

Use the uniform law on $\{0,1\}^4$ and

$$
 T(a,b,c,d)=(b,c,a,d),\qquad T^{-1}(a,b,c,d)=(c,a,b,d).
$$

Observe the prefix of length $R=1,2,3,4$. The first three prefixes are windows of the first bit. The last reveals the untouched bit as well. At $R=1,2$ the successor shifts the word left and appends a fair hidden bit. Each column has two equiprobable predecessors. At $R=3$ rotate the word, at $R=4$ also retain $d$.

| $R$ | Fiber size | Positive successors per row | $H_{\rm app}$ | $\Delta_{\rm rev}$ | $\|D_R\|$ |
|---|---|---|---|---|---|
| 1 | 8 | 2 | $1/2$ | $1/2$ | 1 |
| 2 | 4 | 2 | $1/2$ | $1/2$ | 1 |
| 3 | 2 | 1 | 0 | 0 | 0 |
| 4 | 1 | 1 | 0 | 0 | 0 |

For the first two rows $v(y)=(-1)^{y_R}$ has unit norm and $Pv=0$, so $D_Rv=v$.
This proves the last column using (1).
Here $R^*=3<R_{\max}=4$.
Under **repeated Markov prediction**, $P^R$ at $R=1,2$ has every row uniform, since the appended symbols replace the entire word.
But $T^3=I$ returns every trajectory, while $P^3$ still has uniform rows.
This is exact apparent diffusion under memory loss.

The projected path need not be a first-order Markov chain.
Neither the stationary marginal nor the microscopic law gains entropy in this experiment.

## C2. Pullback of equilibrium and a finite shell dissipation test

### Model and sharp criterion

Let $\mathcal H=\ker L^*$, the hidden functions. Extend $B$ componentwise to vector observables of dimension $d$. A mode matrix acts on components and commutes with maps acting on labels. Put a packet $(f,h_1,\ldots,h_n)$ at each of $N\ge2$ sites $j=0,\ldots,N-1$. Its resolved part is a vector function on $Y$, each $h_i$ belongs to $\mathcal H^d$, and $n$ counts hidden tail blocks per site. Take

$$
 C_n=\operatorname{tridiag}(-1,5/2,-1),\qquad
 \mathcal E=\sum_{j=0}^{N-1}4^j\left(\|f_j\|_p^2+
                  \langle h_j,C_n h_j\rangle_\mu\right).
$$

In this display $h_j$ denotes the whole tail at site $j$. The contribution for $n=0$ is empty. Bounding each cross term by the two neighboring squares gives $C_n\ge I/2$. For a diagonal damping $\Lambda$, an invertible transport $U$ and a real transmission coefficient $\beta$, take

$$
 M=U^{-1}\Lambda U\Lambda,\qquad
 (f,h)\longmapsto \left(Mf+\tfrac{\beta}{2} B^*h_1,\ 0\right)
$$

from each site to the next, with zero at the inlet and deletion at the outlet.
At $n=0$ omit every term involving tails or their first coordinate, including in the proof.
This single-step response drains the incoming tail.
It models a prepared hidden perturbation.
The feedback is the actual unresolved term of fine transport, since $B^*h=L^*W^{-1}h$ for $h\in\mathcal H$.

A deviation $Lf+h$ transported as a density has observed part $P^*f+B^*h$.
We prescribe the mode dynamics and transmission separately.
They do not follow from stationarity.

**Theorem C2.** Put $g_0=0$ and
$$
 g_{n+1}=(5/2-g_n)^{-1},\qquad
 g_n=\frac{2(4^n-1)}{4^{n+1}-1}.
$$
On every edge the strict energy test is
$$
 S_n=I-I_Y\otimes 4MM^\top-\beta^2g_n D_R\otimes I_d>0 .
 \tag{3}
$$

The whole cascade is strictly contracting iff every edge passes. Positive semidefiniteness with a kernel gives equality in the norm test on that edge. A negative direction gives an actual packet with strictly larger outgoing energy. Equivalently the largest squared gain on the edge is $4\|M\|^2+\beta^2g_n\|D_R\|$. For rational data the sign can be decided by rational quadratic forms alone.

**Proof.** Absorb the factor $4^j$ by scaling packet amplitudes by $2^j$. The resulting output row is
$F(f,h)=2Mf+\beta B^*h_1$. Distinct edges have orthogonal outputs. Write $e_1$ for the first tail coordinate and $C=C_n$. Successive elimination from the far end gives $e_1^\top C^{-1}e_1=g_n$ by the displayed recurrence. Substitution proves the closed form. In the input energy metric,

$$
 F^*u=(2M^\top u,\ \beta C^{-1}e_1 Bu),\qquad I-FF^*=S_n .
$$

The two terms in $FF^*$ act in separate tensor factors. The upper bound given by the sum of their largest eigenvalues is attained on a product of maximizing vectors. Equality of row and adjoint norms follows by maximizing $\langle Fz,u\rangle$ on both unit spheres. If $\langle u,S_nu\rangle<0$, the packet $z=F^*u$ satisfies

$\|z\|^2=\langle Fz,u\rangle>\|u\|^2$, whence $\|Fz\|>\|z\|$ by Cauchy-Schwarz. This construction preserves rationality for a rational test direction. The kernel case follows by $FF^*u=u$.

The equivalent **full** quadratic form on test variables $(u,w)$ is

$$
 Q_n=\|u\|^2-4\|M^\top u\|^2
       -2\beta\langle Bu,w_1\rangle+\langle w,Cw\rangle
     =\langle u,S_nu\rangle+
       \|w-\beta C^{-1}e_1Bu\|_C^2 .
 \tag{4}
$$

This preserves the negative index and nullity and adds positive tail directions.
The smallest eigenvalue of (4), in the ordinary product of the weighted function spaces, generally differs from the least eigenvalue of (3).
To test a lower bound $\lambda$ subtract $\lambda I$ on **all** blocks of (4) before eliminating.
In nonuniform label coordinates use the probability weights in every quadratic form.

In particular $P^*$ is the reverse conditional kernel, generally different from $P^\top$.
Strict positivity requires and suffices that every leading principal minor be positive.
Weak positivity requires and suffices that every principal minor be nonnegative.
These tests follow by completing squares for positive pivots and, for the weak test, adding $\epsilon I$ and passing to the limit.

The leading determinants after addition have coefficients given by sums of principal minors.

A positive gap means the joint energy budget absorbs every hidden input.
We call this a dissipative bath in that precise sense.
Increasing the return term can only spend more of the margin.
Exact independence of the output from the hidden input requires $\beta B=0$ when $n>0$.
Thus an energy inequality can hold even when exact label closure fails.

Equation (2) detects whether coupling is possible for $n>0$ and $\beta\ne0$.
Its average does not replace the worst direction in (3).

### Two tails versus three

Take the four-bit family at $R=1$ or 2, $\beta=1$,
$U=I+4E_{12}$ and $\Lambda=\operatorname{diag}(1/2,1/4)$. Then
$$
 M=\tfrac1{16}\begin{pmatrix}4&4\\0&1\end{pmatrix},\qquad
 4MM^\top=\tfrac1{64}\begin{pmatrix}32&4\\4&1\end{pmatrix}.
$$

On the unit direction $v$ from C1, $D_Rv=v$ and $Bv$ is a hidden unit vector. Restrict the head to $v$ and the tails to $Bv$, retaining both mode components. This is a reducing subspace for (4) since $B^*Bv=v$. Its full matrix $A_n$ has head $I_2-4MM^\top$, tail $C_n\otimes I_2$, and first link $-I_2$. The compressed head is $(1-g_n)I_2-4MM^\top$. For $u=v(8,1)^\top$ the value of (3) is $2047/64-65g_n$.

| $n$ | $g_n$ | Head determinant after elimination | Value on $u$ | Strict bracket for full least eigenvalue, endpoints divided by $10^6$ |
|---|---|---|---|---|
| 2 | $10/21$ | $925/112896$ | $1387/1344$ | $(12548,12549)$ |
| 3 | $42/85$ | $-1891/1849600$ | $-145/1088$ | $(-1569,-1568)$ |

For reproduction at a bracket endpoint $\lambda$, start $q=0$ and replace $q\gets 1/(5/2-\lambda-q)$ exactly $n$ times.
In each case all denominators are positive.
With $a=1/2-\lambda-q$ the final leading entry is $a$ and the determinant is $a(a+31/64)-1/256$.
The entry is positive at all four endpoints, and the determinant signs in table order are $(+,-),(+,-)$.

The lower tests extend to the whole space by $D_R\le I$ and the upper tests are attained on the reducing subspace.
This certifies **full** gap brackets as well as the unshifted sign change.
At $R=3,4$ the feedback vanishes and the planar head alone is positive definite.

In particular depth three gives the explicit amplified packet $(2M^\top u,C_3^{-1}e_1 Bu)$, with $C_n^{-1}e_1$ having entries $2^i(4^{n+1-i}-1)/(4^{n+1}-1)$ for $1\le i\le n$ by direct substitution.
For this packet construction, $\|Fz\|^2-\|z\|^2$ equals $-1834423/1806336$ at depth two and $790773/5918720$ at depth three, by applying $FF^*=I-S_n$ to $u$.
The planar $M$ does not commute with its transpose.

Even the scaled local map with zero tail output has only eigenvalues $1/2,1/8$ and zeros when tails are present.
The finite site shift dies after $N$ steps.
The gain is transient.
A check of the equality rule uses a scalar zero head **map** $M=0$, $\beta=1$, $R=1$ and one modified tail diagonal $c>0$.
On $v$ the Schur margin is $1-1/c$, passing through zero at $c=1$.

### Three modes and the coupled dwell threshold

Use $\beta=1/4$, $s=7/3$, $z=(32/33)^\tau$ with dwell $\tau$ inside a link, and
$$
 U=\begin{pmatrix}1&s&s^2/2\\0&1&s\\0&0&1\end{pmatrix},
 \qquad \Lambda=\operatorname{diag}(x,y,z),\quad x=z^{11},\quad y=z^4.
$$
Multiplication gives diagonal $(x^2,y^2,z^2)$ for $M$ and upper entries
$$
 A=sy(x-y),\qquad B_0=sz(y-z),\qquad C_0=s^2z(x+z-2y)/2
$$

in positions $12,23,13$. At **every** resolution and finite tail depth this edge gains for positive integer $\tau\le31$ and strictly contracts for $\tau\ge32$. The proof bounds the entire range
$$
 \frac{31}{32}I-I_Y\otimes 4MM^\top
 \ \le\ S_n\ \le\ I-I_Y\otimes 4MM^\top ,
$$

since $0\le g_n<1/2$. Thus use the ordinary three-mode tests $I-bM^\top M$ at $b=4$ for gain and $b=128/31$ for safety. Input and output Gram matrices have the same eigenvalues here by similarity for $z>0$. The second weight ensures a reserve for the hidden return. A weight of one would test a different problem.

**Finite certificate for all later dwells.** Set $H=1-bx^4$, $K=1-by^4$, $L_0=1-bz^4$. The first two leading minors are $H,HK-bA^2$. Expansion of the third gives

$$
 p(z)=HKL_0-b(A^2L_0+B_0^2 H+C_0^2K)
           +b^2(A^2 B_0^2-2y^2 A B_0 C_0).
$$

The mixed term matters. The degree is at most 64. For example, the Gram determinant expands as the alternating weighted sum of squared minors of $M$. Each minor of $U^{-1}\Lambda U\Lambda$ receives two sets of distinct damping factors, each of degree at most $11+4+1$. Write $p_i=[z^i]p$. The following is a reproducible finite sum certificate. For $j=0,\ldots,64$ form
$$
 c_j=\sum_{i=0}^j p_i {64-i\choose j-i}.
$$

The table gives the signs of these coefficients of $(1+w)^{64}p(w/(1+w))$ in increasing order, grouped by run length. The last five columns give the three leading-minor signs in increasing size.

| $b$ | Runs, no zeros | $\tau=0$ | 1 | 10 | 31 | 32 |
|---|---|---|---|---|---|---|
| $4$ | $+26,-30,+8,-1$ | `-+-` | `--+` | `++-` | `++-` | `+++` |
| $128/31$ | $+25,-31,+8,-1$ | `-+-` | `--+` | `++-` | `++-` | `+++` |

For an alternative way to obtain the rows using only rational evaluations, start with $V_i=(1+i)^{64}p(i/(1+i))$ for $0\le i\le64$ and $q(w)=1$.
At step $k$ add $V_0 q$ to an initially zero polynomial, take consecutive forward differences of $V$ and replace $q$ by $q(w)(w-k)/(k+1)$.
Stop after including step 64.

The terms are the Newton binomial basis whose first differences lower the index by one, so this interpolates the 65 values exactly.

There are at most three positive roots in $w$, with multiplicities.
To see the sign bound, removing a factor $w-r$, $r>0$, costs at least one variation.
After scaling to $r=1$, the coefficients of $(w-1)q$ start with the negative of the first nonzero coefficient of $q$ and end with its last.

At each switch between nonzero signs of $q$ the corresponding difference of consecutive coefficients has the preceding sign, also across zeros.
This subsequence proves the bound by iteration.
The substitution is bijective onto $0<z<1$.
The determinant signs locate three distinct crossings in dwell intervals $(0,1),(1,10),(31,32)$.
Each is simple.

A simple zero allows only one zero eigenvalue, since nullity at least two would make every cofactor vanish.
By continuity the number of negative eigenvalues goes from three to zero and can change by at most one at each crossing.
It must fall by one at every crossing.
Gain persists even at the first two contacts.
This proves both endpoint tests, including the infinite integer tail.

In particular a positive determinant at dwell one is insufficient.

For a single combined cascade one can take the orthogonal sum of the planar and triple links at each site, with the same $B,n$ and their respective transmissions.
The squared gain is the larger of the two.
At low resolution, $n=2$ and dwell 32 pass jointly.
Changing only $n$ to 3 or only dwell to 31 fails.
This construction uses one time step per edge.

Dwell, site count and hidden depth are three different parameters.

## C3. Conservation, quotient commutation and two-pass sufficiency

Work on any invariant slice as in C1. Let $m$ be a positive period of $T$ there. A nonnegative density $\rho$ with $\sum_x\mu(x)\rho(x)=1$ evolves by $W^{-1}$. Its observed density is $L^*\rho$ relative to $p$. Define the global invariant
$$
 \mathcal A_\Pi(\rho)=\frac1m\sum_{k=0}^{m-1}
                 \|L^* W^{-k}(\rho-1)\|_p^2 .
 \tag{5}
$$

It measures the mean squared deviation of the observed law from equilibrium over the **whole orbit**.
In terms of label probabilities $q_{k,i}$ each summand is $\sum_i(q_{k,i}-p_i)^2/p_i$.
This is rational for rational inputs.
Time evolution cyclically reindexes the terms.
Using a multiple of the period gives the same average.
The invariant vanishes exactly when every observed time has its equilibrium law.

It does not detect deviations forever hidden from this sensor.

**Theorem C3.** The following are equivalent.

1. $\mathcal A_\Pi$ is determined by $L^*\rho$ alone for **every** initial probability law on the slice. It is enough to require this on rational laws.
2. The single observed marginal suffices to compute every future and past marginal, hence every functional of the observed law trajectory.

3. The first pass $x\mapsto\Pi x$ retains enough information for the second target $x\mapsto\Pi Tx$. Equivalently $\Pi T=\bar T\Pi$ on the slice.
4. With a visible cyclic time coordinate, the conserved label $I_\Pi(x,t)=\Pi T^{-t}x$ can be reconstructed for every state from $(\Pi x,t)$ under $(x,t)\mapsto(Tx,t+1\bmod m)$.

Equivalently $B=0$ and the two defects of C1 vanish. This is an information test on the inputs and targets of two passes. The norm test on the ordered two-pass matrix in C2 addresses a separate question.

**Proof.** Under 3 the quotient permutes labels and preserves $p$. The observed laws are transported by its powers in either time direction, proving 2, and (5) reduces to $\|L^*(\rho-1)\|_p^2$. Thus 2 gives 1. For the converse, suppose a fiber splits. Choose an indicator $f$ with $Bf\ne0$ by (2). Take
$$
 \rho_0=1,\qquad \rho_1=1+Bf .
$$

These are rational densities because $Bf=f(\Pi Tx)-(Pf)(\Pi x)$ lies in $[-1,1]$ and $L^*Bf=0$. Their current observed laws coincide. At the next step the second deviation is
$$
 L^*W^{-1}Bf=B^*Bf=D_Rf\ne0
$$

by (1) and $\langle f,D_R f\rangle=\|Bf\|^2$.
Thus (5) is positive for $\rho_1$ and zero for $\rho_0$.
The failure already occurs arbitrarily near equilibrium by multiplying the perturbation by a small positive rational.
This proves 1 implies 3.
For 4 the label is well defined and conserved by cancellation of the time step.
Under 3 its decoder is $\bar T^{-t}\Pi x$.

Conversely at $t=-1\bmod m$ the decoder supplies $\Pi Tx$, proving 3.

For the prefix examples at $R=1,2$, take $\rho_1=1+(-1)^{x_{R+1}}$ with bits indexed starting at 1. The bias rotates through the first three positions, contributing one exactly when visible and zero otherwise. Thus the two averages are $1/3,2/3$ respectively, despite present marginal $p$. At $R=3$ the observer can evaluate (5) and the conserved clock label without seeing $d$.

### Static invariants and the limits of an unqualified equivalence

For **any** target $G$, the existence of a decoder $G=g\Pi$ is equivalent to constancy of $G$ on each fiber. Necessity follows by substitution. For sufficiency assign $g(i)$ the common value there. Applying this twice shows that the joint target $(G(x),\Pi Tx)$ is recoverable iff $G$ is fiber-constant **and** the quotient commutes. If $G$ is conserved, the descended $g$ is then conserved by $\bar T$.

All conserved scalars on the original state space are simultaneously recoverable iff every fiber is contained in one $T$-orbit. Indeed conserved functions are constant on cycles, and a cycle indicator separates any two different cycles. This criterion has no automatic equivalence with commutation.

* At prefix length 3 the quotient commutes but the conserved bit $d$ is hidden. Even the identity on two states with one label hides the state indicator.
* Observing $(a,d)$ recovers $d$ exactly, yet the next label depends on the missing $b$. In the three-cycle below **every** conserved scalar is constant and hence recoverable despite a split.

Accordingly the invariant in (5) is an explicitly specified conserved functional of laws. Its universality is over input laws. Statement 4 gives a pointwise alternative with the phase recorded. Neither statement licenses the unrestricted scalar biconditional.

### Smallest false appearance of production

Use three equiprobable states with $T=(0\ 1\ 2)$ in cycle notation and $\Pi=(0,0,1)$ in state order. The two states in the first fiber have different successors. Direct counting yields
$$
 J=\tfrac13\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 P=\begin{pmatrix}1/2&1/2\\1&0\end{pmatrix},\qquad
 H_{\rm app}=\Delta_{\rm rev}=1/3 .
$$

The microscopic law is stationary and $J$ is symmetric. Thus the apparent entropy per predicted transition here coexists with zero net current. A split requires a fiber of size at least two and another label, so three states are minimal.

If a directed current is also required, define $C_{\rm flow}=\frac12\sum_{ij}|J_{ij}-J_{ji}|$.
On a uniform four-cycle labeled $(0,0,1,2)$ the four edges $00,01,12,20$ each weigh $1/4$.
The two defects are $1/4$ and $C_{\rm flow}=3/4$.
Two labels force symmetric flow by equality of row and column masses, so three labels plus a split require at least four states.

This current tests directional imbalance, distinct from deterministic reversibility and from thermodynamic heat production.

## Verification and scope

`verify_continuum_synthesis.py` evaluates the witnesses, both sign strings, full shifted forms and negative controls. Its mathematical tests have no dependency on the local reference tree. The finite enumeration supplements the universal arguments. [The operational sieve](RECURSIVE_WHY_PEEL_CONTINUUM_SYNTHESIS.md) lists the changes that would invalidate each inference.

**NO_FORCED_LINK.** These are finite permutation, conditional expectation and prescribed linear transport results. There is no derivation of physical microscopic determinism, a thermodynamic arrow, cosmology, a gravitational action or quantum gravity. The model supplies no continuum limit, global 3D Navier-Stokes regularity or blowup criterion, or spacetime stability result.
