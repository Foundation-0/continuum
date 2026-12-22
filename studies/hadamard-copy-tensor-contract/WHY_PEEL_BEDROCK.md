# What survives the Hadamard test

## Verdict

**The exact common operation is to copy a label, tensor its features and then contract.** An aggregate can lose the information needed to do this. The labels, the contraction and the positive cone are extra data. No single law of emergence follows from the occurrence of a square.

Three checks decide the case.

* The regular heptagon supplies the upper cubic. The positive integer example supplies the defect $261387886$. They have different spectra and different lift ranks.
* The first permanent completely positive power is **3** for the integer example and **2** for the five-row block. For the integer example even the best positive diagonal scaling first gives diagonal dominance at **73**. The usual even-power correlation test first succeeds at **120**.
* A rational path joins the examples inside the doubly nonnegative cone outside complete positivity. Its two strict regimes have **different endpoints**. There is an interval on which neither definition applies.

The proofs below use ordered matrix pairs, $\langle U,V\rangle=\sum_{ij}U_{ij}V_{ij}$ and $G_k=G^{\circ k}$ for positive integers $k$. Ordinary powers are written $G^k$.

## Why 1. What forces the poles?

### The spectral part

Let $S$ be real symmetric positive semidefinite of order three and trace one. Write its ordered eigenvalues as $s_1\ge s_2\ge s_3$. Set
$$
 E=(1-\operatorname{tr}S^2)/2,\qquad F=\det S,\qquad
 r^2=1-3E,\qquad H=D_3=\det(3S-I)=27F-9E+2.
$$
The pencil is $z^3-z^2+Ez-F$. Translating and scaling by $y=3z-1$ gives $y^3-3r^2y-H$. Expanding the squared root differences gives
$$
 \Delta_3=\prod_{i<j}(s_i-s_j)^2
 =E^2-4E^3-4F+18EF-27F^2
 =\frac{4r^6-H^2}{27}.
$$
Thus $\Delta_3$ tests multiplicity and $H$ tests whether $1/3$ is an eigenvalue. They coincide at zero only for $I/3$. The exact image is
$$
 0\le E\le1/3,\qquad
 \max(0,1-3r^2-2r^3)\le 27F\le1-3r^2+2r^3 .
$$
Indeed the discriminant forces three real roots counting multiplicities. A nonreal conjugate pair would give negative discriminant. The polynomial is strictly negative for $z<0$. Taking the roots as diagonal entries proves sufficiency. Necessity follows from the identities and $\sum s_i^2\ge1/3$.

For $r>0$ put $\tau=H/(2r^3)$. Equality $|\tau|=1$ holds precisely for a double root. Solving the repeated-root equation gives the unordered spectrum
$$
 ((1-\sigma r)/3,(1-\sigma r)/3,(1+2\sigma r)/3),\qquad \sigma=\tau=\pm1.
$$
The minus sign requires $r\le1/2$. The apex has undefined $\tau$. The ordered spectral chamber has a third edge, $F=0$ for $0\le E\le1/4$. For example $(2/3,1/3,0)$ has $H=0$ and $\Delta_3=4/729$. The curved image in $(E,F)$ is not itself an eigenvalue simplex.

### The terminal network part

Order the corners cyclically. Let $h,v,d$ denote weights on the matchings $01|23,03|12,02|13$. On the constant complement the orthonormal Walsh vectors $(++--),(+-+-),(+--+)$ divided by two diagonalize the reduced Laplacian with eigenvalues
$$
 2(v+d),\quad 2(h+v),\quad 2(h+d).
$$
Use their reciprocals normalized by their sum as coordinates $s$ of the trace-one inverse. In these coordinates normalized resistance is $\sum_i s_i(b_i(x)-b_i(y))^2$ for Walsh vectors $b_i$. The three pair sums are $2(1-s_i)$. Largest minus second largest is $\Delta_4=2(s_2-s_3)$ after decreasing sort. This formula uses the specified terminal basis. For a general inverse with cross terms the pair sums use **diagonal entries** in that basis, which need not be eigenvalues.

**Unit bars.** Retain old edges and add a three-spoke star in each triangle. Eliminating a star of equal weight $w$ adds $w/3$ to each side. In reverse elimination an interior edge has two incident triangles, so the spoke scale after $k$ levels is $z=(5/3)^k$. A free rim edge gains only one increment per step, giving $1+\sum_{j<k}(5/3)^j/3=(z+1)/2$. Removing the four-spoke centre adds $z/4$ to each corner pair. Thus
$$
 (h,v,d)=\tfrac14(3z+2,3z+2,z),\qquad
 s=\frac{(3z+2,2z+1,3z+2)}{8z+5}.
$$
The equal transverse responses are greater than the alternating response. Hence $r=(z+1)/(8z+5)$, $\tau=-1$, $H=-2r^3$ and $\Delta_4=2r$. The derivative in $z$ is $-3/(8z+5)^2$ for $r$. It decreases to $1/8$, so $H\to-1/256$ and $\Delta_4\to1/4$ from above. Any interior face point with this incidence and weighting works. The inradius never enters the recurrence.

**Cotangent weights.** This is a model change. A unit-bar rectangle with the same incidence would stay on the square curve. In the rectangle of sides $a,1$ put $t=a^2\ge1$. Half the opposite cotangent, computed by dot product over twice the absolute planar determinant, gives alternating rim weights $\pm(t-1)/(4a)$ and equal full spokes $(t+1)/(2a)$. Hub elimination adds $(t+1)/(8a)$ per pair. Up to exchanging the axes,
$$
 (h,v,d)=\frac{(3-t,3t-1,t+1)}{8a},\quad
 P=t^2+4t+1,\qquad s=\frac{(t+1,2t,t(t+1))}{P}.
$$
For $t>3$ one reduced weight is negative. The three Laplacian modes remain positive. At $t=1$ the rim vanishes before elimination. This equal-spoke $K_{1,4}$ has $S=I/3$, $H=\Delta_4=0$. For $t>1$,
$$
 H=\frac{(t-1)^4(t+2)(2t+1)}{P^3},\qquad
 \Delta_3=\frac{t^2(t-1)^6(t+1)^2}{P^6},\qquad
 \Delta_4=\frac{2(t-1)}P .
$$
All three are positive and $F>0$. This traces one curve through the positive interior. It does not cover a two-dimensional chamber.

### The upper pole and the source of the integer

For $v_j=(\cos(2\pi j/7),\sin(2\pi j/7),1)$ the first two nonconstant root sums vanish. Thus $T=\sum v_jv_j^\top=\operatorname{diag}(7/2,7/2,7)$. The chosen height makes the axial mode larger. Rotational symmetry alone only forces a pair. The normalized $S$ has spectrum $(1/2,1/4,1/4)$, $E=5/16$, $F=H=1/32$, $r=1/4$, $\tau=1$. These opposite signs describe **directions** in the centered spectrum. The two examples have different radii. No polar-cone equivalence follows.

For completeness, put $x=2\cos(2\pi/7)>1$. Pairing seventh roots gives $x^3+x^2-2x-1=0$. The cubic is increasing for $x\ge1$, with opposite signs at $56/45,5/4$. The Gram is strictly positive. The cycle keeps fraction $\rho=14(1+x/2)^2/(147/2)=(2+x)^2/21>1/2$ of the squared Gram mass. For $\omega=2m+b$, $b=0,1$, join $m$ cycles and $b$ independent layers with rows scaled by $1/\sqrt2$ on the latter. All cross edges are kept. The clique number is $\omega$ and the new operator is $(m+b/2)T$. In units of $147/2$ the total mass is $\omega^2/4$ and the loss $m(1-\rho)+b/4$. The retained fraction exceeds $1-1/\omega$ by $4m(\rho-1/2)/\omega^2$ at every requested width.

For the weighted masked adjacency $A$ and its Gram $G$, $\langle A,G\rangle=\|A\|_F^2$. If $Q$ spans $\operatorname{im}G$ orthonormally, this is at most $\|A_+Q\|_F\|G\|_F$ by spectral positivity and Cauchy-Schwarz. The first squared norm is at most the sum of the three largest squared positive parts. Thus the mass fraction lower bounds that spectral ratio.

The separate nine-row integer frame has $H>0$, $\Delta_3>0$ and
$$
 (E,F)=\left(\frac{9548263505029}{40205516371524},
 \frac{44779306286529041}{7081511514146241438}\right).
$$
It supplies the exact defect below. Its smallest Gram entry is $54$. There is no limiting argument that puts this seed on the heptagon arc.

### The Maxwell check

At a nonsite equilibrium of $\sum q_i/\|p_i-x\|$, put $v_i=p_i-x$, $u_i=v_i/\|v_i\|$, $\kappa=\sum q_i/\|v_i\|^3$, $\mu_i=q_i/(\kappa\|v_i\|^3)$. Differentiation gives $\sum\mu_i v_i=0$ and Hessian $\kappa(3S-I)$ for $S=\sum\mu_i u_i u_i^\top$. Three noncollinear positive sites confine equilibria to their plane, hence $F=0$. The planar determinant vanishes at $9E=2$, precisely the **simple** spectrum $(2/3,1/3,0)$ above.

The reported improvement from six to four concerns a bound on the total count. The simple three-cusp image gives at most one regular planar minimum by degree on the minimum disk. Index $-2$ then gives $2+2m$ regular equilibria for $m$ minima away from the caustic. The source treats the fold and cusp separately with totals three and two. Convexity, turning, local indices and global injectivity are additional inputs. A discriminant identity cannot supply them.

## Why 2. Which operation loses the distinction?

A row matrix $V$ gives $T=V^\top V$ and $G=VV^\top$. Write $S=T/\operatorname{tr}T=\sum_i w_i u_i u_i^\top$ using squared row masses and unit directions. The two large products share nonzero eigenvalues. The full labelled $G$ determines the rows up to isometry of their spans. Pooling into $T$ forgets the individual summands. Passing from completely positive (CP) to doubly nonnegative (DNN) is yet another operation, a relaxation of a factor constraint. A linear test on $G$ can also simply choose the wrong functional.

For an exact rational collision take
$$
 Y=\begin{pmatrix}1&0&0\\1&1&-1\\0&1&0\\0&1&1\\1&0&1\end{pmatrix}.
$$
Pad by three zero rows. The eight nonnegative rows $e_1+e_2,e_1,e_1,e_2,e_2,e_3,e_3,e_3$ give exactly the same $T$ with diagonal $3,3,3$ and only off-diagonal pair $T_{12}=T_{21}=1$ in one-based coordinates. One labelled Gram is CP and the other fails the Horn test below. Both spectra are $(4,3,2)/9$, including a simple $1/3$.

Even equal positive masses do not resolve the ambiguity. Rotate the unit heptagon frame to axis $e=(1,1,1)/\sqrt3$. Compare seven unit rows consisting of $e$ and two copies each of
$$
 \sqrt{5/12}\,e+\sqrt{7/12}\,z_i,\qquad z_i=\sqrt{3/2}(e_i-e/\sqrt3).
$$
Their smallest coordinate is $\sqrt{5/36}-\sqrt{7/72}>0$. Since $\sum z_i=0$ and $\sum z_i z_i^\top=3(I-ee^\top)/2$, both moments are $(I+ee^\top)/4$. The nonnegative rows obey every triangle-free CP price bound. The heptagon violates one.

For the label set $I$, let $D e_i=e_i\otimes e_i$ on the free coordinate space. Then
$$
 D^\top(G\otimes G)D=G_2,\qquad (G_2)_{ij}
 =\langle v_i\otimes v_i,v_j\otimes v_j\rangle .
$$
This is degree two in $G$ and degree four in the rows. For rank $r_0$, its rank equals the span dimension of the symmetric tensors, at most $r_0(r_0+1)/2$. In dimension three the rank is six exactly when no nonzero quadratic form vanishes on all rows. The integer example attains six by rational elimination. The heptagon obeys $x^2+y^2=z^2$. Squaring $1+\cos\theta$ gives Fourier coefficients $3/2,1,1/4$ at frequencies $0,\pm1,\pm2$, respectively. The rank is five, unchanged by the proportional copies. The five-row example also has rank five after lifting.

The support of a nonnegative matrix is unchanged by squaring. On nonnegative entries the square even has a unique entrywise inverse. Its benefit here is a change of linear test class. It cannot reconstruct labels already summed away.

## Why 3. Which way does the witness move?

### A fixed test and two different certificates

Use $\mathrm{DNN}_n=\{G\succeq0,\ G_{ij}\ge0\}$ and $\mathrm{CP}_n=\{\sum_a y_a y_a^\top:y_a\ge0\}$. Both cones are closed under Schur products by tensoring Gram factors. For CP use nonnegative factors. If a simple mask $A$ has clique number $q$, then $W=(q-1)J-qA$ is copositive. For fixed total nonnegative mass, transfer the mass of any two nonadjacent occupied vertices to the one with larger neighbor sum. The edge objective cannot fall. On the remaining clique, $\sum x_i^2\ge(\sum x_i)^2/q$ proves the bound. Summing the resulting inequality over CP columns proves $\langle W,C\rangle\ge0$ for all CP $C$.

For an arbitrary fixed copositive $W$ split the signed price into
$$
 P_j=\sum W_{ab}^+ G_{ab}^j,\quad N_j=\sum W_{ab}^- G_{ab}^j,\quad
 R=P_1/N_1,\quad m_+=P_2/P_1,\quad m_-=N_2/N_1 ,
$$
where $W^\pm=\max(\pm W,0)$ entrywise. If either initial mass vanishes a strict reversal is impossible. Otherwise the two prices are $N_1(R-1)$ and $N_1(Rm_+-m_-)$. Thus exposure occurs **iff** $1<R<m_-/m_+$. Negative to positive reversal occurs **iff** $m_-/m_+<R<1$. These are weighted means of **entries**, biased by one power on each support. Neither rank nor zero pattern fixes them.

For full healing one needs $R<1$ and a CP certificate for $G_2$. A nonnegative second price alone cannot decide this. For example $G$ of the integer seed has a positive first price yet fails CP. An exact general test for $Z Z^\top$ with $Z$ of full column rank $r_0$ is
$$
 I_{r_0}=\sum_\ell y_\ell y_\ell^\top,\qquad Zy_\ell\ge0 .
$$
Indeed a nonnegative Gram factor has the same column space as $Z$. A left inverse gives this identity. Conversely the columns $Zy_\ell$ factor the matrix. Apply it to a minimal Gram factor of the lifted rows. Linear dependence elimination among the symmetric outer products bounds the required number by $r_0(r_0+1)/2$. This describes the actual cone condition, even for a zero price.

**Integer seed.** Now reserve $G$ for the nine-row Gram and $W=2J-3A$ for its binary mask. The verifier checks every candidate triangle and four-clique as needed to establish $\omega=3$. The two total and retained masses are
$$
 (28519976,18790054),\qquad (D,N)=(21108989361466,14072746703606).
$$
Thus $\langle W,G\rangle=669790$ and with $L=D-N=7036242657860$,
$$
 \langle W,G_2\rangle=2D-3N=-(D-3L)=-261387886 .
$$
The match is an identity on the same rows and mask. Complete positivity of $G$ would imply that of $G_2$, so both fail CP. The blind witness does not establish a blind dual cone.

**Five-row block.** Write $B=YY^\top$, $H_5=J-2A(C_5)$. The normalized grouped block is $B/19$. Unscaled, $B$ has cycle edges of weight one, zeros on chords and diagonal $(1,3,1,2,2)$. Its prices are $9-10=-1$ and $19-10=9$. Each CP factor on this support can occupy at most an edge, since a zero forbids joint support. Here is a complete edge certificate. With $u=(0,0,0,1,1)^\top$ and
$$
 \mathcal V=\{(1,2,0,0,0),(0,2,1,0,0),(0,0,1,2,0),(1,0,0,0,2)\},
$$
$$
 B_2=\operatorname{diag}(0,5,0,1,1)+uu^\top+\tfrac12\sum_{v\in\mathcal V}vv^\top .
$$
The zero chords keep this square on the boundary of the full CP cone. Normalization divides the two prices by $19$ and $19^2$, respectively.

### Exact factorization lemma for the integer seed

**Claim.** $G_3,G_4,G_5$ and $G_3+200G_2$ all admit nonnegative rank-one expansions with rational positive multipliers. The following short certificate specifies every column without printing large fractions.

Use the zero-based source order. Put
$$
 I=(0,2,5,6),\quad J'=(4,3,1,7,8),\qquad
 d=(2,1,2,3,5,11,11,3,5).
$$
Start with any claimed matrix $M$. For each of the 20 pairs $i\in I,j\in J'$ subtract
$$
 \frac{M_{ij}}{d_i d_j}(d_j e_i+d_i e_j)(d_j e_i+d_i e_j)^\top .
$$
This removes just that cross entry and its transpose, paying $M_{ij}d_j/d_i$ and $M_{ij}d_i/d_j$ from the diagonals. For the residual $R$, visit $I$ then $J'$ in the displayed orders. At pivot $i$ subtract $R_{\cdot i}R_{\cdot i}^\top/R_{ii}$ using the current column. The verifier `certify_cp` checks each column is nonnegative, each divisor positive, zero final residual and exact reconstruction. All four inputs pass the same 29 steps. This is finite rational evidence with a checkable factorization rule. Dropping the weights to all ones fails on $G_3$. No optimality of the weights or the coefficient 200 is needed.

### Rational path theorem

Take $s\ge0$ and consider
$$
 Z(s)=(G+sG_2)\oplus s^2B,\qquad U=W\oplus H_5 .
$$
Divide $Z(s)$ by $1+s^2$ for a continuous path with endpoint $0\oplus B$ at infinity. Positive scaling leaves all signs and memberships unchanged. This construction changes order and rank relative to the individual inputs. Its purpose is to give exact switching conditions. For every $s>0$ the principal block $s^2B$ obstructs CP, and at zero $G$ does. All matrices are DNN.

Let $a=669790$, $b=261387886$, $c=451171832020849126$, $d'=1578632936319371938385906$. The latter two are the checked prices of $G_3,G_4$. Before normalization the prices are
$$
 p(s)=a-bs-s^2,\qquad q(s)=-b+2cs+d's^2+9s^4 .
$$
They are strictly decreasing and strictly increasing, respectively. Their unique positive zeros $\alpha$ for $p$ and $\beta$ for $q$ satisfy
$$
 2/10^{10}<\beta<3/10^{10}<1/400<\alpha<1/390 .
$$
The verifier uses exact endpoint signs. For $s\ge1/400$ the square of the first block is
$$
 \tfrac1{200}(G_3+200G_2)+(2s-1/200)G_3+s^2G_4\in\mathrm{CP}.
$$
The other square is $s^4 B_2\in\mathrm{CP}$. Thus the full classification under the question's strict definitions is

| Parameter | Linear price | Square price | Result |
|---|---|---|---|
| $0\le s<\beta$ | positive | negative | Exposing |
| $\beta\le s\le\alpha$ | nonnegative | nonnegative | Neither |
| $s>\alpha$, including the normalized limit | negative | positive | Healing |

This is a path inside $\mathrm{DNN}\setminus\mathrm{CP}$ with one fixed dual. The cross term $2sG_3$ is essential to the stated certificate. Even the nine-row pencil alone has the same two regimes with the $-s^2$ and $9s^4$ price contributions deleted and roots recomputed. Its cone membership between regimes is not assumed. The path theorem does not locate the first CP square inside the interval $[\beta,1/400)$.

### Permanent powers and fixed points

**Theorem.** Every finite real DNN matrix has a finite first permanent CP exponent $k^*$, defined as the least $k\ge1$ with every integer power $j\ge k$ CP. No strict inequality on its entries is required.

Delete zero diagonals, whose rows vanish by PSD. Normalize by $C_{ij}=G_{ij}/\sqrt{G_{ii}G_{jj}}$. Each $G_k$ is a positive diagonal congruence of $C_k$. Scores against a fixed dual need not survive this change. Cauchy-Schwarz gives $0\le C_{ij}\le1$, with equality at one exactly for identical unit rays. Collapse each such class to one representative. Deleting clones preserves CP by taking principal submatrices and restoring them preserves CP by copying factor rows. All off-diagonal entries in the quotient are now strictly below one.

On this quotient take the first positive $m$ satisfying
$$
 \max_i\sum_{j\ne i}\left(\frac{G_{ij}^2}{G_{ii}G_{jj}}\right)^m\le1 .
$$
It exists by geometric decay. For rational input this test uses rational numbers only. Every integer $k\ge2m$ gives a diagonally dominant $C_k$. A symmetric nonnegative diagonally dominant matrix is CP by subtracting $a_{ij}(e_i+e_j)(e_i+e_j)^\top$ once per unordered pair and keeping the nonnegative diagonal remainder. If the input itself is diagonally dominant then $k^*=1$, since $\sum_{j\ne i}G_{ij}^k\le(\sum_{j\ne i}G_{ij})^k$. A strict row maximum gives the same row-sum test with ratios $G_{ij}/G_{ii}$. A single global maximum is unnecessary.

For a sharper exact threshold define $K$ as the least positive $k$ on the quotient for which
$$
 M_k=2\operatorname{diag}(G_k)-G_k\succeq0 ,
$$
where $\operatorname{diag}$ retains only the diagonal. After correlation scaling this is $I-N_k$ with $N_k$ the nonnegative off-diagonal part of $C_k$. The maximum Rayleigh quotient of $N_k$ can use an entrywise absolute vector. It decreases weakly with $k$. On each connected support component a nonnegative maximizing eigenvector is positive, since a zero propagates along edges. Thus $I-N_k\succeq0$ gives $N_k v\le v$ for $v>0$. Scaling $C_k$ on both sides by $\operatorname{diag}(v)$ gives diagonal dominance. Conversely such a scaling gives PSD of the scaled comparison matrix by the sum of edge differences squared. This proves $K$ is the **exact scaled diagonal dominance threshold**. It is testable with rational symmetric elimination on $M_k$.

On triangle-free support it equals $k^*$. Every CP column has clique support of size at most two. Changing one sign on each two-entry column makes the comparison matrix a sum of PSD outer products. In general the exact finite formula is
$$
 k^*=1+\max\big(\{0\}\cup\{1\le j<K:\ \nexists\, X\in\mathbb R_+^{n\times n(n+1)/2},\ XX^\top=G_j\}\big)
$$
with $n$ the quotient order. The column bound follows by eliminating linear dependencies as above. This is a finite real polynomial feasibility criterion with rational coefficients for rational data. It does not assume rational CP factors or cheap feasibility. Empty input has $k^*=1$.

For $B$, $K=k^*=2$. The normalized off-diagonal sums at power two are $(5/6,2/3,5/6,3/4,3/4)$. For $G$, the even normalized test gives $120$, and $M_{72}$ fails while $M_{73}$ passes. Yet $k^*=3$ exactly. Powers $3,4,5$ have the common certificate above. Induct by multiplying entrywise by $G_3$ and use the negative price at power two for sharpness. In fact every power of $Z(s)$ from three onward is CP by binomial expansion of its first block. Its $k^*$ is three in the exposing regime and two in the healing regime.

Finally $C_k$ converges to the indicator matrix of equality of rays, a direct sum of all-ones blocks. Including zero rows gives precisely the DNN fixed points of entrywise squaring up to permutation, since idempotent scalar entries are zero or one. Raw powers may diverge when a diagonal exceeds one. With all diagonals at most one, only entries equal to one persist. The CP tail does not require a finite raw limit.

## Why 4. Why sector conditioning before squaring strictly beats pooled lifts

### The exact strictness test

Give sector $a$ probability $w_a>0$, mass $m_a>0$ and column $v_a$. Write $u_a=v_a/m_a$, $M=\sum w_a m_a$, $v=\sum w_a v_a$ and $\bar u=v/M$. The Schur complement of the scalar corner in a block with first row $(m_a,v_a^\top)$ requires its lower block to dominate $v_av_a^\top/m_a$. Averaging these requirements costs more than taking the Schur complement after pooling. Expanding the centered products gives the exact gap
$$
 C=\sum_a w_a\frac{v_av_a^\top}{m_a}-\frac{vv^\top}{M}
  =\sum_a w_a m_a(u_a-\bar u)(u_a-\bar u)^\top\succeq0 .
$$
Equality holds precisely when all normalized columns agree. A direction $h$ sees a strict gain iff $h^\top u_a$ varies. Positive definiteness requires the centered columns to span the whole space.

For equal probabilities, masses $(1,2)$ and columns $(1,0)^\top,(0,2)^\top$, the mean is $(1,2)^\top/3$ and
$$
 C=\tfrac13(1,-1)^\top(1,-1).
$$
The sum direction misses the entire gap. Replacing the columns by $(1,1)^\top,(2,2)^\top$ gives equality. For a pooled false positive take equal weights on
$$
 \begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 \begin{pmatrix}1&-1\\-1&0\end{pmatrix}.
$$
Each determinant is $-1$. The average is $\operatorname{diag}(1,0)\succeq0$. Keeping the sectors therefore gives a strictly stronger feasibility test. A routed gate can retain this distinction, but its output must still read a direction that varies.

### What the Clebsch cut gains

Use the 16 four-bit words with adjacency given by XOR differences $1,2,4,8,15$. Price a cut by the number of monochromatic unordered edges divided by $16^2$. Three different experiments give
$$
 \underbrace{215/4096}_{\text{best common rule on four independent roots}}
 >\underbrace{3/64}_{\text{parity mixture}}
 >\underbrace{1/32}_{\text{induced matching rule}} .
$$

* For a fixed edge, one uniform root gives endpoint adjacency bits $10,01,00$ with counts $5,5,6$ by triangle freedom. Thus disjoint four-bit masks $i,j$ occur with multiplicity $5^t6^{4-t}$ for $t=|i\cup j|$. Minimize the sum of these weights over pairs with the same Boolean output. Fixing the output at zero leaves $2^{15}$ rules. Multiplication by $40/16^6$ gives the first price.
* Parities on masks $7,1$ leave $8,24$ monochromatic edges. With probabilities $3/4,1/4$ their mean price is $3/64$ and $\operatorname{Var}=(3/4)(1/4)(2/32)^2=3/4096$. A variance test detects this mixture. The single cut encoded by hexadecimal $18\mathrm{e}7$ still costs $12/256=3/64$ with zero price variance.
* Condition the four ordered roots on inducing just edges $03,12$, a copy of $2K_2$. Separate vertices seeing exactly two roots from all others. Every one of the 480 qualifying tuples leaves eight monochromatic edges. This is optimal even among arbitrary cuts. The least adjacency eigenvalue is $-3$, so a sign vector $z$ leaves $(80+z^\top A z)/4\ge(80-48)/4=8$.

The common rule averaged away the edges among roots. Conditioning uses that extra information. The middle price is a benchmark for comparison, not the optimum of the independent-root problem.

### Witt selectors and cancellation

Here the comparison is of weighted degrees over $\mathbb F_p$. Take $p=5,7$, $q=p^m$. For a unit exponent $k$, let $X_i$ be coordinate $i$ of the Witt power $(1,z_1,\ldots,z_m)^k$ raised to $p^{m-i}$. The verifier solves the integral ghost equations in order, dividing by $p^i$ before reducing modulo $p$. Give $z_i$ weight $p^i$ and write $L_k$ for the largest surviving monomial weight. Form
$$
 S_{\rm sel}=\prod_{t=2}^{p-1}\left(X_2-\frac{t-1}{2t}X_1^2\right).
$$
The selector has weight $2(p-2)q$ on $k\equiv1\pmod p$. On each other unit residue exactly one factor loses $q$. Indeed the leading quadratic coefficients in $X_2$ and $X_1^2$ are $\binom{k}{2}$ and $k^2$, and the surviving linear term has weight $q$.

Write $A$ for the selector power in the table and $F=AH$ in normalized coordinates. The verifier takes maxima $L$ separately for $A,F$ over $k=1,\ldots,p-1$ and $k=1+jp$ for $1\le j<p$. The effective exponent increment includes the base degree increment $bq$.

| $(m,b)$ | $A$ | $H$ | $L(A)/q$ | $(L(F)-L(A))/q$ | $e(F)-e(A)$ |
|---|---|---|---|---|---|
| $(4,1)$ | $S_{\rm sel}^2$ | $3X_4+X_1X_3$ | $4(p-2)$ | $2$ | $3q$ |
| $(3,p)$ | $S_{\rm sel}^{p+1}$ | $X_3^p-X_1^{2(p-1)}X_3$ | $2(p-2)(p+1)$ | $2p-1$ | $(3p-1)q$ |

On the selected residue the possible leading coefficients of $X_3,X_4$ are $j/2,-j/6$ for $k=1+jp$. They cancel in the first combination. In the second, Frobenius fixes $j/2$, so the weight $2pq$ cancels. Off that residue the respective ceilings $4q,3pq$ lose $2q,(p+1)q$ from the selector. The checked maxima attain the resulting bounds. This gives $3q<4q$ and $(3p-1)q<3pq$ in the two tests. The shared step is retaining the residue until after multiplication. The argument uses cancellation in a field and needs no order or covariance.

## Why 5. Exact Coordinate-Free Bedrock & Where It Stops

### Copy, tensor, contract

Let $I$ be a finite set, $L=K[I]$ its free vector space, $f:L\to U$, $g:L\to V$ feature maps and $c:U\otimes V\to W$ a linear contraction. The diagram is
$$
 L\xrightarrow{\ D_I\ }L\otimes L
 \xrightarrow{\ f\otimes g\ }U\otimes V
 \xrightarrow{\ c\ }W,\qquad
 e_i\longmapsto e_i\otimes e_i\longmapsto f_i\otimes g_i
 \longmapsto c(f_i\otimes g_i).
$$
Copying is canonical for labels. For any set map with linear extension $T$, $D_J T=(T\otimes T)D_I$. On arbitrary vectors $D_I$ extends linearly, whereas $x\mapsto x\otimes x$ is quadratic. This distinction locates the extra structure.

Taking the tensor product pairing on real feature spaces gives Gram $D_I^\top(G_f\otimes G_g)D_I$. Equal features land in the symmetric square. In the other direction $D_I^\top$ extracts matching coordinates from two channels. Both uses require a specified identification of the labels.

### What a gate can express

For $a=W_1x,b=W_2x$ in the same six channels, $D_I^\top(a\otimes b)=a\odot b$. Choosing the two coordinate projections in each channel gives
$$
 \phi(x)=(x_1^2,x_2^2,x_3^2,x_1x_2,x_1x_3,x_2x_3).
$$
The probes $e_i$ and $e_i+e_j$ for $i<j$ have rank three. Subtract the two singleton outputs from each pair output to isolate each mixed coordinate. The lifted rank is six. Adding the origin, the evaluation matrix with columns $1,x_1,x_2,x_3,x_1x_2$ has rank five. An affine function agreeing with the product at zero and all three singletons would vanish at $e_1+e_2$, where the product is one.

The symmetric matrix $xx^\top$ counts each off-diagonal entry twice in the Frobenius pairing. Thus
$$
 \langle x,y\rangle^2=\phi(x)^\top
 \operatorname{diag}(1,1,1,2,2,2)\phi(y).
$$
Rectification permits $t^2=\max(t,0)^2+\max(-t,0)^2$. For $f(t)=\operatorname{softmax}(t,0)_1$, the equation $f'=f-f^2$ with $f(0)=1/2$ gives
$$
 f(t)=\tfrac12+\tfrac14t-\tfrac1{48}t^3+O(t^4).
$$
The cubic coefficient $-1/48$ rules out a quadratic readout of the original scalar input. Boundedness on the real line and nonconstancy rule out every finite polynomial. A bilinear attention score alone gives no such formula for the normalized weights.

### The transpose residual

Identify $K^M\otimes K^M$ with matrices in row order. Swap acts by $X\mapsto X^\top$ and $P\otimes Q^\top$ by $X\mapsto PXQ$. For arbitrary square $P,Q$,
$$
 \operatorname{rank}(\mathrm{SWAP}_M-P\otimes Q^\top)\ge\binom M2 .
$$
Indeed choose invertible $U,V$ with $V^{-1}PU=J=\operatorname{diag}(I_r,0)$ by row and column reduction. Substituting $X=UYV^\top$ in the kernel equation gives $Y^\top=JY(V^\top Q U^{-\top})$. Given the upper triangle including the diagonal, process rows $i$ in order. For each $h<i$, row $h$ of the equation has already determined $Y_{ih}$. Together with the given upper triangle this supplies all of row $i$. Row $i$ of the equation now determines $Y_{ji}$ for every $j>i$. Thus at most $M(M+1)/2$ entries are free. Equality holds for $P=Q=I$ since the image consists of alternating matrices.

For the tensor comparison take $M=m^N$ and flatten along $03|12$. The target pairing $02|13$ gives swap. Expand the source with one choice of $01|23$ or $03|12$ in each factor. The pure $01|23$ term remains a single Kronecker product under separate linear maps on the four legs. Each other term with $j$ choices of $01|23$ has flattening rank at most $m^{2j}$, since the two single-factor ranks are $m^2$ and one. Local maps cannot increase them. The entire residual therefore has budget
$$
 B_N=\sum_{j=0}^{N-1}\binom Nj m^{2j}=(m^2+1)^N-m^{2N}.
$$

| $m=3$ | $M$ | Required rank $\binom M2$ | Available $B_N$ | Shortfall |
|---|---|---|---|---|
| $N=2$ | $9$ | $36$ | $19$ | $17$ |
| $N=3$ | $27$ | $351$ | $271$ | $80$ |

Thus $36>19$ and $351>271$ rule out both restrictions. For $x=m^2\ge9$ twice the shortfall at $N=2$ is $x^2-5x-2>0$. At $N=3$ it is $x^3-6x^2-6x-2-m^3$. Using $3m^3\le x^2$ and $y=x-9$, three times this last expression is at least $480+369y+62y^2+3y^3>0$. The comparison counts all mixed terms against the residual. It gives no bound of the same form for an arbitrary sum of several unrestricted Kronecker products.

## Brutal T1-T4 False-Bedrock Sieve

### T1. Selection bias and tool artifacts

**Remove everything forced by dimension.** Trace one leaves two spectral parameters. The discriminant identity forces every nonisotropic repeated spectrum onto one of the two axial arcs. Selecting axial examples already selects $|\tau|=1$. The rank-deficient edge $F=0$ can have simple spectrum. Even the ceiling six for quadratic features follows from counting monomials.

What remains depends on the input. The square recurrence fixes a nonzero limiting radius. The heptagon relation removes one quadratic direction. The integer seed attains all six and has permanent CP exponent $k^*=3$, scaled diagonal dominance threshold $73$ and first passing even correlation test $120$. The latter two measure the strength of particular certificates. The fixed witness on the rational path inside $\mathrm{DNN}\setminus\mathrm{CP}$ leaves the entire interval $[\beta,\alpha]$ in neither strict regime. Neither endpoint can be read off the cubic envelope.

### T2. Basis, metric and representation swaps

* **Orthogonal changes.** Rotating the feature space preserves $G$ and conjugates $T$. Permuting labels transports the square. Arbitrary orthogonal mixing of labels fails this test. For $G=\operatorname{diag}(1,0)$ and an orthogonal $U$ with first column $(3,4)^\top/5$, the first diagonal entry of $(UGU^\top)^{\circ2}$ is $81/625$, while that of $UG_2U^\top$ is $9/25$.
* **Projective changes.** The quadratic map descends to $[v]\mapsto[v\otimes v]$. An invertible feature map transports the span by its symmetric square. Positive row rescaling $G\mapsto RGR$ gives $G_2\mapsto R^2G_2R^2$, preserving CP membership and rank. A fixed price can change sign. Arbitrary signs on projective representatives can already destroy entrywise nonnegativity of $G$.
* **Metric and multiplication.** For the coordinate units in $\ell_1^2$ the two sides of the parallelogram law are $8$ and $4$. The Hilbert Gram interpretation needs a pairing. In a noncommutative matrix algebra multiplication still contracts a tensor, but $E_{12}E_{21}=E_{11}$ and $E_{21}E_{12}=E_{22}$. The contraction need not factor through the symmetric square.
* **Field and activation.** Over $\mathbb F_p$ tensor identities and rank survive as algebraic statements. Frobenius $x\mapsto x^p$ is additive and fixes the prime field. Squaring is additive only for $p=2$. The real positive order disappears. Over the reals softmax already departs from the quadratic lift at coefficient $-1/48$ and is nonpolynomial by the boundedness argument above.

### T3. Dual, quotient and inversion flip

Pooling rows forgets a decomposition, as the equal-$T$ example proves. In contrast, the inclusion $\mathrm{CP}\subseteq\mathrm{DNN}$ is a relaxation in the same labelled matrix space. Its dual reverses inclusion under the trace pairing. Writing $\mathcal N$ for symmetric entrywise nonnegative matrices gives
$$
 \mathrm{DNN}^*=\mathrm{PSD}+\mathcal N
 \ \subseteq\ \mathrm{CP}^*=\mathrm{COP}.
$$
The intersection dual formula applies since the two cones have common interior, for example $I+J$. Testing nonnegative rank-one generators gives copositivity. A negative price on a DNN input therefore requires a copositive witness outside the smaller dual. A single nonnegative price cannot replace a factorization.

The linear compression $Z\mapsto D_I^\top ZD_I$ has adjoint $W\mapsto D_IWD_I^\top$. Evaluating on $Z=G\otimes G$ pulls this test back to a quadratic function of $G$. On nonnegative entries the scalar square root inverts squaring, but $B_2\in\mathrm{CP}$ and $B\notin\mathrm{CP}$ show that it need not preserve CP.

In characteristic different from two, the swap eigenspaces split the tensor square into $\mathrm{Sym}^2$ and $\mathrm{Alt}^2$. The diagonal feature lies in the former. The latter accounts for the rank of swap minus identity. These are complementary spaces, not dual cones. Transpose rigidity persists over $\mathbb F_3$ without a real positive order. This rules out identifying it with copositive separation.

### T4. True-bedrock certificate

Run the standalone verifier from its directory. The three R4 modes must agree byte for byte.

~~~sh
python3 -I -B verify_why_peel_hadamard_mechanism.py
python3 -I -O -B verify_why_peel_hadamard_mechanism.py
python3 -I -B -W error verify_why_peel_hadamard_mechanism.py
~~~

Each run ended in PASS and rejected 17 corruptions for 15 distinct reasons. The common stdout SHA-256 was
~~~text
e014ce911503ef6a12ce33fba934644c5646d60b8029e0edcca509d77e6d1e16
~~~

The program checks finite identities, factorizations, enumerations and bounds using integer and rational arithmetic. The induction for permanent powers and the arbitrary-matrix kernel bound are proofs in the text. The common operation survives with specified labels and contraction. Strict improvement, cone membership and rank obstructions each require their own hypotheses.
