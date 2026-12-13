# Exact boxes, exceptional points and the Steklov gap

Every one of the 4,096 eigenvalue pairs on a $64\times64$ grid is real. Move to $(43/128,73/128)$ inside the same square and the pair is $\pm i/1024$. The distinction survives exact arithmetic on the grid. What the grid loses is a region of parameter space.

The same question arises in a different form at coalescence. At a double eigenvalue the derivative with respect to the spectral variable vanishes. Keeping the derivative **as a second equation** recovers a nonsingular problem. On a boundary network, keeping the upper end of each patch spectrum gives a lower bound on the global gap even when every individual patch has extra zero modes.

These are finite, reproducible examples. The study uses the [PT–Krein convention](../../packages/kahler-schur-ptkrein/VERIFICATION_RECEIPT.md), the [two-clock variance law](../../periodic-table-invariants/README.md) and [Schur boundary elimination](../../packages/schur-steklov-galois/README.md). The models and certificates here are separate from the Lean libraries.

## Reproduce

On Linux with Bash, Python 3.11+ and a C11 compiler with ASan and UBSan, run from this directory.

```bash
bash check.sh
python3 -I -B verify.py                 # independent rational replay
python3 -I -B verify.py --emit          # regenerate the JSON on stdout
python3 -I -B grid_demo.py             # isolated floating-point comparison
```

[`check.sh`](check.sh) builds `screen.c` at `-O3` and with both sanitizers, compares benchmark checksums and checks both builds in `-I -B`, `-I -O -B` and `-I -B -W error`. It compares the recomputed [certificates](certificates.json) byte for byte. All proof arithmetic uses integers or exact fractions. Only `grid_demo.py` evaluates binary64 eigenvalues. The verifier never imports it.

## What can a box certify?

For a monic real polynomial with roots $r_j$, let $s_k=\sum_j r_j^k$ and $H_{uv}=s_{u+v}$ for $0\le u,v<n$. Its quadratic form on the coefficients of a real polynomial $f$ of degree below $n$ is $\sum_j f(r_j)^2$. Real roots imply positive semidefiniteness. Conversely, interpolate $i,-i$ at a conjugate pair and zero at all other distinct roots. Conjugation gives real coefficients and the form is negative. Repeated roots lower the Vandermonde rank. Thus **positive definite means real and simple**. See [Nathanson on the Hermite–Sylvester criterion](https://arxiv.org/abs/1911.01745).

[`pt.py`](pt.py) computes Newton sums and all leading principal minors in interval arithmetic for degrees one through five. At points it also computes inertia by rational congruence. Two conjugate pairs in $(t^2+1)(t^2+4)$ give a positive discriminant and inertia $(2,2,0)$. Checking only the determinant would miss them.

* A positive lower endpoint for **every** leading minor on every leaf certifies the closed box.
* A negative minor at a rational midpoint proves a conjugate pair there. A negative interval lower endpoint alone proves nothing of the kind.
* Otherwise bisect the longest axis, breaking ties in coordinate order. Exhausted depth or an unavailable native split gives `0`, unresolved. This includes the repeated-root control. The test is sufficient and can leave boxes undecided.

### Two missed discs

Put $x=\gamma-c_1$, $y=\kappa-c_2$, $w=x+iy$, $d=1/1024$. On the unit square take

$$
A=\begin{pmatrix}id&w\\ \bar w&-id\end{pmatrix},\qquad
p(t)=t^2+d^2-x^2-y^2,\qquad \det H=4(x^2+y^2-d^2).
$$

Parity exchanges the sites, time reversal conjugates. The off-diagonal part of $A$ gives a Hermitian Krein form $\eta$ with $A^\dagger\eta=\eta A$ and $\eta^2=|w|^2 I$. At $w=0$ use the exchange matrix. The open broken disc has radius $d$. Even the entire rectangle $d/4\le x,y\le d/2$, with both couplings nonzero, has determinant at most $-1/524288$.

Each grid uses $i/(n-1)$ including both endpoints. The entries below are exact minimum determinants. The floating comparison reports `100% UNBROKEN PT PHASE` in all six runs.

| Centre | $16^2$ | $32^2$ | $64^2$ | First negative midpoint path |
|---|---:|---:|---:|---:|
| $(43,73)/128$ | 209311/58982400 | 286399/251920384 | 3271/115605504 | 5682 |
| $(91,21)/128$ | 68179/11796480 | 8383/251920384 | 161023/1040449536 | 6374 |

Both paths reach their respective centres, with determinant $-1/262144$ and inertia $(1,1,0)$. The first dimer on $[0,1/4]^2$ instead has lower endpoint $115327/262144$.

### A three-dimensional cover

For $a=\gamma\kappa$, $b=z$, use the real representation

$$
A=\begin{pmatrix}0&1&0\\a&0&1\\b&a&0\end{pmatrix},
\quad p(t)=t^3-2at-b,\quad
H=\begin{pmatrix}3&0&4a\\0&4a&3b\\4a&3b&8a^2\end{pmatrix}.
$$

With reversal $J$, $JA=A^\top J$. Conjugating by $V=(I+J+i(I-J))/2$ gives the PT representation with parity and metric $J$. The verifier checks these identities and both characteristic polynomials over Gaussian rationals by interpolation.

The minors are $3,12a,32a^3-27b^2$. On nonnegative inputs, direct determinant expansion bounds the last from below by $96a_{\min}^3-64a_{\max}^3-27b_{\max}^2$. The dependency between the two cubic terms makes the initial enclosure inconclusive on $[1,5/4]^2\times[0,1/4]$. All 32 leaves certify positivity, with minimum lower endpoint $585887/262144$. On the unit cube the midpoint gives $-25/4$. On $[0,1/4]^2\times\{0\}$ a depth-four search returns unresolved.

## Which equation isolates the exceptional point?

For a cube $X$ centred at $c$, [`krawczyk.py`](krawczyk.py) differentiates sparse polynomials and inverts the midpoint Jacobian by rational elimination. With $Y=F'(c)^{-1}$ and an enclosure $J(X)$ of the derivative, it forms

$$
K=c-YF(c)+(I-YJ(X))(X-c).
$$

Strict inclusion in $X$ and a maximum absolute row sum below one for $I-YJ(X)$ make $x\mapsto x-YF(x)$ a contraction into the cube, by the mean value bound. Its unique fixed point is a zero since $Y$ is invertible. See [Breiding, Rose and Timme on Krawczyk certification](https://arxiv.org/abs/2011.05000). The check refuses even a zero-norm step that touches the boundary.

At a multiple eigenvalue, $p=p_t=0$. For **every** scalar preconditioner $Y$, the interval $1-Yp_t(X)$ contains one if $X$ contains that root. The image contains a translate of the full interval, precluding strict inclusion. At the root the inverse itself fails. Even moving the centre to $1/64$ with radius $1/16$ gives norms $4$ and $24$ for $t^2$ and $t^3$.

| System and variable order | Centre, radius $1/16$ | Root | Jacobian determinant at root | Norm bound |
|---|---|---|---:|---:|
| $(p,p_t)$, $(t,g)$, $p=t^2+g^2-1$ | $(1,65)/64$ | $(0,1)$ | $-4$ | $8/65$ |
| $(p,p_t,p_{tt})$, $(t,a,b)$, $p=t^3-2at-b$ | $(1,1,1)/64$ | $(0,0,0)$ | $-12$ | $35/128$ |

The first system uses unit hopping and gain $g$. The second fixes $\kappa=1$ and allows signed $a,b$. This isolates the triple point in two independent couplings. In the redundant three-parameter description the locus need not be isolated. Full Jordan chains at both roots check defectiveness. Radius one fails both contractions.

At $g=1+u$, $t^2=-u(2+u)$, so the sign changes across zero. The discriminant $4(1-g^2)$ also contracts, with norm $4/65$. At the cubic cusp the discriminant gradient vanishes. Along $a=0$ the branches obey $t^3=b$, with a complex pair on either side. Along $b=0$ they are $0,\pm\sqrt{2a}$. More generally $a=u^2,b=h u^3$ gives discriminant $u^6(32-27h^2)$, positive for $h=1$ and negative for $h=2$ away from zero.

### Two clocks

The [finite-baseline formula](../../periodic-table-invariants/verify_periodic_table_invariants.py) at length 1024 becomes $B(t)=1024t(1-t)/31$ for $t=\sqrt n/32$. The verifier matches $B(1/2)-B(1/8)=144/31$ to the repository certificate. Extending this polynomial continuously and feeding each clock into the other with gain $3/32$ is a **new model**. In coordinates $x=96t,y=96s$, the map is $\Phi=(f(y),f(x))$ with $f(x)=x(96-x)/31$.

Swapping the two components of $31(\Phi-I)$ gives a residual with symmetric Jacobian. Subtracting its equations gives $(x-y)(127-x-y)=0$. The off-diagonal roots have $xy=3937$, hence coordinates $(127\pm\sqrt{381})/2$ in either order. Four disjoint cubes of radius $1/8$ certify all four solutions. The origin belongs to the polynomial extension. The other three cubes are strictly positive.

| Centre | Residual inertia $(+,-)$ | Squared multiplier of $\Phi$ | Dynamics |
|---|---|---:|---|
| $(0,0)$ | $(2,0)$ | 9216/961 | repelling |
| $(65,65)$ | $(0,2)$ | 1156/961 | repelling |
| $(215,293)/4$ and its swap | $(1,1)$ | 580/961 | attracting |

The stability calculation uses $(D\Phi)^2=(96-2x)(96-2y)I/961$. The residual inertia alone would give a misleading reading of the attracting pair.

## How the local ceiling controls a boundary gap

Take six periodic boundary sites. Patch $c$ connects three consecutive sites to a private hub by unit conductances and the two outer sites to each other by $(h_c-1)/2$. In the layered case each spoke consists of conductances $3,3/2$ in series. The interiors are disjoint, making the Dirichlet matrix block diagonal. Elimination gives

$$
\Lambda=L_{BB}-L_{BI}L_{II}^{-1}L_{IB}=\sum_c D_c,\qquad
D_c=G_c+(h_c-1)R_c .
$$

Here $G_c$ projects onto mean-zero triples and $R_c$ onto the outer difference. [`steklov.py`](steklov.py) eliminates each patch and the full network separately. It also eliminates the two-component elastic network with every edge tensor multiplied by $I+vv^\top/25$, $v=(3,4)^\top$. The polarisations have stiffnesses 1 and 2. After removing both translations the softer channel sets the gap. All scalar comparisons below apply to that channel.

### From patch energy to compliance

For a unit mean-zero load $x$, set $F=\sum G_c$, $z=F^+x$, $y_c=G_c z$. Then $\sum y_c=x$. Write $m=\sum\|y_c\|^2$ and $T=\sum y_c^\top D_c y_c$. On each support assume $0<g\le D_c\le M$, here $g=1$. Expanding $(D_c-gG_c)(MG_c-D_c)\succeq0$ and dividing on the support by $gMD_c$ gives the inverse secant bound. Thus

$$
x^\top\Lambda^+x\ \le\ \sum_c y_c^\top D_c^+y_c
\ \le\ \frac{(g+M)m-T}{gM}.
$$

The first inequality follows by maximising $2x^\top u-u^\top\Lambda u$ and allowing a separate potential on each patch. To guarantee compliance at most $S$, when $MS>m$, the required local threshold is

$$
g\ge C=\frac{mM-T}{MS-m}.
$$

The global gap bound is $1/S$. To make it uniform take $h=\min h_c$ and replace $T$ by the smaller energy for uniform height $h$. This works even when $\Lambda$ and $F$ do not commute. On a Fourier mode of angle $\theta$, the two projector sums have eigenvalues $q=3-(1+2\cos\theta)^2/3$ and $r=1-\cos(2\theta)$. The nonconstant pairs are $(5/3,3/2),(3,3/2),(8/3,0)$. Hence $m=1/q$, $T\ge(q+(h-1)r)/q^2$. Orthogonal decomposition gives the uniform bound

$$
\sigma_1\ge\min_{q,r}\frac{M q^2}{M q-(h-1)r}.
$$

The verifier also checks the compliance inequalities by positive semidefinite block elimination in the original coordinates. For the actual gap it checks positivity and rank loss of $\Lambda-\sigma_1 P$ with $P$ the mean-zero projector.

### Saturation and limits

Each patch still has a kernel on the global mean-zero space, so the sum of restricted Weyl minima is zero. The one-endpoint estimate $\Lambda\succeq F$ gives $5/3$. The counting-measure Cheeger comparison is $h_{\rm cut}^2/(2d_{\max})$, using every cut of size one through three in the reduced boundary graph.

| Heights | $M$ | Cheeger | Endpoint floor | Actual gap |
|---|---:|---:|---:|---:|
| $3/2$ | $3/2$ | 121/405 | 50/21 | 29/12 |
| $12/7$ | $12/7$ | 56/171 | 8/3 | 8/3 |
| $2$ | $2$ | 8/27 | 8/3 | 8/3 |
| $2$ | $12/5$ | 8/27 | 8/3 | 8/3 |
| $2$ | $3$ | 8/27 | 50/21 | 8/3 |
| alternating $3/2,2$ | $2$ | 8/27 | 200/93 | 8/3 |

The alternating Fourier vector caps the gap at $8/3$. The first mode reaches that target precisely when $M\le12(h-1)/5$, subject to $M\ge\max h_c$. With uniform $M=h$ the bound saturates at $h=12/7$, while the actual gap saturates already at $5/3$. For height 2 and fixed $S=3/8$, the maximum required $C$ rises from 1 at $M=12/5$ to $44/35$ at $M=3$. Underestimating the ceiling is unsound. At height $3/2$, a false $M=4/3$ would yield $400/159>29/12$ and fails the local PSD check.

The strict gains here are against the three specified comparisons. Retaining the full uniform projector geometry can do better, yielding $\min(8/3,5/3+3(h-1)/2)$. These six-site calculations give no general superiority over geometry-specific estimates.

## Native replay

```bash
cc -O3 -std=c11 -Wall -Wextra -Werror screen.c -o screen
./screen dimer 24 0 16384 0 16384 5504 9344 16
./screen trimer 24 128 160 128 160 0 32
./screen ep2 4 1 65
./screen ep3 4 1 1 1
./screen clocks 1 430 586
./screen ring 420 315 420 315 420 315 420
./screen --bench
python3 -I -B verify.py --screen ./screen
```

`screen.c` specialises the fixed polynomial families using cleared integer denominators, adjugates and interval row sums. The independent Python implementation uses general polynomial operations and rational matrix elimination. The native interface takes integer ticks with the following denominators.

| Command | Arguments | Denominator and limits |
|---|---|---|
| `dimer` | depth, two low/high pairs, centre pair, gain | 16384, ticks 0 to 16384, positive gain |
| `trimer` | depth, three low/high pairs | 128, ticks 0 to 160 |
| `scalar`, `ep2`, `ep3` | radius then centre in equation order | 64, absolute centre ticks at most 128 for scalar and EP2, 64 for EP3 |
| `clocks` | radius, $x,y$ | 8, absolute centre ticks at most 768 |
| `ring` | ceiling, six heights | 210, heights above 1 and at most the ceiling, ceiling at most 4 |

Depth runs from 0 to 24. A longest side of odd tick length cannot be halved on this grid. Radii are positive and at most one. Malformed or out-of-range inputs exit with status 2. The finite bounds keep intermediate products within signed 64-bit range. A leaf prints its binary path (root 1, children $2p,2p+1$), sign, last minor lower bound and midpoint value. An image prints the joint inclusion and contraction decision, norm and successive endpoint pairs. A singular centre returns `singular`. The ring command obtains the floor from integer mode energies. Python separately verifies the networks.

The benchmark counts visited Hermite boxes, including internal nodes, and complete EP2/EP3 refinements, including refusals. It excludes parsing, printing and Python replay. The suite requires over 100,000 boxes per second in each optimised kernel. Rates depend on the machine.
