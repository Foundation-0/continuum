# A stability pocket between grid points

Take three unit cells with insulated ends, electron and ion capacities in the ratio $2:1$ and a common loss rate $1/8$. With cell-major ordering the loss is

$$
A=\tfrac18 I_6+
\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}
\otimes\operatorname{diag}(\nu_e+b,\nu_i+b)
+I_3\otimes\gamma\begin{pmatrix}1&-1\\-2&2\end{pmatrix}.
$$

The last term conserves $2T_e+T_i$ in each cell. The sink removes the constant neutral mode. For frozen normalised gradient and shear controls $x,y$, use a localised excess conductance

$$
b=\frac{\beta}{1+w^2((x-a)^2+(y-c)^2)}.
$$

The peak locations and widths are chosen to make a sampling error reproducible. The experiment concerns the frozen update with these controls held fixed, without differentiating them through the temperature.

| Control | Closed interval | Native units |
|---|---|---|
| $x,y$ | $[0,1]$ each | $1/4096$ |
| $\theta$ | $[1/8,1/4]$ | $1/256$ |
| $\nu_e,\nu_i$ | $[1/8,1/4]$, $[1/4,3/8]$ | $1/256$ |
| $\gamma,\beta$ | $[1/16,1/8]$, $[3/4,3/2]$ | $1/256$ |

## What the samples say

Set $h=3/4$. [The binary64 run](grids.py) takes $x,y$ independently from $j/(n-1)$, $0\le j<n$. At every pair it tests the centre and all 32 vertices of the remaining five axes. It also tests the full centre. All 128 corners are included. The largest spectral radius is approximately $0.90839695$ in each run. The table gives the smallest diagonal of $N$.

| Family | $(a,c,w)$ | $16^2$ | $32^2$ | $64^2$ |
|---|---|---:|---:|---:|
| A | $(1/4,3/4,512)$ | 0.24829261 | 0.20562551 | 0.04901851 |
| B | $(23/128,109/128,384)$ | 0.24109925 | 0.22504914 | 0.05235807 |

This conclusion also holds over the **continuous five-axis slice** at every grid point. Squared distances add, so minimising each coordinate's distance separately gives the largest possible enhancement. At $n=64$ the maxima of $b/\beta$ are $3969/36737$ and $441/4147$. [The exact oracle](boxes.py) recomputes these extrema for each grid and applies the same enclosure as for a continuous box.

## Which signs certify a box?

The spatial eigenvectors $(1,1,1),(1,0,-1),(1,-2,1)$ have eigenvalues $k=0,1,3$. Thus each pair of field temperatures evolves by a two-dimensional pencil with

$$
A_k=\begin{pmatrix}u&-\gamma\\-2\gamma&v\end{pmatrix},\quad
u=1/8+k(\nu_e+b)+\gamma,\qquad v=1/8+k(\nu_i+b)+2\gamma .
$$

These blocks are non-normal in ordinary coordinates. In the capacity inner product $W=\operatorname{diag}(2,1)$ the exchange form is $2\gamma(z_e-z_i)^2$. Each rate adds a positive semidefinite form, so both ordered eigenvalues increase weakly with the rates by the min-max principle. The first two Hermite minors for the loss polynomial are $2$ and

$$
H=2\operatorname{tr}(A_k^2)-(\operatorname{tr}A_k)^2=(u-v)^2+8\gamma^2>0.
$$

The multiplier $f(\lambda)=1-h\lambda/(1+\theta h\lambda)$ decreases with $\lambda$ and increases with $\theta$. Bound $b$ from above using the nearest point in the rectangle to $(a,c)$, from below using the farthest vertex, and round outwards to conductance ticks. Combining low rates with high $\theta$ gives an upper bound on each ordered multiplier. High rates and low $\theta$ give a lower bound. These two extremal pencils suffice even when the peak lies strictly inside the rectangle.

For radius $R$, put $M_k=I+\theta h A_k$, $N_k=I-(1-\theta)h A_k$ and

$$
p(z)=\det(RzM_k-N_k)=Lz^2+Bz+C,\qquad L>0 .
$$

The Schur–Cohn matrix has diagonal $L^2-C^2$ and off-diagonal $B(L-C)$. Its determinant is $(L-C)^2p(1)p(-1)$. Strict positivity of $L-C,L+C,p(1),p(-1)$ gives both roots inside the unit disk, hence both multipliers inside radius $R$. The native test uses these factors so no product of two large minors is needed. The oracle evaluates three determinants, interpolates the coefficients and forms both minors with unbounded integers.

For every allowed parameter, $M$ has nonpositive off-diagonals and strict row dominance with margin $1+\theta h/8$. It is a nonsingular M-matrix. A nonnegative $N$ then gives $G\ge0$ and common row sum $1-h/(8+\theta h)<1$. This is a discrete maximum principle for the homogeneous update. Nonnegative sources preserve nonnegativity through $hM^{-1}s$.

## The interior test

Start at the whole box and quarter the $x,y$ rectangle on an inconclusive result. The other five intervals remain intact. The first failing midpoints, in the order $(x,y,\theta,\nu_e,\nu_i,\gamma,\beta)$, are

$$
(1/4,3/4,3/16,3/16,5/16,3/32,9/8),\quad
(23/128,109/128,3/16,3/16,5/16,3/32,9/8).
$$

At either peak $k=3$ gives $u=133/32$, $v=37/8$. With $R=1$, the unscaled factors satisfy

$$
L-C=-10869/65536,\quad L+C=5657225/1048576,\quad
p(1)=88497/8192,\quad p(-1)=-6583/524288.
$$

Both Schur minors are negative. One multiplier lies below $-1$ since $p(-1)<0$ and the leading coefficient is positive. The middle ion diagonal of $N$ is $-965/1024$. The solved map must have a negative entry too, since a nonnegative matrix with this common row sum would have spectral radius below one.

Extend **each of the seven coordinates by one native unit in both directions**. Both extremal pencils still give $p(-1)<0$ on mode 3. Their multiplier pairs straddle $-1$, so the ordered bounds force this throughout each strictly interior neighbourhood.

The search stops at depth 12. Family A has 279 safe leaves and 1,396 unresolved ones. Family B has 250 and 2,448 respectively. The failing neighbourhoods are separate subboxes with narrower rate intervals. Unresolved leaves carry no claim of safety.

## Tightening the step

The largest diagonal of $A$ is $1/8+2(3/8+3/2)+2/8=33/8$, attained in the middle ion row at a peak. Consequently the sharp uniform limit for $N\ge0$ is

$$
h_{\rm split}=\frac{1}{(1-1/8)(33/8)}=\frac{64}{231}.
$$

At that fixed step the entire closed domain passes the Schur test at $R=31/32<1-2^{-24}$ in one enclosure per family. The [entrywise ceiling for the solved map](THRESHOLD.md) is slightly larger. As $h$ tends to zero the multipliers tend to one, so a fixed margin cannot hold all the way down to zero.

## Replay

From this directory, the following queries give the full repaired box and a failing neighbourhood.

```sh
work=$(mktemp -d)
cc -std=c11 -pedantic-errors -O3 -Wall -Wextra -Werror boxes.c -o "$work/boxes"
"$work/boxes" A safe 0 4096 0 4096 32 64 32 64 64 96 16 32 192 384
"$work/boxes" B raw 735 737 3487 3489 47 49 47 49 79 81 23 25 287 289
"$work/boxes" --bench
rm "$work/boxes"
rmdir "$work"
```

[The verifier](boxes.c) accepts `A` or `B`, `raw` or `safe`, then seven inclusive tick pairs in the order above. Malformed bounds exit with status 2. `S` proves both tests, `F` proves spectral failure at the original step, and `?` leaves the box unresolved. For each extremum, low rates first, it emits the minimum diagonal of $N$, then $H,L-C,L+C,p(1),p(-1)$ for each mode. For $h=p_0/q$, $R=r/s$, multiply these quantities by $D=256^2q$, $256^2$ and $(sD)^2$ respectively.

The scaled losses are at most 1536. A bound on the sum of absolute scaled polynomial coefficients is $32^2(2D+256p_0\cdot1536)^2<2^{62}$ for either step, by expanding the two-by-two determinants using $0<256^2\det A_k\le1536^2$. Squared distances use 64-bit products. Only the diagnostic checksum uses unsigned wraparound.

With no arguments the program emits both trees, witness and neighbourhood records, sample factors and the full benchmark verdict stream. Root 1 has children $4j+d$ for parent $j$, with bits 0 and 1 of $d$ choosing the upper halves of $x,y$. The sweep takes $64^2$ unit rectangles centred as a group on each peak, 64 positive-width slices of the other axes, both families and both steps. Of 1,048,576 boxes, 911,804 pass, 224 prove failure and 136,548 are unresolved. Every repaired box passes.

`--bench` times that sweep using process CPU time, including generation, enclosures, all six modal tests per box and checksum accumulation. Output, tree search, profile isolation and Python are outside the timing. The oracle exploits reflection and interchange symmetry on each slice, replays every verdict in order and checks the aggregate of the integer factors.
