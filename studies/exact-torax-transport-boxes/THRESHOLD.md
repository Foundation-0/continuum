# How much of a negative diagonal survives the solve?

At $h=64/231$ the middle ion entry of $N$ can reach zero. We can increase
the step a little further because the inverse of $M$ mixes the cells before
we read out the new temperature. The sharp common ceiling for **entrywise**
$G\ge0$ on both boxes is the unique positive root $h_*$ of

$$
P(h)=2097152-5472256h-5481472h^2-513872h^3-7385h^4,
\qquad
\frac{4935158}{2^{24}}<h_*<\frac{4935159}{2^{24}}.
$$

Indeed $G=(1-1/\theta)I+M^{-1}/\theta$, so only a diagonal can turn
negative. Conjugate by the square root of the field weight
$\operatorname{diag}(2,1)$ in each cell. This preserves diagonal entries
and makes the loss $A$ symmetric positive definite. In these coordinates
increasing either conductance or the exchange adds a positive semidefinite
form to $A$, hence decreases $M^{-1}$ in quadratic form order. At fixed
$A$ the derivative of $G$ with respect to $\theta$ is $(hAM^{-1})^2$,
also positive semidefinite. The worst combination is therefore attained
at either peak with both conductances maximal, maximum exchange and
$\theta=1/8$.

Returning to the original coordinates, the radial mode $k$ has

$$
64M_k=64I+h
\begin{pmatrix}
2+14k&-1\\
-2&3+15k
\end{pmatrix}.
$$

The ion inverse diagonal is smaller by the two-by-two inverse formula.
Each inverse diagonal decreases with $k$ by the same quadratic form order.
For modes $0,1,3$ the squared basis weights are $(1/3,0,2/3)$ in the
middle and $(1/3,1/2,1/6)$ at either edge. Thus the middle ion diagonal
is minimal. Writing $X=4096+320h+4h^2$ and $Y=4096+5888h+2110h^2$
for the two contributing determinants of $64M_k$, that entry of $G$ is

$$
-7+\frac{512}{3}\left(\frac{64+2h}{X}+2\frac{64+44h}{Y}\right)
=\frac{8P(h)}{XY}.
$$

Both denominators are positive and $P$ decreases strictly on $h\ge0$.
On the entire closed extension $64/231\le h\le h_*$ the nonnegative
matrix $G$ has common row sum $1-h/(8+\theta h)$. This equals its
spectral radius and is at most $225/233<31/32$, with the maximum at
$h=64/231$, $\theta=1/4$. The endpoint $h_*$ itself permits one zero.

[The rational check](threshold.py) assembles the six-dimensional pencil
and verifies the entry by Cramer's rule. Clearing denominators leaves
degree at most ten, so agreement at eleven distinct rational steps proves
the identity. [The integer check](threshold.c) encloses $2097152-P(h)$
by Horner evaluation with directed rounding at scale 4096. All products
are below $2^{60}$ and any ambiguous sign aborts the bisection.
