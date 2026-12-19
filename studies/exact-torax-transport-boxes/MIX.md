# What survives a core flattening?

A conservative average can turn two decaying modes into an alternating,
growing one. On an insulated line of unit volumes let $P$ replace the first
two temperatures by their mean, leaving every other cell alone. Every
cycle consists of one explicit flux step $G=I-hL$ and one such flattening.
Each face flux enters the two neighbouring loss rows of $L$ with opposite
signs. Both maps preserve total heat and $P=P^\top=P^2$.

Compare profiles of **equal total heat**, immediately after each crash.
Their difference belongs to $\mathrm{ran}(P)\cap\mathbf{1}^\perp$, on
which the cycle is $I-hPLP$. The restriction matters. Total heat itself
has no spectral decay.

## Symmetric diffusion on four cells

Take face conductances $(1,2,1)$ with flux $k(x_i-x_{i+1})$.
A post-crash difference has the form $x=(r,r,s,-2r-s)$. Its squared
norm $N$ and dissipation $E$ are

$$
N=2r^2+s^2+(2r+s)^2,\qquad E=2(r-s)^2+4(r+s)^2.
$$

Writing the same letters for the symmetric matrices of these forms,
$\det(E-\lambda N)=8(1-\lambda)(4-\lambda)$. At $h=1/8$ both
multipliers are positive. So a lower gap bound $b$ gives a norm factor
at most $1-b/8$ per cycle, with equality for $b=1$ on $(1,1,0,-2)$.

### From face currents to the gap

Merge the two core volumes. A load $x$ gives nodal totals
$(2r,s,-2r-s)$, so conservation fixes the two face currents
$y=(2r,2r+s)$ in the inverse problem. The potential drops are $y_i/k_i$.
Summing current times drop gives the compliance
$\sum_i y_i^2/k_i=x^\top(PLP)^{-1}x$, with the inverse taken on the
post-crash space. In $(r,s)$ coordinates its matrix is $N E^{-1}N$.

Set $m=\sum_i y_i^2$ and $T=\sum_i k_i y_i^2$.
For $0<g\le k_i\le M$, expanding $(k_i-g)(M-k_i)\ge0$ gives
$1/k_i\le(g+M-k_i)/(gM)$. Thus to bound compliance by $SN$, it suffices
to have

$$
MSN-m>0,\qquad
g\ge C=\frac{mM-T}{MSN-m}
$$

for every nonzero load. For a unit load $N=1$ this gives
$C=(mM-T)/(MS-m)$. The gap is then at least $1/S$.

Here $g=1$. At $(M,S)=(2,1)$ the denominator is positive definite
and the difference between denominator and numerator is $2s^2$.
At $(6,5/4)$ the difference becomes $(r+3s)^2$. Both forms vanish on
a line, so $\max C=1$ in each case. Relaxing the ceiling has weakened
the guarantee on the same path.

| Estimate | Certified gap floor | Norm factor at most |
|---|---:|---:|
| Sum of separate face minima (Weyl) | 0 | 1 |
| Cut estimate (Cheeger) | 1/6 | 47/48 |
| Lower endpoint alone, rational bound | 7/10 | 73/80 |
| Both endpoints, $M=6$ | 4/5 | 9/10 |
| Both endpoints, $M=2$ | 1 | 7/8 |

Each face form has rank one on the two-dimensional space. With masses
$(2,1,1)$ the minimum cut per smaller volume is 1 and the maximum
weighted degree per volume is 3, giving $1^2/(2\cdot3)$. Replacing both
conductances by their lower endpoint gives the form
$E_0=(r-s)^2+4(r+s)^2$. We check $10E_0-7N\succeq0$. At
$(r,s)=(2,-1)$ the ratio $E_0/N$ is $13/18$, so optimising
that comparison alone still falls short.

A false ceiling $M=7/4$ passes the two quadratic tests at $S=24/25$,
which would imply a gap of at least $25/24$. The endpoint check rejects
it because the first remaining face has conductance 2. The load
$(r,s)=(1,0)$ directly contradicts the claimed compliance.

## A frozen step and its mixed product

Symmetric diffusion alone cannot give growth after projecting a strict
Euclidean contraction. To see the role of non-normality, use three cells
and the frozen fluxes

$$
a(x_1-x_2),\qquad cx_2-dx_3,\qquad
(a,c,d)\in[1,5/4]\times[-3,-2]\times[6,7].
$$

The second flux is diffusion $(c+d)/2>0$ times the difference plus
drift $c-d$ times the face mean. The centred drift permits signed update
entries. This example concerns spectral stability only.

The same matrix occurs as a linearisation of pure nonlinear diffusion.
Take the second flux to be $d(T_2-T_3)/(1+(1-c/d)(T_2-2))$ near the
profile $(2,2,1)$. Its two partial derivatives there are $c,-d$.
A fixed source $(0,d,-d)$ balances the flux, and mixing preserves this
profile. The calculation below then describes infinitesimal perturbations.

In the mean-zero basis $u=(1,1,-2),v=(1,-1,0)$ the generator and
projection are

$$
K=\frac12\begin{pmatrix} c+2d&-c\\-c-2d&4a+c\end{pmatrix},
\qquad P=\mathrm{diag}(1,0).
$$

Write $t=2a+c+d$ and $D=a(c+2d)$. The three quadratic Schur tests for
the unmixed step on this space reduce to

$$
h^2D>0,\qquad h(t-hD)>0,\qquad
(2-2ha)(2-h(c+d))-h^2ac>0.
$$

They hold for $0<h\le2/5$. In fact $D>0$ and $t-(2/5)D>0$ by
multiaffine interpolation from the eight corners. The last product has
nonnegative factors throughout the box and $ac<0$.

After mixing, only $u$ survives. Its multiplier $1-h(c+2d)/2$ has
rate $(c+2d)/2\in[9/2,6]$. Hence **$0<h<1/3$ is sharp** for strict
uniform contraction at a fixed step. On the closed interval
$[1/8,5/16]$ the factor is at most $7/8$, even if the parameters change
between cycles.

At $(a,c,d,h)=(1,-2,7,2/5)$ the frozen eigenvectors $u-3v$ and $u-2v$
are nonorthogonal, with multipliers $-1/5,-3/5$. Yet
$Gu=(-7u+12v)/5$, giving $(PG)^n u=(-7/5)^n u$. Averaging discards
the component which would have returned on the next frozen step.

[The rational calculation](mix.py) assembles the full flux matrices and
projects them. [The C replay](mix.c) uses the two reduced forms and
clears denominators. Each printed slack gives the upper triangle of
$(MSN-m)-(mM-T)$ multiplied by the product of the denominators of $M$
and $S$. The two examples assume a crash every step and equal cell
volumes. They give no trigger law or inference about a physical crash
period.
