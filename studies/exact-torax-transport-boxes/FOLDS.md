# A fold at the join of two diffusivities

A source change of $2^{-53}$ takes the clipped line from three steady profiles to one. In binary64 both loads have the same representation, so a continuation which follows the high branch accepts the previous state with zero residual and takes no step.

## Which profiles can coexist?

Put a source $S>0$ in the first of three unit cells, insulate the inner face and hold the exterior temperature at zero. The drops $BT$ are $(T_1-T_2,T_2-T_3,T_3)$. Only the first conducting face has a nonlinear flux. With $g=T_1-T_2$ the balance is

$$
\dot T=S e_1-B^\top(q(g),T_2-T_3,T_3)^\top,
\qquad q(g)=g\left(1+\frac{25}{3(1+g^2)}\right).
$$

At equilibrium every flux equals $S$. Each root of $q(g)=S$ gives exactly one profile $(g+2S,2S,S)$. The negative Jacobian of the evolution is $B^\top\operatorname{diag}(q'(g),1,1)B$. Since $B$ is invertible, its congruence preserves inertia. Ordered by increasing gradient, the three regular solutions have Morse indices $0,1,0$. The L and H labels refer only to the two attracting branches of this dimensionless law.

For a second sweep, keep the same law through $g=2$, continue the diffusivity as $(7+(5-2g)^2)/3$ through $5/2$, then hold it at $7/3$. The values and first derivatives match at both joins. This constructed $C^1$ floor changes the high profile while preserving both critical loads. In fact

$$
q'_{\rm raw}(g)=\frac{(g^2-4)(3g^2-7)}{3(1+g^2)^2},
\qquad q'_{\rm clip}(g)=\frac{4(g-2)(3g-4)}{3}\quad(2<g<5/2).
$$

The derivative sign therefore gives three distinct roots between the two thresholds, two at either threshold and one elsewhere for $S>0$. The double root at a threshold has one null direction. There are no negative roots.

| Transition | Gradient | Exact source | Open interval for source |
|---|---|---|---|
| L to H | $\sqrt{7/3}$ | $7\sqrt{7/3}/2$ | $(5606042,5606043)/2^{20}$ |
| H to L | $2$ | $16/3$ | $16/3\pm2^{-21}$ |

## Why augment the equation?

At a double root every scalar fixed-point map $g-Y(q(g)-S)$ has derivative one. Use $F=(q-S,q')$ instead. Write $r=2^{-21}$ and let $c$ be the centre of a square of radius $r$ in $(g,S)$. With

$$
Y=\begin{pmatrix}0&b\\-1&0\end{pmatrix},
\qquad I-YF'=\begin{pmatrix}1-bq''&0\\q'&0\end{pmatrix},
$$

the row bounds $u=\sup|1-bq''|$ and $v=\sup|q'|$ give a Krawczyk test. Both must be below one and the two absolute components of $YF(c)$ must be strictly below $(1-u)r,(1-v)r$ respectively. The resulting contraction maps the closed square into its interior. At the join $q''$ jumps. Splitting a line segment there and bounding each smooth part gives the same Lipschitz estimate with the hull of the one-sided curvatures. No second derivative at the join is assumed.

* For the upper fold take $c=(3203453,11212085)/2^{21}$ and $b=-2$. Squaring brackets the exact point within $r/2,15r/16$ of the centre. Throughout $[1.52,1.54]$, $-1/2\le q''\le-2/5$. Hence $u\le1/5$, $v\le3r/4$ and the centre shifts are at most $r/2,15r/16+r^2/8$.
* At $(2,16/3)$ take $b=2/3$. On $[1.99,2.01]$ the rational curvature and the applicable clipped curvature lie in $[1/5,14/5]$. Both shifts vanish and $u\le13/15$, $v\le14r/5$.

[The C implementation](folds.c) checks those coarse bounds with integer products. [The rational oracle](folds.py) evaluates the images on the smaller squares directly. It also counts the zeros of the derivative numerators by Sturm remainders.

## Reading the replay

For each law the starts are $k/256$ with radius $1/256$ inside the smooth pieces through $5/2$. Skip the next overlapping start after an inclusion. Sources are $S=s/768$ for $4094\le s\le4108$. Clearing $q-S$ by $3(1+g^2)$ on the rational part or $3$ on the clipped part gives a cubic $p$. For $P(t)=256^3p(t/256)$ the output line `profile clip s k f d w index` records

$$
f=P(k),\quad d=P'(k),\quad w=|P''(k)|+3|[t^3]P|.
$$

Taylor expansion bounds the variation of $P'$ by $w$ on the unit interval about $k$. Strict inclusion $|f|+w<|d|$ certifies a unique root with slope sign given by $d$, since the multiplier clearing the denominator is positive. At $s=4102$ the three clipped centres have ticks $357,439,530$. Over both sweeps there are 66 simple profiles. Two more entries in the root counts come from the shared lower fold, which the scalar test refuses.

The oracle checks each inclusion against a Sturm count and compares the full count on $(0,2],(2,5/2],(5/2,\infty)$ against the disjoint isolations. Right limits of all chain signs assign a repeated root at the join to the left piece exactly once. The native replay counts by monotonicity. Its largest products are in the squared source brackets and the shifted near-fold cubics, all below $2^{60}$ in absolute value for these fixed inputs.

## The missed transition

[The binary64 experiment](newton.py) starts at $g=17/8$, $S=2057/384$, then requests $16/3+2^{-54}$ followed by $16/3-2^{-54}$. Both become `0x1.5555555555555p+2`. Newton reaches `0x1.0000000c2b7e7p+1` with positive computed slope after 23 updates and accepts that high state again on the downward crossing.

At either exact load the low root lies in $(340,342)/256$. Above the fold the other roots lie in

$$
2+(-4,-2)/2^{27},\qquad 2+(1,3)/2^{28}.
$$

Shifting the cubic to $g=2+t/h$ for each indicated denominator keeps the certificate in signed 64-bit range. Below the fold only the low root survives. The rounded load itself gives a second test. As an exact dyadic it is $6004799503160661/2^{50}=16/3-1/(3\cdot 2^{50})$. Sturm and scalar inclusion again give just the low profile. Even granting the solver its represented input exactly, its computed zero on the high branch is spurious.
