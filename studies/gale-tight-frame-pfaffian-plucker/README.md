# Gale duality, tight frames and the four-dimensional Pfaffian

Author: Ahraz Arifuddin

The same minor calculation occurs twice in [gori-two](https://github.com/mgpai22/math/tree/main/math-sprint/results/gori-two) and [gori-seven](https://github.com/mgpai22/math/tree/main/math-sprint/results/gori-seven).
Take the coordinates of $\Lambda^k A$ in increasing index order. Complementing
the indices gives the Gale sign. Pairing two sets of degree-two coordinates
gives the determinant in dimension four.

## Gale signs

Write $A=V^T=[I_2\mid B]$ and $G=[-B;I_2]$ with the blocks stacked vertically.
Then $AG=0$. With indices starting at zero,

$$\det A_{\widehat{i,j}}=(-1)^{i+j+1}\det G_{i,j}.$$

`gale_orthogonal` and `gale_dual_identity` prove all entries for arbitrary
integer $B$. For $B=((a,-b),(c,d))$ with nonnegative parameters, swap the
middle columns and negate positions 0 and 2 in both configurations.
Negate odd positions in the primal configuration. The six primal minors
are now $c,1,d,a,ad+bc,b$, in that order. The proof allows zeros.
`gale_four` checks a $4\times6$ example with multiplier 16.

The Python check runs 32 rational examples in dimensions 2 through 5.
It sorts the kernel rows by slope, tracks the permutation sign and the
product of the column signs, and checks the squared multiplier separately
by Cauchy–Binet. The general sorting algorithm is outside the Lean proof.

## Trace and equality

Let $F=VV^T$ for a $d\times n$ matrix and $t=\operatorname{tr} F$.
For every symmetric $F$, `frame_sos` gives

$$\|dF-tI\|_F^2=d\big(d\operatorname{tr}(F^2)-t^2\big).$$

For $d>0$ each square must vanish at equality. Thus $dF=tI$ is necessary
and sufficient. `gram_optimality` transfers both traces to $V^TV$ and
keeps the factor $d$. Taking $V=\operatorname{diag}(1,2)$ gives
$2(1+16)-25=9$. No rank hypothesis enters the argument.

## Pfaffians and Plücker coordinates

Set $Q(p)=p_{01}p_{23}-p_{02}p_{13}+p_{03}p_{12}$.
For a skew matrix of order four with upper entries $p$, its determinant
is $Q(p)^2$. The order-two identity is universal as well. At order six
we check one dense matrix by separate determinant and matching recursions.

The useful intermediate identity is `compound_pf`. Pair a bivector $p$
with each two-column wedge of a four-column matrix $X$ by complementary
minors. Call the six results $m$. Then

$$Q(m)=Q(p)\det X.$$

Take $p=u\wedge v$. The Gr(2,4) relation gives $Q(p)=0$, and
$m_{ij}=\det[u,v,X_i,X_j]$. This proves the Gr(4,7) relation for any
two shared columns and any four others. The seventh column drops out.
Sorting each minor contributes the same total parity to each product.
The verifier checks all 105 choices on each of five rational matrices.

Two positive signed terms force the third negative, and conversely for
two negatives. `exclude_sign_forcing` proves this implication for the
signed products including the middle minus sign. A conflicting assignment
is inconsistent. The bivector $(1,0,0,0,0,1)$ has $Q=1$ and cannot be
a two-column wedge.

## Reproduce

Run `sh check.sh` here with Lean 4.36.0, leanchecker and Python 3.
The script checks the manifest, compares the certificate byte for byte
in three isolated modes, builds the library, audits all 115 theorems
and replays `leanchecker --fresh Exterior`. The certificate records
1,763 exact checks. Regenerate it with

```sh
python3 -I -B verify_gale_tight_frame_pfaffian_plucker.py > GALE_TIGHT_FRAME_PFAFFIAN_PLUCKER_CERT.json
```

Lean uses Init and integer arithmetic. For rational inputs clear a
common positive denominator. The skew determinant and squared Pfaffian
scale by its fourth power in dimension four. The two Plücker relations
have degrees four and eight in the matrix entries. The frame gap scales
by the fourth power in $V$, and the tightness equation by the second.
Python uses fractions directly. The integer lemmas and polynomial
normalizer come from [the resistance Gram study](../thomson-schur-resistance-gram).
The geometric constructions, spectral recursion and enumeration in the
two source studies remain outside this calculation.
