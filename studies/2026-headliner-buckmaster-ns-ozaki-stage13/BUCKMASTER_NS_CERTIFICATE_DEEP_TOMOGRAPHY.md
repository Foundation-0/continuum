# Exact integer matrix products and strict Schur-complement margins

This standalone study concerns arithmetic that can support a conditional numerical certificate. It does not identify or audit any external Navier–Stokes code or paper. Local source snapshots motivating an earlier study lack immutable retrievable identifiers; the source inventory, reported run counts, status figures and library error tables are withdrawn rather than attributed to third parties.

The arithmetic theorem and worked pivot example below use their displayed hypotheses. The finite-product predicate is a stipulated model, not a verified description of an external implementation. A certificate application must independently supply execution, data, library and analytic evidence.

## A replacement theorem for all real dot products

The aim is to compute either a certified enclosure or a checked candidate for each real component. Discard any requirement on the order of floating summation. Instead, specify the complete integer expression to be evaluated. The arithmetic model assumes exact modular operations and bit manipulations. A real executable must separately establish that it implements those operations.

### Signed slices and two independent capacities

**Theorem.** Take integers \(n\ge0,\ k\ge1,\ B\ge2\). Set \(Q=B^k\). Consider one row and one column with normalised entries \(x_i,y_i\in[-1,1]\), \(0\le i<n\). Let \(w\) be any of 32, 64, 128. Let \(W\) be such a word width or the total width of a multiword accumulator. Impose

\[
 n(B-1)^2 < H=2^{w-1},\qquad n(Q-1)^2 < L=2^{W-1}.
\]

The first condition concerns a *single* slice pair, the second the reconstructed numerator. Define

\[
 z(t)=\operatorname{sgn}(t)\min(\lfloor Q|t|\rfloor,Q-1),
 \qquad \bar t=z(t)/Q .
\]

Use magnitude digits with a common sign for each entry. Write \(z(x_i)=\sum_{a<k} B^a d_{ia}\), \(z(y_i)=\sum_{b<k} B^b e_{ib}\). Let \([r]_M=((r+M)\bmod 2M)-M\) denote the centred representative. All divisions used to define the input integers can be performed by integer division on their rational numerators and denominators. Compute

\[
 C_{ab}=\left[\sum_{i<n} d_{ia}e_{ib}\right]_H,\qquad
 P=\left[\sum_{a,b<k} B^{a+b} C_{ab}\right]_L .
\]

Use all \(k^2\) pairs including both orders at distinct indices. Each bracket permits reduction after **every** addition and multiplication. Then

\[
 P=\sum_{i<n}z(x_i)z(y_i),\qquad
 \left|\sum_{i<n}x_i y_i-P/Q^2\right|
 \le E(n,k,B)=\frac{n(2B^k-1)}{B^{2k}} .
\]

The absolute bound is sharp for this endpoint convention. For exact interior grid inputs the error is zero. For physical row and column scales \(s,t>0\) multiply the centre and radius by \(st\). Matrix multiplication follows entrywise. The same row and column scales work simultaneously across all their entries. Complex products can use the two real lists

above with their actual lengths and scales.

**Proof of splitting.** Starting from \(m_0=|z(x_i)|<B^k\), put \(m_{a+1}=\lfloor m_a/B\rfloor\), \(r_a=m_a-Bm_{a+1}\). Then \(0\le r_a<B\), \(m_a<B^{k-a}\) for \(0\le a\le k\), and \(m_k=0\). Telescoping gives \(m_0=\sum_{a<k} B^a r_a\). Restore the original sign. The same argument supplies the column digits. Thus splitting introduces no error in either

integer. Any digits bounded by \(B-1\) decode to magnitude at most \((B-1)\sum_{a<k}B^a=Q-1\).

**Proof of lifting.** Reduction modulo \(2H\) preserves sums and products since changing a factor or summand by a multiple of the modulus changes the output by a multiple. Each exact dot of digits has magnitude at most \(n(B-1)^2\). For \(-H\le z<H\), \(z+H\) already lies in \([0,2H)\), so the centred representative of its original residue is \(z\). This

proves each \(C_{ab}\) exact. Distributing the full product of the two digit expansions and interchanging finite sums gives the formula for \(P\) before final reduction. Its magnitude is at most \(n(Q-1)^2\), so the second lift is exact as well. Equality in either capacity condition would, when attained with the positive sign, decode to the negative

endpoint. For instance \(B=2,k=1,n=2^{31}\) and all digits one gives that collision at width 32. A bound for one pair does not apply after several equal powers have been combined.

**Proof of error.** Each input remainder has magnitude at most \(1/Q\), including at \(\pm1\). In

\[
 xy-\bar x\bar y=(x-\bar x)y+\bar x(y-\bar y)
\]

use \(|y|\le1\) and \(|\bar x|\le1-1/Q\). Summing the two contributions gives \(n(1/Q+(1-1/Q)/Q)\). All entries equal to one attain this bound. Exact grid data with \(|x_i|,|y_i|<1\) have zero remainders. If more precision is needed without recomputing everything, the summable a posteriori bound \(\sum_i(|x_i-\bar x_i||y_i|+|\bar x_i||y_i-\bar y_i|)\)

remains valid. For input intervals about \(x_i,y_i\) of radii \(r_i,s_i\), add \(\sum_i(|x_i|s_i+|y_i|r_i+r_i s_i)\) by expanding each perturbation. This last radius handles independent uncertainty in the data even when grid error vanishes.

### How to realise the arithmetic

With \(B=2^{15}\), \(k=4\), \(n=128\), the slice bound is below \(2^{37}\) and the final bound is strictly below \(2^{127}\). A 64-bit word and a 128-bit word suffice. This example gives exact products of normalised 60-bit grid entries. At larger lengths or exponent spreads, partition the inner dimension into chunks satisfying the first cap, lift each chunk

separately and add in the wider ring with the second cap for the full length. If even one digit pair is too large, reduce \(B\) or widen the first word.

There is a uniform finite binary64 construction. Divide symbolically by \(2^{1024}\). All magnitudes are then below one and multiples of \(2^{-2098}\), since the least input quantum is \(2^{-1074}\). For \(n\le 2^{24}\), \(B=2^{30}\), \(k=70\), \(w=128\), the first bound is below \(2^{84}\), the second below \(2^{4224}\). Take \(W=4256=133\cdot32\). The

final physical dot is the signed numerator times \(2^{-2152}\). No floating scale need be formed. The computation costs 4900 slice pairs per real dot in this conservative construction. This proves feasibility in finite word arithmetic without a speed claim.

For the wide ring use little-endian limbs of radix \(R=2^{32}\), storing negative values modulo \(R^m\). A multiply-add into the current limb uses \(v=c+ab+h\) with the current limb \(c\), two input limbs \(a,b\) and carry \(h\) all in \([0,R-1]\). Thus \(0\le v\le R^2-1\). The low word is the new limb and the high word is again an admissible carry. For a

single multiplier limb at place \(i\), the identity \(v=(v\bmod R)+R\lfloor v/R\rfloor\) telescopes from place \(i\) upwards. The discarded last carry is a multiple of \(R^m\). Iterating over multiplier limbs proves modular schoolbook multiply-add. Sign extension of each **lifted** slice value before widening is essential. Zero extension of the width-\(w\)

residue of \(-1\) would add \(2^w\) to that term. Powers can be formed by repeated modular multiplication. For dyadic input, shifts, masks and sign changes suffice for splitting. All integer words must have well-defined wrapping semantics. Saturation, floating conversion inside a product and language-level undefined signed overflow are excluded.

Even a mixed-row algorithm is permissible if its polynomial identity is valid in the specified residue ring. Substituting additions, subtractions and multiplications into a polynomial identity over the integers commutes with reduction. In particular the seven-product block identity remains exact there. There is no division by a non-unit and no floating

evaluation of the identity. This is the precise sense in which this Ozaki-style method removes the need to exclude Strassen. It still requires the right operands, the correct ring operations and a correct implementation of the chosen identity.

### From an absolute bound to a stipulated finite-product predicate

For the following hypothetical predicate, let J be the dot length, u=2^-53 the unit roundoff and η=2^-1074 the minimum subnormal spacing. An absolute enclosure alone does not imply the stipulated error relative to \(S\). With \(Q=4,\ x=y=1/8\) both truncations vanish, so the true error is \(1/64=S\). The sharp uniform \(E\) allows this. A change of arithmetic needs an interface proof. The following two approaches supply it under different conditions.

* For a new interval calculation carry the enclosure through **every** consumer, including the tests for non-negativity. On a Gram diagonal the exact sum of squares permits intersection with the non-negative half-line. Re-run the downstream checks with the new enclosures.

* For a stipulated finite-factor contract, reconstruct both \(T\) and \(S\) exactly, the latter by using absolute factors in the same construction. This can even check an existing candidate without recomputing a rounded arithmetic history. Write \(T=p/d,\ S=s/d,\ C=c/d\) on a common positive denominator, and let \(\delta\) be one if loss is permitted and zero

  otherwise. Stipulate the finite error condition |C-T| ≤ (J+1/20)uS + δJη/2. For a finite representable \(C\), test

\[
 20\cdot2^{1075}|c-p|
 \ \le\ (20J+1)2^{1022}s +20\delta J d .
\]

This is exactly the finite error condition after multiplication by \(20d\,2^{1075}\). Separately require \(s=0\Rightarrow c=0\), \(c\ge0\) on the specified diagonals, and any further sign premise of the caller. Reject non-finite inputs or results on this path. An implementation would separately establish all applicable length caps, layout, conjugation, contraction order and empty-sum conditions. These checks

establish the displayed finite comparison and its weaker relative variant since \((1+u)^J\ge1\). To use truncated slices instead, it suffices to budget \(|C-\widehat T|+stE\) against the tolerance with an independently certified **lower** bound on \(S\). Sign and zero still need separate tests.

For exact \(T\), rounding it once to nearest is one possible source of \(C\). When \(J\ge1\) and the nonzero exact result and its rounded value are in the normal range, \(|C-T|\le u|T|\le uS\). For a result below the normal range the absolute error is at most \(\eta/2\), sufficient on loss lines. For zero use zero. On the remaining cases the explicit test

decides acceptance for that candidate. Exact binary64 conversion can be implemented by comparing the two adjacent dyadics with the integer numerator after a shift, choosing the nearer and breaking ties by even parity. An interface implementing the stipulated predicate must be able to reject calls outside its domain.

This is a prospective arithmetic replacement; no substitution in an external certificate or its audit has been made.

### Scope of the formal proof

`ArithModelOzakiClosure.lean` is a standalone Std source for Lean 4.34.1, delivered as `uncompiled_source`. It proves the algebra for one entry. In the module `Within x r` means \(-r\le x\le r\). The word operations are specified on integers with explicit modular reductions.

| Statement | Mathematical content |
|---|---|
| `wordSumEq`, `recover`, `blockExact` | Reduction after every product and addition, centred lifting, capacity established from the digit bounds. |
| `decodeBound`, `ozakiExact` | Magnitude of a signed radix expansion and distributive equality of all \(k^2\) reconstructed terms with the exact grid dot. |
| `wordGrid`, `wideExact` | Modular reduction inside both slice sums, then exact recovery under the second capacity. |
| `ozakiBound` | Denominator-cleared sharp uniform inequality for all input numerators and representations satisfying the remainder conditions. |

In detail write \(x_i=X_i/(QD),\ y_i=Y_i/(QD)\) with \(D\) a positive common multiple of the rational denominators. The two residual hypotheses are \(|X_i-Dz(x_i)|,|Y_i-Dz(y_i)|\le D\), proved by the clipping construction. Only the column bound \(|Y_i|\le QD\) is needed once these hold. The conclusion is

\[
 \left|\sum_i X_iY_i-D^2P\right|
 \le n\{D(QD)+((Q-1)D)D\}.
\]

Dividing by \((QD)^2\) gives exactly \(E(n,k,B)\). Rewriting by `wideExact` gives the same statement for the fully modular sum. The proof accepts digits and remainder certificates. The construction of those certificates, the limb implementation, binary encoding, the finite-contract comparison and connection to the external program are separate mathematical

arguments above. The module imports no external audit definitions and makes no assertion of binary correspondence.

## Exact inertia and loss of strict positivity

### Exact Schur and inertia criterion

Write \(\operatorname{In}\) for the triple of positive, negative and zero counts. Over the rationals let

\[
 M=\begin{pmatrix}A&B\\B^T&C\end{pmatrix},\qquad
 T=\begin{pmatrix}I&-A^{-1}B\\0&I\end{pmatrix},\qquad S=C-B^TA^{-1}B,
\]

with \(M\) symmetric and \(A\) invertible. Multiplication gives \(T^TMT=A\oplus S\). Since \(T\) is bijective it preserves maximal positive and negative subspace dimensions and nullity. Hence \(\operatorname{In}M=\operatorname{In}A+\operatorname{In}S\), including zero pivots in the final block. A singular proposed pivot requires regrouping or a separate

nullspace argument. For complex Hermitian matrices use adjoints. Realification of each complex eigendirection gives two real directions of the same sign.

If \(A\prec0\) has order \(r\), then \(n_-(M)=r\) exactly when \(S\succeq0\). Strict positivity of \(S\) requires in addition zero nullity. For example, if \(C=Q-\gamma W\), \(W\succ0\), \(\gamma>0\), and \(Bx=0\) encodes the side conditions, then on that kernel \(x^TQx\ge\gamma x^TWx\). This is one precise way an index bound can pay for a coercive estimate.

It also works with a certified lower form \(M_0\preceq M\) satisfying \(n_-(M_0)\le r\), since any negative subspace for \(M\) is negative for \(M_0\). The alignment is essential. For \(\operatorname{diag}(-1,1)\) the single condition that the second coordinate vanish leaves a negative line. A dimension count alone cannot select the right constraints.

**Obtaining the enclosure from uncertain blocks.** Take a rational inverse \(K=A_0^{-1}\) at the centre and perturbations \(A=A_0+F,\ B=B_0+G,\ C=C_0+J\) bounded entrywise in absolute value by \(U,V,Z\). All pivot and trailing blocks are symmetric. Put \(P_0=KB_0\) and \(T_0=\left(\begin{smallmatrix}I&-P_0\\0&I\end{smallmatrix}\right)\). Multiplying out

\(T_0^T M T_0\) before enclosing gives the same pivot \(A\), cross block \(G-FP_0\) and trailing block

\[
 S_0+J-G^TP_0-P_0^TG+P_0^TFP_0,\qquad S_0=C_0-B_0^TKB_0 .
\]

Eliminating this new cross block gives the original \(S\) exactly. In particular the remaining inverse term is quadratic in the cross residual. If \(\||K|U\|_\infty<1\) in the maximum row-sum norm, the geometric series gives

\[
 |A^{-1}|\le N=(I-|K|U)^{-1}|K|,
 \quad |S-S_0|\le Z+V^T|P_0|+|P_0|^TV+|P_0|^TU|P_0|+D^TND,\quad D=V+U|P_0|.
\]

Indeed \(|(KF)^j K|\le (|K|U)^j|K|\) by induction. The same bound keeps every \(A_0+tF\) invertible for \(0\le t\le1\), hence preserves its inertia by continuity. The bars on matrices denote entrywise moduli. Symmetrise the final radius by taking the smaller of transposed bounds. The displayed sufficient condition may be conservative. The next test is exact

for the resulting box. Doing the congruence symbolically first can preserve cancellations that interval evaluation of two separate large terms loses.

**Sharp rational test for a Schur enclosure.** Suppose a verified calculation encloses the *complement itself* in the real symmetric box

\[
 S_0+E,\quad E=E^T,\quad |E_{ij}|\le R_{ij},
\]

where \(R\) is symmetric, entrywise nonnegative, and both tables are rational. For a rational target \(\eta\), every member strictly dominates \(\eta I\) if and only if

\[
 S_0-\eta I-D_s R D_s\succ0
 \quad\text{for every }D_s=\operatorname{diag}(s),\quad s_i\in\{-1,1\}.
\]

Necessity follows by taking these actual vertices. For sufficiency choose \(s_i\) to have the sign of \(x_i\), arbitrarily at zero. Then \(x^T E x\ge-|x|^TR|x|=-x^TD_sRD_s x\). The same proof gives the weak inequality. Negating every sign changes nothing. Thus in dimension \(m\ge1\), at most \(2^{m-1}\) tests of rational leading principal minors decide

strict positivity by Sylvester's criterion. For weak positivity test all principal minors. This is exact for the box. Loss of correlations can make the box larger than the attainable set. Applying the vertex rule before forming the complement would be unsound in general. For \(A=-1\), \(B\in[-1,1]\), \(C=0\), both endpoints give \(S=1\), whereas the centre

gives zero.

A cheaper sufficient test uses a rational invertible change of variables \(P\). Enclose \(P^T(S-\eta I)P\) by a centre \(G\) and radii \(U\), taking \(U=|P|^T R |P|\) if necessary. Check

\[
 G_{ii}-U_{ii}>\sum_{j\ne i}(|G_{ij}|+U_{ij})
\]

for every row. The inequality \(2|x_i x_j|\le x_i^2+x_j^2\) proves positivity. A candidate inverse triangular factor is useful even if it was found approximately, provided its entries are fixed as rationals and the bounds are recomputed. Rejection here can trigger the sharp test on a small unresolved block.

**Sharp scalar cancellation threshold.** For a pivot \(s=c-q\) with two independently uncertain terms \(c\pm u\), \(q\pm v\), the attainable interval is exactly \([s-u-v,s+u+v]\). Strict positivity survives precisely when \(s>u+v\), and either nonzero sign survives precisely when \(|s|>u+v\). The endpoints use opposite errors. With relative error budgets

\(u=\epsilon|c|, v=\epsilon|q|\), the relative condition number for nonzero \(s\) is \((|c|+|q|)/|s|\). This threshold concerns uncertainty in the operands. It does not assign independent errors to correlated expressions.

### An exact failure and recovery using representable inputs

Set \(d=2^{-56}\), \(b=1+3\cdot2^{-28}\), \(c=1+3\cdot2^{-27}+2^{-52}\) and

\[
 M=(-1)\oplus H,\qquad H=\begin{pmatrix}1&b\\b&c\end{pmatrix}.
\]

All entries are binary64 numbers. In the binade starting at 1 the spacing is \(16d\). Above the grid point \(1+3\cdot2^{-27}\), the exact square \(b^2\) lies \(9d\) higher. Rounding to nearest therefore gives \(c\). A separately rounded product followed by subtraction returns zero. The true pivot is \(7d\). A fused evaluation of \(c-b^2\) with one final

rounding gives \(7d\) exactly. Directed bounds on the separate product give a pivot enclosure \([0,16d]\), which cannot certify strict positivity. In the cancellation criterion the product error alone reaches the margin.

Now allow \(c'=c+e\) with \(|e|\le d\). Pin the first coordinate of \(M\) to zero. The exact factorisation on the remaining coordinates is

\[
 H(e)=\begin{pmatrix}1&0\\b&1\end{pmatrix}
       \operatorname{diag}(1,7d+e)
       \begin{pmatrix}1&b\\0&1\end{pmatrix}.
\]

The inverse right factor is the rational shear with upper entry \(-b\). After congruence the second pivot lies in \([6d,8d]\), so interval Cholesky can enclose its square root in \([2\cdot2^{-28},3\cdot2^{-28}]\) just by squaring endpoints. Inertia is \((2,1,0)\). On the pinned plane the least eigenvalue is at least \(6d/(1+c+d)\), since the determinant is

at least \(6d\) and the largest eigenvalue is at most the trace. At \(e=-7d\) a null direction appears. At \(e=-8d\) there is an extra negative direction, and no precision increase can prove positivity uniformly over a box containing that member.

For a real failing sample, retain its variable map, source intervals and dependencies, lowered diagonal, pivot order, requested shift and first rejected comparison. Replay the same bound with exact rational centres, then propagate the source intervals through a verified congruence. A passing replay isolates avoidable numerical loss only if it proves the

original target on the same admissible inputs. A failing box calls for tighter enclosures or a feasible counterexample. A negative vector for a lowered surrogate alone need not refute the underlying form. This witness establishes a mechanism and a repair on explicit data. No claim about observed external sample failures is made.

## Limits

The integer replacement and inertia test address two arithmetic obligations only. A finite rank test, a checked product or a register threshold cannot substitute for a uniform analytic estimate or an execution witness. No claim is made about the success, failure or stage status of any external Navier–Stokes certificate.

