# Finite observations do not determine continuum dynamics

The examples below stand on their own. They do not compare particular external papers, implementations or unmerged studies. The original source-specific analysis has been withdrawn because the underlying snapshots and cross-study references are not reproducibly identified.

The three algebraic examples use a determinant-one matrix, a unilateral shell shift and a finite modular shear register. The final matched pair concerns differing external forces; it is not a nonuniqueness example at fixed forcing.

**T2.** Three self-contained exact tests follow.

1. A nonzero residue implies a nonzero integer determinant. The matrices \(\left(\begin{smallmatrix}1&n\\0&1\end{smallmatrix}\right)\) all have determinant one. The input \((-n,1)\) has image \((0,1)\), so the least singular value is at most \(1/\sqrt{n^2+1}\). Even the entire residue matrix can be held fixed by taking \(n\) divisible by 10007.

2. With projection \(P\) and shell shift \(T\), \(PT(I-P)=0\) implies \(PT^j=(PTP)^jP\) for \(j\ge1\) by induction. The other block \((I-P)TP\) can still carry all the energy away. For scalar unit shift, unweighted norm and input \(e_0\), the squared error is exactly zero through \(N\) and one thereafter. Thus the limits in time index and resolution fail to

   commute even with exact forward closure.

3. For \(S_n=\sum_{j<n}s_j\), the hidden differences are \(2^rY\), \(Y=\mathbb Z/2^m\). The quotient is reversible at \(n\) iff \(S_n2^rY=0\), since the inverse subtracts the same shear. Therefore \(R^*(n)=m-\nu_m(S_n)\), with the valuation truncated at \(m\). Over all prefixes the threshold is \(m-\min_{j<n}\nu_m(s_j)\) for \(n\ge1\), since prefixes are

   sums and letters are differences of prefixes. At \(m=1,s_j=1\) the endpoint cost returns to zero after two steps while the path still costs one bit.

**T3. A matched pair for genuine forcing.** On the unit three-torus take any finite family of real linear spatial measurements on smooth solenoidal fields. For \(d\) measurements choose \(d+1\) modes \(e_j=(\sin(2\pi j x_2),0,0)\), \(1\le j\le d+1\). Rank-nullity gives a nonzero combination \(v\) invisible to every measurement. Compare the zero solution with

\[
 u(t)=a(t)v,\qquad p=0,\qquad f(t)=a'(t)v-\nu a(t)\Delta v,\qquad a(0)=0.
\]

Both satisfy the exact positive viscosity equations with their respective forces, because convection vanishes. Every measured velocity agrees at every time. With \(a(t)=t\), \(f(0)=v\) and \(f\) has a nonzero solenoidal component also at positive times, by pairing with \(v\). It cannot be absorbed into pressure. If measurements of the force itself are

included, annihilate their values on both \(v\) and \(\Delta v\) by adding enough modes. The observation histories remain identical. With \(a(t)=t/(1-t)\) on \(0\le t<1\), the same invisible direction gives unbounded velocity and a singular source. This last example makes no claim for forces regular through the endpoint. It exhibits precisely the price of

leaving the forcing class unrestricted.

**T4. Separation theorem.** A property of completions is determined by an observation map exactly when it is constant on each fibre. Necessity follows by composition, sufficiency by defining the property on each observed value using any representative. The matched pair disproves determination of the unforced momentum identity by those measurements, even with

common initial data and positive viscosity. Any deterministic register updated only from their histories and a common word inherits the same obstruction. In the reverse direction one may keep the physical solution fixed and choose auxiliary shear zero or one at \(m=1\), obtaining different one-step thresholds. This last comparison uses the absence of a

prescribed coupling.

**No forced-flow inference.** These counterexamples concern the sufficiency of the named observables. They do not compare truth values of the full PDE theorems. A transfer would need an equation-preserving identification of the fields and the return, quantitative bounds on discarded directions and on any solenoidal forcing, compatible initial data, and

estimates uniform up to the physical limit. A continuum certificate would need to address those obligations through analytic hypotheses and enclosures. A residue, forward closure or a bit threshold alone supplies none of the missing estimates.
