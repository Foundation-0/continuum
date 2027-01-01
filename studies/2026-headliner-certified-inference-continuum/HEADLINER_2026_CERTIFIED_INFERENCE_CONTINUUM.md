# From consistent inference to certified continuum mechanics

## Exact arithmetic, finite rank elimination and the resolution of a blow-up obstruction

### Abstract

A positive number printed by a verifier can coexist with an incorrect negative index, an unresolved observation or an invalid score. We give an exact criterion for the information carried by two reported lower bounds.

For a retained margin $M$, an eliminated gap $\gamma$, an arithmetic radius $\eta$ and an approximation defect $\delta$, the greatest uniform lower bound in an independent error box is

$$
c=\min\{M,\gamma-\delta\}-\eta.
$$

The margin $M$ already pays the defect. The criterion is sharp even for two lines. We derive the score, propagate a nonuniform arithmetic budget, and transfer the result to a continuous symmetric form on the completion of a rational core. A single worked calculation joins a sign cube, a certified exponential, an integer matrix product and a guarded observation.

Its lower bound is $1/4$.

Four exact counterexamples separate the hypotheses. The application to a particular fluid certificate requires additional analytic and execution evidence.

## 1. What is being certified?

Take rational vector spaces $X_0,N_0$ with positive definite rational energy forms $G_X,G_N$, and put $D=X_0\oplus N_0$. The dimension of $N_0$ is finite. Write $G$ for the direct sum and $B[u]=B(u,u)$ for a symmetric form. The retained space is the kernel of specified side conditions. A verification must identify this kernel and a complementary space.

A dimension count on its own cannot do this.

Use as tests $V$ the disjoint union of all nonzero rays (modulo nonzero rational scaling) in the two summands. Orient a reading of a form $B$ by

$$
q_B([u])=\sigma(u) B[u]/G[u],\qquad
\sigma|_{X_0}=1,\quad \sigma|_{N_0}=-1 .
$$

These ratios are independent of representatives. The set of tests need not be finite. A finite proof can cover it by identities of forms, bounds on tails and inequalities on coefficients. Sampling finitely many rays cannot substitute for that proof. Coordinate changes transport both forms and both subspaces.

A **Hardware-Certified Inference-to-Continuum Verification System** $(S,E,Q,R^*)$ has the following data.

* $S:\mathbb Q\to\mathbb Q$ scores a displacement. The measured energy of an amplitude $t$ on a test $v$ is $S(t)q_B(v)$. This multiplication is the specified coupling. A physical identification of the amplitude and the form must be supplied.

* $E$ is an executed path, including rational gains $a_i$, local allowances $b_i$ and signed error witnesses $e_i(v)$ for $0\le i\le L$ where applicable. The rational reference reading is $I(v)$. The report is $H(v)=I(v)+e_L(v)$.

* $Q$ records the split, the report floors, the rational defect allowance and a finite sequence of rational readings $P_0,\ldots,P_m$ on the same tests. The projected reading is $P_0$, the fine reading $F=P_m$. In the form application $F=q_B$ on the core. This is a representation requirement, independent of the sign of $B$.

* $R^*$ is a resolution threshold for a specified family of observations and guards. The run records its actual resolution $R$. Both are natural numbers, with larger values retaining more detail.

The scalar theorem also works for arbitrary labelled tests. The form interpretation and the complete coverage of the rays are additional data for the continuum corollary. In particular, the scalar theorem cannot create a missing direction.

### The four hypotheses

**H1. Score consistency.** $S(0)=0$, $S(1)>0$, $S(-x)=S(x)$ and

$$
 S(x+y)+S(x-y)=2S(x)+2S(y) \qquad (x,y\in\mathbb Q).
$$

The last identity expresses additivity of cost after averaging over a reversed input. It is a substantive consistency condition.

**H2. Arithmetic soundness.** The path starts with $e_0(v)=0$. For every stage and every test,

$$
 a_i,b_i\ge0,\qquad |e_{i+1}(v)|\le a_i|e_i(v)|+b_i .
$$

All arithmetic, conversions and final extraction must be covered. A starting uncertainty can be entered as a first stage with gain zero. Section 4 gives the evidence needed to construct such a path. Set $\eta_0=0$, $\eta_{i+1}=a_i\eta_i+b_i$ and $\eta_{\rm hw}=\eta_L=\eta$.

**H3. Two certified blocks.** With $\gamma=\gamma_{\rm coerc}$ and $\delta=\delta_{\rm defect}$,

$$
 \delta\ge0,\quad |P_0(v)-I(v)|\le\delta,\quad
 H(v)\ge
 \begin{cases}
 M+\delta & v\text{ retained},\\
 \gamma & v\text{ eliminated},
 \end{cases}
 \qquad \gamma>\eta+\delta .
$$

Here $\gamma$ is a lower bound on the magnitude of the reported negative block in its energy units. The retained raw bound is debited by $\delta$ before publishing $M$. If both blocks share one raw floor $g$, take $M=g-\delta$ and $\gamma=g$. Never use the raw floor as the debited one.

**H4. Preserved observation.** $R\ge R^*$ and, under this guard, $P_{j+1}(v)=P_j(v)$ for every refinement step and every test. A way to prove the local equalities is to have an observation $\pi_j$, a refinement $d_j$ with $\pi_j=d_j\pi_{j+1}$, and decoders satisfying $p_{j+1}=p_jd_j$ on reachable observations. Then $P_j=p_j\pi_j$ commutes with refinement.

A deterministic evolution also requires $\pi_j T=\bar T_j\pi_j$ and fibre-constant guards and output labels. A quotient inverse alone gives no information about an arbitrary hidden label. Approximation errors belong in H3 before exact transport.

## 2. The master bridge and its exact converse

**Theorem 1.** Assume H1 to H4 and $M>\eta$. Then $S(t)=k t^2$ with the unique scale $k=S(1)>0$. For every test and rational amplitude,

$$
 F(v)\ge c>0,\qquad F(v)S(t)\ge c k t^2,\qquad
 c=\min(M,\gamma-\delta)-\eta,
 \quad
 \eta=\sum_{i=0}^{L-1} b_i\prod_{j=i+1}^{L-1}a_j .
$$

**Proof.** Fix $x$ and put $s_n=S(nx)$. H1 gives $s_{n+2}=2s_{n+1}+2s_1-s_n$. Starting with $s_0=0$, induction gives $s_n=n^2s_1$. Reversal extends this to integers. For $t=p/q$, $q>0$, compute $S(qt)=q^2S(t)=p^2S(1)$. Conversely every positive multiple of the square satisfies the four score clauses. Normalising by the unit removes the sole free coefficient.

Induction using nonnegative gains gives $|e_i|\le\eta_i$. Appending one stage multiplies every preceding summand by its gain and inserts its own allowance with empty product one. This proves the displayed formula, including the empty path. For a constant pair $(a,b)$ it is $bL$ when $a=1$ and $b(a^L-1)/(a-1)$ otherwise. H4 telescopes. Hence

$$
 F=P_0\ge I-\delta=H-e_L-\delta\ge H-\eta-\delta .
$$

The two floors give $M-\eta$ and $\gamma-\delta-\eta$. Both are positive. Multiplication by the determined score finishes the proof. $\square$

**Theorem 2.** Take nonnegative allowances and gains, the arithmetic recurrence of H2 and faithful refinement as in H4. Suppose both blocks are populated and only the two report floors and the independent closed error intervals are known. Strict positivity for every compatible pair of readings holds **if and only if**

$$
 M>\eta\quad\text{and}\quad \gamma>\eta+\delta .
$$

In particular equality at either limiting threshold permits a zero direction.

**Proof.** At the floors, the two worst-case expressions are $M+\delta-u+w$ and $\gamma-u+w$, with $|u|\le\eta$, $|w|\le\delta$. They are simultaneous minima at $u=\eta$, $w=-\delta$. The path $e_i=\eta_i$ attains the arithmetic endpoint. Take both reports at their floors, subtract $\eta$ for the ideals, subtract $\delta$ for the projections and use identity refinement.

On two rational lines these are genuine diagonal forms after reversing the second sign. The smaller minimum is exactly $c$. This proves optimality and necessity. Sufficiency follows from the same two inequalities. $\square$

This converse quantifies over all errors permitted by the information. Correlations, larger actual reports or an absent block can change the answer for an individual problem. The four hypotheses are independently needed for the **joint guarantee** in Theorem 1, as shown in Section 6. They need not hold for every true sign statement.

## 3. From the rational core to a continuum obstruction

**Corollary 3.** Assume all the hypotheses of Theorem 1, including its strict margin test. Suppose the fine form on $D$ extends to a continuous symmetric real bilinear form on the real Hilbert completion $X\oplus N$ of the energy space. Suppose the identified closed constraint space is precisely $X$ and the rational subspaces are dense in the corresponding summands. Then

$$
 B[x]\ge cG[x],\qquad B[n]\le-cG[n]\quad (x\in X,\ n\in N).
$$

The negative index equals $\dim N$. The constrained equation $B(x,y)=\ell(y)$ for all $y\in X$ has at most one solution in $X$.

**Proof.** Multiply the ray bounds by the positive energy, include zero, and pass to limits along rational approximants in each block. Every negative definite subspace projects injectively to $N$, since a nonzero vector in the kernel would lie in $X$. The subspace $N$ itself attains the bound. In fact

$$
 B(x+n,x-n)=B[x]-B[n]\ge c(G[x]+G[n])
$$

by symmetry, excluding a radical even with mixed terms. Subtract two constrained solutions and test with their difference. Coercivity forces zero. $\square$

The same argument applies to the report and ideal forms when they extend continuously as symmetric forms on the same split. Indeed the report floors are positive and subtracting the arithmetic radius still leaves both positive. Without extensions the argument is confined to the rational core. For every convex interpolation between report and fine the two block signs persist.

Thus in finite dimensions the entire inertia is unchanged, with no assumption about individual eigenvectors. An arbitrary pivot order can still fail. A certificate by congruence must exhibit an invertible map and transport the side conditions. For example, a block $A\succ0$ with cross term $C$ gives

$$
 A[x+A^{-1}Cn]+(D-C^*A^{-1}C)[n]
$$

for the form $A[x]+2\langle x,Cn\rangle+D[n]$. Bounds on the two diagonal forms must be in the transported energies. A bound on entries without this conversion does not control the rays.

**Conditional blow-up obstruction.** If a separate evolution proof supplies a differentiable nonnegative energy $Y$ and a retained perturbation $x(t)$ with

$$
 Y'(t)+B[x(t)]\le f(t),\qquad \int_0^T |f(t)|\,dt<\infty ,
$$

with the usual integrated energy inequality (for example by absolute continuity on compact subintervals), then for $t<T$

$$
 Y(t)+c\int_0^t G[x(s)]\,ds\le Y(0)+\int_0^T |f(s)|\,ds .
$$

This excludes divergence of these two quantities under the stated control. A continuation criterion linking them to a singularity would be another theorem. No evolution inequality follows from the sign cube.

## 4. Constructing an arithmetic certificate

Use a specified rounding semantics as in `ArithModel` and view `Prog` as the set of possible successful returns. Bind is relational composition. Require an actual successful trace and check its membership, including ordering, data identity, failed guards and all intermediate ranges. A universal bound for an empty return set cannot certify a run.

A guarantee for every run requires coverage of every allowed return. Library tests and a machine description alone do not establish membership.

Let $T_i$ be an ideal stage with Lipschitz constant at most $a_i$ on an enclosure containing both inputs. Suppose every accepted output at the computed input is within $b_i$ of the ideal output there. Adding and subtracting that ideal output proves the H2 inequality by the triangle inequality.

For vector intermediates let $r_i$ be the actual norm of the error relative to the reference computation. With exact input, $r_0=0$ and $r_{i+1}\le a_i r_i+b_i$, so induction gives $r_i\le\eta_i$. For $L>0$ choose the rational witnesses $e_i=\eta_i$ for $i<L$. Include the final scalar extraction among the stages and choose $e_L=H-I$.

Then $|e_L|\le a_{L-1}\eta_{L-1}+b_{L-1}$ as required. For $L=0$ the report equals the reference. Irrational intermediates can be enclosed outwards by rationals. An irrational final target requires a rational reference reading with a separately proved approximation defect or a uniform family of rational certificates and a limit argument.

A rational bound is never an assertion that a transcendental value is rational.

For a precision $p$ and binade $2^{h-1}\le|z|<2^h$, a **proved** allowance of $U$ units in the last place at the exact output gives $b=U2^{h-p}$. Take the maximum spacing over all intersected binades, including the fixed least subnormal spacing near zero. Reject undefined operations, nonfinite returns, unbounded ranges and unverified changes of rounding semantics.

A rational interval $[l,u]$ for $z$ also certifies a recorded result $y$ directly with $b=\max(|y-l|,|y-u|)$. This can replace a global library claim for that call.

For matrices, use a submultiplicative norm. With $\widehat A\widehat B-AB=(\widehat A-A)\widehat B+A(\widehat B-B)$ and both input errors at most $r$, one can use $a=\|\widehat B\|+\|A\|$ or certified upper bounds. Carry unchanged registers by taking the maximum with one.

In the row sum norm, an inner dimension $n$, output width $w$, absolute product errors $p_0$ and addition errors $s_0$ give $b=w(np_0+(n-1)s_0)$ for $n\ge1$ products accumulated from the first product. This follows by summing the local errors in each dot product. A different reduction or a fused operation needs its own bound.

For a final quadratic readout in coordinates with $G[u]\ge\lambda\|u\|_2^2$, $\lambda>0$, a symmetric error $D$ satisfies

$$
 |D[u]|/G[u]\le\|D\|_\infty/\lambda
$$

by $2|u_i u_j|\le u_i^2+u_j^2$ and symmetry. Include this gain or prove the ratio directly in the congruence chart.

An exact integer splitting variant of the Ozaki approach uses signed digits $A_i,B_j$ of magnitude below $b$ and exact common denominators $d_A,d_B$. By distributivity,

$$
 AB=(d_A d_B)^{-1}\sum_{i,j} b^{i+j} A_i B_j .
$$

Every partial sum of a limb dot product is bounded by $n(b-1)^2$. Check it against the signed accumulator maximum, include all limb pairs and recombine in exact integers. The local product allowance is then zero. Truncation, decoding, storage and conversion get separate checks. This argument gives no blanket guarantee for a device.

For a protected word use a quadratic over the field of order $65521$ at the five points $1,\ldots,5$. With at most one corrupted lane, any two four-match candidates agree in at least three places, so they coincide. Decode the intercept in a previously fixed injective range.

At two errors the word $(0,0,2,6,0)$ can come from zero and also agrees four times with $(i-1)(i-2)$, whose intercept is two. The channel premise matters even for deterministic arithmetic.

## 5. Four specialisations on one path

For precision about functoriality, use the free path category of reachable, typed certificate states, including all registers, guards and the current chart. Objects carry four views. Each legal edge must induce a well-defined map on each view, with unchanged views acting by identity. This is checked by constancy on fibres or by retaining the required typed input.

Each view sends a path to the composite of its edge maps. Empty paths give identity maps and splitting a path gives composition by associativity. The arithmetic view also carries the affine radius map $r\mapsto ar+b$, with composition $(a',b')\circ(a,b)=(a'a,a'b+b')$. The following maps give concrete instances. These are functors on the specified certificate paths only.

**I. Inference.** On five labels, independent sign reversals act transitively on all $32$ words. Invariant probability weights are $1/32$. The map $u\mapsto(\varepsilon\mapsto\sum_j\varepsilon_j u_j)$ pulls the mean square back to $\sum_j u_j^2$ by cancellation of cross terms.

For a term with distinct indices, reverse the sign at just one of those indices to pair equal weights with opposite contributions. The even part of a loss represented on a single label by a symmetric bilinear pairing is quadratic by bilinearity. It obeys H1 after a positive choice of scale. Reversal of the loss itself removes the invisible odd part.

A finite heat example sends $(x,y)$ to $((3x+y)/4,(x+3y)/4)$. In sum and difference coordinates this is $(s,d)\mapsto(s,d/2)$, so it preserves the mean and loses $3d^2/8$ of the squared energy. This finite example supplies the amplitude and energy convention.

**II. Coercivity.** Fix the unit score $S(1)=1$. Write $k$ locally in II to IV for a form coefficient independent of the score normalisation. Use $U(x,y)=(x+13y,y)$ and a tail $z$ of finitely supported rational sequences. Take energy $(x+13y)^2+y^2+\sum z_j^2$. Pull the signed form back along $U$ and leave the tail unchanged,

$$
 B_k=k\left((x+13y)^2-y^2+\sum z_j^2\right).
$$

Pullbacks compose in reverse order, giving a functor from the opposite category of charts. The retained constraint is $y=0$, the negative line $x=-13y,z=0$. Every oriented ratio equals $k$. At $k=3$ the finite matrix is $\left(\begin{smallmatrix}3&39\\39&504\end{smallmatrix}\right)$ with Schur pivot $-3$. At $k=2$ the pivot is $-2$.

The tail identity is exact at every support size and extends continuously to $\ell^2$ by convergence of squared norms. The chart is invertible with inverse shear $-13$. This is a complete infinite dimensional application of Corollary 3.

**III. Executed arithmetic.** Compute the integer chart products with two base-eight signed limbs per input and inner dimension two. The largest partial sum bound is $98\le127$, while seven signed bits would be insufficient for this uniform check. Recombine without a width limit. The matrix at $k=3$ can be scaled by $k/3$ exactly.

For a nonzero evaluation error set $l=\sum_{j=0}^8 2^{-j}/j!=17017969/10321920$. The exponential at $1/2$ is in $[l,u]$ with $u=l+(2^{-9}/9!)(20/19)$ since subsequent ratios are at most $1/20$. The interval lies in $[1,2)$ and $y_0=211/128$ is within $1/2048$ of each endpoint, one unit at precision twelve. Define the affine coefficient $k(q)=2+2048(q-l)$ on all rationals.

The reference uses $l$ and the report uses $y_0<l$. Only the projected and fine arguments $q$ are restricted to $[l,u]$. On both blocks the stages $(1,1/2048),(2048,0),(1,0)$ give

$$
 I=2,\quad H=7151/5040,\quad e_L=-2929/5040,\quad
 \eta=1,\quad 0\le k(q)-2\le 1/86184 .
$$

The last stage uses the exact chart identity on every ray. Choose $M=5/4$, $\gamma=4/3$, $\delta=1/32$. The two report surpluses are $1387/10080$ and $431/5040$. Thus $c=1/4$. Continuity in $q$ transfers the uniform inequality to $q=\exp(1/2)$ as well. The calibration is a constructed experiment.

**IV. Observation.** On pairs modulo eight apply $T(x,y)=(x+2y,y)$, observing $x$ and $y\bmod 2^r$ for $0\le r\le3$. Fine counting mass is invariant by inverse subtraction. Each observed cell has $2^{\max(0,2-r)}$ successors, since changing the representative adds multiples of $2^{r+1}$ to the first coordinate. Thus $R^*=2$ for a deterministic observed step and inverse.

The fine invariant $j=y\bmod4$ descends exactly from this threshold. Let $q=l+(u-l)j/3$ in III. Starting at $R=2$, put $P_i=k(q)$ at absolute resolution $r=R+i$ for $i=0,1$. Refinement and the shear preserve this reading. The same label selects the amplitude update $t\mapsto gt$, where $g=1/2$ for $j=0$ and $g=1$ otherwise. The energy with its recorded loss satisfies

$$
 k(q)(gt)^2+k(q)(1-g^2)t^2=k(q)t^2 .
$$

The update descends through the observation and the losses telescope under composition. The mean and difference channels in I realise the first guarded contraction on the difference channel. At $r=1$ the representatives $(0,0)$ and $(0,2)$ have different guards and successors. Resampling representatives may create observed uncertainty even when the fine map is a permutation.

A conserved label and a decreasing amplitude energy are distinct statements.

## 6. Four single omissions

Take one retained and one eliminated line, listed in this order with the latter sign reversed. Use $S(t)=t^2$, a single stage $(a,b)=(1,1)$, $M=2$, $\gamma=3$, $\delta=1$, $R=R^*=1$, one refinement, $H=(3,3)$ and $I=P_0=F=(2,2)$. Thus $\eta=1$ and $c=1$. The following changes keep $M>\eta$ and each of the other three hypotheses.

| Omission | Changed data | Failure |
| --- | --- | --- |
| H1 | $S(t)=t^4$ | Pooling at $(1,1)$ gives $16$ versus $4$. At $t=1/2$, $FS(t)=1/8<1/4=ck t^2$ with $k=S(1)$. |
| H2 | Retained $I=P_0=F=-1$, same report | The drift $4$ exceeds the allowance and the gap. The retained sign is wrong despite zero projection defect. |
| H3 | Eliminated $H=\gamma=1/2$, $I=P_0=F=-1/2$ | Drift one is allowed. The physical report is $-1/2$ and the physical fine value is $+1/2$. The negative index changes. Only the separation clause of H3 fails. |
| H4 | $R=0$, retained $F=-1$, unchanged projection | The guard is false. Two hidden representatives can share the projected value two, with fine values two and minus one. |

For the last row take the first coordinate modulo two and hide the low bit of the second, then use the shear $(x,y)\mapsto(x+y,y)$ modulo two. The fine sign label depends only on that bit. The coarse decoder always selects the zero representative. The threshold is one by the same fibre calculation. These minimal two-line examples show irredundancy of the four groups.

The arithmetic drift and elimination failure are synthetic.

## 7. Evidence and limits

The following locators refer to the supplied snapshots. The proofs above use the displayed hypotheses directly.

1. The inference manuscript’s *Paper-to-Lean map* (`manuscript/CLAIMS.md`, results 1 to 3) distinguishes a consistent premise from identification under a chosen equivalence.

   In the determination text, `Physics/Cascade/Opening.lean`, `Balanced`, `Matches` and `Score.Facts` use the pairing and fix the even part. `Determination.lean`, fields `counting` and `informative`, singles out $d=2$ for informative sets. Counting just one of the two trivial sets as well permits $d=1$.

   The heat result `Equilibrium.Heat.exact_class` in `Physics/Thermal/Boundary.lean` concerns its specified answer relation and consistency premise. The heat step in Section 5 is a finite illustration.

2. L. Alpöge and T. Buckmaster, *Finite-time blow-up for the Navier-Stokes equations*, accompanying formal package, `NOTICE`, `CoerciveChallenge.lean` and `CellLayerChallenge.lean`. The implication in `Solution.lean`, lines 350 to 354, needs an instance of `CellSystemCondition` with fifteen conditions.

   The accompanying audit, `ASSUMPTIONS.md`, distinguishes specification, source, tested and measured evidence. See also `ArithModel.lean` and `Audit/Common/Prog.lean`. The separate verification report (`STATUS.md`, summary and Stage 13) dated 31 December 2026 records 328 of 866 conditions proved, with 0 of 64 at Stage 13 and 29 of 30 structural conditions in a trial.

   This status concerns that separate effort. It supplies no completed elimination here.

3. B. Gladman, V. Innocente, J. Mather, K. Ozaki and P. Zimmermann, *Accuracy of Mathematical Functions in Single, Double, Double Extended, and Quadruple Precision*, August 2026, Sections 1 to 3. Exhaustive unary binary32 results concern the tested configurations. Larger formats and bivariate searches give largest known errors.

   Upward rounding of a table entry cannot prove coverage of unseen arguments. *Exact graph state for late queries and noisy cycle observations*, Theorem 3, gives the five-lane recovery argument with the fault condition on the aggregated cycle.

4. *Shear, bounded transfer and the resolution of a cascade*, Theorems 2 and 3, separates an observation horizon from fine evolution. *The Guarded Contractive Quotient & Finite-Defect Obstruction Calculus*, Parts I and III, supplies the storage identity and the requirement that decorated observations agree on fibres.

**NO_FORCED_LINK.** The necessary and sufficient statement is the robust box criterion. The scalar formalisation covers the score, the radius, preservation, transfer, sharpness and four omissions. The analytic extension, physical interpretation, coverage of computer program executions and the verification of any external data are separate obligations.

No empirical derivation of the Standard Model, proof of three-dimensional Navier-Stokes Millennium regularity or proof of an actual singularity is claimed. An application needs its own complete certificate, control of unresolved modes, attribution of the measured quantity and a theorem connecting the constrained form to its evolution.
