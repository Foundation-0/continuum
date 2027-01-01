# Shear, bounded transfer and the resolution of a cascade

**Result.** One switched return gives three simultaneous observables. Its amplitude diverges in a summable clock. Its dual amplitude can decay or diverge according to a finite program. Its shear, reduced on a finite lattice, has an exactly countable loss of predictive information. An arbitrarily late change in the dual behavior can coexist with an identical resolution threshold for the entire observation path. There is no general decision procedure for the dual behavior in this family.

These are theorems about a constructed system. Stage A identifies exact pieces of the supplied manuscripts. Stage B specifies every additional coupling. In particular no paper is assumed to contain the assembled return. The proofs below do not rely on correctness of the proposed physical constructions. No claim of historical priority is needed.

## Stage A · Raw evidence and the extent of the identifications

The source is the supplied `openai/math` preprint snapshot. In the citations below `F1:162`, for example, means line 162 of the indicated `build/main.tex`, counting from one. Each quoted fragment is contiguous on that line. Ranges give context. The five Newtonian papers are ordered as in N5:368-375.

The source snapshot is not included or hash-pinned in this repository. The following references and quotations are historical notes, not independently replayable from this release. Theorems 1–3 have separate written arguments.

| File | Path under `refs/preprints/` |
|---|---|
| F1 | `Robust-blowup-in-unforced-3D-Navier-Stokes-I-Vorticity-preparation-by-potential-flows-December-28-2026/build/main.tex` |
| F2 | `Robust-blowup-in-unforced-3D-Navier-Stokes-II-Harmonic-fields-generated-by-vortex-layers-December-28-2026/build/main.tex` |
| F3 | `Robust-blowup-in-unforced-3D-Navier-Stokes-III-Pressure-feedback-in-a-viscous-shear-flow-December-28-2026/build/main.tex` |
| F4 | `Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/build/main.tex` |
| F5 | `Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/build/main.tex` |
| G1 | `Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/build/main.tex` |
| G2 | `Vacuum-gravitational-collapse-II-Gravitational-radiation-and-the-endpoints-of-null-infinity-December-30-2026/build/main.tex` |
| G3 | `Vacuum-gravitational-collapse-III-Vacuum-waves-and-the-focusing-of-light-December-30-2026/build/main.tex` |
| G4 | `Vacuum-gravitational-collapse-IV-Stabilization-by-focused-gravitational-waves-December-30-2026/build/main.tex` |
| G5 | `Vacuum-gravitational-collapse-V-Stable-attractors-and-curvature-growth-in-vacuum-collapse-December-30-2026/build/main.tex` |
| G6 | `Vacuum-gravitational-collapse-VI-Black-hole-formation-and-the-concealment-of-vacuum-singularities-December-30-2026/build/main.tex` |
| N1 | `Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex` |
| N2 | `Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/build/main.tex` |
| N3 | `Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex` |
| N4 | `Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/build/main.tex` |
| N5 | `Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/build/main.tex` |

### 388 · Inverse transport, selection and return

* **F1:162** `Y_\pm=y\pm r(\cos kz,\sin kz).` **F1:188** `diffusion damps this oscillation while preserving the mean`. At fixed height the differential is $I\pm rk\,u\otimes dz$, $u=(-\sin kz,\cos kz,0)$. Its increment squares to zero. F1:155-190 also uses a phase average of a pulled-back one-form, signed area and a pause. The two-dimensional damping operator below is an added filter.
* **F2:14049** `C=\begin{pmatrix}101&10\\10&1\end{pmatrix}`. For $U_s(x,y)=(x+sy,y)$, this is exactly $U_{10}U_{10}^*$ in the Euclidean metric. It is symmetric with characteristic polynomial $t^2-102t+1$. F2:14038-14060 uses a slowed covering automorphism and approximation. Its torus is auxiliary.
* **F3:376** `-i\begin{pmatrix}1-bk&-E_k\\ E_k&-(1-bk)\end{pmatrix},`. Put $d=1-bk,\ E=E_k$. In the orthonormal complex frame $u=(1,1)/\sqrt2,\ v=i(1,-1)/\sqrt2$ the displayed matrix sends $u$ to $(E-d)v$ and $v$ to $(E+d)u$. Its square is $(E^2-d^2)I$. At $d=E>0$ the frozen exponential is $U_{2Et}$. Inside the band the eigenvalues are real and opposite. F3:370-381,18703-18717 distinguish the principal matrix, scalar factor and correction.
* **F4:407** `the shear $S_s=I+s e_1 e_2^T$.` **F4:390** `x_{i+1}=A x_i+b_i+f_{i+1},\qquad y_i=x_{i-1}`. With $p_i=Ay_i+b_{i-1}$ and $b_i=-Ap_i$, the homogeneous update on $(x,p)$ has both rows $(A,-A)$. Its square vanishes and its norm is $2|A|$. The reading has additional errors and memory in the fluid (F4:387-411).
* **F4:1377** `\qquad t_i=1+n^{-2}t_{i+1}\quad(1\le t_i\le E).` **F4:1386** `the common formal endpoint does not prescribe a physical`. F4:1366-1387 gives time, velocity, vorticity and fixed-profile energy units $\ell^2,\ell^{-1},\ell^{-2},\ell$. **F4:18479** `The estimate for the feedback variables leaves an infinite-dimensional` error (next line).
* **F5:243** `W(s+D)=R\cdot W(s)`. **F5:2088** `M\mathcal A(Y_0)=e^{2D}\mathcal A(Y_0).` **F5:2101** `gives a local stable manifold for each $y$, by the usual`. F5:237-246,1934-1942,2087-2117 give a returning ancient profile, a decaying subspace, a finite complement including time and translation generators, and a future tracking graph. We compute such a graph for a linear cocycle only.

### 390 · Duality, loss of contraction and limits of spectral data

* **G1:11435** `z\longmapsto z+c z^2+O(z^3),\qquad c>0 .` **G1:11444** `\|d\|\max(1,\|a^{-1}\|^{J+10})<1/2 .` **G1:11447** `the quotient action in this identification is \(m(a^{-1})^t\).` G1:11434-11449 gives the shrinking center jet, with reversed quadratic sign for expansion. The order-zero bound is lost at the tangent source.
* **G2:342** `and is the maximal globally hyperbolic development of data in \(\mathcal U\) with the angular model at all orders.` G2:323-342 invokes a smooth regular past leg and an open set of incoming news for existence.
* **G3:1169** `Its contact multiplier is $e^{\kappa L}$ with $\kappa>0$.` **G3:1194** `Every trapped invariant measure of the exterior has frequency rate` in a positive interval (next line). **G3:1725** `quotient is \(m_T a_T^{-{\mathsf T}}\).` **G3:1762** `\(\left(\begin{smallmatrix}a&b\\0&d\end{smallmatrix}\right)\).` G3:1167-1179,1193-1203,1720-1733,1760-1764 distinguish interior and exterior rates, reciprocal frequency, a further quotient line of multiplier $m_T$, and triangular graph transport. No nonzero shear follows from triangularity.
* **G4:229** `spectral space is \(I+\sigma A\), and the projected quadratic`. **G4:254** `No claim of an invariant nonlinear evolution on the` continued space (next line). G4:206-255 fixes a Hurwitz matrix first, then takes small $\sigma$. The interior linear estimate loses one derivative. Compatibility enters at G4:245-247. **G4:575** `x_{j+1}=T(x_j+B u_j),\qquad` **G4:576** `y_j=Cx_j+\sum_{i<j}D_{j-i}u_i .` **G4:597** `times \(e^{-2P}\). We therefore arrange a reverse group at`. G4:571-599 distinguishes full-history cancellation from actual delayed control and gives a discounted transpose for reverse spectral data.
* **G5:262** `model an echo of period \(P\) multiplies \(\mathcal K\) by \(e^{4P}\), while`. **G5:266** `\nu=\frac{4}{2-\kappa_*}.` G5:234-247,260-266 includes alignment, a sign-changing periodic factor, errors and an asymptotic emitter clock.
* **G6:30538** `\Phi(v,\theta)=(\lambda v,\widetilde F_v(\theta)),\qquad`. **G6:35163** `The \emph{sink} is a hyperbolic saddle in the full phase space.` G6:30533-30560 adds a contracting coordinate for stable plaques. Separately G6:35161-35169,35234-35239 concerns a sink with stable dimension two on the full ray dynamics and its role on an inner horizon. The two observations do not identify the plaques with that sink.

### 391 · Isolation, finite controls and computation

* **N1:2625** `In the free model at zero total energy it is the magnitude of the binary binding energy.` **N1:2631** `\omega=tK_f^{3/2}/c_K .` Here $K_f$ is split kinetic energy. The duration control needs the twist in N1:2635-2639.
* **N2:131** `(q,p)\longmapsto (p,-q+\nabla W(p)).` For $W(p)=s\langle p,p\rangle/2$ this is a quarter turn followed by the adjoint shear. N2:98-134 fixes negative energy and symplectic embeddings of finitely many disjoint closed balls with disjoint images, giving approximation by a regularized return to prescribed finite accuracy. **N2:15923** `(X_1,Y_1)\longmapsto (b_0 X_1-a,(Y_1+a)/b_0).` The packet cut moves a digit between two separated strings on slabs (N2:15909-15936).
* **N3:116** `(b,k,\xi)\longmapsto (b,\pi_{\mathcal A(b)}(k),\xi)`. **N3:118** `on its success set, with exact cell index and error $O(L^{-P})$ in base and offset.` N3:110-132 retains regular joint flux bounds and regularizes isolated binaries. **N3:662** `B=H_o-e=\tfrac12 M_T c^2,\qquad`. N3:650-672 assigns the isolated triple energy $-B$, equal to $-1/2$ in its units.
* **N3:9573** `The time-one flow of $g\,p_1(x)^2/2$ adds $g\,p_1(x)$ to` the position. **N3:9574** `It also moves the base along $X_g$ for time`. The shear conserves $g,p_1$ (N3:9573-9577). N3:11200-11220 requires margins on cell faces, bins and both toggles. This individual flow differs from the ideal cell action.
* **N4:1633** `V_k=g^k,\qquad L_k=V_k^p=2^{bk}.` **N4:1654** `\sum_{i=n}^k L_iV_i^{-3}`. N4:1623-1656 has $p=23/8$, an integer $b>0$ supplied by the construction, and a stop at a suitable band. **N4:1723** `Restarting at each encounter costs no storage between encounters.` N4:1664-1676,1695-1725 give similarity, replay and eventual certification of each finite part. **N4:147** `unconditional weights. It requires no identification of individual` launches with programs (N4:128-148).
* **N5:145** `Unitarity at each $h$ allows loss of tightness as $h\to0$.` N5:98-100,145-148 assumes zero collision probability and studies a limit of observed mass. A finite quotient entropy law needs its own proof.

### Two exact bridges before any modeling

1. For $A\ne0$ in the noiseless scalar example F4, specialize G4's displayed finite system by $T=A,\ B=1,\ C=1/A,\ D_1=-1,\ D_{k>1}=0,\ b_i=A u_i$. Consistency gives $x_i/A-u_{i-1}=x_{i-1}$. The full-past law $u_i=-A(y_i+u_{i-1})$ is precisely F4's predictor after multiplication by $A$. With forcing the reading differs by $f_i/A$. In general left and right inverses of reading and actuation give $T(I-BB^-C^-C)=0$. A permutation of all cells cannot realize this merger on an injectively encoded nontrivial state. A spare blank cell register suffices for a projected reset by swapping.
2. The shear $U_s$ appears literally in F4 and on the indicated pair in N3. In G4 take $A=-I+kN,\ N(x,y)=(y,0)$. Then $I+\sigma A=(1-\sigma)U_{k\sigma/(1-\sigma)}$ for sufficiently small positive $\sigma$ with $k$ fixed. The exact equality is on the prescribed linear block. Dividing by $1-\sigma$ recovers the same shear. This fixes the normalization and preserves the paper's order of choices. It gives no guarantee of a prescribed large shear within the allowable small parameter interval.

An earlier four-family comparison (not included in this repository; provenance unverified here) reportedly records the first predictor identity and the reset obstruction. The work below concerns the switched product, its coupling to a computation, and its finite-resolution consequences.

## Stage B · Theorem 1: a switched amplification and transition theorem

### Data and statement

Take two orthogonal copies $X,Y$ of a nonzero finite-dimensional real inner product space $V$, identified by a specified isometry $J_0:Y\to X$ before weighting. Give their sum the squared norm $h\|x\|^2+\|y\|^2$, $h>0$. Let $N=\iota_X J_0\pi_Y$, using the inclusion and orthogonal projection. In expressions involving both components the specified identification is implicit. Set
$$
 U_s=I+sN,\quad D=\rho\pi_X+\pi_Y,\quad
 g=(1-\rho)s,\quad G^2=1+h g^2,\quad G>0,\quad 0<\rho<1.
$$
Here and below projections used as endomorphisms include the inclusions. The handoff $R_g$ and return are
$$
 R_g(x,y)=G^{-1}(x+gy,y-hgx),\qquad
 B_g=R_g U_{-s}D U_s .
$$
The finite alphabet has positive $g$'s. Use the following two letters unless a specialization is specified.

| Letter $i$ | $h$ | $\rho$ | $s_i$ | $g_i$ | $G_i$ |
|---|---|---|---|---|---|
| 0 | 1 | $1/2$ | $8/3$ | $4/3$ | $5/3$ |
| 1 | 1 | $1/2$ | $24/5$ | $12/5$ | $13/5$ |

All operations are defined by the splitting, metric, isometry and scalar data. Under transport of these data by an isomorphism, compositions are conjugated and dual maps transform contragrediently. There is no preferred coordinate basis on $V$. Gates use a marked unit vector or a scalar copy. The order on real scalars, the clock and later a lattice and observation are extra data.

For clarity the following is **one step**, including the order of evaluation.

1. A finite table reads its finite state and the signs of finitely many scalar probes of the form given below. It selects $i$. The transfer state receives $B_i$. An inner perturbation receives a copy of $B_i$ and an outer covector receives $\eta B_i^*$, with $\eta>0$ and star denoting the dual pullback. A finite shear register, when present, receives $U_{s_i}$ reduced as in Theorem 2.
2. On the transfer section $x=0,\ y=A v,\ \|v\|=1,\ A>0$, set $E=A^2$ and let $J>0$ be a reservoir coordinate with $J'=J/G_i$. Use the isolated channel $AJ=1$. The clock advances by $A^{-p}$ for fixed $p>0$, evaluated before the transfer.
3. An instruction commits only on a pulse $E'-E\ge E$. The ratio $(E'-E)/E$ selects the bank of edits to apply to the read data. A failed pulse holds the program. A stopping state may end the cascade, or hold the tape and keep issuing letter 1. This convention is fixed in the table. The transfer and the edit are coupled in both directions.

**Theorem 1.** For this return the following statements hold.

* For every infinite driving word there is a unique stable graph over the first block. Off the graph the growing component has an exact product law. For the two letters, the graph slope encodes the entire word with a sharp, exponentially decreasing tolerance for decoding its first $n$ letters.
* On the isolated section every binary step enables one transition in the stated pulse convention. An infinite run has finite accumulation time $T$, with $A_n$ comparable to $(T-t_n)^{-1/p}$ by explicit uniform constants. The signed energy sum is constant and the normalized transfer stays compact. A bounded nonnegative physical energy budget for both components is impossible here.
* The inner stable perturbation decays. The outer operator norm is comparable to $\eta^n A_n/A_0$, including arbitrary switching. At $\eta=1/2$ the two constant words give opposite behaviors. The controller implements arbitrary finite transition tables and exact binary tape computation. One can arrange that divergence of the outer operator norm is equivalent to halting while $A_n$ diverges in finite time in either case.

### Proof · Factorization, non-normality and the graph

Since $N^2=0$, $U_{-s}=U_s^{-1}$. In a single identified pair, in the original weighted coordinates,
$$
 K_g=U_{-s}D U_s=
 \begin{pmatrix}\rho&-g\\0&1\end{pmatrix},\qquad
 B_g=\begin{pmatrix}a&0\\-c&G\end{pmatrix},\quad
 a=\rho/G,\quad c=\rho h g/G .
$$
Expanding the norm gives $\|R_g z\|_h^2=\|z\|_h^2$. Thus the gain comes before the rotation. On $(0,y)$, the increment in squared norm of $K_g$ is $h g^2\|y\|^2$. $R_g$ puts it all back into the second block. In orthonormal coordinates $K_g$ has off-diagonal $-\sqrt h\,g$. It has eigenvalues $\rho,1$, and $B_g$ has $a,G$. Both are non-normal for $g\ne0$, by comparing the first diagonal entries of the two Gram matrices. The common squared singular values of $K_g,B_g$ are the roots of
$$
 t^2-(\rho^2+G^2)t+\rho^2=0
$$
by trace and determinant. The shear alone has the same polynomial with trace $2+h s^2$ and constant 1. Each pair repeats $\dim V$ times. These polynomial descriptions are exact even for irrational roots.

Write $i_j$ for letter $j$, abbreviating its coefficients by subscripts $j$ in products. Define
$$
 H_n=\prod_{j<n}G_j,\quad D_n=\prod_{j<n}a_j=\rho^n/H_n,\quad
 r_j=a_j/G_j,\quad f_i(t)=r_i(hg_i+t).
$$
The index on $f_i$ always denotes the letter. Empty products are one. Then
$$
 P_n=B_{i_{n-1}}\cdots B_{i_0}
  =\begin{pmatrix}D_n&0\\-H_n b^{(n)}&H_n\end{pmatrix},\qquad
 b^{(n)}=\sum_{j<n}\frac{c_j}{G_j}\frac{D_j}{H_j}
        =f_{i_0}\circ\cdots\circ f_{i_{n-1}}(0).
$$
This follows by dividing the second component recurrence by $H_{j+1}$. In particular the squared singular values per pair have sum $D_n^2+H_n^2(1+(b^{(n)})^2/h)$ and product $\rho^{2n}$. All slopes are bounded by $M=(\max_i(c_i/G_i))/(1-\max_i r_i)$. Let $\beta(w)=\lim_n b^{(n)}$, which exists by geometric convergence, and let $\theta$ drop the first letter. Factoring the tail gives
$$
 \beta(w)-b^{(n)}=(D_n/H_n)\beta(\theta^n w),\qquad
 y_n-\beta(\theta^n w)x_n=H_n(y_0-\beta(w)x_0).
$$
On the graph the norm is at most $D_n\sqrt{h+M^2}\|x_0\|$. Off it the second component diverges in norm. This proves uniqueness among graphs of bounded forward trajectories for the **given** word. No differentiation of a discontinuous switch is involved.

For constant $i$ the slope is $b_i=\rho h g_i/(G_i^2-\rho)$. In the binary case $b_0=12/41,\ b_1=60/313,\ r_0=9/50,\ r_1=25/338$. On $I=[b_1,b_0]$ the increasing contractions $f_1,f_0$ fix the left and right ends respectively. Their images have gap
$$
 d=(b_0-b_1)(1-r_0-r_1)>0.
$$
All infinite slopes are in $I$, since iterating from any point of $I$ changes the limit by zero. Two different length-$n$ prefixes that first differ after $k<n$ equal letters have slope separation at least $d\prod_{j<k}r_j$. Equality in the global minimum $d\,r_1^{n-1}$ is attained by prefixing $n-1$ ones to $10^\infty$ and $01^\infty$. Endpoints belong to constant tails. Consequently a single measurement with arbitrary additive error of magnitude at most $\epsilon$ recovers every length-$n$ prefix exactly iff
$$
                     2\epsilon<d\,r_1^{n-1}.
$$
Disjoint enlarged intervals suffice. At equality their closest endpoints have a common midpoint reading. At a known prefix the remaining slope diameter is exactly $(b_0-b_1)\rho^n/H_n^2$. This identity links stable-manifold precision to the actual energy gain, even when the order of letters changes.

### Proof · Isolated transfer, finite time and robustness

The section gives $A'=G_i A$, so $AJ$ is invariant. With visible energy $e+E$ and binding energy $-J^{-2}$ the sum on the section equals any fixed $e$. Both absolute changes equal $h g_i^2 E$, with opposite signs. In the binary case the pulse ratios $16/9,144/25$ exceed one and are distinguished by a cut at 3. After dividing the nonconstant energies by $E$, their pair is exactly $(1,-1)$. The direction lies on the unit sphere, and $J\in(0,1/A_0]$. Their joint closure is compact. The signed energy function has a pole at $J=0$. Compactness here is for normalized data and the reservoir coordinate. A continuous real energy on a compact set is bounded, and if both energies were nonnegative each would be bounded by their fixed total. This identifies the necessary escape from either restriction.

Put $G_-=\min G_i>1,\ G_+=\max G_i$. On an infinite run $A_n=A_0 H_n$, and comparison term by term gives
$$
 \frac{1}{1-G_+^{-p}}\ \le\ A_n^p(T-t_n)\
 \le\ \frac{1}{1-G_-^{-p}},\qquad t_0=0.
$$
For a constant word the two-sided estimate specializes to equality using its own gain. A piecewise constant interpolation taking value $A_n$ up to the next event diverges as $t\uparrow T$. This is a finite-time singularity of the specified hybrid clock. Holding the step length at one instead gives no finite accumulation.

There is also an open set of diverging transfer trajectories. In the binary scalar case use $y>0,\ |x|\le y/8$. Here $c_i\le1/2,\ a_i\le3/10$, hence $y'/y\ge5/3-1/16>3/2$ and $|x'|/y'\le (1/5)|x|/y$. With $E=y^2$ the pulse still fires. For letter 0, $y'/y\le5/3+1/16<2$, and for letter 1, $y'/y\ge13/5-1/16>2$, so the same cut decodes the letter. Geometric comparison still gives finite accumulation. The exact law $AJ=1$ above is asserted on the section only. Removing selection ($\rho=1$ at fixed $s$) gives the identity. Keeping selection but dropping the handoff gives $K_g^n=U_{-s}D^nU_s$ for one fixed letter, uniformly bounded. A single large singular value would not suffice.

### Proof · Inner and outer evolution

The inner return has the preceding contracting graph. To see the dual construction intrinsically, put $a^{\rm tan}=B_i^{-1}$ on a space $W=X\oplus Y$. On $W\oplus W^*\oplus\mathbb R$ take the split action
$$
 (a^{\rm tan},\ \eta(a^{\rm tan})^{-*},\ \eta)
              =(B_i^{-1},\ \eta B_i^*,\ \eta).
$$
On the first two blocks evaluation of a covector on a vector scales by $\eta$. Antisymmetrizing gives the same multiplier for the canonical symplectic form. This realizes the tangent, dual quotient and line rule of G3, with a choice of splitting and tangent map. The inner $B_i$ is the inverse tangent step. It also gives exactly the discounted transpose pattern in G4 when the reverse matrix is $B_i$ and $\eta=e^{-2P}$. These are two algebraic identifications. The geometric meanings of their parameters are separate.

The outer product $Q_n=(\eta B_{i_{n-1}}^*)\cdots(\eta B_{i_0}^*)$ is $\eta^n$ times the dual of the product for the **reversed finite word**. The product formula and a two-dimensional Frobenius bound per pair give
$$
 \eta^n H_n\ \le\ \|Q_n\|\ \le\
      \sqrt{2+M^2/h}\,\eta^n H_n .
$$
A unit input supported on the second dual block already attains the lower bound in its second component. For one letter the sharp threshold is $\eta G=1$. At equality the product is bounded without decaying to zero. For a word with asymptotic fraction $u$ of ones the per-step growth factor tends, in the sense of the $n$-th root of the norm, to $\eta G_0^{1-u}G_1^u$. A root limit of one alone does not imply boundedness. The exact product decides boundedness. Even a decaying mode family can give transient gain. With letter 0 and $\eta=59/100$, the dual image of $(0,1)$ has squared norm
$$
        (59/100)^2\big((2/5)^2+(5/3)^2\big)>1
$$
although $\eta G_0=59/60<1$.

### Proof · A causal gate and an exact tape

Use a reset scalar copy of **the fixed** $B_0$ for every comparison with a cut $q$. Launch $(1,b_0+z-q)$. At the output the signed distance in the linear functional $y-b_0x$ is $G_0(z-q)$. The vanishing line is exactly the stable manifold for the constant return, and each side is invariant for that return. The reference value $b_0$ and all cuts are fixed rationals. A bounded number of probes is reused each step. This comparator uses no unknown future word. It is distinct from measuring $\beta(w)$. A finite sign table can read any finite input alphabet encoded by separated scalar centers and cuts. Given a finite transition function, store its state, read its symbol, let the transition label select the letter, and install the prescribed next state in the corresponding pulse bank. Induction realizes the transition function, including mergers. The full machine need not be reversible.

For an explicit unbounded tape encode a stack $d_1\cdots d_k$, top first, by $z=\sum_{j=1}^k d_j4^{-j}$, $d_j\in\{1,3\}$. These digits mean binary 0 and 1. Empty is 0. The nonempty top intervals lie in $[1/4,1/2)$ and $[3/4,1)$. Cuts $1/8,5/8$ tolerate any read error strictly below $1/8$ in input units. Equality can confuse empty and the single digit 1. The probes can use a fixed mesh, for example rounding to the nearest multiple of $1/16$. Use the exact stored value for edits
$$
       P_d(z)=(z+d)/4,\qquad L(z)=4z-d_1,
       \qquad L(0)=0 .
$$
Let $d(z)$ denote the top digit, taking $d(0)=1$ for blank. With $(l,r)$ the left and right stacks, the head at the top of $r$, the table reads the current state and $d(r)$, writes $d$ and moves as follows.

| Move | New stacks |
|---|---|
| Right | $(P_d(l),L(r))$ |
| Left | $(L(l),P_{d(l)}(P_d(L(r))))$ |
| Stay | $(l,P_d(L(r)))$ |

Deleting the current cell exposes its right neighbor. For a left move the old left neighbor becomes current, immediately followed by the written symbol. These two facts prove the table for all cases, including first visits to a blank. Induction on tape instructions proves exact simulation. Moving an unchanged nonempty top from one side to the other is precisely N2's digit cut with our radix. The affine linear part $\operatorname{diag}(b,b^{-1})$ factors as
$$
 U_{b-1} U_1^{\mathsf T} U_{b^{-1}-1} U_{-b}^{\mathsf T}
$$
by multiplication. Thus the transport itself uses the same shear primitive. Our radix and code do not implement N2's enlarged physical packets.

This construction compiles **every** binary Turing table. For a single interpreter one can store a finite list of state, scanned bit, successor, write and direction records followed by the current state and two strings. Scan for the matching record by comparing marked symbols in turn, copy the successor, and transfer the first symbols by the displayed rules. A delimiter and marked and unmarked versions of each symbol suffice. Inserting or deleting a symbol shifts the finite suffix by one, using a one-symbol carry or a sweep from the hole. These are finite-control scans. A finite working alphabet reduces to binary by fixed-width distinct blocks with the all-zero block blank, storing the offset and one block in the finite control. This gives a fixed universal table. No infinite string is needed at a finite step. Two real registers store rationals with potentially unbounded denominators. Uniform precision for reading the leading symbols gives no uniform precision for storage. Two strings equal for $k$ places can differ in the next digit by $2\cdot4^{-k-1}$, which $k$ pops expand to $1/2$. A deterministic machine with only finitely many total configurations must eventually repeat on an infinite run, precluding this unrestricted tape.

Finally choose letter 0 until halt, then letter 1 forever, with tape frozen. At $\eta=1/2$, the outer factors are $5/6$ and $13/10$. A finite transient cannot prevent eventual growth in the second case. By separation of slope addresses, $\beta(w)=b_0$ exactly in the first case. Each slope is computable to arbitrary absolute error by simulation and the tail bound. A total algorithm deciding divergence or this equality for encoded machines would decide halting. Indeed, given a halting decider, build a program that on input a program description loops if that program halts on its own description and stops otherwise. Running it on its own description contradicts either answer. This proves the claimed undecidability even for the fixed interpreter with varying input. If the stopping convention instead terminates the cascade at halt, finite-time divergence occurs exactly for nonhalting runs. Neither convention computes a value at an undefined post-accumulation state. This finishes Theorem 1.

### Exact specializations and what they use

* **388 shadow.** Choose $h=3,\rho=1/2,g=1$, giving $G=2$ by a rational rotation in the weighted metric. Group $k$ elementary returns into one observed step, $n=2^k$. Sample the clock on grouped steps with $p=2$, or divide the elementary clock by $\sum_{j=0}^{k-1}2^{-2j}$. Then $\ell=A^{-1}$ gives exactly F4's lengths, clock ratios and fixed-profile energy law $\ell^3 A^2=\ell$. The intensive amplitude squared is different from this integrated energy. The normalized section returns identically, the identity-rotation case of the return equation. One may postcompose both copies with the same isometry to rotate the profile. This preserves all norm formulas by commutation. The clock law alone supplies neither an ancient solution nor viscosity estimates.
* **390 shadow.** The dual rule above gives a contracting graph and an independently testable outer threshold on the same word. For G1's specific order-zero loss use the split rule with $a^{\rm tan}=bI,\ b>1$ on a two-dimensional tangent space (the scalar expanding branch, repeated twice) and $0<m\le1$ in place of $\eta$. The normal norm after $n$ steps is $m^n$ including the last line. Multiplication by the inverse tangent norm to power $j$ gives $(mb^{-j})^n$. At $m=1$ precisely order zero is lost. This is a separate specialization of the dual rule from $a^{\rm tan}=B_i^{-1}$. A center jet $z\mapsto z+cz^2-\delta$, $c>0$, has no fixed points for $\delta<0$, one double point at zero for $\delta=0$, and two points $\pm t$ with derivatives $1\pm2ct$ for $\delta=ct^2>0$. For $2ct<1$ inversion reverses their stability. Only the jet at zero is taken from G1. With $G=e^P$ the observable $A^4$ and clock exponent $2-\kappa_*>0$ give G5's model exponent, without the oscillatory profile. No statement here identifies these thresholds with black-hole formation or concealment.
* **391 shadow.** $E$ and $-E$ reproduce N1's free zero-energy split. N3:635-643,10202-10203 uses total mass one. For instance six equal masses give $M_T=1/2$. Taking $c=2A$ in the binding formula in fixed units gives $M_Tc^2/2=A^2$, equivalently $c=2$ and magnitude one in velocity units $A$. This matches the normalization of the binding term alone. $EJ^2=1$ has the similarity weights in N4, where the energy entering the conserved input is total encounter energy, distinct from our positive binding magnitude. For N4 write $g_{\rm N}$ for its speed ratio. Since $g_{\rm N}^{23}=2^{8b}$, group **23** encounters and use $8b$ binary doublings from the weighted return. On this subsequence starting at $A=1$, the speed ratio is $2^{8b}$, the $L$ ratio $2^{23b}$, the encounter time unit ratio $2^{-24b}$, the flight weight $L A^{-3}$ ratio $2^{-b}$, and the length weight $L A^{-2}$ ratio $2^{7b}$. Thus use $p=3$ for the encounter unit or $p=1/8$ for the long-flight weight, rational at grouped steps. The length weight has exponent seven in inverse remaining flight-clock time. This matches scale factors in a bound. Our tape persists between events, whereas N4 can replay. Neither the physical error budgets nor a universal output probability law follows from this simulation.

## Theorem 2: exact reversibility, conditional loss and equilibrium

### Which resolution?

We distinguish predicting a projected state, recovering an entire hidden state, and learning a switching history. Fix a word of shear parameters known to the observer, independent of the unresolved register. Start with finite abelian groups $X,Y$, a subgroup $W\le Y$, and homomorphisms $S_j:Y\to X$. At step $j$ use the shear
$$
 F_j(x,y)=(x+S_j y,y),\qquad Z=\pi_W(x,y)=(x,y+W).
$$
Write $C_k=\sum_{j<k}S_j$. This is exactly an ideal measured permutation of the form N3:116, with the chosen letter in the base and with an optional unchanged offset. For arbitrary finite groups, label the elements by distinct bit strings of one common length and fix all unused strings. This extends the permutation to all indices as in N3:10772-10782, with no circuit budget or physical realization asserted. All measures below are counting probabilities. Entropies use bits, $H(p)=-\sum_{p_j>0}p_j\log_2 p_j$, with conditional entropy the average over the conditioning cells. The discrete examples evaluate these logarithms by powers of two.

**Theorem 2.** The shear register, with its word fixed, is a volume-preserving bijection for counting volume at every step. The entire tape-and-transfer system is not asserted to be a permutation. For any finite set of observation times $\mathcal T$, starting uniformly in one $Z_0$ cell, the entropy of the observed tuple is exactly
$$
 H((Z_k)_{k\in\mathcal T}\mid Z_0)
 =\log_2 [W:W\cap\bigcap_{k\in\mathcal T}\ker C_k].
$$
The same formula holds with a uniform full initial state. For a single time $n$ the inverse conditional entropy under that full prior is identical. An invertible quotient map from time zero to $n$ exists iff $C_n W=0$.

In the dyadic case $X=Y=\mathbb Z/2^m$, retain all $m$ bits of $x$ and $r$ low bits of $y$, $0\le r\le m$, so $W=2^rY$. Denote the cumulative scalar shear by $S=\sum_{j<n}s_j$. Odd denominators are interpreted by their unique modular inverses. Define $\nu_m(S)$ as the largest $v\in[0,m]$ for which $S\equiv0\bmod 2^v$. In particular $\nu_m(0)=m$. Then
$$
 R^*(n)=m-\nu_m(S),\qquad
 H(Z_n\mid Z_0)=\max(0,R^*(n)-r).
$$
Thus $r\ge R^*(n)$ is **necessary and sufficient for reversible projected tracking at that horizon**. For the whole path through $n\ge1$ replace $R^*(n)$ by
$$
 R^*_{\rm path}(n)=\max_{1\le k\le n}R^*(k)
                 =m-\min_{j<n}\nu_m(s_j).
$$
Total observed bits at threshold are $m+R^*$. Recovering a general microstate from **one** snapshot requires all $2m$ bits. Starting with the initial observation and also seeing the path leaves exactly $\min(m-r,m-R^*_{\rm path})$ undetermined bits under the uniform prior. Thus a closed projected dynamics need not reveal hidden coordinates.

### Proof

Each inverse subtracts its shear, so fine histories can be recovered exactly from a final state and the driving word. To make a finite periodic schedule autonomous, adjoin its cyclic phase, advance it by one and use the shear indexed by the old phase. The inverse first decrements the phase. This gives a single permutation even for any chosen finite word repeated cyclically. Constant shear already suffices for the examples.

Conditioning on $Z_0=(x,y_0+W)$ leaves $y=y_0+w$ for uniform $w\in W$. The tuple of first components is a translate of the homomorphic image of $w\mapsto(C_k w)_k$. Every fiber is a coset of the common kernel in $W$, so all outputs have the same probability. Counting proves the entropy and the remaining ambiguity. For a single horizon at uniform full prior, the final fine state is uniform and the inverse uses $-C_n$, which has the same kernel. In particular the information loss $H(Z_0\mid Z_n)$ measures ambiguity about the earlier macrostate. With a single initial cell instead, $H(Z_0)=0$ and the marginal $H(Z_n)$ itself jumps by the displayed amount. These are two different experiments. Fine entropy is constant in both because a permutation merely reorders probabilities.

If $C_n W=0$, addition by $C_n y$ depends only on the observed coset, and subtraction gives the quotient inverse. Otherwise two representatives differing by $w$ with $C_n w\ne0$ project together initially and separately at $n$. The projected rule then fails even to be a function of the initial cell alone. No deterministic many-to-one endomorphism is being attributed to a permutation on this finite partition.

For low bits the image of $W$ under $S$ is $2^{\min(m,r+\nu_m(S))}Y$, proving the bit count. For several times the kernels are nested powers of two. The smallest prefix valuation equals the smallest letter valuation because prefix sums are sums of letters and letters are differences of consecutive prefixes, including the zero prefix. This proves the path and posterior formulas. For constant integer shear $s$ the threshold is $m-\nu_m(ns)$.

### Coupling to Theorem 1 and the two thresholds

In the binary construction both denominators are odd and both numerators have valuation three. With $k$ ones among the first $n$ letters one obtains the exact scalar
$$
         S=\frac{8(5n+4k)}{15},\qquad
         R^*_{\rm path}=\max(0,m-3).
$$
The final shear and $A_n/A_0=(5/3)^{n-k}(13/5)^k$ depend only on counts. The stable slope can distinguish even the order. For example $01$ and $10$ have identical amplitude and final lattice map, but disjoint stable-slope intervals under arbitrary continuation. Deciding whether the outer operator norm eventually diverges in the halt construction remains impossible from the **path threshold** alone, which is identical for every program. The scalar slope tolerance in Theorem 1 concerns a different observation.

For a single concrete cascade take $m=5,\ s=8/3$ and $r=1$. Here $R^*(1)=2$ and a uniform observed cell splits into two equiprobable observed cells in one step. At $r=2$ every observed cell has a unique reversible successor. In the same permutation, compare the origin with $(0,3)$, using least absolute representatives. Their squared distance increases from 9 to 73 because $3s=8$. More generally before wrap, $8n<2^{m-1}$, their squared separation ratio is $1+64n^2/9$. Its square root is an exact finite-time amplification factor. The lifted shear is non-normal with both eigenvalues one and squared singular polynomial $t^2-(2+(ns)^2)t+1$ for this constant word. The finite-ring statement uses representative distances, without assigning an ordered norm to the ring itself. After $2^{m-3}$ steps for $m\ge3$ this whole permutation returns to the identity. One obtains arbitrarily large transient gain by increasing $m$, with no positive asymptotic separation rate on a fixed finite orbit.

### Equilibrium and its limit

For constant $s$ and a fixed observed residue $y_0+W$, suppose a coarse prediction repeatedly fills the hidden part uniformly within each newly observed cell. In the frame subtracting $n s y_0$, the update of a probability law on $X$ is convolution with the uniform law of $H=sW$. Each element of $H$ has exactly $|H|$ ordered representations as a sum in $H$, so this update is idempotent. It replaces each coset by its average. Its fixed laws are precisely the laws constant on those cosets. From a point mass at $x_0$ it reaches the uniform law on $x_0+H$ in one update, with entropy increase $\log_2 |H|$, the maximum at that fixed coset mass. Indeed, for positive probabilities $p_i$ on at most $d$ points, $\sum p_i\log(1/(dp_i))\le\sum p_i(1/(dp_i)-1)\le0$ using $\log t\le t-1$ for the natural logarithm. Apply this on each nonempty coset, with equality only at uniformity. The inequality follows by minimizing $t-1-\log t$ at one.

This repeated conditional averaging is an additional operation. The unmodified permutation uses the **same** hidden $w$ at every step, and its law from one cell involves $nsW$. At recurrence the marginal entropy returns to zero. A globally uniform ensemble is stationary at every scale even when inverse conditional loss is positive. These facts rule out a universal monotone entropy law from determinism alone.

### Sharp negative controls and minimality

* With $m=1,\ s=1$ we have $R^*(1)=1$. At $r=0$ the cell $(0,*)$ gives $(0,0),(1,1)$ after the shear, hence one observable bit. At $r=1$ every cell is a point. After two steps the original macrostate returns even at $r=0$. This is the smallest nontrivial square dyadic example and the smallest equal-cell partition allowing splitting, since it needs two cells each of size at least two. For general unequal cells, three states suffice. Use $\{a,b\},\{c\}$, swap $b,c$, and start uniformly on the pair. No partition of at most two states has both a nonsingleton cell and another cell.
* With $s=0$ every resolution closes. With $m=2$, $s=2$ modulo four and $r=1$, the shear is nontrivial but the invisible difference two is killed. Thus a nonzero shear need not cost a bit.
* Keep the same dynamics but retain the **high** $r$ bits instead. Conditional $y$'s form a consecutive block of size $2^{m-r}$. Addition of $S y$ repeats with period $2^{m-\nu_m(S)}$. A block shorter than the period has distinct images, and a longer block consists of complete periods since both lengths are powers of two. Entropy is $\min(m-r,m-\nu_m(S))$. For nonzero cumulative shear modulo $2^m$, reversible tracking now requires $r=m$. This shows explicitly why $R^*$ must specify the observation.

## Theorem 3: obstruction to physical inference · `NO_FORCED_LINK`

Let a *record* consist of the full switched trajectory and any of the observations above. A completion augments it with variables or fields, projecting to exactly the recorded dynamics. A physical predicate is determined by these records alone only if it is constant over each fiber of this projection. Conversely, if it is constant on every nonempty fiber, assign its common truth value to each realized record. This proves the criterion without a regularity or computability claim about the resulting assignment.

**Theorem 3.** Even fixing all the letters, gains, clocks, transfer energies, stable slopes, microstates and entropies leaves undetermined each of the following requirements for a physical lift. The signs of viscous dissipation, propagation of initially satisfied gravitational constraints and absence of Newtonian collisions are logically independent in the class of extensions of the bare return. There is also no implication from arbitrarily long finite agreement to a global singular limit without a uniform hypothesis.

**Proof.** Fix a nonterminating run and an observation interval of length greater than $1/3$ before its accumulation time, for example $A_0=1$. Adjoin any of the following pairs as independent coordinates, sampled on the clock or kept as continuous auxiliary histories. The return on the record never sees their choice.

1. **Viscosity.** On a $2\pi$-periodic three-torus take $u=(a(t)\sin(ky),0,0)$, integer $k>0$, constant pressure. Both spatial divergence and convection vanish, $\Delta u=-k^2u$. With $a(0)=1$, the two laws $a'=\mp\nu k^2a$ produce opposite signs of $\tfrac12\partial_t\|u\|_2^2$. Only the minus law satisfies the unforced equation with viscosity $\nu>0$ and the corresponding energy identity. Thus even incompressibility, smoothness and the initial field do not supply the missing dynamical identity. The unforced construction at F4:18479-18480 still requires control of an infinite-dimensional error.
2. **Constraints.** On a flat three-torus consider metrics $-dt^2+a(t)^2\sum_i dx_i^2$ with $a=1$ or $a=1+t^2$. Both give the same initial metric and zero second fundamental form. The spatial curvature vanishes, and $K^i{}_j=-(a'/a)\delta^i_j$ by taking minus half the spatial metric derivative and raising one index. The momentum constraint vanishes by spatial constancy. The vacuum Hamiltonian residual $R+(\operatorname{tr}K)^2-K_{ij}K^{ij}=6(a'/a)^2$ is identically zero in the first completion and positive for $t>0$ in the second. The latter is off shell. The finite return cannot enforce the evolution equations used for constraint propagation in G4:245-247, much less the global development in G2:323-342.
3. **Collisions.** Even restricting the extra coordinate to Newtonian solutions up to first collision, take radial relative motion $r''=-2/r^2$. The two trajectories $r_\pm=(1\pm3t)^{2/3}$ start at distance one with velocities $\pm2$. Differentiation verifies the equation, zero angular momentum and the identical specific energy $\dot r^2/2-2/r=0$. The incoming pair collides at $1/3$, the outgoing pair separates forever. A record of the lifetime failure can be retained by a cemetery symbol after collision without continuing the Newtonian solution. The sign of the radial velocity and actual separation estimates matter. In particular N3's regularized section maps and N5's zero-collision hypothesis cannot be supplied by the signed energy channel.

Taking products realizes all eight truth patterns over the same record. This is an independence statement for the specified projection. It does not assert incompatible conclusions for solutions of one fixed physical Cauchy problem. Even a collision-free or constraint-compatible auxiliary completion gives no realization of the transfer as the dynamics of that auxiliary system. Such a realization would need a specified observation intertwining the actual equations with the return, a domain surviving all iterates, bounds on neglected modes and exceptional sets, and comparison of the model clock with the physical one.

Finally, enlarge the allowed alphabet by a zero shear. For every finite prefix length $N$ keep all letters and steps up to $N$, then set $s=0$, re-evaluate the handoff and hold the pulse. On the transfer section $G=1$ thereafter, so amplitude is bounded and every remaining clock increment is the same positive number. All forward data through $N$ agree, including partial slopes and products for the same initial state chosen independently of the future. Here finite agreement excludes the limiting slope, the accumulation time, and any initialization encoding future letters. In fact exact $\beta$ separates infinite binary words, and the zero-shear extension need not have a unique bounded graph. The extensions have infinite elapsed time. This disproves promotion of finite tests to a uniform gain hypothesis. For a fixed exact word with $G_->1$ the geometric estimate of Theorem 1 already supplies that hypothesis. The distinction is a change in quantifiers. $\square$

## Verification scope

The companion verifier checks rational identities, finite enumerations and matched counterexamples. The proofs handle arbitrary word length, the tape induction, convergence, the constraint calculation and undecidability. Finite checks cannot replace them. The separate recursive sieve records which stronger interpretations fail.
