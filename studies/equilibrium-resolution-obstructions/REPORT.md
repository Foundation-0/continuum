# Finite resolution, entropy and charged clock interiors

**Research note for continuum and physics0 | 29 December 2026**

## Main results

1. **Sharp area inequality.** In the axisymmetric tube of [#102, Rotating Interior §2](https://github.com/Foundation-0/continuum/blob/98f43b2d9b82459f64ff5545afd41dbe5d970ab0/studies/entropic-madelung-equilibrium/ROTATING_INTERIOR.md), one family of test functions proves the proposed sharper bound. For $R^2=A/(4\pi)$, $\lambda=E_cR^2/2$, $s=(Q_e^2+Q_m^2)/R^2$, the extension with the two-potential angular momentum defined in §1 is
   $$
   \boxed{\left(\frac{8\pi J}{A}\right)^2\le (1+\lambda-s)(1+\lambda/3+s).}
   $$
   Smooth constraint data attain equality. The proof gives a computable loss for a projected constraint and leaves the subsequent evolution open.
2. **Smaller entropy budget.** For the actual and predicted coarse marginals let $D_t$ be their divergence and $e_t$ their one-norm distance. With forward transition mismatch $m_t$ and reverse conditional mismatch $b_t$ defined in §4,
   $$
   \boxed{\frac{e_T^2}{2}+\frac{e_T^4}{36}
          \le D_T=D_0+\sum_{t<T}(m_t-b_t).}
   $$
   This strengthens the marginal estimate discussed in [#104, §6](https://github.com/Foundation-0/continuum/blob/c0f35dab73a16d5ab192cf0e0631540afb578397/studies/entropic-madelung-equilibrium/connections/CONNECTIONS.md) and [the accumulated mismatch audit](https://github.com/Foundation-0/continuum/pull/104#issuecomment-8183119255). Three atoms suffice to prove sharpness of the leading constant. A separate rate inequality has an exactly attainable coefficient.
3. **Cutoff-dependent contraction.** In the direct sum one-norm the linear error costs $\max(\delta,C_N)+L/\lambda_1(N)$ under the hypotheses of §6. Here $C_N$ measures return from omitted modes and $\delta$ measures finite inversion error. The derivative test needs the factor two when the quadratic coefficient comes from integrating a derivative bound.
4. **Limits of the identification.** A common operator equation measures loss of closure. Its norm alone cannot fix the sign of entropy change, determine the gap, guarantee symplecticity, invert a single measurement or decide how a clock continues. Sections 3–8 give explicit separations and additional hypotheses.

The terms “sharp” and “exact” concern the stated inequalities and arithmetic. No claim of literature priority, global nonlinear stability or microscopic derivation of gravity is made.

### Why the same calculation gives different tests

| Observable | What remains after projection | What converts it into a bound |
|---|---|---|
| Apparent entropy | Discrepancy of source–destination masses | Logarithmic curvature and mass conservation |
| Equilibrium | Tail residual and return of omitted perturbations | Inverse on the tail and the finite Jacobian |
| Symplectic structure | Pullback of the omitted two-form | Derivative of the leakage |
| Quantum energy | Positive compression variance | A separated spectrum or local positivity certificate |
| Mixing and observation | Repeated forcing or indistinguishable data | Contraction on disagreement or a lower singular value |
| Clock geometry | Constraint violation on reconstructed slices | A signed geometric test and conserved flux |

## 1. Reply to the rotating interior PR: the area limit and its deficit

### 1.1 Slice assumptions

Use $G=c_{\rm light}=1$ and the Maxwell normalization of [the clock action](https://github.com/Foundation-0/continuum/blob/98f43b2d9b82459f64ff5545afd41dbe5d970ab0/studies/entropic-madelung-equilibrium/CLOCK_WALL.md). Assume a smooth spatial metric independent of $z,\varphi$, a regular spherical section at constant $z$, and $\alpha>0$. In area coordinates,
$$
 h=\alpha^2dz^2+R^2\left[f^{-1}dx^2+f(d\varphi+\omega dz)^2\right],
 \quad -1\le x\le1,\quad dA=R^2 dx\,d\varphi .
$$
One obtains $x$ by integrating the section area from a pole and dividing by $2\pi R^2$, then subtracting one. The angle has period $2\pi$. Smooth poles give $f(\pm1)=0$, $f'(-1)=2$, $f'(1)=-2$, and $f>0$ inside. Write $q$ for the section metric, $n$ for its unit normal in the slice, $\eta=R^2 f$, $P=\sigma(n,\partial_\varphi)$. Here $\sigma$ is trace-free extrinsic curvature of the spatial slice. Assume
$$
 R_3+E=|\sigma|^2+2(|\mathbf E|^2+|\mathbf B|^2)+\rho_{\rm add},
 \qquad E\le E_c,\quad E_c\ge0,\quad \rho_{\rm add}\ge0 .
$$
The angular bound uses this scalar constraint. Conservation of angular momentum between sections or in time requires the appropriate symmetry, momentum constraint and flux conditions separately.

Center the axisymmetric normal-flux potentials by
$$
 u=\psi-i\chi,\qquad \psi'=R E_n,\quad \chi'=R B_n,\qquad
 u(\pm1)=\pm q_0,\quad q_0=(Q_e-iQ_m)/R,\qquad s=|q_0|^2 .
$$
The fluxes are $4\pi Q_e,4\pi Q_m$. Define
$$
 j=\frac{4J}{R^2}=\int_{-1}^1[P+\operatorname{Im}(\bar u u')]\,dx .
$$
Without fields this gives $8\pi J=\int P\,dA$ as in the question. The electromagnetic integral equals $2\int\chi\psi'\,dx$ since $[\psi\chi]_{-1}^1=0$. With zero magnetic charge and $\partial_x A_\varphi=R^2 B_n$ it adds $(4\pi)^{-1}\int A_\varphi E_n\,dA$ to $J$ in the regular gauge. With magnetic charge the statement uses the centered two-potential definition, invariant under constant duality rotations. It requires no global single magnetic vector potential.

### 1.2 One test family proves the conjecture

The intrinsic scalar curvature is $R_q=-f''/R^2$. To check the three-dimensional reduction, use meridian arclength $\ell$ and the orbit metric $G$ on $(z,\varphi)$. With $S=G^{-1}\partial_\ell G/2$, the flat orbit leaves give $R_3=-2\partial_\ell\operatorname{tr}S-(\operatorname{tr}S)^2-\operatorname{tr}(S^2)$. Substitution gives
$$
 R_3=R_q-2\Delta_q\alpha/\alpha-\eta|\nabla\omega|_q^2/(2\alpha^2).
$$
Also $|\sigma|^2\ge 2P^2/\eta$. Integration by parts gives
$\int(|\nabla a|^2+a^2\Delta_q\alpha/\alpha)dA=\int|\nabla a-a\nabla\log\alpha|^2dA$
on the closed section. Multiply the constraint by $a^2/2$, integrate and divide by $2\pi$. For every smooth positive $a(x)$,
$$
 \int\left[f(a')^2-\tfrac12 f''a^2+\lambda a^2\right]dx
 \ \ge\ \int a^2(P^2/f+|u'|^2)\,dx,\qquad \lambda=E_cR^2/2. \tag{1}
$$
Here and below bare integrals run from $-1$ to $1$. All discarded terms have known signs.

**Take $W=a^2=1+c^2x^2$ for any real $c$.** Two integrations by parts give
$$
 -\tfrac12\int f''W=2(1+c^2)-c^2\int f,\qquad
 f(a')^2-c^2 f=-c^2f/W .
$$
The left side of (1) is $2(1+\lambda)+2c^2(1+\lambda/3)-c^2\int f/W$.
For $u=0$ one can complete the square in $P$ immediately. For charge set $U=(1-icx)u$. Then
$$
 |U'|^2=W|u'|^2-2c\,\operatorname{Im}(\bar u u')+c^2(x|u|^2)',\qquad U(1)-U(-1)=2q_0 .
$$
Consequently $\int W|u'|^2-2c\int\operatorname{Im}(\bar u u')=2(1-c^2)s+\int|U'-q_0|^2$.
Put $X=1+\lambda-s$, $Y=1+\lambda/3+s>0$. Equation (1) implies
$$
 2X+2Yc^2-2cj\ \ge\
 \mathcal S(c):=\int\left[\frac Wf(P-cf/W)^2+|U'-q_0|^2\right]dx . \tag{2}
$$
At $c_*=j/(2Y)$ this proves
$$
 \boxed{j^2+2Y\mathcal S(c_*)\le4XY.} \tag{3}
$$
For $s=0$ this gives $8\pi|J|\le A\sqrt{(1+E_cA/(8\pi))(1+E_cA/(24\pi))}$. For $J=0$ it implies $E_cR^4+2R^2\ge2(Q_e^2+Q_m^2)$. In the latter case a separate minimal-surface argument removes axial symmetry under the topology and flux assumptions of the rotating interior PR, Theorem 10. That argument uses stability of a least-area representative, the integrated Gauss equation and Cauchy–Schwarz on the conserved flux, as in [Dain, Jaramillo and Reiris](https://arxiv.org/abs/1109.5602).

The product in (3) has the same algebraic form as the Kerr–Newman–AdS horizon inequality in [Hennig, Eq. 24](https://arxiv.org/pdf/1402.5198) with $\Lambda=-E_c/2$. The hypotheses here are a clock slice and (1). For related results with a positive cosmological constant see [Gabach Clément, Reiris and Simon](https://arxiv.org/abs/1501.07243) and [Bryden and Khuri](https://arxiv.org/abs/1611.10287).

### 1.3 Equality on smooth constraint data

Fix $\lambda\ge0$, $0\le s\le1+\lambda$. Choose either sign of $c$ with $b=c^2=X/Y$. Set
$$
 C=1+b(1+\lambda/3),\quad d=-\lambda b/3,\quad
 f=\frac{(1-x^2)(C+dx^2)}{1+bx^2},\quad
 u=q_0\frac{x-ic}{1-icx},\quad P=cf/W .
$$
Take $\omega=0$, $\alpha=\sqrt W$, $\sigma_{z\varphi}=\sigma_{\varphi z}=\alpha P$ with all other components zero, $K=0$, $E=E_c$, $\rho_{\rm add}=0$. Take both fields normal to the section with the indicated potentials. They have zero divergence by $z$-independence and have zero Poynting vector. The off-diagonal shear is trace free and divergence free. Indeed $\nabla_i\sigma^i{}_j=(\sqrt h)^{-1}\partial_i(\sqrt h\,\sigma^i{}_j)-\sigma^{ik}\partial_j h_{ik}/2$ vanishes termwise. The poles are smooth since $C+d=1+b$ and $P$ vanishes as $1-x^2$. Interior positivity follows from $C+dx^2\ge1+b$.

For $g=Wf$ the scalar constraint reduces to
$$
 Wg''-W'g'+2bg=2\lambda W^2-2s(1+b)^2 .
$$
The $x^4,x^2,1$ coefficients on the left are $-6bd,-12d,2[d+(b-1)C]$. They agree by $bY=X$. The two squares in (2) vanish at this $c$, and no slack was discarded in (1). Equivalently the integrand defining $j$ has primitive
$$
 c\frac{[C+s(1+b)]x+\lambda x^3/3}{W},
$$
giving $j=2cY$. Rational checks include $(\lambda,q_0,c,j)=(5,0,3/2,8)$ and $(3,1,1,6)$. Whether an interior joined to Kerr reaches these data is a dynamical question.

### 1.4 A resolution test for a deformed computation

Apply the slice test to smooth reconstructed fields with regular poles. Write $\mathcal C=|\sigma|^2+2(|\mathbf E|^2+|\mathbf B|^2)+\rho_{\rm add}-R_3-E$. Let $\Pi$ reconstruct resolved fields and $P_s$ project scalar residuals linearly. On an exact slice, $\Delta_{\mathcal C}=P_s\mathcal C-\mathcal C_{\rm res}\Pi=-\mathcal C_{\rm res}\Pi$. Evaluate $R,X,Y,c_*$ from the reconstructed geometry and fluxes, with the signs assumed above. Equation (1) needs at most the extra allowance $\varepsilon_c=R^2\int W(\mathcal C_{\rm res})_+\,dx/2$ on its left. Thus
$$
 j^2+2Y\mathcal S(c_*)-4XY
 \le 2Y\varepsilon_{c_*}
 \le YR^2(1+c_*^2)\|\Delta_{\mathcal C}\|_{L^1(dx)} . \tag{4}
$$
On approximate fine data add $\|P_s\mathcal C\|_1$ to the final norm budget. Include any differentiation or quadrature error between the numerical residual and that of the smooth reconstruction. Check flux and pole regularity independently. Even exact satisfaction permits narrow curvature peaks.

For the [late deformation question](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8191048574), take $c=0$ in (2). If $X$ is small then $\int P^2/f+\int|u'-q_0|^2\le2X$. This controls twist and flux inhomogeneity **near the charge floor**. Large $E$ alone does not force $X$ small. A quadrupole with zero total spin can carry a large local twist. The [registered evolution](https://github.com/Foundation-0/continuum/blob/98f43b2d9b82459f64ff5545afd41dbe5d970ab0/studies/entropic-madelung-equilibrium/DEFORMED_CHARGE.md) ends at phase 1.9, before the late linear peak. No estimate here bounds the missing stretch or proves that every bounce removes deformations.

## 2. Where the horizon argument changes

### 2.1 Curvature response, sign and symmetry

The [initial transcript](https://github.com/Foundation-0/continuum/pull/101) poses an action problem. Eliminating the auxiliary matrix from $\operatorname{tr}(\log H-H+I-HX)$ gives $-\operatorname{tr}\log(I+X)$ on its admissible branch. Replacing $HX$ by $(H-I)X$ adds $\operatorname{tr}X$ on shell. On the Ricci-flat vacuum branch of the repaired model $X=0$ and $H=I$, so the determinant test accepts Kerr everywhere the metric is regular, arbitrarily close to its ring. Ricci control misses Weyl curvature. Positive determinant alone also fails to select a principal logarithm. These are the [vacuum objections in #103](https://github.com/Foundation-0/continuum/pull/103).

A different, spherical construction sets $f=1-r^2\psi(H)$, $H=2M/r^3-Q^2/r^4$, $w=\psi'(H)>0$. The logarithmic wall has $w=e^{-\beta H}$ and $\psi=(1-e^{-\beta H})/\beta$. At $Q=0$ it caps the sphere curvature even as $M/r^3$ diverges. A point charge changes the sign of $H$ near zero. The spherical estimate omits radiative angular harmonics. An axial dipole measures angular momentum and first-order frame dragging. For $\ell\ge2$ there is an angular restoring term proportional to $(\ell-1)(\ell+2)$ whose sign now matters.

In the [twist class](https://github.com/Foundation-0/continuum/blob/98f43b2d9b82459f64ff5545afd41dbe5d970ab0/studies/entropic-madelung-equilibrium/ROTATION.md), take $T=r/w$ and $\sigma_w=-H w'/w$. At fixed mass and charge with $A_0=2Mr-Q^2>0$,
$$
 \frac{d\log T}{d\log r}=1-\sigma_w(3-Q^2/A_0).
$$
The weak sign test fails precisely if $\sigma_w(3A_0-Q^2)>A_0$. Zero slope is a degeneracy requiring separate analysis. For neutral data a nonnegative slope throughout $[H_0,H_1]$ forces
$$
 w(H)\ge w(H_0)(H/H_0)^{-1/3},\qquad
 \psi(H_1)-\psi(H_0)\ge \tfrac32H_0 w(H_0)[(H_1/H_0)^{2/3}-1]. \tag{5}
$$
This follows by integrating $d\log w/d\log H\ge-1/3$. If $\psi\le B$, the weak sign cannot persist past
$H_0[1+2(B-\psi(H_0))/(3H_0 w(H_0))]^{3/2}$.
This finite interval test needs no limiting exponent. For the exponential wall the neutral sign fails at $H>1/(3\beta)$. With charge, if $Q^2/A_0\le\eta<2$ throughout a large-$H$ interval, the same argument uses exponent $1/(3-\eta)<1$. Use this along a crossing-flux family only when the field equations identify the same local sign coefficient and all intermediate $H$ are sampled.

Bounded $\psi$ actually requires $\int^\infty w\,dH<\infty$. For pure powers this means $\sigma_w>1$. The borderline $w=1/[H(\log H)^2]$ is integrable although $\sigma_w\to1$. For the soft-power reduction in the connections PR, **if** $M_v\sim C M^{1-\sigma}$ with constant $C>0$, $0<\sigma<1$, then $M^\sigma\sim C\sigma v$ by differentiation. The weak angular condition forces $1/\sigma\ge3$ in the neutral large-mass limit. This conditional mass law and the regularity of a parallel frame need separate field estimates. The exponent measures constitutive response. It is independent of an observer's bin size.

For the more general static second-order twist action of Theorem 3.4, assume the other fields are invariant under the local time–azimuth relabelling, $Z>0$, and the displayed identity of that theorem holds. Integrating
$$
 [\sqrt{B/A}\,Zr^4(A/r^2)']'=-2\sqrt{A/B}\,\mathcal G^t{}_t
$$
between horizons with positive finite ratio $B/A$ gives
$$
 \int_{r_-}^{r_+}\sqrt{A/B}(-\mathcal G^t{}_t)\,dr
 =|\kappa_+|Z_+r_+^2+|\kappa_-|Z_-r_-^2=:I_H .
$$
Here $A,B$ are metric functions. A simple outer zero makes $I_H>0$ even with a degenerate inner zero. If the observed coefficient $g$ has weighted $L^1$ error $\delta$ relative to $\mathcal G^t{}_t$, then $\int\sqrt{A/B}(-g)_+\ge I_H-\delta$. A nonnegative reconstruction needs at least that much error. This is a sign obstruction with a quantitative tolerance. Extra propagating modes, charged fields transformed by the relabelling and general rotating metrics require fresh equations. In particular $Z$ cannot generally be read off from a total entropy derivative. Even for $S=(A/4)Z(A)$ differentiation adds $(A/4)dZ/d(A/4)$, as illustrated by the [variable-curvature counterexample](https://github.com/Foundation-0/continuum/pull/104).

### 2.2 The running clock and fading radiation

In the homogeneous clock model $ds^2=-dt^2+a^2dz^2+r^2d\Omega^2$ the action contains $R_3+|\sigma|^2+4K\phi/3+E(\phi)$ plus the Maxwell term. The spatially constant clock has $E=E_c\sin^2(w\phi)$, $w^2=2/(3E_c)$. Put $H_z=\dot a/a=K/3+2s_h$, $H_T=\dot r/r=K/3-s_h$, $d=\mu/(ar)^2$. Its reduced equations include
$$
 K^2=\tfrac32 E(1-E/E_c)\le3E_c/8,\quad
 6s_h^2-2/r^2+2Q^2/r^4+2d=E,\quad
 \dot\phi=r^{-2}+3s_h^2+E .
$$
For $d\ge0$, $Q\ne0$, one gets $r^2\ge(\sqrt{1+2E_cQ^2}-1)/E_c$ and bounded shear. Hence $a$ stays positive for finite proper time, by integration of $H_z$. The longitudinal Killing field stays spacelike. **There is no second finite-time Killing horizon here, so $\kappa_-$ is undefined.** The clock at rest admits a different continuation. The covariant matching conditions alone do not select one.

The wave mechanism changes because the extra term acts on trace expansion with an imposed uniform clock. In the constrained homogeneous calculation of the rotating interior PR, sections 5–7, the nonzero spatial modes have the instantaneous general-relativistic quadratic action in the specified gauge. For example the charged twist entries for $\ell\ge2$ are $j_\ell(j_\ell-2)/(j_\ell-2+k_z^2r^2/a^2)$ and $4j_\ell$, with $j_\ell=\ell(\ell+1)$. Their positivity says nothing about late amplification in a time-dependent background. The running scalar has a degenerate kinetic term. For $P_c(X)=-c\sqrt{2X}$ on $X>0$, $c>0$, $P_{c,X}<0$ and $P_{c,X}+2XP_{c,XX}=0$. This leaves no ordinary scalar sound-speed test. At a nondegenerate spherical minimum, an axial null geodesic has $R_{kk}=-2(d^2r/d\lambda_{\rm aff}^2)/r<0$ by the warped-product Ricci formula. Ordinary null-convergent matter cannot supply that turn in the Einstein equations. A matter clock proposal must exhibit a timelike current, its constraint propagation, the required effective stress, and a selection law at stopping points. A Madelung phase or a local entropy identity supplies none of these by itself.

**Fading radiation.** The source-free homogeneous equation is
$\dot d+2(H_z+H_T)d=0$, hence $\dot\mu=0$. Replacing $\mu$ by a fading function violates this equation. An inhomogeneous beam or a compensating source with its stress included is required. For $p_z\ne0$ the axial null affine length is $\int a\,dt/|p_z|$. With no streams, on the late branch $r\ge 2|Q|$, $s_h<0$ of the rotating interior PR Theorem 8,
$(ar^2s_h)^{\cdot}=a(1-2Q^2/r^2)/3\ge a/6$.
Thus the remaining affine length is finite. At successive maxima of $E$ the negative clock contribution $-4(E/E_c)\dot\phi\,p_z^2/(3a^2)$ diverges as $a\to0$. Slice bounds coexist with a parallel-frame singularity.

A useful **conditional extension** of the steady-flux completeness estimate is the following. Assume a future homogeneous solution on $t\in[t_0,\infty)$ with $r\ge r_*>0$ and positive effective stream strength $\mu(t)$ satisfying $2\mu/(ar)^2\le C$. Partition time into cycles $I_n$ and assume $\int_{I_n}dt/r\ge c_0>0$. Put $\mu_n=\inf_{I_n}\mu$. If
$$
 \sum_n \min(1,\sqrt{\mu_n})=\infty ,
$$
every future causal geodesic is complete. Indeed $dt/d\lambda_{\rm aff}=\sqrt{m^2+p_z^2/a^2+L^2/r^2}\le C_{\rm geo}r/\min(1,\sqrt{\mu_n})$ on each cycle by the lower bound on $ar$. Integration proves the claim, also for a tail $\mu_n\ge c(n+1)^{-p}$ with $0\le p\le2$. This exponent is in **cycle number**. No converse follows. Theorem 9 supplies the cycle bound for its steady model. For a new sourced solution it must be proved again. This does not settle the inhomogeneous backreaction question.

### 2.3 Rotating obstructions with explicit exceptions

For [Kerr–Newman](https://www.scholarpedia.org/article/Kerr-Newman_metric) use $r_\pm=M\pm\sqrt{M^2-a^2-Q^2}$, $r_->0$, and $\kappa_\pm=(r_\pm-r_\mp)/(2(r_\pm^2+a^2))$. For a charged mode impose vanishing of the [horizon frequency numerator](https://arxiv.org/abs/1609.07146) on **both** distinct roots,
$$
 B(r)=\omega(r^2+a^2)-am-eQr .
$$
Then $B(r_\pm)=0$ iff $2M\omega=eQ$ and $am=-\omega Q^2$. Subtraction gives the first relation, and $r_+r_-=a^2+Q^2$ gives the second. Conversely $B=\omega(r-r_+)(r-r_-)$. For $e=0$ this excludes nonzero $am$. With $(r_+,r_-,a,Q,\omega,m,e)=(2,1,1,1,1,-1,3)$ both vanish. Synchronization alone therefore cannot exclude every charged mode. A regular bound state would require solving its field equation and boundary conditions. Mere ingoing regularity need not impose synchronization.

A second test extends the [clock interior cubic obstruction](https://github.com/Foundation-0/continuum/pull/103#issuecomment-8198219093). Let $N$ be the trace-free mixed Einstein tensor, $F$ the mixed Maxwell stress, $F^2=\xi I$, $\operatorname{tr}F=0$. The Maxwell identity follows by multiplying the energy, Poynting and spatial stress blocks in an orthonormal frame. Assume these and one active clock are the only sources. The trace-free clock has eigenvalues $(3,-1,-1,-1)L/4$ with $L>0$. Cyclicity, without commutation, gives for **every** scalar $h$
$$
 \frac{3L^3}{8}=\operatorname{tr}(N-F)^3
 =\operatorname{tr}\!\left[(N^2-hI)(N-3F)\right]
 \le\|N^2-hI\|_F\,\|N-3F\|_F . \tag{6}
$$
The inequality uses Euclidean component norms in a fixed frame. Take $h=\operatorname{tr}(N^2)/4$ for the smallest first factor. This gives an error margin for nearly paired Ricci tensors. If $N^2$ is scalar, as for electrovac Kerr–Newman or diagonalizable paired mixed Ricci eigenvalues $(u,u,v,v)$, (6) is impossible. When an approximate reconstruction gives $N_h$ with $N_h^2$ scalar and $\|N-N_h\|_F\le\delta$, the first factor can be bounded by $\delta(\|N\|_F+\|N_h\|_F)$ using $hI=N_h^2$. This tests a tensor reconstruction, with a supplied bound on the tensor error. **Petrov type classifies the Weyl tensor.** It gives no such Ricci factorization on its own. Additional matter changes (6).

## 3. The common equation and its limits

For each resolution $\epsilon$ take a specified observation $\Pi_\epsilon:X\to Y_\epsilon$, a fine step $\mathcal F:X\to X$ and a coarse step $\mathcal F_\epsilon:Y_\epsilon\to Y_\epsilon$. In a normed observation space define
$$
 \Delta_\epsilon(x)=\Pi_\epsilon\mathcal F(x)-\mathcal F_\epsilon(\Pi_\epsilon x),\qquad
 \|\Delta_\epsilon\|_S=\sup_{x\in S}\|\Delta_\epsilon(x)\|.
$$
Specify $S$ for nonlinear maps. For rates use a linear observation or its differential on the pushforward side. For constraints the output projection can differ from the input observation as in (4). If $\Pi$ is onto, exact deterministic closure exists iff $\Pi\mathcal F$ is constant on every fibre. Necessity follows by substitution and sufficiency by choosing any representative. A fibre containing $x,x'$ gives the lower bound $\max(\|\Delta(x)\|,\|\Delta(x')\|)\ge\|\Pi\mathcal F(x)-\Pi\mathcal F(x')\|/2$.

For a linear lift $J$ with $\Pi J=I$, put $P=J\Pi$, $Q=I-P$ and $\mathcal F_\epsilon=\Pi\mathcal FJ$. Then
$$
 J\Delta(x)=P[\mathcal F(x)-\mathcal F(Px)],\qquad
 \left[P,\mathcal F\right]\!(x)=J\Delta(x)-Q\mathcal F(Px). \tag{7}
$$
The last two outputs have disjoint supports for Fourier cutoffs. Their one-norms add. The first is **return** from omitted modes. The second is **leakage** generated by resolved inputs. For $\mathcal F=L+B(\cdot,\cdot)$ with quadratic evaluation and $x=v+h$, $v=Px$, $h=Qx$, return equals $P[Lh+B(v,h)+B(h,v)+B(h,h)]$. In particular $\Delta(v)=0$ identically on a lifted input. A tail residual there can still be large.

If the coarse law is $l$-Lipschitz, insert and subtract the coarse image of the true current observation. Starting at the true observation gives
$$
 e_T\le\sum_{t<T}l^{T-1-t}\|\Delta(\mathcal F^t x)\| .
$$
This is the orbit telescope requested in the connections PR. It needs no Markov assumption. On a normed ball with $\|\mathcal F'\|\le M$ and $\|Qx\|=O(\epsilon^\alpha)$ the return is $O(\epsilon^\alpha)$ for uniformly bounded $\Pi$. For cell means and a pointwise response $f$, Taylor cancellation instead gives
$\|\overline{f(x)}-f(\bar x)\|\le\tfrac12\sup\|f''\|\ \overline{\|x-\bar x\|^2}$.
For $m\pm t$ and $f(x)=x^2$ the defect is exactly $t^2$. The exponent $2\alpha$ under a cell oscillation $O(\epsilon^\alpha)$ is sharp in this class. Equation (5) concerns a different independent variable.

## 4. Reply to the connections PR: entropy, observation and time

### 4.1 A sharp rate, including its sign convention

Use natural logarithms. For a differentiable probability vector $p=\Pi x>0$ let $g=\mathcal F_\epsilon(p)$ be the modeled rate, $d=\Pi\mathcal F(x)-g$, with $\sum g_i=\sum d_i=0$. For reference weights $\nu_i>0$ define $S_\nu(p)=-\sum p_i\log(p_i/\nu_i)$. Then
$$
 \dot S_\nu-DS_\nu(p)g=-\sum_i d_i\log(p_i/\nu_i),\quad
 \boxed{|\dot S_\nu-DS_\nu(p)g|
 \le \tfrac12\operatorname{osc}_i\log(p_i/\nu_i)\ \|d\|_1.} \tag{8}
$$
Subtract the midpoint of the score range using mass conservation. Equivalently transport $\|d\|_1/2$ from negative to positive entries. Transfer solely between the extreme scores attains equality. With equal volumes, $p=(3/4,1/4)$, $d=(-a,a)$ gives $a\log3$. Reversing $d$ flips the sign. The coefficient diverges near vacuum. The inequality bounds the **excess rate**. At identity observation a symmetric two-state mixing generator $g=(p_2-p_1,p_1-p_2)$ has zero defect and strictly positive rate off equilibrium. At uniform density the first variation vanishes even with a defect.

### 4.2 What a finite partition sees

Let $\Phi$ permute equal-volume atoms. Let $\pi$ sum masses over blocks $B_i$, $J$ lift them uniformly, $\Pi=J\pi$, and $K_{ij}=|B_i\cap\Phi^{-1}B_j|/|B_i|$. Use row distributions. $\Pi_\vee$ averages over the nonempty intersections. For law $\mu$, $p=\pi\mu$,
$$
 d=\pi\Phi_*\mu-pK=\pi\Phi_*(\Pi_\vee\mu-\Pi\mu).
$$
Each destination indicator is constant on an intersection. For $S=-\sum \mu\log\mu$,
$$
 G=S(\Pi\mu)-S(\mu)=D(\mu\Vert\Pi\mu)
 =D(\mu\Vert\Pi_\vee\mu)+D(\Pi_\vee\mu\Vert\Pi\mu)=U+m_+ .
$$
Pair the blockwise or intersectionwise constant logarithms with the original masses to prove the equalities, using $0\log0=0$ and omitting empty support. The backward refinement at $\Phi_*\mu$ permutes the forward cells. It has the same $U$, so for one step of duration $\tau>0$,
$$
 [S(\Pi\Phi_*\mu)-S(\Pi\mu)]/\tau=(m_--m_+)/\tau . \tag{9}
$$
With unequal block sizes the apparent entropy is histogram entropy plus $\sum_i p_i\log |B_i|$. A fine permutation preserves ensemble entropy. Determinism alone permits a many-to-one map that loses it. A known microstate has zero Shannon entropy for its point law, while a deterministic trajectory ensemble can have positive uncertainty. Equilibrium alone selects no direction for (9).

### 4.3 An exact many-step subtraction

Let $p_t$ be the actual block law, $q_{t+1}=q_tK_t$ the prediction, and $W_{ij}$ the actual joint law of successive blocks at time $t$. Use $V_{ij}=q_t(i)K_t(i,j)$ and assume finite initial divergence and support of actual transitions in the reference kernel. The reference may change with time. Put
$$
\begin{aligned}
 D_t&=D(p_t\Vert q_t),\\
 m_t&=\sum_i p_t(i)D(W_{i\cdot}/p_t(i)\Vert K_t(i,\cdot)),\\
 b_t&=\sum_j p_{t+1}(j)D(W_{\cdot j}/p_{t+1}(j)\Vert V_{\cdot j}/q_{t+1}(j)).
\end{aligned}
$$
Skip zero-weight terms. For the uniform lift $m_t$ equals $m_+$ by summing each intersection. Factor $W_{ij}/V_{ij}$ first by source mass and then by destination mass. Taking the $W$-average of its log proves
$$
 D_t+m_t=D(W\Vert V)=D_{t+1}+b_t . \tag{10}
$$
The subtraction is exact. $b_t$ compares conditional source laws using the **predicted prior**. The $m_-$ of (9) uses the inverse permutation and a new uniform lift. These quantities can differ. Summing (10) eliminates all intermediate $D_t$. No Markov assumption on the true process has entered. For full paths the chain rule instead adds $\sum_t I(X_{t+1};X_{<t}\mid X_t)$ to $D_0+\sum_t m_t$, by inserting the true one-step conditional inside each logarithm.

For a concrete check, partition three atoms as $01|2$, exchange 1 and 2, and start at $(1,1,0)/2$. At time two the true block law is $(1,0)$ and the predicted law is $(3,1)/4$. The forward budget is $\log2/2$, the reverse subtraction is $\log(9/8)/2$, leaving $\log(4/3)$. On a four-cycle with two adjacent pairs and uniform initial law all marginal mismatches vanish. The block at time two is the complement of the initial block, even though the one-step kernel has all entries $1/2$. This gives $\log2$ path information in two steps.

### 4.4 Proof and sharpness of the entropy profile

For any $p,q$ group by $\{i:p_i>q_i\}$ and its complement. The log-sum inequality follows by convexity of $x\log x$ and gives
$D(p\Vert q)\ge D_{\rm bin}(z+d\Vert z)$, where $z$ is reference mass of this event, $e=\|p-q\|_1=2d$. The binary second derivative is
$$
 \frac1{x(1-x)}=4+4(2x-1)^2+\frac{(2x-1)^4}{x(1-x)} .
$$
The value and first derivative at $z$ vanish. Integrate against $d^2(1-t)$ at $x=z+td$, $0\le t\le1$. With $h=2z-1$ this yields
$$
 D(p\Vert q)\ge \underbrace{e^2/2+e^4/36}_{B(e)}
          +\frac{2d^2}{9}(3h+2d)^2 . \tag{11}
$$
Endpoints follow by limits. The quartic part is a classical refinement of Pinsker, see [Fedotov, Harremoës and Topsøe](https://web.math.ku.dk/~topsoe/af%2Bph%2Bft.pdf). Applying (11) to (10) proves the headline bound, and for budget $M=D_0+\sum(m_t-b_t)$ one has $e_T^2\le\sqrt{81+36M}-9$. With only the forward budget available take $M=D_0+\sum m_t$. The improvement is strict whenever $e_T>0$ compared with using only $e_T^2/2\le D_0+\sum m_t$. For a single step starting at $q_t=p_t$ this sharpens the join estimate to $B(\|d_{\rm step}\|_1)\le m_t-b_t$.

**Minimum witness.** For the same three-atom permutation start at $(1/2+d,1/2-d,0)$. Prediction from the exact starting block gives $(1/2,1/2)$, the error is $2d$ and $m_+=D_{\rm bin}(1/2+d\Vert1/2)=2d^2+O(d^4)$. With fewer atoms a partition is indiscrete or injective and gives zero marginal defect. To see sharpness also of $1/36$, put $z=1/2-d/3$ for rational $d\downarrow0$. A source block of size $n$ with $nz$ integral can be split into two destination cells of sizes $nz,n(1-z)$ by exchanging the latter atoms with a second block of that size. Put masses $z+d,1-z-d$ uniformly on the two source cells. This realizes the binary pair exactly. The square in (11) vanishes and the integral remainder is $O(d^6)$. Thus neither coefficient can be increased with the preceding coefficient fixed. For a fixed nonzero error the exact universal envelope is the infimum of the binary divergence over $0\le z\le1-d$ by this construction and approximation by rational $z$.

The finite formal proof also uses an independent route to the quadratic bound. For $p,q\ge0$, $q>0$, let $w=2p+4q$, $r=p\log(p/q)-p+q$. Then $wr\ge3(p-q)^2$. After dividing out the scale, the gap $x\log x-x+1-3(x-1)^2/[2(x+2)]$ has zero value and derivative at one and second derivative $(x-1)^2(x+8)/[x(x+2)^3]$. Hence $6t|p-q|\le wt^2+3r$ by a square. Sum and take $2t=\|p-q\|_1$. This proves the finite entropy inequality from a scalar analytic input.

### 4.5 A Madelung resolution estimate

For a line of $b$ sites spaced by $h$, put $u_i=\sqrt{\rho_i}$ and $M=\sum\rho_i$. For $M>0$,
$$
 \sum_i\rho_i\log(b\rho_i/M)
 \le M^{-1}\sum_{i<j}(\rho_i-\rho_j)^2
 \le b(b-1)\sum_k(u_{k+1}-u_k)^2 .
$$
Use $\log x\le x-1$, the variance identity, $(u_i+u_j)^2\le2(\rho_i+\rho_j)$, path Cauchy–Schwarz and $\max_i\sum_j|i-j|=b(b-1)/2$. Empty lines contribute zero. For rectangular blocks average one direction at a time. Differences of square roots of row masses are bounded by Euclidean distances of row amplitude vectors. Summation yields $G_t\le A_t=\sum_j(1-1/b_j)\epsilon_j^2 I_{j,t}/4$ with $\epsilon_j=b_jh_j$ and $I_j=4\sum_{i\sim_j k}(u_i-u_k)^2/h_j^2$ counting edges once. Discrete integration by parts identifies the last quantity with $-4\sum_i\rho_i(\Delta_j u)_i/u_i$ for positive density. Use the edge version at nodes.

Applying (11) to both directions and (9) gives the strengthened signed estimate with $d_\pm$ denoting one-norm errors,
$$
 \boxed{-A_0+U+B(d_-)\le \tau\dot S_{\rm app}^{\rm step}
       \le A_1-U-B(d_+).} \tag{12}
$$
At bounded Fisher information this gives an $O(\epsilon^2)$ per-observation budget and $O(\epsilon)$ marginal defect. The rate also depends on $\tau$. No pointwise quantum potential bound follows at nodes. The amplitude gradient cost does not determine the gravitational constitutive exponent in (5).

## 5. A constrained matter and geometry example for the finite-resolution PR

The [joint projection question](https://github.com/Foundation-0/continuum/pull/103#issuecomment-8184759968) asks which correlations are hidden, what returns, and how a field responds. Two elementary tests separate those issues.

**Constrained reversible state.** Let matter carry $(m,b)$ and geometry $(g,h)$, each a pair of bits, with $m\oplus g=b\oplus h$. Keep $(m,g)$ and average uniformly over the two allowed hidden choices. This lift respects the constraint. Independent fair draws for $b,h$ would violate it half the time. The permutation
$$
 (m,g,b,h)\mapsto(m\oplus b,g\oplus b,h,b)
$$
preserves both parities and squares to $(g,m,b,h)$. The lifted kernel is half identity and half simultaneous flip, hence idempotent. At fixed $(m,g)$ the correction to the predicted next mean geometry bit is $(1-2g)(\Pr(b=1\mid m,g)-1/2)$. Starting at $(0,0)$ with hidden probability $3/4$ it is $1/4$. After two steps the true law returns but the coarse forecast still assigns half to $(1,1)$. Resolving one more bit makes the state observable and closure exact.

The joint hidden divergence is $\log2-H(b,h\mid m,g)$, or
$\log2-H(b\mid m,g)-H(h\mid m,g)+I(b;h\mid m,g)$.
The reference already contains a correlation. More generally for a joint reference $Q$ and true law $P\ll Q$,
$$
 D(P\Vert Q)=D(P_M\Vert Q_M)+D(P_G\Vert Q_G)+I_P(M;G)
 -\mathbb E_P\log[Q(M,G)/(Q_M Q_G)] .
$$
Expand the log ratio to verify it. Apply conditionally on the present block for a transition mismatch. A product reference deletes the last term and can introduce impossible states. Resolving successively finer finite partitions drives the defect to zero once they separate the states. Infinite-space convergence calls for a separate uniform approximation estimate.

**Geometric response from a constraint.** Take the four-site Laplacian $(Lv)_i=3v_i-2v_{i\oplus1}-v_{i\oplus2}$ and solve $L\Phi=\kappa(\rho-\bar\rho)$ with zero mean. Let $\rho=m^2$ componentwise and $m=(a+t,a-t,b+u,b-u)$. Average adjacent pairs. The nonconstant sign eigenvectors $(++--),(+-+-),(+--+)$ have eigenvalues $2,4,6$. Thus pair averaging commutes with $L$ in the quotient, but squaring has defect $(t^2,u^2)$. Relative to the forecast that squares the pair means, the actual pair potentials differ by
$$
 \frac{\kappa}{4}(t^2-u^2)(1,-1).
$$
This follows by subtracting the mean source and dividing by two on the first mode. Equal variances have zero geometric effect despite positive source defect. For any self-adjoint positive quotient on the mean-zero subspace, the response norm is at most $|\kappa|\|\Delta_{\rho,\rm centered}\|_2/\lambda_1$, attained on a first eigenvector. For small fluctuations $\xi$ about constant $m_0$ the exact linearized law is $2\kappa m_0 L^\dagger(\xi-\bar\xi)$, with quadratic correction $\kappa L^\dagger(\xi^2-\overline{\xi^2})$. This recovers the discrete Poisson response because the constraint was specified. Changing $\kappa$ leaves the entropy law unchanged, ruling out determination of the coupling by that law alone.

## 6. Fourier equilibria and gap-controlled contraction

### 6.1 Derivation of the bounds

In a fixed symmetry subspace of weighted Fourier $\ell^1$, assume $w_{p+q}\le w_pw_q$. Absolute summation makes convolution submultiplicative. For $F(x)=Dx+\mathcal N(x)-f$ let $P=P_N$, $Q=I-P$, $D$ diagonal, $\bar x=P\bar x$. Put $\lambda_1(N)=\inf_{k\in Q}|D_k|>0$ or use any certified positive lower bound. Set $A=BP+D^{-1}Q$ with invertible finite $B$, and $\mathcal T=I-AF$. Define the map by canceling $QD^{-1}D$ first, so it is bounded on bounded balls even when $D$ is unbounded. Fixed points solve the Fourier equations mode by mode.

Write $K=\mathcal N'(\bar x)$, $L\ge\|K\|$, $M_2\ge\sup_{\|h\|\le r_*}\|\mathcal N''(\bar x+h)\|/2$. For the output projection $PF$ with coarse law $PF|_{PX}$ one has $\Delta(x)=PF(x)-PF(Px)$ and $D\Delta(\bar x)=PKQ$. Set
$$
 \delta=\|I_P-BP(D+K)P\|,\qquad C_N=\|B\,D\Delta(\bar x)\| .
$$
For $0<r\le r_*$ use
$$
\begin{aligned}
 Y_0&=\|BPF(\bar x)\|+\lambda_1(N)^{-1}\|Q(\mathcal N(\bar x)-f)\|,\\
 Z_{\rm lin}&=\max(\delta,C_N)+L/\lambda_1(N),\\
 Z_2&=\max(\|B\|,\lambda_1(N)^{-1}) M_2 . \tag{13}
\end{aligned}
$$
For a head input the two output norms sum to at most $\delta+L/\lambda_1$ times its norm. For a tail input the factor is $C_N+L/\lambda_1$. The one-norm adds input sizes, giving the larger column bound. This improves the additive convention $Z_0=\delta$, $Z_1=C_N+L/\lambda_1$ whenever both finite contributions are positive. It also bounds $Z_2$ because the head and tail are disjoint after application of $\mathcal N''$. More explicitly, for a convolution derivative with support radius $k_*$ a tail input reaches the head only in the output strip $N-k_*<|k|\le N$. Hence $C_N\le L\|BP_{\rm strip}\|$. The unscaled tail residual in $Y_0$ equals $\|\left[P,F\right]\!(\bar x)\|$ by (7).

For KS in the divided odd-mode normalization, $D_k=2(\nu k^3-k)$, $\mathcal N=x*x$, $n=N+1$ and $\nu n^2>1$. Take $\lambda_1=2n(\nu n^2-1)$, $L=2\|\bar x\|$, $M_2=1$. For even Swift–Hohenberg, $D_k=\mu-(1-q^2 k^2)^2$, $\mathcal N=\nu_2 x*x-x*x*x$. For $qn>1$ and positive tail denominator take $\lambda_1=(q^2n^2-1)^2-\mu$, $L=\|2\nu_2\bar x-3\bar x*\bar x\|$, $M_2=|\nu_2|+3(\|\bar x\|+r_*)$. Monotonicity beyond $n$ and two differentiations prove the constants. Highest nonzero harmonics of a nonconstant finite series generate a doubled or tripled harmonic, explaining why a truncated zero alone cannot certify an unforced equilibrium.

For 2D Navier–Stokes in the supplied vorticity convention, physical $k=(i,2j)$, omit zero and use the Laplace-preconditioned bilinear multiplier $-(p\times q)/(|p|^2 |k|^2)$ with $p+q=k$. Since $|p\times q|=|p\times k|$, the absolute value is at most $1/(|p||k|)$. On an omitted output $|k|\ge n$ this gives $1/n=1/\sqrt{\lambda_1^{\rm Lap}}$ for $\lambda_1^{\rm Lap}=n^2$. The derivative costs at most $2\|\bar x\|/n$ on that output, and globally $Z_2\le\max(\|B\|,1)$ for the already preconditioned equation. For viscosity $\nu$ before normalization the nonlinear bound acquires $1/\nu$. The derivative loss explains the square root. A center extending outside the inverse box adds at most $2\|A\|\|\bar x-P\bar x\|$ to the derivative bound computed at the retained center. The supplied rectangular certificate improves on the crude global bound by computing near columns and bounding far inputs with $|q|\ge23$, $|k|\ge12$.

If only the global first eigenvalue $\lambda_1$ of a positive base operator is given, a cutoff law needs a growth hypothesis. For example $|D_k|\ge\lambda_1 |k|^\alpha$ on $|k|>N$ gives $\lambda_1(N)\ge\lambda_1 n^\alpha$ on a one-dimensional integer grid. A derivative multiplier $|k|^d$ costs at most $n^{d-\alpha}/\lambda_1$ for $\alpha\ge d$. Nonnormal operators need an inverse-norm or least singular value bound. The eigenvalues of the triangular matrix with diagonal ones and upper entry $M$ stay fixed while its inverse norm grows.

### 6.2 The radius and the independent test

The derivative varies by at most $2Z_2\|h\|$. Integrating along a radius bounds $\|\mathcal T(\bar x+h)-\bar x\|$ by $Y_0+Z_{\rm lin}r+Z_2r^2$ and the supremum derivative norm by $Z_{\rm lin}+2Z_2 r$ for $r\le r_*$. The two sufficient tests are
$$
 Y_0+Z_{\rm lin}r+Z_2r^2<r,\qquad
 \kappa=Z_{\rm lin}+2Z_2r<1. \tag{14}
$$
Together they imply a unique fixed point in that closed ball by completeness. The first test with $Z_2r^2\le Y_0$ implies the second by substitution. Alternatively double the quadratic coefficient in the first test for a sufficient single inequality. With $Y_0=Z_{\rm lin}=0$, $Z_2=3/4$, $r=1$, the polynomial passes but $\kappa=3/2$. This is realized by $T(x)=3x^2/4$. Multiplying (14) by the positive gap gives the denominator-free form proved in `gap_radii`. A ball in a fixed symmetry class gives local uniqueness there. Dynamical stability requires a different argument.

The accompanying `radii.json` contains scalar inputs for 12 KS, three Swift–Hohenberg and one vorticity example, plus the three cubic centers. The independent calculation checks all polynomial values, contraction factors and small-radius margins. It reconstructs 15 diagonal tails and three cubic derivative kernels. In seven rows the sum of **separately rounded** upper bounds for spill and tail exceeds the recorded bound on their unrounded sum. This is compatible with rounding after addition. All 15 pass again using the separate inputs and the maximum in (13), including the recomputed curvature estimates. The vorticity row checks $\max(\mathrm{near},\mathrm{far})+\mathrm{shift}\le Z_1$. Finite inverse, residual and spill estimates remain supplied inputs.

| Example | Cutoff or inverse box | Inverse tail or far estimate | Certified test radius |
|---|---:|---:|---:|
| KS, $\nu=3/4$ | 30 | $2/89249$ | $965\,10^{-42}$ |
| Swift–Hohenberg, $\mu=1/4,\nu_2=0$ | 32 | $4/4734975$ | $421\,10^{-57}$ |
| Vorticity, larger center $(26,16)$ | $(11,7)$ | $275284543521641/500000000000000$ | $17\,10^{-28}$ |

An independent small nonlinear example takes $F=(u+v^2-1/8,4v+u^2)$, $A=\operatorname{diag}(1,1/4)$, $\bar x=(1/8,0)$. Direct substitution gives $Y_0=1/256$, $Z_{\rm lin}=1/16$, $Z_2=1$, $r=1/128$. The map is $(1/8-v^2,-u^2/4)$ and the inequalities hold on the entire one-norm ball.

**Why the gap cannot suffice.** For projection onto $u$, $F=(u,\gamma v+cu^2)$ has zero return for arbitrary leakage. $F=(u+cv^2,\gamma v)$ has return and no leakage. $F=(u+cu^2,\gamma v)$ commutes exactly at every $c$ with fixed tail gap $\gamma>0$ and arbitrary head curvature. Thus a universal $Z_2(N,\lambda_1,\|\Delta\|)$ without nonlinear and inverse data is impossible.

## 7. Symplectic maps and spectral gaps

### 7.1 What projection does to a Hamiltonian map

Let the full symplectic form split as $\Omega=\Omega_R\oplus\Omega_H$, let $Jx=(x,0)$ and $U$ be symplectic. Write $UJ=(G,H)$. Pullback gives
$$
 G^*\Omega_R-\Omega_R=-H^*\Omega_H,\qquad
 \|DG^\top\Omega_R DG-\Omega_R\|\le\|\Omega_H\|\|DH\|^2 . \tag{15}
$$
Here $H$ is leakage, the omitted component of $UJ$. This is an exact estimate in derivatives of (7). A small state defect at one point gives no derivative estimate. With two canonical pairs take
$U(u,v)=(cu+sv,-su+cv)$, $c=3/5,s=4/5$. Direct multiplication preserves the full form. The closure $G=cI$ has zero return on every lifted state, yet multiplies area by $9/25$. Taking the coarse law to be identity instead preserves area with nonzero prediction error.

For an invertible smooth map and an absolutely continuous law with finite terms the differential entropy change equals $\mathbb E\log|\det DU|$ by change of variables. It vanishes for a symplectic map and equals $2\log(3/5)$ for the reduced pair above. If only coordinates $Y$ are observed and $X$ hidden, conservation of full fine entropy gives $\Delta S_{\rm app}(Y)=\Delta G_Y-\Delta S(X\mid Y)$ under a consistent discrete partition. Distinguish this from the commutators of drift and kick generators in a splitting expansion. For example with $T=p^\top M^{-1}p/2$, $\{V,\{T,V\}\}=-\nabla V^\top M^{-1}\nabla V$. Its derivative supplies the factor two in a force-gradient kick. No projection is involved.

The supplied [processed integrator study](https://github.com/Foundation-0/physics0/pull/26) illustrates the distinction. In its FPUT reversal at step $0.32$ two final projected histogram entropies were zero. All 256 samples returned to the original cell for the processed symplectic method and none for the fourth-order Runge–Kutta method. This is a reported numerical diagnostic. A small shadow-energy error also allows frequency error to accumulate.

### 7.2 What a quantum gap actually bounds

For a finite self-adjoint $H$ and orthogonal $P$, the exact block identity is
$$
 PH^2P-(PHP)^2=PHQHP=(QHP)^*(QHP)\succeq0 .
$$
Its norm equals $\|[P,H]\|^2$ by the off-diagonal block form. If $QHQ\ge\lambda_*Q$ on $Q$ and $E<\lambda_*$, eliminate the omitted part of an eigenvector to obtain
$$
 Qv=-(QHQ-E)^{-1}QHP\,Pv,\qquad
 \|Qv\|\le\frac{\|[P,H]\|}{\lambda_*-E}\|Pv\| .
$$
The Schur correction to $PHP$ is negative semidefinite with norm at most $\|[P,H]\|^2/(\lambda_*-E)$. In particular if $H^2\ge\gamma H$ is already certified then $(PHP)^2\ge\gamma PHP-\|[P,H]\|^2P$. Zero commutator occurs for every diagonal $\operatorname{diag}(0,\gamma)$ with a coordinate projector, for arbitrarily small or large $\gamma>0$. Thus the gap must come from other information.

The supplied quantum work contains **34 energy lower bounds and 11 gap or obstruction files**. Energy bounds follow by adding translates of local lower forms with transfers summing to zero. That controls an extensive ground energy. A uniform gap above the kernel needs, for example, positivity of $H^2-\gamma H$. For a periodic frustration-free projector chain of length $M\ge2n$, take $L=n-1$ bonds per window, weights $c_j>0$, $T=\sum c_j$, $C_k=\sum c_jc_{j+k}$ by zero extension. Suppose the unweighted local gap is at least $\gamma$ and $C_k\le C_1$ for $k\ge2$. For weighted translates $B_i$ one gets
$$
 \sum_i B_i^2\preceq C_1 H^2+(C_0-C_1)H,\qquad
 \lambda_{\rm exc}\ge(\gamma T^2/L-C_0+C_1)/C_1 . \tag{16}
$$
Indeed nonadjacent bonds commute and their products are positive. A joint energy and translation eigenstate at energy $\lambda_{\rm exc}>0$ has bond mean $\lambda_{\rm exc}/M$. The unweighted window support has expectation at most $L\lambda_{\rm exc}/(M\gamma)$. Cauchy–Schwarz on that support yields $\langle B_i^2\rangle\ge\gamma T^2\lambda_{\rm exc}/(LM)$, proving (16). See the [weighted-window method](https://arxiv.org/abs/1512.00088). With the supplied eight-site input $11/29$ and weights $(73,102,113,116,113,102,73)$ the lower bound is $997151/3256120$. This replay checks the implication, taking the local gap as input. The unweighted three-site input $1/2$ only reaches threshold. A failed patch test is inconclusive about the infinite system.

### 7.3 Mixing, cuts and inertial consensus

For a connected undirected $d$-regular graph write $\theta_2$ for the second largest adjacency eigenvalue. The Laplacian gap is $m=d-\theta_2$. On mean-zero vectors the lazy walk $(I+A/d)/2$ has norm $\rho=1-m/(2d)$. The absolute nontrivial Ramanujan bound gives $\rho\le(1+2\sqrt{d-1}/d)/2$ with the bipartite $-d$ eigenvalue mapped to zero. For a nonlazy bipartite walk that eigenvalue prevents ordinary mixing. The mean projector commutes in all cases. For an imperfect update with mean-zero error bounded by $\eta$ on each step the disagreement bound is
$$
 \|x_t-\bar x\mathbf1\|_2\le \rho^t\|x_0-\bar x\mathbf1\|_2+
        \eta(1-\rho^t)/(1-\rho).
$$
The error may come from a projection or a forcing term. It cannot be inferred from $m$.

An explicit bipartite two-lift of $K_{4,4}$ flips the sheet exactly on the four diagonal edges. Symmetric sheet modes give the base spectrum, antisymmetric modes use the sign block $\mathbf1\mathbf1^\top-2I$ whose square is $4I$. Thus the characteristic polynomial is $x^6(x^2-16)(x^2-4)^4$, $m=2$, $\rho=3/4$. For $1\le |S|\le8$ the centered indicator gives
$|\partial S|\ge m|S|(16-|S|)/16\ge |S|$.
One sheet crosses exactly eight edges, so the minimum bisection is eight and edge expansion is exactly one. This reproduces the small lift's invariants. The larger supplied 2560-vertex degree-ten lift has nontrivial endpoints $\pm6$ and a 2560-edge bisection, giving $m=4$, $h=2$ by the same argument conditional on its spectrum. Directed graphs require a specified walk or undirected projection.

For inertial consensus $\ddot x+\gamma\dot x+JLx=0$ the mode roots are $(-\gamma\pm\sqrt{\gamma^2-4J\lambda})/2$. For $J>0$ the slowest exponential rate is optimized at $2\sqrt{Jm}$, since the underdamped rate increases to this point and the slow overdamped root decreases in magnitude thereafter. Suppressing every oscillatory mode needs $2\sqrt{J\lambda_{\max}}$. A gap governs disagreement damping. Critical damping of the slow mode permits transient amplification in other observables.

## 8. Inversion from one spacetime point

Write the available data as $y=Ax+\xi$, where $A$ includes propagation and the detector. For any reconstruction on admissible set $S$ and $\|\xi\|\le\delta$,
$$
 \inf_{\widehat x}\sup_{x\in S,\|\xi\|\le\delta}\|\widehat x(Ax+\xi)-x\|
 \ \ge\ \tfrac12\sup_{\substack{x,x'\in S\\\|A(x-x')\|\le2\delta}}\|x-x'\| .
$$
The midpoint of the two noiseless data is compatible with both inputs. On the whole finite-dimensional Euclidean space, a full-column-rank $A$ gives exactly $\delta/\sigma_{\min}(A)$ by its least singular direction and pseudoinverse. An unbounded null direction makes the worst case infinite even without noise. Taking both dynamics to be zero makes every intertwining defect vanish, including for $A=(1,0)$.

If the measured next observation is $A\mathcal F(x)+\xi$ and the reduced prediction is $G(Ax)$, the discrepancy is $d+\xi$, $d=\Delta_A(x)$. Inverting an injective linear $G$ by its pseudoinverse gives error at most $(\|d\|+\delta)/\sigma_{\min}(G)$ **for the previous observation**. A second injectivity estimate for $A$ is needed to recover the fine state. A single event without a specified observation class or prior cannot uniquely determine a general incident field.

For the mean-square version take centered variables with covariance $S_y\succ0$ and $C=\mathbb E[xy^\top]$. Completing the square proves $W=CS_y^{-1}$ and $R(D)-R(W)=\|(D-W)S_y^{1/2}\|_F^2$. In $y=h x+\xi$ with $0<h<1$, uncorrelated variances $p,q$, the exact inverse loses to the raw measurement iff $q>h^2p(1-h)/(1+h)$. This follows by comparing $q/h^2$ with $(1-h)^2p+q$. At $h=1/2,p=1$ the threshold is $1/12$. The local observer study also supplies the ambiguity $Y=(3X+4Z)/5$ or $(4X+3Z)/5$ for independent standard normals. The marginals coincide while the optimal gains differ. A prior about the medium has observable consequences only through such a coupling.

## 9. Evidence, verification and use

### Source record

The read-only review covered the descriptions and discussion of all four changes. These links pin the corresponding trees.

| Source | Use and boundary |
|---|---|
| [#101 | 5cc964c](https://github.com/Foundation-0/continuum/tree/5cc964c906658bd801d3234088987227ef74d7a8/studies/entropic-madelung-equilibrium) | Research intake and acceptance criteria. The transcript is a set of questions. |
| [Rotating interior PR | 98f43b2](https://github.com/Foundation-0/continuum/tree/98f43b2d9b82459f64ff5545afd41dbe5d970ab0/studies/entropic-madelung-equilibrium) | Rotation, running clock, deformation and rotating-interior equations. The corrections about completeness and long waves govern the interpretation. |
| [Finite-resolution PR | e6cd37f](https://github.com/Foundation-0/continuum/tree/e6cd37f222a5e76ec94f6da9abfe26893ffc579e/studies/entropic-madelung-equilibrium/analysis) | Finite-state package, orbit telescope, transferred clock tests, and later audit comments. |
| [Connections PR | c0f35da](https://github.com/Foundation-0/continuum/tree/c0f35dab73a16d5ab192cf0e0631540afb578397/studies/entropic-madelung-equilibrium/connections) | Saturation law, sum rule and join estimates. Equations (5) and (10)–(12) refine these arguments. |

Local sources read directly included *Charged clock interiors, inner horizons and rotation* and `ClockWallObstructions.lean`, *Exact enclosures and quantum bounds* and `RadiiPolynomial.lean`, *Processed symplectic integration, long-time error and reversible coarse graining*, *Which signal corrections and consensus laws survive inference?* and *Exact interconnect and cage results*. The additional equilibrium-physics and symplectic-PDE report files both contained zero bytes at inspection and recheck. No result is attributed to either. Supplied quantum, graph and numerical studies are identified above wherever their estimates serve as inputs. No remote file, comment or branch was changed.

### Proof coverage

[EquilibriumResolutionObstructions.lean](lean/EquilibriumResolutionObstructions.lean) contains 33 theorems, with `Init` as the only import. Compilation with version 4.37.1 on one execution worker, memory setting 1500 and warnings as errors succeeded with empty diagnostics under the required resource guard. The recorded compilation peak was 378,696 KiB. [ProofDependencies.tsv](ProofDependencies.tsv) lists each theorem. Two have empty dependency lists. The other 31 use only the standard foundations `propext`, `Classical.choice` and `Quot.sound`. There are zero project-defined axioms, proof placeholders, native decision calls or declarations bypassing kernel checks.

| Result | Machine-checked part | Additional written argument |
|---|---|---|
| Observations and entropy | Coordinate identities, transport bound, finite sums, orbit and conditional-divergence telescopes, finite entropy inequality, quartic completion and signed bounds | Identification of probabilities and log ratios, integration of scalar curvature, Fisher estimate |
| Contraction | Positive-gap cancellation, two-column estimate, scaled self-map and strict derivative inequalities, uniqueness for fixed points satisfying the distance estimate | Fourier estimates, function spaces, existence by the contraction principle |
| Geometry | Two-root necessity, scalar sign and charge tests, Maxwell and axial squares, polynomial equality profile, area envelope and remainder, cubic sign | Differential geometry, constraint reduction, boundary terms, trace expansion, continuation assumptions |

The telescope is a standalone proof with the same recursion as [the finite-resolution module](https://github.com/Foundation-0/continuum/blob/e6cd37f222a5e76ec94f6da9abfe26893ffc579e/studies/entropic-madelung-equilibrium/analysis/lean4/EntropicMadelung/FiniteResolutionEquilibrium.lean). It requires no dependency on that package. In particular the stronger divergence telescope needs (10), which metric nonexpansion alone cannot supply.

### Arithmetic replay

The independent verifier uses integer counts and rational arithmetic. For integer mass $n$ it represents $\exp(nD)$ as a product of rational powers with integer exponents. To compare logarithms it reduces the argument by powers of two and evaluates $2\sum_{k=0}^{21}t^{2k+1}/(2k+1)$ with $t=(x-1)/(x+1)\in[0,1/3]$ and remainder at most $2t^{45}/[45(1-t^2)]$. No floating-point value enters the tests. It checks 162 four-step finite trials, four sets of equality data sampled at 17 rational latitudes each, 16 scalar rows, and the response, spectral, symplectic and observer examples. The functional identities and general estimates rely on their proofs above.

All **349** individual scalar changes in [the frozen input](radii.json) were rejected by digest comparison. **170** additional controls bypass that pin, including false derivative margins, altered tail cutoffs, invalid transfer signs, missing flux terms, broken poles and altered spectral witnesses. Counts refer to the executed mutations. Input integrity and mathematical validity are distinct checks.

[run_r4.py](run_r4.py) runs the suite in isolated, optimized isolated and warnings-as-errors isolated configurations, each with bytecode writes disabled. The check option compares with [R4.txt](R4.txt) without replacing it. All three outputs were byte-identical with empty diagnostics and stdout digest `4ee176e434b5940aa30ecabb98c6451dac571c71352a95c67b9bac89b43bb52e`. [SHA256SUMS](SHA256SUMS) covers the delivered sources, input, toolchain pin, report and receipts. The verifier replays the specified scalar and finite tests. It does not repeat the high-resolution evolutions, compute new quantum spectra or rebuild the original large inverse matrices.

### What remains open

- For the rotating interior PR the sharper axisymmetric area question is answered under the displayed constraints. Uniform curvature through the quiet interval, survival without axial symmetry and selection of a continuation still require evolution estimates. The cycle criterion treats an explicitly conditional class of fading streams.
- For the connections PR the one-step, many-step and signed entropy estimates have explicit constants and sharpness tests. A particular higher-derivative theory must still supply its own twist action. Neither the sum rule nor a coarse entropy estimate supplies its quasinormal frequencies.
- For continuum and physics0, equations (4), (10), (13) and (15) specify what must be measured at each resolution. The dependence on a constraint residual, a reverse transition, an inverse estimate or a leaked derivative is testable. A universal identification of all four quantities with a single scalar commutator fails on the examples above.

