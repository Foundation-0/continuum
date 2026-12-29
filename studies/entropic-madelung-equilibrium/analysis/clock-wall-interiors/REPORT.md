# Charged clock interiors, inner horizons and rotation

**Independent derivation and stress test | 29 December 2026**

## Reply to orda-aska on [#102](https://github.com/Foundation-0/continuum/pull/102) and [#104](https://github.com/Foundation-0/continuum/pull/104)

For the continuation in `CLOCK_WALL.md` §3, **$\kappa_-$ is undefined**. Charge keeps the sphere open and the longitudinal Killing field stays spacelike at every finite proper time. Surface gravity zero would require an actual horizon. The theory with the covariant clock at rest also admits ordinary Reissner-Nordström (RN), with $|\kappa_-|>0$ for separate horizons. A change in the high-curvature tail of the earlier spherical wall cannot decide which continuation occurs.

Three results for [#103](https://github.com/Foundation-0/continuum/pull/103) and [gravity #41](https://github.com/Foundation-0/gravity/pull/41) follow.

1. **Rotation.** The radial Gürses-Gürsey metric fails a pointwise cubic trace test for a running clock plus Maxwell. Allowing the Kerr-Schild mass to depend on latitude still excludes a full active shell with regular poles. The charged axial dipole of the evolving tube does admit a linear continuation. Its two coupled equations below give a test for a nonlinear code with nonzero total angular momentum. The twist of `DEFORMED_CHARGE.md` has a different parity in $\cos\theta$.
2. **Stability.** Every nondegenerate minimum of the sphere violates longitudinal null convergence. Even with balanced positive streams, the total NEC fails at every potential maximum. For a decaying counterstream on the fixed radiation-free tube we obtain a sufficient power for finite integrated flux. This does not control the clock's own parallel-frame singularity. Simply replacing $\mu$ by $\mu(t)$ violates conservation.
3. **Resolution.** The change of apparent entropy equals the backward refinement mismatch minus the forward mismatch. For a geodesic test ensemble, the expansion and shear bounds control the transport of the Fisher estimate. No microscopic entropy source or clock equation follows from this identity.

**A specific comparison to run.** In the $J\to0$ limit of a charged, rotating evolution, monitor $r^4\dot\Omega/a-4QB$ and $a\dot B+Q\Omega$ in the gauge below. The first should stay at $-6J$. The time derivative of the second should equal $-2aB/r^2$. With $M=1,Q=0.9,E_c=30,\mu=0$, the linear prediction at $t=4$ is $B/J=-4.397548315197735$. No late-time conclusion follows from this short evolution.

## Reading guide and evidence

Use $(-+++)$, $G=c=1$, $R^\alpha{}_{\beta\mu\nu}=\partial_\mu\Gamma^\alpha_{\nu\beta}-\partial_\nu\Gamma^\alpha_{\mu\beta}+\cdots$. Stress components below include $8\pi$ and are **covariant orthonormal** components unless explicitly mixed. Write $\mathcal K$ for Kretschmann, $C^2$ for the real, signed Weyl contraction, and $K$ for slice expansion. In the rotating comparison alone $K$ abbreviates $\mathcal K$ and $a$ is spin per mass. All analytic statements concern the displayed models under the stated hypotheses.

| Source at inspection | Last change and material used |
|---|---|
| [continuum #101, 5cc964c](https://github.com/Foundation-0/continuum/tree/5cc964c906658bd801d3234088987227ef74d7a8/studies/entropic-madelung-equilibrium) | Research intake, 22 exchanges. The README requires an action test and distinguishes stationarity from stability. The transcript is a source of questions. |
| [continuum clock-wall PR, d440074](https://github.com/Foundation-0/continuum/tree/d4400746ee13ca42502dafcd284fb93db056e16d/studies/entropic-madelung-equilibrium) | Head registers `PREREGISTRATION_QUIET_STRETCH.md`. Used `CLOCK_WALL.md` §§2-5, `MATTER_CLOCK.md` §§1-5, `ROTATING_INTERIOR.md`, `DEFORMED_CHARGE.md`, `ANGULAR_WAVES.md`, `REPAIRED_WALL_PROOF.md`, `PARTICLES.md`, `ROTATION.md` and their equations and checks. |
| [continuum analysis PR, 95795cd](https://github.com/Foundation-0/continuum/tree/95795cd652245820099ff79223e6efce914b40f6/studies/entropic-madelung-equilibrium/analysis) | Head ports `RefinedDefect.lean`. Used `REPORT.md`, `peer_audit_clockwall`, `peer_audit_wave2` §5, `peer_audit_wave6` and the finite-resolution Lean package. Its compilation receipts cover its own sources. |
| [continuum connections PR, c0f35da](https://github.com/Foundation-0/continuum/tree/c0f35dab73a16d5ab192cf0e0631540afb578397/studies/entropic-madelung-equilibrium/connections) | Head records four review fixes. `CONNECTIONS.md` §§2.5, 2.6, 3, 6, `check_connections.py`, `regularity_ladder.py` and `lean/RefinedDefect.lean` concern response and measurable closure error. Its survey predates the latest clock work. |
| [physics0 #26, 013f271](https://github.com/Foundation-0/physics0/tree/013f271d3db10b0bbd20ae9d09b95c5ed8d3cfda/studies/processed-symplectic-reversible-coarse-graining) | Processed symplectic study. Checked the shipped report against the local Door 38 entropy study and receipt. The finite-resolution package referenced by the connections PR itself was #25. |
| [gravity main, 6ace5ee](https://github.com/Foundation-0/gravity/tree/6ace5ee42eac3b6f01abc14925dc0c436f31acd9) and [gravity log-curvature PR, d7dbd6b](https://github.com/Foundation-0/gravity/blob/d7dbd6b5c67db58a3e94322774f9ce2612ae9380/studies/log-curvature-vacuum-stability/REPORT.md) | Read-only inspection. The log-curvature study is on the PR branch. §§2, 4 and 5 separate the exact Kerr vacuum, odd-order inner roots and the extra quadratic spin-2 pole. |

**Why these distinctions matter.** For the repaired auxiliary action in this PR and the gravity log-curvature PR, eliminating $H$ from $\mathrm{tr}(\log H-H+I-HX)$ gives $-\mathrm{tr}\log(I+X)$. The printed $(H-I)X$ coupling leaves an extra $\mathrm{tr}X$. On the repaired Ricci-flat vacuum branch $X=0,H=I$ even for singular Kerr. In the pair-sum curvature operator of the connections PR §3 the spherical angular two-form instead has eigenvalue $(1-(\nabla r)^2)/r^2$. Full double summation doubles this eigenvalue. Neither curvature action is the clock action. In particular the spin-2 ghost calculation of the gravity log-curvature PR does not transfer to the constrained clock.

| Branch | Centre and inner boundary | Inner Killing gravity | Scope |
|---|---|---|---|
| Active homogeneous clock, $Q\ne0,\mu\ge0$ | Positive radius floor. No second finite-time Killing horizon | Undefined | Exact ODEs. Infinite-time end depends on flux |
| Covariant clock left at rest, subextreme RN | Singular centre and Cauchy horizon in maximal RN | $-(r_+-r_-)/(2r_-^2)$ | Ordinary electrovac. Ori experiment adds null matter |
| Neutral logarithmic curvature wall | de Sitter centre. Two horizons above threshold | Negative at the inner root | Spherical reduced theory. Wave obstruction in the indicated extensions |
| Point charge in the same logarithm | Singular centre | Negative at a distinct inner root | The charge term changes sign of the input near zero |
| Tuned stationary comparisons below | Smooth flat or de Sitter core, triple inner zero | Zero by construction | Metric or reduced response only. No claim of selection by the clock |

## 1. The evolving solution

### Action, lapse and field equations

With the extrinsic curvature sign for which $K=\partial_t\log\sqrt h$ at unit lapse and zero shift, the clock-wall PR uses, up to the common gravitational normalization,

$$
S=\int N\sqrt h\,[{}^3R+\sigma_{ij}\sigma^{ij}+\tfrac{4}{3} K\phi+E(\phi)-F_{\mu\nu}F^{\mu\nu}]\,dt\,d^3x,
\quad E=E_c\sin^2(w\phi),\quad w^2=\frac{2}{3E_c}.
$$

Here $E_c>0$, $\sigma$ is trace-free extrinsic curvature, and $\phi$ is spatially constant. For the homogeneous branch,

$$
ds^2=-dt^2+a(t)^2 dz^2+r(t)^2 d\Omega_2^2,\qquad
H_z=\dot a/a=K/3+2s,\quad H_T=\dot r/r=K/3-s.
$$

There is no specified static clock factor $\Phi(r)$ in this action. $N=1$ here fixes proper time. In clock time $N_\phi=1/\dot\phi$. Use $u=1/r^2,\ q=Q^2/r^4,\ d=\mu/(a^2r^2)$ and $P=\dot\phi$. The exact equations are

$$
\begin{aligned}
6s^2-2u+2q+2d&=E,&
\dot s&=-Ks+(u-2q+d)/3,\\
K&=-3E'/4=-\sin(2w\phi)/(2w),&
P&=u+3s^2+E,\\
\dot K&=(2E/E_c-1)P,&\dot E&=-4KP/3 .
\end{aligned}
$$

To reproduce them, keep the lapse free and use $A_z=V(t)$. Divide out the sphere and the length in $z$. The reduced Lagrangian is

$$
ar^2\left[\frac{2}{3N}(\dot a/a-\dot r/r)^2+\frac{2N}{r^2}
+\frac43\phi(\dot a/a+2\dot r/r)+NE+\frac{2\dot V^2}{Na^2}-2Nd\right].
$$

The last term represents prescribed balanced null streams in this reduction. Its metric variations give their pressures. The Maxwell equation gives $\dot V=-NQa/r^2$ in the chosen orientation. Vary before substituting the charge. The verifier checks both scale equations, the lapse constraint, clock identities and constraint propagation. In `MATTER_CLOCK.md` the covariant alternative is $R+\frac43\psi(\phi)\nabla\cdot n-V_c(\phi)$ with unit timelike $n$, $k=-3E'/4,\ \psi=\phi+k,\ V_c=2k^2/3-E=-E^2/E_c$. Its clock equation is $\psi'(K-k)=0$. On active intervals $\psi'=2E/E_c>0$. At whole phases $w\phi=n\pi$ the covariant equations also allow the clock to stay at rest. This is a genuine branch choice.

For $0<|Q|<M,\mu=0$ start from RN at

$$
r_0=(3M+\sqrt{9M^2-8Q^2})/4,\quad
a_0=\sqrt{2M/r_0-1-Q^2/r_0^2},\quad s_0=a_0/r_0,\quad\phi_0=0.
$$

Indeed $\dot r=-a$ on the inward RN segment and $K=0$ there exactly when $2r^2-3Mr+Q^2=0$. The larger root is between the RN horizons. The outer region, outer horizon and part of the trapped region are ordinary RN. The join has no thin layer. the Wave 6 audit here finds a $C^3$ join with a fourth-derivative mismatch. Positive-stream initial data below instead solve the modified constraint and make no electrovac matching claim.

### Existence, radius and curvature

For $Q\ne0,\mu\ge0$,

$$
K^2=\tfrac{3}{2} E(1-E/E_c)\le 3E_c/8,\qquad
r^2\ge r_{\min}^2=\frac{\sqrt{1+2E_cQ^2}-1}{E_c},\qquad
6s^2+2d\le E_c+2/r_{\min}^2.
$$

The radius inequality follows from $E_c r^4+2r^2\ge2Q^2$. Thus both logarithmic scale derivatives, $P,\dot K,\dot s$ are bounded, and the smooth ODE extends past any finite proper time. The norm $a^2$ of $\partial_z$ stays strictly positive there. At $\dot r=0$ the whole gradient of $r$ vanishes. Both future radial expansions vanish together on a **spacelike** homogeneous slice. Calling this a Cauchy horizon would attach a Killing normalization to a different geometric object.

The following are closed forms at **every** event, including turning points. Substitution of the previous equations makes them algebraic in the instantaneous state. Put

$$
X=\dot K/3+2\dot s+H_z^2,\quad
Y=\dot K/3-\dot s+H_T^2,\quad Z=H_zH_T,\quad W=u+H_T^2.
$$

The six sectional curvatures in time, longitudinal and two angular directions are $(X,Y,Y,Z,Z,W)$. This follows by differentiating the diagonal metric and dividing $R_{ijij}$ by $g_{ii}g_{jj}$. All off-diagonal pairs vanish. Hence

$$
\begin{aligned}
R &=2(X+2Y+2Z+W),\\
R_{\mu\nu}R^{\mu\nu}&=(X+2Y)^2+(X+2Z)^2+2(Y+Z+W)^2,\\
\mathcal K&=4(X^2+2Y^2+2Z^2+W^2),\\
C^2&=\tfrac43(X-Y-Z+W)^2=\mathcal K-2R_{\mu\nu}R^{\mu\nu}+R^2/3.
\end{aligned}
$$

The preceding bounds control every entry uniformly. The angular sectional curvature is precisely the eigenvalue of the connections PR §3. No $r=0$ limit or inner horizon is in the running chart. A given radius can be visited at different clock phases. Even an expanding end with $r\to\infty$ differs from spatial infinity. For instance with $\mu=0$ on that end $R$ vanishes at whole phases and approaches $4E_c$ along half phases, using the trace below and $3s^2\to E_c/2$ there.

### Energy conditions, slopes and waves

The Maxwell plus stream stress in the slice frame is $\operatorname{diag}(q+d,-q+d,q,q)$. It obeys NEC, WEC, DEC and SEC for $d\ge0$. Define

$$
x=E/E_c,\qquad D=xE/2,\qquad L=4xP/3.
$$

The clock contributes $\operatorname{diag}(-D,D-L,D-L,D-L)$. This follows either from the covariant action or directly by subtracting the material stress from the three Einstein components $2Z+W,-2Y-W,-X-Y-Z$. Thus the full effective source in Einstein units is

$$
8\pi T_{\mu\nu}^{\rm eff}=\rho n_\mu n_\nu+p_z e^z_\mu e^z_\nu+
 p_T(e^\theta_\mu e^\theta_\nu+e^\varphi_\mu e^\varphi_\nu),
\qquad
(\rho,p_z,p_T)=(q+d-D,-q+d+D-L,q+D-L),
$$

where $e^z=a\,dz,\ e^\theta=r\,d\theta,\ e^\varphi=r\sin\theta\,d\varphi$. In particular $R=3L-4D$. The equations give $\dot D=-KL$ and $\dot\rho+H_z(\rho+p_z)+2H_T(\rho+p_T)=0$.

| Condition on total effective stress | Necessary and sufficient test at any event |
|---|---|
| NEC | $L\le 2d$ and $L\le 2q+d$ |
| WEC | Same two inequalities |
| DEC | Same two inequalities |
| SEC | NEC and $3L\le 2(q+d+D)$ |

For type I stress, the null sums are $2d-L,2q+d-L$. The differences are $2q+L-2D,d+L-2D$. Both differences are nonnegative since $3L-8D=4x(u+3s^2)\ge0$. Adding each sum to its difference supplies $2\rho$. The SEC adds $\rho+p_z+2p_T\ge0$. These arguments give the equivalences, including equality cases.

* With no streams **all four fail wherever $E>0$**, and all hold at $E=0$. The clock alone fails all four off the nodes. Even a very small violation matters for null focusing.
* At any nondegenerate radial minimum, $2d-L=2(Z-Y)=-2\ddot r/r<0$. In fact $\rho=u$ there. Positive density does not restore the WEC.
* With streams, at $x=1$ the two NEC bounds would imply $3L\le4(q+d)$, while $P-(q+d)=E/2+6s^2>0$ gives the opposite strict inequality. For $x\ge1/2$ the additional SEC test fails independently, since
$$
3L-2(q+d+D)=(3x-1)E+(4x-2)u+(12x+6)s^2>0 .
$$

The focusing issue is precise. For a radial affine null tangent $\ell$, $R_{\ell\ell}=-2r''(\lambda)/r$ by spherical symmetry. A trapped sphere cannot turn around along such a ray with nonnegative $R_{\ell\ell}$ throughout. Penrose's trapped-surface argument uses null convergence together with global hypotheses. A failure of SEC alone would not address it.

**No scalar barotrope.** One can compute the background slopes wherever $\dot\rho\ne0$. Set $q'=-4H_Tq,\ d'=-2(H_z+H_T)d$ and use primes here only for proper-time derivatives. Then

$$
\frac{p_z'}{\rho'}=\frac{-q'+d'-KL-L'}{q'+d'+KL},\qquad
\frac{p_T'}{\rho'}=\frac{q'-KL-L'}{q'+d'+KL},\qquad
L'=\frac{4}{3E_c}\{\dot E P+E(-2H_Tu+6s\dot s+\dot E)\}.
$$

They can be undefined. For example with $\mu=0$ and $H_T=K=0$, $E=E_c,s=0$, the constraint fixes $q=u+E_c/2$ and both numerator and denominator vanish. Maxwell itself has stress slopes $-1,+1$ while photons travel on the light cone. The slopes do not measure characteristic speeds.

The running clock has a degenerate kinetic coefficient. On the timelike branch write the derivative part of its scalar Lagrangian as $P_c(X)=-c\sqrt{2X}$ with $c>0$. Then $P_{c,X}+2XP_{c,XX}=0$ and $P_{c,X}<0$. The usual sound-speed quotient has zero denominator. The homogeneous preferred-foliation theory has an elliptic constraint, so it would be incorrect to infer a propagating scalar, or a general proof of causal response, from a formal infinite speed. See the [cuscuton Hamiltonian analysis](https://arxiv.org/abs/1703.08226).

For the $\mu=0$ charged homogeneous background I reran the pinned `verify_clock_wall.py` from the clock-wall PR separately. With $\ell\ge2$, $j=\ell(\ell+1)$, $b=k_z^2r^2/a^2$, the twist kinetic entries are $j(j-2)/(j-2+b),4j$. Its even-sector check gives determinant $16j^2(j-2)(j+b+r^2P)^2/D_e$ and a positive diagonal minor. The 81 coefficients in $D_e$ in shifted nonnegative variables are positive. The PR uses harmonic reconstruction from $\ell=2,\ldots,6$, with a separate exact audit in `peer_audit_clockwall` here. The short-wave principal speeds there satisfy $c^2=1$ in both parities. The upstream numerical speed test reached a maximum deviation $9.6\cdot10^{-4}$ on its sample. The dipole has light and a conserved spin sector, with no radiative gravitational dipole.

These results give no kinetic ghost or superluminal propagating mode in that calculation. They leave long-wave growth, the elliptic response, stream perturbations and general rotating backgrounds separate. In the rerun the $k_z=0,\ell=2$ twist amplification was 161 at $t=8$ and 3459 at $t=40$. The latest clock-wall PR registers the interval $1.9$ to $2$ in phase for further study. A finite deformation evolved to $1.9$ cannot settle the later peak.

## 2. Affine length, fading flux and surface gravity

### The running branch has an optical instability of its own

For an axial null geodesic with conserved $p_z=1$, $d\lambda=a\,dt$ and $R_{\ell\ell}=(2d-L)/a^2$. This is also the radial tidal sum in a parallel screen. The relevant identity is

$$
\frac{d}{dt}(ar^2 s)=\frac{a}{3}(1-2Q^2/r^2+\mu/a^2).
$$

The proof of Theorems 8 and 9 in the clock-wall PR follows. Every successive whole phase occurs in finite $t$. Otherwise monotonic $\phi$ could stall only at such a phase, since $P\ge E$. Near it let $b$ be the positive remaining distance in $\phi$, $y=rb$. There $|K|\le b,\ E\ge b^2/2$, so
$\dot y\le r(b^2/3+b|s|-3s^2-b^2/2)-1/r\le-1/r$.
The constraint and $E\le2b^2/3$ imply $\dot r\le 2y/3+1/\sqrt3$, forcing $\int dt/r$ to diverge and $y$ eventually negative.

For $\mu=0$, any zero of $s$ has $\dot s<0$. At a whole phase $r\ge |Q|$. On $r\ge|Q|$, $|s|\ge\sqrt{E/6}\ge |K|/3$, so the radius shrinks for positive shear and grows for negative shear. On the subinterval $E\ge E_c/2$ each cycle, $|H_T|\ge\sqrt{E/6}(1-1/\sqrt2)$ in this region and the duration has a positive lower bound from bounded $P$. If $s$ stayed positive, a return from below $|Q|$ at a phase node would require $s=0$ there. Thus each cycle would shrink $r$ by a fixed factor forever, contradicting the floor. Once $s<0$, from the next node $r\to\infty$ and $H_z\le-|s|$, so $a\to0$.

For $r\ge2|Q|$ the identity gives $\int_t^\infty a\,dt\le6ar^2|s|$ since $ar^2s<0$. At half phases $L\ge4E_c/3$, hence $R_{\ell\ell}\to-\infty$ along a sequence at finite affine distance. Bounded polynomial scalars coexist with a genuine singularity. The Misner-Sharp mass $r(1+\dot r^2)/2$ grows at least as $r/2$ here at increasing radius. This is distinct from the finite-radius RN shell effect.

For constant $\mu>0$, $ar\ge\sqrt{2\mu/(E_c+2/r_{\min}^2)}$. For any fixed causal geodesic constants, $dt/d\lambda=\sqrt{m^2+p_z^2/a^2+J_{\rm orb}^2/r^2}\le C r$. After each node take $b$ to be the elapsed clock displacement, $y=rb,\ d\tau=dt/r$. The same bounds give $dy/d\tau\le5y^2/3+y/\sqrt3+2<5$ until $y=1$. Every cycle therefore contributes at least $\min(1,r_{\min}\pi/w)/5$ to $\int dt/r$. This proves future causal completeness for that homogeneous model. Negative $\mu$ voids the bounds. A classical stop at an expanding whole phase instead allows an RN white-hole continuation. The scalar scattering in the clock-wall PR `ANGULAR_WAVES.md` warns against inferring quantum regularity.

### Fading counterstream, with the assumptions made explicit

**N1 test-field estimate.** The conservation residual for a homogeneous longitudinal stream pair is $\dot d+2(H_z+H_T)d=\dot\mu/(ar)^2$. Arbitrary fading in this ODE needs a source. A freely transported beam can instead vary along the tube. In conformal time $d\eta=dt/a$ let $\ell_\pm=a^{-2}(\partial_\eta\pm\partial_z)$ and $8\pi T^{\rm beam}=F(z+\eta)\ell_-^\flat\otimes\ell_-^\flat/r^2$. These tangents are affine, and the spherical volume factor cancels $r^{-2}$ in the divergence. Along $z=\eta+c$,

$$
8\pi T^{\rm beam}_{++}=\frac{4F(2\eta+c)}{a^4r^2},\qquad
8\pi\int T^{\rm beam}_{++}\,d\lambda_+=4\int\frac{F(2\eta+c)}{a^2 r^2}\,d\eta.
$$

Since $d(1/a)/d\eta=-H_z$ is bounded, $1/a\le C(1+\eta)$. On the forever-running radiation-free background, $\eta\to\infty$ and $r\to\infty$. If $0\le F(v)=O(v^{-p})$ the fluence is finite for $p>3$, and the pointwise beam contribution tends to zero for $p\ge4$. Conversely, eventually $|s|\ge1/(2r)$ and $ar^2|s|$ decreases, so $ar$ is bounded above and a nonintegrable positive tail has divergent fluence. These are sufficient tests with a gap. This $v$ is a tube null coordinate. There is no derived scattering law mapping an exterior Price tail to this profile, and the beam does not backreact in this calculation.

### RN control and the Ori matching calculation

For any static seed $ds^2=-f\,dT^2+dr^2/f+r^2d\Omega^2$ use the same invariant formulas in §1 with
$X=-f''/2,\ Y=Z=-f'/(2r),\ W=(1-f)/r^2$.
These rational identities also hold between horizons. At a positive zero take the regular ingoing chart $ds^2=-f\,dv^2+2dv\,dr+r^2d\Omega^2$. The normalized generator $\partial_v$ has signed surface gravity $f'/2$. For RN,

$$
f=1-2M/r+Q^2/r^2,\quad r_\pm=M\pm\sqrt{M^2-Q^2},\quad
\kappa_\pm=\frac{r_\pm-r_\mp}{2r_\pm^2}.
$$

On this branch $R=0$, $\mathrm{Ric}^2=4Q^4/r^8$, $C^2=48(Mr-Q^2)^2/r^8$ and $\mathcal K=C^2+8Q^4/r^8$. At each horizon substitute $r=r_\pm$ in these finite expressions. They vanish at spatial infinity. The full RN continuation diverges at zero for $Q\ne0$. The running branch uses these formulas only down to $r_0$. Its $r_-$ is an excised RN coordinate value, even if the later sphere happens to attain that numerical radius. A coincident extremal RN horizon requires separate initial data.

**Controlled null-shell experiment, N0 method and N1 integration.** Use the charged Vaidya matching of [Ori](https://doi.org/10.1103/PhysRevLett.67.789), with the two-region prescription also discussed by [Bonanno, Khosravi and Saueressig](https://arxiv.org/pdf/2010.04226). Fix charge and write $f_i=f(R,m_i)$ on the outgoing shell. There $2\,dR=f_i\,dv_i$. Equality of incident dust flux measured along the shell gives $(dm_1/dv_1)(dv_1/d\lambda)^2=(dm_2/dv_2)(dv_2/d\lambda)^2$. Set $v=v_1,\ \delta=m_2-m_1$, primes now denoting $d/dv$. Then

$$
R'=f_1/2,\qquad m_2'=m_1'f_2/f_1,\qquad
(\log\delta)'=-2m_1'/(R f_1).
$$

Here $m_2$ is pulled back to the shell as a function of $v_1$. A separate integral check follows from differentiating $f_1$ along this ray. With $B'=-\partial_R f_1/2$ at fixed $m_1$ and $B(v_0)=0$,

$$
\delta=\delta_0(f_1/f_{1,0})e^B,\qquad d\lambda/dv=e^{-B}.
$$

The latter is the affine geodesic equation on side 1, normalized to unit initial derivative. The jump is also the Misner-Sharp mass difference at fixed $Q,R$.

Take $M=1,\ Q^2=9/10,\ v_0=12,\ R_0=r_-+1/50,\ m_1=1-1/(3v^3),\ \delta_0=10^{-4}$. The tail is illustrative. The shell starts trapped and remains trapped because $f_1'=-2m_1'/R<0$ at a putative first zero. The radius decreases above the instantaneous inner root and therefore tends to $r_-$. Put $k=|\kappa_-|$. The equation for $R-r_-$ has limiting linear coefficient $-k$ and forcing $O(v^{-3})$. Variation of constants with damping at least $k/2$ eventually gives $R-r_-=O(v^{-3})$. Thus $B=kv+\mathrm{const}+O(v^{-2})$. The exact equation
$f_1'+B'f_1=-2v^{-4}/R$ gives $f_1\sim-2v^{-4}/(kr_-)$ by the integrating factor, or l'Hôpital on the increasing integral divided by $e^B v^{-4}$. Consequently

$$
\delta\sim C v^{-4}e^{kv},\qquad C>0.
$$

The outgoing jump matters. With $\delta_0=0$ this same equation keeps the jump zero. Neither a simple zero alone nor a single ingoing flux proves a nonlinear universal rate.

At $v=240$ the jump is $4.27035738652325\cdot10^{55}$. The slope $\log(16\delta_{240}/\delta_{120})/120=0.6761401920439542$ is close to $k=0.6763586945907676$. The instantaneous uncorrected slope is $0.6595850922931573$. In the clock-wall PR `inner_horizon.py` the RN value $0.5873$ in the comparison table refers to a **finite-window**, tail-corrected prediction for the mass derivative. Its script uses $Q^2=0.9$ and the interval $42$ to $48$, giving $k-4\log(48/42)/6$. The upstream rerun gave 0.5873 for both measured and predicted slopes and 0.67636 for the surface gravity.

### The other spherical wall and the exponent in the connections PR

The repaired curvature theory takes $H=2M/r^3-q,\ q=Q^2/r^4$, $h(\psi)=H$, $f=1-r^2\psi$, and
$h=-\log(1-\beta\psi)/\beta,\ \beta>0$ for the logarithm. Put $w_c=d\psi/dH=e^{-\beta H}$, $A=3H-q=-rH'$. Thus

$$
\psi=(1-e^{-\beta H})/\beta,\quad f'=r(Aw_c-2\psi),\quad
\kappa_h=\tfrac12 r_h(A_hw_{c,h}-2/r_h^2).
$$

The positive-horizon mass curve at $r>\sqrt\beta$ is
$$
M_h(r)=\frac{Q^2}{2r}-\frac{r^3}{2\beta}\log(1-\beta/r^2)
=\frac{r}{2}+\frac{Q^2}{2r}+\sum_{n=2}^\infty\frac{\beta^{n-1}r^{3-2n}}{2n}.
$$
It diverges at both ends and is strictly convex by locally uniform termwise differentiation. Since $f'_h=2w_{c,h}M'_h/r_h$, a separate inner horizon is simple with $\kappa_-<0$. Its only degeneracy is merger. For $M=1,\beta=1/2,Q=0$, $r_-=0.7386793540402082$ and $|\kappa_-|=0.8938164947232841$.

**Exact limits and energy audit of this comparator.** In the neutral case let $y=2\beta M/r^3$. The tuple $(\beta X,\beta Y,\beta Z,\beta W)$ is $1-e^{-y}p$ entrywise for $p=(1+9y^2/2,1+3y/2,1+3y/2,1)$. This and §1 give closed forms at every radius and at both positive roots by direct substitution. At zero $(R,\mathrm{Ric}^2,\mathcal K,C^2)\to(12/\beta,36/\beta^2,24/\beta^2,0)$ and all four vanish at infinity. For a point charge use the same static derivative tuple with the charged $H$. Its $H\to-\infty$ gives unbounded $W$, hence divergent $\mathcal K$. For either charge the weak-field limit is RN through $r^{-2}$.

For general $Q$ define the geometrical stress $G/(8\pi)$, expressed below with the same $8\pi$ absorbed. It need not coincide with the microscopic sources of the reduced action. The mixed time and radial eigenvalues agree, so their exchange in a trapped region poses no ambiguity. Direct substitution gives
$$
\rho=3\psi-Aw_c,\qquad p_r=-\rho,\qquad
P_T=\rho+p_T=-r\rho'/2=w_c(4q+\beta A^2)/2.
$$
Here $\rho=3[1-(1+\beta H)e^{-\beta H}]/\beta+qw_c\ge0$. NEC and WEC hold throughout. SEC holds exactly for $P_T\ge\rho$, DEC exactly for $P_T\le2\rho$. The radial slope is $-1$, the transverse slope $-1+P_T'/\rho'$ wherever defined. For $Q=0$ the SEC and DEC tests reduce respectively to
$$
e^y\le1+y+3y^2/2,\qquad e^y\ge1+y+3y^2/4,\qquad
dp_T/d\rho=2-3y/2 .
$$
Each test changes sign at its unique positive equality by the strictly increasing power series $(e^y-1-y)/y^2$. SEC fails near zero radius and DEC fails in the far field. The transverse slope exceeds unity for $0<y<2/3$ and is negative for $y>4/3$. A material perturbation action would be needed to identify either slope with sound.

The clock-wall PR studies **continuous** crossing flux on the neutral logarithmic background. For $ds^2=-e^{2\gamma}du\,dv+r^2d\Omega^2$ set $F=-(\nabla r)^2,\ p=-r_u,\ b=-F/(2r_v)$ in the trapped domain. Its reduced equations include
$$
r_v=-F/(2b),\quad M_v=L_{\rm in}b,\quad
(\log p)_v=f_r/(2b),\quad
(\log b)_u=L_{\rm out}w_c/(rp).
$$
Under hypotheses A-D in `REPAIRED_WALL_PROOF.md`, including a slowly varying $v^{-P}$ flux with $P>2$, its early-horizon result is $M_v\to k r_-(r_-^2/\beta-1)/(2w_{c,-})$. The reduced mass grows linearly while $r(1+F)/2$ stays bounded. The proof concerns a particular limiting extension with divergent dust energy. I use it here as a sourced comparison. At $v=240$ the upstream continuous rerun gave $M_v=0.35351$ against its finite-time prediction $0.35354$ and asymptotic limit $0.36026017$. RN shell junction laws do not follow from these modified equations.

### Minimal degeneracy and its wave cost

**N1 local criterion.** For general smooth $\psi(H)$ with $w_c>0$, set $\sigma=-Hw_{c,H}/w_c$, $T=r/w_c$ where $H>0$. For $Q=0$,

$$
\frac{d\log T}{d\log r}=1-3\sigma,\qquad
f'=rG,\quad G=3Hw_c-2\psi,\quad G_H=w_c(1-3\sigma).
$$

At a stationary root $G=0$ and $f''=-3Hw_c(1-3\sigma)$. Thus a triple inner crossing requires **both** $3Hw_c=2\psi$ and $\sigma=1/3$ at that finite $H$. There
$$
f'''=-27H^2w_c\,\sigma_H/r.
$$
An ordinary triple inner zero has $f'''<0$, so $\sigma_H>0$. The twist sign $T'\ge0$ fails immediately on the core side in the Lovelock-type test of the clock-wall PR. For charge, $d\log T/d\log r=1-A\sigma/H$ and at $f'=0$,
$f''=w_c[4q-A(1-A\sigma/H)]$. Thus the triple condition is $1-A\sigma/H=4q/A$ for $A>0$, which need not be marginal. These are local tests. In the neutral problem an eventual $\sigma\le1/3$ implies $w_c(H)\ge c H^{-1/3}$ by integration and precludes a bounded $\psi$. Conversely a tail exponent alone cannot set the two finite-horizon equalities. Even a limiting exponent one allows both convergent and divergent response integrals depending on logarithms.

The soft-wall growth estimate of the connections PR is conditional on its flux reduction. If $M_v=C M^{1-\sigma}$ for constant $C>0$ and $0<\sigma<1$, then $M^\sigma=M_0^\sigma+\sigma C(v-v_0)$. The limiting twist condition $\sigma\le1/3$ gives at least cubic growth within that family. At $\sigma=0$ the ODE gives exponential growth. This argument uses no clock field.

The broader uncharged obstruction in the clock-wall PR `ROTATION.md` assumes its twist action and relabelling identity. In the notation of the connections PR §2.6 the integrated defect is $|\kappa_+|Z_+r_+^2+|\kappa_-|Z_-r_-^2$ for positive horizon weights. The outer term survives inner degeneracy. A triple root has no general stability guarantee. Compare [inner-extremal spherical models](https://arxiv.org/pdf/2205.13556), [rotating models](https://arxiv.org/abs/2207.08864) and the [semiclassical instability analysis](https://arxiv.org/abs/2303.03562).

**An explicit localized response law.** Minimal here means lowest finite multiplicity consistent with an inner sign change and $f'=0$. That multiplicity is three by the sign argument in the gravity log-curvature PR. No norm on deformations is specified. For a seed with simple inner zero $b$, let $0<\epsilon<\min(b,r_+-b)$ and
$$
H_\epsilon(r)=
\begin{cases}
1-\exp[-z^2/(1-z^2)], & |z|<1,\quad z=(r-b)/\epsilon,\\
1,& |z|\ge1 .
\end{cases}
$$
In this definition $z=(r-b)/\epsilon$ applies on both pieces. The factor is smooth, positive off the root and equals $z^2+O(z^4)$ there. Take $f_*=H_\epsilon f_0$. Then $f_*'''(b)=6f_0'(b)/\epsilon^2$, with no extra horizons. At $b$ the tuple is $(2/b^2,2/b^4,4/b^4,4/(3b^4))$ in the same invariant order. Both the exterior and core are unchanged.

To realize this as a neutral saturation curve, choose units $b=1$, $\beta=1-e^{-1}$, $M_*=1/(2\beta)$ and the neutral log seed at $M_*$. Then $f_0'(1)=-2+3/(e-1)\in(-1/3,0)$. Define $\psi_*(H)=(1-f_*(r))/r^2$ at $r=(2M_*/H)^{1/3}$. This response is strictly increasing for all sufficiently small $\epsilon$. In fact $3Hr^2\psi_*'=2(1-f_*)+rf_*'$. Within the collar this tends uniformly in $z$ to $2+f_0'(1)(H_\epsilon+z\partial_z H_\epsilon)$ as the width tends to zero. With $t=z^2/(1-z^2)$, $z\partial_z H_\epsilon=2t(1+t)e^{-t}\le2/e+8/e^2<2$. Hence the limiting expression exceeds one, and outside the collar monotonicity is original. The inverse $h_*$ exists. This tunes one mass, preserves the de Sitter centre and weak field, and incurs the twist failure just proved. The charged, rotating metric construction is given below. Neither construction changes the running clock potential or solves the clock selection problem.

## 3. Rotation with charge

### Active clock, first order in angular momentum

**N1 reduction.** Let $\alpha=J/M$ and use the $\mu=0$ background. The exterior KN gauge is $A_{\rm em}=-Qr(dt-\alpha\sin^2\theta\,d\varphi)/(r^2+\alpha^2\cos^2\theta)$. In the trapped region use the exterior Killing coordinate as $z$. For a homogeneous axial dipole set

$$
ds^2=-dt^2+a^2dz^2+r^2[d\theta^2+\sin^2\theta(d\varphi+\Omega(t)dz)^2],
\qquad A_{\rm em}=V(t)dz+B(t)\sin^2\theta\,d\varphi.
$$

Here $t$ is proper slice time, $\Omega,B=O(J)$, and the square retains a convenient quadratic completion. The system below is linear in spin. A uniform azimuthal shift in time is gauge. On each slice the twist is removed locally by $\varphi\mapsto\varphi+\Omega z$, so the intrinsic curvature is unchanged. The spatial determinant and $K$ are independent of $\Omega$. The shear square gains $r^2\sin^2\theta\,\dot\Omega^2/(2a^2)$. The electric square contains $(\dot V-\Omega\dot B\sin^2\theta)^2/a^2$ and $\dot B^2\sin^2\theta/r^2$, and the magnetic square to this order is $4B^2\cos^2\theta/r^4$. The clock adds no axial kinetic term. Averaging the quadratic part over angles and using the background $\dot V=-Qa/r^2$ gives

$$
3\mathcal L_2=r^4\dot\Omega^2/a+8Q\Omega\dot B+4a\dot B^2-8aB^2/r^2.
$$

This sector closes at first order. The axial vector harmonic is the sphere Killing field, its symmetrized angular gradient vanishes, its divergence is zero and there is no $z$ derivative. The axial momentum constraint has zero shear divergence and zero linear electromagnetic momentum along the azimuth because $F_{\varphi z}=0$. Scalar constraints have no odd dipole term. Thus neither the lapse nor a density perturbation has been silently fixed by the axial variation.

The two variations give
$$
\frac{r^4}{a}\dot\Omega=4QB-6J,\qquad
\frac{d}{dt}(a\dot B+Q\Omega)=-\frac{2aB}{r^2}.
$$
Equivalently $(a\dot B)^{\cdot}+a(2/r^2+4Q^2/r^4)B=6aQJ/r^4$. The integration constant is fixed by the KN side
$$
\Omega_{\rm KN}=-\alpha(2Mr-Q^2)/r^4,\quad B_{\rm KN}=\alpha Q/r,\quad
\dot r=-a,\qquad a^2=2M/r-1-Q^2/r^2.
$$
Substitution verifies both equations. The data inherited at $r_0$ are these values and $a\dot B=a_0^2\alpha Q/r_0^2$. On every finite proper-time interval the coefficients and $1/a$ are bounded, so the linear continuation exists uniquely there. At a turn one cannot continue simply by inserting the evolving $r(t)$ into the KN profiles. The first equation would require $(6Mr-4Q^2)(1+\dot r/a)=0$ throughout. Orientation reversal makes the ordinary scalar invariants even in spin, so through linear order their polar and equatorial values are exactly those of §1. A second-order interior solution is needed to distinguish those values dynamically.

### Maximal slice at the join, through order $\alpha^2$

**N0 background, N1 verification.** The exterior horizon function is $\Delta=r^2-2Mr+Q^2+\alpha^2$. It gives $r_\pm=M\pm\sqrt{M^2-Q^2-\alpha^2}$ and $\kappa_\pm=(r_\pm-r_\mp)/[2(r_\pm^2+\alpha^2)]$ on the unmodified KN branch. Each horizon shifts by $\mp\alpha^2/(2\sqrt{M^2-Q^2})+O(\alpha^4)$ at fixed subextreme $M,Q$. Only the outer horizon is needed for the running continuation.

To obtain starting data, put $D(r)=2Mr-r^2-Q^2$. For a graph $r=R(\theta)$ invariant along the two Killing directions, the three-volume integrand per unit Killing coordinates is
$$
\sin\theta\sqrt{R^2+\alpha^2\cos^2\theta}\sqrt{D(R)-\alpha^2-R_\theta^2}.
$$
Write $R=r_0+\alpha^2 U+O(\alpha^4)$, $\gamma=4r_0-3M>0,\ \eta=D(r_0)/r_0^2$. The leading derivative of $r\sqrt D$ vanishes at $r_0$, its second derivative is $-\gamma/\sqrt{D(r_0)}$. The explicit $\alpha^2$ coefficient at fixed radius is $\cos^2\theta\sqrt D/(2r)-r/(2\sqrt D)$ before the $\sin\theta$ factor. Its radial derivative there is $-(1+\eta\cos^2\theta)/\sqrt D$. The graph-gradient term contributes $r_0\Delta_{S^2}U/\sqrt D$. Thus
$$
(r_0\Delta_{S^2}-\gamma)U=1+\eta\cos^2\theta,\qquad
U=-\frac{1+\eta/3}{\gamma}-\frac{\eta(3\cos^2\theta-1)}{3(\gamma+6r_0)}.
$$
Smoothness imposes $U_\theta=0$ at the poles. All harmonic eigenvalues of the linearized operator are strictly negative, yielding a unique smooth perturbative coefficient. At $Q=0$ this is $-(14-\sin^2\theta)/(36M)$, agreeing with [Maurya, Gutti and Nigam, who also treat KN](https://arxiv.org/pdf/2404.15140). This is a maximal graph on the KN side. The clock perturbation at order $\alpha^2$ and its evolution remain separate.

The actual four-dimensional slice metric in the clock-wall PR `ROTATING_INTERIOR.md` is $\alpha_z^2 dz^2+\eta_\varphi(d\varphi+\omega_z dz)^2+\gamma_\theta d\theta^2$, with coefficients depending on both clock and latitude. Its uncharged spin estimate $8\pi|J|\le A\exp(E_c A/8\pi)$ assumes the axial symmetry used in its constraint argument. For charged repeating tubes, Theorem 10 uses a stable area minimizer and electric flux to give $32\pi^2Q^2/A\le8\pi+E_c A$, or $A\ge4\pi r_{\min}^2$. Area control alone allows concentration of curvature on a small patch. Neither estimate supplies a Boyer-Lindquist radial function.

### A stationary comparison and an obstruction to sourcing it with the clock

**N0 geometry, N1 independent contraction.** Here $a$ denotes spin per unit mass. Lift a *static* seed $f=1-2m(r)/r$ by the Gürses-Gürsey prescription. Set $y=a\cos\theta$, $S=r^2+y^2$, $\Delta=r^2+a^2-2rm$. Then

$$
ds^2=-\frac{\Delta}{S}(dt-a\sin^2\theta\,d\varphi)^2+
\frac{S}{\Delta}dr^2+S\,d\theta^2+
\frac{\sin^2\theta}{S}[a\,dt-(r^2+a^2)d\varphi]^2.
$$

This choice gives $g_{t\varphi}=-2arm\sin^2\theta/S$. For $m=r^3\psi/2$ the leading angular shift is $-a\psi$, as in [the clock-wall PR, Rotation §2](https://github.com/Foundation-0/continuum/blob/d4400746ee13ca42502dafcd284fb93db056e16d/studies/entropic-madelung-equilibrium/ROTATION.md). At any positive root $h$ of $\Delta$, $\Omega_h=a/(h^2+a^2)$ and $\kappa_h=\Delta'(h)/[2(h^2+a^2)]$ with the signed Killing convention. Indeed change to $dv=dt+(r^2+a^2)dr/\Delta$, $d\tilde\varphi=d\varphi+a\,dr/\Delta$. The generator $\chi=\partial_v+\Omega_h\partial_{\tilde\varphi}$ has $\chi_r=S/(h^2+a^2)$ there. Its squared norm has radial derivative $-\Delta'(h)S/(h^2+a^2)^2$ at fixed $\Omega_h$, giving $\partial_r\chi^2=-2\kappa_h\chi_r$. Thus $\Delta=r^2f+a^2$ generically moves even a static degenerate root. For a fixed seed with $f\sim-c_0(r-h)^3$, $c_0>0$, the nearby root moves by $\delta\sim(a^2/(c_0h^2))^{1/3}$ and has $\kappa\sim-3c_0\delta^2/2$ for a smooth Taylor expansion. Keeping the same triple root requires retuning the geometry.

With $b=m'$, $c=m''$, define

$$
\begin{aligned}
\lambda&=(2b y^2+crS)/S^2, & \nu&=2br^2/S^2,\\
U&=\frac{6mr(r^2-3y^2)+2b(y^2-2r^2)S+crS^2}{6S^3},
&V&=\frac{y[m(3r^2-y^2)-brS]}{S^3}.
\end{aligned}
$$

The mixed Ricci eigenvalues are $\lambda,\lambda,\nu,\nu$, giving

$$
R=2(\lambda+\nu),\quad R_{ab}R^{ab}=2(\lambda^2+\nu^2),\quad
C^2=48(U^2-V^2),\quad
K=C^2+4(\lambda^2+\nu^2)-\tfrac43(\lambda+\nu)^2 .
$$

These formulas give the exact polar functions by $y=a$. Equivalently the axis values use $S_a=r^2+a^2$, $U_a=mr(r^2-3a^2)/S_a^3+b(a^2-2r^2)/(3S_a^2)+cr/(6S_a)$ and $V_a=am(3r^2-a^2)/S_a^3-abr/S_a^2$. On the equator $y=0$ they simplify to

$$
C^2_{\rm eq}=\frac{4(6m-4rb+r^2c)^2}{3r^6},\qquad
K_{\rm eq}=f''{}^2+4(f'/r)^2+4[(1-f)/r^2]^2.
$$

For the derivation put $\tau=t-a\varphi$, $\xi=\varphi/a$, $p^2=\Delta/S$, $q^2=(a^2-y^2)/S$. In the orthonormal coframe $(p(d\tau+y^2d\xi),dr/p,dy/q,q(d\tau-r^2d\xi))$, ordered pairs $(01,02,03,12,13,23)$, the covariant Riemann matrix has diagonal $(A,B,B,-B,-B,D_*)$, where

$$
D_*=\frac{2mr(r^2-3y^2)}{S^3},\qquad
B=\frac{D_*}{2}-\frac{br^2}{S^2},\qquad
A=\frac{2b(r^2-y^2)}{S^2}-\frac{cr}{S}-D_*.
$$

The only off-diagonal entries up to symmetry are $R_{0123}=2V$, $R_{0213}=V$, $R_{0312}=-V$. The verifier differentiates the coframe, constructs the torsion-free metric connection from the commutators, and checks all 36 entries symbolically. It separately differentiates the coordinate metric at three rational points. Contraction gives $K=4(A^2+4B^2+D_*^2-12V^2)$, $\lambda=-A-2B$, $\nu=D_*-2B$, $6U=-A+2B+D_*$. Rational tensor identities continue across the change of sign of $\Delta$ and extend by limits at a regular horizon and the coordinate axis. See also [Torres and Fayos, Eqs. 2.1 to 2.6 and Theorem 1](https://arxiv.org/pdf/1611.03654).

**N1 algebraic obstruction.** The metric above cannot describe an open region of the active cuscuton clock in [the clock-wall PR, Matter Clock §1](https://github.com/Foundation-0/continuum/blob/d4400746ee13ca42502dafcd284fb93db056e16d/studies/entropic-madelung-equilibrium/MATTER_CLOCK.md) sourced only by that field and one Maxwell field. This holds even if the sources have no assumed alignment or Killing symmetry. Write $N=G-\mathrm{tr}(G)I/4$ for the trace-free mixed Einstein tensor, $F$ for the mixed Maxwell **stress** in Einstein units. The double Ricci pairs give $N^2\propto I$. Also $\mathrm{tr}F=0$, $F^2\propto I$. In the following Maxwell algebra the electric and magnetic components absorb the common normalization, so the energy density is half the sum of their squared norms. In a local Lorentz frame the Maxwell square is proportional to $[(|\mathbf E|^2+|\mathbf B|^2)^2/4-|\mathbf E\times\mathbf B|^2]I$ by direct multiplication, including for a null field. Cyclicity gives

$$
\mathrm{tr}[(N-F)^3]=\mathrm{tr}(N^3-3N^2F+3NF^2-F^3)=0 .
$$

The trace-free clock stress would have to equal $N-F$. For timelike clock normal $n$ and $L=-(\rho_{\rm clock}+p_{\rm clock})$ in the same units, it is $-L(n\otimes n^\flat+I/4)$, with eigenvalues $(3,-1,-1,-1)L/4$. Its cubic trace is $3L^3/8$, forcing $L=0$. But on a running segment $L=4(E/E_c)n^\mu\partial_\mu\phi/3>0$ away from the phase nodes. A radial mass replacement therefore fails the field equations already at a point. Additional matter such as independent null streams, metrics with different Ricci structure, and the time-dependent axisymmetric evolution in the clock-wall PR fall outside this argument.

### What reaches the ring in the stationary comparisons

**N0 limits, N1 application.** For Kerr-Newman, $m=M-Q^2/(2r)$,

$$
C^2=48\frac{[Mr(r^2-3y^2)-Q^2(r^2-y^2)]^2-y^2[M(3r^2-y^2)-2Q^2r]^2}{S^6},
\qquad K=C^2+\frac{8Q^4}{S^4}.
$$

At the pole as $r\to0$, $C^2\to48(Q^4/a^8-M^2/a^6)$ and $K-C^2\to8Q^4/a^8$. At the equator $C^2=48(Mr-Q^2)^2/r^8$, $K-C^2=8Q^4/r^8$. Retaining a bare charge term while smoothing only $M$ leaves the leading charged divergence intact.

The neutral repaired logarithmic wall has $m=k r^3(1-e^{-2\beta M/r^3})$, $k=1/(2\beta)$ for $r>0$. The exponential and its derivatives vanish faster than powers at the positive-side endpoint. More generally take $m=k r^3+o(r^3)$ with the corresponding differentiated remainders through second order. With $u=y/r$ fixed, the exact limiting functions are

$$
\begin{aligned}
R&\to 24k/(1+u^2),\\
K&\to 96k^2\frac{6u^8-2u^6+11u^4+4u^2+1}{(1+u^2)^6},\\
C^2&\to 192k^2\frac{u^4(u^4-6u^2+1)}{(1+u^2)^6}.
\end{aligned}
$$

The bounds are uniform since substituting $y=ur$ leaves bounded rational coefficients multiplying $m/r^3,b/r^2,c/r$. At the pole both quadratic invariants vanish in the limit, but that point lies off the ring. Two actual ring approaches give $(K,C^2)=(96k^2,0)$ at $u=0$ and $(30k^2,-12k^2)$ at $u=1$. Lorentzian Weyl contraction can be negative. For $k\ne0$ this precludes a $C^2$ metric extension identifying both paths with the same ring point, despite bounded scalar values. For $k>0$ the transverse effective null-energy sum $\nu-\lambda\to-12ku^2/(1+u^2)^2$ is also negative for finite $u\ne0$. These limits diagnose the rotating cubic core of a static seed. The bouncing clock spacetime has no such seed.

**N0 canonical geometric scalar.** In the coframe $e^i$ above the verifier also checks all components of the closed conformal Killing-Yano equation
$\nabla_i h_{jk}=g_{ij}\zeta_k-g_{ik}\zeta_j$ with $\zeta=(\partial_\tau)^\flat$ for

$$
h=r e^0\wedge e^1+y e^2\wedge e^3
 =\tfrac12 d[(y^2-r^2)d\tau-r^2y^2d\xi].
$$

With the normalization fixed this gives genuine scalars $X=h_{ab}h^{ab}/2=y^2-r^2$, $Z=h_{ab}({}^\star h)^{ab}/2=\pm 2ry$. Thus $X^2+Z^2=S^2$ singles out the ring and $(\sqrt{X^2+Z^2}-X)/2=r^2$ singles out the full disk at zero. Their geometric meaning depends on the principal two-form of this class. Neither scalar is the expansion of the clock.

### Angular dependence still obstructs a charged clock interior

**N1 conditional obstruction.** Allow $m=m(r,y)$ in the *ingoing* Kerr-Schild metric. This specification matters because the previous Boyer-Lindquist differential change can cease to be integrable. With $p=\Delta/(2S)$, $q^2=(a^2-y^2)/S$, take the coframe

$$
e^0=dv+y^2d\xi,\quad e^1=dr-p e^0,\quad e^2=dy/q,\quad e^3=q(dv-r^2d\xi),\qquad
g=2e^0 e^1+(e^2)^2+(e^3)^2 .
$$

Direct symbolic contraction gives covariant frame Ricci

$$
\begin{pmatrix}
Z&\lambda&X&Y\\
\lambda&0&0&0\\
X&0&\nu&0\\
Y&0&0&\nu
\end{pmatrix},\qquad
2S^2Z=\partial_y[(a^2-y^2)\partial_y\Delta],
$$

where $\lambda,\nu$ use the previous formulas at fixed $y$,
$S^2 X=q[(y^2-r^2)m_y+rS m_{ry}]$, $S^2Y=2qrym_y$.
Hence $N$ has a null eigenvector $k\parallel\partial_r$ and $\mathrm{tr}(N^3)=0$ even when $N^2$ is no longer scalar.

Take the running clock with $L>0$ and only one Maxwell field. In the clock frame write $F$ for its mixed stress and $\rho$ for its energy density. Expanding the cube of $N=F-L(n\otimes n^\flat+I/4)$ now gives

$$
0=\mathrm{tr}(N^3)=3L^2(L-4\rho)/8 .
$$

Normalize $k=n+s$ with $s$ unit spatial. Since $Nk\parallel k$, one has $Fk=\alpha k-Ln$ for some $\alpha$. But $Fk$ is null by $F^2\propto I$ and metric self-adjointness, hence $2\alpha L-L^2=0$. The time component is $-\rho+\mathbf P\cdot s=-L/2$ with $\mathbf P$ the energy flux. Therefore $\rho=L/4$ and $\mathbf P\cdot s=-\rho$. In the common normalization $\rho^2-|\mathbf P|^2=(|\mathbf E|^2-|\mathbf B|^2)^2/4+(\mathbf E\cdot\mathbf B)^2$. Equality forces a null electromagnetic field propagating along $-s$. On the KN electrovac side $F^2=(Q^4/S^4)I$ in Einstein units. This excludes direct smooth attachment of an active patch to a non-null charged Kerr-Newman field at finite regular radius.

Moreover, on any other null direction $n+t$ with $|t|=1$, Ricci contraction equals $\rho(1+s\cdot t)^2-L<0$. In particular $Z<0$ since the first frame vector is null and independent of $k$. Yet $\int_{-|a|}^{|a|} S^2Z\,dy=0$ on every complete fixed-$r$ shell with bounded $\partial_y\Delta$ at both poles. Thus even null Maxwell matter cannot support a whole active shell within this ansatz. A clock inactive on an open angular sector or a metric with additional independent functions requires a separate analysis.

The scalar formulas above extend to this ingoing angular ansatz using partial $r$ derivatives at fixed $y$. To see why, lower all four indices in the null coframe. The verifier checks every pair entry having at most as many 0 indices as 1 indices. Those with fewer 0 than 1 indices vanish. Each agrees with the radial-profile tensor at the same $m,m_r,m_{rr}$. In a complete contraction each 0 must pair with a 1, since the inverse null metric only pairs those indices across. Entries containing angular derivatives have an excess of 0 indices and there is no opposite excess to cancel it. In particular $\mathcal K$ and $C^2$ alone miss the angular Ricci flux $Z$. The issue of noncircular coordinates also arises in [parameterizations beyond circularity](https://arxiv.org/abs/2203.00105).

### A ring-free, inner-extremal comparison with exact KN exterior

**N1 construction, geometry only.** The clock on the resting KN branch has $\phi=K=E=0$ on its maximal foliation. A function of those values cannot detect the ring. A useful covariant diagnostic of the field equations is $\mathcal I=\mathrm{tr}[(N-F)^3]$ with the trace-free tensors of the stationary test. On a clock plus Maxwell solution it must equal $3L^3/8$ at each event. It measures a necessary source condition and supplies no curvature bound. On the active branch the source tests above obstruct the proposed stationary replacements. There is no clock-only ring cure in these classes with the stated field content.

There is a simple scalar cutoff for the *metric* problem. Use the [principal tensor](https://arxiv.org/pdf/1712.08070) of the radial family, normalized as above. Let $\mathcal R^2=(\sqrt{X^2+Z^2}-X)/2$ in terms of its two contractions. In this paragraph $X,Z$ refer to that two-form. Thus $\mathcal R=r$ on the positive sheet, invariantly specified given $h$. Choose $0<Q^2+a^2<M^2$, $b=M-\sqrt{M^2-Q^2-a^2}$ and $c=M+\sqrt{M^2-Q^2-a^2}$. Take
$$
0<\epsilon<\min\{(c-b)/2,(b-Q^2/(2M))/3\},\qquad
Q^2/(2M)<d_0<d_1<b-\epsilon.
$$
These intervals are nonempty since $2Mb=b^2+Q^2+a^2$. Define $j(t)=e^{-1/t}$ for $t>0$ and $0$ otherwise,
$$
t=\frac{\mathcal R^2-d_0^2}{d_1^2-d_0^2},\quad \chi=\frac{j(t)}{j(t)+j(1-t)},\quad
\Delta_*=(1-\chi)(r^2+a^2)+\chi(r-b)(r-c)H_\epsilon(r),\quad
m_*=\frac{r^2+a^2-\Delta_*}{2r}.
$$

* In the transition $d_0<r<d_1$ both terms being interpolated are positive. Below it the metric is flat. Above it $H_\epsilon$ vanishes only at $b$. Hence the only positive roots are $b,c$. Locally $\Delta_*=(b-c)(r-b)^3/\epsilon^2+O((r-b)^4)$, so $\kappa_b=0$ and $\kappa_c=(c-b)/[2(c^2+a^2)]$. Both horizons are smooth in the ingoing chart. At $a=0$ the same radial formula gives the charged spherical comparator.
* For $r\ge b+\epsilon$ the metric is exactly KN, keeping both the Maxwell weak-field coefficients and the full exterior. For $r>0$ the invariant formulas use $m_*$ and its first two derivatives. Every transition is smooth away from $S=0$. For $r\le d_0$ set $m_*=0$ by continuity. Here the usual flat oblate map $X_1+iX_2=\sqrt{r^2+a^2}\sin\theta\,e^{i\varphi},\ X_3=r\cos\theta$ exhibits the ordinary flat metric. Fill the disk once in Cartesian space. A whole neighborhood of the ring has vanishing Riemann tensor, removing any path or derivative ambiguity. In the spherical limit the centre is flat as well. The choices depend on the spin, circumventing the fixed-profile splitting by retuning.
* This cutoff uses an extra geometric structure. If genuine latitude dependence is desired, evaluate the **seed** invariants $X,Z$ and $S=\sqrt{X^2+Z^2}$ in the ingoing chart and replace $\chi$ by $\chi[1-\tfrac12(1-\chi)y^2/S]$ on $d_0<r<d_1$ alone. Here $y^2=(S+X)/2$. The new weight stays in $[0,1]$, all boundary jets agree, and the flat neighborhood and horizons are unchanged. At the pole use weight $\chi[1-(1-\chi)a^2/(2S_a)]$ and at the equator use $\chi$ in the preceding curvature formulas. This is a covariant prescription relative to the seed tensor, with no claim that the new metric retains that principal tensor.
* An effective stress can always be assigned by $G/(8\pi)$. A smooth source-free Maxwell flux cannot have $Q\ne0$ through a sphere bounding a ball, by Stokes' theorem. Matching this flat filling to a charged exterior requires a charge source, different topology or modified matter equations. A smooth cut of the KN potential using $\chi$ would introduce a current, and extra stress would still have to be provided. The charge tube of the clock-wall PR avoids a contractible central sphere. The collar is no solution of its active clock equations.

For the static triple root, a test outgoing null ray $x=r-b>0$ obeys $\dot x=-C x^3/2+O(x^4)$ in advanced time with $C>0$. Thus $x\sim(Cv)^{-1/2}$ by differentiating $x^{-2}$. The boost $dv/d\lambda$ then grows like a constant times $v^{3/2}$ since $dv/d\lambda$ is proportional to $1/|f|$ by Killing energy. This removes the simple-horizon exponential factor on the fixed seed. It proves neither bounded backreaction nor stability of the tuning under changes of mass.

## 4. Finite resolution on the charged tube

**N0 ingredients, N1 combination and witness.** The clock bounds expansion. A lapse $N$ changes under time relabelling, while proper time $d\tau=N\,dt$ stays fixed. In particular $t'=ct$ sends $N$ to $N/c$ for any $c>0$. A nontrivial bound on the lapse alone cannot follow from this wall. Also the probabilities below describe a test ensemble. The ordinary positive Madelung density cannot supply the negative null stress required of the clock in the clock-wall PR, `MATTER_CLOCK.md` §2. The saturation exponent in the connections PR §2.5 concerns the curvature response. Its wave criterion provides no constraint on a partition or an ensemble.

### A signed one-step identity

Use natural logarithms. Let $\rho_1=\Phi_*\rho_0$ on a finite grid with $\Phi$ bijective. Write $S=-\sum_i\rho_i\log\rho_i$, $\Pi$ for uniform averaging on each block, $\pi$ for block masses. The apparent entropy change is $\Delta S_{\rm app}=S(\Pi\rho_1)-S(\Pi\rho_0)$. For equal-sized blocks it is exactly the change of the histogram entropy. Each occupied transition from block $i$ to block $j$ contributes its probability times $\log(\bar\rho_{0,i}/\bar\rho_{1,j})$, with bars denoting densities per site. These local contributions can have either sign.

Define the forward refinement by the labels (current block, next block) and the backward refinement at the endpoint by (previous block, current block). Denote their averages by $P_+,P_-$. Write $\rho_+=\rho_0,\rho_-=\rho_1$ for the two directions, and $\Phi_+=\Phi,\Phi_-=\Phi^{-1}$. In the notation of section 3 here and the connections PR §6 let

$$
 m_\pm=D(P_\pm\rho_\pm\Vert\Pi\rho_\pm),\qquad
 d_\pm=\|\pi(\Phi_\pm)_*(\rho_\pm-\Pi\rho_\pm)\|_1.
$$

Then, with $G_t=D(\rho_t\Vert\Pi\rho_t)$,

$$
 U=D(\rho_0\Vert P_+\rho_0)=D(\rho_1\Vert P_-\rho_1),\qquad
 G_0=U+m_+,\quad G_1=U+m_-,\quad
 \boxed{\Delta S_{\rm app}=m_{-}-m_{+}},\qquad d_\pm^2/2\le m_\pm .
$$

Indeed each refined cell maps bijectively onto its backward counterpart, so both fine entropy and refined entropy are unchanged. Pairing a blockwise constant logarithm with either the original or the averaged weights gives the same sum. Thus every averaging gap is a relative entropy and the differences telescope. The defect is unchanged on replacing its first density by its refinement since the destination is constant there. Summation contracts the one-norm. For completeness, grouping the positive and negative differences of two laws lowers their divergence by convexity of $x\log x$. The binary divergence at fixed second argument has second derivative $1/[p(1-p)]\ge4$ and vanishes with its first derivative at equality, giving the displayed bound by Taylor integration. Boundary cases follow by limits.

### Fisher information and the clock

Use fixed rectangular blocks of $b_z\times b_p$ sites with $\varepsilon_j=b_jh_j$ for canonical coordinate and momentum spacings $h_j$. Put $u=\sqrt\rho$ and count each nearest-neighbour edge once, with periodic $z$ and free ends in $p$. For positive weights, summation by parts gives

$$
 I_j=4\sum_{x\sim_j y}\frac{(u_x-u_y)^2}{h_j^2}
 =-4\sum_x\rho_x\frac{(\Delta_{h,j}u)_x}{u_x},\qquad
 A_t=\sum_{j=z,p}\frac{1-1/b_j}{4}\varepsilon_j^2 I_j(\rho_t).
$$

Here $\Delta_{h,j}u_x=\sum_{y\sim_j x}(u_y-u_x)/h_j^2$. The spatial term is the discrete Bohm curvature for each momentum channel, with proper spatial Laplacian $a^{-2}\Delta_{h,z}$ and proper bin width $a\varepsilon_z$. The momentum term measures phase-space resolution. No pointwise bound on a sign-changing quantum potential follows. At zeros use the edge formula.

**Block estimate.** For a line of $b$ sites of mass $M>0$, the contribution to its averaging gap satisfies

$$
 \sum_i\rho_i\log(b\rho_i/M)
 \le \frac1M\sum_{i<j}(\rho_i-\rho_j)^2
 \le b(b-1)\sum_{i=1}^{b-1}(u_{i+1}-u_i)^2.
$$

The first step is $\log x\le x-1$ and the variance identity. For the second, $(u_i+u_j)^2\le 2(\rho_i+\rho_j)$ and Cauchy gives $(u_i-u_j)^2\le |j-i|\sum_k(u_{k+1}-u_k)^2$. Use $\max_i\sum_j|i-j|=b(b-1)/2$. On a rectangle first average each row, then average the row masses. Their square roots are Euclidean norms, so their squared differences are bounded by the corresponding sums along columns. Summing over rectangles gives $G_t\le A_t$, with empty lines contributing zero. Hence

$$
 \boxed{-A_0+U+d_-^2/2\ \le\ \Delta S_{\rm app}(\varepsilon)\ \le\ A_1-U-d_+^2/2.}
$$

**Geometric input.** A concrete transport law makes this a clock-dependent estimate. Send test particles of mass $m>0$ along $z$ with zero angular momentum. The positive mass-shell Hamiltonian in proper slice time is $H_\tau=\sqrt{m^2+p^2/a^2}$. Thus $p$ is constant and $z\mapsto z+Z(p)$, where $Z=\int_0^\tau\partial_pH_\lambda\,d\lambda$. This shear preserves the symplectic form. For $Q\ne0,\ \mu\ge0$ on the running homogeneous branch set

$$
 B=\sqrt{3E_c/8}/3+2\sqrt{(E_c+2/r_{\min}^2)/6}.
$$

Since $|\partial_\tau\log a|=|K/3+2s|\le B$, $a\ge a_0e^{-B\tau}$. Differentiation gives

$$
 0\le Z'(p)=\int_0^\tau\frac{m^2\,d\lambda}{a^2H_\lambda^3}
 \le L_\tau=\frac{e^{2B\tau}-1}{2Bm a_0^2}.
$$

On a grid of exact shifts $n_j=Z(p_j)/h_z\in\mathbb Z$, the map is a permutation. One can replace $A_1$ in the box by the initial-data bound

$$
 \widehat A_1=
 \frac{1-1/b_z}{4}\varepsilon_z^2 I_z(\rho_0)
 +\frac{1-1/b_p}{4}\varepsilon_p^2
 \left(\sqrt{I_p(\rho_0)}+L_\tau\sqrt{I_z(\rho_0)}\right)^2.
$$

Indeed $I_z$ is unchanged. Split each adjacent momentum difference of the shifted amplitudes into an unshifted momentum difference and a spatial translation of one row by $n_{j+1}-n_j$ sites. The latter has row norm bounded by the absolute shift times the norm of the one-site difference by telescoping. Now use $|n_{j+1}-n_j|h_z\le L_\tau h_p$ and the triangle inequality across all rows. The integer shift condition avoids interpolation entropy. The bound concerns this transported probe. A free choice of permutation or preparation cannot be constrained this way by the gravitational action alone.

**Continuous version.** No commensurability condition is needed on a periodic spatial interval times a bounded momentum interval with a positive smooth density. Use equal-volume rectangular bins and Lebesgue averages, with differential entropy in fixed units. The same signed identity holds by unit Jacobian. Set $I_j=4\int|\partial_j\sqrt\rho|^2$, so $I_z=-4\int\rho\,\partial_z^2\sqrt\rho/\sqrt\rho$ by periodicity. In both budgets replace $1-1/b_j$ by $1$. Indeed on an interval of length $\ell$ the first variance bound becomes
$$
 \int \rho\log(\ell\rho/M)\le
 \frac{1}{2M}\iint(\rho(x)-\rho(y))^2\,dx\,dy
 \le \ell^2\int|\partial_x\sqrt\rho|^2,
$$
using $\sup_x\int|x-y|\,dy=\ell^2/2$ and the same pair estimate. The row norm argument carries over by Cauchy applied to the derivative of the row norm. Finally $u_1(z,p)=u_0(z-Z(p),p)$ gives the same transport estimate by the chain rule and the triangle inequality in $L^2$.

### Exact echo and comparison with the processed symplectic study

Take $E_c=24,\ Q=1,\ \mu=0,\ r_0=2,\ s_0=1/4,\ \phi_0=0,\ a_0=m=1$ after rescaling $z$. This satisfies the constraint and $r_{\min}^2=1/4$, giving $B<6$. Until $\tau=1/24$, $a\le e^{6\tau}\le 1/(1-6\tau)\le4/3$. Hence the displacement for $p=1$ reaches $1/60$ by then, since its speed is at least $9/20$. At the first such instant choose $h_z=1/60$, four periodic sites and $p=0,1$. The exact map is $(i,j)\mapsto(i+j\bmod 4,j)$.

Use $b_z=b_p=2$ and $\rho_{ij}=(1,1,9,4)_i/30$. Block counts in thirtieths go from $(4,26)$ to $(7,23)$. The verifier finds $d_+=1/6,\ d_-=7/15,\ U>0$, $I_z=5760$ and $I_p$ changing from zero to $4/5$. Exactly,

$$
 0.150 < \Delta S_{\rm app}
 =\frac{4\ln4+26\ln26-7\ln7-23\ln23}{30}<0.151
 \quad\text{nats}.
$$

The code stores each entropy or divergence $D$ as the rational $e^{360D}$ and bounds logs by a finite series for $2\operatorname{atanh}$ with geometric remainder. The inverse shear restores the entire law and flips the sign. A uniform law on the same background gives zero change.

In [the processed symplectic study](https://github.com/Foundation-0/physics0/pull/26), the processed FG4 drift and kick shears also preserve phase volume in exact arithmetic. The FPUT experiment at step 0.32 reports zero final histogram entropy for both FG4 and RK4, with respectively 256 and zero points back in the initial cell. Its $(q_4,p_4)$ histogram projects away other modes. In a finite equal-bin version, with observed fine variables $Y$ and hidden modes $X$, the histogram change is $\Delta G_Y-\Delta S(X\mid Y)$ if the full fine entropy is conserved, by the entropy chain rule. The omitted conditional term matters. The two-dimensional witness uses the full test ensemble and makes no inference about microscopic dissipation from a projected histogram.

### Feedback and more than one observation

Let $U_t$ denote the exact push-forward from one observation to the next and $P=\Pi$, $Q_f=I-P$. With $x_t=P\rho_t,\ y_t=Q_f\rho_t$, set $A_t=PU_tP,\ B_t=PU_tQ_f,\ C_t=Q_fU_tP,\ D_t=Q_fU_tQ_f$ in this paragraph only. Elimination of $y$ gives, already after two observations,
$$
x_2=A_1 A_0 x_0+B_1 C_0 x_0+(A_1B_0+B_1D_0)y_0 .
$$
This is an exact return of unresolved information in the projected evolution. In the echo $U_1=U_0^{-1}$ the terms obey $B_1 C_0=P-A_1A_0$ and $A_1B_0+B_1D_0=0$. On the two blocks of the worked example $A_0$ and $A_1$ on block masses both have diagonal $3/4$ and off-diagonal $1/4$. The two-step memoryless forecast from $(4,26)/30$ has first probability $49/120$, compared with the true $4/30$. The feedback corrects it by $-11/40$. This exact return concerns a passive probe. There is no stress feedback into the Einstein equations in this example.

For a general sequence of reversible maps, let $m_{+,t}$ be each forward refinement divergence for the **true** input. If the reference chain starts at the correct marginal and uses uniform-within-block transitions, the final one-norm error obeys
$$
\|\pi\rho_T-\widehat p_T\|_1
\le\sqrt{2\sum_{t<T}m_{+,t}}
\le\sqrt{2\sum_{t<T}(\mathcal A_t-U^{\rm gap}_t)} .
$$
Here $\mathcal A_t$ denotes the earlier Fisher budget $A_t$, and $U^{\rm gap}_t$ the hidden entropy below that step's refinement. To see the first inequality, make an auxiliary chain using the true conditional next-block law given the current block. It has the true one-time marginals by induction. Its path divergence from the reference chain is the sum of the one-step conditional divergences, exactly $\sum m_{+,t}$ by grouping each join cell. Project to the last block and apply the binary bound above. This is the sharper marginal argument of `peer_audit_wave2` §5 here following the connections PR §6. Full path comparisons can still contain conditional memory. The second bound follows stepwise from $G_t\le\mathcal A_t$.

Finally, in the clock gauge, on a monotone segment with $E\ge E_{\rm low}>0$,
$$
\frac{1}{2/r_{\min}^2+3E_c/2}\le N_\phi=\frac{1}{u+3s^2+E}\le\frac1{E_{\rm low}},\qquad
\tau=\int N_\phi\,d\phi\le\frac{\Delta\phi}{E_{\rm low}}.
$$
The lower bound uses $3s^2\le E_c/2+u$. Inserting the upper time in $L_\tau$ gives a direct **gauge-specified** clock, bin-width and Bohm bound. The upper estimate ceases to be useful across a node. In fact for the forever-running solution with $\mu=0$ the lapse $N_\phi$ grows unbounded along whole phases as $r\to\infty$. A universal cap on a coordinate lapse would conflict with both this example and time reparametrization.

## 5. Verification record and claim limits

### What is established

| Tag | Content | Evidence and limit |
|---|---|---|
| N0 | RN and KN, charged Vaidya matching, the odd-root argument, maximal graphs, principal tensors, entropy chain rules and the upstream wall identities | Named sources above, with local derivations. These are prior results or routine consequences. |
| N1 | Independent spherical field and curvature audit, energy thresholds, finite-time integrations, localized saturation law and exterior-preserving comparisons | Exact algebra and written estimates, plus numerical checks with fixed data. The comparisons require additional physics to serve as interiors. |
| N1 | Cubic trace obstruction, angular-shell obstruction, charged axial evolution, test-beam estimate and the signed resolution bound | Conditional results in the specified ansätze. Treat as derivations for review. No priority claim. |
| N2 | None claimed | No established advance over all comparable work, nonlinear rotating existence theorem, self-consistent fading-flux stability theorem or microscopic derivation of the clock. |

The numerical verifier uses 85 decimal working digits and 320 fractional bits for Taylor convolutions. Around each step it expands in $(t-t_0)/h$. A product uses coefficient convolution, a quotient uses triangular series division, and each next state coefficient is $h$ times the right-hand coefficient divided by the new degree. The RN run advances $1/R,1/v,\log(\delta/\delta_0),B,e^{-B},\lambda$ with $(h,\mathrm{degree})=(1,40),(1/2,48)$. It checks trapping, the reciprocal time, the jump integral and the affine derivative. The clock runs advance $1/r,a,1/a,s,K,E,\phi,\lambda$ and, only without streams, $B,a\dot B,\Omega$ per unit $J$. They use $(1/32,42),(1/64,48)$, $M=1,Q=9/10,E_c=30,t\in[0,4]$ and $\mu=0,1/100$. The latter starts with $s_0^2=(u_0-q_0-d_0)/3$ at the same initial $a,r$.

For each comparison, computed endpoints must agree within $10^{-24}(1+|x|)$, with residual checks below $10^{-23}$. The code checks both trigonometric clock relations, the constraint, reciprocal scales and curvature contractions. The listed intervals bracket sampled sign changes of $\dot r$. These are convergence tests, without rigorous floating-point enclosures, and they do not probe an infinite future. The proof of the affine end is separate. Separate upstream runs passed for the clock-wall PR `verify_clock_wall.py` and `inner_horizon.py`, and for the connections PR `check_connections.py` (36 of 36). They use NumPy and are outside the standalone parity receipt.

`ClockWallObstructions.lean` is **compiled and kernel-verified** for `leanprover/lean4:v4.37.1`. It imports only `Init`. Its 25 theorem declarations address the static gravity criterion and RN sign, neutral and charged twist thresholds, second derivative, expansion cap, charge bound, stress inequalities, permutation and refinement gaps, and edge estimates. Differential relations and prescribed partitions or permutations are hypotheses. The entropy algebra uses an abstract score and log function. Analytic logarithm inequalities, actual flow and horizon existence, tensor differentiation and the PDEs are outside its scope. `lake build --wfail` passes with zero warnings and `lake env leanchecker --fresh ClockWallObstructions` exits 0. All 25 theorems depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); there are zero custom axioms.

### Reproduction

From the artifact directory with SymPy 1.14.0 and mpmath 1.3.0 installed in the selected Python environment, run the following. `--expect` with no argument checks the marked output below, and a filename selects a report or raw receipt. The three comparison runs used Python 3.13.18. The verifier requires neither a clone nor an accelerator.

```sh
export CUDA_VISIBLE_DEVICES=""
python -I -B verify_clock_wall.py --expect
python -I -O -B verify_clock_wall.py --expect R4.txt
python -I -B -W error verify_clock_wall.py --expect R4.txt
sha256sum -c SHA256SUMS
```

### Byte-identical stdout

<!-- R4 -->
```text
PASS clock action, curvature, charge floor, affine identity, NEC/WEC/SEC/DEC, scalar constraint
log beta=1/2 M=1   r-=0.7386793540402082 r+=1.850076945992272 |kappa-|=0.8938164947232841
PASS static Riemann, RN, log curvature and stress, Ori matching
PASS saturation jets through order 3, twist threshold, compact collar
PASS charged running dipole from action, Kerr-Newman match, maximal graph to spin squared
PASS fading probe transport, affine fluence, homogeneous conservation obstruction
GG | 36 symbolic Riemann entries, 3 coordinate tensors, KN, cubic ring, clock obstruction OK
angular KS | scalar contractions, Ricci tensor, null eigenvector, Maxwell-clock trace and flux OK
PASS reversible drift: m_back-m_forward in (0.150,0.151) nats, defects 1/6 7/15
RN Ori v=240   jump=4.27035738652325e+55 R=0.6837722871095125 affine=1.618979149880192
RN log slope=0.6595850922931573 corrected=0.6761401920439542 |kappa|=0.6763586945907676
clock mu=0/100 t=4   r=5.585290498262146 affine=0.7102452278561782 phase=0.9858704200221469
first sampled -/+ rdot bracket [1.3125,1.328125]
t=4   R=0.0009637146183891327 Ric2=2.458779696243651e-6 K=0.09620765617842745 C2=0.09620304820099019
dipole/J   B=-4.397548315197735 a*Bdot=-0.09032121827515601 Omega=-3.159367242486522
clock mu=1/100 t=4   r=4.232465321727578 affine=0.7542688796792225 phase=0.9786004095931923
first sampled -/+ rdot bracket [1.359375,1.375]
t=4   R=0.002255956183591496 Ric2=0.02832273469285567 K=0.1150167210429296 C2=0.058372948103319
PASS all symbolic, rational and numerical checks
```
<!-- /R4 -->
