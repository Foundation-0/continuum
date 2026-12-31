# Bounce 4 | What locks the pole, what stalls the grid, and what crosses

**Research note for Foundation-0/continuum #102 and #106 · 2026-12-30 · CPU only**

## Main results and limits

* **The two requested spinning runs at \(E_c=100\) remain unresolved.** With a signed clock offset and intermittent changes of spatial coordinates I reached \(2-10^{-30}\) for \((Q,a)=(0.5,0.5)\), \(2-10^{-26}\) for \((0.2,0.9)\), and \(2-10^{-25}\) for pure Kerr at \(a=0.9\).
  These are pre-crossing diagnostics.

  At the endpoints even good agreement in local maxima coexists with unacceptable angular momentum errors.
  No data have been pasted across a missing interval. * **The numerical barrier moves.** An instrumented peer run at 800 points loses its constraint at \(2-10^{-9}\) for high spin.
  Charge has already drifted by more than the initial charge at \(2-10^{-7}\).

  A different grid reaches \(2-10^{-10}\).
  The measured loss of resolution and the step controller below explain why extrapolating the peer's best offset \(10^{-11}\) as a physical length scale would be unsound.

* **The registered benchmark \((0.9,0.1,30)\) reproduces T1-T7.** The worst relative difference between 800 and 1120 points is 0.0341% including the small T7 residual. The momentum denominator matters. The standard-step run fails a 5% self-normalized cut.

* **Spin matters at a common lower wall.** With \(E_c=1\), the third-peak maximum twist fraction is \(7.64\,10^{-7}\) for \((0.9,0.1)\), 0.07761 for \((0.2,0.9)\) and 0.07571 for \((0,0.9)\).
  At fixed \(Q=0.2\) it varies nonmonotonically with spin.
  Five rotating controls including high spin and pure Kerr, three at \(E_c=1\) (A1, E1, G1) and two at \(E_c=0.3\) (C03, D03), cross phase 3 and reach 3.9.

  These are exploratory computations outside the registration.
  They test extrapolations of its hypotheses.

* **The exact pole result is a direction and a curvature-dependent magnitude.** The vacuum map is an involution. The charged spherical equations admit a proof of infinitely many clock peaks with \(r_{k+1}\sim(128/27)^{1/3} E_c r_k^3\). The rotating equations contain additional spatial fluxes. I obtain no all-spin emptying theorem or proof of a fourth peak for the three registered data sets.

## Reference convention

I used the supplied Bounce-3 folder. The specific baselines are:

- [registration](https://github.com/Foundation-0/continuum/blob/184ea796ce2e6357e59b18e1955f0da2a70a4e85/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/THIRD_BOUNCE_PREREGISTRATION.md)

- [polar equations](https://github.com/Foundation-0/continuum/blob/184ea796ce2e6357e59b18e1955f0da2a70a4e85/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/interior_solver.py)

- [counting code at d5c6033c](https://github.com/Foundation-0/continuum/blob/d5c6033cc9e9f418895ff81be2364c0b10e4629d/studies/entropic-madelung-equilibrium/verify_third_bounce.py)

- its [step controller](https://github.com/Foundation-0/continuum/blob/d5c6033cc9e9f418895ff81be2364c0b10e4629d/studies/entropic-madelung-equilibrium/verify_quiet_stretch.py)

- [spin potential](https://github.com/Foundation-0/continuum/blob/d5c6033cc9e9f418895ff81be2364c0b10e4629d/studies/entropic-madelung-equilibrium/verify_quiet_stretch_spin.py). The peer experiment uses the fetched checker with its unchanged local sibling modules. All analyses and changes here are local. No GitHub writes.

## 1. Equations and the exact peak theorem

Use units \(G=c=M_{\rm BH}=1\), phase \(f\), \(x=\pi f\), \(w=\sqrt{2/(3E_c)}\), clock differential \(d\phi=dx/w\), proper time \(d\tau=N\,d\phi\) along normals. Then

\[
 E=E_c\sin^2 x,\qquad K=-\sin x\cos x/w,\qquad
 K^2=\tfrac32 E(1-E/E_c),\qquad \partial_\phi K=2E/E_c-1 .
\]

The \(k\)th clock peak is \(f=k-1/2\), the following trough \(f=k\). This definition uses the prescribed clock wall. The maximum of shear on a slice need not have a local maximum at that instant. A regular solution must actually reach each slice.

Between remaps the shift vanishes. Write the spatial metric and expansion tensor in its adapted orthonormal frame as

\[
 g=M^2d\theta^2+R^2(d\varphi+\Omega\,dz)^2+\alpha^2dz^2,\qquad
 L=\begin{pmatrix}V&0&0\\0&P&T/2\\0&T/2&S\end{pmatrix},
 \quad V+P+S=K .
\]

Here \(D=M^{-1}\partial_\theta,\ n=N^{-1}\partial_\phi,\ T=R\,n\Omega/\alpha,\ B=R\,D\Omega/\alpha\). Write \(j=D\log R,\ h=D\log\alpha,\ H=j+h,\ p=P-K/3,\ s=S-K/3\). The four orthonormal Maxwell components are denoted \(A,Y,U,F\), with squared amplitude \(\rho=A^2+Y^2+U^2+F^2\) (the peer's “light”). \(B\) denotes a metric derivative. The shear, signed Hamiltonian residual and lapse equation are

\[
 \sigma^2=(p+s)^2+p^2+s^2+T^2/2,\quad
 {\cal H}={}^{(3)}R+E-\sigma^2-2\rho,\quad
 (-D^2-HD+\sigma^2+\rho+E/2)N=1.
\]

For clarity, put \(v_P=Dj+Hj,\ v_L=DH+H^2\). The Ricci components used in the norms are
\[
 R_{PP}=-v_P+B^2/2,\ R_{SS}=-v_L-R_{PP},\
 {}^{(3)}R=-2v_L+2hj-B^2/2,\ R_{VV}={}^{(3)}R+v_L,\
 R_{PS}=-(DB+2jB)/2 .
\]
The Frobenius norm counts the last entry twice in the sum of squares. Confusing this norm with the signed scalar changes the constraint.

**Theorem 1 (every smooth axial peak).** At a regular point on the symmetry axis with \(E=E_c\), let \(\lambda_i\) be the eigenvalues of \(L/\sqrt{E_c}\). Define
\[
 \delta=({}^{(3)}R-2\rho-{\cal H})/E_c .
\] Then
\[
 \sum\lambda_i=0,\qquad \sum\lambda_i^2=1+\delta,\qquad
 \boldsymbol\lambda=\epsilon\sqrt{1+\delta}\,(1,1,-2)/\sqrt6 .
\] Here \(\epsilon=+1\) when the axial rate is negative.

Zero magnitude makes the sign immaterial. With the correct sign the Euclidean error from the vacuum direction is exactly \(|\delta|/(1+\sqrt{1+\delta})\).

**Proof.** The trace is prescribed. Isotropy of the smooth axis under planar rotations forces the transverse block of a symmetric tensor to be scalar and its cross-vector to vanish. Thus \(V=P,\ T=0,\ S=-2P\). Substitution in the Hamiltonian gives the formula. Rationalizing the square root gives the error. At a general point the trace and norm still hold, with the off-diagonal entry included.

The isotropy argument is confined to the fixed set. For example \((1,-1,0)/\sqrt2\) also has zero trace and unit norm. Smooth even diagonal fields approach their axial values quadratically in proper distance, with a coefficient depending on the slice. The first grid point is a proxy. Away from the axis the diagonal rates in T7 need not be eigenvalues. \(\square\)

The cap on \(E\) does **not** imply \(\sigma^2\le E_c\). At a peak an exact solution would require \({}^{(3)}R\le2\rho\) for that inference. The spherical theorem below gives exact violations whenever \(r>|Q|\). A numerical mutation testing the cap must use a regime where it holds, such as the flat vacuum solution. Imposing the cap by clipping would modify the equations.

### The vacuum solution and where it ceases to apply

In spatially flat, diagonal homogeneous vacuum with a nonzero clock, the constraints give \(\sigma^2=E,\ N=w^2\csc^2 x\) and \(\partial_\phi\sigma_i=-NK\sigma_i\). Use the local variable \(u=x-(k-1)\pi\) on \(0<u<\pi\). Integration gives \(\sigma_i=\sqrt{E_c}\,k_i\sin u,\ \sum k_i=0,\ \sum k_i^2=1\), and
\[
 \ell_i(u)/\ell_i(\pi/2)=(\sin u)^{-1/3}
  \tan(u/2)^{\sqrt{2/3}\,k_i}.
\]

Indeed the logarithmic derivative is \((-\cos u/3+\sqrt{2/3}\,k_i)/\sin u\). Volume is proportional to \(\csc u\), so its two limiting power vectors obey
\[
 p^-_i=1/3-\sqrt{2/3}\,k_i,\quad p^+_i=1/3+\sqrt{2/3}\,k_i=2/3-p^-_i .
\] The map preserves the Kasner circle and squares to the identity. There is no contraction toward a special angle.

The positive pole branch sends \((0,0,1)\) to \((2/3,2/3,-1/3)\). Also \(\int w\csc^2 u\,du\) diverges at the endpoints. An exact vacuum interval by itself cannot supply a finite-proper-time handoff. This solution tests inference from the clock alone, without claiming it has black-hole topology.

### What an exact rotating return map would have to control

For a material angular label set \(D_A=MR\), \(D_T=MR^2\). The full zero-shift system gives exact transport identities
\[
 \begin{aligned}
 (\log D_A)_\phi&=N(K-S),\\
 (D_A U)_\phi&=\partial_\theta(RNA),\qquad (D_A F)_\phi=\partial_\theta(RNY),\\
 (D_T T)_\phi&=\partial_\theta(NR^2 B)-4ND_T(UY-AF),\\
 B_\phi&=N[-(K-2P)B+DT+(D\log N+h-j)T].
 \end{aligned}
\]

These follow by multiplying the frame equations by the indicated factors and using \(M_\phi=NMV,\ R_\phi=NRP\). Thus the exact area ratio between two reached peaks is the earlier area-weighted average of \(\exp\int N(K-S)d\phi\). Each weighted field at the next peak equals its old value plus the time integral of its right-hand side.

Ricci follows by differentiating the transported metric and applying the displayed curvature formulas. In particular the same integrated area does not determine \(j,h,B\) or the maxima of curvature and twist.

Let \(\Phi(\theta)=\int_0^\theta D_A U\,d\vartheta\). Then \(\Phi_\phi=RNA\). The charge and spin are
\[
 Q=\int_0^{\pi/2} D_A F\,d\theta,\qquad
 J=\int_0^{\pi/2}(\Phi D_A F-D_T T/4)\,d\theta .
\] The time derivative of the spin density is exactly \(\partial_\theta(\Phi RNY-NR^2B/4)\). The boundary fluxes vanish by parity and regularity.

Large cancellations make this a useful independent stress test. The local fields and their gradients survive in the return map even when both integrals are fixed.

One conditional estimate illustrates a danger in extrapolating T4. Let \(d=k-f\downarrow0\) on the outgoing vacuum pole branch, in a patch with the same exponents. Suppose \(M,R\propto d^{-2/3}\), \(\alpha\propto d^{1/3}\), \(N\sim w^2/(\pi d)^2\), and retain the freely transported spatial twist at first order. Its homogeneous weight gives \(B\propto d^{-1/3}\).

A proper derivative costs \(d^{2/3}\) if coordinate gradients remain of order one in the scaled fields. If the net forcing \(DB+(D\log N+2j)B-4(UY-AF)\sim F_0d^{1/3}\) is nonzero and \(D_T\sim C_T d^{-2}\), the integrated identity yields
\[
 T\sim \frac{3wF_0}{8\pi}d^{-2/3}.
\] Indeed \(d(D_TT)/dd\sim-(w/\pi) C_T F_0d^{-11/3}\). The homogeneous solution instead scales as \(d^2\).

Against a vacuum background of order \(d^2\) in energy the forced share initially scales as \(d^{-10/3}\). This estimate breaks down before the share exceeds one. The coefficient can vanish, and exactly on the axis \(T=0\). There is no general twist suppression exponent from the homogeneous law.


## 2. Charged spherical theorem and the return coefficient

**Theorem 2.** In the homogeneous charged spherical sector of these clock equations, take \(0<|Q|<1,\ E_c>0,\ a=0\) and the mass-one maximal RN initial slice. There is a smooth solution at every finite positive clock phase. Its axial scale remains positive at finite phase. There are infinitely many peaks, with infinite accumulated normal proper time.

After a single shear reversal the areal radius increases without bound. For sufficiently late peaks let \(r_k\) denote their radii and \(r_{k+1/2}\) the intervening trough radius. Then
\[
 r_{k+1/2}\sim E_c r_k^3,\qquad
 r_{k+1}\sim c_* E_c r_k^3,\qquad c_*=(128/27)^{1/3}.
\] The asymptotic equivalents are for fixed \(Q,E_c\). There is no assertion of uniformity as \(Q\to0\).

**Reduction.** In this section only write \(R=r/w\) for the dimensionless areal radius, \(q=|Q|/w,\ e=R^{-2},\ b=q^2R^{-4}\), and \(s=\sin x,\ c=\cos x\). Use a signed variable \(v=-3w\sigma_z/2\), where \(\sigma_z=S-K/3\). Here \(M=r,\ R_{\rm circle}=r\sin\theta\), \(\alpha\) is independent of angle, \(T=B=0,\ \rho=Q^2/r^4,\ {}^{(3)}R=2/r^2,\ \sigma^2=3\sigma_z^2/2\).

Maxwell transport preserves \(r^2 F=Q\). The axial shear equation reduces on the constraint to
\[
 \partial_\phi \sigma_z=N[-K\sigma_z+\tfrac23(1/r^2-2\rho)] .
\] For instance in the frame code its uncombined right side is \(-NKS-N\rho+1/3-NE\sin^2 x/2\). Substitute \(S=K/3+\sigma_z\) and the lapse and Hamiltonian. Since \(n\log r=K/3-\sigma_z/2\), with primes now \(d/dx\),

\[
 \mathcal D=w^2/N=(2v^2+s^2)/3+b,\qquad
 (\log R)'=(v-sc)/(3\mathcal D),\quad
 v'=(scv-e+2b)/\mathcal D,\quad
 v^2=s^2+3(e-b).
\] The initial radius is \((3+\sqrt{9-8Q^2})/4\), the outer stationary point of \(r\sqrt{2r-r^2-Q^2}\). Take \(v(0)=-\sqrt{3(e-b)}\). Direct differentiation gives \(\mathcal D (v^2-s^2-3e+3b)'=(2sc/3)(v^2-s^2-3e+3b)\), so the constraint propagates.

Retaining the sign through \(v=0\) is essential.

**Continuation and reversal.** The constraint bounds \(e\) above since \(3q^2e^2\le1+3e\). Hence \(R\) stays away from zero and \(v,\mathcal D\) are bounded. On any compact radial range \(\mathcal D\ge b>0\). A zero of \(v\) requires \(R\le q\) and \(v'=(2b-e)/\mathcal D>0\). For \(R>q\) one has \(|v|>|s|\), so the sign of the logarithmic radial derivative is that of \(v\).

Only \(R\to\infty\) on the positive branch at a finite trough could obstruct continuation. Off troughs the denominator is bounded below by \(s^2/3\). Just before \(x=m\pi\) put \(u=x-m\pi<0,\ z=R\sin u,\ \beta=q^2/R^2\). On the constraint,
\[
 \mathcal D=(z^2+2-\beta)/R^2,\quad
 (\log R)'=R\,G,\quad
 G=\frac{\sqrt{z^2+3(1-\beta)}-z\cos u}{3(z^2+2-\beta)} .
\]

For \(\beta\le1/2\), \(G\) is bounded and
\[
 |\sin u|RG\le\frac{|z|(\sqrt{z^2+3}+|z|)}{3(z^2+3/2)}\le 2/3 .
\] Use \(|z|\sqrt{z^2+3}\le z^2+3/2\). Consequently \((\log R)'\le p_0/|u|\) for some \(p_0<1\) close enough to the trough. Integrating gives \(R=O(|u|^{-p_0})\). This is integrable, so bounded \(G\) in the same equation gives a finite \(\log R\), a contradiction.

The remaining metric component follows by integrating \((\log\alpha)'=NS/w\), locally bounded. Ordinary differential equation continuation now applies.

If \(v\) remained strictly negative, every trough would have \(R>q\). At \(R=q\) away from troughs the negative branch has \(v=-|s|\) and strictly negative radial derivative. It cannot return from below \(q\) to a trough with \(R>q\).

Thus it would stay above \(q\) and decrease, losing a fixed positive amount of \(\log R\) each first quarter-period since \(-v+sc\ge |s|\) there and \(\mathcal D\) is bounded above. This is impossible.

After reversal, at the next strictly later trough \(R>q\), hence subsequently \(R\) increases, gaining at least a fixed amount of \(\log R\) per cycle by the same argument on the second half of each period. It is unbounded. Proper time diverges since \(d\tau=w\,dx/\mathcal D\). This proves existence of the chain in this sector.

**Exact matching identity.** Take \(u\in[-\pi/2,\pi/2]\), \(X=R(-\pi/2)\), \(Y=R(\pi/2)\) on a late cycle. Set
\[
 H_0=\sqrt{z^2+3},\quad G_0=\frac{H_0-z}{3(z^2+2)},\quad
 L(z)=-\log\left(3+(H_0-z)^2/3\right).
\] One has \(z'=R(\cos u+zG)\) and
\[
 L'=\frac{H_0-z}{H_0(2H_0+z)}=\frac{G_0}{1+zG_0},\qquad
 \frac{d}{du}(\log R-L(z))=R(1-zL')(G-\cos u\,G_0).
\] The last equality is exact.

For \(t=z/H_0\), \(1-zL'=(2+t^2)/(2+t)\) lies between zero and three and tends to 3 on the far left and 1 on the far right. Uniformly for \(\beta\le1/2\), rationalizing the numerator and subtracting denominators gives
\[
 G-\cos u\,G_0=\frac{(1-\cos u)H_0}{3(z^2+2)}
            + O\!\left(\frac{\beta}{(1+|z|)^3}\right).
\]

Indeed the radical changes by \(O(\beta/(1+|z|))\) and the inverse denominator changes by \(O(\beta/(1+|z|)^4)\). After multiplication the error is \(O(q^2/X)\) because \(R\ge X\). The leading integrand is bounded by a constant times \((1-\cos u)/|\sin u|\), integrable through zero. At each fixed \(u\ne0\) it tends to that function on the left and one third of it on the right.

Dominated convergence gives integrals \(\log 2\) and \((\log 2)/3\), respectively.

Use \(L(-X)=-\log(4X^2/3)+o(1),\ L(0)=-\log4,\ L(Y)=-\log3+o(1)\). The left interval gives \(R(0)\sim 2X^3/3\). The whole interval gives \(Y\sim(4/9)2^{4/3}X^3\). Restoring \(w^{-2}=3E_c/2\) proves the stated coefficients. The natural central scale \(|z|=O(1)\) corresponds locally to a phase scale \(w/(\pi r_{k+1/2})\) by \(dz/du=R(0)\) at zero.

This is a physical transition scale for the spherical solution. \(\square\)

**Consequences.** Set \(\mathcal A_k=4\pi r_k^2,\ I_k=\sqrt2/(E_c r_k^2),\ L_k=Q^2/(E_c r_k^4)\). These last two are \(\|\mathrm{Ric}_3\|/E_c\) and light divided by \(E_c\). Then
\[
 \frac{\mathcal A_{k+1}}{\mathcal A_k}\sim c_*^2 E_c^2 r_k^4,\qquad
 I_{k+1}\sim\frac{I_k^3}{2c_*^2},\qquad
 L_{k+1}\sim\frac{L_k^3}{c_*^4 E_c^2 Q^4},\qquad T\equiv0 .
\]

The twist is identically zero, so its ratio has no exponent. With \(y_k=\log(\sqrt{c_* E_c}\,r_k)\), \(y_{k+1}=3y_k+o(1)\). The telescoping series for \(3^{-k}y_k\) has a positive finite limit since the errors are eventually bounded by one and \(y_k\to\infty\). Radii therefore grow doubly exponentially in the peak number.

The pole magnitude approaches unity from above in shear-squared units, since \(\delta=2(r_k^{-2}-Q^2r_k^{-4})/E_c>0\). This also gives an exact counterexample to an unconditional unit norm at finite peaks.

**Spherical numerical check.** These are additional \(a=0\) solutions. The entries are radii. RK4 evolves the signed system to the first trough at 16384 and 32768 steps, then eliminates \(v\) by the positive constraint. Each side uses \(u=\pm(\pi/2)e^{-t}\) with a finite tail cutoff detailed in `rn`. The verifier compares both resolutions, including normalized Ricci and light.

This is a floating-point check of the asymptotics, without interval error bounds.

| \(Q\) | \(E_c\) | peak 2 | trough 2 | peak 3 | trough 3 | peak 4 |
|---:|---:|---:|---:|---:|---:|---:|
| .9 | 30 | 19.964907 | 238762.33 | 401095.58 | 1.935820e18 | 3.251973e18 |
| .5 | 100 | 2.441286 | 1457.854 | 2449.041 | 1.468886e12 | 2.467575e12 |
| .2 | 100 | .2573044 | 2.019554 | 3.387862 | 3892.438 | 6538.886 |


## 3. Stiffness and its diagnosis in the peer code

Phase 2 has \(E=K=0\). There is no prescribed Kerr inner-horizon pole in these equations. They evolve the modified interior from Kerr-Newman initial data. The peer already stores a **signed offset** \(P_c=\pi(f-2)/w\). Loss of the bits of \(2-d\) is therefore an incorrect explanation of the observed stop.

### Step law

Let \(d=2-f>0\). At a smooth maximum of the lapse, the elliptic equation gives \(N_{\max}\le 2/E\sim 3/P_c^2\) in the sense of an upper bound. In a uniform vacuum region with negligible spatial derivatives the explicit solution gives \(N\sim 1/P_c^2\). The upper bound need not be saturated, and at the trough a positive potential somewhere on a regular compact slice can keep the lapse finite.

Integrating the homogeneous elliptic equation against its solution with measure \(MR\alpha\,d\theta\) gives the sum of a squared derivative and a nonnegative potential term. There is a constant zero mode only if the entire potential vanishes.

For the peer code let \(h_g=\pi/(2n_g)\), \(J_1=\sin\xi\), \(\Delta=\alpha^2 R^2\), \(\ell=\mu J_1/\sqrt\Delta\) (proper length per grid angle), and \(b_g\) the total shift in its cosine coordinate. The actual first stage computes
\[
 D_n=w+2\max_i N_i\big(\sqrt{\sigma_i^2+\rho_i}+|K|+\sqrt E\big)
     +h_g^{-1}\max_i\left(N_i/\ell_i+|b_{g,i}|/J_{1,i}\right).
\]

With CFL number \(\gamma\), its relative step is \(\eta=\min(\gamma/(|P_c|D_n),1-d_{\rm goal}/d)\). Before crossing, in exact arithmetic,
\[
 d_{m+1}=d_m(1-\eta_m),\qquad d_m=d_0\prod_{j<m}(1-\eta_j).
\] The controller also limits total steps to fewer than \(300 n_g/\gamma\) and checks the Hamiltonian ratio against 0.5 at requested stops.

The spatial drift for the next step is proportional to \(D_n/\gamma\) times a bounded displacement. Moving the grid, filtering and regularizing the axis are per-step operations. A smaller time step changes their accumulated effect.

**Conditional stiffness exponent.** If at the controlling site \(N P_c^2\to\nu>0,\ \ell\sim \ell_0 d^p\), then the scaled propagation term in \(|P_c|D_n\) is asymptotic to \(\nu w\,d^{p-1}/(\pi h_g\ell_0)\). If this dominates all other terms and \(p<1\), unconstrained steps satisfy
\[
 \eta\sim C d^{1-p},\quad C=\gamma\pi h_g\ell_0/(\nu w),\quad
 d_m\sim[(1-p)C m]^{-1/(1-p)}.
\]

Indeed successive increments of \(d^{-(1-p)}\) tend to \((1-p)C\) by the first-order expansion of \((1-\eta)^{-(1-p)}\). If instead \(|P_c|D_n\to D_*>\gamma\), then \(d_m^{1/m}\to1-\gamma/D_*\) by taking logarithms. The homogeneous temporal part alone tends to \(2(1+2\sqrt{2/3})\) in scaled units. A double lapse pole alone therefore permits geometric progress.

In the first regime the cost per logarithmic decade grows as \(d^{p-1}\). A changing maximizing cell, shift or lapse profile invalidates a single fitted power.

This proves why no exact stall distance depending only on \((Q,a,E_c)\) exists for the stated problem. Even for a fixed profile changing \(n_g,\gamma\), the permitted number of steps or target sequence changes the product. A code using an absolute phase additionally has a rounding floor when its increment rounds away. This is separate from the signed-coordinate problem.

No proof of a specific limiting \(p\) for the rotating PDE is inferred from finite samples.

### Instrumented reproduction

The optional `probe` logs the peer's `Third.measure` without modifying its evolution. Here \(\gamma=0.9\), \(H_E=\max|{\cal H}|/\max(|{}^{(3)}R|+E+\sigma^2+2\rho)\), \(\Delta Q\) is absolute flux error. The cell column is the polar \(\ell h_g\). The ratio column divides it by the global scale \(1/\sqrt{\max(\sigma^2+\rho)}\), a resolution indicator, not a wavelength measurement.

The final column reconstructs the nominal fractional step from the current fields and last stage's stored shift. This omits target clipping and is a diagnostic approximation to the next first stage.

| case, points | \(d\) | steps | \(H_E\) | \(\Delta Q\) | cell | ratio | nominal \(\eta\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| C 800 | 1e-6 | 6081 | .02206 | .000108 | 1147 | .134 | .03555 |
| C 800 | 1e-7 | 6151 | .00555 | .21912 | 2537 | .280 | .03307 |
| C 800 | 1e-8 | 6222 | .06418 | 5.0933 | 3195 | .314 | .02882 |
| C 800 | 1e-9 | 6347 | 1.0000 | 3.8763 | 218 | .0193 | .00433 |
| C 1120 | 1e-8 | 8582 | .00711 | .81148 | 2297 | .229 | .02483 |
| C 1120 | 1e-10 | 8805 | .13157 | .87027 | 693 | .0512 | .01136 |
| B 800 | 1e-8 | 11116 | .00681 | 3.99e-6 | 3.292 | .0285 | .000679 |
| B 800 | 1e-9 | 15827 | .01077 | 9.12e-6 | 3.517 | .0303 | .000371 |
| B 800 | 1e-10 | 23159 | .01642 | 1.89e-5 | 3.829 | .0328 | .000289 |

For C at 800 points, the maximum shear is three cells from the pole at \(10^{-7}\) and \(10^{-8}\). The largest Hamiltonian error moves onto the first polar cell. The maximum neighbor change in \(\log\ell\) reaches .247, and the charge error already exceeds the entire input charge before the small final step. The actual status at \(10^{-9}\) is `FAILED: the constraint is lost`.

At 1120 points the error at \(10^{-7}\) drops to .00714 in charge, then grows again. For B the spatial part at \(10^{-10}\) is \(7.83\,10^{11}\) against \(2.68\,10^{10}\) temporal. It took 7332 steps for the preceding decade. The two cases exhibit different mixtures of constraint loss and propagation cost. The B800 and C1120 profiles are deliberately truncated at \(10^{-10}\).

I did not reproduce a terminal event exactly at \(10^{-11}\), or isolate a single stencil as the cause of every failure.

## 4. Numerical method and independent checks

The standalone driver builds its own initial data. Let \(c=\cos\theta,\ q_\theta=1-c^2,\ \Sigma=r^2+a^2c^2,\ \Delta_+=2r-r^2-a^2-Q^2\). Stationarize
\[
 \int_{-1}^1 \sqrt{\Sigma(\Delta_+-q_\theta r_c^2)}\,dc
\] in 16 even Legendre modes with 96-point Gauss integration, a complex-step Jacobian and Newton iteration.

Differentiate the Kerr-Newman potentials in the tangential and inward normal directions. No fields at later times are supplied by another solver.

The CPU kernel evolves \(\log M,\log(R/\sin\theta),\log\alpha,p,s,T,B,A,Y,U,F\). It uses reflection parities, centered twelfth-order first differences, an eighth-order band solve for the lapse, RK4, a sixteenth-difference filter and small corrections for cone regularity, transverse equality and \(B=0\) at the axis. The lapse is solved at each stage.

The step bound in clock units, in addition to the next stop, is
\[
 \Delta\phi\le\min\left[
 \frac{1.03}{\max N/(Mh_g)+2\max(N\sqrt{\sigma^2+\rho+3E/2+B^2})+w},
 \frac{.012}{w+\sqrt{\max N}}\right].
\] The latter integrates on an approximately logarithmic time scale where the lapse grows quadratically in inverse offset, and remains regular for finite lapse.

The stored offset is relative to 2, then reset to \(-0.1\) relative to 3 at 2.9. All evaluations of the periodic clock use that offset directly.

The grid stays fixed between remaps. A monitor built from proper distance, metric and lapse gradients, radius bending and normalized field gradients is smoothed and relaxed before equidistribution. After six initial remaps a new remap is considered when the accumulated \(\sum\Delta\phi(w+\sqrt{\max N})\) exceeds .13.

A 17-node interpolant transports scalars, \(\log M\) gains the log Jacobian and the sine factor in \(R\) is transformed explicitly. Grid motion stops at 2.001, resumes for the approach to 3 from 2.9, and stops again at 3.0001. This avoids tying the number of remaps directly to the number of Courant steps. It does not remove the spatial Courant bound.

The calculations are in floating point, including the elliptic solves. Stencil orders are local consistency orders. There is no proof of global convergence, positivity of the discrete inverse or a uniform bound on interpolation errors. The executable aborts on invalid first-stage lapse, zero progress or a step budget. Output records reject nonfinite values.

Time controls halve both step coefficients, with a consequent change in filtering frequency.


### Both momentum denominators

Let the signed terms in the meridional momentum constraint be
\[
 t=(-D(p+s),\ (V-P)j,\ (V-S)h,\ -TB/2,\ -2AU,\ -2YF).
\] Define \(m=|\sum t_i|,\ O=\sum|t_i|,\ Z=|{}^{(3)}R|+E+\sigma^2+2\rho\). The outputs `H,M,self` are \(\max|{\cal H}|/\max Z,\ \max m/\max Z,\ \max m/\max O\). The `point` suffix denotes the maximum of the corresponding local ratios. All are dimensionless.

Pointwise division can be undefined at symmetry zeros. The grid is cell centered. A zero global own-term denominator is recorded as zero in the kernel.

The identity \(0\le m/O\le1\) for \(O>0\) is the triangle inequality. If all exact terms vanish and the computed terms are \(\varepsilon+t,-t\) with positive \(\varepsilon,t\), the self ratio is \(\varepsilon/(\varepsilon+2t)\), approaching one for \(t=o(\varepsilon)\) even when \(m/Z\to0\). At exact zero it is \(0/0\). Vanishing matter flux alone does not force the geometric terms to vanish.

Cancellation of finite terms can give a small self ratio. A single symmetry zero has no such implication for a ratio of global maxima. These distinctions explain why one cannot waive or infer a self-normalized pass from the energy-normalized result.

## 5. What was measured before phase 2

A is \((.9,.1,30)\), B is \((.5,.5,100)\), C is \((.2,.9,100)\), D is \((0,.9,100)\). The table gives the **last requested negative offset**, not a detected singularity. The five observables here are slice maxima of shear squared, Ricci norm, light and twist fraction, and area divided by \(4\pi\). The first three are in mass units. Gap is the largest relative difference of those five at this stop.

| case | grids | \(d=2-f\) | steps, fine | \(\sigma^2\) | Ricci | light | twist | area / \(4\pi\) | gap % |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B | 1120,1600 | 1e-30 | 580420 | 5.355e-5 | 1.361e-4 | 3.250e-5 | .94672 | 9.213e32 | .227 |
| C | 1600,2240 | 1e-26 | 469212 | 1.372e-7 | 2.287e-7 | 2.662e-10 | .99903 | 8.206e29 | .538 |
| D | 1120,1600 | 1e-25 | 286023 | 2.270e-7 | 3.771e-7 | 0 | 1.00000 | 7.827e28 | .9755 |

| case | \(H_E\) | \(M_E\) | \(M_{\rm self}\) | point H | point M | point self | Q | J | absolute spin contributions |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B | 3.47e-6 | 2.05e-7 | .00899 | .000457 | .000227 | .125 | .49778 | .27693 | 9.94e4 |
| C | .000189 | 1.07e-5 | .33335 | .0361 | .00219 | .9995 | .17027 | −1.65095 | 1.63e7 |
| D | 6.08e-5 | 3.56e-6 | .09605 | .0271 | .00177 | .9990 | 0 | −1.12937 | 1.69e7 |

At C, \(d=10^{-11}\), the five-observable gap is .0547% yet \(J=3.0144\) against .9 from absolute contributions totaling \(3.51\,10^8\). This sensitivity is precisely why the peer's potential formulation is valuable. Even locally, the worst point H at C reaches .121 at \(10^{-22}\) and D reaches .175 at \(10^{-19}\). Small endpoint differences are insufficient to certify the evolution.

A second warning comes from \(W=R\alpha\). The recorded `C` is a midpoint version of \(\max(W+|\int_\theta^{\pi/2}MW(P+S)d\vartheta|)\), a diagnostic motivated by the wall-off wave equation. At the last stops \(W_{\rm eq}/C\) is .0248, .0425 and .0405, respectively, versus .840 at the actual phase-2 slice of A. At \(d=10^{-20}\) it is below .04 for all three.

These are indicators of different profiles, with no theorem prescribing a crossing threshold. The scaled propagation costs \(|P_c|\max N/(Mh_g)\) at the last stops are about 30109, 36257 and 20581. Even a short interval in absolute phase can still contain many resolved steps. Treating the remaining interval as a frozen state would have no error control.

### Conservation experiment

At negative-offset stops and before phase 2 after remaps, `--conserve` optionally restores the initial quadrature values of Q then J. For a relative correction \(\eta_i\) to \(F_i\), set \(g_F=MRF/\sin\theta\). Minimize \(\int\eta^2\sin\theta\,d\theta\) subject to \(\int \eta\,g_F\sin\theta\,d\theta=\Delta Q\). Cauchy-Schwarz gives \(\eta=\Delta Q\,g_F/\int g_F^2\sin\theta\,d\theta\).

Skip Q in vacuum. Recompute J and apply the same formula to \(T\) with \(g_T=-MR^2T/(4\sin\theta)\). Use the same quadrature throughout. The largest corrections below are individual relative corrections over the run. The comparison columns are the maximum over the five preceding observables at the indicated stop.

| case | \(d\) | repairs | max \(\lvert\eta_F\rvert\) | max \(\lvert\eta_T\rvert\) | projected grid gap % | fine vs unprojected % | point H, fine |
|---|---:|---:|---:|---:|---:|---:|---:|
| B | 1e-20 | 611 | 1.60e-6 | 3.19e-7 | .1506 | .00267 | .000184 |
| C | 1e-17 | 612 | 4.18e-8 | 6.30e-8 | .0521 | .000469 | .00794 |
| D | 1e-17 | 615 | 0 | 5.12e-9 | .2177 | .000259 | .13646 |

The projected endpoints recover \(Q,J\) to absolute error below \(10^{-6}\) by construction. This is a sensitivity check. It does not demonstrate correct local flux transport. In particular the D pointwise constraint still fails badly. A conservative discretization of the two exact divergence laws is the most direct remaining numerical issue.

## 6. Third-bounce comparison

T1 is the sampled maximum \(\sigma^2/E_c\) over 2.4-2.6. T2 is the first-cell diagonal rate vector at 2.5 divided by \(\sqrt{E_c}\), in meridional, azimuthal, axial order. T3 is its three normal length factors over 2.4-2.6, from independently accumulated logarithms. T4 is \(\max T^2/[2(\sigma^2+2\rho)]\) at 2.5, taking the maximum of the ratio.

T5 comprises three separate maxima over 2-2.9 divided by \(E_c\). T6 is the minimum full cross-section \(4\pi\int MR\,d\theta\) over 2-2.9 and the value at 1.9. T7 uses
\[
 \max_i \left|\Delta\log\ell_i-\sqrt{2/3}\log\!\left[\tan(.3\pi)/\tan(.2\pi)\right] k_i\right|
\] at each grid point, with its own 2.5 diagonal \(k_i\).

Report the worst discrepancy and the fraction of the 2.5 area with discrepancy at most .02. The 2.4-2.6 window samples every step, other third-bounce extrema sample every third step plus the stops. These are discrete measurements.

### Registered cases and the added Kerr test

| test | A (.9,.1,30) | B (.5,.5,100) | C (.2,.9,100) | D (0,.9,100) |
|---|---|---|---|---|
| T1 | 1.000000254 | open | open | open |
| T2 | .40824834, .40824834, −.81649668 | open | open | open |
| T3 | 1.2373502, 1.2373502, .6531527 | open | open | open |
| T4 | 1.219662e-8 | open | open | open |
| T5 | 1.000000254, 4.050012e-7, 1.467489e-7 | open | open | open |
| T6 | 2.1905203e12, 44743.719 | open | open | open |
| T7 | 8.87843e-8, 100% | open | open | open |

A gives the same pass pattern as the peer run using its energy convention. The tiny T7 maximum is smaller than the peer's reported order \(8\,10^{-6}\). The different time, spatial and transport discretizations do not reproduce that small error itself. Both give complete area coverage. At 2.5, A has \(Q=.899967,\ J=.098652\) with absolute spin contributions of about 789130.

The baseline spin discrepancy is 1.35%. The time refinements below reduce it.

### Exploratory extension

Case names encode the wall in this table only. The first two entries in T2 and T3 coincide to the displayed accuracy in most rows. Both components are retained in the JSON.

| case | \(Q,a,E_c\) | T1 | T2 | T3 | T4 | T1-T7 decisions |
|---|---|---:|---|---|---:|---|
| A1 | .9,.1,1 | 1.00610 | .40915, .40915, −.81831 | 1.23715, 1.23715, .65340 | 7.639e-7 | PPPPPPP |
| E1 | .2,.1,1 | 10.04166 | .44625, .44625, −.89249 | 1.05392, 1.05392, .90002 | .520766 | FFFFFFF |
| G1 | .2,.5,1 | 1.28598 | .39834, .39834, −.79668 | 1.23944, 1.23944, .65062 | .009753 | FFPPFPF |
| L1 | .2,.7,1 | .99256 | .40609, .40610, −.81219 | 1.23760, 1.23760, .65284 | .092303 | PPPFPPF |
| C1 | .2,.9,1 | 1.00442 | .40915, .40915, −.81830 | 1.23696, 1.23696, .65359 | .077613 | PPPFPPF |
| D1 | 0,.9,1 | 1.00247 | .40808, .40809, −.81617 | 1.23738, 1.23739, .65311 | .075711 | PPPFPPF |
| B3 | .5,.5,3 | 1.01401 | .41109, .41110, −.82220 | 1.23620, 1.23620, .65445 | .079530 | FPPFFPP |
| C03 | .2,.9,.3 | 1.21340 | .36370, .36370, −.72740 | 1.24679, 1.24679, .64222 | .043684 | FFFFFPF |
| D03 | 0,.9,.3 | 1.55274 | .35458, .35458, −.70915 | 1.24945, 1.24945, .63931 | .062458 | FFFFFPF |

| case | T5 shear, Ricci, light | T6 min, earlier | T7 max, area fraction |
|---|---|---|---|
| A1 | 1.00610, .018415, .003497 | 969.147, 224.115 | .002615, 1 |
| E1 | 10.27185, 21.82810, 4.24160 | 2.60953, 2.71500 | .430047, 0 |
| G1 | 1.28598, .496099, .043373 | 415.373, 135.264 | .047153, .30185 |
| L1 | .99256, .055847, .237499 | 13918.97, 538.282 | .052240, .55892 |
| C1 | 1.00442, .017335, .150914 | 71166586, 2142.75 | .036610, .75758 |
| D1 | 1.00247, .862904, 0 | 36658305, 1893.99 | .113271, .85313 |
| B3 | 1.01401, .022641, .009346 | 3629177, 807.109 | .004964, 1 |
| C03 | 1.21340, 1.02685, .233659 | 969.079, 335.377 | .067028, .17522 |
| D03 | 1.55274, 1.58551, 0 | 779.008, 297.013 | .080073, .15083 |

The decisions use the registered bands (T1 within .01, T2 absolute .01 each, T3 relative 1%, T4 below .01, T5 below 1.01 each, T6 increasing, T7 coverage at least .95). The verifier uses the exact vacuum target for T3. Rounding that target as in the registration does not change a decision. The fixed-\(Q=.2,E_c=1\) sweep shows a large, nonmonotone spin dependence.

C1 and D1 are close in pole rates and twist but differ by a factor of about 50 in maximum Ricci. Pole agreement does not establish bulk equivalence. E1 even fails T6. Each of these observations concerns a different wall strength from the registered runs.


### Convergence and constraints

Differences in this table are **percent**, \(\max |x_{\rm coarse}-x_{\rm fine}|/|x_{\rm fine}|\times100\) component by component within each T. Exact zero on both grids scores zero. There is no floor for small values. T7 includes both error and fraction. “Half” compares halved CFL and cap with standard settings on the same grid, 800 points except 1120 for C03 and D03.

The extra A grids were 400 and 560, B3 had 560, and G1, C03 and D03 also had 800. All raw samples and reported windows are in the JSON.

| case | finest pair | T1 | T2 | T3 | T4 | T5 | T6 | T7 | half, worst |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 800/1120 | 9.01e-10 | 3.10e-8 | 6.72e-9 | .03404 | .02993 | .0000167 | .000339 | .03357 |
| A1 | 800/1120 | 3.35e-7 | 8.59e-7 | 2.13e-7 | .000682 | .001226 | 9.42e-9 | .00000619 | .000240 |
| E1 | 800/1120 | .000214 | .0000279 | 8.98e-7 | .0000541 | .000805 | .0000691 | .0000122 | .000875 |
| G1 | 1120/1600 | .000495 | 5.59e-7 | 1.92e-7 | .0000926 | .002307 | 2.91e-8 | .1499 | .00526 |
| L1 | 800/1120 | .0000176 | .0000353 | .00000763 | .00327 | .000185 | .0000348 | .04763 | .05413 |
| C1 | 800/1120 | .000294 | .000292 | .0000493 | .00892 | .00323 | .0000322 | .00487 | .07946 |
| D1 | 800/1120 | .000168 | .001235 | .000256 | .05811 | .01716 | .000311 | .1096 | .2255 |
| B3 | 800/1120 | .00227 | .00200 | .000313 | .02601 | .1516 | .001876 | .1540 | .01170 |
| C03 | 1120/1600 | .000568 | .00000611 | .00000108 | .0000980 | .01600 | 2.13e-8 | .05812 | .06639 |
| D03 | 1120/1600 | .000872 | .00000712 | .00000116 | .0000822 | .00498 | 2.14e-8 | .3117 | .1639 |

The next table gives **fractions**, maxima over 2.4-2.6 on the fine grid. All four energy-scaled measures on both primary grids are below .001.

| case | \(H_E\) | \(M_E\) | \(M_{\rm self}\) | point H | point M | point self |
|---|---:|---:|---:|---:|---:|---:|
| A | 6.06e-11 | 4.37e-11 | .25144 | 6.06e-11 | 4.37e-11 | 1 |
| A1 | 7.75e-7 | 1.08e-7 | 4.75e-5 | 7.82e-7 | 1.09e-7 | .01987 |
| E1 | 6.33e-6 | 7.24e-7 | 3.96e-6 | 2.89e-5 | 3.29e-6 | .00521 |
| G1 | 6.07e-6 | 9.85e-7 | 1.77e-5 | 8.35e-6 | 1.36e-6 | .17866 |
| L1 | 5.53e-8 | 1.16e-8 | 1.68e-7 | 5.59e-8 | 1.18e-8 | .000253 |
| C1 | 5.72e-9 | 1.24e-10 | 4.51e-7 | 5.72e-9 | 1.24e-10 | 5.54e-6 |
| D1 | 5.18e-9 | 1.18e-10 | 1.32e-7 | 5.20e-9 | 1.18e-10 | 1.48e-6 |
| B3 | 8.74e-9 | 1.63e-10 | 3.78e-7 | 8.74e-9 | 1.63e-10 | 3.60e-6 |
| C03 | 1.82e-5 | 2.33e-6 | 1.61e-5 | 2.62e-5 | 3.37e-6 | .04446 |
| D03 | 2.41e-5 | 3.67e-6 | 2.27e-5 | 3.51e-5 | 5.34e-6 | .06481 |

Outside the counting window, D1 has pointwise H up to .0659 over 2-2.9. On some controls the constraint errors grow with refinement in spite of close physical observables. The tables are inter-grid differences, not rigorous continuum error bars.

**A sensitivity to stepping.** On halving both step coefficients, 1120/1600 points agree to .0162% on every T component. \(J(2.5)=.0999187,.0999489\). The window self ratios are .14249 and .03951, pointwise .88281 and .78765. At 800 points with half steps the global self ratio is .02613.

With quarter steps 560/800 points agree to .0647%, \(J(2.5)=.0997986,.0999904\) and global self ratios are .19773 and .09140. The smaller energy-scaled numerators do not imply monotone improvement in ratios of small numbers. I would count A on the peer's chosen normalization and leave it unconfirmed under a requirement that both finest grids pass 5% self normalization.

## 7. Fourth bounce, predictions F1-F6 and tests

At phase 3.5 define F1 as \(\max\sigma^2/E_c\), F2 as the first-cell rate vector divided by \(\sqrt{E_c}\), F3 as \(\mathcal A(3.5)/\mathcal A(2.5)\), F4 as maximum twist fraction, F5 as \(\max\|\mathrm{Ric}_3\|/E_c\), F6 as \(\max\rho/E_c\). F1, F5 and F6 are on the peak slice. In particular comparisons with a third peak use the corresponding slice at 2.5, not the entire T5 window.

**Computed targets for independent replication.** Each row reached 3.9. Use ±1% relative on each nonzero prediction and zero Maxwell fields in the vacuum case. These are post-computation targets for another implementation. The last column is the worst inter-grid percentage across every F component.

| case | F1 | F2 | F3 | F4 | F5 | F6 | gap % |
|---|---:|---|---:|---:|---:|---:|---:|
| A1 | 1.00003 | .408255, .408255, −.816510 | 131978 | 1.73931e-7 | 3.27452e-5 | .000162990 | .04112 |
| E1 | 5.55888 | .962538, .962538, −1.92508 | 2.40850 | .222004 | 3.29187 | .353884 | .000444 |
| G1 | 1.00128 | .408272, .408272, −.816544 | 18252.9 | .000172767 | .351890 | .0666349 | .02559 |
| C03 | 1.00183 | .408460, .408458, −.816918 | 2408.01 | .0328581 | .214772 | .0637155 | .00347 |
| D03 | 1.00239 | .408441, .408438, −.816879 | 1258.68 | .0281292 | .177277 | 0 | .00555 |

| case | fine \(H_E\) | fine \(M_E\) | fine \(M_{\rm self}\) | point self | largest sampled \(H_E\) on the new phase-3 offset grid |
|---|---:|---:|---:|---:|---:|
| A1 | 4.81e-11 | 4.47e-11 | 6.47e-5 | .000991 | 1.02e-5 |
| E1 | 3.05e-6 | 1.97e-7 | 2.70e-6 | .000748 | 1.20e-5 |
| G1 | 1.69e-9 | 2.84e-10 | 5.19e-8 | .000329 | .00488 |
| C03 | 2.13e-9 | 2.36e-9 | 1.00e-6 | .000122 | 4.55e-5 |
| D03 | 6.04e-9 | 4.76e-10 | 2.72e-7 | .0000211 | 3.89e-5 |

On 1120 points, halving both time coefficients changes the six fourth-peak observables by at most .00105% in C03 and .00373% in D03. G1 deserves particular caution. The 800-point run reached .0761 in H near the crossing. The 1120- and 1600-point runs reached .0195 and .00488. Its fine peak light **increases** from .042918 at 2.5 to .066635 at 3.5 in spite of an 18253-fold area gain.

At both C03 and D03 the pole almost reaches the vacuum ratio while twist still exceeds 2%. C03's F5 falls from .62996 to .21477 and F6 from .13448 to .06372. These examples give no general monotone emptying rule for rotating maxima. They do not decide a limit as \(k\to\infty\).

**Registered parameters, prospective test only.** There are no measured F values for A-D. To give a falsifiable strong universality hypothesis, freeze the following bands now for each future crossing. The choices extrapolate the weak-curvature benchmark and the pole theorem. In particular the area threshold is a conjectural test of large growth, not a derived lower bound.

| case | F1 | F2 each component | F3 | F4 | F5 | F6 | measurement |
|---|---|---|---|---|---|---|---|
| A | .99-1.01 | within .01 of \((1,1,-2)/\sqrt6\) | >10 | <.01 | <.01 | <.01 | open |
| B | .99-1.01 | same | >10 | <.01 | <.01 | <.01 | open |
| C | .99-1.01 | same | >10 | <.01 | <.01 | <.01 | open |
| D | .99-1.01 | same | >10 | <.01 | <.01 | 0 | open |

Test each row independently with two converged grids, including the third peak needed for F3. Report charge, spin and both momentum readings alongside. If the solution fails to get there numerically the bands remain untested. The controls give specific reasons to doubt F4-F6. These prospective bands are separate from the registered preregistration.

**Failed extensions.** At \(3-10^{-7}\) A's 800/1120 twist readings are about .591 and .586, but the fine \(J\) is already about 66124. At \(3-10^{-12}\) the shear and Ricci gaps exceed 2% and point H is near one. Treat this tail as failed. In further exploratory trials C1 and D1 failed approaching 3 on 800 and 1120 points.

L1 at 800 failed just on the positive side of the third trough after over a million steps. I stopped longer single-grid or unpaired follow-ups for these cases. No fourth result is assigned to them. The JSON contains the defined study runs and controls, not every failed development trial.


## 8. Reproduction and audit

From this directory, the following commands run the fast replay and selected CPU experiments. Use Python 3.10+ with a C++17 compiler named `g++` for rotating trajectories. The recorded environment was CPython 3.14.8 and GCC 16.2.1. The verifier and spherical solver use only the standard library. The optional peer probe additionally needs NumPy and the read-only peer study directory at d5c6033c.

```sh
mkdir -p out
python3 -I -B verify_bounce4.py > out/b4-plain
python3 -I -O -B verify_bounce4.py > out/b4-opt
python3 -I -B -W error verify_bounce4.py > out/b4-warn
cmp out/b4-plain out/b4-opt
cmp out/b4-plain out/b4-warn
sha256sum out/b4-plain out/b4-opt out/b4-warn
sha256sum -c SHA256SUMS

python3 -I -B solver_bounce4.py RN --output out/spherical.json
python3 -I -B solver_bounce4.py A --jobs 4 --output out/benchmark.json
python3 -I -B solver_bounce4.py C03 --jobs 3 --output out/highspin.json
python3 -I -B solver_bounce4.py C --conserve --last=-1e-17 --jobs 2 --output out/control.json
python3 -I -B solver_bounce4.py all --jobs 4 --output out/primary.json
python3 -I -B solver_bounce4.py bundle --jobs 4 --output out/with-controls.json
```

For a complete rerun with the peer profiles, add `--peer "$PEER"` to `bundle` where `PEER` is the directory containing `verify_third_bounce.py`. The checker source digest is pinned. `probe --peer "$PEER"` runs just those profiles. `all` runs the default spatial grids. `bundle` includes the time controls, Q/J controls and spherical comparisons. These are expensive and rerun from the maximal slice.

The packaged JSON was assembled from individual jobs. The final packaged solver was also run on E1 at 800 points through phase 3.9, reproducing that saved trajectory record exactly. No cross-platform bitwise equality of native solves is assumed. The CPU kernel uses native optimization and fast floating-point transformations. R4 concerns replay of the fixed data.

`samples` are at phase `origin + d`, with signed `d` stored separately. Raw `area` excludes \(4\pi\), `ric`, `sigma2` and `light` are unscaled. `windows` stores the extrema ending at each positive phase-2 stop. `third.T` includes the normalizations and full area, `fourth` contains F values.

Gaps in the JSON are fractions. `projected` keeps raw sensitivity experiments, `half` compares time settings, and `fine_half` and `quarter` are extra A sweeps. The listed negative offsets for B-D are explicit computational cutoffs. To attempt other stored stops use `--origin`, `--mx` and `--last`.

In particular reaching a very small negative offset does not imply a positive-offset run will succeed.

### R4 record

All three replay commands returned 0, wrote empty stderr and produced byte-identical stdout. Its SHA-256 is

```text
0081c363bd6265a7329d0f2ed863e8bb6fc86ef9f57465667c8f33d87d0cff72
```

The input JSON is stored as seven ordered byte fragments (`BOUNCE4_RESULTS.json.part00` through `.part06`), each below 1 MiB and individually pinned in `SHA256SUMS`. Concatenation in name order reconstructs the exact original bytes. The reassembled JSON SHA-256 is `73afc4a14c640cf7c165272a68f01825076b8ed08cd08538068933a495d3d866`.

The script uses explicit exceptions and rejects bare Python assertion nodes in either source.

Exact `Fraction` and integer calculations cover the peak coefficients and Hamiltonian signs, rational Kasner and length identities, polynomial coefficient cancellation for RN constraint propagation, rationalized matching, cubed prefactors, flux cancellation, twist powers, CFL exponents and derivative moments. Rational test values supplement the written proofs.

The continuation and convergence arguments are analytic arguments in this document. The numerical replay recomputes the tests and grid gaps from saved summaries, including first-cell rates from shear. It does not reconstruct every evolved field or independently integrate the recorded T3 and T7 quadratures.

| negative controls | killed |
|---|---:|
| algebra, signs, exponents and coefficients | 23 |
| vacuum shear cap | 4 |
| reported grid gaps | 70 |
| interval extrema and constraints | 60 |
| rates, momentum terms and twist | 40 |
| fourth-peak records | 10 |
| spherical radii, curvature and light | 9 |
| peer CFL and cell sizes | 6 |
| charge and spin projection | 6 |
| **total** | **228 / 228** |

A kill requires the corresponding semantic check to raise its own validation exception. No digest mismatch counts. This suite tests the algebra and record validation. It is not a mutation test of every native evolution equation. Zero survivors in this set cannot establish the missing rotating continuation or universality claims.

