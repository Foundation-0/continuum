# Why a periodic orbit can certify breakdown and a resolution horizon cannot

**Review method.** T1 identifies the claim and the domain of its variables. T2 derives the operative identity. T3 changes one premise and tests what survives. T4 records the exact stopping point. Paths refer to the supplied snapshots. Equation, lemma and proposition numbers refer to *Finite-time blow-up for the Navier-Stokes equations* in the local paper

directory. Source statements below are cited conditionally. The short proofs and counterexamples spell out which implications can be recovered directly.

**A source correction matters.** The five comparison manuscripts concern **unforced** flow. Their titles are recorded in `UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md:13-17`. The finite rank calculation, the separate shell estimate and a genuinely externally forced evolution are three different comparisons. The last section treats all three. The specified

information does not determine a proposed conclusion. It makes no assertion that two research programmes can never be connected.

## 1. What is being certified?

**T1.** For each viscosity \(\nu>0\), the target on space is the existence of smooth compactly supported solenoidal initial data excluding a global smooth solution of uniformly bounded energy. The periodic target excludes global smooth solutions with spatially periodic velocity for some smooth solenoidal periodic data. See

`refs/buckmaster_ns/lean/Challenge.lean:26-45`. Both momentum equations have zero external force. The formal conclusion quantifies over data existentially.

**T2.** Set viscosity to one, \(a=T-t,\ y=x/\sqrt a,\ s=\log(T/a)\), and write \(u_*=a^{-1/2}W(s,y),\ p_*=a^{-1}q(s,y)\). Differentiating gives

\[
 \partial_t u_*-\Delta u_*+(u_*\cdot\nabla)u_*+\nabla p_*
 =a^{-3/2}\{\partial_s W+\tfrac12(W+y\cdot\nabla W)
       -\Delta W+(W\cdot\nabla)W+\nabla q\}.
\]

The divergence scales by \(a^{-1}\). A return \(W(s+S,y)=R W(s,R^{-1}y)\) gives a backward discretely self-similar orbit with time ratio \(\lambda=e^{-S}\) and length ratio \(\sqrt\lambda\), exactly (1.2) to (1.5). At a nonzero phase the squared gradient norm is \(a^{-1/2}\|\nabla W(s)\|_2^2\) by the Jacobian. Spatial decay rules out a nonzero constant. Thus

repetition gives growth in the gradient norm at rate \(a^{-1/4}\) along that sequence. See `refs/buckmaster_ns/lean/Challenge.lean:47-61`.

**T3.** The velocity bound \(O((1+|y|)^{-1})\) allows a divergent squared integral in dimension three. Even a nonzero exact orbit does not supply compact support just by scaling. Multiplying by a cut-off \(\chi\) creates \(\nabla\chi\cdot u\) in divergence and \(2\nabla\chi\cdot\nabla u+u\Delta\chi\) in the Laplacian. A construction that repairs the initial

data and controls the resulting evolution is essential.

**T4.** The numerical target is a sufficient condition for a profile. The paper then constructs solutions with suitable initial data. The formal package separates weak profile existence, breakdown on space and the torus route via regularity. Compare `refs/buckmaster_ns/lean/Solution.lean:225-227`, `refs/buckmaster_ns/lean/Solution.lean:295-299`,

`refs/buckmaster_ns/lean/Breakdown/CertTorus/Main.lean:8-15` and the joint conclusion `refs/buckmaster_ns/lean/Solution.lean:350-355`. The rate argument above concerns the ideal orbit. The statements of breakdown omit a rate, as explained at `refs/buckmaster_ns/lean/README.md:35-53`.

## 2. Why are there forces in a certificate for the unforced equation?

**T1.** Work on one normalised period \(\sigma=s/S\). Write

\[
 T_S=S^{-1}\partial_\sigma+\tfrac12(1+y\cdot\nabla)-\Delta,\qquad
 C_Uv=(U\cdot\nabla)v+(v\cdot\nabla)U,\qquad
 B\beta=\sum_i\beta_i b_i .
\]

Equality modulo gradients means equality against compactly supported solenoidal tests. With trial field \(U=W_0+\sum_i\alpha_i W_i\), multiplier \(\beta^a\), and pressure term \(g\) invisible to these tests, the defect is

\(D=T_SU+(U\cdot\nabla)U+B\beta^a+g\).

See `refs/buckmaster_ns/lean/ExtendedCertificateChallenge.lean:13-29`, `refs/buckmaster_ns/lean/ExtendedCertificateChallenge.lean:141-149` and `refs/buckmaster_audit/RESULTS.md:5-5`. The audit describes 48 real parameters. They index corrections to a candidate.

**T2.** Add a solution of

\[
 (T_S+C_U)v+B\beta+(v\cdot\nabla)v\simeq-D,\qquad
 \ell_i(v)=\langle\nabla v,\Xi_i\rangle=\text{prescribed gap}_i.
\]

Expansion gives \(T_S(U+v)+((U+v)\cdot\nabla)(U+v)\simeq-B(\beta^a+\beta)\). This is the sign and cancellation in (7.10) to (7.13). Let \(h(\alpha)=\beta^a(\alpha)+\beta(\alpha)\). In the full box case suppose a continuous choice exists and the adjoint bounds give

\[
 |(U_f^\top h(\alpha))_j-d_j\alpha_j|\le |d_j|r_j,\qquad d_j\ne0 .
\]

Then \(\alpha\mapsto\alpha-\operatorname{diag}(d)^{-1}U_f^\top h(\alpha)\) maps the box into itself. Brouwer gives a zero of \(U_f^\top h\). The frame test \(\gamma=\|U_f^\top U_f-I\|_F<1\) implies \(\|U_f x\|^2\ge(1-\gamma)\|x\|^2\), hence the square frame is invertible and \(h=0\). The code tests every component and collects the offsets, quadratic and

adjoint errors in `refs/buckmaster_ns/certificate/nsorbit/final.py:609-647`. The more general formal parameters include a complementary ball at `refs/buckmaster_ns/lean/ExtendedCertificateChallenge.lean:72-74`.

**T3.** A constant nonzero \(h\) in the kernel of a singular frame transpose passes the component inequalities. Even with identity frame on \([-1,1]\), \(h(x)=1\) for \(x\ge0\) and \(-1\) otherwise satisfies \(|h(x)-x|\le1\) and has no zero. Existence of a small correction separately at each point does not guarantee a continuous selection.

**T4.** The finite argument needs an analytic fixed point construction. The formal account uses contraction at fixed parameter followed by a box fixed point. The paper uses a simultaneous weak topology argument. See `refs/buckmaster_ns/lean/README.md:103-109`. The zero of the total multiplier removes the auxiliary force. Certifying only a nonzero bounded

force would leave another equation.

## 3. Why should a small defect have a small correction?

**T1.** Write \(H=L^2([0,1]\times\mathbb R^3)\),

\[
 E(v)=\int_0^1\!\int (|\Delta v|^2+w|\nabla v|^2),\quad
 X^2=E(v)+\omega^2|\beta|^2,\quad
 [F]^2=\sum_a\tau_a|\langle F,e_a\rangle_H|^2 ,
\]

where \(w\ge w_*>0,\ \omega>0\), and the nonzero orthogonal rows in (7.17) are written as \(\sqrt{\tau_a} e_a\) with orthonormal \(e_a\) with \(0\le\tau_a\le c_0^2\). Bessel gives \([F]\le c_0\|F\|_H\). On the admissible symmetry and regularity class the reference estimate is

\[
 X\le c_1\|F\|_H+[F]+c_2|\ell(v)|,\qquad
 F\simeq(T_S+C_{W^s})v+B\beta .
\]

See (7.14) to (7.18) and `refs/buckmaster_ns/lean/ExtendedCertificateChallenge.lean:155-176`. The seminorm allows different costs for selected forcing components.

**T2.** If \(F_U\simeq(T_S+C_U)v+B\beta\) and \(\|(C_U-C_{W^s})v\|_H\le c_r\sqrt{E(v)}\), substitute \(F_U-(C_U-C_{W^s})v\) above. The triangle inequality yields

\[
 (1-\vartheta)X\le c_1\|F_U\|_H+[F_U]+c_2|\ell(v)|,\qquad
 \vartheta=(c_1+c_0)c_r.
\]

This requires \(\vartheta<1\) to bound \(X\). With \(\|v(\sigma)\|_\infty\le c_w\sqrt{E_\sigma(v)}\) from the spatial inequality (B.46) and \(\sup_\sigma\|\nabla v(\sigma)\|_2\le M\), the quadratic source costs at most \(c_w M\sqrt{E(v)}\) in \(H\). If the defect and pins consume at most \((1-\vartheta)\rho\), then \(X\le\rho+c_L c_w M X\) for

\(c_L\ge(c_1+c_0)/(1-\vartheta)\). The strict test \(2c_L c_w M<1\) now gives \(X\le2\rho\). These are a priori bounds on the designated set. Control of the supremum uses the frozen form and time estimates as well. Compare `refs/buckmaster_ns/lean/ExtendedCertificateChallenge.lean:100-118`, `refs/buckmaster_ns/lean/ExtendedCertificateChallenge.lean:177-191`

and `refs/buckmaster_ns/certificate/nsorbit/final.py:584-601`.

**T3.** At \(\vartheta=1\) a scalar reference operator \(I\) and a perturbation \(-I\) have zero sum. The zero residual can coexist with arbitrarily large corrections. Even below the threshold an estimate bounded below alone gives no surjectivity, as the unilateral right shift illustrates. Separately, the zero field itself has zero profile residual.

**T4.** Existence uses the remaining analytic hypotheses. Nontriviality follows independently from \(\|\nabla U\|_H>2\rho/\sqrt{w_*}\) since \(\|\nabla v\|_H\le2\rho/\sqrt{w_*}\). See `refs/buckmaster_ns/certificate/nsorbit/final.py:656-657`. Losing the strict margin here would allow complete cancellation.

## 4. Why can an indefinite matrix support a positive estimate?

**T1.** The assembly represents lower bounds for cells and shared unknowns. Unresolved Fourier labels and the exterior need their own nonnegativity arguments. The program checks \(n_-=b=b_{\rm independent}\ge k\), where \(b\) counts free real variables and \(k\) counts parameters. See `refs/buckmaster_audit/RESULTS.md:18-34` and

`refs/buckmaster_ns/certificate/nsorbit/final.py:247-257`.

**T2.** Here is the finite algebra in Proposition B.8. On a real space \(V=P\oplus F\) of prescribed and free coordinates, suppose \(Q\le0\) on \(F\), \(\dim F=b\), and \(Q>0\) on nonzero vectors of \(L=\bigcap_{i=1}^m\ker y_i\) with \(m\le b\). Then \(L\cap F=0\) and

\(\dim V-b\le\dim L\le\dim V-b\).

Consequently \(L\) is the graph of a unique linear map \(P\to F\). Every prescribed vector has a lift with \(Q\ge0\). If adding \(m\) squares \(y_i^2\) makes the form positive definite, their common kernel gives exactly the required positivity. For \(b>0\), writing \(Y=(y_i)_i\), the same argument gives \(m=b\) and \(Y|_F\) invertible. The free correction is

\(-(Y|_F)^{-1}Y|_P p\). Its sensitivity depends on this inverse even when the count is exact.

**T3.** With \(Q(p,f)=-p^2+f^2\) and one square \(2p^2\), the count passes, but the kernel is the free axis. The missing hypothesis is the sign on \(F\). With \(Q=p^2-\epsilon^2 f^2\) and one square \(2\epsilon^2 f^2\), all hypotheses hold for \(\epsilon>0\) while the inverse norm \(1/(\sqrt2\epsilon)\) is unbounded. Appending an unobserved direction of

either sign leaves every resolved entry fixed.

**T4.** In (B.44) the inequality for zero physical input supplies the free sign. The graph argument then gives a nonnegative lift and the multiplier argument supplies coercivity. The tail, cell and multiplier estimates remain indispensable. The audit identifies these boundaries at `refs/buckmaster_audit/RESULTS.md:67-72`. The count can include charges for

nonpositive directions. Neither a count of strictly negative eigenvalues of the continuum generator nor a spectral gap follows just from this test.

## 5. Which unstable projection is involved?

**T1.** In the passage from an exact profile to suitable initial data, Lemmas 4.5 and 4.6 consider a rescaled linear return \(M\) on the solenoidal homogeneous first derivative space. Compact perturbation of the rescaled heat operator gives essential spectral radius at most \(e^{-S/4}\). Choose a circle of radius \(\Theta\in(e^{-S/4},1)\) avoiding the

spectrum. The outer Riesz projection \(P_u\) has finite rank and commutes with \(M\). Its range can include modes with modulus below one. This is a separate operation from using weighted forcing rows or counting free variables.

**T2.** For \(\chi_{n+1}=M\chi_n+f_n,\ \|f_n\|\le C\Theta^n\), write \(M_u=M|_{\mathrm{ran}\,P_u}\). Impose

\[
 P_u\chi_0=-\sum_{j\ge0}M_u^{-j-1}P_u f_j .
\]

Iteration and cancellation give \(P_u\chi_n=-\sum_{h\ge0}M_u^{-h-1}P_u f_{n+h}\). The second series in (4.11) bounds this by a constant times \(\Theta^n\). The first series in (4.11) bounds the complementary forward convolution by the same order. Conversely, for such a decaying solution \(M_u^{-n}P_u\chi_n\to0\), forcing exactly the displayed initial

correction. Density of smooth compactly supported solenoidal fields gives surjectivity onto the finite-dimensional range, since a dense linear subspace there is closed. This is the linear choice in Proposition 4.3.

**T3.** In one dimension take \(M=2\), an initially zero source and a unit source only at \(j=N\). A finite prefix through \(N-1\) is identical to zero forcing, yet the required initial component changes by \(-2^{-N-1}\). The future enters the correction.

**T4.** The spectral split controls the return after a profile exists. The 48 parameters, the codimension of the graph in Section 4 above and the rank of \(P_u\) answer different questions. None of the cited identities equates them.

## 6. Where do intervals enter?

**T1.** The audit separates residual norms over the parameter box, a sharper projected estimate at its centre, and adjoint errors. See `refs/buckmaster_audit/RESULTS.md:38-49`. The program combines the centre estimate with a separate box allowance at `refs/buckmaster_ns/certificate/nsorbit/final.py:573-581`.

**T2.** For a true scalar \(z\) and enclosure \([l,u]\), \(u<c\) implies \(z<c\). A comparison between independent intervals holds strictly for all choices iff the upper endpoint of the left is below the lower endpoint of the right. A certified lower form bound requires this order in every direction. Entrywise order alone fails, since a symmetric matrix with

positive off-diagonals and zero diagonal takes a negative value on \((1,-1)\).

**T3.** Overlapping intervals need not falsify the underlying inequality. Even exact equalities on a finite probe set cannot establish a function contract on a larger unrestricted domain. Modify a function at one untested argument and preserve every probe result.

**T4.** The audit states a conditional implication for 54 last inequalities applied to stored bounds, followed by further checks, at `refs/buckmaster_audit/RESULTS.md:51-65`. The repository reports a successful run at `refs/buckmaster_ns/README.md:36-44` and separates numerical verification from the formal package at `refs/buckmaster_ns/README.md:57-69`.

This reading does not replay that run, rebuild its sources or furnish a proof connecting executable bytes to the formal hypotheses.

## 7. What survives across the continuum and discrete studies?

**T1.** Fix exactly the observable before asking what it implies.

* The comparison pressure calculation gives nonvanishing minors modulo 10007. Its return analysis uses a compact perturbation of a heat part and selects spectrum of modulus at least one. See comparison source notes at lines 72 to 90. A common spectral technique is a real connection. No identity of the profiles, return operators or numerical enclosures

  follows.

* The shell problem keeps shells through \(N\) and transverse levels through \(L\). Links act downstream without transverse mixing. See comparison analytic frontier notes at lines 29 to 58.

* The register problem observes \(x\) and the low \(r\) bits of \(y\) after shears \(x\gets x+s_j y\) modulo \(2^m\) with known driving word. See `UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md:211-236`.

**T2.** Three different exact tests follow.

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

prescribed coupling. Within the binary word family itself the path threshold stays \(\max(0,m-3)\) while amplitudes for the two constant words differ, as recorded in `UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md:248-255`.

**No forced-flow inference.** These counterexamples concern the sufficiency of the named observables. They do not compare truth values of the full PDE theorems. A transfer would need an equation-preserving identification of the fields and the return, quantitative bounds on discarded directions and on any solenoidal forcing, compatible initial data, and

estimates uniform up to the physical limit. The certificate addresses those types of obligations through analytic hypotheses and enclosures. A residue, forward closure or a bit threshold alone supplies none of the missing estimates.
