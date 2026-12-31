# Fourth bounce | What survives a change of operator or grid

For the charged, slowly rotating interior $(Q,a,E_c)=(0.9,0.1,30)$, a separate direct evolution reproduces all seven registered third-peak results. At the phase 2 crossing the area divided by $4\pi$ is $3.44622\,10^{18}$. The pole and equator times agree with the bridge to the quoted precision. Two high-spin cases at $E_c=100$ remain open.

The extra term in the printed auxiliary action is unavoidable. Its removal changes the action. Even where every analytic trace is constant, the logarithm as an operator can grow without bound. A related warning for the evolution is proved below by explicit constraint data. A small scalar residual gives no upper bound on the full spatial Ricci norm.

## Evidence and scope

Snapshot checked again on 2026-12-30 at 17:42 UTC. All four PRs were open. GitHub marked 102 and 104 as drafts and 101 and 106 as ready for review. The local 106 payload is a draft. No publication was attempted.

| PR | Head | Commits | Files | Conversation comments |
| :--- | :--- | ---: | ---: | ---: |
| [101](https://github.com/Foundation-0/continuum/pull/101) | `5cc964c906658bd801d3234088987227ef74d7a8` | 1 | 2 | 1 |
| [102](https://github.com/Foundation-0/continuum/pull/102) | `2e9959eabe8b045c8536794f34d79c5832788fb4` | 54 | 51 | 45 |
| [104](https://github.com/Foundation-0/continuum/pull/104) | `c0f35dab73a16d5ab192cf0e0631540afb578397` | 5 | 4 | 5 |
| [106](https://github.com/Foundation-0/continuum/pull/106) | `277882825fcd1e134c853247ef7ad8d30717d4ad` | 7 | 53 | 0 |

All four paginated review and inline comment lists were empty. `sources.json` records the API body hashes, complete comment indexes with dates and body hashes, base and merge base, ordered commits, patch section hashes and changed-file hashes.

A patch section is the corresponding byte segment of `git log -p --reverse BASE..HEAD` split before each new commit header, excluding the separating newline. The transcript matches its advertised SHA-256. The review focused on the mathematical arguments, code and patches relevant to the stated tests. Earlier unrelated diffs and large data logs were indexed programmatically.

The numerical audit targets the tests reported in the [third-bounce check](https://github.com/Foundation-0/continuum/blob/d5c6033cc9e9f418895ff81be2364c0b10e4629d/studies/entropic-madelung-equilibrium/THIRD_BOUNCE_CHECK.md), its amendments, and the [14:36 reply](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8224238365).

Earlier particle, quantum, stability and Lean results supply context. I did not rebuild those packages.

The papers, thread, equations and code informed the derivation. No PR function, stencil implementation, binary or checkpoint was used to generate our trajectories. This is an independent implementation with known targets. It shares the model and some standard techniques, including fourth-order Runge-Kutta. `anchors.json` contains comparison data extracted from the PR after the solver was built.

**Novelty.** N0 applies to all claims of priority. The exact examples and numerical replication are local results. N1 would require a specific new result after comparison with prior work.

N2 would require stronger evidence for an advance beyond that literature. Neither is claimed. “Exact” below denotes a written proof with finite arithmetic witnesses. “Sampled” denotes evolution. “Anchor” denotes a reported value checked only as a record.

## What changed and what counts

| UTC on 30 Dec | Commit | Consequence |
| :--- | :--- | :--- |
| 05:26, 05:51 | `4fd5a2e`, `184ea79` | Seven predictions registered in 106 before the crossing. The polar solver reached at least $2-10^{-4}$ on nine inputs. |
| 05:56 | `edd114c` | Independent check registered in 102, with area weights at 2.5 and growth carried along normals. |
| 06:08 | `63b0e16` | After one 400-point trial, the energy denominator was specified for both constraints. |
| 07:14 | `e9f0bac` | First attempt failed the grid test. Holding points from 2.001 was announced before the next attempt. |
| 08:08 | `d5c6033`, `f60f0f2` | Second attempt passed. The other PR's early diagnostic port shared peer slices and therefore tested arithmetic and motion. |
| 09:21 | `c180983` | Bridge and eight additional crossings registered, including two of the original three. Added L. The known case was calibration. |
| 09:47 | `2778828` | Independent polar evolution, peak theorems, controls and F1 through F6 in 106. |
| 11:41 | `6dd1f35` | Fixed points lost the polar tube and fine equatorial waves. Adaptive spacing, implicit polar evolution and tighter control of the conformal factor. |
| 13:46 | `b15ec90` | After seeing slices to $2+10^{-8}$, imposed starting constraints, changed one initial derivative, reduced smoothing, tightened tolerances. |
| 14:35 | `2e9959e` | Both 100 runs reached 2.9. A 28% Ricci gap disqualified them. The 1120 and 1600 point follow-up was chosen with L already known to fail. |

The [registration in 106](https://github.com/Foundation-0/continuum/blob/4fd5a2e30a035065f7517fcf358b772b0018647f/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/THIRD_BOUNCE_PREREGISTRATION.md) names A, B and C. These are $(.9,.1,30),(.5,.5,100),(.2,.9,100)$ in charge, spin, wall order. All units have $G=c=M_{\rm BH}=1$. The extra $(.9,.1,100)$ is A100. It is distinct from B and C.

### Direct results for A

The first attempt in 102 gave $5.6$ and $4.8$ in units of $10^{-7}$ for normalized T5 curvature. Rounded values differ by 14.3% using the larger denominator. The finer unrounded record was reported as about 15%. The second attempt reports a 0.04% gap. Our extrema sample every accepted step in the windows. T2 and T3 use the first cell, in meridian, azimuthal and axial order.

| Test | Rule | 640 points | 800 points | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| T1, maximum shear squared divided by $E_c$ on 2.4 to 2.6 | 0.99 to 1.01 | 1.000000254 | 1.000000254 | pass |
| T2, rates divided by $\sqrt{E_c}$ at 2.5 | each within .01 of (.40825,.40825,-.81650) | .40824834, .40824834, -.81649668 | .40824834, .40824834, -.81649668 | pass |
| T3, normal length ratios 2.6 over 2.4 | each within 1% of (1.23735,1.23735,.65315) | 1.23735020, 1.23735020, .65315271 | 1.23735020, 1.23735020, .65315271 | pass |
| T4, largest twist fraction at 2.5 | below .01 | 1.219407e-8 | 1.219013e-8 | pass |
| T5, maxima of shear squared, Ricci norm and light divided by $E_c$ on 2 to 2.9 | each below 1.01 | 1.000000254, 4.049017e-7, 1.465987e-7 | 1.000000254, 4.049316e-7, 1.466713e-7 | pass |
| T6, minimum full area on 2 to 2.9 versus 1.9 | strictly larger | 2.19051627e12 vs 44743.7194 | 2.19051626e12 vs 44743.7191 | pass |
| T7, fraction of peak area within .02 in all three log lengths | at least .95 | 1 | 1 | pass |
| L, ratio of maximum Ricci norms at 2.5 and 2.1 | .6404 within 2% | .64044945 | .64045233 | pass |

The largest gap over T1 to T7 is 0.04949%, with $|a-b|/\max(|a|,|b|)$ and zero for two zeros. The largest T7 error is $8.88\,10^{-8}$ against $8\,10^{-6}$ in 102. Both give complete coverage. The peer's error magnitude is sensitive to the transport and step rule. Grids agree on the decision. Correlation is expected because the source terms near this peak are tiny.

Define $Z=|R_3|+E+\sigma^2+2\rho$ and momentum terms $t_i$. The registered reading uses $\max|{\cal H}|/\max Z$ and $\max|\sum t_i|/\max Z$. On 640 and 800 points the window maxima are $(6.42\,10^{-11},3.28\,10^{-10})$ and $(9.27\,10^{-12},3.68\,10^{-11})$. Both meet 5%. With $\max\sum|t_i|$ as momentum denominator the values are .9528 and .2117, both failures.

If two terms are $\epsilon+t,-t$ with $0<t\ll\epsilon\ll Z$, the self ratio tends to one while the energy ratio vanishes. Self normalization diagnoses cancellation, with zero over zero undefined. Neither ratio controls high derivatives. At 2.5 the 800-point values are $Q=.89999039,J=.09882365$. A binary64 half-step check on 640 points gives $J=.09977844$ and L=.64044533. That check also changes arithmetic.

In `verify_third_bounce.py`, `to` stores running extrema since the preceding stop. `judge` includes the row ending at 2.4 in its error maximum, thus including part of 2.2 to 2.4. `numbers` includes the interval ending at 2 for T5 and T6.

The latter can be tiny. A precise implementation starts with the actual left slice and appends only later intervals. The peer samples every third step plus stops. A substep spike could be missed. Our stricter time sampling supports the same A decisions.

### Controls and fourth peaks

A1 has $(Q,a)=(.9,.1)$, C has $(.2,.9)$ and D has $(0,.9)$. Suffixes 1, 03 and 031 in the controls mean $E_c=1,.3,.31$. P and F follow T1 through T7 in sequence. The comparison columns use the latest 102 comment. These controls test extrapolation outside the original cases.

| Case | Grids | T1 | T4 here / peer | T7 here / peer | Pattern | Max grid gap |
| :--- | :--- | ---: | :--- | :--- | :--- | ---: |
| A1 | 448,608 | 1.00610 | 7.63877e-7 / 7.6389e-7 | 1 / 1 | PPPPPPP | .0022% |
| C1 | 640,768 | 1.00441 | .0776123 / .077590 | .75746 / .7591 | PPPFPPF | .108% |
| D1 | 640,768 | 1.00247 | .0757498 / .075777 | .85488 / .8523 | PPPFPPF | .061% |
| C03 | 448,608 | 1.21337 | .0436842 / .043684 | .17553 / .1747 | FFFFFPF | .149% |
| D03 | 448,608 | 1.55270 | .0624569 / .062458 | .15251 / .1532 | FFFFFPF | .932% |

All five reproduce the peer's decisions. Peak area weights matter because the error threshold selects whole cells. In D03, .1532 and .1508 differ by 1.57% of the larger rounded number. I would report about 1.6% from those digits. The exact five sets of raw peer profiles and their quoted .01% and .2% agreements are absent from that head. Those tolerances cannot be independently audited from the comment alone.

The following are values at 3.5, with each run continued to 3.9. F1 is maximum normalized shear squared, F2 the first-cell rates, F3 the area ratio over 2.5, F4 the twist fraction, F5 and F6 the normalized Ricci and light maxima. The last column compares every component with the finer stored 106 result. Vacuum light vanishes exactly.

| Case | F1 | F2 | F3 | F4 | F5 | F6 | Largest relative error |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| A1 | 1.000032 | .408255, .408255, -.816510 | 131977.7 | 1.73831e-7 | 3.26880e-5 | .000162990 | .175% |
| C03 | 1.001826 | .408461, .408458, -.816918 | 2408.011 | .0328537 | .214769 | .063709 | .0134% |
| D03 | 1.002393 | .408441, .408438, -.816879 | 1258.680 | .0281290 | .177276 | 0 | .00061% |

At 3.5 the fine A1, C03 and D03 pairs of charge and spin are $(.90000005,.09999866),(.20000000,.90000279),(0,.90000391)$. Their energy-normalized momentum errors are $1.17\,10^{-11},4.28\,10^{-10},5.77\,10^{-10}$. The corresponding self ratios are $1.70\,10^{-5},1.82\,10^{-7},3.30\,10^{-7}$. All six grids have peak charge and spin errors below .00014 there.

The peer announced these tests for later. Our comparison is against 106. The largest F grid gap here is .413%. All are inside 1%. The failures of T4 and T7 at high spin with the lower walls are robust numerical counterexamples to a universal extrapolation. No fourth peak of the originally registered A, B or C follows.

The separate prospective F bands in 106 for A, B, C and neutral $(0,.9,100)$ remain open. They require F1 within .99 to 1.01, F2 within .01 of each positive-branch pole component, F3 above 10 and F4 to F6 below .01, with F6 exactly zero for vacuum. The extra E1, G1, L1 and B3 controls were expressly outside the peer's reply.

### The quiet interval and the bridge

For A the independent 800-point slice at phase 2 gives $(\sigma^2,\|\mathrm{Ric}_3\|,\rho)_{\max}=(2.69465\,10^{-7},1.03198\,10^{-5},4.40014\,10^{-6})$, twist share .66083, $A/(4\pi)=3.4462212\,10^{18}$ and $(T_p,T_e)=(2.156295,2.143818)$. Each agrees with the bridge within .5%. The curvature times reduced area is about $3.56\,10^{13}$. The earlier $1/d$ stretch ends.

The wave diagnostic uses $W=R\alpha$ and the conjugate integral $V=\int_\theta^{\pi/2} MW(P+S)\,d\theta$. For the wall-off solution $W=C\sin T\sin y$, $V=C\cos T\cos y$. Estimate $C=\max(W+|V|)$ along a slice that meets the appropriate characteristic.

Then $\cos T_p=V_p/C$ and $\sin T_e=W_e/C$, choosing the latter branch from the normal derivative. This is a diagnostic in the full evolution. Near the ends of the coordinate range the inverse trigonometric functions are poorly conditioned.

| A100 direct, binary64 | Pole T | Equator T | $A/(4\pi)$ | Q | J | H/Z at crossing |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| 560 | 2.014759 | 2.001833 | 1.60445e31 | .48175 | 690.60 | .000199 |
| 704 | 2.014748 | 2.001815 | 1.60505e31 | .87516 | 8.999 | .0000563 |

**Reject both.** The expected charge and spin are .9 and .1. The 416 grid already lost the constraint at $-10^{-26}$. The 560 grid stopped at $+10^{-14}$ with order-one error. The last saved 704 offset is $+10^{-17}$ before the progress guard. The apparent agreement in $T$ with the reported 2.015 and 2.002 is interesting but insufficient. I have no qualified A100 result for L.

The [bridge registration](https://github.com/Foundation-0/continuum/blob/2e9959eabe8b045c8536794f34d79c5832788fb4/studies/entropic-madelung-equilibrium/PREREGISTRATION_BRIDGE.md) is present. The announced `verify_bridge.py` and raw bridge histories are absent.

The 400 and 560 point post-transfer runs report T5 curvature $1.27$ and $1.77$ times $10^{-8}$, a 28.25% gap. L=1.03 and .89 each fail, and disagree by 13.59%. These are numerical misses in an excluded comparison. A bridge L of .647 or .653 in A still passes.

If $K^2=3E(1-E/E_c)/2$, replacing $E$ by $2K^2/3$ loses exactly $E/E_c=\sin^2(\pi d)\le\pi^2d^2$ relative to nonzero $E$. This is a local source error only. The bridge removes the wall at $d=10^{-4}$, evolves in $T,y$, locates constant-$K$ surfaces by a rapidity boundary problem and transfers when the pole is within .03 of $\pi$. A small source error alone gives no uniform transfer estimate.

The first fixed grid lost both the narrowing tube and equatorial waves. The amendment introduced an implicit part below .02, logarithmic spacing and adaptive tolerances. A first-order error in $\nu$ was corrected.

The second amendment changed the initial derivative by about $5\,10^{-7}$ to meet compatibility at $T=y$, recomputed $\nu$, reduced the cone below $10^{-6}$ and used tolerances $10^{-7},10^{-8}$. These are changes in numerical method and initial data. Compare pre- and post-projection fields.

For $K$ of order $e^{-\nu}$, the base-ten exponent is $-\nu/\ln10$ up to prefactors. The reported 37, 66, 269, 502, 509, 621 and 863 give roughly -16, -29, -117, -218, -221, -270 and -375. Several are lower limits on $\nu$. No inference of proper-time proximity follows from a small signed offset. B at $10^{-30}$ can still have a long evolution left. C has no reliable conformal endpoint estimate.

For B I find equatorial $T=.002584$ and $.005222$ at $d=10^{-11},10^{-15}$ on both 768 and 1024 points. Here $\sin T$ agrees to the digits quoted in 102 with $W/C=.0026,.0052$. By the second stop, the spins are -11.72 and -6.05. Treat this agreement as diagnostic only. For A, the area at phase 2 is $7.97\,10^8$ times its value at $d=10^{-7}$. Jumping that interval changes the data drastically.

The other seven bridge extensions are B, C, $(.5,.5,30)$, $(.5,.5,300)$, $(.2,.9,30)$ and $(0,.6,30/100)$ where the last notation lists two walls. All remain unresolved as crossings. The first two belong to the original T registration. No claim of a singularity, censorship, stability or unique continuation follows.

**Checks before the bridge.** Across all nine cases the selected independent records at $d=.1,.01,.001,.0001$ differ by less than 1.2% from the fine polar 106 samples in shear, Ricci, light, twist and area. These are point comparisons, with the selection and all gaps in `audit.json`. They cannot certify earlier continuous maxima, magnetic Weyl curvature, or the original quiet-interval rule. Some grids lose spin.

- At 1.9 I get .00347446 and .0119860 for the disputed A100 and $(.5,.5,300)$ Ricci norms on 768 points.

- At $d=.001$ in $(0,.6,100)$ I get .00196610 and .57387 for Ricci and twist on 768 points. At $d=.0001$ in C the 1536 and 1792 grids give light $1.86755$ and $1.86773$ times $10^{-6}$. The latter has $J=.90596$. This supports the missed spike with limited integral accuracy.

- At $(0,.6,30)$ the 672-point spin at $d=.0001$ is -.830 despite matching local maxima. The 1280 and 1600 runs give .600061 and .600003 with a narrower grid monitor. This is why the comparisons retain the failed runs.

- The twist maximum exceeds half in all nine sampled histories. For A the logarithmic slope against inverse distance from .05 to .01 is 3.347. The area grows by 114.7 from $10^{-5}$ to $10^{-7}$ while Ricci changes by about 4%. The finite plateau supersedes the extrapolation to infinite area. The prediction that the twist remains below half in both low-spin runs fails at the sampled slices.

- At $a=.999,Q=0,E_c=10^6$ the sampled local minimum of $\log(A/A_-)$ is -.000146799. At $10^{14}$ the corresponding values for $(a,Q)=(.999,0),(.9,.4355)$ are -.000150899 and -.000244954 on 144 points. These check the quoted large-wall estimates locally. The area itself is positive.

The 65-digit angular integral places the neutral $c_1$ zero at .99621677451738 and gives negative coefficients for both examples. These data do not prove global minimisation or a uniform asymptotic expansion.

### Independent check of the rotating first minimum

This checks the [04:01 comparison](https://github.com/Foundation-0/continuum/blob/d890ff3ecdd16d6e82314b07ae97451d86b1fab1/studies/entropic-madelung-equilibrium/CHARGE_AND_SPIN.md) against [the rotating expansion](https://github.com/Foundation-0/continuum/tree/277882825fcd1e134c853247ef7ad8d30717d4ad/studies/equilibrium-resolution-obstructions/kerr_newman_kappa_spin).

Write $d=\sqrt{1-a^2-Q^2}$, $b=1-d$, $A=b^2+a^2$, $H=b^2+a^2\cos^2\theta$. On the classical slices $K=-p$ let $r=b+u/p^2+v/p^4+\cdots$. Put $D=1-Q^2-a^2-(r-1)^2$, $\Sigma=r^2+a^2\cos^2\theta$, $T=D-r'^2$ with prime denoting angle derivative. The Euler equation for the volume minus $p$ times the enclosed four-volume is

$$
rT/\Sigma+1-r+r''+\cot\theta\,r'+r'\left((rr'-a^2\sin\theta\cos\theta)/\Sigma+r'(r''+r-1)/T\right)=p\sqrt{\Sigma T}.
$$

At successive orders it gives $u=d/(2H)$ and

$$
L=2bdu/H-u+u''+(\cot\theta-a^2\sin\theta\cos\theta/H)u'-(u')^2/(2u),\quad
v=2u(L-db u/H)/d+(u^2+(u')^2)/(2d).
$$

The volume divided by $4\pi$ is $V=d/p+h/p^3+\cdots$, with $h=\int_0^{\pi/2}L\sin\theta\,d\theta$. Expand the angular average of $\sqrt{[(r^2+a^2)^2+D a^2\sin^2\theta]T/D}/A$, then take the log. Its two coefficients are $c_1,c_2$. This avoids fitting tiny differences or importing the rational coefficient tables.

At extremality the limiting angular integral for $c_1$ is $-\int_0^1 a^4 x^2(1-x^2)/(2(1+a^2 x^2)^3)\,dx$. Substitution $ax=\tan t$ gives $16c_1=(3-a^2)\arctan(a)/a-(3+a^2)/(1+a^2)$. The difference $a(3+a^2)/[(1+a^2)(3-a^2)]-\arctan a$ starts at zero with derivative $16a^4/[(1+a^2)^2(3-a^2)^2]$. Hence $c_1<0$ for $0<a\le1$. This concerns the limiting coefficient, with no uniformity claim for the expansion.

Define $I_0$ by subtracting $d p^2/2+h\log p$ from $\int_0^p t^2 V(t)\,dt$ and taking the limit. I solved the strong equation for $(1+p^2)(r-b)$ on 80 and 128 cosine nodes and integrated the subtracted integrand with 16 Gauss points per doubling. The last three cutoffs cancel assumed $p^{-2},p^{-4}$ tails. This is numerical evidence for the finite part.

For $c_1>0$ let $e=\sqrt{c_1/E_c}$ and write $\log(A_{\min}/A_-)=(2/3)e(1+\kappa e)$. Conditional on the first-order flux matching of 106, the expansion to minimize in $y=\phi^2$ is

$$
\frac{c_1}y+\frac{c_2}{y^2}+\frac{y+(h\log y+2I_0+h)/d-c_1}{9E_c}
+\frac{y^2}{324 E_c^2}.
$$

For $y=3\sqrt{c_1 E_c}\,z$, the leading term is $e(z+1/z)/3$ with a strict minimum at one. The other terms have first derivative $O(e^2)$ near one for fixed parameters, so the shift changes the value by $O(e^3)$. Substitution at one gives the formula

$$
\kappa_{\rm series}=C+S\log(E_c/c_1),\quad S=h/(12dc_1),\quad
C=-1/8+c_2/(6c_1^2)+2S(1+\log(3c_1))+I_0/(3dc_1).
$$

In the spherical case $u=d/(2b^2)$ gives $c_1=d/b^3,h=d(3d-1)/(2b^3)$, hence $S=(3d-1)/(24d)$. The charged area inequality at the inner radius requires $E_c\ge4c_1$ there. The proposed expansion excludes a universal constant correction. I have not derived a uniform remainder bound or independently established the entire pressure flux matching argument.

| $(Q,a)$ at $E_c=10^4 c_1$ | S | C | Series | Full here | Full in 102 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| .5, .3 | .069147 | .110288 | .74716 | .724519 | .7245 |
| .5, .6 | .029242 | .645622 | .91495 | .721678 | .7210 |
| 0, .3 | -.004138 | 34.070777 | 34.03267 | 10.105922 | 10.1059 |
| 0, .6 | -.044212 | 22.462919 | 22.05572 | 9.084608 | 9.0846 |
| 0, .9 | -.267263 | 19.853394 | 17.39181 | 7.287752 | 7.2876 |

All five meet the peer's .001 absolute tolerance for the full equations. At neutral spin .6 and $E_c=10^8 c_1$ I get 21.18950 against 21.64851 from the series. The large moderate-wall gap is real. It concerns the accuracy of a truncated asymptotic series. The two discretizations reproduce the finite-wall solutions.

**Four previously unmeasured targets.** At $E_c=10^9$ in $(Q,a)=(.9,.1),(.5,.5),(.2,.9),(0,.6)$ I obtain .32376, 1.31816, 9.82281 and 21.29670. The exact-slice estimates in 106 are .324, 1.319, 9.822 and 21.294. These are post hoc differences, with a maximum of .00270. The two evolution grids differ by at most .00064 here.

`first_minimum.py` uses 50-digit quadrature for the asymptotic coefficients, binary64 for the finite part and 224 and 352 points for the long-double evolution. The local minimum uses quartic interpolation over five samples in log clock at spacing .002. The two `grids` rows in `first_minimum.json` give $\kappa$, clock, log area ratio and worst sampled energy-normalized constraint.

For the stored decimals the standard-library verifier brackets each log by reducing to $1\le x\le2$ and using the first 20 terms of $2\operatorname{atanh}((x-1)/(x+1))$. The tail is at most $9/(4\cdot41\cdot3^{41})$ per log. It checks the slope, constant, inversion of the area definition and all ten pairs. These checks propagate arithmetic on the recorded inputs. They do not bound the original collocation error.

## The auxiliary obstruction and the full variation

The [07:33:43 comment](https://github.com/Foundation-0/continuum/pull/101#issuecomment-8178194690) is correct. Turn 16 identifies two expressions whose stationary values differ.

This calculation applies to the stated trace model. [Gravity from entropy, sections III.3 to III.5](https://arxiv.org/html/2408.14391v7) introduces two auxiliary fields on a direct sum. Its equations should not be inferred from the transcript's single auxiliary.

### First principles

On a finite-dimensional real tangent space $V$, let $g,M,R:V\to V^*$ be symmetric forms and let $g$ be nonsingular. Put $B=\alpha M-\beta R$, $G=g^{-1}$, $X=BG$ on covectors and $W=I+X$. Thus $X$ is self-adjoint for the dual metric.

The products are compositions between specified spaces. Commutators of two covariant forms require a choice of identification. A change of frame acts by similarity on the mixed operator.

Complexify for the calculus. Fix a holomorphic $f$ on a neighbourhood of the spectrum of $Y$, with a fixed branch for log. For the principal logarithm require $\sigma(Y)\cap(-\infty,0]=\varnothing$. Use $Y=X$ for the requested bare trace where defined and $Y=W$ for the physical action. At $X=0$ only the latter logarithm is regular.

Let $S_z=(zI-Y)^{-1}$ and let $\oint_*$ denote the positively oriented spectral contour integral divided by $2\pi i$. Differentiating $(zI-Y)S_z=I$ gives $DS_z[U]=S_zUS_z$. The Neumann series converges uniformly on the contour for sufficiently small directions. Cauchy's formula therefore gives

$$
Df_Y[U]=\oint_* f(z)S_zUS_z\,dz,\qquad
D^2f_Y[U,V]=\oint_* f(z)(S_zUS_zVS_z+S_zVS_zUS_z)\,dz .
$$

For the principal log, integrating the scalar resolvent difference $(1+s)^{-1}I-(Y+sI)^{-1}$ from zero to infinity gives the same function. Consequently $D\log_Y[U]=\int_0^\infty TUT\,ds$ and $D^2\log_Y[U,V]=-\int_0^\infty(TUTVT+TVTUT)\,ds$, $T=(Y+sI)^{-1}$. The tails are integrable. No common eigenbasis was assumed.

In the trace, cyclicity combines the outside resolvents, and $S_z^2=-\partial_z S_z$. Integration by parts yields

$$
D\operatorname{tr} f_Y[U]=\operatorname{tr}(f'(Y)U),\qquad
D^2\operatorname{tr} f_Y[U,V]=\operatorname{tr}(Df'_Y[V]U).
$$

For a moving pencil let subscripts indicate parameter derivatives. Differentiating $Xg=B$ twice gives

$$
X_i=(B_i-Xg_i)G,\qquad
X_{ij}=(B_{ij}-Xg_{ij}-X_i g_j-X_j g_i)G .
$$

The first and mixed variations are $\operatorname{tr}(f'(Y)X_i)$ and
$\operatorname{tr}(f'(Y)X_{ij}+Df'_Y[X_j]X_i)$. This includes the $g$ dependence of $M$ and of the Ricci tensor. For log they become

$$
\operatorname{tr}(Y^{-1}X_i),\qquad
\operatorname{tr}(Y^{-1}X_{ij}-Y^{-1}X_jY^{-1}X_i).
$$

Taking $j=i$ gives the second path derivative, with no factor of one half. A determinant cross-check uses $D\log\det(B+g)-D\log\det g$ for $W$, or $B$ in the first term for $X$. Use local branches or log absolute determinants for real variations. A global split of principal logarithms is unnecessary.

For diagonalizable $Y=\sum\lambda_a P_a$, taking residues gives $Df_Y[U]=\sum f^{[1]}(\lambda_a,\lambda_b)P_aUP_b$. The second derivative uses $f^{[2]}(\lambda_a,\lambda_b,\lambda_c)$ times $P_aUP_bVP_c$ plus the exchanged term.

In this Daleckii-Krein formula, divided differences are recursive difference quotients, extended by continuity. Equal nodes give $f'$ and $f''/2$. For real symmetric matrices a $C^2$ scalar function suffices by local second-order Hermite interpolation at the finite spectrum and the spectral norm bound on the remainder.

For positive self-adjoint $Y$, $D\log_Y[U]=Y^{-1}U$ **if and only if** $[Y,U]=0$. On distinct eigenspaces the logarithmic secant slope lies strictly between the endpoint reciprocal slopes. Equal eigenspaces give the ordinary derivative.

At $Y=\operatorname{diag}(1,2)$, $U$ the symmetric off-diagonal unit swap, the derivative is $(\ln2)U$, whereas $Y^{-1}U$ has entries 1 and $1/2$. The trace agrees, the trace Hessian is -1, and $1/2<\ln2<1$ follows by integration. Dimension two is minimal for this failure.

### Sharp stationary statement

Consider $L_c=\operatorname{tr}(\log H-H+I-HX+cX)$. The printed and repaired cases have $c=1,0$. Allow all variations of $H$ or all dual-metric self-adjoint ones at fixed $g$. The trace pairing is nondegenerate on the latter because the adjoint involution splits the full space into trace-orthogonal plus and minus subspaces. Thus

$$
\delta_H L_c=\operatorname{tr}((H^{-1}-W)\delta H),\quad
H=W^{-1},\quad L_c^*=-\operatorname{tr}\log W+c\,\operatorname{tr}X .
$$

The principal domain is closed under inversion and $\log W^{-1}=-\log W$. In other branches fix reciprocal branch choices. The Hessian in $H$ is $-\operatorname{tr}(H^{-1}UH^{-1}V)$. It is negative definite on positive-metric self-adjoint directions for positive $H$. For signature $(1,1)$ at $H=I$, the identity and a quarter-turn matrix have opposite second variations. Stationarity survives without a maximum.

For two distinct $c$ the stationary values coincide exactly where $\operatorname{tr}X=0$. First variations coincide on a tangent space exactly when $D\operatorname{tr}X$ kills that space.

Through second order the pulled-back second jet must vanish too. For the action density these tests apply to $\sqrt{|g|}\operatorname{tr}X$. For the integral, boundary terms and restricted variations can additionally annihilate a difference.

Already in dimension one at $x=1$, $H=1/2$ and the value gap is 1. At zero the repaired slope is -1 and the printed slope is zero. In the Taylor series only $c=0$ gives the specified linear coupling. No invertible reparametrisation of the auxiliary changes its stationary value. A congruence presentation $g^{-1/2}Bg^{-1/2}$ for positive $g$ is similar to $X$ and preserves this discrepancy.

On the positive cone, $L_1^*=\sum_i(\lambda_i(W)-1-\log\lambda_i(W))\ge0$. It measures a divergence with zero slope at equality. This is a coherent alternative equilibrium functional. A different metric on the positive cone changes the representation of the gradient and leaves the differential invariant. A weighted relative entropy or operator mean would need a new action and a new weak-field calculation.

### Exact witnesses, pathologies and metric equation

Take $\alpha=\beta=1$, $g=\operatorname{diag}(4,1)$, $M=((8,2),(2,5))$ and $R=((3,1),(1,2))$ in row notation. All three pairs fail to commute as arrays in this frame. Then

$$
X=\begin{pmatrix}5/4&1\\1/4&3\end{pmatrix},\qquad
H=\frac1{35}\begin{pmatrix}16&-4\\-1&9\end{pmatrix}.
$$

The gap is $17/4$. With $g'=((1,-1),(-1,0))$ and $B'=((1,1),(1,2))$ and affine paths, the bare log trace derivatives are $(15/28,69/784)$, the shifted pair $(69/140,4689/19600)$, and gap derivatives $(39/16,93/32)$. The mixed shifted Hessian against $g_j=((1,1),(1,1)), B_j=((1,-1),(-1,0))$ is $-12287/19600$.

In signature $(1,1)$ let $g=\operatorname{diag}(1,-1)$ and

$$
N=\begin{pmatrix}1&1\\-1&-1\end{pmatrix},\quad W=I+tN,\quad
U=\begin{pmatrix}2&-1\\1&3\end{pmatrix}.
$$

Both $N,U$ are dual-metric self-adjoint. Since $N^2=0$, $f(W)=f(1)I+t f'(1)N$ for every analytic $f$. Every such trace is fixed. The untraced log is $tN$. The printed action vanishes on this line yet its derivative in $U$ at $t=1$ is $\operatorname{tr}(NU)=1$. No spectral trace family controls the norm in a fixed observer frame here.

At $t=1$, $D\log_W[U]=U-(NU+UN)/2+NUN/3$, with first row $(-2/3,-19/6)$ against $(-1,-3)$ for $W^{-1}U$. The second derivative has first row $(257/30,176/15)$ and second row $(-176/15,-317/30)$. Modulo $\epsilon^3$, every word of length six in $N+\epsilon U$ vanishes. This makes both the log and its exponential inverse finite exact jet checks, including defective repeated eigenvalues.

Along $Y=\operatorname{diag}(s,1)$ the log trace derivatives in $s>0$ are $1/s,-1/s^2$. At zero no matrix logarithm exists. A collision away from the cut is harmless for the contour formula. A negative real eigenvalue excludes the principal branch.

The matrix $-I_2$ has a real logarithm given by $\pi$ times a quarter turn. For $\operatorname{diag}(-1,-2)$ a real logarithm would commute with this diagonal matrix, hence be real diagonal, impossible. Both determinants are positive.

For eigenvalues $-1\pm i\epsilon$ of a real rotation-dilation block, the log secant across them grows as $(\pi-\arctan\epsilon)/\epsilon$. The trace derivative can remain finite. An indefinite metric does not force a cut crossing. Positive determinant cannot exclude one. Even a divergent local log can be integrable since $\int_0^1-\log s\,ds=1$.

Section 5 of 104 uses a unit rotation to exhibit negativity in Lorentzian signature. That path alone is bounded. For the stronger unboundedness statement take $W=-tI+J$ where $t>0$ and $J$ is a real quarter turn. This is dual-metric self-adjoint for $g=\operatorname{diag}(1,-1)$. The eigenvalues $-t\pm i$ avoid the cut. The printed value $-2t-2-\log(t^2+1)$ tends to minus infinity.

The conjugate-pair cancellation in section 3 of 104 likewise extends a scalar trace across a cut away from zeros by $\log|\det W|$. It does not extend the principal operator there. An eigenvalue winding once around zero changes a continued scalar log by $2\pi i$. The local Ricci-sector calculation here does not establish the full Riemann-sector equations.

For the repaired four-dimensional sector take $u=\sqrt\rho>0$, $M=du\otimes du+u^2d\theta\otimes d\theta/\hbar^2+m^2u^2g$, $D=g+B$, $P=D^{-1}=GH$, $F=-\operatorname{tr}\log W-2\beta\Lambda$. For dimensionless metric components, length coordinates, $[u]=U$ and phase in units of action, $[m]=L^{-1},[\beta]=L^2,[\alpha]=L^2/U^2,[\Lambda]=L^{-2}$.

Hold $\Lambda$ fixed and take compactly supported variations. No boundary functional is asserted for arbitrary boundary data.

The action variation divided by the volume density, suppressing a constant overall factor, is

$$
(G-P+\tfrac12 F G):\delta g
-\alpha P:\delta M+\beta P:\delta\mathrm{Ric}.
$$

The colon in this formula denotes full tensor contraction. Thus the metric coefficient is $G-(1+\alpha m^2u^2)P+FG/2+\beta(D\mathrm{Ric}_g)^*P$.

The adjoint is defined by the volume pairing with
$\delta R_{ij}=\nabla_k\delta\Gamma^k_{ij}-\nabla_j\delta\Gamma^k_{ik}$,
$\delta\Gamma^k_{ij}=G^{k\ell}(\nabla_i h_{j\ell}+\nabla_j h_{i\ell}-\nabla_\ell h_{ij})/2$. This keeps the order of covariant derivatives explicit.

For $h_i=g_i$ put $b_i=\operatorname{tr}(Gh_i)/2$. The action density Hessian divided by the density is
$F_{ij}+b_i F_j+b_j F_i+(b_i b_j+\operatorname{tr}(Gg_{ij}-Gh_jGh_i)/2)F$,
where $F_{ij}$ uses the negative shifted trace Hessian above. The auxiliary has already been eliminated. Freezing it in a second variation would lose its response $H_i=-HX_iH$.

Variation of the two matter fields now gives

$$
\nabla_i(u^2P^{ij}\theta_j)=0,\qquad
P^{ij}\theta_i\theta_j/\hbar^2+m^2\operatorname{tr}H-u^{-1}\nabla_i(P^{ij}u_j)=0 .
$$

The density gradient coefficient is one and the limiting mass is $2m$ in this convention. Free variation of the printed local $\Lambda$ alone would require $-2\beta\sqrt{|g|}=0$. The [volume-constrained action, equations 29 to 33](https://arxiv.org/html/2610.34496v1) uses a separate density and constraint.

These are local identities. In vacuum with $\Lambda=0$, every Ricci-flat metric solves the repaired sector since $P=G$ and the Ricci variation integrates to a boundary term. Kerr with mass one and $a=3/5$ has $r_-=1/5$, $|\kappa_-|=2$, $W=I$.

Also a smooth perturbation of a simple root satisfies $r_-(a)=r_0-a^2\Delta_2(r_0)/\Delta_0'(r_0)+O(a^4)$, so the derivative stays nonzero. The clock model used in the simulations is a separate physical assumption.

## What the clock proves

Let $x=\pi(\mathrm{phase}-2)$, $w=\sqrt{2/(3E_c)}$, $E=E_c\sin^2x$, $K=-\sin x\cos x/w$ and $d\phi=dx/w$. At a smooth axis, invariance under all planar rotations kills the axial cross terms of a symmetric tensor and makes its transverse block scalar. At the peak the normalized rates are $(s,s,-2s)$. With $\mathcal H=R_3+E-\sigma^2-2\rho$, they obey

$$
6s^2=1+(R_3-2\rho-{\cal H})/E_c .
$$

This fixes the magnitude given the sources. The sign needs dynamics. The identity concerns the limiting axis, with possible finite-cell corrections to T2.

In flat homogeneous diagonal vacuum on $0<x<\pi$, $\sigma^2=E$ and the lapse equation gives $N=w^2\csc^2x$. The shear equation $\partial_\phi\sigma_i=-NK\sigma_i$ integrates to $\sigma_i=\sqrt{E_c}\,k_i\sin x$ where $\sum k_i=0$, $\sum k_i^2=1$. Integrating $N(K/3+\sigma_i)$ gives

$$
\ell_i(x)/\ell_i(\pi/2)=(\sin x)^{-1/3}\tan(x/2)^{\sqrt{2/3}\,k_i}.
$$

Volume scales as $1/\sin x$. Its two endpoint exponents are $1/3\mp\sqrt{2/3}\,k_i$. Reflection $p_i\mapsto2/3-p_i$ preserves both Kasner sums and squares to the identity. There is no attraction to a single angle in this solution. The proper time integral diverges at either end. This exact vacuum calculation does not cross the quiet interval.

### A sufficient condition for L

For the positive transverse branch $s=1/\sqrt6$, the transverse factor is proportional to $c(x)=\cos^{-2/3}(x/2)$. The T3 transverse ratio cubed is $(1+\cos(2\pi/5))/(1-\cos(2\pi/5))$. The axial length ratio is the inverse square of the transverse length ratio. If a nonzero curvature profile scales as $c^{-2}$, the predicted ratios are

$$
L_*=\left(\frac{\cos(\pi/4)}{\cos(\pi/20)}\right)^{4/3}=0.64045226633\ldots,\qquad
L_{64}=\left(\frac{\cos(3\pi/10)}{\cos(\pi/5)}\right)^{4/3}=0.65315269169\ldots .
$$

The latter equals the axial length ratio. The verifier brackets the cube roots by integer comparisons using $\cos(2\pi/5)=(\sqrt5-1)/4$. In particular $L_*^3=(1+\cos(\pi/10))^{-2}$. Flat vacuum itself has zero Ricci tensor, so its L is undefined.

A concrete test uses orthonormal components in the same transported frames and material labels on both slices. Suppose a fixed nonzero profile $B_0$ satisfies

$$
\|c(x)^2\mathrm{Ric}_3(x)-B_0\|_\infty\le\epsilon\|B_0\|_\infty
$$

on each slice, taking the supremum of the Frobenius norm. The triangle inequality bounds each scaled maximum by $1\pm\epsilon$ times the reference maximum. Relative error in the ratio is at most $2\epsilon/(1-\epsilon)$. Thus $\epsilon\le1/101$ suffices for 2% about the analytic value. Apply the registered rounded band separately. Compare the scaled profiles even when the maximizing cell moves.

For the earlier twist growth put $d=2-\mathrm{phase}>0$. The twist equation has integrating factor $D_T=MR^2$ since its logarithmic derivative is $N(K+P-S)$ for rates $P,S$ of the circle and axis. Assume $D_T\sim C d^{-2}$, $N\sim w^2/(\pi d)^2$ and a net driving term $F\sim b d^{1/3}$ with $b\ne0$ along a normal. Then $\partial_\phi(D_T T)=ND_T F$ gives

$$
\partial_d(D_T T)\sim-wCb\,d^{-11/3}/\pi,\qquad T\sim(3wb/8\pi)d^{-2/3}.
$$

Dividing $T^2/2$ by a background proportional to $d^2$ gives the exponent $-10/3$. This is an intermediate scaling conditional on those hypotheses. It must cease by saturation, and regular twist is zero on the axis itself.

### Why a scalar residual cannot certify the curvature

Consider a periodic tube with metric $d\ell^2+e^{2u}d\varphi^2+e^{-2u}dz^2$ and $u=k^{-3}\cos(k^2\ell)$ for integers $k\ge2$. At $K=0$, set $E=E_c=8$, orthonormal rates $(-2,1,1)$, axial electric field $\sqrt{1-(u')^2}$ and magnetic field zero. The electric divergence vanishes by axial independence. The electromagnetic momentum is zero. The two connection terms of the geometric momentum cancel as $-3u'+3u'=0$.

For the two radii $a=e^u,b=e^{-u}$ the three sectional curvatures are $-a''/a,-b''/b,-a'b'/(ab)$. Summing the pairs gives the Ricci eigenvalues $(-2(u')^2,-u'',u'')$. Therefore the Hamiltonian constraint holds pointwise,

$$
R_3+8=8-2(u')^2=6+2(1-(u')^2).
$$

The metric converges to flat in $C^1$ with constant orbit area density. Yet at $\ell=0$ the scalar is zero and the Ricci norm is $\sqrt2\,k$. The elementary inequality $\|\mathrm{Ric}_3\|\ge |R_3|/\sqrt3$ goes in the opposite direction to an upper error bar.

This is a constraint example with two commuting translations. It has no axis and makes no claim about the Kerr-Newman initial family. It excludes an inference from constraint control alone to T5 or accuracy on the scale $E_c/10^6$. The derivative data of the spatial metric matter. SymPy computes the Ricci tensor directly, and the rational checks use values of the cosine equal to $0,3/5,1$.

## Tests to isolate bridge error

For A at $2+10^{-10}$ the 800 run gives $1.00694\,10^{-5}$ against $1.0065\,10^{-5}$ from the bridge. The full area at $2+10^{-5}$ is $2.209\,10^{12}$. At 2.1 the Ricci maximum is $1.19419\,10^{-5}$, close to the 800-point calibration.

The shift from 1.20 to 1.28 in the same units at 400 points exceeds the inter-grid limit. The reported 1.4% T5 change with earlier entry is small for A. An earlier bridge amplifies the neglected source and does not replace the later-entry check.

In `verify_quiet_stretch.py` the displacement contribution to the velocity contains the factor `fast/cfl`. At a fixed state halving the Courant number doubles this velocity for a fixed displacement.

The [106 diagnostic](https://github.com/Foundation-0/continuum/tree/277882825fcd1e134c853247ef7ad8d30717d4ad/studies/equilibrium-resolution-obstructions/kerr_newman_third_bounce_diagnosis) reports a rise from about $2\,10^{-5}$ to 3.84, versus $1.215$ to $1.231$ times $10^{-5}$ with points held fixed.

This is evidence of sensitivity to grid motion. It cannot attribute every error to this line.

There is an independent geometric issue. In $d\ell^2+r^2d\varphi^2$ the Gaussian curvature is $-r''/r$, so its integral over a cap equals $2\pi(r'(0)-r'(b))$ for a regular centre. A slope change $\epsilon$ over $D=\int_0^b r\,d\ell$ forces $\max |K_G|\ge|\epsilon|/D$.

With $\epsilon=k^{-3},D=k^{-4}$ this grows as $k$. A small dimensionless cone defect can still require a large correction. This bound concerns intrinsic cap curvature. Extrinsic terms enter the full spatial tensor.

### Transfer protocol

In the notation of the peer's spin solver let $c=\cos\theta$, $q=1-c^2$ and take an odd regular $Z$. Write

$$
P_J=-J(3c-c^3)+q^2Z,\qquad P_J'=q(-3J-4c Z+qZ')=q(\mu S+2P_z A).
$$

The last equality defines the recovered twist. The electromagnetic term is essential. The full endpoint difference is $-4J$, or $-2J$ from 0 to 1. Carry a charge primitive with endpoints $-Q,Q$ too. Interpolate scalar primitives once to common faces, preserve endpoint values and recover cell fluxes by differences.

This preserves totals by telescoping on any mesh. Changing an interior face by one gives opposite errors in adjacent cells with unchanged totals. The verifier tests the construction on four partitions. Our production evolution measures freely evolved spin, so the potential method remains an independent transfer test.

1. Save the same slice before compatibility adjustment, after it, after interpolation, and after the first evolution step. Save lapse, both primitives, proper radii and the orthonormal Ricci tensor. Resolve the equatorial waves separately.

2. Pick a tube width from the fine pre-transfer profile, for instance the first half-maximum radius of the central flux density when well defined. Compare enclosed fluxes at one, two and four widths, $r'$ and trace-free Ricci on the same proper caps. Report absolute errors too when a flux vanishes.

3. From the identical handover repeat with displacement proportional to the time step, with motion stopped at 2.001, and with motion stopped at 2.1. Halve the time step at fixed grid. Track both peaks entering L, their locations and the scaled profiles. Hold the filter strength per unit time fixed in a separate repeat.

4. Compare the registered 1120 and 1600 post-transfer grids with the tightened tolerances and repeat from a later entry. Record every extracted slice's two constraint ratios and the charge and spin errors. A discrepancy present before transfer points to the bridge or projection. Growth only on reseating points to remapping. A persistent, converged miss on accepted data kills L in that case.

These are proposed diagnostics. The unpublished bridge itself was unavailable. Passing the same seven broad tests would still allow spin and charge to affect individual observables, as the wall 1 controls illustrate.

## What finite resolution preserves

The [connection study, sections 5 and 6](https://github.com/Foundation-0/continuum/blob/c0f35dab73a16d5ab192cf0e0631540afb578397/studies/entropic-madelung-equilibrium/connections/CONNECTIONS.md) separates divergence from action and marginal error from path information.

The latest head includes the finite refinement proof and a regularity study. Here is a direct check of the subtraction used in 106 and its relationship to that refinement.

Take actual successive joint masses $W_{ij}$ and predicted masses $V_{ij}=q_t(i)K_t(i,j)$ with $W\ll V$. Write $p_t,p_{t+1}$ for row and column sums of $W$, and $q_t,q_{t+1}$ for those of $V$. Let $D_t=D(p_t\Vert q_t)$ in natural logs. Factor each nonzero $W_{ij}/V_{ij}$ into a row mass ratio and a conditional ratio. Repeat by columns. Averaging the logs proves

$$
D_t+m_t=D(W\Vert V)=D_{t+1}+b_t .
$$

Here $m_t,b_t$ are respectively row and column conditional divergences weighted by actual mass. Zero-weight cells drop out. The reverse term uses the predicted prior. Summation telescopes for arbitrary actual dynamics. For $8W=((2,2),(0,4))$, $8V=((1,3),(2,2))$, exponentiating eight times $D_t,m_t,D_{t+1},b_t$ gives $1,256/9,20736/15625,15625/729$. Products match exactly.

Full paths retain memory. Give the four paths 001, 011, 110 and 100 equal mass. Both adjacent pairs are uniform and match a fair independent reference. Each path in the support has twice its predicted probability, giving path divergence $\log 2$ despite zero marginal discrepancy.

For $e=\|p_T-q_T\|_1=2d$, group by positive excess and let $z$ be the predicted mass of that group. Convexity of $x\log x$ bounds the divergence below by the binary divergence from $z$ to $z+d$ with $z$ as reference. The second derivative in the actual mass $x$ is $1/[x(1-x)]\ge4+4(2x-1)^2$. Integrating at $x=z+td$ with weight $d^2(1-t)$ gives

$$
D_0+\sum_{t<T}(m_t-b_t)\ge e^2/2+e^4/36+2d^2(2z-1+2d/3)^2 .
$$

Endpoints follow by limits. This proves the quartic bound with the destination subtraction. For the [eighth-order question](https://github.com/Foundation-0/continuum/pull/104#issuecomment-8203647245), given the cited scalar refinement one may replace the quartic profile by $P(e)=e^2/2+e^4/36+e^6/270+e^8/2500$.

Then $e_T\le\min(2,P^{-1}(D_0+\sum(m_t-b_t)))$ by monotonicity on the positive axis. This last implication is conditional on the scalar refinement.

For the path law against the Markov prediction, insert the actual one-step conditional in each transition log ratio. The result is $D_0+\sum_t[m_t+I(X_{t+1};X_{<t}\mid X_t)]$. The one-step Markov approximation retains the marginals and can lose this conditional information. These identities apply to normalized positive masses. Signed angular momentum cannot be substituted directly.

For the area comparison, the zero-spin four-dimensional charged inequality in 106 reduces to $E_c R^4+2R^2\ge2Q^2$, the same threshold as Theorem 10 in 102 even though that theorem needs no axial symmetry. Indeed, on its stable minimal representative, the integrated scalar constraint and flux Cauchy inequality imply $32\pi^2Q^2/A\le8\pi+E_cA$.

Substitute $A=4\pi R^2$. The five-dimensional Theorem 11 uses $E_c v^6+6v^4\ge q^2$ in its own normalization. Equality in one dimension does not settle simultaneous saturation of charged and rotating bounds in another.

## Five frozen predictions for independent testing

The local file `PREREGISTRATION.json` has SHA-256 `86d9d6994d2a25ca837a8b605f2e649a1672286004434203e44fff72ce193b50`. It was written before the .31 experiments. A was already running, and the initial A100 misses were public. There is no independent timestamp. Rows 1, 2 and 4 were prospective here. Rows 3 and 5 are follow-up tests. All five can be locked unchanged before a peer replication.

| Row | Case | Observable | Inclusive band | Through phase | Local pair |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | C031 | F4 at 3.5 | .015 to .060 | 3.9 | .0397085, .0397142 |
| 2 | D031 | F5 at 3.5 | .080 to .400 | 3.9 | .193674, .193670 |
| 3 | A100 | L at 2.5 over 2.1 | .627592 to .653208 | 2.9 | unresolved |
| 4 | C031 | T7, 2.5 area weights | .08 to .50 | 2.9 | .176922, .176506 |
| 5 | A | Ricci maximum at 2.6 over 2.4 | .630 to .678 | 2.9 | .653152, .653153 |

For an M1 Max replication try 448 and 608 points for .31, 640 and 800 for A, 1120 and 1600 after the A100 transfer. Use the peer's independent solver and record precision. No Apple hardware was used here. The .31 cases test persistence under a wall change. Row 4 deliberately predicts failure of an extrapolation of T7. The last row tests the curvature shape on a different interval.

**Kill gates.** Decide each row separately. Require two runs through the endpoint, at most 5% relative discrepancy per observable, both energy-normalized constraints strictly below 5% on every measured slice, and absolute charge and spin errors each below .005 at the target peaks. Use material labels after 2.001 for both ratios and require agreement within 2% for numerator and denominator separately.

Include every bridge slice and require 5% agreement on a later-entry repeat when bridging. Reject incomplete or disqualified comparisons as unresolved. With all gates met, both in band pass, both out fail, split outcomes stay unresolved. The four measured rows pass locally. These gates supplement the original T and F registrations and leave their thresholds intact.

## Numerical method and reproduction

The initial maximal slice extremizes $\int\sin\theta\sqrt{\Sigma(D-r_\theta^2)}\,d\theta$, where $\Sigma=r^2+a^2\cos^2\theta$, $D=1-Q^2-a^2-(r-1)^2$. `initial.py` collocates the strong Euler equation with 28 even cosine modes, 60 decimal digits and 40 digits saved. The normal derivative is taken along $(-D,-r_\theta)/\sqrt{\Sigma(D-r_\theta^2)}$ in $(r,\theta)$.

Between remaps the shift vanishes and the metric is $M^2d\theta^2+R^2(d\varphi+\Omega dz)^2+\alpha^2dz^2$. `evolution.cpp` evolves $\log M,\log(R/\sin\theta),\log\alpha$, the sum and axial component of the two Killing shears, twice the off-diagonal rate $T$, its spatial connection and four Maxwell components.

For the diagonal rates $(V_1,V_2,V_3)=(V,P,S)$, $\sigma^2=\sum_i(V_i-K/3)^2+T^2/2$. The twist share is $T^2/[2(\sigma^2+2\rho)]$.

With $D=M^{-1}\partial_\theta$ and $H=D\log(R\alpha)$ the lapse solves $(-D^2-HD+\sigma^2+\rho+E/2)N=1$. The code uses direct tenth-order centred differences, reflected ghosts, a band solve, fourth-order time stepping, a fourteenth-difference filter and extrapolated axis regularity.

Mesh changes use an integrated cosine series for displacement and 17-point interpolation. Accumulated lapse-dependent time triggers the moves. The filter and pole regularization still act per step.

The grid stays fixed from 2.001 through 2.9. T3 uses differences of log lengths along the normals. T7 compares the same differences cellwise with the peak normalized rates times $\sqrt{2/3}\log[\tan(.3\pi)/\tan(.2\pi)]$. Weight by $MR$ at 2.5. The area uses midpoint integration and the charge and spin use degree-12 local quadrature. Motion resumes on the approach to phase 3.

The 77 records include exploratory and excluded runs. In `runs/` the `slice` and `later` rows give phase offset from 2 and 3 respectively, step count, maximum shear squared, Ricci norm, light and twist share, area divided by $4\pi$, H, momentum and self ratios, charge, spin and two wave times.

The wave times are useful near the trough only. `tests` gives T1, T4, the three T5 maxima, the two T6 areas and the three constraint ratios. `fit` gives coverage and worst error.

The optional `first_minimum.py` writes JSON to stdout and a progress log to stderr. It also used NumPy 2.6.0 and SciPy 1.18.1. Its integration uses the same local evolution with a denser stop list.

The main runs used x86 Linux long double and GCC 16.2.1. The fast checks including direct A100 and the half-step repeat use binary64. `experiments.json` lists each setting. These are sampled extrema and grid differences. There are no continuum error enclosures. Archived decimals are exact as strings only. Recompilation on another architecture need not give identical trajectories.

### Reproduction and verification receipts

From this directory with Python 3.10 or later, run

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B verify_bounce4.py
python3 -I -B mutate_bounce4.py
python3 -I -B run_r4.py
```

The optional `python3 -I -B replay.py C031_448 D031_448` builds C++17 in a temporary directory and writes new histories to `repeat/`. Use `list` for the plan or `all` for a long run. `symbolic_crosscheck.py` prints the separate symbolic and quadrature check. `initial.py` regenerates `surface.json` in the current directory, so run it in a fresh directory. These optional checks used SymPy 1.14.0 and mpmath 1.3.0.

The standard-library verifier checks rational jets, identities and counterexamples, recomputes decisions from the saved data, compares `witnesses.json` and `audit.json`, checks source pins and verifies the manifest. It uses unconditional exceptions and exact integers and fractions. General proofs are given above. Finite witnesses and record checks do not formalize the proofs or rerun the PDE.

The negative controls comprise 189 semantic and 11 integrity changes with 200 kills and zero survivors. They change certificate fields, decisions, bounds, extrema, JSON and manifest structure.

Semantic failures must occur for the intended reason independently of the final digest. Seventeen mutate formulas directly in a private in-memory copy of the Python verifier. They do not measure mutation coverage of the C++ source.

`R4.json` records CPython 3.14.8 verification under `-I -B`, `-I -O -B` and `-I -B -W error`. All exit zero with empty stderr and identical stdout. `SHA256SUMS` covers the delivered code, reports, registrations, provenance, certificates, receipts and histories. The manifest itself, original task brief and live session log are outside its scope. See `verification/AUDIT_LOG.md` for excluded observations.
