# Family 388 · Stage A operator estimates

The paths below are relative to `refs/openai_dec31_preprints/` from `openai/math`. The line ranges refer to raw TeX. The excerpts preserve the source notation, which changes between papers. These are statements and proof steps in the manuscripts. None supplies validated interval data for a finite matrix here.

## I · What remains after removing one mode

`Robust-blowup-in-unforced-3D-Navier-Stokes-I-Vorticity-preparation-by-potential-flows-December-28-2026/build/main.tex:16527-16555,16562-16600,16618-16634`

For the affine sink with $0<q<1/8$, the readout satisfies $\ell(e)=1$ and $\ell(e'(1))<-1$. In the weighted essential supremum norm with $w=(1+|x|)^6$ or $w=\exp(|x|)$, the operator is within $Cq$ of $\beta e(t)\ell$ for $|\beta|\le4$ and heat times near one. 

At $t=1$, for sufficiently small $q$ and $1/3\le |\beta|\le2$, the paper separates the simple eigenvalue near $\beta$ from the residual spectrum.
Lines 16583-16584 give

```tex
 \|A_\beta^j-\lambda(\beta)^j\Pi_\beta\|_{w\to w}
 \le C(1/5)^j\qquad(j\ge0).
```

The proof separates disks of radii $1/5$ about zero and $1/12$ about $\beta$ via the rank-one resolvent. Retaining the simple mode changes the estimate. For a ball cut of radius $B\ge2$, fixed real $0\le\beta\le\beta_*+\delta$ with $\lambda(\beta_*)=1$ and small $\delta\ge0$, each step may have weighted operator error at most $\varepsilon$. 

The stated bound becomes $C\exp(Cj(\delta+\varepsilon+e^{-cB^2}))$.
Arbitrary switching of the gain falls outside that statement.

## II · Radial attenuation and the sign of the guard

`Robust-blowup-in-unforced-3D-Navier-Stokes-II-Harmonic-fields-generated-by-vortex-layers-December-28-2026/build/main.tex:810-815,854-870,14829-14848`

For $l=|m|$, $s>0$, set $S=\sqrt{l^2+s^2}$ and $P_l=sI_l'(s)/I_l(s)$. Lines 858-860 give

```tex
       S-1<P_l<S,\qquad
       \frac{I_l(sr)}{I_l(s)}\le 2e^{-(1-r)S/2}
                          \quad (0\le r\le1).
```

The first-contact signs follow from $sP_l'=S^2-P_l^2$. At the upper boundary $s(P_l-S)'=-s^2/S$, at the lower boundary $s(P_l-S+1)'=S-1+l^2/S>0$ since contact would require $S>1$. Integration from $(1+r)/2$ to one explains the half-width.

A separate geometric estimate uses *leading effective* streams chosen with common highest term and physical time orientation. On $z_c(a)=\sqrt{a/c+Z^2}$, $a\ge0$, $c$ in a chosen closed subinterval of $(c_1,c_2)$ and $Z_0\le Z\le4Z_0$ for fixed large $Z_0$, the total derivative $d\Psi(a,z_c(a))/da$ is at most $-c_*(1+\sqrt a)^{b-2}$ with $c_*>0$. It measures the rate of $z-z_c(a)$ on the surface.

## III · Which transpose produces a loss

`Robust-blowup-in-unforced-3D-Navier-Stokes-III-Pressure-feedback-in-a-viscous-shear-flow-December-28-2026/build/main.tex:12472-12486,12749-12796`

In the encounter circle space $L^2(d\phi;\mathbb C^3)$ the label subspace $\mathcal G$ has mode $q$ parallel to $\rho\,dz+qk$, with $\rho=\xi\ell$. The decomposition requires $F^tp\in\mathcal G$, $F^{-1}(m-p)\perp\mathcal G$. With real reference $F_0$, put $U=FF_0^{-1}$, $\mathcal H=F_0^{-t}\mathcal G$ and $w=U^tp$. Line 12782 reads

```tex
                 \Pi_{\mathcal H} U^{-1}U^{-t}w=\Pi_{\mathcal H} U^{-1}m.
```

On strip level one the isolated increment has $A_s^2=0$ and $\|A_s\|\le(1+o(1))G_p$, with a fixed margin below one on $|h|G_p$. Taking $F_0$ at real time gives $U^{-1}=I-ihA_s+o(1)$. The ordinary transpose gives a **negative** quadratic term. Lines 12786-12791 identify the Hermitian part as $I-h^2A_s A_s^t+o(1)$ there, with $U^{-1}=I+o(1)$ elsewhere. 

The positive lower bound survives orthogonal compression.
Replacing transpose by complex adjoint would change the calculation. In a finite analogue a norm bound on the remainder must be provided separately.

## IV · Neutral cycle and exterior vorticity

`Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/build/main.tex:7463-7486,7505-7518,16998-17012,17048-17073`

The fixed-gain calibrated cycle scales all heat times by $1+\zeta$ and has $\lambda(0)=1$, $|\lambda'(0)|\ge c>0$. 

For its powers with a cut in each cycle the contour remainder is $O(2^{-L_{\rm w}})$ on a shrunk disk.
For the passive wash with **only the final register cut**, lines 7476-7483 instead give $\mathcal A(\zeta)=\lambda(\zeta)^{L_{\rm w}}Q(\zeta)+O(T^{-c_1})$, $c_1>0$, in operator norm for value and first derivative at zero.

For the exterior estimate, $\rho$ rises from zero to one across a buffered shell, with gradient and Laplacian supremum norms summing to at most $P$ and $\int\|(\partial_t+av\cdot\nabla)\rho\|_\infty\,dt<1/4$ in synchronized time. With diffusivity $aV^{-2}$ the scalar term for $e^{\lambda\rho}w$ is given on lines 17054-17055.

```tex
 \lambda(\partial_t+a v\cdot\nabla)\rho
 +a V^{-2}(\lambda^2|\nabla\rho|^2-\lambda\Delta\rho).
```

With integrated stretching bounded by $P$, $\lambda=V^{1/5}$ and the paper's scale choices, weighted growth is at most $\exp(P+\lambda/4+PV^{-2}(\lambda^2+\lambda))\le e^{\lambda/2}$. For a compact start of polynomial weighted size, removal of the weight at $\rho=1$ yields $e^{-c\lambda}$.

## V · The high-frequency remainder and the return

`Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/build/main.tex:873-894,906-923,931-934,949-954,990-991,1014-1045,1927-1967`

The one-wave argument takes perpendicular unit vectors $n,e$, integer $k\ge4$, bounded $0\le c\le C$ and solenoidal velocity and real amplitude continuous in every Sobolev norm over a compact parameter family, with $c$ continuous too. 

For sufficiently large $N$, write $\varepsilon=N^{-1}$, $D=\varepsilon\nabla_x+n\partial_\theta$, $Z=V-\overline V$, $\ell=k+1$, $m=2k+3$ in the lifted problem.
The norms are product Sobolev norms with normalized circle measure. Lines 1029-1030 give

```tex
 \|DZ\|_\ell^2\ge \tfrac14\|Z\|_\ell^2
                 -C_m\varepsilon^{2(m-\ell)} .
```

For $j\ne0$, $\varepsilon|\xi|\le1/2$ ensures $|\varepsilon\xi+jn|\ge1/2$. Beyond that region the symbol can vanish. The error comes from the uniform $H^m$ control there. The energy inequality has $C_\ell\|V\|_\ell^2\|Z\|_\ell^2$ on the right. The integrated coefficient is bounded independently of $N$, giving decay $e^{-R/8}$ in the norm plus an $O(\varepsilon^{m-\ell})$ loss at the final lifted time $R$.

Separately, given a returning state $Y_0$ fixed by $G=g^{-1}\cdot F_D$ (here $D$ denotes the return period), the argument for $M=DG(Y_0)$ uses a compact perturbation of a heat part of norm at most $e^{-D/4}$. 

The Riesz projection selects modulus **at least** one, including neutral modes.
The complement has exponentially decaying powers, with at most polynomial growth of inverse powers on the selected finite-dimensional space. The estimate supplies neither an explicit rank nor a numerical gap for a given truncation.

**NO_FORCED_LINK.** The finite problems can retain a compression, a weighted energy or a projection while discarding the hypotheses that justify it in a particular flow. To transfer an estimate one would still need an identified operator and norm, quantitative errors on the omitted directions, and control through the required evolution and limiting process.

### What a finite computation certifies in III

`Robust-blowup-in-unforced-3D-Navier-Stokes-III-Pressure-feedback-in-a-viscous-shear-flow-December-28-2026/build/main.tex:3093-3146`

The source evaluates integer columns at $(1,i,j)$ with $i,j\ge0$, $i+j\le D$ in increasing lexicographic order. It eliminates by normalized rows in insertion order, accumulating the pivot product modulo $10007$. The last three columns here give the column count, accepted row count and determinant residue.

```tex
 \text{cubic} &7&40&36&4785\\
 \text{two quadratic gates} &12&300&88&2802\\
 \text{direct and two quadratic gates} &12&324&90&5721
```

Each reported nonzero residue implies a rational **lower** rank bound, in acceptance and pivot order. The table is transcribed from lines 3135-3137. The independent audit reruns the computation. A real singular-value gap does not follow from the residues alone.
