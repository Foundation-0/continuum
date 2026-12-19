# Analysis

Author: Ahraz Arifuddin

Three statements in this repository stop one step short of a decision. The
resistance Gram study checks the Sherman–Morrison update at a single contrast.
The Hagedorn study bounds a degree-12 partial sum and reports it as the full
coefficient (issue #25, item 3). The sign-flip study (PR #67) leaves 175 of 304
matrices unresolved between its two shifted tests. Each section below proves
what can be decided, gives the exact certificate, and names the hypothesis that
anything further would need. `verify.py` recomputes every number quoted here;
the section names in parentheses are the keys of `CERT.json`.

Novelty tags: **N0** means no prior-art search has been done beyond the sources
named; **N1** means the classical source is known and what is new here is the
exact certificate or its transfer to this repository.

## 1. Rank-one conductance gain

Fix a connected network with conductances $c_e>0$, terminals $s\ne t$ and an
edge $uw$. Let $v$ be the potential for unit current from $s$ to $t$, and put

$$R_0=v_s-v_t,\qquad R_{uw}=R_\mathrm{eff}(u,w),\qquad d=v_u-v_w .$$

Raising $c_{uw}$ by $\Delta c\ge 0$ is a rank-one change of the Laplacian, so
Sherman–Morrison gives

$$R(\Delta c)=R_0-\frac{\Delta c\,d^2}{1+\Delta c\,R_{uw}},\qquad
g=\frac{R_0-R}{R_0}=G\,\frac{\tau}{1+\tau},\quad \tau=\Delta c\,R_{uw},\quad
G=\frac{d^2}{R_0R_{uw}} .$$

On the conductance side the same update reads
$R_0/R-1=G\tau/(1+(1-G)\tau)$. Both are Möbius maps of the contrast, and
$G=1-R_\mathrm{short}/R_0$ is the gain at infinite contrast, which is the
shorted edge. (`rank_one_envelope`, 401 terminal/edge instances on the five
networks of `thomson-schur-resistance-gram`, five contrasts each.) **N1**:
Sherman–Morrison (1950) and Foster's sum rule (1948, rechecked here) are
classical.

### 1.1 What any passive network can produce

Write $\rho=R_{uw}/R_0$. Up to a common scaling of conductances the rank-one
data $(R_0,R_{uw},d)$ carry exactly two invariants, $(G,\rho)$.

**Theorem 1 (passive region).** For every connected network with positive
conductances:

1. $|d|\le\min(R_0,R_{uw})$, hence $G\le\min(\rho,1/\rho)$.
2. $G=1$ if and only if $\{u,w\}=\{s,t\}$, and then $\rho=1$.
3. With rational conductances, $G\rho=(d/R_0)^2$ is the square of a rational.

*Proof.* With unit current from $s$ to $t$ every interior potential is an
average of its neighbours, so all potentials lie in $[v_t,v_s]$ and
$|d|\le R_0$. Reciprocity ($d$ is also the $s$–$t$ voltage when unit current
enters at $u$ and leaves at $w$) gives $|d|\le R_{uw}$. If $|d|=R_0$ then
$v_u=v_s$ and $v_w=v_t$; by the strong maximum principle a non-terminal vertex
at the extreme value lies in a piece attached to that terminal alone, and the
edge $uw$ would then join a vertex at $v_s$ to one at $v_s$, forcing $d=0$,
unless $u=s$ and $w=t$. Item 3 is immediate because $v$ is rational. $\square$

The bound $G\le\rho$ can be attained away from the terminal edge: on the path
$s$–$u$–$w$–$t$ the whole current crosses $uw$, so $d=R_{uw}$ and $G=\rho$
(`boundary_G_eq_rho_path`). The signed-conductance control (Wheatstone bridge
with $c_{02}=-11$) has $\min R_\mathrm{eff}=-60/413$, and 19 of its instances
fall outside the region, so the region is a statement about passivity rather
than about the algebra of the update (`signed_conductance_null`).

**Theorem 2 (three vertices are universal for one edge).** A rational pair
$(G,\rho)$ with $0<G$ is produced by some passive rational network on a
non-terminal edge if and only if $G\le\rho$, $G\rho<1$ and $G\rho$ is a rational
square. Every such pair is produced by the triangle on $(s,t,m)$, probed on
$sm$, with

$$c_{st}=\frac1p-1,\qquad c_{sm}=\frac1q-1,\qquad c_{tm}=1,\qquad
q=\sqrt{G\rho},\ p=G/q .$$

*Proof.* Necessity is Theorem 1 together with the strict inequality
$G<1/\rho$ away from the terminal edge. For the triangle with
$c_{st}=\alpha$, $c_{sm}=\beta$, $c_{tm}=\gamma$ one computes
$d=\gamma/S$, $R_{st}=(\beta+\gamma)/S$, $R_{sm}=(\alpha+\gamma)/S$ with
$S=\alpha\beta+\beta\gamma+\gamma\alpha$, hence

$$G=\frac{\gamma}{\alpha+\gamma}\cdot\frac{\gamma}{\beta+\gamma}=pq,\qquad
\rho=\frac{\alpha+\gamma}{\beta+\gamma}=\frac qp .$$

So $p=\sqrt{G/\rho}\in(0,1]$ and $q=\sqrt{G\rho}\in(0,1)$ are rational exactly
when $G\rho$ is a rational square, and the displayed conductances are
nonnegative with $c_{sm}>0$. $\square$

On the Wheatstone bridge with terminals $0,1$ and edge $12$,
$G=27889/38773=167^2/(191\cdot203)$ and $\rho=191/203$; the pair is realized by the triangle $(c_{st},c_{sm},c_{tm})=(24,36,167)$. A pair
such as $(G,\rho)=(1/2,1)$ is out of reach of every rational network, of any
size, because $1/2$ is not a square; a real-conductance triangle realizes it.
Any rational $G\in(0,1)$ alone is realized by the path $s$–$m$–$t$ with
$c_{sm}=1-G$, $c_{tm}=G$.

The only thing a triangle cannot do is put the probed edge away from both
terminals. For that the four-cycle $s$–$u$–$w$–$t$–$s$ with

$$c_{su}=c_{wt}=1,\qquad c_{uw}=\frac{1-r}{2r},\qquad c_{ts}=\frac{1-\sigma}{2\sigma},
\qquad r=\sqrt{G\rho},\ \sigma=G/r,$$

produces every pair with $G<\rho$, $G\rho<1$, $G\rho$ a rational square: by the
symmetry exchanging $s\leftrightarrow t$, $u\leftrightarrow w$ one finds
$G=1/(EF)$ and $\rho=F/E$ with $E=1+2c_{uw}$, $F=1+2c_{ts}$. The witness
becomes $(1, 18/167, 1, 12/167)$. All 365 non-terminal repository pairs are
reproduced on both shapes, and a rational grid of 6,165 pairs is sorted into
139 realized, 5,929 refused for the square condition and 97 refused for the
region (`rank_one_realizability`). **N0** for Theorem 2.

### 1.2 Three observations

**Theorem 3 (identification and consistency).** Suppose the gain is observed
at known contrasts $a_i>0$, so $g_i=G\sigma a_i/(1+\sigma a_i)$ with unknown
$G$ and $\sigma=R_{uw}$, and $d\ne0$.

1. Two observations determine
   $$G=\frac{g_1g_2(a_1-a_2)}{a_1g_2-a_2g_1},\qquad
   \sigma=\frac{a_1g_2-a_2g_1}{a_1a_2(g_1-g_2)} .$$
2. A third observation is consistent with the same edge if and only if
   $$\det\begin{pmatrix}a_1g_1&g_1&a_1\\a_2g_2&g_2&a_2\\a_3g_3&g_3&a_3\end{pmatrix}=0,$$
   equivalently the cross-ratios agree,
   $\mathrm{CR}(0,a_1;a_2,a_3)=\mathrm{CR}(0,g_1;g_2,g_3)$.
3. If $d=0$ every gain vanishes, $G=0$, and $\sigma$ is not identified.

*Proof.* $1/g=1/G+(1/(G\sigma))(1/a)$ is affine in $1/a$, which gives item 1
from two points and item 2 as collinearity of $(1/a_i,1/g_i)$, the determinant
after clearing denominators. The gain is a Möbius map fixing $0$, so it
preserves the cross-ratio with $0$; conversely the Möbius map through
$(0,a_1,a_2)\mapsto(0,g_1,g_2)$ is of the stated form whenever it is not
constant. In terms of raw resistances, $R_i(1+R_{uw}a_i)=R_0+Ka_i$ is linear in
$(R_0,R_{uw},K)$ and its determinant vanishes on model data exactly when $d=0$.
$\square$

A consistent triple comes from a passive network if and only if additionally
$0<G<1$ and $\sigma>0$, and then Theorem 2 decides whether the pair
$(G,\sigma/R_0)$ needs anything beyond a triangle. All 401 instances are
identified, and all 401 third observations perturbed by $10^{-6}$ are rejected
(`three_observation_identifiability`). **N0**.

### 1.3 Bundles: where three vertices fail

The graph-rayleigh package in math0 proves that for a bundle $H$ of added
edges, observations $A,B,D$ at scales 0 and 1 confine the gain $F$ at contrast
$t=n/m$ to $[L/X,\,U/Y]$, that four vertices realize every point, and that three
sometimes fail. The rank-one case above is the degenerate end of that theorem:
for a single added edge $AD=B^2$, $FX=L$, the interval has zero width, and
$F/m$ equals the Sherman–Morrison conductance gain (`single_edge_bundle_link`,
72 cases).

The failure of three vertices is exact. The math0 defect identity
$U-FY=\det\mathrm{Gram}(p-r,\;q-p)$ in the energy form of $mG+nH$ holds on all
24 test bundles here. Both vectors vanish on the pinned terminals, so with one
free vertex they are parallel and

$$FY=U\quad\text{on every network with at most one free vertex.}$$

This holds on all 2,304 enumerated three-vertex bundles. For
$(A,B,D)=(5,2,1)$ at $t=2$ the interval is $[8/3,\,14/5]$ of width $2/15$. The
math0 four-vertex construction with $k=1/8$ has conductances
$(225/64;\ 225/56,\ 1/8,\ 6/7)$ on $(21;\ 02,\ 01,\ 03)$ and realizes
$F=62/23$ in the interior. No network with three vertices realizes it at any
common scale, since there $F$ is forced to $14/5$ (`bundle_three_vs_four`).
**N1**: the theorem is in math0; the separating instance and the
one-free-vertex reading are the additions.

## 2. Hagedorn point and the degree-12 tail

### 2.1 Why $y_H=2-\sqrt3$ is a unit

With $y=\sqrt x$ the single-letter function of the study is
$z=N/D$, $D=(1-y^2)^3$, made of six scalars $6(y^2+y^4)$, the vector
$6y^4-2y^6$ and fermions $16y^3$. Under $y\mapsto1/y$ the denominator is odd
($y^6D(1/y)=-D(y)$), the scalar and fermion numerators are palindromic, so
those letters are odd, and the vector satisfies $z_V(y)+z_V(1/y)=2$. Hence

$$z(y)+z(1/y)=2 .$$

The Hagedorn level $z=1$ is exactly the fixed level of the reflection
$z\mapsto2-z$, so the Hagedorn polynomial is palindromic, and it factors as

$$D-N=(y+1)^4\,(y^2-4y+1).$$

Its roots pair as $y\leftrightarrow1/y$; the quadratic factor is monic with
constant term 1, so $y_H=2-\sqrt3$ and its mirror root $1/y_H=2+\sqrt3$ are
Galois conjugate units of norm 1, and $y_H$ is the inverse of the fundamental
unit of $\mathbb Z[\sqrt3]$. The study's cubic $(1-y)^3-2y^2(3-y)$ is
$(y+1)(y^2-4y+1)$, the same locus with three copies of the reflection-fixed
point $y=-1$ removed. Since $2y_H/(1-y_H^2)=1/\sqrt3$, $y_H=\tan(\pi/12)$.
Powers obey the Pell and Chebyshev recurrences $y_H^k=A_k-B_k\sqrt3$,
$A_k^2-3B_k^2=1$, $A_{k+1}=4A_k-A_{k-1}$, which give the exact brackets
$3B_k/A_k<\sqrt3<A_k/B_k$ used for every decimal below (`hagedorn_unit`,
`pell_brackets`). **N1**: Hagedorn (1965) for the transition, Sundborg (2000) and
Aharony–Marsano–Minwalla–Papadodimas–Van Raamsdonk (2004) for
$x_H=7-4\sqrt3$; the reflection identity is the classical $x\mapsto1/x$
symmetry of free-field characters, written here as the reason for the unit.

### 2.2 What the coefficients through $y^{12}$ decide

The seven coefficients $a_6,\dots,a_{12}$ of $q_{4a}$ give the exact prefix

$$P_{12}(y_H)=-\frac{2479248084397}{8}+\frac{1610318867525}{9}\sqrt3
=-0.72764647\ldots,$$

and the verifier reproduces the study's bracket strings at
$y\in[267949/10^6,\,5359/20000]$ bit for bit. The coefficients have no known
generating function (they come from fourth-order perturbation theory), so the
honest result is a list of what each hypothesis buys.

- **Unconditionally, nothing.** $a_{13}=-10^6$ puts the value below $-74/100$,
  $a_{13}=+10^6$ above $-72/100$. The study's claim
  $q_{4a}(y_H)\in(-0.74,-0.72)$ is not a consequence of its data.
- **Sign.** If $a_n\le0$ for $n\ge13$ (all seven known coefficients are
  negative) then $q_{4a}(y_H)\le P_{12}<-72/100$ exactly.
- **Ratio.** The observed ratios $a_{n+1}/a_n$ decrease strictly, ending at
  $r=a_{12}/a_{11}=5104045/3186624$. If $|a_{n+1}|\le r|a_n|$ for $n\ge12$, the
  tail is at most $|a_{12}|y_H^{12}\,ry_H/(1-ry_H)<0.0073004$, and

  $$q_{4a}(y_H)\in[-0.73494685,\,-0.72764647],$$

  inside $(-0.74,-0.72)$ by an exact sign test in $\mathbb Q(\sqrt3)$. The
  certificate survives any uniform ratio below the exact critical value
  $\rho^*\in\mathbb Q(\sqrt3)$, $\rho^*>2.0896$.
- **Polynomial growth.** If $|a_n|\le Cn^5$ for $n\ge13$, the Eulerian closed
  form $\sum n^5y^n=y(1+26y+66y^2+26y^3+y^4)/(1-y)^6$ gives the tail exactly, and
  the interval holds for every $C$ below $C^*>0.5596$. The observed
  $|a_n|/n^5$ increases to $0.2849$ at $n=12$.

The source's quoted full value $-0.7340(1)$ lies inside the ratio bracket
(`hagedorn_tail`). So the issue's item 3 resolves as follows: the interval is
correct under either of two stated growth hypotheses with margins of roughly
$1.3\times$ and $2\times$, and it is not certified by the data alone. **N0**.

## 3. Deciding a sign from $(B,\rho)$

PR #67 stores an exact matrix $B$ and an upward bound $\rho\ge\|B-H\|_F$ for the
unknown model matrix $H$, then tests $B-\rho I\succ0$ (proves $H\succ0$) and
$B+\rho I\not\succ0$ (proves $H\not\succ0$). The question is what $(B,\rho)$
can decide at all.

**Theorem 4 (Frobenius enclosure).** Let $\mathcal B=\{H=H^\top:\|H-B\|_F\le\rho\}$
with $\rho>0$, and let $\lambda_i$ be the eigenvalues of $B$.

1. $\mathcal B$ lies in the positive definite cone if and only if
   $\lambda_{\min}(B)>\rho$, that is $B-\rho I\succ0$.
2. $\mathcal B$ contains no positive definite matrix if and only if
   $\sum_{\lambda_i<0}\lambda_i^2\ge\rho^2$.
3. Otherwise $\mathcal B$ contains both, and no procedure that sees only
   $(B,\rho)$ can decide the sign of $H$.

*Proof.* Item 1 is Weyl's inequality one way and $B-\lambda_{\min}qq^\top$ the
other. For item 2 the Frobenius-nearest positive semidefinite matrix is $B$
with its negative eigenvalues set to zero, at distance
$(\sum_{\lambda_i<0}\lambda_i^2)^{1/2}$ (Higham 1988); it is unique and
singular, so the open cone is reached inside the closed ball exactly when that
distance is below $\rho$. In item 3, $B$ with $\lambda_{\min}$ replaced by $0$
and $B$ with its spectrum clipped below at a small $\varepsilon>0$ are explicit
witnesses of both signs. $\square$

The repository's PD test is therefore already sharp. Its non-PD test is
equivalent to item 2 when $B$ has at most one negative eigenvalue, which is
the regime the PR uses (the determinant proxy is justified there for the same
reason), and strictly weaker otherwise. The smallest gap is the spectrum
$(-4/5,-3/5)$ with $\rho=1$: $B+I\succ0$, so the guard abstains, yet
$(4/5)^2+(3/5)^2=1$ certifies that no matrix in the ball is positive definite.
Over 100 exact cases built from rational rotations (a Pythagorean $2\times2$
and a Cayley $3\times3$), the theorem gives 7 certified PD, 46 certified non-PD
and 47 forced abstentions. The PD guard matches item 1 in every case, the
non-PD guard is never wrong, and it abstains on 2 decidable cases, both with
two negative eigenvalues. For general rational $2\times2$ matrices the whole
decision is rational: the inertia comes from Schur-complement pivots, and when
$n_-=2$ the sum is $\operatorname{tr}B^2$ (`inertia_enclosure`). **N1**: Weyl and
Higham are classical; the sharpness statement for this guard pair and the
forced-abstention certificate are the contribution.

A consequence worth stating plainly is that the 175 unresolved matrices of the
PR split into two kinds. Those with two or more negative stored eigenvalues may
be decidable by item 2 from data already in hand. The rest are undecidable
from $(B,\rho)$, and the exact fallback that resolved them used the exact model
$H$, which is information beyond the enclosure.

## Scope

All arithmetic is exact over $\mathbb Z$, $\mathbb Q$ and $\mathbb Q(\sqrt3)$.
No floating point value enters any check, and decimals are printed from Pell
brackets. Nothing here re-derives the perturbative coefficients of $q_{4a}$;
the tail results are conditional on the hypotheses named. Theorem 4 is about
Frobenius balls, and a spectral-norm enclosure would change item 2 to
$\lambda_{\min}(B)\le-\rho$.

## References

- R. M. Foster, The average impedance of an electrical network, Reissner
  anniversary volume (1948).
- J. Sherman and W. J. Morrison, Adjustment of an inverse matrix corresponding
  to a change in one element of a given matrix, Ann. Math. Statist. 21 (1950).
- R. Hagedorn, Statistical thermodynamics of strong interactions at high
  energies, Nuovo Cimento Suppl. 3 (1965).
- B. Sundborg, The Hagedorn transition, deconfinement and N=4 SYM theory,
  Nucl. Phys. B 573 (2000).
- O. Aharony, J. Marsano, S. Minwalla, K. Papadodimas and M. Van Raamsdonk, The
  Hagedorn/deconfinement phase transition in weakly coupled large N gauge
  theories, Adv. Theor. Math. Phys. 8 (2004).
- N. J. Higham, Computing a nearest symmetric positive semidefinite matrix,
  Linear Algebra Appl. 103 (1988).
- math0, `packages/graph-rayleigh-lean` (bundle interval, defect identity,
  four-vertex construction).
