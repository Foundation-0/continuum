# Interval Krawczyk & Matrix Cross-Diffusion Certificates

Self-contained, CPU-only study (`studies/krawczyk-matrix-diffusion-certificates/`) providing exact rational arithmetic certificates for two distinct continuity results: interval Krawczyk interior-inclusion proofs for nonlinear transport and fold systems, and a complete Routh–Hurwitz dispersion analysis for two-channel reaction–diffusion Turing instability.

All arithmetic uses Python `fractions.Fraction` over $\mathbb{Q}$; no floats appear anywhere. Both verifiers contain zero AST `Assert` nodes — every check runs through an explicit `require` that raises `ArithmeticError` on failure and increments a counter, so the final check count is printed and auditable.

## Certificate A: Interval Krawczyk Interior Inclusions

[`verify_krawczyk_interior_certificates.py`](verify_krawczyk_interior_certificates.py) — 180 exact checks.

Certificate A is an independent exact replay of results already on main. The modal pencil, the seven-coordinate pocket, the step repair and the fold loads come from [exact-torax-transport-boxes](../exact-torax-transport-boxes/BOXES.md), with the fold systems in [FOLDS.md](../exact-torax-transport-boxes/FOLDS.md) and the step threshold in [THRESHOLD.md](../exact-torax-transport-boxes/THRESHOLD.md). The PT dimer grid minima and the EP2 system come from [exact-box-krawczyk-compiler](../exact-box-krawczyk-compiler/README.md). This study recomputes those values with its own interval code and imports nothing from either study.

A frozen finite-volume modal pencil in physical units is replayed with exact interval arithmetic. Grid samples pass at the raw step $h = 3/4$, but full-domain safety is false there, as shown in exact-torax-transport-boxes and replayed here; the repaired step $h = 64/231$ certifies $\rho < 31/32$ across both entire closed domains. The verifier proves:

- **Seven-dimensional interior pockets.** For grids $n \in \{16, 32, 64\}$ the grid points are stable throughout the five-rate box. Separately, a full seven-parameter tick neighbourhood around each of the two peaks between grid points is certified strictly unstable (five rates plus two spatial coordinates), using endpoint eigenvalue monotonicity rather than dependency-inflated determinant intervals.
- **Flip boundary transversality.** On each peak's centre-line, the boundary where $p(-1) = 0$ is localised by bracket search and certified by a Krawczyk step; the transversal derivative is strictly positive, confirming an interior flip.
- **Fold loads.** The nonlinear flux $q(g) = g\left(1 + \frac{25}{3(1+g^2)}\right)$ has critical loads $S = 16/3$ (lower fold, a double root at $g=2$) and $S = 7\sqrt{7/3}/2$ (upper fold). Augmented systems pairing $q(g) - S = 0$ with $q'(g) = 0$ are certified at both folds, including a clipped-branch variant with a generalised segment Jacobian split at $g=2$. A singular fixed-load profile persists at the fold — the Krawczyk operator correctly returns "singular preconditioner" rather than promoting it to a certificate.
- **PT-symmetric dimer.** Exact Hermite sign on discrete grids, a negative rectangle enclosure, a certified circle-section root, and an augmented exceptional-point (EP2) system with contraction norm $8/65$.
- **Rejection controls.** Boundary contact, singular preconditioners, off-centre folds, and large boxes all correctly return "inconclusive" or "singular preconditioner" — the verifier cannot be fooled into certifying a non-contractive or non-inclusive image.

### Hand argument: why two extremal pencils bound the box

The pocket and closed-domain checks evaluate only two extremal pencils, so they rest on a monotonicity argument that the verifier does not check. The argument is as follows. The spatial modes are $k \in \{0, 1, 3\}$, the eigenvalues of the three-cell Laplacian with eigenvectors $(1,1,1)$, $(1,0,-1)$ and $(1,-2,1)$, as defined in [BOXES.md](../exact-torax-transport-boxes/BOXES.md). For mode $k$ the loss matrix is $A_k = \begin{pmatrix} u & -\gamma \\ -2\gamma & v \end{pmatrix}$ with $u = 1/8 + k(\nu_e + b) + \gamma$ and $v = 1/8 + k(\nu_i + b) + 2\gamma$. With $W = \operatorname{diag}(2, 1)$, the product $W A_k$ is symmetric, and the quadratic form splits as $2(1/8 + k(\nu_e + b)) z_e^2 + (1/8 + k(\nu_i + b)) z_i^2 + 2\gamma (z_e - z_i)^2$. Each rate therefore adds a positive semidefinite term, so by the min-max principle both ordered eigenvalues of $A_k$ increase weakly with each rate. The multiplier $f(\lambda) = (1 - (1 - \theta) h \lambda) / (1 + \theta h \lambda)$ decreases in $\lambda$ and increases in $\theta$. Low rates with high $\theta$ thus bound every multiplier from above, and high rates with low $\theta$ bound every multiplier from below. Those are the two extremal pencils the code checks exactly.

The coefficient $2$ in the explicit-side diagonal check is not a fourth mode. It is the middle cell's Laplacian diagonal entry, so the diagonal of the matrix built with coefficient $2$ gives the largest diagonal entries of the full loss matrix. That check tests nonnegativity of the explicit-side diagonal in the original coordinates. The spectral checks use modes $0$, $1$ and $3$.

## Certificate B: Matrix & Cross-Diffusion Turing Instability

[`verify_matrix_cross_diffusion_turing.py`](verify_matrix_cross_diffusion_turing.py) — 5,647 exact checks.

For a real $2\times 2$ reaction matrix $J$ with $\operatorname{tr}(J) < 0$ and $\det(J) > 0$, and diffusion $D$ with $\operatorname{tr}(D) > 0$ and $\det(D) > 0$, write $\det(J - qD) = Aq^2 - Bq + C$. Since $\operatorname{tr}(J - qD) < 0$ for all $q \ge 0$, a strictly growing real mode exists for some $q > 0$ exactly when $B > 0$ and $B^2 > 4AC$; the unstable band is $\left(\frac{B - \sqrt{B^2-4AC}}{2A}, \frac{B + \sqrt{B^2-4AC}}{2A}\right)$. Equality is marginal, not strict growth. The following general diagonal formula is a hand derivation; the verifier checks it on finitely many cases.

- **Sharp diagonal threshold (hand argument with finite computational checks).** For diagonal $D = \operatorname{diag}(d_1, d_2)$ with $J_{11} = a > 0$, $J_{22} < 0$, the sharp threshold for $\rho = d_2/d_1$ is $\rho_* = \left(\sqrt{\det J} + \sqrt{-J_{12}J_{21}}\right)^2 / a^2$. For the tested $J = \begin{pmatrix} 2 & 1 \\ -7 & -3 \end{pmatrix}$ this expands to $2 + \sqrt{7}/2$, bracketed in $(33/10, 10/3)$ by sign-guarded rational inequalities that never take a square root. A separate rational equality case $J = \begin{pmatrix} 1 & 1 \\ -4 & -3 \end{pmatrix}$, $D = \operatorname{diag}(1, 9)$ gives $\rho_* = 9$ exactly, where the band collapses to a single marginal point. 2,595 exact ratio cases cross-check three formulations of the threshold. To derive the formula, put $d=J_{22}<0$ and note $B=d_1(a\rho+d)$, $A=d_1^2\rho$, $C=\det J$. Instability is equivalent to $a\rho+d>2\sqrt{\rho\det J}$. For $x=\sqrt\rho>0$, solve $ax^2-2\sqrt{\det J}\,x+d>0$. Since $a>0$, $d<0$, only the positive root determines the threshold; its discriminant term uses $\det J-ad=-J_{12}J_{21}$. Squaring that root gives the displayed formula. This algebra is not a universal machine proof.
- **Equal-diagonal cross-diffusion.** Symmetric ($D_{12} = D_{21} = 1/2$) and skew ($D_{12} = -D_{21} = 1/2$) cross-diffusion matrices with unit diagonal both exhibit Turing instability bands, certified by the full Hurwitz mode oracle. A weak symmetric perturbation ($D_{12} = D_{21} = 1/10$) that does not commute with $J$ is correctly rejected — noncommutation alone is insufficient.
- **General-$n$ Hurwitz oracle.** A Faddeev–LeVerrier characteristic polynomial over $\mathbb{Q}$ feeds an exact Routh–Hurwitz test extended to singular and imaginary-axis cases via an infinitesimal $\epsilon$-shift. The $n=3$ (stationary crossing plus decaying channel) and $n=4$ (genuine oscillatory instability from complexification) cases are classified at every sample mode, and symbolic-in-$q$ Hurwitz band polynomials interpolated at integer nodes agree with direct classification at every test point. The oscillatory $n=4$ case kills a trace/determinant false-safe: both $\operatorname{tr} < 0$ and $\det > 0$ hold while a complex conjugate pair has strictly positive real part.
- **Negative controls.** Scalar equal diffusion (always stable), degenerate diffusion (half-line band), anti-diffusion (positive trace grows despite positive determinant), reversed diffusion ordering (negative $B$ rejects), and degenerate Hurwitz polynomials (repeated, zero, and pure-imaginary roots) are all classified correctly.

## Reproduction

```bash
cd studies/krawczyk-matrix-diffusion-certificates
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 ${flags} verify_krawczyk_interior_certificates.py
  python3 ${flags} verify_matrix_cross_diffusion_turing.py
done
```

All three flag configurations exit $0$ with byte-identical stdout for each script. The path-scoped workflow `.github/workflows/verify-krawczyk-matrix-diffusion-certificates.yml` runs the same loop on Python 3.11, 3.12 and 3.13, compares the three outputs byte for byte per script, and checks the SHA-256 values below against the files.

SHA-256:

- `verify_krawczyk_interior_certificates.py`: `421f08b860597fa47974ac2e27dc872f472c45282fb9c0961a8fdbcc9c5fba1b`
- `verify_matrix_cross_diffusion_turing.py`: `fd127d4bb9d772d455ff8d91170d32f337c33845718d8a566644885346ef2942`

## Scope

These are computational certificates for the specific models, parameters, and boxes encoded in the verifiers. They are not unrestricted global theorems. Certificate A applies to the frozen finite-volume pencil and flux law as stated; Certificate B applies to the $2\times 2$ and block-structured $n \in \{3,4\}$ systems tested. Spatial boundary conditions restrict which discrete $q$ values are physically available; the verifiers classify all $q \ge 0$ and leave mode availability to the practitioner.
