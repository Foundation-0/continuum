# Directional damping and symplectic integration

This study compares momentum choices in a quadratic valley and energy laws for
a harmonic oscillator. Lean checks 101 public theorems using only Init. The
Python verifier evaluates separate rational examples and writes a reproducible
certificate.

## Directional friction

Write $u=\alpha \lambda$, $b=\beta$, and $t=1-u+b$. The companion matrix and polynomial are

$$
M=\begin{pmatrix}t&-b\\1&0\end{pmatrix},\qquad
P(z)=z^2-tz+b.
$$

Acting on $(x_n,x_{n-1})$ gives $(t x_n-b x_{n-1},x_n)$. The determinant
is $b$. The strict Jury test requires $P(1)>0$, $P(-1)>0$, and $|b|<1$.
Since the endpoints are $u$ and $2(1+b)-u$, the envelope is precisely
$b<1$ and $0<u<2(1+b)$. The latter bounds imply $b>-1$.
The proofs `realJury` and `complexJury` establish equivalence to open-disk
membership given two real roots or a nonreal conjugate pair. Root existence
over a splitting field is outside the formalization.

Take $u_{\perp}=1$ and $u_{\parallel}=s^2$ with $0<s<1$. At transverse momentum zero
the next position vanishes for every history. The state becomes $(0,x_n)$
and vanishes after the second step. Longitudinally, $r=1-s$ and $B=r^2$
give $P(z)=(z-r)^2$. For any scalar $b$, $P(r)=s(b-B)$.
Both roots strictly inside radius $r$ would require $P(r)>0$ and $b<B$,
which are incompatible. The positive critical momentum cannot also give
transverse annihilation for every history.

### A strict comparison for every scalar momentum

Let $d=1-s^2$. Start at positions $(B,d)$ with previous positions $(B+d,0)$.
The directional pair $(B,0)$ gives zero next position. Every isotropic
choice $(b,b)$ gives $(x,y)=(d(B-b),db)$, hence

$$
2(x^2+y^2)=(dB)^2+(x-y)^2\ge (dB)^2>0.
$$

Equality in the lower bound occurs at $b=B/2$. The Lean proofs
`isotropicSum`, `normBound`, and `strictNorm` give the fixed sum, square
identity, and strict positivity. This comparison concerns the first position
update, so it applies to any scalar schedule's first choice. It makes no
claim of strict improvement for every history or every horizon. In particular,
$b=B$ gives transverse polynomial $z^2-Bz+B$ with conjugate roots of modulus
$r$, tying the maximum spectral radius. The 25-step ratios in the certificate
use equal current and previous positions $(1,1)$ and specific baselines.

Equal curvatures give equal positive square roots and the same critical
momentum on both axes. For $K=Q^T\operatorname{diag}(\lambda_1,\lambda_2)Q$ with
orthogonal $Q$, the unique drag implementing modal $D$ is $Q^T D Q$.
The commutator of coordinate drag $\operatorname{diag}(x,y)$ with $K$
has entry $(x-y)K_{12}$. Nonzero coupling rules out simultaneous modal
diagonalization for unequal coordinate drag. Scalar drag commutes.

## Elastic oscillator

Set $k=\omega^2$, $t=h/2$ and $E=p^2+kq^2=2H$. Velocity Verlet uses

$$
p_m=p-tkq,\qquad q'=q+h p_m,\qquad p'=p_m-tkq'.
$$

With $a=1-htk$ and $c=k(1-t^2k)$ the matrix is
$\begin{pmatrix}a&h\\-hc&a\end{pmatrix}$.
Its determinant $a^2+h^2c=1$ gives exact area preservation. Flipping
momentum conjugates the step to its inverse. The same determinant identity
proves conservation of $p^2+cq^2$ for one step and by induction for every
natural iteration count. Physical energy generally varies.

For $\omega\ne0$ the shadow form is positive definite exactly when $h^2\omega^2<4$.
At $h\omega=2$ stiffness vanishes and the step becomes $(-q+hp,-p)$, allowing
linear growth. Zero frequency leaves only the momentum term.
Explicit Euler multiplies $E$ by $1+h^2k$ each step. Implicit Euler satisfies
$(1+h^2k)E'=E$ via the reverse explicit relation. For nonzero step,
frequency, and state the former strictly increases energy and the latter
strictly decreases it.

## Arithmetic and reproduction

`Rational.lean` proves the scalar laws for signed integers using differences
of naturals. The dynamics are polynomial over any scalar satisfying those
laws. `Pos (x + -y)` expresses $x>y$. Taking the half-step as input avoids
division. The polynomial tactic expands products and compares cross sums
using equality proofs. The concrete Lean instance is for integers. Python
uses fractions for nonintegral values.

Run from this directory with Lean 4.36.0 and Python 3.

```sh
flock /tmp/lean_build.lock bash -c '
  lake build AnisotropicSymplectic AnisotropicSymplectic.VerifyAxioms &&
  lake env "$HOME/.local/bin/leanchecker" --fresh AnisotropicSymplectic &&
  lake env "$HOME/.local/bin/leanchecker" --fresh AnisotropicSymplectic.VerifyAxioms'
set -e
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_anisotropic_symplectic.py
  sha256sum -c SHA256SUMS
done
```

The axiom report includes the integer instance and every public theorem.
The certificate digest covers the object without `cert_sha256`, encoded as
compact ASCII JSON with sorted keys and no trailing newline. The manifest
covers the complete formatted certificate and all other tracked study files
except the manifest itself.
