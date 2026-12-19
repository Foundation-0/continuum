# k-collar contraction, orthoplex energy and SOS multipliers

Ahraz Arifuddin

The Pure-Init Lean v4.36.0 module proves 98 theorems and lemmas over natural
numbers and integers. Each has an empty axiom set (`[]`). The Python verifier
uses integers and exact rational arithmetic for 1,270 checks. It compares
polynomial coefficients directly and tests finite families of sequences and
Gram matrices.

## From a local budget to endpoint decay

For a non-negative sequence, let $S_j=\sum_{i=j}^N v_i$. A suffix budget
$S_{j+1}\le Bv_j$ gives $(1+B)S_{j+1}\le B S_j$. Iteration yields the sharp
bound $v_N\le (1+B)(B/(1+B))^N v_0$ for $N\ge1$.

For a window of length $k\ge1$ and $0<t<1$, set
$c_m=\sum_{i=0}^{k-1-m}t^i$ and $W_j=\sum_{m=0}^{k-1}c_m v_{j+m}$.
Shifting the window cancels the overlapping weights because
$c_{m-1}-tc_m=1$. Thus

$$
W_{j+1}-tW_j=\sum_{m=1}^k v_{j+m}-tc_0v_j.
$$

If the right side is non-positive for $0\le j<n$, then
$v_{n+k-1}\le W_n\le t^nW_0$ since the last weight is one.
For $t=a/b$ with $b>0$, Lean's `telescope` clears denominators by using
$H_m=b^{k-1}c_m$ and scaling $W$ by the same factor. The initial weight
matters. For $k=2$, $v_0>0$, $v_1=(t+t^2)v_0$ and $v_2=0$, the first
window saturates the budget even though $v_1>tv_0$.

## Orthoplex energy and the dual bound

Among the signed coordinate axes in dimension $r\ge1$, each vertex has
one antipode and $2(r-1)$ orthogonal neighbours. Summing over ordered
distinct pairs gives $2rf(-1)+4r(r-1)f(0)$. Hence $f(u)=(1+u)^m$ has
energy $4r(r-1)$ for every positive integer $m$.

For $r\ge2$ the largest off-diagonal inner product is zero. An extra
non-zero vector has a positive inner product with some signed axis since
$\max_{i,\pm}\langle v,\pm e_i\rangle=\max_i|v_i|$.
Lean's `positiveAxis` proves the sign assertion for integer coordinates.
The five- and seven-point examples attain maxima $15/25=3/5$ and $6/9=2/3$.
Their energies exceed 8 and 24 respectively for $m=2,4,6$. These comparisons
concern the specified configurations.

## Motzkin obstruction and the role of the domain

Let $M=x^4y^2+x^2y^4-3x^2y^2+1$. The Reznick identity gives three squares

$$
(x^2+y^2)M=[xy(x^2+y^2-2)]^2+[y(x^2-1)]^2+[x(y^2-1)]^2.
$$

The multiplier is unbounded on the plane. Away from the origin it is
positive, and $M(0,0)=1$. Lean proves the identity and non-negativity
for integer inputs. Python checks the identity in $\mathbb Q[x,y]$.

Lean's `notSOS` rules out every finite sum of squares of integer polynomials
of degree at most three matching the coefficients of $M$. The zero pure
powers eliminate the pure cubic, quadratic and linear terms in each
summand. On the remaining basis $(1,xy,x^2y,xy^2)$ the coefficient of
$x^2y^2$ would be a sum of squares, yet it equals $-3$. The same argument
works over the rationals since highest-degree squares cannot cancel.
On this restricted basis the moment matrix $\operatorname{diag}(1,2,1,1)$
has leading minors $1,2,2,2$ and gives $L(M)=1-6+1+1=-3$.

On a ball with $s=x^2+y^2\le1$, a separate identity gives a bounded
multiplier for the constraint $1-s$.

$$
\sum_{i=0}^r s^i+(1-s)\sum_{i=0}^{r-1}(r-i)s^i=r+1.
$$

Both sums are SOS after substitution. The second lies between zero and
$r(r+1)/2$ on the ball. This certifies the constant $r+1$ and makes no
claim of a bounded SOS multiplier for $M$. Lean proves the identity for
all natural $r$ and integer $s$. Python checks coefficients for $1\le r\le8$.

## Reproduce

Run from the study directory with Bash, the pinned Lean toolchain,
`leanchecker` at the path below, Python 3 and GNU core utilities.

```bash
set -euo pipefail
(
  cd lean
  flock /tmp/lean_build.lock bash -euo pipefail <<'LEAN'
lake clean
lake build
lake env "$HOME/.local/bin/leanchecker" --fresh KCollarOrthoplexSOS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
awk 'BEGIN {print "import KCollarOrthoplexSOS"}
     /^(theorem|lemma) / {print "#print axioms KCollar." $2}' \
    KCollarOrthoplexSOS.lean > "$tmp/Axioms.lean"
lake env lean "$tmp/Axioms.lean" > "$tmp/results"
test "$(wc -l < "$tmp/results")" -eq 98
test "$(grep -c 'does not depend on any axioms' "$tmp/results")" -eq 98
LEAN
)
python3 -I -B verify_ym_orthoplex_sos.py
python3 -I -O -B verify_ym_orthoplex_sos.py
python3 -I -B -W error verify_ym_orthoplex_sos.py
sha256sum -c SHA256SUMS
```

Each run rewrites `YM_ORTHOPLEX_SOS_CERT.json` with 1,270 checks, zero
failures and SHA-256
`65e91d3622ae97d68ee53d98ff6e8e1c9e06e54a0483ace7bfef6e0d7e060a2b`.
