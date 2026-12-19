Positive diagonal rescaling preserves $W_2\operatorname{ReLU}(W_1x)$ when the
second matrix compensates with the inverse diagonal. A planar rotation
preserves the RMS denominator and distributes over $Wx+b$. Both rational
soft caps are strictly increasing at every finite input. Hard clamping at
30 sends 500 and 1000 to the same value, so even an exact decoder cannot
recover both inputs.

## Exact laws

* **Pre-norm.** Write the two diagonals as $a_i/s$ and $b_i/t$, with
  $a_i b_i=st$ and positive entries. The transformed output numerator
  gains the common factor $st$. The squared drift after clearing
  denominators is zero at arbitrary finite widths. The input can already
  be normalized. General rotations need not commute with ReLU.
* **Rotary bias.** The coefficient pair $(p^2-q^2,2pq)$ divided by
  $p^2+q^2>0$ gives a rational rotation. Pair multiplication composes
  rotations, conjugation gives the inverse, and rotating the row and input
  together preserves their dot product. The RMS statement assumes a
  supplied exact length witness.
* **Sandwich norm.** For a nonzero branch $v/d$ with $\|v\|=n>0$,
  positive rescaling leaves $v/n$ unchanged. The unique nonnegative gain
  restoring $x+v/d$ is $n/d$. At $x=(6,8)$ and $10F(x)=(30,40)$,
  omitting gain 50 gives squared residual error 2401.
* **Soft caps.** For $c>0$, let $D=c^2+c|z|+z^2$. The odd maps
  $r=cz/(c+|z|)$ and $q=cz(c+|z|)/D$ have magnitude below $c$.
  The identity $|q-z|=|z|^3/D$ gives an upper bound $|z|^3/c^2$,
  shrinking by 100 per decade of $c$. Lean bounds the supplied derivative
  expression $c^2(c^2+2c|z|)/D^2$ in $(0,1]$ and below $1/400$ at
  $|z|=10c$. The smooth $r$ tail gap for the two logits above is
  $4500/5459$. Clamping produces the collision before rounding to tenths.

Lean uses integer numerators with common positive denominators and natural
magnitudes on a common rational grid. Equalities and comparisons clear the
denominators. The proofs concern exact arithmetic, with rational norm
witnesses where needed. They do not cover floating-point implementations,
irrational square roots or differentiation.

The Python verifier evaluates finite grids using standard-library fractions.
It catches a negative diagonal, folding an off-grid bias into a rounded
signal, omitting the gain, and choosing $c=10$ for $z=100$ (relative error
$100/111$). Its certificate hash covers sorted, indented JSON with a final
newline, including the compact payload hash. It writes no files.

## Reproduce from the repository root

Lean 4.36.0 uses only Init. The fresh check uses a separately installed
leanchecker. Python 3.10 or newer suffices.

```sh
flock /tmp/lean_build.lock bash -lc 'cd studies/cross-arch-gauge-intertwiner/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh CrossArchGaugeIntertwiner && lake env lean VerifyAxioms.lean'
cd studies/cross-arch-gauge-intertwiner
python3 -I -B verify_cross_arch_gauge_intertwiner.py
python3 -I -O -B verify_cross_arch_gauge_intertwiner.py
python3 -I -B -W error verify_cross_arch_gauge_intertwiner.py
sha256sum -c SHA256SUMS
```

Expect 136 theorem reports with empty axiom sets and 1,191 checks with zero
failures in each run. The certificate SHA-256 is
`5bd28b860619a6a1af9298ecdbc80730f1e8c3aeb395ee86d9fdf443d6872322`.
