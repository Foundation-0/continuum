# Quasicrystal and scale invariants

This study proves algebraic identities over the integers and checks finite
examples over the rationals. The Lean package imports only Init and its own
modules. The Python verifier uses the standard library.

## Trace dynamics

For full traces, write

```text
I(x,y,z) = x² + y² + z² − xyz − 4
T(x,y,z) = (y,z,yz − x)
T⁻¹(x,y,z) = (xy − z,x,y).
```

`FrickeVogt.lean` proves both inverse laws, invariance under either direction
and invariance under every forward iterate. For a common nonzero denominator
d, `H d x y z` represents d³ times I(x/d,y/d,z/d). The cleared step preserves
H whenever dw = yz − dx. A common denominator can always be chosen for all
four rational coordinates.

The transfer matrices have rows (E,−1), (1,0) and (E−V,−1), (1,0).
Their traces and the product trace give T(2,E,E−V). On this initial family,
I = V², so the Cayley cubic I = 0 corresponds exactly to V = 0.
This equivalence concerns the initial family and its iterates.

The escape theorem assumes **2 ≤ y < z < yz − x**. Writing w = yz − x,
we get zw − y ≥ 2w − y > w. Thus each iterate stays in the cone and
its last coordinate increases strictly. The ordering matters. Starting at
(296,100,3), the last coordinates are 3, 4, −88. Starting at (10,2,3),
the next last coordinate is −4. Both counterexamples are checked in Lean.
The result certifies escape of integer traces. Deducing spectral gaps or
a Cantor spectrum would require additional spectral theory.

## Fibonacci words and fractions

`SturmianFarey.lean` uses F₀ = 0, F₁ = 1 and Fₙ₊₂ = Fₙ + Fₙ₊₁.
For all natural n and k it proves

```text
F(n+2) F(n) − F(n+1)²              = (−1)^(n+1)
F(n+k) F(n+1) − F(n+k+1) F(n)     = (−1)^n F(k)
F(n+2k) F(n) − F(n+k)²            = (−1)^(n+1) F(k)².
```

Cassini gives Bézout coefficients for consecutive terms. For b,d positive
and bc − ad = 1, the mediant (a+c)/(b+d) lies strictly between a/b and c/d.
Both new adjacent pairs have determinant one in the same orientation.

Starting from 1, apply 1 → 10 and 0 → 1. At levels 5 through 9 the lengths
are 13, 21, 34, 55 and 89. For each factor length k, subtract cumulative
counts k places apart. The largest count exceeds the smallest by at most
one. In 1100 the factors 11 and 00 differ by two. These are finite
certificates. They do not establish balance for the entire infinite word.

## Ratios and differences

`MobiusScaleInvariance.lean` represents the cross-ratio by the pair

```text
N = (x−z)(y−w)     D = (x−w)(y−z).
```

Equality uses cross multiplication. Translation leaves both entries fixed
and scaling by c multiplies each by c². For M(x) = (ax+b)/(cx+d), clearing
the two denominators of M(x) − M(y) gives (ad−bc)(x−y). Thus both products
gain (ad−bc)² after clearing the same four denominators. Inversion uses
(a,b,c,d) = (0,1,1,0). Reading the identities as ratios requires nonzero
denominators and an invertible matrix.

The Weber fraction (y−x)/x and the power ratio xᵖ/yᵖ for every natural p
survive a common nonzero rescaling. The difference 2−1 changes under
both scaling by 3 and inversion. These statements concern formulas alone.
They imply no psychophysical law or general advantage for a signal model.

## Independent checks

Python multiplies the transfer matrices directly. Lean iterates the cleared
trace map. Both check the triples ending at indices 2 through 13 for (E,V)
equal to (2,0), (1,1/2), (0,1), (3/2,3/2) and (1,2). All have zero drift.
At (1,1), eleven single increments, a changed potential and a reversed
segment break the original level. The potential change preserves determinant
one. The periodic examples begin at (5,5,23) and (1,1,−1).

The 43 Python checks also cover Fibonacci lags, 100 seeded permutations,
Farey mediants, rational periods and separation, four Möbius maps, power
warps and offsets. A periodic triangle has autocorrelation one at its
period. A quadratic has vanishing third differences. These comparisons
apply to the stated samples. The certificate records each result and the
verifier exits unsuccessfully on any failed check.

## Reproduction

Run from this directory with Lean 4.36.0, a matching leanchecker installed
on PATH, Python 3, flock and sha256sum. The build prints an axiom report for
each of the 94 named theorems, including the arithmetic helpers.
`Arithmetic.lean` adapts the natural-difference construction from this
repository's `ContinuumExtranumeric.lean` and proves the power laws directly.

```sh
set -eu
flock /tmp/lean_build.lock lake build
flock /tmp/lean_build.lock lake env leanchecker --fresh QuasicrystalInvariants
flock /tmp/lean_build.lock lake env leanchecker --fresh QuasicrystalInvariants.VerifyAxioms

python3 -I -B verify_quasicrystal_invariants.py
sha256sum -c SHA256SUMS
python3 -I -O -B verify_quasicrystal_invariants.py
sha256sum -c SHA256SUMS
python3 -I -B -W error verify_quasicrystal_invariants.py
sha256sum -c SHA256SUMS
```

The certificate digest covers the sorted UTF-8 JSON including its final newline.
