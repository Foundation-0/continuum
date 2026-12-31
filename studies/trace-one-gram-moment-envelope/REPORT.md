# Trace-one Gram moment envelope: report

## 1. Setting

Let `u_i` be unit vectors in `R^3`, `mu_i > 0` weights with `sum mu_i = 1`, and `S = sum mu_i u_i u_i^T`. Then `S` is positive semidefinite with `tr S = 1`. Write `E = e_2(S)` and `F = e_3(S) = det S`. With `v_i` the displacement vectors, `R_i = |v_i|^2` and `w_i = mu_i / R_i`, the square roots disappear:

```
E = sum_{i<j}   w_i w_j (R_i R_j - (v_i . v_j)^2)          = (1 - tr S^2) / 2
F = sum_{i<j<k} w_i w_j w_k det(v_i, v_j, v_k)^2           = (1 - 3 tr S^2 + 2 tr S^3) / 6
```

For `K = 3S - I` (the Hessian of the potential up to a positive factor, since each unit projector has trace one and `tr K = 0`),

```
D = det K = 27F - 9E + 2,        det(lambda I - K) = lambda^3 + (9E - 3) lambda - D.
```

A nonsingular `K` has Morse index 1 when `D < 0` and index 2 when `D > 0`. On the singular locus the spectrum is `(0, t, -t)` or zero. At a coplanar equilibrium the normal eigenvalue of `K` is `-1`, `F = 0`, and `D = 2 - 9E`.

## 2. The sharp envelope

Put `r = sqrt(1 - 3E)`. Since `2(1 - 3E)` is the sum of squared eigenvalue differences, `0 <= E <= 1/3`. The discriminant identity

```
4 (1 - 3E)^3 - D^2 = 27 ((a - b)(b - c)(c - a))^2
```

gives `|D| <= 2 r^3`. Together with `F >= 0`:

```
max(0, (1 - 3r^2 - 2r^3)/27)  <=  F  <=  (1 - 3r^2 + 2r^3)/27.
```

Equality holds exactly on the double-eigenvalue spectra `((1 -+ r)/3, (1 -+ r)/3, (1 +- 2r)/3)`. The two cubics factor as `(1 + 2r)(1 - r)^2` and `(1 - 2r)(1 + r)^2`, so the lower curve reaches `F = 0` at `r = 1/2`, that is `E = 1/4`; to its left the lower boundary is the rank-deficient line `F = 0`. Every point of the region is realised by some spectrum, so the region is a curved spectral image, not a polytope.

## 3. The singular segment

Spectra `(1/3, 1/3 + t, 1/3 - t)` with `0 <= t <= 1/3` give `E = 1/3 - t^2`, `F = 1/27 - t^2/3`, hence

```
F = (9E - 2)/27,    2/9 <= E <= 1/3,
```

running from the planar threshold `(2/9, 0)` to the isotropic point `(1/3, 1/27)`. The discriminant vanishes on this segment only at the isotropic end.

## 4. Regular tetrahedron, one variable strength

Strengths `(1, 1, 1, q)`, unit equatorial circumradius, apex altitude `sqrt 2`. Axial equilibria at `z = sqrt(2) w` satisfy

```
q^2 = g(w) = 72 w^2 (1 - w)^4 / (1 + 2 w^2)^3,    d log g / dw = 2 (1 + w)(1 - 4w) / (w (1 - w)(1 + 2w^2)).
```

So `g` rises from 0 to `g(1/4) = 1` and falls back to 0: two axial equilibria for `q < 1`, one for `q = 1`, none for `q > 1`. There `S = diag(s, s, 1 - 2s)` with `s = (1 - w)/(2(1 + 2w^2))`,

```
(E, F) = (2s - 3s^2, s^2 (1 - 2s)),   D = -2 (3s - 1)^3,   3s - 1 = (1 + w)(1 - 4w) / (2(1 + 2w^2)).
```

At `w = 1/4`: `q = 1`, `s = 1/3`, `(E, F) = (1/3, 1/27)`, `D = 0` with corank three. The analogue of the two distinct planar thresholds is therefore one coincident threshold.

For the off-axis branches considered here, two base weights coincide. Completeness of this symmetry reduction is not independently established. With `mu = (x^3, 1, 1, y)/T` the equilibrium conditions reduce to a quadratic `P(x, y) = 0` and a strength `Q = q^2 = y^2 (R/(LT))^3`. The derivative identity

```
x y (x+1) K T R P_y (d log Q / dx) = 2 (x-1)^2 B(x) C(x, y) / (x+1)     (modulo P)
```

with `B` having positive coefficients shows `Q` is strictly increasing through `Q(1) = 1`, giving three off-axis branches (one per choice of singleton) for `q != 1` and none at `q = 1`.

| Strength | Axial | Off axis | Total | Indices |
| :--- | ---: | ---: | ---: | :--- |
| `0 < q < 1` | 2 | 3 | 5 | one of index 1, four of index 2 |
| `q = 1` | 1 | 0 | 1 | zero Hessian, local degree `+3` |
| `q > 1` | 0 | 3 | 3 | three of index 2 |

Each row satisfies the degree balance `m_2 - m_1 = n - 1 = 3`. Off-axis moments are explicit rational functions of the barycentric weights:

```
E = sum_{i<j} mu_i mu_j (1 - (R_i + R_j - 2)^2 / (4 R_i R_j)),    F = 4 (prod mu_i)(sum mu_i R_i) / prod R_i,
```

with `R_i = 1 + sum mu_j^2 - 2 mu_i`.

## 5. Five charges in R^3

Unit charges at `(1, 0, 0)` and `(-1/2, +-sqrt(3)/2, 0)`, strength `q` at `(0, 0, +-h)`.

| Case | `h` | `q` | `(m_1, m_2)` | Total |
| :--- | :--- | :--- | :--- | ---: |
| ABK | `1/sqrt(32)` | `(3/4 - 5h^2/32) h^3` | `(10, 14)` | 24 |
| Rational strength | `1/sqrt(32)` | `541/131072` | `(10, 14)` | 24 |
| Equal strengths | `28/25` | `1` | `(7, 11)` | 18 |

The reported totals all exceed `(5 - 1)^2 = 16` and satisfy `m_2 - m_1 = 4`; completeness of the five-charge enumeration is not certified by the shipped verifier. At the origin, with `t = q/h^3` and `W = 3 + 2t`,

```
S = diag(3/2, 3/2, 2t)/W,   E = (9/4 + 6t)/W^2,   F = 9t/(2 W^3),   D = -2 ((3/2 - 2t)/W)^3,
```

and `t = 3/4` is the isotropic end of the singular segment. Each case has `t < 3/4`. The orbit-signature table (orbit sizes 1, 2, 3, 3, 3, 6, 6 for the first two cases and 1, 2, 3, 6, 6 for the equal-strength case, with `E`, `F`, `D` as intervals of width `10^-12`) is stored in the verifier.

## 6. What is verified

Lean (`lean/`, pure `Init`, Lean 4.36.0, `lake build` rc=0): `det_identity`, `det_identity_trace_one`, `detK_eq_zero_iff`, `segment_det_zero`, `disc_identity`, `detK_sq_le`, `detK_abs_le`, `envelope`, `envelope_trace_one`, `envelope_tight_iff`, `branch_upper`, `branch_lower`, plus order lemmas. The independent replay of `VerifyAxioms.lean` reports 106/106 axiom-free theorems (including `Tusi4DSimplex`), no `sorry`, `native_decide` or `grind`; `leanchecker --fresh` passed for `TraceOneGram` and `TraceOneGram.Tusi4DSimplex`. `detK_sq_le` gives the squared polynomial inequality for all integer triples. `envelope` and its trace-one variant use the hypothesis that an integer square root of q is available; they do not alone cover every rational spectrum.

Python (`verify_trace_one_gram_envelope.py`, 52 exact checks, 12 of them negative controls that must be rejected):

* the determinant, discriminant and envelope identities on all trace-one integer-ratio spectra up to 14, and the double-root boundaries, factorisations and `E = 1/4` crossing;
* the singular segment, planar relation `D = 2 - 9E`, and the characteristic polynomial;
* the moment formulas from random rational displacements and weights, including the coplanar case;
* the tetrahedral axial algebra, root counts for sample strengths, the off-axis derivative identity in `Q[y]/(P)` at 28 rational `x`, and the off-axis `(E, F)` formulas against 4x4 principal minors of the embedded simplex;
* the five-charge table: totals, index counts, `m_2 - m_1 = 4`, overlap of each `D` interval with `27F - 9E + 2`, sign of `D` against index, and the centre formulas (with exact `Q(sqrt 2)` arithmetic for the rational-strength case).

## 7. What is not verified here

* The real spectral theorem and the surjectivity of the moment map onto the whole region (sharpness) are argued in the text, not formalised.
* The Coulomb normalisation and the geometric reduction of the tetrahedral nonsingularity claim are not machine-checked.
* The five-charge equilibrium counts rest on an interval-arithmetic contraction atlas that is not re-run here. The verifier only confirms that the published table is internally consistent.
* Completeness of the counts (no further equilibria) is not proved by any identity here.
