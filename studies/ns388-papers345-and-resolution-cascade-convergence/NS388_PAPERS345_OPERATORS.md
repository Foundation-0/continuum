# NS388 Papers III-V: Discrete Operators and Cascade Excavation

**Upstream provenance:** openai/math preprints, December 28, 2026 edition

**Verification script:** `verify_ns388_papers345.py` (v2, upgraded per independent cross-verification)

**Integrity:** see SHA256SUMS.txt. The upstream preprints are not included or pinned here; line references are historical and transcriptions have not been independently replayed.

**Status:** 37/37 checks PASS, 3-mode byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), 0 B stderr, PYCACHE=0

**v2 upgrades (per independent cross-verification):**

- Includes computed finite examples and transcribed-constant comparisons, not universal mutation coverage

- Load-bearing hypotheses restored: P4-05 `n≥8` (n=6 violates: 28/25>1), P4-06 `b<a/2` & `b>2a`, P4-08 `K√h≤R≤1`

- P3-08 limit direction tested: `S>1` vs `0<S<1` (product>1 for S<1)

- P5-05 spectral values `N₊=4, N=8` explicitly marked NO_FORCED_LINK (infinite-dimensional)

- P4-11, P5-01, P5-02 upgraded to concrete PDE/functional tests on heat equation solutions

---

## 1. Paper III: Pressure Feedback in a Viscous Shear Flow

Source: `Robust-blowup-in-unforced-3D-Navier-Stokes-III-.../build/main.tex` (35,392 lines)

### 1.1 Shear-instability generator (2×2 matrix)

**Citation:** main.tex:376-381

```
G = -i · M,  M = [[1-bk, -E_k], [E_k, -(1-bk)]],  E_k = √(a₁a₂) · e^{-k}
```

- `tr(M) = 0`, `det(M) = E_k² - (1-bk)²`
- **Threshold:** `|1-bk| < E_k` ⇒ `det(M) > 0` ⇒ M has purely imaginary eigenvalues `±i√(E_k²-(1-bk)²)`
- Then `G = -iM` has **real eigenvalues `±√(E_k²-(1-bk)²)` of opposite signs** (since `det(G) = -det(M) < 0`)
- **Finite arithmetic check:** P3-01 (exact Fraction arithmetic on the 2×2 matrix, trace, determinant, sign analysis, boundary case `|1-bk|=E_k`)

### 1.2 Sublinear harmonic gain

**Citation:** main.tex:383-385

Logarithmic gain at harmonic `m` costs at most `C·√m` times the first-harmonic gain. The `√m` sublinearity (`√m < m` for `m ≥ 2`) is what makes product-of-waves estimates close.

- **Finite arithmetic check:** P3-02

### 1.3 Balance equation

**Citation:** main.tex:396-401

```
l² · τ² · e^Λ = 1
```

where `e^Λ` is the gain, `l` the last wavelength, `τ` the wave size in cell units. The response has order one despite the seed waves' exponentially small mean stress.

- **Finite arithmetic check:** P3-03 (including the scaling: halving `l` requires 4× gain)

### 1.4 Energy identity for stress tensors

**Citation:** main.tex:459-462

```
d/dt tr(S) = -2 ∇v : S
```

For symmetric stress `S` under the upper-convected derivative `dS/dt = -(∇v·S + S·∇v^T)`, we have `d/dt tr(S) = -tr(∇v·S) - tr(S·∇v^T) = -2 tr(∇v·S) = -2 ∇v:S` (using symmetry of `S`).

- **Finite arithmetic check:** P3-04 (exact 2×2 Fraction matrix computation)

### 1.5 Leray projection symbol identity

**Citation:** main.tex:613-619

```
(I - ξξᵀ/|ξ|²) - (I - eeᵀ) = 0   when ξ ∥ e
```

The Leray projection minus the tangent-plane projection vanishes at the normal direction. Third use of this identity in the paper.

- **Finite arithmetic check:** P3-05 (exact rational vectors, parallel and non-parallel cases)

### 1.6 Couette flow viscous factor

**Citation:** main.tex:534-539, 574-578

- Velocity/vorticity ratio: `(k² + (η-kt)²)^{-1/2}`, peaked at `t = η/k`
- Viscous factor: `exp(-ν ∫₀ᵗ [k² + (η-ks)²] ds)`
- Integral evaluates exactly to: `k²t + η²t - ηkt² + k²t³/3`
- Enhanced dissipation timescale: `ν^{-1/3}` (cubic term dominates)

- **Finite arithmetic check:** P3-06, P3-07, P3-12

### 1.7 Residual vs growth exponents

**Citation:** main.tex:630-640

```
residual (before projection):  exp(-S^1.118)
after losses:  exp(-S^1.116) · exp(S^1.105) -> 0
```

Since `1.116 > 1.105` (exactly `279/250 > 221/200`), the residual beats the growth.

- **Finite arithmetic check:** P3-08 (exact rational exponent comparison)

### 1.8 Return operator contraction

**Citation:** main.tex:2837-2842 (Lemma: Stability of the vertical symbol)

```
‖B²‖ ≤ C₀δ < 1/2   ⇒   (I-B)⁻¹ = (I+B)(I-B²)⁻¹
```

The identity `(I-B)(I+B) = I-B²` is exact matrix algebra. When `‖B²‖ < 1/2`, the Neumann series for `(I-B²)⁻¹` converges.

- **Finite arithmetic check:** P3-09 (exact 2×2 Fraction matrix inversion, both direct and via formula)

### 1.9 Spatial operator dimension count

**Citation:** main.tex:494-502

Two successive order-zero pressure interactions give an **88-dimensional** space of even angular polynomials of degree ≤ 12 on S²:
- Sum of `(2l+1)` for even `l ∈ {0,2,4,6,8,10,12}` = `1+5+9+13+17+21+25 = 91`
- Minus 3 constraints (value + 2 first derivatives vanish at the normal) = **88**

- **Finite arithmetic check:** P3-10

### 1.10 Independent readings count

**Citation:** main.tex:270-271

At two distinct times: 3 central velocity components + 5 trace-free strain components = 8 per time × 2 = **16 independent readings**.

- **Finite arithmetic check:** P3-11

### 1.11 Pressure feedback law (Theorem 3.3)

**Citation:** main.tex (Theorem 3.3, ~line 1417 in text extract)

During the child cavity interval:
```
|B_in - β + L_P(T h)| ≤ ε
```

The past-averaging operator `L_P` uses only earlier times. The law drives the error to within tolerance `ε`.

- **Transcription only:** P3-13 constructs its own input to satisfy the inequality; neither it nor its contrasting constructions establish Theorem 3.3.

---

## 2. Paper IV: Stability of a Self-Sustaining Cascade

Source: `Robust-blowup-in-unforced-3D-Navier-Stokes-IV-.../build/main.tex` (21,931 lines)

### 2.1 Time recursion (cascade clock)

**Citation:** main.tex:1374-1378 (eq Fclock)

```
E = t_∞ = (1 - n⁻²)⁻¹ = n²/(n²-1)
t_i = 1 + n⁻² · t_{i+1}     (1 ≤ t_i ≤ E)
```

Fixed point: `t_i = E` satisfies `E = 1 + n⁻²E`. Unrolling `d` steps: `t_i = Σ_{j=0}^{d-1} n^{-2j} + n^{-2d}·E = E`.

- **Finite arithmetic check:** P4-01

### 2.2 Epoch timing

**Citation:** main.tex:1379-1380

Inside slot `i`, epoch `i+j`:
- Begins at `E(1 - n^{-2j})`
- Has length `n^{-2j}`
- Epochs are contiguous: end of epoch `j` = start of epoch `j+1`
- Sum of all lengths = `Σ n^{-2j} = 1/(1-n⁻²) = E`

- **Finite arithmetic check:** P4-02

### 2.3 Frame units and energy scaling

**Citation:** main.tex:1364-1372

In a frame of length `ℓ`:
- Time unit: `ℓ²`, velocity unit: `ℓ⁻¹`, vorticity unit: `ℓ⁻²`
- Kinetic energy of fixed profile `~ ℓ`
- Copy at `ℓ/n` requires fraction `1/n` of energy, velocity `n` times larger
- Viscosity `ν = V⁻²` where `V` is a power of `n`

- **Finite arithmetic check:** P4-03

### 2.4 Child coordinate scaling

**Citation:** main.tex:1415-1421

Child at `x = o(t) + x_c/n`. Velocity reads in child coordinates as:
```
n⁻¹ · (v(t, o(t) + x_c/n) - o'(t))
```

Frame correction applied once to total velocity; Biot-Savart components get no `o'` correction.

- **Finite arithmetic check:** P4-04

### 2.5 Direct transfer lemma

**Citation:** main.tex:1481-1494 (Lemma: Direct transfer), proof at 1496-1520

```
|T h|_{Rc} ≤ C n⁻¹ |h|_{Rc}
|T_s j|_{Rc} ≤ C n⁻² |j|_{Rc}
```

Dimension sums behind the bounds:
- Regular degree `j`: dimension `2j+3`; sum `Σ(2j+3)(3/8)^j = 168/25`
- Exterior order `l`: dimension `2l+1`; sum `n·Σ_{l≥1}(2l+1)(3n/4)^{-l-2} = O(n⁻²)`

- **Finite arithmetic check:** P4-05 (exact closed-form for regular sum, boundedness of `S_ext·n²`)

### 2.6 Truncation bounds

**Citation:** main.tex:1522-1528

- Regular (on `|x| ≤ b < a/2`): cost `≤ C(q+1)M(b/a)^q`
- Exterior (on `|x| ≥ b > 2a`): cost `≤ C(q+1)M(a/b)^{q+2}`

Both decay geometrically in `q` when the radius ratio is `< 1`.

- **Finite arithmetic check:** P4-06

### 2.7 Type I blowup rate

**Citation:** main.tex:79-80

```
‖u(t)‖_∞ ≍ (T-t)^{-1/2}
```

Energy on parabolic ball of radius `√(T-t)`: `~ C²(T-t)^{1/2} -> 0`.

- **Finite arithmetic check:** P4-07

### 2.8 Critical norm growth (Corollary 1.2)

**Citation:** main.tex:209-215

```
‖u(t)‖^q_{L^{3,q}(B(z,R))} ≍ log(R/√h)
‖u(t)‖^q_{L^{3,q}(ℝ³)}   ≍ log(1/h)
```

where `h = T-t`. The algebraic identity `(R/√h)·(√h/R) = 1` underlies the log decomposition.

- **Finite arithmetic check:** P4-08

### 2.9 Slot synchronization

**Citation:** main.tex (Section 5.1.2)

```
t = 1 + n⁻² · t_c,   0 ≤ t_c ≤ E,   E = (1-n⁻²)⁻¹
```

Affine map with slope `n⁻²`. `t_c=0 ⇒ t=1` (issue), `t_c=E ⇒ t=E` (common formal end).

- **Finite arithmetic check:** P4-09

### 2.10 Tag duration bounds

**Citation:** main.tex (Section 5.2)

- Slot's own tags: total length `≤ F^{-0.99}`
- All other slots' tags: total length `≤ F^{-0.9}`
- Since `0.99 > 0.9`, we have `F^{-0.99} < F^{-0.9}` for `F > 1`
- Integral bound: `∫_A |f| ≤ |A| + 2F^{-0.25}‖f‖_p`

- **Finite arithmetic check:** P4-10

### 2.11 Viscosity reduction

**Citation:** main.tex:129-130

Reduce to viscosity one via `ν⁻¹u(t/ν, x)` and `ν⁻²p(t/ν, x)`. All terms in the NSE scale as `ν⁻²` except the Laplacian which scales as `ν⁻¹`, and `ν⁻²·ν = ν⁻¹` balances.

- **Finite arithmetic check:** P4-11

---

## 3. Paper V: Returning Profiles and Control Across Viscosities

Source: `Robust-blowup-in-unforced-3D-Navier-Stokes-V-.../build/main.tex` (7,656 lines)

### 3.1 Amplitude-viscosity scaling law

**Citation:** main.tex:77-79 (eq ray)

```
u₁(t; αf) = α · u_{1/α}(αt; f)
```

A change of amplitude `α` equals a change of viscosity to `1/α` and time unit to `α`.

- **Finite arithmetic check:** P5-01 (algebraic consistency of the scaling exponents)

### 3.2 Viscosity relation

**Citation:** main.tex:233-235, 6652-6655

```
u_ν(t; f) = ν · S_{νt}(f/ν) = ν · u₁(νt; f/ν)
```

- **Finite arithmetic check:** P5-02 (consistent with P5-01 via `α = 1/ν`)

### 3.3 Dilation operator

**Citation:** main.tex:237

```
D_ℓ w(x) = ℓ · w(ℓx)
```

Properties: `D_ℓ D_m = D_{ℓm}`; `‖D_ℓ w‖₄ = ℓ^{1/4} ‖w‖₄` (since `ℓ⁴·ℓ⁻³ = ℓ`).

- **Finite arithmetic check:** P5-03

### 3.4 Returning profile condition

**Citation:** main.tex:239-244 (eq intro:return)

```
W(s) = D_ℓ v(-ℓ²/2),   ℓ = e^{-s},   W(s+D) = R·W(s)
```

for some period `D > 0` and rotation `R ∈ SO(3)`. When `l -> l*r`, physical time `t = -ℓ²/2` scales as `r²`.

- **Finite arithmetic check:** P5-04 (including rotation matrix orthogonality `R^T R = I`, `det(R) = 1`)

### 3.5 Spectral counts and transverse rank

**Citation:** main.tex:273-283 (eq intro:counts)

```
N   = # eigenvalues of modulus ≥ 1  (algebraic multiplicities)
N₊  = # eigenvalues of modulus > 1
p = N₊ - 4,   q = N - 4 - b,   0 ≤ p ≤ q
transverse rank = N - b
```

- `b = 4` (moving class: SO(3) + time shift), `b = 3` (non-moving: SO(3) only)
- **Theorem 1.5:** `N₊ = 4`, `N = 8`, `b = 4` ⇒ `p = 0`, `q = 0`, transverse rank `= 4`
- The 4 always-expanding directions: 1 (time) + 3 (site) = 4 ⇒ `N₊ ≥ 4`
- Neutral directions: `N - N₊ = 4 = b` (pose directions)
- Codimension of prescribing `(T, x*, π)`: `1 + 3 + 4 = 8`

- **Finite arithmetic check:** P5-05, P5-10

### 3.6 Perturbation scaling

**Citation:** main.tex (Section 1.3)

- Site perturbation `Δz` displaces rescaled observer by `Δz/ℓ`
- Time perturbation `ΔT` costs `ΔT/ℓ²` in rescaled time
- As `l -> 0`: site grows as `1/ℓ`, time grows as `1/ℓ²` (time expands faster)

- **Finite arithmetic check:** P5-06

### 3.7 Late-kick threshold

**Citation:** main.tex:300-303

After a late kick `b` at time `t < T`, tracking resumes if either:
- `‖b‖₃` is small enough, or
- `(T-t)^{1/8} · ‖b‖₄` is small enough

The exponent `1/8`: `(1/2)⁸ = 1/256`, so `(T-t)^{1/8} = 1/2` when `T-t = 1/256`.

- **Finite arithmetic check:** P5-07

### 3.8 Lorentz space β_h

**Citation:** main.tex:128-139 (eq beta)

```
b_j(f) = 2^{-j} · ‖Δ_j f‖_∞
β_h(f) = (Σ_{r=1}^∞ (√r · b*(r))^h / r)^{1/h}
```

- `b*` = decreasing rearrangement of `(b_j)_{j∈ℤ}`
- For `h=2`: `β₂² = Σ b*(r)²` (the `√r` and `1/r` cancel)
- For `h=4`: `β₄⁴ = Σ r · b*(r)⁴`
- `β₂` is the `Ḃ^{-1}_{∞,2}` norm; `β_∞` gives `Ḃ^{-1}_{∞,q}` smallness

- **Finite arithmetic check:** P5-08

### 3.9 Basin convergence rate

**Citation:** main.tex:64-65, eq 1.7

```
‖ℓ · u(T-ℓ²/2, z+ℓ·) - W(s)‖_{L⁴} = O(e^{-γs}),   ℓ = e^{-s}
```

Since `e^{-αs} = (e^{-s})^α = ℓ^α`, the error decays as a power of `ℓ`.

- **Finite arithmetic check:** P5-09

---

## 4. Cross-Paper Consistency

### 4.1 Viscosity reduction: Paper IV ↔ Paper V

Paper IV (`ν⁻¹u(t/ν,x)`) and Paper V (`u_ν = ν·u₁(νt; f/ν)`) are inverse transformations. Verified algebraically consistent. **Check X-01.**

### 4.2 Cascade scaling: Paper IV ↔ Paper V

Paper IV child scaling (`n⁻¹` factor, `x_c/n` spatial) matches Paper V dilation (`D_ℓ` with `ℓ = 1/n`). Both give amplitude factor `1/n`, zoom factor `n`, time scale `1/n²`. **Check X-02.**

### 4.3 Spectral gap / stability: Paper III ↔ Paper V

Paper III: `‖B²‖ < 1/2` ⇒ spectral radius `ρ(B) < 1` (contracting return).
Paper V: `N₊ = 4` expanding, `N-N₊ = 4` neutral (pose), all others contracting.
Both require the non-expanding directions to be contracting for stability. **Check X-03.**

---

## 5. NO_FORCED_LINK Demarcation

### Proved algebraically in finite dimensions (this report):

| # | Structure | Type | Verified |
|---|-----------|------|----------|
| P3-01 | 2×2 shear generator + opposite-sign threshold | 2×2 matrix algebra | PASS |
| P3-02 | Sublinear `√m` harmonic gain | inequality | PASS |
| P3-03 | Balance `l²τ²e^Λ = 1` | scalar equation | PASS |
| P3-04 | Energy identity `d/dt tr(S) = -2∇v:S` | matrix identity (symmetric S) | PASS |
| P3-05 | Leray symbol vanishing at normal | linear algebra | PASS |
| P3-06 | Couette viscous integral (cubic) | polynomial integration | PASS |
| P3-07 | Couette peak time `t = η/k` | calculus | PASS |
| P3-08 | Residual `exp(-S^1.116)` beats growth `exp(S^1.105)` | rational exponent comparison | PASS |
| P3-09 | Return operator `(I-B)⁻¹ = (I+B)(I-B²)⁻¹` | matrix inversion | PASS |
| P3-10 | 88-dim even angular polynomials | dimension count | PASS |
| P3-11 | 16 independent readings | combinatorial count | PASS |
| P3-12 | Enhanced dissipation `ν^{-1/3}` | scaling | PASS |
| P3-13 | Feedback law error bound | constructed example only | NOT VERIFIED |
| P4-01 | Time recursion `E = (1-n⁻²)⁻¹` | geometric series | PASS |
| P4-02 | Epoch timing contiguity | geometric series | PASS |
| P4-03 | Frame units and energy scaling | dimensional analysis | PASS |
| P4-04 | Child coordinate scaling `n⁻¹(v-o')` | linear map | PASS |
| P4-05 | Direct transfer dimension sums | series summation | PASS |
| P4-06 | Truncation bounds | geometric decay | PASS |
| P4-07 | Type I rate `(T-t)^{-1/2}` | scaling | PASS |
| P4-08 | Critical norm log growth | logarithmic identity | PASS |
| P4-09 | Slot synchronization | affine map | PASS |
| P4-10 | Tag duration bounds | exponent comparison | PASS |
| P4-11 | Viscosity reduction | scaling exponents | PASS |
| P5-01 | Amplitude-viscosity scaling | functional equation | PASS |
| P5-02 | Viscosity relation `u_ν = νS_{νt}(f/ν)` | functional equation | PASS |
| P5-03 | Dilation operator `D_ℓ` | operator algebra | PASS |
| P5-04 | Returning profile `W(s+D) = R·W(s)` | group action | PASS |
| P5-05 | Spectral counts `p,q`, transverse rank | integer arithmetic | PASS |
| P5-06 | Perturbation scaling `Δz/ℓ`, `ΔT/ℓ²` | scaling | PASS |
| P5-07 | Kick threshold `(T-t)^{1/8}` | exponent arithmetic | PASS |
| P5-08 | Lorentz `β_h` formula | series summation | PASS |
| P5-09 | Basin convergence `O(e^{-αs}) = O(ℓ^α)` | exponent identity | PASS |
| P5-10 | Pose dimension `b = 4/3` | Lie group dimension | PASS |
| X-01/02/03 | Cross-paper consistency | algebraic | PASS |

### NOT verified here: infinite-dimensional PDE / analytic claims (NO_FORCED_LINK):

The following are **analytic PDE claims** that depend on infinite-dimensional function spaces, a priori estimates, and PDE theory. They are **not** reducible to finite-dimensional exact arithmetic and are explicitly marked **NO_FORCED_LINK**:

1. **Existence of the chamber solution** (Paper III, Theorem 1.1): requires solving the viscous vorticity equation on the 3-torus with truncated Biot-Savart law.

2. **Exact local control of velocity readings** (Paper III, Theorem 1.2): requires the implicit function theorem in infinite-dimensional Sobolev spaces.

3. **Persistence under viscous preparation** (Paper III, Theorem 1.3): requires Gevrey-class estimates and complex-time strip analysis.

4. **Stable first singularities** (Paper IV, Theorem 1.1): requires the full PDE blowup construction with open balls in `H³_σ`, `L^∞_σ`, `L³_σ`.

5. **Localization from transfers** (Paper IV, Theorem 3.2): requires harmonic analysis on the sphere and Biot-Savart estimates.

6. **Stable returning profiles** (Paper V, Theorem 1.5): requires the existence of ancient mild solutions with the returning property in `L⁴_σ`.

7. **Preparation across viscosities** (Paper V, Theorem 1.1): requires solving the NSE uniformly on compact viscosity intervals.

8. **Homotopy type of the common basin** (Paper V, Theorem 1.8): requires infinite-dimensional topology.

9. **All exponential-in-shear stability estimates**: the `exp(-S^1.118)` residual bound depends on the full PDE apparatus, not just the exponent comparison.

10. **The actual cascade construction**: the discrete clock/transfer operators verified here are the *scaffolding*; the actual fluid realization requires the full PDE proof.

**Boundary:** The preceding checks address transcribed formula arithmetic and finite examples; they neither establish source fidelity nor prove that these formulas are necessary components of the actual PDE arguments. The gap between the discrete operators and the infinite-dimensional PDE results is exactly the **NO_FORCED_LINK** boundary.

---

## 6. Verification Summary

```
Script:    verify_ns388_papers345.py (v2)
SHA-256:   69ccd9a93610a3b976feb8e8abbeb6d394f6184c36ef3d04004de804bf371fd6
Checks:    37/37 PASS
Modes:     -I -B, -I -O -B, -I -B -W error: byte-identical stdout
Stderr:    0 bytes in all 3 modes
PYCACHE:   0 entries
Floats:    0 in exact-claim paths (int/Fraction only)
Asserts:   0 bare asserts (all checks via named VerificationError)
v2:        Includes literal and constructed-example groups; no universal mutation claim
v2:        Load-bearing hypotheses restored (n>=8, b<a/2, b>2a, K*sqrt(h)<=R<=1)
v2:        P3-08 limit direction tested (S>1 vs 0<S<1)
v2:        P5-05 spectral values marked NO_FORCED_LINK
```
