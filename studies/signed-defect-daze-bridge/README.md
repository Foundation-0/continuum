# Signed-Defect Curvature Calculus & the DAZE–Continuum Bridge

The parallelogram law never uses positivity. On the integer lattice `V = ℤ × ℤ` with the one-parameter family of signed quadratic forms `Q σ u = u₁² + σ u₂²`, the CAT(0) midpoint defect vanishes identically for every signature `σ` — Euclidean (`σ > 0`), degenerate (`σ = 0`), Krein (`σ < 0`) alike. This study formalises that signature-free rigidity together with a signed-defect current calculus on the same lattice, then builds a verified bridge to the DAZE conserved-current and continuum-seam structures over `ℝ` and `ℂ`. Every theorem is proved in Lean `v4.36.0`; the axiom profile of every headline result stays within `[propext, Classical.choice, Quot.sound]`.

## What is here

Six modules, cross-importing, every proof complete, no added axioms:

| File | Layer | Role |
|---|---|---|
| `SignedDefectCalculus.lean` | Core Lean, `ℤ × ℤ`, no Mathlib | Signed quadratic forms, CAT(0) midpoint defect, conserved-current ledgers, isometric readouts, Brahmagupta–Pell boosts. Proves flat rigidity in every signature, confinement of one-signed zero-flux ledgers, CAT(0) conserved ledgers are flat, the tripod cannot embed in any positive-semidefinite plane, and the Pell boost orbit stays on the Krein unit hyperboloid while its Euclidean norm grows without bound. |
| `DazeConservedCurrent.lean` | Mathlib, `ℝ`/`ℂ` | Half-density norm rigidity (`‖p^{1/2-s}‖ = 1 ↔ re s = 1/2`), the Julia-cell Möbius defect identity specialised to `r = p^{-1/2}`, conserved-current confinement on finite prime-indexed families, and the Schur-inlet zero-division obstruction. |
| `DazeContinuumSeam.lean` | Mathlib, `ℝ`/`ℂ` | Dissipative Schur inlet (strict dissipativity forces the inlet scalar nonzero), the finite prime cut `M = diag(b) − Q` with Hermitian `Q`, the Cayley dilation law for the Julia cell, the star four-point obstruction for arbitrary positive arms, and the Henriksson local factor as a closed one-cell Julia return. |
| `DazeCounting.lean` | Mathlib, `ℝ` | The DAZE phase function `phase d u = −π − 2 arctan(u/d)`, its strictly negative velocity, the full-turn limit `−2π`, the count-squeeze lemma, and the phase-lattice hit theorem. |
| `DazeSchurDichotomy.lean` | imports `DazeConservedCurrent` | The exact dichotomy at `b* = 0`: either the response loses injectivity or the inlet state vanishes; a normalised inlet cannot be divisible by `b*`. |
| `SignedDefectDazeBridge.lean` | imports the four above + `SignedDefectCalculus` | The bridge proper: `ℝ`-lifts of the integer confinement and CAT(0) flatness kernels, the `FullNorm` ↔ norm-preservation correspondence, defect-balance ↔ current-balance, star-kernel ↔ tripod-Gram identification, and the Rouché-dominance ↔ monotone-phase-winding seam. |

## Scope: what is proved and what remains open

Proved unconditionally, in Lean, with kernel-checked proofs:

- **Signature-free flat rigidity.** `midDefect σ x y z = 0` for all `σ : ℤ` and all `x y z : ℤ × ℤ`. The parallelogram identity holds in the Krein plane exactly as in the Euclidean plane; positivity is irrelevant to the algebra.
- **Conserved-current confinement (discrete and real).** A one-signed ledger with zero total flux has every entry zero, over both `ℤ` and `ℝ`. A CAT(0)-type ledger (every defect `≤ 0`) carrying a conserved current is flat.
- **Half-density norm rigidity.** For real `p > 1` and complex `s`, `‖p^{1/2-s}‖ = 1` if and only if `re s = 1/2`, with the strict inequalities on either side.
- **Julia-cell Möbius defect identity.** The defect `1 − ‖(z−r)/(1−rz)‖²` factors as `(1−r²)(1−‖z‖²)/‖1−rz‖²`, specialised to the half-density cell `r = p^{-1/2}`, `z = p^{1/2-s}`.
- **Summable current balance forces confinement.** If a prime-indexed family `η` satisfies `∑ (1 − p^{1−2σ})‖η_i‖² = 0` with at least one nonzero component, then `σ = 1/2`. The finite-prime truncation lifts this to a unitary-invariance hypothesis on a finite index set.
- **Schur-inlet obstruction.** At `b* = 0` the inlet equation `(B − Q)x = (E0·b*)·e0` forces `(B − Q)x = 0`; if `B − Q` is injective then `x = 0`, so a normalised inlet (`ℓ x = 1`) cannot exist.
- **Star/tripod obstruction.** No centre with three leaves at positive path distances `ℓ i` (leaf–leaf distance `ℓ i + ℓ j`) embeds isometrically in a real inner product space. Specialised to `ℓ i = log p_i` for primes, three primes at logarithmic heights cannot form a metric star in Hilbert space. The integer-lattice tripod table is realised in no positive-semidefinite signed plane.
- **Pell non-compactness.** The boost `(a,b) = (3,2)` on the Krein form `Q(−2)` preserves the signed norm exactly while the Euclidean norm of the orbit of `(1,0)` grows at least linearly. Signed-norm conservation holds where Hilbert-norm conservation fails.
- **Rouché dominance preserves the boundary map.** If `‖g(u)‖ < 1 = ‖f_d(u)‖` on the real line, the perturbed Möbius map `f_d + g` has no real zeros; the phase-velocity sign and the `−2π` full-turn limit are inherited from the unperturbed map.

What remains open — and this study does not claim otherwise:

- **The analytic hypothesis.** The confinement theorems are conditional: *if* a conserved current balance holds on a prime-indexed family, *then* `re s = 1/2`. Proving that such a balance actually holds for the zeros of the Riemann zeta function is the open analytic problem. This study formalises the algebraic consequence, not the analytic premise.
- **Infinite-prime extension.** The conserved-current confinement is proved for finite index sets (via `Fintype`) and for summable families. The passage from finite truncations to the full Euler product remains analytic.
- **Spectral realisation.** The dissipative-inlet theorems show that a strictly dissipative operator cannot have a pseudo-Hermitian intertwiner in finite dimension. Constructing the infinite-dimensional operator realisation of the DAZE framework remains open.

## Reproducible build

Pinned toolchain: Lean `v4.36.0`. The core calculus (`SignedDefectCalculus.lean`) needs no Mathlib; the five DAZE modules import Mathlib.

```bash
# Set the toolchain
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
export PATH="$LEAN_SYSROOT/bin:$PATH"

# Point LEAN_PATH at Mathlib and the study directory
MATHLIB_LIB="<path-to-mathlib>/.lake/build/lib/lean"
export LEAN_PATH="$MATHLIB_LIB:$(pwd)"

# Compile in dependency order (output to a scratch directory outside the repo)
mkdir -p /tmp/sd_olean
lean -o /tmp/sd_olean/SignedDefectCalculus.olean SignedDefectCalculus.lean
lean -o /tmp/sd_olean/DazeConservedCurrent.olean DazeConservedCurrent.lean
lean -o /tmp/sd_olean/DazeContinuumSeam.olean DazeContinuumSeam.lean
lean -o /tmp/sd_olean/DazeCounting.olean DazeCounting.lean
lean -o /tmp/sd_olean/DazeSchurDichotomy.olean DazeSchurDichotomy.lean
lean -o /tmp/sd_olean/SignedDefectDazeBridge.olean SignedDefectDazeBridge.lean

# Kernel re-verification with leanchecker
leanchecker -v SignedDefectCalculus
leanchecker -v DazeConservedCurrent
leanchecker -v DazeContinuumSeam
leanchecker -v DazeCounting
leanchecker -v DazeSchurDichotomy
leanchecker -v SignedDefectDazeBridge
```

Each file ends with `#print axioms` commands for its headline theorems; the output should list only `propext`, `Classical.choice`, and `Quot.sound` (the core calculus uses a subset thereof). No `.olean` files are committed.
