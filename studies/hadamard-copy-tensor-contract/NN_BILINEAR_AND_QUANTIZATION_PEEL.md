# NN and Quantization Hadamard Why-Peel: Exact Verifier Results, Identities, Disanalogies, Unlocks

## 1. Verification Status (R4 Strict Modes)

The exact verifier `verify_nn_bilinear_peel.py` (integer and `Fraction` arithmetic only, zero floats, zero complex, zero bare asserts, deterministic stdout, AST self-audit) was run under all three strict R4 modes with `/usr/bin/python3` (the script imports only `fractions` and `ast`, so no numpy/scipy venv is needed):

- Mode 1: `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`
- Mode 2: `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B`
- Mode 3: `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error`

Results, identical across all three modes:

- Return code: `rc = 0` in every mode.
- Stderr: empty (0 bytes) in every mode, including under `-W error`.
- Stdout: bit-identical across all three modes (verified with `cmp`), SHA-256:
  `85feb3d7158609e1db6e34def06e1a78f8d9e9c25babcc3ae61c2f278a12f2e3`
- Final line: `CHECKS=213 FAILURES=0`.
- Bare `assert` statements in source: 0 (grep count 0, and the V9 AST audit independently confirms `asserts=0`, `floats=0`).
- No bytecode cache produced (`-B` plus `PYTHONDONTWRITEBYTECODE=1`; directory checked clean after the runs).

Verifier script SHA-256: `27b0e46ec021864aa54a8201f7e3f65e3a20cf9e0b7a9dbd61a939d4b7f5776c`.

## 2. Exact Results Verified by the Script

All numbers below are exact rationals or integers produced by the run.

**V1 Diagonal pullback, Khatri-Rao rank lift, polarization.**
- Diagonal pullback equals entrywise product: `Delta^*(u x v) = u o v` exactly.
- Polarization identity: `u_i v_i = ((u_i + v_i)^2 - (u_i - v_i)^2)/4` exactly.
- Gram Hadamard square is a Gram matrix of Khatri-Rao rows: `G o G = (V odot V)(V odot V)^T` (verified at r=3, n=6 and r=2, n=3).
- Rank lift: `rank(G) = 3` but `rank(G o G) = 6 = r(r+1)/2`; at r=2, n=3 the lift is `2 -> 3`.
- Operation count: d=4 entrywise multiplications versus d^2 = 16 full tensor multiplications (`4 < 16`).

**V2 Two-sided Horn polarity with own PSD witnesses.**
- 5x5 Horn copositive matrix H against an exposing Gram witness: degree-1 pairing `+429`, degree-2 (Hadamard-squared) pairing `-347` (sign flip).
- Against a healing rank-1 witness: degree-1 pairing `-4`, degree-2 pairing `+32`; the healed square lies in the completely positive cone CP_5 with an explicit rank-1 nonnegative certificate (squared entries).
- Horn matrix is not PSD: `x^T H x = -4` for `x = (1,1,-1,-1,0)`, so COP is strictly larger than PSD; H is copositive on all 32 Boolean vectors (sanity check).
- 9x9 linear copositive witness `2J - 3A` arithmetic re-verified: degree-1 blind value `2*28519976 - 3*18790054 = +669790`; degree-2 exposed value `2*S_all - 3*S_adj = -261387886`; consistency `S_all - 3L = +261387886` and `S_adj = S_all - L`; sign-flip identity `2S - 3(S - L) = -(S - 3L)`.
- Clebsch constant `(K-1)/K^3 = 3/64` at K=4.

**V3 Schur power concentration and attention rows.**
- Entrywise powers concentrate geometrically: ratio `(2/3)^k` exact for k=1..10, and `(2/3)^12 < 1/100`.
- Gram angular amplification: off-diagonal entry `(3/5)^k` exact and strictly decaying for k=1..8.
- Softmax-style row `p = (1/2, 1/4, 1/4)`: sum of squares `3/8 < 1`, row sums to 1; one-hot extreme ray has sum of squares exactly 1; power mass strictly decreasing for k=2..6; argmax concentration ratio `(1/2)^k` exact.
- Attention score matrix `QK^T` with `Q != K` is not PSD: 3x3 augmented determinant `= -1`.

**V4 Sector conditioning before the quadratic lift.**
- Hard 0/1 diagonal mask commutes with the Hadamard product: `(Du) o (Dv) = D(u o v)`, and `(DGD) o (DGD) = D(G o G)D` for idempotent masks.
- Soft gate `g = 1/2` does NOT commute: pre-lift gating squares the gate, `g^2 = 1/4 != g`.
- `ReLU^2(x) = D(x) (x o x)` exactly, where `D(x)` is the 0/1 positive-sector mask: ReLU-squared is a sector-conditioned Veronese square.

**V5 Cubic moment envelope tau, axial boundaries, discriminant bound, Faddeev-LeVerrier.**
- Axial trace-one family `S = diag(t, t, 1-2t)`: at `t = 1/4`, `(E, F, r^2, det(3S-I), tau) = (5/16, 1/32, 1/16, 1/32, +1)`; at `t = 3/8`, `(21/64, 9/256, 1/64, -1/256, -1)`.
- tau sign across the axial family: `+1` at `t = 1/8, 1/4, 5/16`; `-1` at `t = 3/8, 1/2`; undefined at the isotropic center `t = 1/3` where `r = 0`.
- Rank-1 prolate spike `(1,0,0)`: `det(3S - I) = 2` and `D^2 = 4 r^6`, saturating `|tau| = 1`. Oblate corner `(1/2, 1/2, 0)`: `D = -1/4`, also saturating `tau = -1`.
- Discriminant bound on four test spectra: `27 q^2 <= 4 p^3` with `p = 3r^2`, `q = det(3S - I)`, i.e. `|tau| <= 1`; equality holds if and only if an eigenvalue repeats (axial symmetry).
- Faddeev-LeVerrier: for the rotated witness with spectrum `(1/2, 1/4, 1/4)`, `e_2 = 5/16`, `e_3 = 1/32`, identical to the diagonal form; `(e_1, e_2, e_3)`, `det(3S - I)`, and `tr(S^2)` are exactly rotation invariant; the rotated diagonal is flat `(1/3, 1/3, 1/3)` while the axial diagonal is spiky `(1/4, 1/4, 1/2)`; `det(I + S) = 1 + e_1 + e_2 + e_3`.

**V6 Rotation flattens the diagonal only; damping shrinks r and preserves tau.**
- Sylvester Hadamard `H_4`: `H_4 H_4^T = 4 I` exactly.
- Rotating a rank-1 spike by `H_4/2` gives the flat matrix `J/4` (all entries `1/4`); all spectral moments `tr(S)`, `tr(S^2)`, `tr(S^3)` are invariant.
- Diagonal condition proxy `kappa_diag = d * max diag / tr`: `4 -> 1` under the Hadamard basis change (factor d = 4 gain on the per-tensor step proxy `d * max diag`); the per-channel second-moment proxy (trace) is exactly unchanged.
- Damping `H_a = (H + a * hbar * I)/(1 + a)` with `a = 1/2` on `diag(4,1,1)`: `r^2` goes `1/4 -> 1/9`; exact shrink factor `r_a = r * tr(H)/(tr(H) + a * d * hbar)`; `det(3S - I)` goes `1/4 -> 2/27`; both before and after satisfy `D^2 = 4 r^6`, so `tau` stays exactly `+1` (axial radii `r_0 = 1/2`, `r_a = 1/3`, `D = 2 r^3` in both cases).

**V7 Transpose rigidity rank bound, exact over Q and F_3.**
- For M = 2..6 and six adapter families `(P, Q)` (identity pairs, sign-flipped diagonal, scaled diagonal, rank-1 singular, nilpotent pair, nonsymmetric pair): `rank(SWAP_M - P x Q^T) >= C(M,2)` over the rationals, with equality `rank = C(M,2)` at `P = Q = I`.
- `rank(SWAP_M - I) = C(M,2)` and `rank(SWAP_M + I) = M(M+1)/2` for all M = 2..6.
- Over `F_3` at M = 9: `rank(SWAP_9 - I) = 36 = C(9,2)`.
- Kill arithmetic: `M^2 - 5M - 2` is `+34 > 0` at M=3 and `-6 <= 0` at M=2; the barrier `36 > 2*9 + 1 = 19` kills at m=3 while `6 <= 2*4 + 1 = 9` survives at m=2.

**V8 Exact Kronecker and LoRA approximation distances to SWAP.**
- Van Loan rearrangement isometry: `||SWAP_M - P x Q^T||_F^2 = ||R(SWAP_M) - vec(P) vec(Q)^T||_F^2` exactly, for M = 2..5 and multiple (P, Q) pairs; `R(SWAP_M)` is a 0/1 permutation matrix with `R^T R = I`.
- Minimum Frobenius error: `min ||SWAP_M - P x Q^T||_F^2 = M^2 - 1`, attained at `P = Q = J/M` (all-entries `1/M`); `P = Q = I` is never better.
- `SWAP^T SWAP = I` (all singular values 1), so a rank-1 additive (LoRA-style) update has error^2 `= M^2 - 1`.
- R-term Kronecker sums at M=3: error^2 `= M^2 - R` exactly for R = 2 and R = 3, matching the rearranged rank-R witness.

**V9 AST self-audit.** Zero float/complex literals, zero `assert` nodes, zero `numpy`/`math`/`decimal` imports (only `fractions` and `ast`), zero em/en dashes in source.

## 3. Three Genuine Exact-Operator Identities (Math to Neural Networks)

**Identity 1: Gated bilinear pullback = diagonal pullback = Veronese lift with Khatri-Rao rank identity.**
In SwiGLU-style gated layers the branch product `u o v` is literally `Delta^*(u x v)`, the pullback of the tensor product along the diagonal. The verifier proves the exact operator chain: `u o v = Delta^*(u x v)`, polarization `u_i v_i = ((u_i+v_i)^2 - (u_i-v_i)^2)/4`, and for Gram matrices `G o G = (V odot V)(V odot V)^T` with rank lift `r -> r(r+1)/2` (verified `3 -> 6` and `2 -> 3`) at cost d entrywise multiplications instead of d^2 tensor multiplications. `ReLU^2(x) = D(x)(x o x)` is the same identity with a hard sector gate in front, The product is bilinear in branch outputs `(u,v)`, and with linear branches it is quadratic in x. Nonlinear SwiGLU branches are not in general a degree-2 Veronese map of x; squared-ReLU uses a piecewise quadratic mask.

**Identity 2: Hadamard power sign tests and separate spectral/damping examples.**
The verifier proves the two-sided sign flip exactly: a fixed copositive witness paired against a Gram matrix flips sign between degree 1 and degree 2 (`+429 -> -347`, `-4 -> +32`, `+669790 -> -261387886`), The two signed 5x5 examples are not DNN and every odd power retains negative entries, so no permanent CP healing follows for them. The DNN nine-row seed has the separate CP-tail and threshold certificates in WHY_PEEL_BEDROCK.md. These are distinct from the cubic envelope and no coupling is established. On the envelope side, the prolate outlier spike `(1,0,0)` saturates `tau = +1` with `det(3S-I) = 2`; a Sylvester Hadamard rotation flattens the diagonal for the tested 4x4 spike (`kappa_diag 4 -> 1`, spike becomes `J/4`); the reverse change raises it. Spectral moments are invariant under orthogonal conjugation in the applicable dimension; the 3x3 tau does not apply to this 4x4 spike; and damping `H_a = (H + a*hbar*I)/(1+a)` shrinks the axial radius by the exact factor `tr(H)/(tr(H) + a*d*hbar)` (`r^2: 1/4 -> 1/9`) while `tau` stays exactly `+1` because both endpoints saturate `D^2 = 4r^6`. For quantization this says: Hadamard rotation can change the diagonal outlier structure that entrywise quantizers see, while the rotation-invariant cubic skewness tau is untouched, and `H + aI` damping reduces spread r at fixed tau.

**Identity 3: Transpose rigidity rank barrier `rank(SWAP_M - P x Q^T) >= C(M,2)` with exact Frobenius distances, as a Kronecker/LoRA rank barrier for cross-head routing.**
SWAP_M is the exact operator for cross-position (cross-head) token mixing. The verifier proves over Q for M = 2..6 across six adapter families, and over F_3 at M = 9 (rank 36), that no single Kronecker factor `P x Q^T` comes within rank `C(M,2)` of SWAP_M, with equality at `P = Q = I`; and it computes the exact approximation distances: best single Kronecker term `M^2 - 1` (attained at `P = Q = J/M`), R-term Kronecker sum `M^2 - R`, LoRA rank-r additive update `M^2 - r`, all via the Van Loan rearrangement isometry. Any low-rank Kronecker or LoRA adapter implementing cross-head routing therefore faces an exact, field-independent rank barrier, not a heuristic one.

## 4. Three Honest Disanalogies

**Disanalogy 1: softmax and exp are non-polynomial; the Veronese cone closure does not apply.**
The verifier can only confirm polynomial shadow facts about attention rows (sum of squares `3/8 < 1` for a softmax-style row, strictly decreasing power mass, `(1/2)^k` argmax concentration). The `exp` in softmax breaks finite-degree polynomial closure, so no exact cone identity exists between softmax attention and the Hadamard/Veronese machinery; only the bilinear score matrix `QK^T` and gated products `u o v` are exact operator matches, and `QK^T` with `Q != K` is provably not even PSD (determinant `-1`).

**Disanalogy 2: signed weights versus nonnegative DNN/CP cones.**
Cone duality between DNN, CP, and COP requires entrywise nonnegativity of the Gram matrix. Neural weight matrices have arbitrary signs, and the verifier shows the gap is real even in the pure math: the Horn matrix is copositive on all 32 Boolean vectors yet not PSD (`x^T H x = -4`). Any argument that transfers CP-cone healing (`k_dd` diagonal dominance) to signed weight matrices is smuggling, because the nonnegativity hypothesis fails at the first layer.

**Disanalogy 3: non-convex SGD dynamics and vertex-basis non-invariance of entrywise products.**
The exact results are statements about fixed matrices and cones, not about training. SGD is a non-convex iterative dynamic with no exact duality counterpart, so nothing verified here predicts optimization trajectories. Separately, Hadamard products are not invariant under neuron/vertex basis changes `G -> U G U^T`: the verifier shows only spectral quantities (`e_p(S)`, `det(3S-I)`, `tr S^2`, tau) are rotation invariant, while the diagonal (which entrywise gating and quantization actually see) changes completely (`kappa_diag 4 -> 1`). Entrywise Hadamard results are therefore basis-dependent, and any claim that they hold "for the network" independent of basis is false.

## 5. Three Concrete Falsifiable Unlocks with Kill Gates

**Unlock A: per-layer trace-one cubic skewness `tau(S)` plus `k_dd` as a predictor of when Hadamard rotation helps versus hurts quantization.**
Compute, per layer, the trace-one Gram spectrum of the weight or activation covariance, its `tau` (prolate `tau -> +1` marks single-axis outlier spikes) and its `k_dd` (how many Hadamard squares until diagonal dominance). Hypothesis, grounded in the verified facts that rotation flattens `kappa_diag` on the specific tested spike, not all matrices and that prolate spikes saturate `tau = +1`: layers with `tau` near `+1` and large `k_dd` benefit from FWHT/Hadamard rotation before entrywise quantization; layers near the oblate arc `tau = -1` or the isotropic apex gain little or lose. Kill gate: if across a model's layers `tau` and `k_dd` fail to separate the layers where rotation reduces quantization error (KL or perplexity delta) from those where it increases it, with a statistically significant monotone relation, the predictor is dead and we stop using it.

**Unlock B: conditioned diagonal-tensor lift (sector gate, then Hadamard bilinear mix, then polarity control) for bare-metal C++ diffusion and MLP blocks.**
The verifier proves hard 0/1 sector masks commute with the Hadamard product (`(Du) o (Dv) = D(u o v)`, `(DGD) o (DGD) = D(G o G)D`) while soft gates do not (pre-lift gating squares to `g^2`). Build diffusion/MLP blocks that route activations into sectors with hard masks before the bilinear mix, exploiting the exact commutation to keep the lift cheap (d multiplications, not d^2) and test sector-specific behavior; no universal exposing/healing window is established. Kill gate: if sector-conditioned lifts at matched parameter count and matched FLOPs give no measurable improvement (validation loss, KL, or sample quality) over the unconditioned bilinear baseline, and the predicted `g^2` soft-gate penalty is not observable in practice, the unlock is dead.

**Unlock C: transpose-rigidity rank-barrier test `rank(SWAP_M - P x Q^T) >= C(M,2)` on Kronecker and LoRA adapters for cross-head routing.**
Use the verified barrier and exact distances (single Kronecker term `M^2 - 1`, R-term sum `M^2 - R`, LoRA rank-r `M^2 - r`) as a design test: before training any Kronecker or LoRA adapter intended to route information across heads or positions, compute its rearranged rank and its Frobenius distance to the SWAP operator it must approximate; adapters below the `C(M,2)` rank barrier provably cannot represent cross-head mixing exactly. Kill gate: if adapters with rearranged rank R below the `C(M,2)` barrier match full-rank cross-head routing quality on held-out heads and tasks (within noise), the barrier has no practical bite for our stack and the unlock is dead.
