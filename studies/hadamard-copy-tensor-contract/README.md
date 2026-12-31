# Hadamard copy-tensor-contract (`hadamard-copy-tensor-contract`)

This study isolates the exact common operation behind a family of Gram-matrix
phenomena: copy a label, tensor its features, and contract. All certificates
are exact integer or rational arithmetic, verified by two standalone scripts
(`verify_why_peel_hadamard_mechanism.py` for `WHY_PEEL_BEDROCK.md`,
`verify_nn_bilinear_peel.py` for `NN_BILINEAR_AND_QUANTIZATION_PEEL.md`).

## Coordinate-free bedrock

For a label set `I` with free space `L = K[I]`, feature maps `f: L -> U`,
`g: L -> V` and a contraction `c: U x V -> W`, the operation is
`L -> L x L -> U x V -> W` via the diagonal `D_I`, `f x g` and `c`. The
tensor square splits canonically into `Sym^2` and `Alt^2`:

- `Sym^2`: the diagonal Hadamard pullback `G o G = D^T (G x G) D`. For
  trace-one PSD `S` of order three, with `E = e_2(S)`, `F = det S`,
  `r^2 = 1 - 3E` and `D = det(3S - I)`, the exact envelope is `|D| <= 2 r^3`.
  On the axial family the Sharaf al-Din al-Tusi cubic margin is
  `1/27 - F(s) = 2(s - 1/3)^2 (s + 1/6) >= 0`, and the Khayyam conic-tangency
  cusp is the pencil discriminant `Delta = 27(4 r^6 - D^2) >= 0`.
- `Alt^2`: transpose rigidity, `rank(SWAP_M - P x Q^T) >= C(M,2)` for all
  square `P, Q`, with equality at `P = Q = I`.

## Three-way locus lock on the 3D envelope

The square incentre Gram at `tau = -1` (unit-bar recurrence, `H -> -1/256`),
the five-row block at the singular median `D = 0`
(`s = (4/9, 1/3, 2/9)`, `E = 26/81`, `F = 8/243`), and the heptagon cone at
`tau = +1` (spectrum `(1/2, 1/4, 1/4)`, `E = 5/16`, `F = 1/32`).

## Two-sided Hadamard polarity inside DNN \ CP

- The nine-row integer seed has permanent completely positive exponent
  `k = 3` inside `CP_9`, beating the positive-diagonal dominance threshold
  `73` and the even correlation dominance test `120`.
- The five-row block heals immediately at `k = 2`.
- A rational curve `Z(s) = (G + s G_2) (+) s^2 B` stays inside `DNN \ CP`
  with an explicit neither-exposing-nor-healing gap: exposure ends between
  `(2, 3)/10^10`, healing starts between `(1/400, 1/390)`.

## Neural-network lifts and quantization geometry

Exact bilinear lifts: `ReLU^2 = D(x)(x o x)`, SwiGLU `u o v = Delta^*(u x v)`,
rank lift `3 -> 6` with Frobenius metric `(1,1,1,2,2,2)`, softmax cubic
obstruction `-1/48`, and the `N = 3` multi-Kronecker swap residual `351 > 271`.
Quantization: damping `H_a = (H + a hbar I)/(1 + a)` shrinks `r^2` at fixed
`tau = +1`, while an orthogonal Hadamard basis change flattens `kappa_diag` for the specific 4x4 diagonal spike tested (the inverse rotation increases it). The 3x3 `(E, F, tau)` invariants concern a separate dimension-three spectral calculation, not this spike. Honest disanalogies: softmax is non-polynomial, signed weights
break `DNN`/`CP` cone duality, and fixed-matrix cone theorems are not SGD
dynamics.

## Reproducing locally

```bash
python3 -I -B verify_why_peel_hadamard_mechanism.py
python3 -I -O -B verify_why_peel_hadamard_mechanism.py
python3 -I -B -W error verify_why_peel_hadamard_mechanism.py
python3 -I -B verify_nn_bilinear_peel.py
python3 -I -O -B verify_nn_bilinear_peel.py
python3 -I -B -W error verify_nn_bilinear_peel.py
```

All three modes give rc=0, empty stderr and byte-identical stdout per script.
Common stdout SHA-256: `e014ce911503ef6a12ce33fba934644c5646d60b8029e0edcca509d77e6d1e16`
(bedrock, ends in `PASS`) and `85feb3d7158609e1db6e34def06e1a78f8d9e9c25babcc3ae61c2f278a12f2e3`
(NN, ends in `CHECKS=213 FAILURES=0`). License: Apache-2.0.
