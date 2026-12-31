# Industrial Operators

This package checks equations behind balanced wheels, rotating bodies and shapes printed layer by layer. It follows what stays fixed when a force, phase or rounding error changes. The examples give engineers and machine learning researchers a way to test which parts of those equations carry over to weight compression.

[EXPLORATION.md](EXPLORATION.md) gives the eight domains, the assumptions that limit each transfer and proposed experiments. It also lists all 90 named Lean declarations with their signatures.

## What the package checks

Lean 4.36.0 imports only its standard foundation, `Init`. The proofs cover blocked quadratic minimization, two-plane balance, a two-sided cost minimum, rotating-body energy bounds, residue permutations, cyclic cancellation and equal-weight reductions.

The additive manufacturing proofs check the gyroid ceiling, the Rvachev product and diagonal polynomial, and two filter coefficients.

### D8. Reductive manufacturing

Complementing an opening gives a closing with the reflected cutter footprint. This is the exact additive–reductive dual. For the normalized chatter example with damping ratio `ζ = 1/4`, the checks give the transfer minimum `−4/5` at squared frequency `3/2`, the ball-mill scallop identity and concave gouge wall, and the Taylor tool-life minimum at normalized speed 1.

Bilateral skinning leaves force `−3/4` and zero moment. One-sided skinning leaves force `−3/8` and moment `−21/64`.

The proposed compression experiments have five structural limits.

- Opening uses Euclidean boundaries. Weight selection uses Hessian-weighted error in an algebraic map.

- Chatter has a fixed linear delay model. Quantization-aware training is discrete, nonlinear and stochastic.

- Scallop height measures a chord error. Negative loss curvature marks a saddle direction.

- Skinning bends an elastic plate. LayerNorm and attention can break linear moment cancellation.

- Taylor's exponent models physical wear. Accuracy can change abruptly at compression thresholds.

The Python verifier uses integers and fractions from the standard library. It checks finite examples of the algebra and bounds how much a repeating directional error adds up across 18 rotated layers. At 90° the spin-4 mode adds fully. Its amplitude stays below `37/500` at 67° and below `59/1000` at the golden angle. The certificate records the bounds and the finite inputs.

## Reproduction

Run the commands from this directory. The toolchain file selects Lean 4.36.0 and the Lake configuration treats Lean warnings as errors. The audit prints dependencies for all 70 theorems. The combined set is `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake clean
lake --wfail build
lake env lean -DwarningAsError=true VerifyAxioms.lean
timeout 180s lake env "$HOME/.local/bin/leanchecker" --fresh IndustrialOperators
```

The verifier writes JSON only to stdout, including the final newline, and never modifies the checked-in `INDUSTRIAL_OPERATORS_CERT.json`. The three runs must succeed, leave stderr empty and agree byte for byte with each other and the committed receipt.

```sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B verify_industrial_operators.py > "$out/base" 2> "$out/base.err"
python3 -I -O -B verify_industrial_operators.py > "$out/opt" 2> "$out/opt.err"
python3 -I -B -W error verify_industrial_operators.py > "$out/warn" 2> "$out/warn.err"
for mode in base opt warn; do
  test ! -s "$out/$mode.err"
  cmp "$out/base" "$out/$mode"
done
cmp "$out/base" INDUSTRIAL_OPERATORS_CERT.json
sha256sum "$out/base"
```
