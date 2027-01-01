# Staging and replay

The eight-file payload ships as a new subdirectory under `studies/entropic-madelung-equilibrium/analysis/` in continuum #103. It stays separate from the older compiled Lean package there. The opening section of the report is the review note for #102, #104 and gravity #41.

## Allowlist

- `REPORT.md`
- `verify_clock_wall.py`
- `R4.txt`
- `ClockWallObstructions.lean`
- `lakefile.toml`
- `lean-toolchain`
- `STAGING.md`
- `SHA256SUMS`

The manifest covers the other seven files. The payload is self-contained; no reference checkout, development environment, scratch output or log is included.

## CPU replay

With Python 3.13.18 and uv, a clean replay is

```sh
set -eu
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
uv venv --python 3.13.18 .venv
uv pip install --python .venv/bin/python sympy==1.14.0 mpmath==1.3.0
P=.venv/bin/python
V=verify_clock_wall.py
"$P" -I -B "$V" --expect REPORT.md > .venv/plain.txt
"$P" -I -O -B "$V" --expect R4.txt > .venv/optimized.txt
"$P" -I -B -W error "$V" --expect > .venv/strict.txt
for mode in plain optimized strict
do
    cmp R4.txt ".venv/$mode.txt"
done
```

The verifier reads only its optional expected-output file. Plain, optimized and warnings-as-errors stdout are byte-identical and match `R4.txt`. An output mismatch or failed check exits nonzero. The three upstream comparison scripts were run separately with NumPy 2.3.5. Both clock-wall PR runs passed and the connections PR run passed 36 of 36 checks.

## Adversarial checks

The following isolated edits were made in memory, one per test, under optimized Python. Each triggered an arithmetic failure. The edits are absent from the payload.

| Changed term | Detection |
|---|---|
| Stream sign in the shear equation | Scale variation |
| Clock pressure coefficient from 4/3 to 2 | Stress conservation |
| Charged response from 3H minus q to 3H plus q | Second radial derivative |
| Maxwell dipole mixing from 8 to 4 | Direct action contraction |
| Quadrupole denominator from 6r to 5r | Maximal graph equation |
| Double the forward shift while leaving its inverse fixed | Permutation check |
| Reverse the mass derivative term of magnetic Weyl curvature | Riemann component 0123 |
| Reverse the angular Ricci source | Null-frame Ricci tensor |
| Shell tangent from f/2 to f/3 | Ori first integral |

## Formal source status

`ClockWallObstructions.lean` targets v4.37.1 with only `import Init`. `lake build --wfail` passes with zero warnings and `lake env leanchecker --fresh ClockWallObstructions` exits 0. All 25 theorems depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); there are zero custom axioms and zero `sorry`, `admit`, `unsafe`, `native_decide` or `partial`.
