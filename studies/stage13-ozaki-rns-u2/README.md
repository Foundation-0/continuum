# Stage-13 Ozaki and residue arithmetic guards

This study checks the residue number system (RNS) modulus table and the stage-13 Gram matrix bounds used in the Navier-Stokes blowup certificate. It runs offline with the Python standard library and an optional Julia self-check.

A residue number system replaces wide integer arithmetic with parallel operations modulo small pairwise coprime integers. Ozaki slicing splits wide matrix entries into fixed-bit slices so that each slice product stays an exact binary64 integer.

## What is checked

| Component | File | Result |
| --- | --- | --- |
| Symmetric Ozaki Gram oracle (Julia) | `SymmetricOzakiSchurExact.jl` | 6 slices of 17 bits at order 152,642, 21 upper-triangle products, rejects unsafe binary64 inputs |
| Python/Julia parity check | `verify_julia_exact_parity.py` | When Julia is available, matches 102-bit `BigInt`, `Int128`, and `Rational{BigInt}` checksums; scans for `round(Int64` |
| Residue table and stage-13 guards | `stage13_guards.py` | Verifies 58-channel 180-bit Gaussian plan, `K_BLOCK_MAX = 131056`, and 131-bit deletion and Cauchy gates |
| Algebraic packing references | `algebraic_reference.py` | Dynamic-program optimality proof for 58-channel Gaussian and 57-channel Eisenstein covers; 8-mul Hurwitz and 32-mul Zorn mod-256 references |
| Combined regression runner | `test_rns_stage13_regressions.py` | Runs all Python guards, algebraic references, source scan, and optional Julia parity oracle; reports skipped when absent |

## Residue table and stage-13 bounds

The reference complex modulus table attributed to `residue_product.py` (SHA-256 `abed2cbbc414926dd67afe7dc1d95f9b92c461a9421a1e5008829b1083be71fc`) selects 20 split moduli and 6 inert moduli for 58 channels at 180 bits. If the pinned source is unavailable, the standalone transcription is checked and no upstream cross-check is claimed. An exhaustive dynamic program over all pairwise coprime moduli up to 256 confirms no cover of `2^189 + 2^169` uses fewer than 58 channels.

At stage-13 order `n = 152642`, binary64 exactness allows `beta = floor((53 - ceil(log2(n))) / 2) = 17` bits per slice. Six slices cover 102 bits, and forming `A A^T` over the upper triangle takes 21 slice products.

One saturated slice dot equals `2622329577952322 < 2^52`. Summing two saturated slices before multiplying exceeds `2^53`. Stage-13 entries around 102 bits do not fit in `Int64` and lose precision through `Float64`, so the Julia module accepts `BigInt`, `Int128`, or integer `Rational{BigInt}` and rejects unsafe `Float64` entries.

Signed 8-bit matrix blocks of length `K_BLOCK_MAX = 131056` with worst-case `-128 * -128` corners reach `2147221504 <= 2^31 - 1`, staying inside signed 32-bit accumulation. Length `131072` reaches `2^31` and overflows.

An aligned 131-bit real plan uses 18 moduli and covers its redundant product, while rejecting plans below 131 bits and rows that fail the Cauchy norm bound. Scale `152642 * 10^21` has 87 bits and wraps under 62-bit or 84-bit residue moduli; a 122-bit plan wraps on `2^800 + 1`.

## Standalone algebraic references

`algebraic_reference.py` keeps additive integer references separate from the shipped Gaussian table.

- Eisenstein integers at 180 bits achieve 57 channels (21 split, 5 inert), and Gaussian integers at 256 bits reach 88 channels by dynamic programming versus 89 from the greedy prefix.

- Hurwitz quaternion multiplication uses 8 scalar multiplies against 16 schoolbook multiplies, with exact norm multiplicativity.

- Zorn vector-matrix octonion multiplication uses 32 scalar multiplies against 64 schoolbook multiplies, preserves reduction modulo 256, and verifies all 65,536 mod-2 norm pairs.

## Run

```bash
python3 -I -B algebraic_reference.py
python3 -I -B stage13_guards.py
python3 -I -B verify_julia_exact_parity.py
python3 -I -B test_rns_stage13_regressions.py
sha256sum -c SHA256SUMS.txt
```

Each Python script produces identical output under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. When `stage13_guards.py` detects a local checkout of the pinned `residue_product.py`, it cross-checks the embedded constants and functions against that file. When `julia` is installed, `verify_julia_exact_parity.py` also runs `SymmetricOzakiSchurExact.jl`.
