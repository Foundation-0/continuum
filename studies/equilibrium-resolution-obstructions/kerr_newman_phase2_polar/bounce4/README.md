# Bounce 4: fourth-peak study of the charged spinning interior

This directory holds the bounce-4 study: exact and numerical results for the charged, spinning black hole interior under the clock wall, extending the third-bounce preregistration in the parent directory. The clock wall is a prescribed energy cap that oscillates in time; the phase counts its cycles.

Here Q is the charge, a is the spin, and E_c is the wall strength. The directory contains a CPU solver, a verifier that replays the recorded results, the recorded results, and a full report.

## Files

- `solver_bounce4.py` - CPU solver for the rotating interior and the charged spherical sector. Needs Python 3.10+ and a C++17 compiler for the rotating runs.

- `verify_bounce4.py` - fast replay verifier, standard library only. Recomputes every recorded check from the reassembled `BOUNCE4_RESULTS.json.part00` through `.part06` and runs 228 negative-control mutations.

- `BOUNCE4_RESULTS.json.part00` through `.part06` - ordered byte fragments of the original JSON trajectories, extrema and grid comparisons. Concatenate in name order to a scratch file to recover the original JSON byte-for-byte: `cat BOUNCE4_RESULTS.json.part* > /tmp/BOUNCE4_RESULTS.json`. The verifier checks its original SHA-256; `SHA256SUMS` pins each fragment.

- `REPORT.md` - full write-up: exact theorems, numerical method, tables, and limits.

- `SHA256SUMS` - checksums for every file in this directory.

## Headline results

- The registered benchmark (Q, a, E_c) = (0.9, 0.1, 30) reproduces all seven third-bounce checks T1-T7. The worst discrepancy between the 800- and 1120-point grids is 0.0341%.

- At a smooth axial peak the shear rate direction is exactly (1, 1, -2)/sqrt(6), up to a curvature-dependent magnitude.

- In vacuum the clock reflection maps Kasner exponents p_i to 2/3 - p_i. The map is an involution, so the clock alone does not select one Kasner angle.

- In the charged spherical sector there are infinitely many clock peaks, with radii growing as r_{k+1} ~ (128/27)^{1/3} E_c r_k^3.

- At a common lower wall E_c = 1 the third-peak twist share depends strongly on spin: 7.64e-7 at (0.9, 0.1), 0.07761 at (0.2, 0.9), and 0.07571 for pure Kerr at (0, 0.9), non-monotonic in spin at fixed Q = 0.2.

- Five rotating controls, three at E_c = 1 (A1, E1, G1) and two at E_c = 0.3 (C03, D03), cross phase 3 and reach a fourth peak at phase 3.9, with under 0.05% grid agreement.

- The two high-spin E_c = 100 runs remain unresolved. The solver approaches phase 2 but angular-momentum drift at the endpoints is unacceptable, and no data are interpolated across the gap.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_bounce4.py
```

The verifier prints one line per check and exits nonzero on any failure. All 228 negative controls must be killed. `REPORT.md` section 8 lists the full reproduction commands, including the solver runs, which are expensive.

## Limits

All numerics are floating point. There is no proof of global convergence, and the inter-grid tables are differences between grids, not error bars. The E_c = 100 crossings are unresolved, and no all-spin emptying theorem is claimed.
