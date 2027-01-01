# Finite equilibrium synthesis receipt

- [Study](CONTINUUM_EQUILIBRIUM_RESOLUTION_SYNTHESIS.md) and [T1-T4 sieve](RECURSIVE_WHY_PEEL_CONTINUUM_SYNTHESIS.md).
- C1 gives $R^*=3$ for the rotating prefix family. Both defects fall from $1/2$ to zero.
- C2 gives opposite full gap signs for two and three tails and first safe integer dwell 32.

- C3 proves the equivalence for the conserved cycle mean on laws and the phase label. A fixed scalar requires fiber constancy.
- [Primary verifier](verify_continuum_synthesis.py) covers 395 systems under two weight rules. The original authors reported a separate one-off manual run of 12 single-change mutations (listed in the sieve); no mutation harness is shipped and that run is not reproduced by the normal command.
- [Independent verifier](verify_continuum_synthesis_independent.py) covers 6635 systems. See the [audit](CONTINUUM_SYNTHESIS_ADVERSARIAL_AUDIT.md).

- Both scripts use standard library integers and fractions. No bare assertions or floating constants occur.
- Run each script with `-I -B`, `-I -O -B` and `-I -B -W error`.
- All six runs passed in this folder, which ships without the optional reference directory. Only the local source-quotation checks depend on that tree, and they skip cleanly when it is absent.

- Each script gave byte-identical output across modes, 0 B stderr and PYCACHE=0.
- `SHA256SUMS.txt` covers every file in this folder except itself, including this receipt. Run the checksum check from this directory.
- `NO_FORCED_LINK` applies throughout.
