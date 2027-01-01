# Verification receipt

The constructed return, sharp resolution laws and `NO_FORCED_LINK` boundary are proved in the main paper.
The source ledger has 43 verbatim line fragments across 16 supplied `openai/math` manuscripts.
The recursive sieve covers T1-T4. The independent audit records separate checks and limitations.

| Verifier | Checks | Standard output bytes | SHA-256 of standard output |
|---|---:|---:|---|
| `verify_unified_blowup_computation.py` | 33,608 | 216 | `bd09008aecb11e30366ccaca86ea6aa2939af01148dedc35f5f7d5840fde8354` |
| `verify_unified_blowup_computation_independent.py` | 802,013 | 168 | `250693ac95bf07f869026a969c655de9d4c7438c2aeaa0ae88958f2dae4cfc29` |

Each standalone script passed with `-I -B`, `-I -O -B` and `-I -B -W error`.
Output was identical across modes per script. Each run had 0 B stderr and exit status 0. `PYCACHE=0`.
Both use standard-library integer and rational arithmetic. Syntax checks found no bare assertions or floating-point literals.
`SHA256SUMS.txt` covers the six deliverables including this receipt, excluding itself and the source snapshot.
The finite checks do not certify the physical manuscripts or a common physical realization.
