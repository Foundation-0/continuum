# Exact operator frontier · reproduction receipt

[Proofs and horizon map](NS388_GR390_ANALYTIC_FRONTIER.md) · [Sieve](RECURSIVE_WHY_PEEL_PDE_FRONTIER.md) · [Audit](PDE_FRONTIER_ADVERSARIAL_AUDIT.md)

[388](NS388_SOURCE_NOTES.md) and [390](GR390_SOURCE_NOTES.md) give raw source ranges for all eleven preprints.

H gives the exact Galerkin error and first safe weighted triple dwell 32.

B gives positive and negative full gaps with two and three tail blocks respectively.

C gives a sharp ratio infimum of $1/2$ and four integer windows $\{2\},[8,12],[18,44],[122,207]$.

D gives the sharp endpoint noise budget $4/81$ at $C=1,p=1/5$.

Run both files in each mode below using only the standard library.
```sh
for f in verify_ns388_gr390_frontier.py verify_ns388_gr390_independent.py; do
  python3 -I -B "$f"
  python3 -I -O -B "$f"
  python3 -I -B -W error "$f"
done
sha256sum -c SHA256SUMS.txt
sha256sum -c SOURCE_SHA256SUMS.txt
```
PASS · 1377 matched pairs, eight rejected mutations, independent checks including three modular minors.

Per file all three runs exited zero with identical stdout, 0 B stderr and PYCACHE=0. Source hashes require the local references.

**NO_FORCED_LINK** to global regularity, blowup, vacuum evolution or cosmic censorship.
