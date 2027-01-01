# Independent audit of the switched return

**Finding.** The finite theorems survive the tests below with the stated choices of metric, observation, signed transfer and clock. The construction connects specific algebraic operations. The three physical realizations remain outside the result. The status of each such inference is `NO_FORCED_LINK`.

## Source audit

The original audit reports checking all 43 contiguous quotations against the numbered raw lines of all 16 files in the [source ledger](UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md). That source snapshot is not included or pinned, so the quotation check cannot be independently replayed from this repository. The file keys below use that ledger's paths relative to `refs/preprints/`. I also read the surrounding passages, including the additional unquoted ranges. These checks concern what the manuscripts say and the validity of the stated extractions. They give no independent certification of the manuscripts' global proofs.

| Lines checked | What survives extraction and where it stops |
|---|---|
| F1:155-190 | The derivative at fixed height has a square-zero increment. Phase averaging and selective damping of the fast oscillation enter the return argument. The two-component filter is an added choice. |
| F2:14038-14060 | The displayed symmetric matrix factors into a shear and its transpose. The covering torus is auxiliary and the disk program approximates a slowed map. |
| F3:370-381,18703-18717 | Squaring the principal generator gives the signed gap $E^2-d^2$. At $d=E>0$ it gives a nilpotent generator in the specified frame. The later Hamiltonian includes a scale factor and a diagonal correction. |
| F4:387-411,1366-1387,18479-18480 | The displayed predictor needs the last correction. The clock is formal. Fixed-profile energy scales as length, while velocity scales as its reciprocal. The residual remains infinite dimensional. |
| F5:237-246,1934-1942,2087-2117 | Returning profiles, finite nondecaying directions and a local tracking graph are separate assertions. The constructed graph is linear for a prescribed word. |
| G1:11434-11449 | The shrinking center has a positive quadratic coefficient. Expansion reverses its sign. The tangent source loses the order-zero contraction bound. |
| G2:323-342 | The existence statement starts with a smooth regular past leg and restricts the news. No finite spectral data ensure such a development. |
| G3:1167-1179,1193-1203,1720-1733,1760-1764 | Interior and exterior rate conditions differ. The contact quotient is the scaled inverse transpose, with another multiplier line. Triangular form permits zero shear. |
| G4:206-255,571-599 | The stable generator is chosen before the small parameter. The interior estimate loses a derivative. The projected quadratic coefficient gives no invariant nonlinear subspace. Full-history cancellation and its delayed approximation differ. |
| G5:234-247,260-266 | An echo multiplies model curvature by $e^{4P}$. The emitter law also has a sign-changing profile, a clock asymptotic and an error term. Only the scale exponent transfers. |
| G6:30533-30560,35161-35169,35234-35239 | The added contracting coordinate proves a plaque statement. The named sink on an inner horizon is a saddle in full phase space. The plaque construction does not identify the two objects. |
| N1:2625-2639 | The free split identifies binding magnitude at zero total energy. Recovering duration from winding needs a twist. |
| N2:98-134,15909-15936 | Physical approximation has negative energy and disjointness hypotheses. The affine digit cut is exact on separated strings. The constructed tape assumes exact storage. |
| N3:110-132,635-672,9573-9577,10202-10203,10772-10782,11200-11220 | Total mass is one. A half-mass triple with speed parameter $2A$ has binding magnitude $A^2$. The sensor also moves the base. Both reads need margins. The ideal permutation and the physical success set have different guarantees. |
| N4:128-148,1623-1656,1664-1676,1695-1725 | A block of 23 encounters scales speed by $2^{8b}$, the local time unit by $2^{-24b}$ and the flight weight by $2^{-b}$. Replay gives eventual finite certification. The output law requires no assignment of individual launches to programs. |
| N5:98-100,145-148,368-375 | The ordering agrees with the ledger. Loss of tightness in a semiclassical limit under a zero-collision assumption supplies no finite entropy jump. |

### Exact identifications

* With the scalar history consistent and forcing zero, the G4 reading $x_i/A-u_{i-1}$ equals the F4 delayed state. Omitting a nonzero history term or adding a nonzero forcing residual breaks this equality. A reversible cell permutation can reset a projected register by moving its former value into a spare register.
* The F4 shear acts exactly on the N3 sensor coordinates $(q_1,p_1)$ for fixed $g$. The sensor preserves $g,p_1$ and changes $q_1$. Dividing the G4 linear block by $1-\sigma$ gives shear parameter $k\sigma/(1-\sigma)$ at fixed $k$. This calculation grants no free choice of large shear at admissible small $\sigma$.
* The G3 pairing scales correctly with tangent $B^{-1}$ and dual $\eta B^*$. The dual of a product reverses order. A large norm can occur in a decaying sequence. Growth of an operator norm also does not imply growth for every input.
* The lattice permutation specializes the shear inside the switched return. Its counting measure is invariant. Damping, arbitrary finite table edits and the choice of a future word's stable graph do not acquire that invariance.

## Independent verification

The [independent script](verify_unified_blowup_computation_independent.py) uses only standard-library integers and rational fractions. I wrote it from the formulas and raw sources without reading the other implementation. It runs without local imports, shared fixtures or generated test vectors. Its controls raise on unexpected agreement. Counts describe finite regression coverage and include repeated checks on individual states.

| Test | Independent comparison |
|---|---|
| Dynamics | Apply the shear, pause, reverse shear and turn to points. Recover trace, area and Gram coefficients from the images. Test both metric choices, cone boundaries, pulse cuts and grouped clocks. Check the ordered dual on 254 nonempty binary words through length seven. |
| Stable slopes | Pull back each of the two terminal invariant lines by collinearity. Sort all 510 prefix intervals through depth eight. The closest separation is $d r_1^{n-1}$. At half that separation the two endpoints admit the very same reading. This is a full binary shift bound. |
| Gates | Compare 1,350 rational stack edits with symbol-string edits, including empty stacks. Test 2,048 rows across all three-input Boolean tables. Run halting and continuing examples with the transfer and dual registers. Test sign ties, a changed second read, a weak pulse and loss of storage precision. |
| Observation | Count every source and destination fiber on 383 low-bit partitions with specified shears. Check high-bit partitions, path posteriors, a noncyclic ambient group with incomparable observation kernels, cyclic schedules, pre-wrap separation and exact recurrence. |
| Equilibrium | Average translated point masses and skew laws on cosets. Compare entropy using $\prod c_i^{c_i}$ at common total count. Exhaust all labeled partitions and permutations through four states. The first split needs three states, or four with equal cell sizes. |
| Obstructions | Test the heat residual at initial time, the flat-slice constraint, radial energy and the zero-shear continuation. The continuous equations and the quantifier over all prefix lengths require the proofs. |

## False-bedrock sieve

All six sections of the [recursive sieve](RECURSIVE_WHY_PEEL_BLOWUP_COMPUTATION.md) contain T1 through T4. I checked the following stopping points.

| T1 prototype | T2 change | T3 attempted inference | T4 conclusion |
|---|---|---|---|
| Shear and pause | Transport the metric | Drop the turn or replace the clock | Reuse and summable time are separate premises. |
| Signed transfer | Normalize by $A^2$ | Bound both energies by a positive total | Compactness applies to normalized data. The binding term has a pole. |
| Contracting graph | Reverse dual order | Identify a transient with a horizon | The threshold controls the specified product only. |
| Two stacks | Digits versus strings | Keep only fixed storage precision | Read margins do not bound required memory. |
| Uniform cell | Change bits or retain a path | Refresh the hidden coordinate at each step | Conditional averaging has a coset equilibrium. Exact evolution can echo. |
| Physical completion | Vary the omitted fields | Infer dissipation, constraint propagation or collision avoidance | All eight truth patterns occur over a common bare record. |

The finite-prefix obstruction concerns forward-computable data in an enlarged alphabet. An exact limiting slope would identify an entire binary word. It is excluded from those prefix data. The independence argument allows off-shell fields and separate radial solutions. It leaves uniqueness and evolution for a fixed physical Cauchy problem untouched.

## Reproduction

I ran each script with `-I -B`, `-I -O -B` and `-I -B -W error`. Every run exited zero. Standard output matched byte for byte across the three modes of each script. All six standard error streams were empty and the workspace contained no bytecode caches (`PYCACHE=0`).

| Script | Checks | Standard output bytes | SHA-256 of standard output |
|---|---:|---:|---|
| Primary | 33,608 | 216 | `bd09008aecb11e30366ccaca86ea6aa2939af01148dedc35f5f7d5840fde8354` |
| Independent | 802,013 including 993 controls | 168 | `250693ac95bf07f869026a969c655de9d4c7438c2aeaa0ae88958f2dae4cfc29` |

The release manifest covers this audit, the theorem paper, the recursive sieve, both scripts and the receipt. Check it from the release directory with `sha256sum -c SHA256SUMS.txt`.
