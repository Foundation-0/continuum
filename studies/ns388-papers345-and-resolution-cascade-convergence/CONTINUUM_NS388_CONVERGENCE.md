# Synthetic coarse-graining examples and NS388 comparison boundaries

Companion to `verify_continuum_ns388_convergence.py` (46/46 checks, 3-mode byte-identical,
0 B stderr, PYCACHE=0, pure `int`/`Fraction`, zero bare asserts, zero floats).
All entropy/KL quantities are rational-coefficient sums of `ln(prime)`; their signs and
equalities are decided exactly by clearing denominators and comparing two big integers
(unique factorization). No floating point appears in any exact claim.

## 1. Source map (historical notes; upstream snapshot unavailable)

The preprint files are not included or pinned in this repository. No NS388 operator is identified with the synthetic examples below.

| Stream | Exact operators found | Status |
|---|---|---|
| `continuum` thesis (`thesis/continuum.md:71-75`) | Coarse-graining commutation defect `delta_emg^(k) = sup_x d(pi_k(T_k x), T_{k+1}(pi_k x))` | **Proposal only**, unexecuted (`thesis/README.md:11,13`) |
| [Equilibrium resolution obstructions](../equilibrium-resolution-obstructions/REPORT.md#42-what-a-finite-partition-sees), §§4.1–4.4 | Block coarse-graining pi, uniform lift J, Pi = J pi, coarse entropy/relative entropy and a many-step entropy budget | **Present in this repository**; no identification with an NS388 operator established here |
| Equilibrium draft (`studies/finite-resolution-equilibrium/`) | Thm 1.1 entropy gain `H(Pi Phi mu)-H(mu) = D(Phi mu\|\|Pi Phi mu) >= 0`: **load-bearing hypothesis: Phi is a permutation** (exact non-invertible counterexample in check A6: collapse map on uniform Z/4 gives gain `-ln2 < 0` while `D = +ln2`); Thm 1.2 chain rule; Thm 2.1 defect `R = (pi Phi - Phi_macro pi)`, `R mu = pi Phi(mu - Pi mu)`, `\|\|R mu\|\|_1 <= \|\|mu - Pi mu\|\|_1`; discrete Mori-Zwanzig identity; Obstruction A (periodicity, repeated forgetting) | **Historical draft, absent from this repository**; not independently replayable |
| Family 388 (unforced 3D NS I-V) | Only fully discrete object: Paper III mod-10007 integer-minor certificate (output table d = 4785 / 2802 / 5721). Shell cascades, pressure-feedback gains, amplification factors `e^Lambda = n^A` are analytic PDE estimates with unspecified constants | **Analytic**; no iterable discrete cascade operator |
| Family 390 IV (focused-wave stabilization) | Local value+gradient measurement at foci, quadratic-term control; analytic construction | **Analytic**; no discrete operator extracted |

## 2. Synthetic finite examples (not verified NS388 bridges)

1. **Commutation-defect identity in a finite example.** The thesis `delta_emg` proposal and the
   equilibrium defect `R = (pi Phi - Phi_macro pi)` are the same operator shape
   `d(pi . T, T_macro . pi)`. Verified exactly: `R mu = pi Phi(mu - Pi mu)` (check D1,
   instance value `R mu = (1/4, -1/4)`, plus strict-case instance D3 with `R mu = (0,0)`)

   and the L1 bound at both the equality case (`||R||_1 = 1/2 = ||hidden||_1`, D2, pinned
   tight) and a strict case (`||R||_1 = 0 < 1/2 = ||hidden||_1`, D4) so the inequality
   direction is discriminating.
2. **Generic Mori-Zwanzig projection identity.** The discrete MZ identity
   `Pi U^{t+1} = sum_{s=0}^t [Pi U (Q U)^s Pi] U^{t-s} + Pi U (Q U)^t Q` holds exactly for

   rational linear maps (E1, t = 0..5); the per-step defect `R = Pi U Q` vanishes exactly
   iff `Pi U = Pi U Pi`, equivalently the kernel of Pi is U-invariant. This follows by expanding Q = I − Pi. Commutation is sufficient but not necessary: for m=(1,1,0,0), h=(1,−1,0,0), U=I+h mᵀ/2 has zero defect without commuting. E2 checks this example. These are generic projection calculations, not an identified NS388 pressure operator.
3. **Resolution-horizon masking paradox: exact instances:**
   - *Finite permutation instance* (cat map mod 6, 2x2 cells, resolved cell-uniform start,

     period T = 12): hidden KL `D(mu_1||Pi mu_1) = 3/2 ln 2 > 0` from an exactly zero
     baseline; hidden L1 `0 -> 5/4` (max `3/2`); macro entropy has a monotone window of
     2 steps, then **reverses within the period** (F1-F5).
   - *Exact Q^2 non-normal ratchet* `A = [[1/2, 1],[0, -1/2]]`, `pi(x) = (x1+x2)/2`:
     macro closure is **exact** (`pi . A = (1/2) pi`, defect `= 0` for t = 0..8) and macro

     energy contracts by exactly `1/4` per step, **while** sub-grid shear amplifies by
     exactly `9/4 > 1` and total energy by `5/4 > 1` at step 1 (G1-G6). **Qualification
     (pinned in G7): this is a ONE-STEP non-normal transient**: eigenvalues `+-1/2`
     (trace 0, det `-1/4`, spectral radius `1/2 < 1`), shear2 trajectory
     `1/2, 9/8, 1/32, 9/128` decays below its initial value from t = 2. Any "sustained

     ratchet" reading of instance G is falsified; sustained amplification (`x4`/step)
     exists only in the feedback instance H below.
   - *Repeated forgetting* `mu_{t+1} = Pi Phi mu_t`: macro entropy gain is exactly
     `D(Phi mu_t || Pi Phi mu_t) >= 0`: monotone by construction: while the
     pre-forgetting hidden shear has L1 > 0 at every step, invisible in the macro law (I1-I4).

4. **Synthetic early-warning example.** Feedback
   cascade `m' = m/2 + s/64, s' = 2s` (sub-grid shear feeds macro with gain 1/64),
   `pi(m,s) = m`, fitted macro law `m/2`: the commutation-defect witness
   `delta(t) = s_t/64` is positive from t = 0 and grows by exactly `x2` per step, while
   macro energy `m_t^2` decreases strictly for t = 0..6 and first turns at the exact

   crossover **n\* = 6**; afterwards it grows and ends at
   `E(end)/E(window min) = 8006765785964089/763400617984` (about 10^4) above the masking
   minimum. Sub-grid shear energy quadruples (`x4 > 1`) every step from t = 0 (H1-H6).
   The witness fires at t = 0 < n\* = 6 in the chosen recurrence. The gain and recurrence are synthetic, not an NS388 derivation.

## 3. NO_FORCED_LINK boundaries (zero vocabulary smuggling; all marked in-script, J1/J2)

1. **Local-resolution connection to NS388**: block coarse-graining and uniform lift are defined in [equilibrium-resolution-obstructions, §4.2](../equilibrium-resolution-obstructions/REPORT.md#42-what-a-finite-partition-sees); this study has not established a connection to an NS388 operator.
2. **Coarse-entropy connection to NS388**: [the same study, §§4.1–4.4](../equilibrium-resolution-obstructions/REPORT.md#41-a-sharp-rate-including-its-sign-convention) gives coarse entropy, relative-entropy identities and a many-step budget. No NS388 operator is identified with these quantities here.

3. **NS388 shell-cascade discrete map**: none exists; shells are smooth-cutoff annuli,
   cascade ratios are "approximately" PDE constructions.
4. **NS388 pressure-feedback threshold**: no exact numeric threshold exists; gains are
   soft exponent choices.
5. **NS388 mod-10007 certificate**: the family's only fully discrete object is a

   polynomial-ideal membership certificate; it shares no operator with coarse-graining.
6. **NS390 focused-wave stabilization**: analytic local measurement construction; the
   words "focus"/"stabilization" overlap with observer/resolution vocabulary but no exact
   shared operator was extracted. Not a link.
7. **`delta_emg = 0` implies no cascade**: **falsified exactly** (G6): defect zero

   together with sub-grid shear amplification `9/4 > 1`. The commutation defect alone is
   blind when macro closure is exact; the witness must include resolution refinement
   (hidden entropy / sub-grid residual), not just the defect.
8. **Macro-entropy explosion at finite resolution**: **obstructed exactly** (F6/F7): on a
   finite resolution space, macro entropy is periodic in t (monotone => constant) and

   bounded by `ln(#cells)`; it cannot explode. Apparent macro monotonicity is always
   transient: every monotone window reverses within the period.
9. **Pinsker `sqrt(2D)` bound**: **NO_FORCED_LINK for pure int/Fraction verifiers**:
   `||R mu||_1 <= sqrt(2 D(mu||Pi mu))` compares a rational against a log-sum;
   `e^(rational)` is transcendental, so the cross-type comparison is not decidable by

   bigint products. The exact-arithmetic boundary is the `L1 <= L1` form (D2/D4) plus the
   quadratic twin (C2).
10. **"Sustained ratchet" reading of instance G**: **falsified exactly** (G7): one-step
    transient only (spectral radius `1/2 < 1`); sustained amplification exists only in
    instance H.

## 4. Answers to the mission questions

- **When does coarse-graining mask a non-normal ratchet?** Exactly when the macro
  observable is (nearly) closed under the dynamics while the hidden component is not:
  instance G has *exact* closure (`delta_emg = 0`) with shear amplification `9/4 > 1`;
  instance F has a resolved start (`D = 0`) that develops `D = 3/2 ln 2 > 0` in one step

  while macro entropy moves monotonically for 2 steps. These examples establish existence, not genericity.
- **Can a resolution-refinement / equilibrium-residual witness detect onset strictly
  before macro energy explodes?** Yes: instance H: defect witness positive and doubling
  from t = 0, exact crossover at n\* = 6, explosion ratio about 10^4 after. But the

  witness must monitor the *hidden* quantity (defect against the fitted macro law, hidden
  KL, or MZ memory terms); the bare commutation defect with an exactly-closed macro law
  is blind (boundary 7).
- **Obstruction boundaries** are marked in section 3; some concern source objects not identified in this study, others finite examples.

## 5. Verification strength (adversarial hardening)

Selected ratios and equalities are pinned to exact values: shear ratio
`== 9/4` (G4), energy ratio `== 5/4` (G5), witness growth `== 2`/step (H3), shear
`== 4`/step (H5), crossover `n* == 6` (H1), explosion ratio
`== 8006765785964089/763400617984` (H6), macro contraction `== 1/4`/step (G3). Equality
clauses carry matched nulls on both an equality instance and a strict instance (A2/A3,

D1-D4, E2, I2/I3). Load-bearing hypotheses are demonstrated exactly, not just stated:
the permutation hypothesis of the entropy-gain identity has an exact non-invertible
counterexample (A6: gain `-ln2` vs `D = +ln2`), and the one-step-transient character of
instance G is pinned by its exact eigenvalue and trajectory data (G7). All instances

state their full parameters (matrices, gains, starts, cell sizes) in-script; the reported computations are finite examples rather than a proof of every proposed link.
Infinite-dimensional PDE content of Families 388/390 is explicitly registry-marked
NO_FORCED_LINK rather than verified by finite arithmetic; the registry now carries
10 NO_FORCED_LINK boundaries and 4 SYNTHETIC_EXAMPLE entries.

## 6. Reproduction

```bash
python3 -I -B verify_continuum_ns388_convergence.py          # full report + self-check
python3 -I -O -B verify_continuum_ns388_convergence.py       # byte-identical stdout
python3 -I -B -W error verify_continuum_ns388_convergence.py # byte-identical stdout
sha256sum -c SHA256SUMS.txt
```

All three modes: exit 0, byte-identical stdout, 0 B stderr, no `__pycache__` (PYCACHE=0).
