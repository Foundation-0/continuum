# Observer capture: what an observer takes from the wave in the double slit

**Status:** research note. Written by an AI agent (Claude Code) at the project owner's request, 8 December 2026. Not yet reviewed by a person. The checks are exact algebraic models of a two-path interferometer in `int` and `Fraction` arithmetic. They are not a laboratory result. Not checked by CI. Every mechanism is `N0` ([§10](#10-novelty-and-sources)).

## 1. The proposal

> The reason for the duality of the double slit experiment is that an "observer" simply captures the waveform, therefore disabling the continuity of the wave.

An earlier form of this idea, "observation mechanisms influencing the continuum", was tested in [`expedition-double-slit-continuum`](../../expedition-double-slit-continuum/DOUBLE_SLIT_CONTINUUM_REPORT.md) (`AUDIT-054`). This note takes the new word, *captures*, literally and asks what there is to capture.

## 2. Result in brief

The proposal is right in a precise form, and in that form it is standard quantum mechanics.

- **There are two things an observer can capture: amplitude and a record.** The wave keeps exactly what is left. Wave share, amplitude share and record share sum to one in every case checked (`OC-01`).
- **A captured record can be given back, and the fringes return. Captured amplitude cannot** (`OC-02`). So "disabling the continuity" is not destruction: the continuity has moved into the pair of particle and observer.
- **The capture does not have to happen.** An absorber changes the pattern of the particles it does not absorb (`OC-03`).
- **Fringes never vanish into nothing.** Whatever the wave loses, something holds, whether or not anyone reads it (`OC-04`).
- **A clock carried along both paths is an observer** (`OC-05`). This is where the proposal meets the gravity work of this project.
- **One reading fails:** capture as a local classical jostling of the wave. The earlier expedition already showed that.
- **One thing is not explained:** why each run of the experiment gives a single spot ([§9](#9-what-the-proposal-does-not-explain)).

## 3. Three readings of "captures"

| Reading | What the observer takes | What follows | Verdict |
|---|---|---|---|
| Disturbance | nothing; it jostles the wave | fringes fade, but the delayed-choice results cannot be reproduced (Regime II of the expedition: correlations stay at or below `2`, against `14/5`) | **Fails** |
| Amplitude | the particle itself, some of the time | fewer particles arrive; fringes fade by the imbalance; nothing can be given back | **Holds, but incomplete**: fringes are also lost in experiments that absorb nothing and kick too weakly to matter (Dürr, Nonn and Rempe 1998) |
| A record | a state of the observer that depends on the path | every particle arrives; fringes fade by how well the record tells the paths apart; reading the record the right way returns them | **Holds** |

## 4. The ledger

Check `OC-01`. A detector sits on one path. It passes amplitude `t` (it absorbs with probability `1 − t²`), and its state after a passage on that path overlaps its state after a passage on the other by `c`. For the particles that arrive:

$$\underbrace{V^2}_{\text{wave}} \;+\; \underbrace{P^2}_{\text{amplitude taken}} \;+\; \underbrace{C^2}_{\text{record taken}} \;=\; 1 .$$

`V` is the fringe visibility, `P` the imbalance between the two paths, and `C²` the share of the wave held jointly with the observer. The identity holds exactly in all 25 combinations of `t ∈ {0, ¼, ½, ¾, 1}` and five overlaps, and the visibility read at the screen equals the one computed from the particle's own state.

| Observer | Particles arriving | Visibility | Wave | Amplitude | Record |
|---|---:|---:|---:|---:|---:|
| none | all | `1` | `1` | `0` | `0` |
| takes a record (overlap `3/5`) | all | `3/5` | `9/25` | `0` | `16/25` |
| takes amplitude (`t = 1/2`) | `5/8` | `4/5` | `16/25` | `9/25` | `0` |
| takes both | `5/8` | `12/25` | `144/625` | `9/25` | `256/625` |
| absorbs one slit entirely | `1/2` | `0` | `0` | `1` | `0` |
| takes a perfect record | all | `0` | `0` | `0` | `1` |

On this account duality is a ledger. Wave behaviour is what remains after the two kinds of capture, and particle behaviour is what was captured. The two-part forms are the known ones: with amplitude only, the relation of Greenberger and Yasin (1988); with a record only, Englert's (`DS-N0-04`). The three-part form is Jakob and Bergou's (2003).

## 5. Giving it back

Check `OC-02`. Take the perfect record: every particle arrives and there are no fringes.

- **Read the record across the two paths' states** (along the diagonal). The particles sort into two piles of half each. Each pile shows fringes of full contrast, one the complement of the other. Added together they show none.
- **Read the record for the path.** Two piles again, and no fringes in either.
- **With a detector that also passes only half the amplitude,** the sorted piles show visibility `4/5`. That is exactly `√(1 − P²)`: the record share has returned to the wave and the amplitude share has not.
- **Sorting never changes the unsorted pattern,** in any of the 25 cases. Nothing done to the record can be seen at the screen without the sorting (`DS-N0-10`).

## 6. Capture that did not happen

Check `OC-03`. Send particles through two balanced splitters in sequence, arranged so that one exit is dark.

| Absorber on one path | Absorbed | Bright exit | Dark exit |
|---|---:|---:|---:|
| none | `0` | `1` | `0` |
| passes amplitude `1/2` | `3/8` | `9/16` | `1/16` |
| complete | `1/2` | `1/4` | `1/4` |

With a complete absorber a quarter of the particles leave by the exit that was dark. None of them was absorbed, and none could have got there unless absorption had been possible. In general the dark exit receives `(1 − t)²/4`. This is the interaction-free measurement of Elitzur and Vaidman (1993), demonstrated by Kwiat et al. (1995).

For the proposal: the observer does not have to catch the particle to break the wave. It has to be able to.

## 7. A record nobody reads

Check `OC-04`. Turn the phase on one path by half a cycle at random, with probability `q`, and tell no one. The wave share falls to `(1 − 2q)²`. The missing share, `4q(1 − q)`, is exactly the record share held by whatever decided the turn.

So the first reading of §3 is a special case of the third: jostling is capture by an observer nobody reads. What distinguishes the cases is whether that observer is itself a quantum system. If it is an ordinary classical variable, the pair cannot reproduce the delayed-choice results, which is the expedition's Regime II.

## 8. A clock is an observer

Check `OC-05`. Let the particle carry a clock, and let the two paths differ in elapsed time, as they do when they differ in height. The clock ends with a phase difference `θ` between the paths, and

$$\text{wave share} = \cos^2(\theta/2), \qquad \text{record share} = \sin^2(\theta/2).$$

At `cos θ = −7/25` the visibility is exactly `3/5`. At `θ = π` the fringes are gone: the clock has recorded the path.

This joins the proposal to the gravity notes of this project (`Foundation-0/gravity`, `research/matter-gravity-spacetime-20261208/`, branch `claude/matter-gravity-spacetime-gvvypj` at the time of writing). There, gravity is the slope of clock rate and mass is a rate of ticking. A body with any internal clock, taken by two paths at different heights, is observed by gravity. For a clock at an optical frequency of `5 × 10¹⁴ Hz` near the Earth, the fringes vanish when height difference times duration reaches `9.2 m·s` (computed by that repository's probe). The effect is a published proposal (Zych et al. 2011; Roura 2020).

### The far side of a horizon

The gravity notes take this one step further (`MIRROR_ENTANGLEMENT.md` in the same directory of that repository). A mode on each side of a horizon is in this study's `joint_state(t, 0, 1)`: transmitted amplitude `t`, perfect record. That repository's probe computes the three shares from the far side's state and replays them against `ledger` here. The fractions agree in five cases. On that reading the heat an observer finds beside a horizon is the record share, held by the far side.

### A resemblance that is not a map

The ledger here and the relation `N² + β² = 1` of the gravity map are both sums of two squares to one. That is a resemblance of form. Aletheia's Law 5 gives it no weight until a typed map between them exists.

## 9. What the proposal does not explain

Capture accounts for the pattern that many particles build up. It does not say why one particle makes one spot, or what selects it. That is the measurement problem, and nothing here bears on it. Departures from the linear rule itself are a separate question, treated by the expedition's Sorkin tests.

## 10. Novelty and sources

**`N0` throughout.** The amplitude relation is Greenberger and Yasin's, the record relation Englert's, the three-part relation Jakob and Bergou's, the eraser Scully's and co-workers', the capture that does not happen Elitzur and Vaidman's. This note's own contribution, unreviewed, is the sorting of the proposal into three readings and the single ledger that scores them.

Sources already quarantined in [`DOUBLE_SLIT_PRIOR_ART.md`](../../expedition-double-slit-continuum/DOUBLE_SLIT_PRIOR_ART.md) are cited by their `DS-N0` numbers. Added here, checked on 8 December 2026 against the records named:

- D. M. Greenberger and A. Yasin, Phys. Lett. A 128, 391 (1988). Citation and relation from later accounts; primary text not read.
- A. C. Elitzur and L. Vaidman, Found. Phys. 23, 987 (1993). The quarter, half, quarter split from Vaidman's later papers.
- P. G. Kwiat, H. Weinfurter, T. Herzog, A. Zeilinger and M. A. Kasevich, Phys. Rev. Lett. 74, 4763 (1995). Abstract.
- S. Dürr, T. Nonn and G. Rempe, Nature 395, 33 (1998). Abstract.
- M. Jakob and J. A. Bergou, arXiv:quant-ph/0302075 (2003). Abstract; the journal reference was not confirmed.
- M. Zych, F. Costa, I. Pikovski and Č. Brukner, Nature Commun. 2, 505 (2011), arXiv:1105.4531; A. Roura, Phys. Rev. X 10, 021014 (2020), arXiv:1810.06744. As checked in the gravity note on matter and time.

## 11. Reproduce

Python 3 standard library only. From this directory:

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 ${flags} capture_verifier.py --check     # PASS 5 checks; certificate matches byte for byte
  python3 ${flags} test_capture_r5.py              # prints nothing but the unittest summary
done
```

`capture_verifier.py` uses no floats, no division operator and no `math`; `test_capture_r5.py` enforces that by reading its syntax tree, and shows each check failing when its premise is broken: a ledger without the record share, a splitter without its quarter-turn, an eraser that reads for the path, a changed certificate. On 8 December 2026 `aletheia audit-check` passed on this directory and `aletheia mutate --guards require` killed 13 of 13 mutants; those two runs are not wired into CI.
