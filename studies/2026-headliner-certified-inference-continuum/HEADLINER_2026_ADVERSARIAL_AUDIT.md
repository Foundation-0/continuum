# Adversarial audit of the inference and coercivity certificate

**Verdict on the mathematics.** The scalar certificate is sound under the four stated groups of hypotheses and the strict margin test. Its sharp converse concerns the independent error box. The worked example gives a uniform lower bound of \(1/4\). The passage to a continuum form is conditional. No specific fluid computation or physical singularity is certified here.

## What would invalidate the argument

The numerical record has to concern the same oriented tests as the analytic estimate. A score fixes a scalar weight. It supplies neither a physical operator nor an error allowance. Counting negative directions without tying the side conditions to their subspace is insufficient.

A projected trajectory may be predictable while the value being certified still varies inside an observation cell. These are independent ways a formally positive number could mislead a reader.

## Provenance and limitations

The original source reconciliation used local snapshots which are not identifiable from the shipped material. The source-specific citations and status figures have therefore been withdrawn. The mathematical checks below use the displayed hypotheses and the local certificate only. Neither a third-party computation nor an external attribution is verified by this package.

## Independent mathematical checks

### Score and transfer

For any positive denominator \(q\), set \(u_j=S(j/q)\). The parallelogram identity gives \(u_{j+1}-2u_j+u_{j-1}=2u_1\). Starting from zero, the successive differences are the odd multiples of \(u_1\). Thus \(u_j=j^2u_1\) for natural \(j\), and evenness covers negative indices. At \(j=q\) this determines \(u_1=S(1)/q^2\).

No regularity or extension from rational to arbitrary real scores enters this step.

For a signed stage error starting at zero, put

\[
 E_L=\sum_{i=0}^{L-1}b_i\prod_{j=i+1}^{L-1}a_j.
\]

Appending one stage multiplies every old summand by its nonnegative gain and adds its own allowance. This proves the bound by induction, including empty lists and zero gains. It cannot justify its own local inputs. Those require a valid range, a conversion from spacing to absolute error, and control of the propagation of input uncertainty.

If a vector error norm is used at intermediate stages, its signed scalar readout needs an explicit final bound.

Write \(h,i,p,f\) for report, ideal, projection and fine oriented values of one test. The losses along the comparison are

\[
 f=p\ge i-\delta\ge h-E_L-\delta.
\]

The equality needs the preservation argument. The retained report floor \(M+\delta\) pays the defect once. The other floor \(\gamma\) leaves \(\gamma-\delta\). Hence the common lower bound is \(c=\min(M,\gamma-\delta)-E_L\). With both strict inequalities, multiplication by the score gives \(S(t)f\ge S(1)t^2c\). Strict positivity of this product requires a nonzero amplitude.

The bound is attained in the independent box by taking each report at its floor, each signed final error at \(+E_L\) and each projection error at \(-\delta\). Choosing the nonnegative error endpoint at each stage realises this history for the abstract inequalities. Thus either equality threshold permits zero on a populated limiting block.

Correlated errors, a missing block or extra constraints on the reports can remove the extremiser. A particular successful run need not satisfy every sufficient premise.

### Four independent failures

Use the ordered pair of retained and sign-reversed eliminated tests. The reference reports are \((3,3)\), with ideals, projections and fine values all \((2,2)\). The allowance and defect are one, the margin is two and the gap is three. The reference lower bound is one. The following changes all retain the strict check \(2>1\).

| Omitted condition | Replacement | Direct check |
| --- | --- | --- |
| Score | \(S(t)=t^4\) | At \(t=1/2\) the weighted value is \(1/8<1/4\). The two fine signs survive. |
| Arithmetic | Retained ideal, projection and fine value all equal \(-1\) | The report error is four and the projection defect is zero. The retained sign fails. |
| Gap | Eliminated report and gap both equal \(1/2\), with ideal, projection and fine value \(-1/2\) | The report error is exactly one. In physical orientation the report is negative and the fine value positive. |
| Preservation | Resolution zero below threshold one, retained fine value \(-1\) | Both errors still fit their budgets. The retained projection is two and cannot be substituted for the fine value. |

Each example removes one grouped condition. This establishes irredundancy for the joint conclusion. It gives no minimality claim for the individual clauses inside a group.

## Formal source review

The earlier author-side record reports an in-memory check with Lean 4.34.1 and matching Mathlib objects; the original environment and output are unavailable for replay here. The file is supplied as `uncompiled_source`. The checker accepted the source on standard input with warnings treated as errors and emitted no module. The dependency queries are appended after the final namespace closes. None of the five prohibited tokens occurs, even in comments.

The earlier record reports that the sixteen theorem dependency lists contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. The independent script binds the reviewed source bytes to a digest in its bundle check. Matching that digest alone would establish only file identity.

| Lines of `CertifiedInferenceContinuum.lean` | What was checked |
| --- | --- |
| 1 to 11 | The import, namespace and four score clauses introduce no physical law. |
| 12 to 26 | The induction proves two consecutive multiples together. The shifted pooling equality supplies the next value. |
| 27 to 44 | Negative successors use evenness. Clearing the rational denominator uses its nonzero proof before cancellation of its square. |
| 45 to 66 | The finite product counts exactly the indices strictly after the local error. Its new last term has product one. |
| 67 to 93 | The interface defines the report by addition and the fine value by the final readout. The sign convention is a responsibility of the input data. |
| 94 to 109 | The error begins at zero. The residual refers to the initial readout. The resolution guard is both proved and consumed by each local equality. |
| 110 to 114 | The target combines score rigidity, strict positivity of the common floor and both inequalities for every test. It does not quantify over physical solutions. |
| 115 to 132 | The first induction needs the nonnegative gain. The second composes the local equalities, including the empty trace. |
| 133 to 158 | The two report cases use the upper signed error and the lower residual. The final multiplication is valid because the calibrated square is nonnegative. |
| 159 to 173 | Independent adverse endpoints give necessity. The shared pair of universally quantified errors gives the same two individual bounds by distribution over conjunction. |
| 174 to 198 | The Boolean trial has one stage and one readout step. Both signs are inhabited. The five records agree with the reference and changes above. |
| 199 to 236 | The square satisfies pooling. The unit trace, exact read and report helpers prove just their stated groups. The report helper checks both Boolean inputs. |
| 237 to 252 | Baseline invokes the main result. The quartic fails pooling at one and the weighted inequality at one half. |
| 253 to 263 | Stage zero violates the local bound in the retained test. The conclusion fails at that test. |
| 264 to 277 | The strict gap fails. The proof checks the report and fine signs explicitly and refutes the required positive floor. |
| 278 to 290 | Resolution fails. The conditional commuting statement is then vacuous, while the changed final readout defeats the retained bound. Both namespaces close. |

The formal result proves the scalar implications for supplied rational data. The application still has to justify every arithmetic allowance, analytic comparison, orientation and coverage of the required directions. The examples below test those obligations on particular data.

## Independent application tests

* **Score and heat.** The script constructs values by second differences on twelve rational meshes at three positive scales. It averages every sign pattern in dimensions three to seven. Flipping one sign pairs each off-diagonal summand with its negative. In coordinates \((m+d,m-d)\) the averaging step halves \(d\), so the decrease in the sum of squares is \(3d^2/2=3(x-y)^2/8\).

* **Absolute error.** Alternating truncations of \(\exp(-1/2)\) at degrees nine and ten bracket the positive value. Inverting the endpoints reverses the inequalities. This independently places \(\exp(1/2)\) strictly between \(211/128+1/4096\) and \(211/128+1/2048\). One unit at spacing \(1/2048\) suffices and a half unit fails.

  Multiplication by 2048 costs less than one in absolute error. A separate signed affine computation checks propagation through another rounding.

* **Products.** With input bounds \(r,s\) on the two errors, expansion of \((a+u)(b+v)-ab\) costs at most \(|a|s+|b|r+rs\). Taking both ideal inputs zero shows why the last term matters. The script checks all 256 corners of a two by two matrix example.

  A matrix of constant error \(r\) has quadratic error \(4r\) on \((1,1)\), twice the putative bound from a single entry and the squared Euclidean norm. For exact integer work the script uses three signed radix-sixteen digits and monitors every partial sum.

  The cancelling dot product \((15,15)\cdot(15,-15)\) overflows a signed eight-bit accumulator at the first product even though its final value is zero.

* **Inertia.** Polarising \(k(x+12y)(x+14y)\) gives the entries \(k,13k,168k\) and determinant \(-k^2\). The retained line \(y=0\) and eliminated line \(x=-13y\) have opposite signs. The change from \(k=3\) to \(k=2\) costs exactly one per unit of block energy. The tail contributes its positive squared norm times \(k\).

  An independent family with arbitrary tested cross terms verifies the completed square and the determinant after a different change of basis. Fixing the positive coordinate in \(x^2-y^2\) instead would leave the negative line untouched.

* **Observation.** Two third differences detect one corrupt sample of a quadratic without interpolation. Tests cover each lane, the double-error ambiguity and the coefficient 504. The shear checks enumerate images of complete hidden difference groups with up to five bits per register.

  For shear two modulo eight, reading two low bits preserves both the displacement and the label modulo four. A known nonzero gain can be inverted. Its booked loss is the initial square times one minus the squared gain.

### One calculation through all four views

The unit score scale is one. The affine calibration of the form is a different coefficient. Let \(l\) be the eighth partial sum for the exponential and \(u\) the stated tail bound added to it. Evaluating backwards gives \(l=17017969/10321920\) and \(2048(u-l)=1/86184\). The recorded input \(211/128\) is **below** \(l\).

The affine map must therefore apply outside the reference interval.

The defect estimate concerns the reference parameter inside the interval.

The report is \(7151/5040\), so the signed drift from two is \(-2929/5040\). The propagated radius is one. The retained and eliminated surpluses over the required floors are \(1387/10080\) and \(431/5040\). Both are positive. Subtracting the radius from \(\min(5/4,4/3-1/32)\) leaves \(1/4\). All four guarded parameter choices lie in the reference interval.

The independent check evaluates four successive updates on each of the 64 fine states. The summed loss and the surviving weighted energy recover the starting energy exactly.

### Limits of the transfer

For a vector calculation the real norm error is bounded inductively by the rational radius. The radius itself may serve as the intermediate witness, with the signed scalar difference used at the last stage. An arbitrarily enlarged intermediate bound might violate the local recurrence. A change of chart must transport the energy as well as the quadratic form.

A path of views composes only when every edge map descends to its declared inputs. Pullback reverses the order of chart composition.

On a dense rational core, multiplication by the positive energy removes the ray denominator. Continuous extension gives the same two bounds on the completed subspaces. Projection onto the finite negative summand is injective on every negative definite subspace, so the exhibited negative subspace attains the index.

The cross terms cancel when the arguments are \(x+n\) and \(x-n\).

Testing the difference of two constrained solutions against itself gives uniqueness if a solution exists. The energy estimate further needs the integrated evolution inequality, with measurable quantities and integrable forcing. It controls precisely the energy and the time integral in that inequality.

A separate continuation theorem would be needed for a conclusion about all singularities.

## Reproduction and release checks

Run `verify_headliner_2026_independent.py` alone in an otherwise empty directory. The three invocations below yielded identical output of 142 bytes, empty standard error and no bytecode cache. The tests use integers and exact fractions. They neither load the companion implementation nor require the reference snapshots.

```sh
python3 -I -B verify_headliner_2026_independent.py
python3 -I -O -B verify_headliner_2026_independent.py
python3 -I -B -W error verify_headliner_2026_independent.py
```

The output records 781 stage lists, 2,106 margin boxes, 7,736 shear cases and four isolated omissions. These are finite tests. The universal arguments are the inductions, inequalities and extension proof above.

For a release, append `--bundle` to each invocation from the eight-file package with its separate `SHA256SUMS.txt`. This mode requires exactly the eight expected entries and recomputes each digest. It checks the reviewed Lean bytes and rejects changed source, a prohibited token, a missing entry, duplication and a path outside the package in its mutation tests.

The manifest provides an integrity check relative to the supplied list. It does not authenticate the publisher.
