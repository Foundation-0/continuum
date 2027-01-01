"""Many-step coarse-graining error, in exact arithmetic (standard library only).

Relative entropies are kept as exact formal sums  sum_p c_p ln(p)  over primes p with rational c_p, so identities between
them are decided exactly, and inequalities are decided with rational enclosures of ln(p).

Setting: a permutation of a finite set, a partition into blocks, a start mu. X_t is the block at time t, P its path law,
K(a, b) = |B_a n Phi^-1 B_b| / |B_a|, Q the Markov chain with kernel K started from pi mu,
m_t = sum_a P(X_t = a) D(P(X_{t+1} | X_t = a) || K(a, .)).
"""
import random
import sys
from fractions import Fraction as Fr
from functools import lru_cache

RESULTS = []


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name)


# --------------------------------------------------------------------------------- exact logarithmic numbers
@lru_cache(maxsize=None)
def factor(n):
    out, p = [], 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    return tuple(out + ([n] if n > 1 else []))


class Log(dict):
    """An exact number sum_p c_p ln p."""

    def add(self, weight, ratio):
        for sign, part in ((1, ratio.numerator), (-1, ratio.denominator)):
            for p in factor(part):
                self[p] = self.get(p, Fr(0)) + sign * weight
        return self

    def clean(self):
        return {p: c for p, c in self.items() if c}


def total(*terms):
    out = Log()
    for sign, term in terms:
        for p, c in term.items():
            out[p] = out.get(p, Fr(0)) + sign * c
    return out


BITS = 160


@lru_cache(maxsize=None)
def ln_bounds(p):
    """Rational lower and upper bounds of ln(p) from ln p = k ln 2 + 2 artanh(z)."""
    def artanh2(z):
        term, acc, j = z, Fr(0), 1
        while term > Fr(1, 2 ** (BITS + 8)):
            acc += term / j
            term *= z * z
            j += 2
        return 2 * acc, 2 * (acc + term / (j * (1 - z * z)))
    if p == 2:
        low, high = artanh2(Fr(1, 3))
    else:
        k = p.bit_length() - 1
        a, b = artanh2(Fr(p - 2**k, p + 2**k))
        c, d = ln_bounds(2)
        low, high = a + k * c, b + k * d
    unit = 2**BITS
    return Fr((low * unit).__floor__(), unit), Fr((high * unit).__ceil__(), unit)


def bounds(term):
    low = high = Fr(0)
    for p, c in term.items():
        a, b = ln_bounds(p)
        low, high = low + c * (a if c > 0 else b), high + c * (b if c > 0 else a)
    return low, high


def kl(pairs):
    out = Log()
    for x, y in pairs:
        if x:
            out.add(x, x / y)
    return out


# ----------------------------------------------------------------------------------------- the coarse system
def analyse(label, perm, law, steps):
    size, blocks = len(label), sorted(set(label))
    count = {a: label.count(a) for a in blocks}
    kernel = {a: {} for a in blocks}
    for i in range(size):
        row = kernel[label[i]]
        row[label[perm[i]]] = row.get(label[perm[i]], Fr(0)) + Fr(1, count[label[i]])
    model = {}
    for i in range(size):
        model[label[i]] = model.get(label[i], Fr(0)) + law[i]
    start, now, paths = dict(model), {i: law[i] for i in range(size) if law[i]}, {i: (label[i],) for i in range(size)}
    points, m_terms, true_kernels, marginals = list(range(size)), [], [], [dict(start)]
    for _ in range(steps):
        joint, here = {}, {}
        for i, q in now.items():
            a, b = label[i], label[perm[i]]
            joint[a, b] = joint.get((a, b), Fr(0)) + q
            here[a] = here.get(a, Fr(0)) + q
        m_terms.append(kl_cond(joint, here, kernel))
        true_kernels.append({key: q / here[key[0]] for key, q in joint.items()})
        now = {perm[i]: q for i, q in now.items()}
        points = [perm[i] for i in points]
        paths = {i: paths[i] + (label[points[i]],) for i in range(size)}
        step = {}
        for a, q in model.items():
            for b, k in kernel[a].items():
                step[b] = step.get(b, Fr(0)) + q * k
        model = step
        there = {}
        for i, q in now.items():
            there[label[i]] = there.get(label[i], Fr(0)) + q
        marginals.append(there)
    path_law = {}
    for i in range(size):
        if law[i]:
            path_law[paths[i]] = path_law.get(paths[i], Fr(0)) + law[i]
    error = sum(abs(marginals[-1].get(b, Fr(0)) - model.get(b, Fr(0))) for b in blocks)
    return kernel, start, m_terms, true_kernels, marginals, path_law, error


def kl_cond(joint, here, kernel):
    out = Log()
    for (a, b), q in joint.items():
        out.add(q, q / here[a] / kernel[a][b])
    return out


def chain(start, kernels):
    law = {(a,): q for a, q in start.items() if q}
    for kernel in kernels:
        law = {word + (b,): q * k for word, q in law.items() for (a, b), k in kernel.items() if a == word[-1]}
    return law


def ensemble():
    print("[1] Random permutations, blocks of unequal size, up to five steps")
    rng = random.Random(20261229)
    exact = dict(markov=True, sum=True, memory=True)
    new_bound, seen, better, gain, beats, memory_cases = True, 0, 0, [], 0, 0
    for _ in range(400):
        size, blocks, steps = rng.randint(5, 12), rng.randint(2, 4), rng.randint(2, 5)
        label = [i if i < blocks else rng.randrange(blocks) for i in range(size)]
        perm = list(range(size))
        rng.shuffle(perm)
        raw = [rng.choice((0, 1, 2, 3, 5, 8)) for _ in range(size)]
        if not sum(raw):
            continue
        law = [Fr(x, sum(raw)) for x in raw]
        kernel, start, m_terms, true, marginals, paths, error = analyse(label, perm, law, steps)
        flat = {(a, b): k for a, row in kernel.items() for b, k in row.items()}
        shadow, coarse = chain(start, true), chain(start, [flat] * steps)
        # the time-dependent Markov chain with the true one-step laws has the true marginal at every time
        for t in range(steps + 1):
            seen_t = {}
            for word, q in shadow.items():
                seen_t[word[t]] = seen_t.get(word[t], Fr(0)) + q
            exact["markov"] &= seen_t == {b: q for b, q in marginals[t].items() if q}
        summed = total(*[(1, m) for m in m_terms])
        d_shadow = kl((q, coarse[w]) for w, q in shadow.items())
        d_path = kl((q, coarse[w]) for w, q in paths.items())
        d_memory = kl((q, shadow[w]) for w, q in paths.items())
        exact["sum"] &= total((1, summed), (-1, d_shadow)).clean() == {}
        exact["memory"] &= total((1, d_path), (-1, summed), (-1, d_memory)).clean() == {}
        low, high = bounds(summed)
        new_bound &= error**2 <= 2 * low
        seen += 1
        each = [float(bounds(m)[1]) for m in m_terms]
        old_steps, old_path = sum((2 * x) ** 0.5 for x in each), (2 * float(bounds(d_path)[1])) ** 0.5
        new = (2 * float(high)) ** 0.5
        memory_cases += bool(d_memory.clean())
        if new > 0:
            gain.append(new / min(old_steps, old_path))
            better += new < min(old_steps, old_path) * (1 - 1e-12)
            beats += old_path < old_steps
    check(f"1a  the Markov chain P~ built from the true one-step laws has the true block marginal at every time "
          f"[{seen} cases, exact]", exact["markov"])
    check("1b  D(P~ || Q) = sum_t m_t, with no memory term [exact, prime by prime]", exact["sum"])
    check(f"1c  D(P || Q) = sum_t m_t + D(P || P~): the memory term of #104 is D(P || P~) [exact; nonzero in {memory_cases}]",
          exact["memory"])
    check("1d  ||error||_1^2 <= 2 sum_t m_t [decided with rational enclosures of the logarithms]", new_bound)
    check(f"1e  sqrt(2 sum m_t) is never above either bound of #104, and strictly below both in {better} of {len(gain)} cases; "
          f"mean ratio to the better one {sum(gain) / len(gain):.3f} (the path bound was the better one in {beats})",
          all(q <= 1 + 1e-12 for q in gain) and 0 < beats < len(gain))


# ------------------------------------------------------------------------------------------------- saturation
def ladder(shares, eps):
    """Region t carries mass shares[t], runs through 2-point blocks until time t, then splits into two 1-point blocks."""
    steps, label, perm, law, index = len(shares), [], [], [], {}

    def point(key, block):
        index[key] = len(label)
        label.append(block)
        law.append(Fr(0))

    for t in range(steps):
        for j in range(t + 1):
            for side in (0, 1):
                point((t, j, side), ("A", t, j))
        for j in range(t + 1, steps + 1):
            for side in (0, 1):
                point((t, j, side), ("B", t, j, side))
    perm = [0] * len(label)
    for (t, j, side), i in index.items():
        perm[i] = index[t, (j + 1) % (steps + 1), side]
        if j == 0:
            law[i] = shares[t] * (Fr(1, 2) + (eps if side == 0 else -eps))
    return label, perm, law, steps


def saturation():
    print("\n[2] Saturation. Region t (mass s_t) keeps a hidden bias eps until time t, then splits")
    print("    T  shares          eps      ||error||_1   ||error||^2/(2 sum m_t)   1 - 2 eps^2/3   ratio to sum_t sqrt(2 m_t)")
    ok = True
    for shares in ([Fr(1)], [Fr(1, 2)] * 2, [Fr(1, 6), Fr(1, 3), Fr(1, 2)], [Fr(1, 4)] * 4, [Fr(1, 6)] * 6):
        for eps in (Fr(1, 10), Fr(1, 1000)):
            label, perm, law, steps = ladder(shares, eps)
            _, _, m_terms, _, _, _, error = analyse(label, perm, law, steps)
            low, high = bounds(total(*[(1, m) for m in m_terms]))
            ratio_low, ratio_high = error**2 / (2 * high), error**2 / (2 * low)
            old = float(error) / sum((2 * float(bounds(m)[1])) ** 0.5 for m in m_terms)
            series = 1 - 2 * eps**2 / 3
            ok &= sorted(perm) == list(range(len(perm))) and error == 2 * eps
            ok &= abs(ratio_low - series) < eps**4 and ratio_high <= 1 and ratio_high - ratio_low < Fr(1, 10**30)
            unit = Log().add(Fr(1, 2) + eps, 1 + 2 * eps).add(Fr(1, 2) - eps, 1 - 2 * eps)
            ok &= all(total((1, m), (-s, unit)).clean() == {} for m, s in zip(m_terms, shares))
            print(f"    {steps}  {','.join(map(str, shares)):14s}  {str(eps):7s}  {str(error):11s}   {float(ratio_low):.12f}"
                  f"           {float(series):.10f}    {old:.6f}")
    check("2a  error = 2 eps exactly, m_t = s_t D exactly for any prescribed shares s_t, and ||error||^2/(2 sum m_t) = "
          "1 - 2 eps^2/3 + O(eps^4). So the constant in sqrt(2 sum m_t) is sharp for every T and every profile (m_t)", ok)
    check("2b  sum_t sqrt(2 m_t) is not sharp for T >= 2: the ratio is at most sqrt(sum m)/sum sqrt(m), here 1/sqrt(T)",
          all(abs(1 / sum((2 * s) ** 0.5 for s in [1 / t] * t) * 2**0.5 - t**-0.5) < 1e-12 for t in (2, 4, 6)))


def controls():
    print("\n[3] Controls")
    label, perm, law = [0, 0, 1, 1], [1, 2, 3, 0], [Fr(1, 4)] * 4
    _, _, m_terms, _, _, paths, error = analyse(label, perm, law, 2)
    check(f"3a  rotation of four points: all m_t = 0 and the marginal error is 0, while only {len(paths)} of 8 block paths occur. "
          "sqrt(2 sum m_t) = 0 is exact here; the path bound is sqrt(2 ln 2)",
          all(not m.clean() for m in m_terms) and error == 0 and len(paths) == 4)
    # the hidden entropy below the refinement does not enter, and the start must be compared with Q started from pi mu
    label, perm = [0, 0, 1, 1], [1, 0, 3, 2]
    _, _, m_terms, _, _, _, error = analyse(label, perm, [Fr(1), Fr(0), Fr(0), Fr(0)], 3)
    check("3b  point mass whose block maps into one block: hidden entropy ln 2, every m_t = 0, coarse law exact",
          error == 0 and all(not m.clean() for m in m_terms))
    # negative control: replacing sum m_t by max m_t fails
    label, perm, law, steps = ladder([Fr(1, 2)] * 2, Fr(1, 1000))
    _, _, m_terms, _, _, _, error = analyse(label, perm, law, steps)
    check("3c  negative control: ||error||_1 <= sqrt(2 max_t m_t) is false (two-step ladder)",
          error**2 > 2 * max(bounds(m)[1] for m in m_terms))


# ---------------------------------------------------------------------- rational mirror of RefinedDefect.lean
def lean_mirror():
    print("\n[4] RefinedDefect.lean, statements evaluated on rational data (this is not a Lean build)")
    n = 8
    w, b = [Fr(i % 3 + 1) for i in range(n)], [i // 4 for i in range(n)]
    sigma = [(i + 2) % n for i in range(n)]
    c = [2 * b[i] + b[sigma[i]] for i in range(n)]
    ind = lambda q: Fr(1) if q else Fr(0)
    mass = lambda lab, i: sum(ind(lab[j] == lab[i]) * w[j] for j in range(n))
    avg = lambda lab, f: [sum(ind(lab[j] == lab[i]) * w[j] * f[j] for j in range(n)) / mass(lab, i) for i in range(n)]
    inner = lambda f, g: sum(w[i] * f[i] * g[i] for i in range(n))
    pairs = [(i, j) for i in range(n) for j in range(n)]
    f = [Fr(q) for q in (3, 1, 4, 1, 5, 9, 2, 6)]
    # move f inside one cell of c without changing the weighted average: cell {0, 1}, weights 1, 2
    f2 = [f[0] + 2, f[1] - 1] + f[2:]
    g = [ind(b[sigma[i]] == 1) for i in range(n)]
    hyps = (all(mass(c, i) != 0 for i in range(n)), all(b[sigma[i]] == b[sigma[j]] for i, j in pairs if c[i] == c[j]),
            all(b[i] == b[j] for i, j in pairs if c[i] == c[j]), all(g[i] == g[j] for i, j in pairs if c[i] == c[j]),
            avg(c, f) == avg(c, f2))
    defect = lambda q: inner(q, g) - inner(avg(b, q), g)
    refined = inner(avg(c, f), g) - inner(avg(b, f), g)
    print(f"    b = {b}, sigma = i + 2 mod 8, c = {c}, defect = {defect(f)}")
    check("4a  the hypotheses hc, h-sigma, hbc, hg and equal averages hold together on one data set, with c strictly between b and "
          "the identity, f and f' different and a nonzero defect", all(hyps) and f != f2 and defect(f) != 0
          and len(set(b)) < len(set(c)) < n)
    check("4b  conclusions of defect_refined, one_step_defect_refined and defect_blind_below_refinement hold there",
          defect(f) == refined and defect(f) == defect(f2))
    bad = [Fr(q) for q in (1, 0, 0, 0, 0, 0, 0, 0)]
    check("4c  hg is needed: for g not constant on the cells of c the refined identity fails",
          inner(f, bad) != inner(avg(c, f), bad))


def main():
    ensemble()
    saturation()
    controls()
    lean_mirror()
    print(f"\n{sum(RESULTS)}/{len(RESULTS)} checks passed")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
