"""Exact certificate exercises and source checks. No reference tree is needed."""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import re

LEAN = "CertifiedInferenceContinuum.lean"
DIGEST = "27d68c16feac66c7b56ca2479eb58ae8957fea7173d483abdff4866c09bf6543"


class Reject(ValueError):
    pass


def require(condition, code):
    if not condition:
        raise Reject(code)


def reject(code, thunk):
    try:
        thunk()
    except Reject as failure:
        require(failure.args == (code,), "wrong rejection " + code)
        return
    raise Reject("surviving mutation " + code)


def exact(x):
    return type(x) in (int, F)


def compose(after, before):
    a, b = after
    c, d = before
    return a*c, a*d+b


def affine(path):
    result = (1, 0)
    for pair in path:
        result = compose(pair, result)
    return result


def closed(path):
    return sum(b*prod(c for c, _ in path[i+1:]) for i, (_, b) in enumerate(path))


def score_law(coeff):
    # For polynomials with S(0)=0, pooling at x=y requires S(2x)=4S(x).
    # Checking coefficients leaves only degree two, which suffices by expansion.
    return (bool(coeff) and coeff[0] == 0 and sum(coeff) > 0
            and all(c == 0 or 2**i == 4 for i, c in enumerate(coeff)))


def evaluate(coeff, t):
    return sum(c*t**i for i, c in enumerate(coeff))


@dataclass(frozen=True)
class Run:
    # All pairs are ordered as retained and sign-reversed eliminated.
    coeff: tuple = (0, 0, 1)
    path: tuple = ((1, 1),)
    errors: tuple = ((0, 0), (1, 1))
    ideal: tuple = (2, 2)
    reads: tuple = ((2, 2), (2, 2))
    margin: F = F(2)
    gap: F = F(3)
    defect: F = F(1)
    resolution: int = 1
    horizon: int = 1

    def syntax(self):
        require(len(self.errors) == len(self.path)+1 and self.reads, "path length")
        for pair in self.errors + self.path + self.reads + (self.ideal,):
            require(len(pair) == 2 and all(map(exact, pair)), "rational pair")
        require(all(map(exact, self.coeff+(self.margin, self.gap, self.defect))), "rational")
        require(all(type(x) is int and x >= 0 for x in (self.resolution, self.horizon)),
                "resolution")

    def report(self):
        return tuple(x+y for x, y in zip(self.ideal, self.errors[-1]))

    def masks(self):
        self.syntax()
        arithmetic = self.errors[0] == (0, 0)
        for (a, b), start, end in zip(self.path, self.errors, self.errors[1:]):
            arithmetic &= (min(a, b) >= 0 and
                           all(abs(y) <= a*abs(x)+b for x, y in zip(start, end)))
        positive, negative = self.report()
        blocks = (self.defect >= 0 and self.gap > closed(self.path)+self.defect
                  and positive >= self.margin+self.defect and negative >= self.gap
                  and all(abs(x-y) <= self.defect for x, y in zip(self.ideal, self.reads[0])))
        faithful = self.resolution >= self.horizon and all(x == self.reads[0] for x in self.reads)
        return score_law(self.coeff), arithmetic, blocks, faithful

    def floor(self):
        return min(self.margin, self.gap-self.defect)-closed(self.path)

    def weighted(self, t):
        return all(x*evaluate(self.coeff, t) >= self.floor()*sum(self.coeff)*t*t
                   for x in self.reads[-1])

    def certify(self):
        for i, valid in enumerate(self.masks(), 1):
            require(valid, "H"+str(i))
        require(self.margin > closed(self.path), "margin")
        bound = 0
        for (a, b), pair in zip(self.path, self.errors[1:]):
            bound = a*bound+b
            require(max(map(abs, pair)) <= bound, "propagation")
        require(bound == closed(self.path) == affine(self.path)[1], "closed form")
        require(0 < self.floor() <= min(self.reads[-1]), "fine bound")
        for t in (-3, F(-1, 3), 0, F(1, 2), 1, 7):
            require(evaluate(self.coeff, t) == sum(self.coeff)*t*t, "rigidity")
            require(self.weighted(t), "weighted")
        return self.floor()


def stage_suite():
    letters = ((0, 0), (0, 2), (1, 0), (1, F(1, 3)), (F(1, 2), 1), (3, F(2, 5)))
    count = 0
    for length in range(5):
        for path in product(letters, repeat=length):
            count += 1
            sizes = [0]
            for a, b in path:
                sizes.append(a*sizes[-1]+b)
            eta = sizes[-1]
            require(eta == closed(path), "suffix products")
            for j in range(length+1):
                require(affine(path) == compose(affine(path[j:]), affine(path[:j])),
                        "path composition")
            # Both adverse endpoints, with equalities in the two report floors.
            d, c = F(1, 7), F(2, 9)
            run = Run(coeff=(0, 0, F(7, 3)), path=path, errors=tuple((z, z) for z in sizes),
                      ideal=(d+c, d+c), reads=((c, c),)*3,
                      defect=d, margin=eta+c, gap=eta+c+d)
            require(run.certify() == c, "attainment")
    return count


def sharp_suite():
    count = 0
    for eta, d, m, g in product((0, F(1, 3), 1, 2), (0, F(2, 3), 1),
                                range(-1, 5), range(-1, 6)):
        count += 1
        values = [min(m+d-u+w, g-u+w) for u, w in product((-eta, 0, eta), (-d, 0, d))]
        require(min(values) == min(m, g-d)-eta, "worst corner")
        require((min(values) > 0) == (m > eta and g > eta+d), "box equivalence")
    zero = replace(Run(), margin=1, ideal=(1, 2), reads=((0, 2),)*2)
    require(all(zero.masks()) and zero.floor() == zero.reads[-1][0] == 0, "margin tie")
    reject("margin", zero.certify)
    tie = replace(Run(), gap=2, ideal=(2, 1), reads=((2, 0),)*2)
    require(tie.report()[1] == tie.gap and tie.floor() == tie.reads[-1][1] == 0, "gap tie")
    reject("H3", tie.certify)
    return count


def single_drops():
    base = Run()
    require(base.certify() == 1, "reference")
    cases = (
        replace(base, coeff=(0, 0, 0, 0, 1)),
        replace(base, errors=((0, 0), (4, 1)), ideal=(-1, 2), reads=((-1, 2),)*2),
        replace(base, gap=F(1, 2), ideal=(2, F(-1, 2)), reads=((2, F(-1, 2)),)*2),
        replace(base, resolution=0, reads=((2, 2), (-1, 2))),
    )
    for i, run in enumerate(cases):
        require(run.masks() == tuple(i != j for j in range(4)), "isolated drop")
        require(run.margin > closed(run.path) and min(run.report()) > 0, "silent acceptance")
        reject("H"+str(i+1), run.certify)
    one, two, three, four = cases
    require(not one.weighted(F(1, 2)) and 2*evaluate(one.coeff, F(1, 2)) == F(1, 8), "quartic")
    require(two.errors[-1][0] > two.gap and two.reads[-1][0] < 0, "silent drift")
    require(three.report()[1] == F(1, 2) == -three.reads[-1][1], "changed index")
    require(four.reads[0][0] == 2 and four.reads[-1][0] < 0, "hidden sign")
    fibre = {(0, 0), (0, 1)}
    require(len({(x, y % 2**four.resolution) for x, y in fibre}) == 1
            and len({(x+y) % 2 for x, y in fibre}) == 2
            and {2-3*y for _, y in fibre} == {four.reads[0][0], four.reads[-1][0]},
            "unresolved fibre")
    reject("path length", replace(base, errors=((0, 0),)).certify)
    reject("rational pair", replace(base, ideal=(True, 2)).certify)
    reject("H1", replace(base, coeff=(0, 0, -1)).certify)
    reject("H2", replace(base, errors=((1, 0), (1, 1))).certify)
    reject("H2", replace(base, path=((-1, 1),)).certify)
    reject("H2", replace(base, path=((1, 0), (0, 1)),
                         errors=((0, 0), (1, 1), (1, 1))).certify)
    reject("H3", replace(base, reads=((F(1, 2), 2),)*2).certify)
    reject("H3", replace(base, margin=F(5, 2)).certify)
    reject("H4", replace(base, reads=((2, 2), (3, 2), (2, 2))).certify)


def balanced_costs():
    cube = tuple(product((-1, 1), repeat=5))
    weights = {s: F(1, len(cube)) for s in cube}

    def balanced(w):
        require(sum(w.values()) == 1, "mass")
        for s, mask in product(cube, repeat=2):
            flip = tuple(a * b for a, b in zip(s, mask))
            require(w[s] == w[flip], "reversal")

    balanced(weights)
    changed = weights.copy()
    changed[cube[0]] += F(1, 64)
    changed[cube[-1]] -= F(1, 64)
    reject("reversal", lambda: balanced(changed))

    def cost(v):
        return sum(weights[s] * sum(a*b for a, b in zip(s, v))**2 for s in cube)

    # Polarisation checks all entries, including cross terms.
    basis = tuple(tuple(int(i == j) for i in range(5)) for j in range(5))
    for u, v in product(basis, repeat=2):
        require(cost(tuple(a+b for a, b in zip(u, v))) == 2 + 2*int(u == v), "Gram")
    for x, y in product((F(-3, 5), F(0), F(7, 4)), repeat=2):
        a, b = (3*x+y)/4, (x+3*y)/4
        before, after = cost((x, y, 0, 0, 0)), cost((a, b, 0, 0, 0))
        require(a+b == x+y and a-b == (x-y)/2, "heat channels")
        require(before-after == F(3, 8)*(x-y)**2, "heat loss")


def limb_product(left, right, bits=8):
    require(all(len(m) == 2 and all(len(row) == 2 for row in m)
                for m in (left, right)), "matrix shape")
    require(type(bits) is int and bits >= 2 and 2*7**2 < 2**(bits-1), "accumulator")

    def digits(n):
        require(type(n) is int and abs(n) < 64, "limb range")
        sign = 1 if n >= 0 else -1
        return sign*(abs(n) % 8), sign*(abs(n) // 8)

    def dot(u, v):
        rows = [(digits(x), digits(y)) for x, y in zip(u, v)]
        result = sum(8**(i+j)*sum(x[i]*y[j] for x, y in rows)
                     for i, j in product(range(2), repeat=2))
        require(result == sum(a*b for a, b in zip(u, v)), "limb recombination")
        return result

    return tuple(tuple(dot(u, v) for v in zip(*right)) for u in left)


def congruence():
    u = ((1, 13), (0, 1))
    inv = ((1, -13), (0, 1))
    require(limb_product(u, inv) == ((1, 0), (0, 1)), "chart inverse")
    reject("accumulator", lambda: limb_product(u, inv, 7))
    reject("matrix shape", lambda: limb_product(((1, 13, 1), (0, 1, 1)), inv))
    reject("limb range", lambda: limb_product(((64, 0), (0, 1)), inv))

    def form(k):
        return limb_product(tuple(zip(*u)), limb_product(((k, 0), (0, -k)), u))

    report, ideal = form(3), form(2)
    require(report == ((3, 39), (39, 504)), "reported form")
    for k, mat in ((3, report), (2, ideal)):
        (a, b), (c, d) = mat
        require(b == c and a > 0 and d - F(b*c, a) == -k, "Schur pivot")

    def block_test(mat, k, x, y, z):
        (a, b), (c, d) = mat
        tail = sum(t*t for t in z)
        raw = a*x*x + (b+c)*x*y + d*y*y + k*tail
        require(raw == k*((x+13*y)**2 - y*y + tail), "congruence")
        return raw

    for t in (F(-4, 7), F(0), F(2)):
        for z in ((), (F(1, 2), F(-2)), (t,)*7):
            energy = t*t + sum(s*s for s in z)
            high = block_test(report, 3, t, 0, z)
            low = block_test(ideal, 2, t, 0, z)
            require(high-low == energy and low == 2*energy, "retained")
        for k, mat in ((3, report), (2, ideal)):
            require(block_test(mat, k, -13*t, t, ()) == -k*t*t, "eliminated")
    wrong = ((3, 39), (39, 505))
    reject("congruence", lambda: block_test(wrong, 3, -13, 1, ()))


def exponential_enclosure():
    # At 1/2, terms beyond the ninth have consecutive ratio at most 1/20.
    term = lo = F(1)
    for k in range(1, 9):
        term /= 2*k
        lo += term
    hi = lo + term/18 * F(20, 19)
    require(1 < lo < hi < 2, "binade")

    def check(value):
        radius = F(1, 2048)
        require(max(abs(value-lo), abs(value-hi)) <= radius, "ulp")
        require(2048*radius == 1, "transport")

    check(F(211, 128))
    reject("ulp", lambda: check(F(211, 128)-F(1, 2048)))
    return lo, hi


def protected_word():
    from itertools import combinations
    prime = 65521
    lanes = range(1, 6)

    def decode(word):
        def interpolate(nodes, t):
            total = 0
            for i in nodes:
                term = word[i-1]
                for j in nodes:
                    if i != j:
                        term = term*(t-j)*pow(i-j, -1, prime) % prime
                total += term
            return total % prime

        values = {interpolate(nodes, 0) for nodes in combinations(lanes, 3)
                  if sum(interpolate(nodes, j) == word[j-1] for j in lanes) >= 4}
        require(len(values) == 1, "decode")
        return next(iter(values))

    word = [(504+17*j+5*j*j) % prime for j in lanes]
    for i in range(5):
        broken = word.copy()
        broken[i] = (broken[i]+1) % prime
        require(decode(broken) == 504, "single fault")
    require(decode([0, 0, 2, 6, 0]) == 2, "two faults")


def quotient_shear():
    states = tuple(product(range(8), repeat=2))
    require(len({((x+2*y) % 8, y) for x, y in states}) == 64, "fine bijection")
    for r in range(4):
        images, labels = {}, {}
        for x, y in states:
            key = (x, y % (2**r))
            nxt = ((x+2*y) % 8, key[1])
            images.setdefault(key, set()).add(nxt)
            labels.setdefault(key, set()).add(y % 4)
            if r >= 2:
                require((nxt[0]-2*nxt[1]) % 8 == x, "inverse")
                gain = F(1, 2) if key[1] % 4 == 0 else F(1)
                require(gain == (F(1, 2) if y % 4 == 0 else 1), "guard")
                amount = F(x-4, 3)
                loss = (1-gain*gain)*amount**2
                require(loss >= 0 and (gain*amount)**2 + loss == amount**2, "contraction")
        require({len(v) for v in images.values()} == {2**max(0, 2-r)}, "fibre count")
        require(all(len(v) == 1 for v in labels.values()) == (r >= 2), "label horizon")
        if r == 1:
            reject("hidden", lambda: require(len(images[0, 0]) == 1, "hidden"))


def specialisations():
    balanced_costs()
    congruence()
    exponential_enclosure()
    protected_word()
    quotient_shear()


def integrated():
    lo, hi = exponential_enclosure()
    y0 = F(211, 128)
    error = 2048*(y0-lo)
    require(error == F(-2929, 5040) and 2048*(hi-lo) == F(1, 86184), "calibration")
    chart = ((1, 13), (0, 1))
    mat = limb_product(tuple(zip(*chart)), limb_product(((3, 0), (0, -3)), chart))
    path = ((1, F(1, 2048)), (2048, 0), (1, 0))
    errors = tuple((z, z) for z in (0, y0-lo, error, error))
    for x, y in product(range(8), repeat=2):
        label = y % 4
        q = lo+(hi-lo)*label/3
        k = 2+2048*(q-lo)
        s = Run(path=path, errors=errors, reads=((k, k),)*2, margin=F(5, 4),
                gap=F(4, 3), defect=F(1, 32), resolution=2, horizon=2)
        report = s.report()[0]
        require(report == F(7151, 5040) and s.certify() == F(1, 4), "integrated")
        require(report-s.margin-s.defect == F(1387, 10080)
                and report-s.gap == F(431, 5040), "surpluses")
        for v, w in ((1, 0), (-13, 1), (x, y)):
            raw = sum(mat[i][j]*(v, w)[i]*(v, w)[j] for i, j in product(range(2), repeat=2))
            for scalar in (report, k):
                require(raw*scalar/3 == scalar*((v+13*w)**2-w*w), "scaled form")
        g = F(1, 2) if label == 0 else F(1)
        t = F(x-y, 3)
        require(k*(g*t)**2+k*(1-g**2)*t*t == k*t*t, "guarded energy")


def path_views():
    # Independent composition checks for the four views, including empty segments.
    def heat(state):
        x, y = state
        return (3*x+y)/4, (x+3*y)/4

    def multiply(a, b):
        return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)

    def pull(u, a):
        return multiply(multiply(tuple(zip(*u)), a), u)

    def push(state, word):
        x, y = state
        return (x+sum(word)*y) % 8, y

    ident = ((1, 0), (0, 1))
    d = ((2, 0), (0, -2))
    for u, v in product((ident, ((1, 13), (0, 1)), ((1, 0), (2, 1))), repeat=2):
        require(pull(multiply(u, v), d) == pull(v, pull(u, d)), "pullback order")
    for n in range(5):
        pair = (F(2), F(-3, 2))
        x, y = pair
        for _ in range(n):
            x, y = heat((x, y))
        require(x+y == sum(pair) and x-y == (pair[0]-pair[1])/2**n, "heat composite")
        for word in product((-2, 0, 2), repeat=n):
            # The affine arithmetic composition is checked at every split in stage_suite.
            for start in product(range(8), repeat=2):
                project = lambda s: (s[0], s[1] % 4)
                end = project(push(start, word))
                for j in range(n+1):
                    mid = project(push(project(start), word[:j]))
                    require(push(mid, word[j:]) == end, "observed composite")


def inspect_source(data):
    src = data.decode("utf-8")
    require(not re.search(r"(?i)\b(sorry|admit|axiom|native_decide|unsafe|opaque|"
                          r"extern|partial|implemented_by|run_tac|set_option|elab|macro)\b", src),
            "forbidden token")
    require(src.startswith("import Mathlib\n\n-- uncompiled_source") and
            src.count("import ") == 1, "header")
    require("/-" not in src and src.count("--") == 3, "comment")
    decls = re.findall(r"^theorem (\w+)", src, re.M)
    require(decls == ("natScale scoreRigidity radiusClosed propagate preserve masterBridge "
                      "sharpBox quadratic unitTrace exactRead blockCheck baseline dropOne "
                      "dropTwo dropThree dropFour").split(), "declarations")
    require(src.endswith("end Examples\nend CertifiedInferenceContinuum\n"), "namespace")
    for clause in ("s.eta + s.defect < s.gap", "s.eta < s.margin", "s.margin + s.defect",
                   "s.horizon ≤ s.resolution", "0 < s.floorGap", "S 1 * t^2",
                   "e < M ∧ e + d < g", "s.gain i * |s.err i v| + s.localErr i"):
        require(clause in src, "statement")
    require(sha256(data).hexdigest() == DIGEST, "source binding")


def source_suite():
    data = Path(__file__).with_name(LEAN).read_bytes()
    inspect_source(data)
    src = data.decode("utf-8")
    changes = [(word, "forbidden token") for word in
               ("sorry", "admit", "axiom", "unsafe", "native_decide")]
    for word, code in changes:
        reject(code, lambda: inspect_source(data+word.encode()))
    edits = (
        ("import Mathlib", "import Std", "header"),
        ("namespace System", "/- namespace System", "comment"),
        ("theorem dropTwo", "theorem dropped", "declarations"),
        ("end Examples", "end Example", "namespace"),
        ("s.eta + s.defect < s.gap", "s.eta + s.defect ≤ s.gap", "statement"),
        ("e < M ∧ e + d < g", "e ≤ M ∧ e + d < g", "statement"),
        ("s.margin + s.defect", "s.margin - s.defect", "statement"),
        ("linear_combination e", "skip", "source binding"),
        ("2 2 1 1 3 0 (-1)", "2 2 1 1 3 1 (-1)", "source binding"),
    )
    for old, new, code in edits:
        require(old in src, "mutation target")
        reject(code, lambda: inspect_source(src.replace(old, new).encode()))
    return len(changes)+len(edits)


def main():
    stages, boxes = stage_suite(), sharp_suite()
    single_drops()
    specialisations()
    integrated()
    path_views()
    mutations = source_suite()
    print(f"PASS exact propagation and sharpness | {stages} paths | {boxes} boxes")
    print("PASS independent omissions H1 H2 H3 H4 | strict boundary tests")
    print("PASS four path views | 64 integrated states | eta=1 c=1/4 R*=2")
    print(f"PASS Lean uncompiled_source | 16 theorems | {mutations} source mutations rejected")


if __name__ == "__main__":
    main()
