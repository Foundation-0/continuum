#!/usr/bin/env python3
"""Deterministic exact certificates. Run under python3 -I -B."""
from fractions import Fraction as F
import hashlib
import json


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def sign(x):
    return int(x > 0) - int(x < 0)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def scalar(x):
    if type(x) not in (int, F):
        raise TypeError("exact scalars only")
    return x


class Element:
    """Power-basis elements with rational promotion only for exact division."""
    __slots__ = ()

    def coerce(self, other):
        if type(other) in (int, F):
            return self.make(other)
        if isinstance(other, Element) and self.m == other.m:
            return other
        raise TypeError("different bases")

    def __eq__(self, other):
        if type(other) in (int, F):
            return self.a == other and not any(self.coeffs()[1:])
        if not isinstance(other, Element):
            return False
        if self.m == other.m:
            return self.coeffs() == other.coeffs()
        return self == self.a and other == self.a

    def __hash__(self):
        if self == self.a:
            return hash(self.a)
        return hash((self.m, self.coeffs()))

    def __add__(self, other):
        return self.make(*(x+y for x, y in zip(self.coeffs(), self.coerce(other).coeffs())))

    __radd__ = __add__

    def __neg__(self):
        return self.make(*(-x for x in self.coeffs()))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __truediv__(self, other):
        if type(other) in (int, F):
            return self.make(*(F(x, other) for x in self.coeffs()))
        return self * self.coerce(other).inverse()

    def __rtruediv__(self, other):
        return self.inverse() * other

    def __pow__(self, n):
        if type(n) is not int:
            raise TypeError("integer exponent required")
        if n < 0:
            return self.inverse() ** (-n)
        u, v = self.make(1), self
        while n:
            if n & 1:
                u = u*v
            n //= 2
            if n:
                v = v*v
        return u

    def __lt__(self, y):
        return (self-y).sgn() < 0

    def __gt__(self, y):
        return (self-y).sgn() > 0

    def __le__(self, y):
        return (self-y).sgn() <= 0

    def __ge__(self, y):
        return (self-y).sgn() >= 0

    def __abs__(self):
        return -self if self < 0 else self


class ZMu(Element):
    """a+b*t, t^2=m*t+1. Integral pairs form the order Z[t]."""
    __slots__ = ("m", "a", "b")

    def __init__(self, m, a, b=0):
        if type(m) is not int or m < 1:
            raise ValueError("positive metallic index required")
        self.m, self.a, self.b = m, scalar(a), scalar(b)

    def coeffs(self):
        return self.a, self.b

    def make(self, a, b=0):
        return ZMu(self.m, a, b)

    def __mul__(self, other):
        if type(other) in (int, F):
            return self.make(self.a*other, self.b*other)
        c, d = self.coerce(other).coeffs()
        return self.make(self.a*c+self.b*d, self.a*d+self.b*c+self.m*self.b*d)

    __rmul__ = __mul__

    def norm(self):
        return self.a**2 + self.m*self.a*self.b - self.b**2

    def conjugate(self):
        return self.make(self.a+self.m*self.b, -self.b)

    def inverse(self):
        return self.conjugate() / self.norm()

    def sgn(self):
        # Twice the element is u + b*sqrt(m^2+4).
        u = 2*self.a+self.m*self.b
        if u*self.b >= 0:
            return sign(u) or sign(self.b)
        return sign(u)*sign(u*u-(self.m**2+4)*self.b**2)


class ZPhi(ZMu):
    __slots__ = ()

    def __init__(self, a, b=0):
        super().__init__(1, a, b)

    def make(self, a, b=0):
        return ZPhi(a, b)


class ZPlastic(Element):
    """a+b*r+c*r^2, r^3=r+1. The nonreal embeddings are conjugate."""
    __slots__ = ("a", "b", "c")
    m = None

    def __init__(self, a, b=0, c=0):
        self.a, self.b, self.c = scalar(a), scalar(b), scalar(c)

    def coeffs(self):
        return self.a, self.b, self.c

    def make(self, *args):
        return ZPlastic(*args)

    def __mul__(self, other):
        a, b, c = self.coeffs()
        x, y, z = self.coerce(other).coeffs()
        return ZPlastic(a*x+b*z+c*y, a*y+b*x+b*z+c*y+c*z, a*z+b*y+c*x+c*z)

    __rmul__ = __mul__

    def adjugate(self):
        a, b, c = self.coeffs()
        return ZPlastic((a+c)**2-b*(b+c), c*c-a*b, b*b-c*(a+c))

    def norm(self):
        product = self*self.adjugate()
        check(product.b == product.c == 0, "cubic adjugate")
        return product.a

    def inverse(self):
        return self.adjugate()/self.norm()

    def sgn(self):
        return sign(self.norm())


PHI = ZPhi(0, 1)
METALS = (PHI,) + tuple(ZMu(m, 0, 1) for m in (2, 3, 4))
RHO = ZPlastic(0, 1)
QS = (2, 3, 4, 5, 7, 11)


def encode(x):
    if isinstance(x, Element):
        return x.coeffs()
    if type(x) is F:
        return x.numerator if x.denominator == 1 else str(x)
    raise TypeError(type(x))


def packed(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), default=encode)


def arithmetic():
    inert, split = (2, 3, 7, 13, 17, 23), (11, 19, 29, 31, 41)
    primes = sorted(inert + split + (5,))
    roots = {}
    for t in METALS + (RHO,):
        key = "rho" if t == RHO else "m" + str(t.m)
        check(t*t.inverse() == 1, "unit " + key)
        if t == RHO:
            check(t.norm() == 1 and t**3 == t+1 and t.inverse() == t*t-1, "plastic")
        else:
            check(t.norm() == -1 and t.inverse() == t-t.m, "metallic inverse")
            check(t == t.m+1/t and t**-2 == 1+t.m**2-t.m*t, "fixed point")
            check((t+t**-2 == 2) == (t.m == 1), "carry locus")
            check(t.m+1 == t+(t.m-1)/t+t**-2, "metallic digit overflow")
        for a in range(-3, 4):
            for b in range(-3, 4):
                x, y = a+b*t, 3-t+t*t
                if t == RHO:
                    x += (a-b)*t*t
                check((x*y).norm() == x.norm()*y.norm() and x/y*y == x, "field laws")
                if x != 0:
                    check(x/x == 1, "division")
                if t == PHI:
                    check(x/t == ZPhi(b-a, a), "division on Z[phi]")
        roots[key] = {}
        for p in primes:
            check(all(p % k for k in range(2, p)), "prime sample")
            roots[key][p] = [x for x in range(p)
                             if (x**3-x-1 if t == RHO else x*x-t.m*x-1) % p == 0]
            if t == PHI:
                check(len(roots[key][p]) == (0 if p in inert else 2 if p in split else 1),
                      "prime splitting")
                zeros = sum((a*a+a*b-b*b) % p == 0 for a in range(p) for b in range(p))
                check(zeros == (1 if p in inert else 2*p-1 if p in split else p), "norm cone")
    check((2*PHI-1)**2 == 5 and (2*PHI-1).norm() == -5, "ramification")
    check({ZPhi(a, b).norm() % 5 for a in range(5) for b in range(5)} == {0, 1, 4},
          "mod-five norm barrier")
    check(PHI**3 == 1+2*PHI and (PHI**3)**2 == 4*PHI**3+1, "index-two suborder")
    return roots


def finite_digits(t, n):
    """Greedy extraction by subtraction. Replay independently by Horner evaluation."""
    k, power = 0, t.make(1)
    while power*t <= n:
        k, power = k+1, power*t
    rem, digits, acc, seen = t.make(n), [], t.make(0), set()
    inverse = t.inverse()
    for exponent in range(k, -512, -1):
        d = 0
        while rem >= power:
            d, rem = d+1, rem-power
        check(0 <= d <= (t.m or 1), "alphabet")
        digits.append(str(d))
        acc = t*acc+d
        if rem == 0:
            break
        state = rem/power
        check(state not in seen, "unexpected integer cycle")
        seen.add(state)
        power *= inverse
    else:
        raise ArithmeticError("integer replay budget")
    check(acc*t**exponent == n and exponent <= 0, "finite positional sum")
    if t.m:
        check(all(x != str(t.m) or y == "0" for x, y in zip(digits, digits[1:])),
              "forbidden adjacent digits")
    return "".join(digits[:k+1]) + ("."+"".join(digits[k+1:]) if exponent < 0 else "")


def addition_graph(words):
    """Synchronous, padded, MSB-first relation u+v=w. Retain paths back to 0."""
    zero = ZPhi(0)
    states, pending, transitions = {zero}, [zero], {}
    while pending:
        x = pending.pop()
        for d in (-1, 0, 1, 2):
            z = PHI*x+d
            if abs(z) <= 2/(PHI-1) and abs(z.conjugate()) <= 2/(2-PHI):
                transitions[x, d] = z
                if z not in states:
                    states.add(z)
                    pending.append(z)
    live = {zero}
    while True:
        more = {x for (x, d), z in transitions.items() if z in live}-live
        if not more:
            break
        live.update(more)
    left = max(len(w.partition(".")[0]) for w in words)
    right = max(len(w.partition(".")[2]) for w in words)
    padded = [None]
    for w in words:
        u, _, v = w.partition(".")
        padded.append(tuple(map(int, u.zfill(left)+v.ljust(right, "0"))))
    count = 0
    for i in range(1, 100):
        for j in range(1, 101-i):
            state = zero
            for a, b, c in zip(padded[i], padded[j], padded[i+j]):
                state = transitions.get((state, a+b-c))
                check(state in live, "addition rejected")
            check(state == zero, "addition final balance")
            count += 1
    check(count == 4950, "addition coverage")
    return {"live_states": sorted(live), "tested_sums": count,
            "edges": sum(x in live and z in live for (x, d), z in transitions.items())}


def expansions():
    digits = {str(t.m or "rho"): [finite_digits(t, n) for n in range(1, 101)]
              for t in METALS + (RHO,)}
    check(digits["1"][:3] == ["1", "10.01", "100.01"], "canonical small words")
    check(RHO**2+RHO**-5 == 2 and RHO+RHO**-2 != 2, "plastic carry")
    # If the leading place were the units, its digit could be at most 1.
    # Greedy takes (3/2)^1. Tail denominators then double forever.
    t = F(3, 2)
    check(t < 2 < t*t and 2-t == F(1, 2), "non-Pisot first digit")
    tail, word = 2-t, ""
    for j in range(2, 130):
        d = (t*tail)//1
        tail = t*tail-d
        check(d in (0, 1) and tail.denominator == 2**j, "dyadic escape")
        word += str(d)
    check(2**69424 < PHI**100000 < 2**69425, "entropy bracket")
    check(PHI**144042 < 2**100000 < PHI**144043, "raw width bracket")
    return {"addition": addition_graph(digits["1"]), "n1_to_100": digits, "three_halves_2_prefix": "10."+word,
            "log2_phi_x100000": [69424, 69425], "width_x100000": [144042, 144043]}


def modular_order(t, q):
    # Companion-vector recurrence, no field multiplication or digit extraction.
    if t.m:
        a, b = 1, 0
        for n in range(1, q*q+1):
            a, b = b, (a+t.m*b) % q
            # Period alone cannot see m -> -m (swap basis after inversion).
            # Anchor two oriented iterates to powers in the original basis.
            if n <= 2:
                check((a, b) == tuple(c % q for c in (t**n).coeffs()), "oriented companion")
            if (a, b) == (1, 0):
                return n
    else:
        a, b, c = 1, 0, 0
        for n in range(1, q**3+1):
            a, b, c = c, (a+c) % q, b
            if (a, b, c) == (1, 0, 0):
                return n
    raise ArithmeticError("no modular return")


def return_word(t, p, q, limit):
    """Integer-scaled states; stop at first return, reject nonzero preperiod."""
    state, seen, word, value = t.make(p), set(), [], t.make(0)
    for j in range(limit):
        check(state not in seen and 0 <= state < q, "greedy state")
        seen.add(state)
        state *= t
        d = 0
        while state >= q:
            state -= q
            d += 1
        check(d <= (t.m or 1), "period alphabet")
        word.append(str(d))
        value = value*t+d
        if state == p:
            check(q*value == p*(t**(j+1)-1), "geometric replay")
            return "".join(word)
    raise ArithmeticError("return exceeds predicted bound")


def periods():
    result = {}
    for t, expected in zip(METALS+(RHO,), ((3, 8, 6, 20, 16, 10), (2, 8, 4, 12, 6, 24),
                                          (3, 2, 6, 12, 16, 8), (2, 8, 2, 20, 16, 10),
                                          (7, 13, 14, 24, 48, 120))):
        words = {}
        for q in QS:
            n = modular_order(t, q)
            w = return_word(t, 1, q, 2*n)
            check(len(w) % n == 0, "modular divisibility")
            words[q] = {"order": n, "period": len(w), "digits": w}
        check(tuple(s["period"] for s in words.values()) == expected, "period table")
        if t.m:
            for q in range(2, 25):
                n = modular_order(t, q)
                for p in range(1, q):
                    if gcd(p, q) == 1:
                        check(len(return_word(t, p, q, n)) == n, "metallic period law")
        result[str(t.m or "rho")] = words
    w = return_word(RHO, 3, 4, 28)
    check(modular_order(RHO, 4) == 14 and len(w) == 28, "plastic numerator fiber")
    mid = ZPlastic(3)
    for d in w[:14]:
        mid = mid*RHO-4*int(d)
    check(mid == ZPlastic(3, 4, -4), "plastic false modular return")
    result["rho_3_over_4"] = {"digits": w, "state_after_14": mid/4}
    return result


def isolate(f, left, right):
    """Separate a specified increasing root on a rational interval."""
    lo, hi = F(left), F(right)
    check(f(lo) < 0 < f(hi), "initial root isolation")
    for _ in range(104):
        mid = (lo+hi)/2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    check(f(lo) < 0 < f(hi), "root isolation")
    return lo, hi


def radices():
    # Machin's formula. Even partial sums of the alternating series are lower bounds.
    def atan_recip(n):
        lo = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(32))
        return lo, lo+F(1, 65*n**65)
    a, b = atan_recip(5)
    c, d = atan_recip(239)
    term, low_e = F(1), F(1)
    for j in range(1, 41):
        term /= j
        low_e += term
    bounds = {"pi": (16*a-4*d, 16*b-4*c), "e": (low_e, low_e+term/40),
              "rho": isolate(lambda t: t**3-t-1, 1, 2),
              "Salem": isolate(lambda t: t**4-t**3-t**2-t+1, F(3, 2), 2),
              "3/2": (F(3, 2),)*2, "2": (F(2),)*2}
    for t in METALS:
        bounds["m"+str(t.m)] = isolate(lambda x: x*x-t.m*x-1, t.m, t.m+1)
    return bounds


def control_words(bounds):
    """Certified prefixes only. Nontermination uses the separate arithmetic proofs."""
    result = {}
    for name in ("pi", "e", "Salem", "3/2", "2"):
        lo, hi = bounds[name]
        check(lo//1 == hi//1, "radix floor")
        words = {}
        for q in QS:
            low = high = F(1, q)
            digits = []
            for _ in range(32):
                low, high = lo*low, hi*high
                d = low//1
                check(d == high//1, "digit enclosure")
                digits.append(str(d))
                low, high = low-d, high-d
            words[q] = "".join(digits)
        result[name] = words
    check(result["2"][3] == "01"*16 and result["2"][4] == "01"+"0"*30, "binary control")
    return result


def common_residual(bounds):
    """The same zero locus controls the carry, queue threshold and cyclic fourth moment."""
    rows = {}
    exact = {"m"+str(t.m): t for t in METALS}
    exact.update({"rho": RHO, "3/2": F(3, 2), "2": F(2)})
    for name, (lo, hi) in bounds.items():
        check(hi-lo < F(1, 2**96) and lo > 1, "enclosure quality")
        # s=t-1/t increases strictly. sign(s-1) separates all other controls.
        if name == "m1":
            direction = 0
        else:
            direction = sign(lo-1/lo-1)
            check(direction != 0 and direction == sign(hi-1/hi-1), "separate control")
        row = {"sign_D": direction, "floor_base": lo//1}
        if name in exact:
            t = exact[name]
            check(lo <= t <= hi, "algebraic root identification")
            y = t**-2
            D = (t-1/t)**2-1
            fourth = (1+t**4)/(3*(1+t*t)**2)-F(1, 5)
            check(sign(D) == direction == sign(t+y-2), "carry and quartic")
            check(2*D == 15*(D+5)*fourth and y*D == 1-3*y+y*y, "moment and queue threshold")
            check(y+y/(1-y)-1 == -y*D/(1-y), "reset residual")
            if name.startswith("m"):
                check(D == t.m**2-1, "metallic specialization")
            row.update({"D": D, "moment_error": fourth})
        rows[name] = row
    return rows


def cf_prefix(lo, hi, length):
    """Certified ordinary continued fraction [0; a1,...]."""
    out = []
    for _ in range(length):
        if lo == hi == 0:
            break
        check(0 < lo <= hi < 1, "continued fraction interval")
        lo, hi = 1/hi, 1/lo
        a = lo//1
        check(a == hi//1, "partial quotient not separated")
        out.append(a)
        lo, hi = lo-a, hi-a
    return out


def ostrowski(m):
    # q[-1]=0, q[0]=1; greedy digits b[i] multiply q[i].
    q = [1, m]
    while q[-1] <= 128:
        q.append(m*q[-1]+q[-2])
    for n in range(129):
        rem, digits = n, [0]*len(q)
        for i in reversed(range(len(q))):
            digits[i], rem = divmod(rem, q[i])
        check(sum(a*b for a, b in zip(q, digits)) == n and digits[0] < m,
              "Ostrowski value and first digit")
        check(all(d < m or (d == m and digits[i-1] == 0)
                  for i, d in enumerate(digits[1:], 1)), "Ostrowski adjacency")


def rotation(lo, hi, n):
    """Every answer is an exact affine form a+b*alpha. Certify all orderings."""
    def at(ab, x):
        return ab[0]+ab[1]*x

    def form(a, b):
        return (a+b*lo, 0) if lo == hi else (a, b)

    def largest(rows):
        best = max(rows, key=lambda v: at(v, lo))
        check(at(best, hi) == max(at(v, hi) for v in rows), "extremum not separated")
        return best

    floors = [k*lo//1 for k in range(n+1)]
    check(floors == [k*hi//1 for k in range(n+1)], "rotation floors")
    for length in range(1, n+1):
        ones = [floors[i+length]-floors[i] for i in range(n+1-length)]
        check(max(ones)-min(ones) <= 1, "mechanical word balance")
    points = sorted((form(-floors[k], k) for k in range(1, n+1)), key=lambda v: at(v, lo))
    unique = list(dict.fromkeys(points))
    gaps = [form(c-a, d-b) for (a, b), (c, d) in
            zip(unique, unique[1:]+[(1+unique[0][0], unique[0][1])])]
    check(all(min(at(g, lo), at(g, hi)) > 0 for g in gaps), "cyclic order")
    check(tuple(map(sum, zip(*gaps))) == (1, 0), "arc mass")
    lengths = sorted(set(gaps), key=lambda v: at(v, lo))
    check(1 <= len(lengths) <= 3, "three distances")
    if len(lengths) == 3:
        check(tuple(map(sum, zip(*lengths[:2]))) == lengths[2], "three-gap sum")
    # Keep multiplicity for star discrepancy, including points at zero.
    deviations = []
    for i, (a, b) in enumerate(points):
        deviations.extend(((F(i+1, n)-a, -b), (a-F(i, n), b)))
    gap, star = largest(gaps), largest(deviations)
    # Independent scalar sweep at both certified endpoints. Count strict and
    # weak CDF values separately at every distinct point, including zero.
    for x in (lo, hi):
        den = x.denominator
        numerators = [k*x.numerator % den for k in range(1, n+1)]
        support = sorted(set(numerators))
        errors = []
        for u in support:
            left = sum(v < u for v in numerators)
            right = sum(v <= u for v in numerators)
            errors.extend((n*u-left*den, right*den-n*u))
        check(F(max(errors), n*den) == at(star, x), "CDF endpoint replay")
        arcs = [v-u for u, v in zip(support, support[1:]+[den+support[0]])]
        check(sorted(set(arcs)) == [den*at(v, x) for v in lengths]
              and max(arcs) == den*at(gap, x), "arc endpoint replay")
    return {"distinct": len(unique), "lengths": lengths, "max_gap": gap, "Dstar": star}


def rotations(bounds):
    angles = {name: (1/hi, 1/lo) for name, (lo, hi) in bounds.items()}
    angles["5/8"] = (F(5, 8),)*2
    out, wins = {}, {"Dstar": [], "max_gap": []}
    sizes = (3, 4, 5, 6, 7, 8, 10, 12, 13, 16, 21, 24, 29, 32, 34, 55, 64, 89)
    for name, (l, h) in angles.items():
        cf = cf_prefix(l, h, 12)
        if name.startswith("m"):
            m = int(name[1:])
            check(cf == [m]*12, "constant partial quotient")
            ostrowski(m)
        out[name] = {"cf": cf, "samples": {n: rotation(l, h, n) for n in sizes}}
    for metric in wins:
        for n in sizes:
            def limits(name):
                a, b = out[name]["samples"][n][metric]
                v = [a+b*x for x in angles[name]]
                return min(v), max(v)
            if limits("m2")[1] < limits("m1")[0]:
                wins[metric].append(n)
        check(0 < len(wins[metric]) < len(sizes), "silver counterexamples")
    return {"affine_in_inverse_base": out, "silver_strict_wins_vs_phi": wins}


def ladders():
    p, s = PHI, METALS[1]
    counts = {}
    for t in METALS:
        m = t.m
        u = [0, 1]
        for _ in range(98):
            u.append(m*u[-1]+u[-2])
        r = F(m)
        for k in range(96):
            n = k+1
            check(t**n == t.make(u[n-1], u[n]), "companion power")
            check(u[n-1]*u[n+1]-u[n]**2 == (-1)**n, "Cassini")
            check(r == F(u[n+1], u[n]), "ladder ratio")
            check((r-t)*u[n]*t**n == (-1)**n, "exact signed error")
            if k:
                check(r-F(u[n], u[n-1]) == F((-1)**n, u[n]*u[n-1]), "ladder sign")
            if m == 1:
                check(sign(abs(r-p)-p**(-2*k)) == (0 if k == 1 else -1), "error edge")
                check(1+r/(1+r) == F(u[n+3], u[n+2]), "ladder two-step cell")
            # q^2 times the convergent error straddles 1/sqrt(m^2+4).
            check(sign(u[n]**2*abs(r-t)*(2*t-m)-1) == -(-1)**n, "Hurwitz oscillation")
            r = m+1/r
        for n in range(1, 97):
            g = gcd(u[n], u[n-1]-1)
            if n % 2:
                formula = 2 if m % 2 and n % 3 == 0 else 1
            else:
                j = n//2
                formula = u[j-1]+u[j+1] if j % 2 else gcd(m, 2)*u[j]
            check(g == formula, "return-grid content")
            if n == 24:
                counts[m] = g
        if m == 1:
            check(counts[1] == u[12] == 144 and u[4] == u[3]+u[2] == 3, "return grid and fiber")
            check(modular_order(p, 144) == 24, "primitive grid age")
    check(modular_order(p, 4) == 6 and modular_order(p, 2) == 3, "prime-power loss")
    check(2-p == p**-2 and 2-p < 1/(2*p-1), "pointwise Hurwitz counterexample")
    # Equal driving-point admittances, different networks.
    check(1/p == 1/(p/2+p/2) == 1/(2*p)+1/(2*p), "boundary fiber")
    cayley = (p-2)/(p+2)
    check(cayley == (4*p-7)/5 and 1-cayley**2 == 8*(p-1)/5, "boundary_cayley_eigenvalue")
    roots = (s-3, -1-s)
    check(all(x*x+4*x+2 == 0 for x in roots) and roots[0]/roots[1] == s**-2, "2O")
    codes = {str(F(a, b)): return_word(p, a, b, 24) for a, b in ((13, 16), (137, 144))}
    check(all(len(w) == 24 and w.count("1") == 8 and w.endswith("0")
              for w in codes.values()), "24 digits, 16 letters")
    return {"g24": counts, "return_grid_words": codes, "boundary_cayley_eigenvalue": cayley, "2O_ratio": s**-2,
            "strict_error_exception": 1, "CF_steps_per_cell": 2}


def queue():
    # Drained, known horizon. A burst is a positive arrival slot.
    p, s = PHI, METALS[1]
    y = p**-2
    check(y+y/(1-y) == 1 and 1/y == p*p == p+1, "queue Kraft root")
    check((s+s*s)/(s-1) == s*s and s*s-2*s-1 == 0, "dot-only cap two")
    def replay(inputs):
        backlog, log, dots = 0, [], []
        for a in inputs:
            d = backlog+a-1
            log.append(abs(d))
            dots.append(int(d >= 0))
            backlog = max(0, d)
        return tuple(log), tuple(dots), backlog, sum(x > 0 for x in inputs)

    left, right = replay((0, 1)), replay((2, 0))
    check(left[0] == right[0] == (1, 0) and left[1] != right[1], "sign fiber")
    total = 0
    for B, horizon in ((2, 8), (3, 6)):
        streams = [()]
        for _ in range(horizon):
            streams = [v+(i,) for v in streams for i in range(B+1)]
        logs, both = {}, set()
        for v in streams:
            log, dots, q, bursts = replay(v)
            if q:
                continue
            check((log, dots) not in both, "both logs injective")
            both.add((log, dots))
            hist = logs.setdefault(log, [0]*(horizon+1))
            hist[bursts] += 1
        for hist in logs.values():
            check(sum(c*y**k for k, c in enumerate(hist)) <= 1, "magnitude Kraft mass")
        check(logs[(1,)*(horizon-1)+(0,)] == [0, 2]+[1]*(horizon-2)+[0], "reset block")
        total += len(both)
    return {"drained_inputs": total, "magnitude_growth": 1/y, "dot_cap2_growth": s*s,
            "fiber": [left, right]}


def schur():
    # C_j = 2 cos(j*pi/5) from C_0=2, C_1=phi, C_{j+1}=phi C_j-C_{j-1}.
    p, root = PHI, 2*PHI-1
    c = [ZPhi(2), p]
    for _ in range(9):
        c.append(p*c[-1]-c[-2])
    check(c[2] == p-1 and c[5] == -2 and c[10] == 2, "decagon trace")
    odd = [4/(2-c[d]) for d in range(1, 10, 2)]
    check(odd == [6+2*root, 6-2*root, 1, 6-2*root, 6+2*root] and sum(odd) == 25,
          "odd couplings")
    row = [6*int(k == 0)-sum(x*odd[j-k] for j, x in enumerate(odd))/150 for k in range(5)]
    check([150*x for x in row] == [675, -100-20*root, -100+20*root,
                                   -100+20*root, -100-20*root], "cleared S10")
    check(row[1].b and row[1].conjugate() == row[2] and row[1].norm() == F(16, 45),
          "Galois exchange and nonintegrality")
    check([k for k in range(1, 31) if all((k*v).denominator == 1
           for x in row for v in x.coeffs())] == [30], "least common denominator")
    spectrum = [row[0]+sum(row[k]*c[2*k*j % 10] for k in (1, 2)) for j in range(5)]
    check(spectrum == [F((2*j+1)*(11-2*j), 6) for j in range(5)], "rational spectrum")
    y = (3*root-1)/4
    check(4*y*y+2*y == 11 and y.norm() == F(-11, 4) and (2*y).norm() == -11,
          "V120 nonintegral covering trace")
    # w = a+b*sqrt(2). Evaluate the V720 polynomial in the biquadratic extension.
    a, b = 7-p, -2-p
    A, B = ZPhi(0), ZPhi(0)
    for coefficient in (1, -26, 221, -626, 151):
        A, B = a*A+2*b*B+coefficient, b*A+a*B
    check(A == B == 0 and b != 0 and (a*a-2*b*b).norm() == 151, "V720 quartic")
    return {"odd": odd, "row": row, "spectrum": spectrum, "row_denominator": 30,
            "V120_y": y, "V720_w_over_sqrt2": [a, b]}


# Spherical designs and the quaternion trace margin. Coordinates need no square roots of radii.
def _signed(v):
    rows = {()}
    for x in v:
        rows = {p + (s,) for p in rows for s in (x, -x)}
    return rows


def _axes(d):
    return {tuple(s if i == j else 0 for i in range(d))
            for j in range(d) for s in (-1, 1)}


def _compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in _compositions(n - i, d - 1):
                yield (i,) + tail


def _design(points, radius2, strength, failure):
    """Check all monomials through strength, then x_0^(strength+1)."""
    dim = len(next(iter(points)))
    cap = (strength + 1) // 2
    # Sign closure cancels every monomial having any odd exponent.
    counts = {}
    for v in points:
        for i in range(dim):
            check(v[:i] + (-v[i],) + v[i+1:] in points, "coordinate reflection")
        squares = tuple(x*x for x in v)
        check(sum(squares) == radius2, "squared radius")
        counts[squares] = counts.get(squares, 0) + 1
    powers = [(count, [[s**i for i in range(cap + 1)] for s in squares])
              for squares, count in counts.items()]
    checked = 0
    for degree in range(strength + 2):
        for exps in _compositions(degree, dim):
            witness = degree == strength + 1
            if witness and exps[0] != degree:
                continue
            if not witness:
                checked += 1
            if any(e % 2 for e in exps):
                continue
            # Haar mean = product of odd double factorials / d(d+2)...
            haar = F(1)
            for e in exps:
                for j in range(1, e, 2):
                    haar *= j
            for j in range(0, degree, 2):
                haar /= dim + j
            total = 0
            for count, row in powers:
                term = count
                for i, e in enumerate(exps):
                    if e:
                        term *= row[i][e // 2]
                total += term
            divisor = len(points) * radius2**(degree // 2)
            if witness:
                check(total == divisor * failure and failure != haar, "sharp degree")
                return {"vertices": len(points), "strength": strength, "monomials": checked,
                        "next_x_power_sample_and_sphere": [failure, haar]}
            check(total == divisor * haar, f"moment {exps}")
    raise ValueError("missing design witness")


def _hamilton(q, r):
    a, b, c, d = q
    w, x, y, z = r
    return (a*w - b*x - c*y - d*z, a*x + b*w + c*z - d*y,
            a*y - b*z + c*w + d*x, a*z + b*y - c*x + d*w)


def _rotate(q, v):
    a, b, c, d = q
    t, x, y, z = _hamilton(_hamilton(q, (0,) + v), (a, -b, -c, -d))
    check(t == 0, "pure imaginary quaternion")
    return x, y, z


def _binary_group(points, generators, expected_gap):
    # Reachability and closure under generators imply full closure by associativity.
    todo = [(1, 0, 0, 0)]
    seen = set(todo)
    while todo:
        q = todo.pop()
        for g in generators:
            r = _hamilton(q, g)
            check(r in points, "quaternion generator closure")
            if r not in seen:
                seen.add(r)
                todo.append(r)
    check(seen == points, "generators span the complete set")
    h = [3 - 4*q[0]**2 for q in points]
    positive = [x for x in h if x > 0]
    check(h.count(-1) == 2 and len(positive) == len(points)-2
          and min(positive) == expected_gap, "holonomy margin")
    return {"signs": [2, 0, len(positive)], "min_positive": expected_gap,
            "attainers": positive.count(expected_gap)}


def geometry():
    ico = {v[i:] + v[:i] for v in _signed((1, PHI, 0)) for i in range(3)}
    cube, octa = _signed((1, 1, 1)), _axes(3)
    check([len(s) for s in (ico, cube, octa)] == [12, 8, 6], "S2 census")
    half = F(1, 2)
    tetra = _axes(4) | _signed((half,) * 4)
    oct_group = tetra.copy()
    h = ZMu(2, -half, half)  # sqrt(2)/2
    for i in range(4):
        for j in range(i):
            oct_group.update(_signed(tuple(h if k in (i, j) else 0 for k in range(4))))
    ico_group = tetra.copy()
    # This ordering of the last two entries aligns with cyclic (1,phi,0).
    base = (0, half, (PHI-1)*half, PHI*half)
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            k, l = [r for r in range(4) if r not in (i, j)]
            if (i + j - int(i < j)) % 2:  # parity after placing i, then j
                k, l = l, k
            ico_group.update(_signed((base[i], base[j], base[k], base[l])))
    check([len(s) for s in (tetra, oct_group, ico_group)] == [24, 48, 120], "S3 census")
    shapes = {
        "icosahedron": _design(ico, 2+PHI, 5, F(2, 15)),
        "octahedron": _design(octa, 1, 3, F(1, 3)),
        "cube": _design(cube, 3, 3, F(1, 9)),
        "2T": _design(tetra, 1, 5, F(3, 32)),
        "2O": _design(oct_group, 1, 7, F(15, 256)),
        "2I": _design(ico_group, 1, 11, F(133, 4096)),
    }
    cycle = (half, -half, -half, -half)
    turn = (PHI*half, (PHI-1)*half, half, 0)
    for q in (cycle, turn):
        check({_rotate(q, v) for v in ico} == ico, "2I action on the icosahedron")
    gaps = {
        "2T": _binary_group(tetra, (cycle, (0, 1, 0, 0)), 2),
        "2O": _binary_group(oct_group, (cycle, (h, h, 0, 0)), 1),
        "2I": _binary_group(ico_group, (cycle, turn), PHI**(-2)),
    }
    # Remove the two poles. The 2T subset above instead preserves degree five.
    cut = [v for v in ico_group if v[0]**2 != 1]
    check(len(cut) == 118 and sum(v[0]**2 for v in cut) == 118*F(14, 59)
          and F(14, 59) != F(1, 4), "59 pairs break isotropy")

    # M(A) = G - A^T G A. Columns for 5A are orthogonal in diagonal G.
    check(_rotate(cycle, (1, 2, 3)) == (2, 3, 1), "cyclic rotation")
    ell = (3, 6, 3)
    def defects(g):
        # U sends e_i to e_(i-1). Compare 25M(UL), 25M(LU).
        return [[25*g[i] - g[i-1]*ell[i-shift]**2 for i in range(3)]
                for shift in (0, 1)]
    scalar, anisotropic = defects((1, 1, 1)), defects((3, 1, 1))
    check(scalar == [[16, -11, 16], [16, 16, -11]], "scalar order blindness")
    check(anisotropic == [[66, -83, 16], [66, -2, -11]], "anisotropic separation")
    return {"designs": shapes, "holonomy": gaps, "59_pairs_x0_squared": F(14, 59),
            "25M_UL_LU": {"I": scalar, "G311": anisotropic}}


def rank_of_apparition(q):
    a, b = 0, 1
    for n in range(1, q*q+1):
        a, b = b, (a+b) % q
        if a == 0:
            return n
    raise ArithmeticError("no Fibonacci zero")


def suborders():
    """Odd powers of phi give metallic bases. Track the change of lattice."""
    records = {}
    for h in (1, 3, 5, 7, 9):
        a, index = (PHI**h).coeffs()
        m = 2*a+index
        t = ZMu(m, 0, 1)
        check((PHI**h)**2 == m*PHI**h+1, "Lucas parameter")
        failures = {}
        for q in range(2, 65):
            pisano = modular_order(PHI, q)
            z = rank_of_apparition(q*index)
            L = pisano*z//gcd(pisano, z)
            ambient = pisano//gcd(h, pisano)
            actual = modular_order(t, q)
            check(actual == L//gcd(L, h), "suborder period correction")
            check(actual % ambient == 0, "ambient divisibility")
            if gcd(index, q) == 1:
                check(actual == ambient, "coprime base change")
            if actual != ambient:
                failures[q] = [ambient, actual]
        records[h] = {"m": m, "index": index, "ambient_vs_actual": failures}
    check(records[3]["ambient_vs_actual"] == {2: [1, 2]}, "index two example")
    check(records[5]["ambient_vs_actual"][5] == [4, 20], "index five example")
    return records


def main():
    bounds = radices()
    results = {"roots_mod_p": arithmetic(), "expansions": expansions(), "periods": periods(),
               "suborders": suborders(), "residual": common_residual(bounds),
               "control_1_over_q_prefixes": control_words(bounds),
               "rotations": rotations(bounds), "ladders": ladders(), "queue": queue(),
               "schur": schur(), "geometry": geometry()}
    # Normalize integer dictionary keys before canonical sorting.
    results = json.loads(packed(results))
    digest = hashlib.sha256(packed(results).encode("ascii")).hexdigest()
    print(packed({"id": "phi-keystone", "results": results, "results_sha256": digest}))


if __name__ == "__main__":
    main()
