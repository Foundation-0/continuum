#!/usr/bin/env python3
"""Deterministic integer/rational pilot. Standard output is the canonical receipt."""
import ast
import json
import os
import stat
import sys
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt
from pathlib import Path


class Failure(ValueError):
    pass


def need(ok, why):
    if not ok:
        raise Failure(why)


def floor(x):
    return x.numerator // x.denominator


def box(lo, hi, places=9):
    """A certified outward decimal interval, stored as a pair of integer ticks."""
    need(lo <= hi, "reversed interval")
    scale = 10**places
    return [floor(lo*scale), -floor(-hi*scale)]


# Independent oracle. Two rational coordinates are equivalent to (a+b√5)/c.
@dataclass(frozen=True)
class K:
    a: Q
    b: Q = Q(0)

    def __post_init__(self):
        for field in ('a', 'b'):
            v = getattr(self, field)
            need(type(v) in (int, Q), 'exact coordinates required')
            object.__setattr__(self, field, Q(v))

    def __add__(self, t):
        return K(self.a+t.a, self.b+t.b)

    def __sub__(self, t):
        return K(self.a-t.a, self.b-t.b)

    def __mul__(self, t):
        return K(self.a*t.a+5*self.b*t.b, self.a*t.b+self.b*t.a)

    def star(self):
        return K(self.a, -self.b)

    def __truediv__(self, t):
        n = t.a*t.a-5*t.b*t.b
        if not n:
            raise ZeroDivisionError('zero norm')
        z = self*t.star()
        return K(z.a/n, z.b/n)

    def __pow__(self, n):
        need(type(n) is int, 'integer power')
        if n < 0:
            return (K(1)/self)**(-n)
        z = K(1)
        x = self
        while n:
            if n & 1:
                z = z*x
            x = x*x
            n //= 2
        return z

    def sign(self):
        a, b = self.a, self.b
        if a == 0:
            return (b > 0)-(b < 0)
        if b == 0 or a*b > 0:
            return (a > 0)-(a < 0)
        d = a*a-5*b*b
        need(d != 0, 'irrational radical')
        return 1 if d*a > 0 else -1


G = K(Q(1, 2), Q(1, 2))


def gold_oracle(x, frac_only=False):
    # Descend through exact powers even after crossing the radix point.
    v, w, pos = K(x), K(1), 0
    if frac_only:
        w, pos = w/G, -1
    else:
        while (v-w*G).sign() >= 0:
            w, pos = w*G, pos+1
    head, tail = '', ''
    while pos >= -30:
        bit = int((v-w).sign() >= 0)
        v = v-K(bit)*w
        need(v.sign() >= 0 and (v-w).sign() < 0, 'oracle residual')
        if pos >= 0:
            head += str(bit)
        else:
            tail += str(bit)
        w, pos = w/G, pos-1
    return (head or '0')+'.'+tail


def atan_bounds(q, terms):
    need(terms > 0 and terms % 2 == 0 and q > 1, "atan parameters")
    a = sum(Q((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(terms))
    return a, a+Q(1, (2*terms+1)*q**(2*terms+1))


S = 10**90


def intervals():
    # Machin, checked against the independent Størmer identity.
    a, b = atan_bounds(5, 80)
    c, d = atan_bounds(239, 26)
    j, k = atan_bounds(8, 62)
    u, v = atan_bounds(57, 32)
    pi = box(16*a-4*d, 16*b-4*c, 90)
    need(pi == box(24*j+8*u+4*c, 24*k+8*v+4*d, 90), "two pi bounds")
    s = sum(Q(1, factorial(i)) for i in range(91))
    e = box(s, s+Q(2, factorial(91)), 90)
    t, h = isqrt(2*S*S), (S+isqrt(5*S*S))//2
    low, high = S, 2*S
    while high-low > 1:
        mid = (low+high)//2
        if mid**3 < (mid+S)*S*S:
            low = mid
        else:
            high = mid
    out = {'phi': (h, h+1), 'pi': pi, 'e': e, 'sqrt2': (t, t+1),
           'silver': (S+t, S+t+1), 'rho': (low, high)}
    for name, (l, r) in out.items():
        need(S < l < r == l+1, 'isolation '+name)
    return out


# X^degree = sum rel[i] X^i. None keeps the full polynomial.
REL = {'phi': (1, 1), 'pi': None, 'e': None, 'sqrt2': (2, 0),
       'silver': (1, 2), 'rho': (1, 1, 0)}


def sub(x, y, d=1):
    n = max(len(x), len(y))
    a, b = x+(0,)*(n-len(x)), y+(0,)*(n-len(y))
    return tuple(v-d*w for v, w in zip(a, b))


class Base:
    def __init__(self, name, ends):
        self.name, self.rel = name, REL[name]
        self.l, self.h = ends
        self.lo, self.hi = Q(self.l, S), Q(self.h, S)
        self.m = self.l//S
        need(self.m == self.h//S and self.m >= 1, 'alphabet')
        self.weights = [(S, S)]
        if self.rel:
            f = tuple(-u for u in self.rel)+(1,)
            need(self.raw_sign(f) == 0, 'isolate polynomial')
            for x, sg in ((self.lo, -1), (self.hi, 1)):
                need(sg*sum(v*x**i for i, v in enumerate(f)) > 0, 'root bracket')

    def reduce(self, x):
        z = list(x)
        while self.rel and len(z) > len(self.rel):
            v = z.pop()
            for i, t in enumerate(self.rel, len(z)-len(self.rel)):
                z[i] += v*t
        while len(z) > 1 and z[-1] == 0:
            z.pop()
        return tuple(z)

    def raw_sign(self, x):
        # Enclose every monomial from both sides on the common 10^-90 grid.
        while len(self.weights) < len(x):
            a, b = self.weights[-1]
            self.weights.append((a*self.l//S, -(-b*self.h//S)))
        low = high = 0
        for v, (a, b) in zip(x, self.weights):
            low += v*(a if v >= 0 else b)
            high += v*(b if v >= 0 else a)
        return (low > 0)-(high < 0)

    def sign(self, x):
        x = self.reduce(x)
        if x == (0,):
            return 0
        s = self.raw_sign(x)
        need(s != 0, 'uncertified sign '+self.name)
        return s

    def times(self, x):
        return self.reduce((0,)+x)

    def digit(self, x, den=1):
        # x/den is a state in [0,1], allowing the special endpoint 1.
        r = self.times(x)
        for d in range(self.m, -1, -1):
            y = sub(r, (d*den,))
            if self.sign(y) >= 0:
                need(self.sign(sub(y, (den,))) < 0, 'remainder too large')
                return d, self.reduce(y)
        raise Failure('negative remainder')

    def digits(self, n, endpoint=False):
        x, head, tail = (n,), '', ''
        if not endpoint:
            w = [(1,)]
            while self.sign(sub(x, self.times(w[-1]))) >= 0:
                w.append(self.times(w[-1]))
            for p in reversed(w):
                d = 0
                while self.sign(sub(x, p)) >= 0:
                    x = self.reduce(sub(x, p))
                    d += 1
                need(d <= self.m, 'head digit')
                head += str(d)
        for _ in range(30):
            d, x = self.digit(x)
            tail += str(d)
        return (head or '0')+'.'+tail, x == (0,)

    def register(self, unit):
        bits = self.m.bit_length()
        n = 8//bits
        # Image T^j(cylinder)=[0,r). Branch d has upper end min(1,βr-d).
        ends = [(1,)]
        counts = [1]
        boundary = (1,)
        maximal, largest = (1,), []
        for j in range(1, n+1):
            for digit in range(self.m,-1,-1):
                top = self.reduce(sub(self.times(maximal),(digit,)))
                if self.sign(top) > 0:
                    maximal = (1,) if self.sign(sub(top,(1,))) >= 0 else top
                    largest.append(digit)
                    break
            nxt = []
            for r in ends:
                for d in range(self.m+1):
                    s = self.reduce(sub(self.times(r), (d,)))
                    if self.sign(s) > 0:
                        nxt.append((1,) if self.sign(sub(s, (1,))) >= 0 else s)
            ends = nxt
            need((1,) in ends, 'full cylinder')
            # Independent first-mismatch count against d(1).
            a = sum(int(unit[i-1])*counts[j-i] for i in range(1, j+1))
            _, boundary = self.digit(boundary)
            a += int(boundary != (0,))
            need(a == len(ends), 'prefix count')
            counts.append(a)
        total = (0,)
        for r in ends:
            total = sub(total, r, -1)
        need(self.sign(sub(total, (0,)*n+(1,))) == 0, 'partition mass')
        l,h = Q(0),Q(0)
        poly = (0,)
        for digit in largest:
            l,h = l*self.lo+digit,h*self.hi+digit
            poly = sub(self.times(poly),(digit,),-1)
        need(self.sign(sub(sub((0,)*n+(1,),poly),maximal)) == 0, 'last cell')
        return dict(bits_per_digit=bits, digits=n, prefix_counts=counts,
                    largest=''.join(map(str,largest)), maximum_in_lsb=box(l,h),
                    cells=len(ends), raw_radius=box(1/(2*self.hi**n), 1/(2*self.lo**n)),
                    recoded_radius=str(Q(1, 2*len(ends))))

    def cf(self):
        lo, hi, out = self.lo, self.hi, []
        for _ in range(20):
            a = floor(lo)
            need(a == floor(hi) and lo > a, 'continued fraction')
            out.append(a)
            lo, hi = 1/(hi-a), 1/(lo-a)
        return out


def spectral_coefficients(pi):
    bern = [Q(1)]
    for n in range(1, 13):
        bern.append(-sum(comb(n+1, j)*bern[j] for j in range(n))/(n+1))
    c = [abs(bern[s])*2**(s-1)/factorial(s) for s in range(2, 13, 2)]
    need(c == [Q(1,d) for d in (6, 90, 945, 9450, 93555)]+[Q(691,638512875)],
         'Euler constants')
    for i in range(3):
        s = 2*i+2
        y = sum(Q(1,j**s) for j in range(1,401))
        need(y+Q(1,(s-1)*401**(s-1)) <= c[i]*pi.lo**s <= c[i]*pi.hi**s
             <= y+Q(1,(s-1)*400**(s-1)), 'series integral sandwich')
    need(c[0]*Q(3,4) == Q(1,8), 'odd Basel')
    return c


def unit_tests(b, pi, cs):
    same = b.name == 'pi'
    need(same or b.hi < pi.lo, 'phase gap')
    ratio = (Q(1), Q(1)) if same else (pi.lo/b.hi, pi.hi/b.lo)
    unit = b.rel is not None and b.rel[0] == 1
    inverse = None
    if unit:
        inverse = tuple(-v for v in b.rel[1:])+(1,)
        need(b.sign(sub(b.times(inverse), (1,))) == 0, 'inverse')
    # Full-turn period, weight-matched denominators, and carry polynomials.
    return dict(inverse_coeffs=inverse, carry_011=b.sign((-1,-1,1)) == 0,
                carry_2=b.sign((1,0,-2,1)) == 0,
                step=b.sign((-1,1)), unit_scale=box(b.lo,b.hi),
                denominator_step=box(1/b.hi,1/b.lo),
                period=box(*ratio), closes_at_one=same, gaussian_fixed=same,
                zeta_over_beta=[box(c*ratio[0]**(2*i), c*ratio[1]**(2*i))
                                for i,c in enumerate(cs,1)])


def schedule(letters):
    """The longest distinct prefix is optimal. Check by shortest segmentation."""
    seen, greedy = set(), 1
    for x in letters:
        if x in seen:
            greedy += 1
            seen.clear()
        seen.add(x)
    best = [0]
    for i in range(1,len(letters)+1):
        best.append(1+min(best[j] for j in range(max(0,i-8),i)
                          if len(set(letters[j:i])) == i-j))
    need(greedy == best[-1], 'bronze cuts')
    return greedy


def timing(b):
    def fl(q, offset=0):
        a, c = (q*b.l+offset)//S, (q*b.h+offset)//S
        need(a == c, 'undecided floor')
        return a

    gaps, norms = [], []
    for q in range(1,257):
        p = fl(q, S//2)
        a, c = q*b.l-p*S, q*b.h-p*S
        need(a*c > 0, 'unresolved norm')
        l, h = sorted((abs(a), abs(c)))
        gaps.append((l,h,q,p))
        norms.append((l*q,h*q,q,p))

    def argmin(rows):
        l,h,q,p = min(rows)
        need(all(a > h for a,_,i,_ in rows if i != q), 'minimum isolation')
        return dict(q=q,p=p,ticks=box(Q(l,S),Q(h,S)))

    sizes = [8,16,64,128,256]
    data = {str(n):argmin(gaps[:n-1]) for n in sizes}
    # Direct check by cyclic sorting, with intervals for all adjacent gaps.
    for n in sizes:
        locs = sorted((i*b.l-fl(i)*S,i*b.h-fl(i)*S) for i in range(n))+[(S,S)]
        low = min(y[0]-x[1] for x,y in zip(locs,locs[1:]))
        high = min(y[1]-x[0] for x,y in zip(locs,locs[1:]))
        need(0 < low <= min(gaps[:n-1])[0] <= min(gaps[:n-1])[1] <= high,
             'rotation check')
    stride = fl(256,S//2)%256
    period = 256//gcd(stride,256)
    need(len({j*stride%256 for j in range(256)}) == period, 'digital period')
    labels = [fl(8*j)%8 for j in range(64)]
    return dict(gaps=data, norm_min=argmin(norms), stride=stride, period=period,
                dial_cuts=schedule(labels), first_buffers=labels[:8])


def packing(b):
    # Pairwise enumeration in the basis 1, X. Axial edges compete with cross edges.
    points = []
    for s,t in product((-1,1), repeat=2):
        v = [(0,0),(s,0),(0,t)]
        points += [v[i:]+v[:i] for i in range(3)]
    dists = []
    for v,w in combinations(points,2):
        a,c,d = 0,0,0
        for (x,y),(u,z) in zip(v,w):
            a += (x-u)**2
            c += 2*(x-u)*(y-z)
            d += (y-z)**2
        dists.append((a,c,d))
    # Compare without a square root. All vertices have the same norm.
    best = dists[0]
    for ds in dists:
        if b.sign(sub(ds,best)) < 0:
            best = ds
    count = sum(b.sign(sub(ds,best)) == 0 for ds in dists)
    side = b.sign((-1,-1,1))
    expected = (4,) if side >= 0 else (2,-2,2)
    need(b.sign(sub(best,expected)) == 0 and count == {-1:24,0:30,1:6}[side],
         'edge census')
    a,c,d = best
    need(c <= 0, 'distance sign')
    l = (a+c*b.hi+d*b.lo**2)/(1+b.hi**2)
    h = (a+c*b.lo+d*b.hi**2)/(1+b.lo**2)
    return dict(contacts=count,min_chord_sq=box(l,h))


def orbit(b, p, q, cap=20000):
    x, seen = (p,), {}
    while x not in seen:
        need(len(seen) < cap, 'uncertified orbit')
        seen[x] = len(seen)
        _,x = b.digit(x,q)
    return seen[x], len(seen)-seen[x]


def grid(m,n):
    def u(k):
        a,c = 0,1
        for _ in range(k):
            a,c = c,a+m*c
        return a
    g = gcd(u(n),u(n-1)-1)
    r = n//2
    if n%2:
        expected = 2 if m%2 and n%3 == 0 else 1
    elif r%2:
        expected = u(r-1)+u(r+1)
    else:
        expected = gcd(m,2)*u(r)
    need(g == expected, 'content formula')
    return g


def metallic(b):
    m = b.m
    gs = [grid(m,n) for n in range(1,49)]
    periods, checked = {}, 0
    for q in range(2,25):
        r,s = 1,0
        for j in range(1,q*q+1):
            r,s = s%q,(r+m*s)%q
            if (r,s) == (1,0):
                break
        need((r,s) == (1,0), 'companion return')
        for p in range(1,q):
            if gcd(p,q) == 1:
                pre, per = orbit(b,p,q)
                need((pre,per) == (0,j), 'rational period')
                need(all((g%q == 0) == (n%per == 0) for n,g in enumerate(gs,1)),
                     'grid vs orbit')
                checked += 1
        periods[q] = j
    if m == 1:
        need(gs[23] == 144, '144 grid')
        for p,q in ((13,16),(137,144)):
            need(orbit(b,p,q) == (0,24), 'EIM-1 clock')
    return dict(grid=gs, periods=periods, reduced_checked=checked)


def plastic_trap(b):
    # trace(z), trace(Xz), trace(X²z). Invert the integral matrix by adjugate.
    need(b.lo > Q(64,49) and b.hi < Q(4,3), 'conjugate bound')
    traps = []
    for u,v,w in product(range(-16,17),range(-15,16),range(-14,15)):
        # 3a+2c=u, 2d+3c=v, 2a+3d+2c=w.
        c = 4*u+9*v-6*w
        if c%23:
            continue
        c //= 23
        if (u-2*c)%3 or (v-3*c)%2:
            continue
        a,d = (u-2*c)//3,(v-3*c)//2
        z = (a,d,c)
        need(2*a+3*d+2*c == w, 'adjugate')
        if b.sign(z) >= 0 and b.sign(sub(z,(1,))) < 0:
            y, k = b.reduce(z), 0
            while y != (0,):
                need(k < 1000, 'nonterminating plastic trap')
                _,y = b.digit(y)
                k += 1
            traps.append((k,z))
    need(traps and max(traps)[0] > 0, 'plastic trap nonvacuity')
    tests = [(p,q,*orbit(b,p,q)) for q in range(2,25)
             for p in range(1,q) if gcd(p,q) == 1]
    split = next(((p,q,n,r) for p,q,_,n in tests for j,k,_,r in tests
                  if k == q and j == 1 and n != r), None)
    return dict(trap_count=len(traps),longest=max(traps),reduced_checked=len(tests),
                pure=sum(t[2]==0 for t in tests), split_witness=split,
                orbits=tests)


def field_checks(b):
    need(G*G == G+K(1) and K(1)/G == G-K(1), 'unit identity')
    need(K(1,1).sign() == 1 and K(-2,1).sign() == 1 and K(2,-1).sign() == -1,
         'radical comparisons')
    for a,c in product(range(-6,7), repeat=2):
        z = K(a)+K(c)*G
        need(z/G == K(c-a)+K(a)*G, 'shift')
        need(z*z.star() == K(a*a+a*c-c*c), 'norm')
        if z != K(0):
            need((K(Q(2,7),Q(3,11))/z)*z == K(Q(2,7),Q(3,11)), 'division')
    u,v = 0,1
    for n in range(1,129):
        u,v = v,u+v
        luc = 2*v-u
        need(G**n == K(v-u)+K(u)*G, 'power')
        need(G**n-K(luc) == K((-1)**(n+1))*G**(-n), 'signed Lucas error')
        need(K(u)*G-K(v) == K((-1)**(n+1))*G**(-n), 'CF error')
        need(v*(v-u)-u*u == (-1)**n, 'Cassini')
    words = [gold_oracle(i) for i in range(1,11)]
    need(words == [b.digits(i)[0] for i in range(1,11)], 'two digit routes')
    need(all('11' not in s.replace('.','') for s in words), 'adjacency')
    need(gold_oracle(1,True) == b.digits(1,True)[0], 'two endpoint routes')
    return dict(coordinates=169, power_checks=128, independent_words=11)



def addition_check():
    # Two legal width-8 inputs in columns 7..0, output in columns 9..-2.
    # Clearing the two rightmost places gives an integer-pair dictionary.
    def coords(bits):
        x,y = 0,0
        for d in bits:
            x,y = y+int(d),x+y
        return x,y
    outputs = {}
    for digits in product('01',repeat=12):
        w = ''.join(digits)
        if '11' not in w:
            z = coords(w)
            need(z not in outputs,'ambiguous canonical sum')
            outputs[z] = w
    inputs = [coords(w+'00') for w in (format(i,'08b') for i in range(256))
              if '11' not in w]
    histogram = [0,0,0]
    for (a,c),(d,e) in product(inputs, repeat=2):
        need((a+d,c+e) in outputs, 'addition out of bounds')
        word = outputs[a+d,c+e]
        histogram[len(word[10:].rstrip('0'))] += 1
    need(len(inputs) == 55 and histogram[2] > 0 and sum(histogram) == 3025,
         'sharp addition width')
    return histogram


def coordinate_checks():
    checked = 0
    for a,c in product(range(5),repeat=2):
        target = ((a+3*c)%5 == 0)
        need(target == ((-a+2*c)%5 == 0 and (2*a+c)%5 == 0),'prime at five')
        for d,e in product(range(5),repeat=2):
            need(((a+3*c)*(d+3*e)-(a*d+c*e+3*(a*e+c*d+c*e)))%5 == 0,
                 'residue multiplication')
            checked += 1
    # Check the two-output upper bound with actual floor rounding.
    for i,j in product(range(1,6),repeat=2):
        x,y = Q(i,5),Q(j,5)
        loss = x+y-floor(x)-floor(y)
        need(0 <= loss < 2, 'quantized slack')
    return checked


def interval_digits(l,h,n):
    # No polynomial reductions or beta-transformation code. Used only off exact ties.
    r,s = Q(n),Q(n)
    k = 0
    while h**(k+1) <= n:
        k += 1
    need(l**(k+1) > n,'leading place')
    text = ''
    for j in range(k,-31,-1):
        if j == -1:
            text += '.'
        x,y = sorted((l**j,h**j))
        d = (r//y)
        need(d == s//x, 'positional oracle')
        r,s = r-d*y,s-d*x
        text += str(d)
    return text


def language():
    # All legal binary prefixes. Appending a single 1 may create a long carry.
    legal = ['']
    f,g = 1,2
    maxima = []
    for n in range(1,17):
        mx = 0
        for w in legal:
            z = '0'+w+'1'
            k = 0
            while '011' in z:
                z = z.replace('011','100',1)
                k += 1
            need('11' not in z, 'illegal carry result')
            mx = max(mx,k)
        need(mx == n//2, 'cascade depth')
        maxima.append(mx)
        legal = [w+c for w in legal for c in '01' if '11' not in w+c]
        f,g = g,f+g
        need(len(legal) == f, 'language size')
    wts = [1,2]
    for _ in range(14):
        wts.append(sum(wts[-2:]))
    values = [sum(int(c)*v for c,v in zip(w,wts[::-1])) for w in legal]
    need(values == list(range(f)), 'Zeckendorf enumeration')
    # Accepted difference paths for padded finite words. A nonzero state
    # that cannot reach zero is discarded in the reverse pass.
    start = (0,0)
    states, edges, todo = {start}, [], [start]
    while todo:
        a,c = todo.pop()
        for d in (-1,0,1,2):
            p,q = c+d,a+c
            z = K(p)+K(q)*G
            h,r = K(2)*G,K(2)*G**2
            if (h*h-z*z).sign() >= 0 and (r*r-z.star()*z.star()).sign() >= 0:
                edges.append(((a,c),d,(p,q)))
                if (p,q) not in states:
                    states.add((p,q))
                    todo.append((p,q))
    keep = {start}
    while True:
        new = keep | {s for s,_,t in edges if t in keep}
        if new == keep:
            break
        keep = new
    trimmed = [(s,d,t) for s,d,t in edges if s in keep and t in keep]
    need((len(keep),len(trimmed)) == (16,36), 'difference graph')
    return dict(append_max=maxima, zeckendorf_words=f, extra_columns=addition_check(),
                difference_states=len(keep),difference_edges=len(trimmed))


def queue():
    # Independent full history census under the specified drained observation.
    y = G**(-2)
    need(y+y/(K(1)-y) == K(1), 'Kraft root')
    need(y**2-K(3)*y+K(1) == K(0), 'magnitude polynomial')
    census = []
    for ell in range(9):
        coeff = [0]*(ell+2)
        for stream in product(range(3), repeat=ell+1):
            q, marks = 0,[]
            for a in stream:
                d = q+a-1
                q = max(0,d)
                marks.append(abs(d))
            if not q and marks == [1]*ell+[0]:
                coeff[sum(x>0 for x in stream)] += 1
        expected = [int(k == 1)+int(1 <= k <= ell) for k in range(ell+2)]
        need(coeff == expected, 'reset fiber')
        need((K(1)-sum((K(v)*y**k for k,v in enumerate(coeff)),K(0))).sign() > 0,
             'finite Kraft slack')
        census.append(coeff)
    return dict(reset_coefficients=census, critical_y='(3-sqrt(5))/2',
                histories=sum(3**j for j in range(1,10)))


def equilibrium():
    # Exact stationary Markov weights and eigenvalue.
    a = K(1)/G
    p = G**2/(G**2+K(1))
    r = K(1)-p
    need(a+a*a == K(1) and p*a+r == p and p*a*a == r, 'stationarity')
    # Distinct states in the same record with different next records.
    states = [(x,y) for x,y in product(range(2),repeat=2)]
    images = [((x+y)%2,x) for x,y in states]
    need(set(states) == set(images) and images[0][0] != images[1][0], 'quotient')
    need(images[1:] == [(1,0),(1,1),(0,1)], 'cycle mod 2')
    # LP/Delsarte bound for a unit sphere in three dimensions.
    t = K(0,Q(1,5))
    c = K(Q(1,5))+(t-t*t)/K(3)-t**3
    need(c.sign() > 0 and K(12)*c == K(2)*(K(1)+t)**2*(K(1)-t), 'spherical bound')
    need(K(4)/(K(1)+G**2) == K(2)*(K(1)-t), 'packing equality')
    return dict(residue_pairs=coordinate_checks(),zero_mass='phi^2/(phi^2+1)', F_mod_two=images,
                sphere_bound=12)


PI_DIGITS = {4:'10.220122021121110301000010110010',
             5:'11.220122021121110301000010110010',
             7:'20.202112002100000030020121222100',
             10:'100.010221222211211220011112102012'}
PI_CF = [3,7,15,1,292,1,1,1,2,1,3,1,14,2,1,1,2,2,2,2]
NAMES = ('phi','pi','e','sqrt2','silver','rho')


def audit(t):
    """Independent acceptance predicates also exercised on corrupt witnesses."""
    rows = t['bases']
    need(tuple(rows) == NAMES, 'matched set')
    for name,count in zip(NAMES,(55,129,60,25,41,15)):
        a = rows[name]
        op = a['operators']
        need(a['register']['cells'] == count, 'cell count')
        need(op['closes_at_one'] == (name=='pi'), 'phase')
        need(op['carry_011'] == op['carry_2'] == (name=='phi'), 'carry identity')
        need((op['inverse_coeffs'] is not None) == (name in ('phi','silver','rho')),
             'unit class')
        tm = a['timing']
        need(tm['period'] == 256//gcd(tm['stride'],256), 'stride')
        need(a['packing']['contacts'] == (30 if name=='phi' else
             24 if name in ('rho','sqrt2') else 6), 'contact count')
    p,g = rows['pi'],rows['phi']
    need(all(p['words'][i] == w for i,w in PI_DIGITS.items()), 'source digits')
    need(p['d_one'] == '301102111002022113000102000210', 'source endpoint')
    need(p['cf'] == PI_CF and g['cf'] == [1]*20, 'source CF')
    need(p['operators']['zeta_over_beta'][0] == box(Q(1,6),Q(1,6)), 'Euler')
    need(g['words'][2] == '10.01'+'0'*28, 'two')
    need(g['d_one'] == '11'+'0'*28, 'Parry boundary')
    need(g['operators']['inverse_coeffs'] == (-1,1), 'inverse sign')
    need(t['gold']['grid'][23] == 144 and t['silver']['grid'][23] == 27720, 'return')
    need(t['plastic']['split_witness'] == (3,4,28,14) and
         (4,5,4,24) in t['plastic']['orbits'], 'plastic control')
    need(t['language']['append_max'] == [n//2 for n in range(1,17)], 'propagation')
    need(t['queue']['reset_coefficients'][3] == [0,2,1,1,0], 'burst')
    need(t['binary']['radius'] == '1/512', 'binary radius')
    for n,winners in zip(('8','16','64','128','256'),
                         (['phi'],['phi'],['e'],['sqrt2','silver'],['rho'])):
        gaps = {b:r['timing']['gaps'][n]['ticks'] for b,r in rows.items()}
        need(min(gaps[b][0] for b in winners) > max(gaps[b][1] for b in rows
             if b not in winners), 'timing rank')
        need(gaps['silver'] == gaps['sqrt2'], 'translation')
    need(all(g['packing']['min_chord_sq'][0] > rows[n]['packing']['min_chord_sq'][1]
             for n in NAMES[1:]), 'packing rank')


def faults(t):
    corrupt = [
        (('bases','pi','words',7), '20.'+'0'*30,'source digits'),
        (('bases','pi','cf'), PI_CF[::-1], 'source CF'),
        (('bases','pi','d_one'),'3'+'0'*29,'source endpoint'),
        (('bases','pi','operators','zeta_over_beta',0),[0,1],'Euler'),
        (('bases','phi','operators','inverse_coeffs'),(1,-1),'inverse sign'),
        (('bases','phi','operators','closes_at_one'),True,'phase'),
        (('bases','phi','d_one'),'10'*15,'Parry boundary'),
        (('bases','phi','words',2),'10.1','two'),
        (('bases','silver','operators','carry_2'),True,'carry identity'),
        (('bases','sqrt2','operators','inverse_coeffs'),(0,1),'unit class'),
        (('bases','phi','register','cells'),256,'cell count'),
        (('bases','phi','timing','period'),256,'stride'),
        (('bases','rho','packing','contacts'),30,'contact count'),
        (('gold','grid',23),145,'return'),
        (('plastic','split_witness'),(3,4,14,14),'plastic control'),
        (('queue','reset_coefficients',3,1),1,'burst'),
        (('language','append_max',15),1,'propagation'),
        (('binary','radius'),'1/256','binary radius'),
        (('bases','e','timing','gaps','64','ticks'),[0,0],'timing rank'),
        (('bases','phi','packing','min_chord_sq'),[0,1],'packing rank')]
    caught = []
    for path,value,why in corrupt:
        trial = deepcopy(t)
        obj = trial
        for k in path[:-1]:
            obj = obj[k]
        need(obj[path[-1]] != value, 'unchanged mutant')
        obj[path[-1]] = value
        try:
            audit(trial)
        except Failure as exc:
            need(str(exc) == why, 'wrong rejection')
            caught.append(why)
        else:
            raise Failure('mutant survived '+why)
    try:
        K(1)/K(0)
    except ZeroDivisionError:
        caught.append('zero norm')
    need(len(caught)==len(corrupt)+1,'unrejected negative')
    return caught


def build():
    os.environ.setdefault('CUDA_VISIBLE_DEVICES', '')
    os.environ.setdefault('PYTHONDONTWRITEBYTECODE', '1')
    need(os.environ.get('CUDA_VISIBLE_DEVICES') == '' and
         os.environ.get('PYTHONDONTWRITEBYTECODE') == '1', 'set CPU environment')
    tree = ast.parse(Path(__file__).read_bytes())
    need(not any(isinstance(n,ast.Assert) or (isinstance(n,ast.Constant) and
        isinstance(n.value,(float,complex))) for n in ast.walk(tree)), 'AST check')
    bb = {name:Base(name,ends) for name,ends in intervals().items()}
    pi = bb['pi']
    need(Q(1,294*113**2) < Q(355,113)-pi.hi < Q(355,113)-pi.lo < Q(1,292*113**2),
         '355/113')
    cs = spectral_coefficients(pi)
    rows = {}
    for name,b in bb.items():
        samples = {n:b.digits(n) for n in range(1,11)}
        if name in ('pi','e'):
            for n,(text,_) in samples.items():
                need(text == interval_digits(b.lo,b.hi,n), 'interval control')
        unit = b.digits(1,True)[0].split('.')[1]
        rows[name] = dict(interval_90=[b.l,b.h], operators=unit_tests(b,pi,cs),
            words={i:w for i,(w,_) in samples.items()}, d_one=unit,
            stopped=[i for i,(_,stop) in samples.items() if stop], cf=b.cf(),
            timing=timing(b), register=b.register(unit), packing=packing(b))
    need(schedule([i%8 for i in range(64)]) == 8, 'round robin')
    cert = dict(bases=rows, ticks='1/1000000000', interval_90_ticks='10^-90',
                euler=list(map(str,cs)), field=field_checks(bb['phi']),
                language=language(), gold=metallic(bb['phi']), silver=metallic(bb['silver']),
                plastic=plastic_trap(bb['rho']), queue=queue(), quotient=equilibrium(),
                binary=dict(cells=256,maximum_in_lsb=255,radius=str(Q(1,2*256)),stride=1,period=256,dial_cuts=8))
    audit(cert)
    cert['rejected'] = faults(cert)
    return (json.dumps(cert,sort_keys=True,indent=2,allow_nan=False)+'\n').encode('ascii')


def check_file(expected):
    path = Path(__file__).with_name('receipt.json')
    fd = os.open(path,os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        st = os.fstat(fd)
        need(stat.S_ISREG(st.st_mode) and st.st_size == len(expected), 'receipt shape')
        need(os.read(fd,len(expected)+1) == expected, 'receipt bytes')
    finally:
        os.close(fd)


if __name__ == '__main__':
    try:
        need(sys.argv[1:] in ([],['--check']), 'usage: verify_phi_keystone.py [--check]')
        data = build()
        if len(sys.argv) == 2:
            check_file(data)
            print('PASS receipt.json')
        else:
            sys.stdout.buffer.write(data)
    except (Failure, OSError) as exc:
        sys.exit('FAIL '+str(exc))
