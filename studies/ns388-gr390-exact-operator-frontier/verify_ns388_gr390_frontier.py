"""Exact finite certificates. Run directly with Python 3. No PDE inputs are inferred."""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, gcd, prod


counts = {}


def pair(tag, actual, expected, control):
    """Same decision on the witness and a changed input or a rival prediction."""
    if actual != expected or actual == control:
        raise ArithmeticError(f"{tag}: got {actual!r}, target {expected!r}, null {control!r}")
    group = tag.split()[0]
    counts[group] = counts.get(group, 0) + 1


def sign(x):
    return (x > 0) - (x < 0)


def trans(m):
    return list(zip(*m))


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in trans(b)] for row in a]


def gram_defect(m, cap=1, weight=1):
    return [[cap*(i == j)-weight*v for j, v in enumerate(row)]
            for i, row in enumerate(mul(trans(m), m))]


def minor(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def det(a):
    # Clear row denominators before fraction-free elimination.
    scale, b = 1, []
    for row in a:
        d = 1
        for x in row:
            d = d*x.denominator // gcd(d, x.denominator)
        scale *= d
        b.append([int(x*d) for x in row])
    if not b:
        return F(1)
    prev = 1
    for j in range(len(b)-1):
        k = next((k for k in range(j, len(b)) if b[k][j]), None)
        if k is None:
            return F(0)
        if k != j:
            b[k], b[j] = b[j], b[k]
            scale = -scale
        p = b[j][j]
        for r in range(j+1, len(b)):
            for c in range(j+1, len(b)):
                v, rem = divmod(b[r][c]*p-b[r][j]*b[j][c], prev)
                if rem:
                    raise ArithmeticError("non-exact pivot")
                b[r][c] = v
        prev = p
    return F(b[-1][-1], scale)


def leads(a):
    return tuple(sign(det(minor(a, range(k), range(k)))) for k in range(1, len(a)+1))


def shear(links):
    n = len(links)+1
    return [[F(prod(links[i:j]), factorial(j-i)) if j >= i else F(0)
             for j in range(n)] for i in range(n)]


def two_pass(links, d):
    u = shear(links)
    v = shear([-x for x in links])
    return mul(v, [[x*d[i]*d[j] for j,x in enumerate(row)] for i,row in enumerate(u)])


TRIPLE = (11, 4, 1)
DOUBLE = (176, 64, 16) + TRIPLE
S = F(7, 3)
BRIDGE = F(1, 1024)
M = two_pass([4], [F(1, 2), F(1, 4)])


def dwell(rates, base, k, bridge=BRIDGE):
    links = [bridge if j % 3 == 0 else S for j in range(1, len(rates))]
    return two_pass(links, [base**(k*a) for a in rates])


def enclosed(rates, base, k, bridge=BRIDGE, precision=80):
    # Congruence on the output Gram defect. Rounding DOWN all diagonal entries
    # in D by less than 1/B costs at most 4 ||U||_F^2/B in operator norm.
    u = shear([bridge if i % 3 == 0 else S for i in range(1, len(rates))])
    b = 1 << precision
    z = base**k
    d = [F((b*z.numerator**a)//z.denominator**a, b) for a in rates]
    v = [[x*d[i]*d[j] for j,x in enumerate(row)] for i,row in enumerate(u)]
    c = mul(u, trans(u))
    loss = mul(v, trans(v))
    err = 4*sum(x*x for row in u for x in row)/b
    def shifted(e):
        return [[x-loss[i][j]+e*(i == j) for j,x in enumerate(row)]
                for i,row in enumerate(c)]
    if min(leads(shifted(-err))) == 1:
        return 1
    if det(shifted(err)) < 0:
        return -1
    raise ArithmeticError(f"undecided at {k}")


def barrier_polynomial(rates, links, weight=1):
    """det(U U^t - D U D^2 U^t D) by sparse Laplace expansion."""
    u = shear(links)
    scale = 1
    for row in u:
        for x in row:
            scale = scale*x.denominator // gcd(scale, x.denominator)
    a = [[int(scale*x) for x in row] for row in u]
    n = len(a)
    entries = {}
    for i in range(n):
        for j in range(n):
            pol = {0: 0}
            for k in range(max(i,j), n):
                t = a[i][k]*a[j][k]
                r = rates[i]+rates[j]+2*rates[k]
                pol[0] += t
                pol[r] = pol.get(r, 0)-weight*t
            entries[i,j] = pol
    prev = {(): {0: 1}}
    for i in range(n):
        curr = {}
        for cols in combinations(range(n), i+1):
            out = {}
            for slot, j in enumerate(cols):
                sub = prev[cols[:slot]+cols[slot+1:]]
                for e, x in entries[i,j].items():
                    if (i+slot) % 2:
                        x = -x
                    for f, y in sub.items():
                        out[e+f] = out.get(e+f, 0) + x*y
            curr[cols] = {e: v for e,v in out.items() if v}
        prev = curr
    return prev[tuple(range(n))], scale**(2*n)


def pascal(poly, n):
    # Each old coefficient p_i sees exactly n-i Pascal steps.
    out = [poly.get(i, 0) for i in range(n+1)]
    for t in range(1, n+1):
        for j in range(t, 0, -1):
            out[j] += out[j-1]
    return out

def transformed(poly, n):
    return "".join("+" if x>0 else "-" if x<0 else "0" for x in pascal(poly, n))


def bands():
    for rates, base, brackets, signs in (
        (TRIPLE, F(32,33), (1,2,7,13),
         '+'*41+'-'*9+'+'*8+'-'*3+'+'+'0'*3),
        (DOUBLE, F(511,512), (1,2,7,12,17,44,121,207),
         '+'*724+'-'*133+'+'*139+'-'*51+'+'*12+'-'*11+'+'*8+'-'*4+'+'+'0'*6)):
        links = [S, S] if rates == TRIPLE else [S, S, BRIDGE, S, S]
        p, denom = barrier_polynomial(rates, links)
        n = 4*sum(rates)
        pair("C degree", max(p), n, 2*sum(rates))
        pair("C constant", p[0], denom, 0)
        pair("C transformed signs", transformed(p, n), signs, transformed(p, n-1)+'0')
        # Evaluate independently by conjugation. Deleting the shear is the control.
        val = sum(F(x, denom << j) for j,x in p.items())
        unlinked = prod(1-F(1, 2**(4*a)) for a in rates)
        pair("C polynomial at half", val, det(gram_defect(dwell(rates,F(1,2),1))), unlinked)
        if rates == DOUBLE:
            pair("C support", len(p), 901, n+1)
            pair("C bridge", dwell(rates,F(1,2),1)[2][3],
                 BRIDGE*F(1,2**11)*(F(1,2**16)-F(1,2**11)),
                 dwell(rates,F(1,2),1,0)[2][3])
        for i, k in enumerate(brackets):
            pair("C root bracket", enclosed(rates,base,k), (-1)**i, enclosed(rates,base,k+1))
        # A factor 16 separates two copies of the continuous triple bands.
        if rates == TRIPLE:
            pair("C separation", enclosed(rates,base,16), 1, enclosed(rates,base,13))
    # The standard generator loses the single-band property without equal gaps.
    # At a fixed triple dwell, both 2D adjacent blocks can miss gain.
    for k in (2,8):
        mat = dwell(TRIPLE,F(32,33),k)
        adj = [minor(mat, (j,j+1), (j,j+1)) for j in (0,1)]
        for block in adj:
            pair("C adjacency", leads(gram_defect(block)), (1,1),
                 leads(gram_defect(mat))[1:])
        pair("C hidden gain", sign(det(gram_defect(mat))), -1,
             min(sign(det(gram_defect(a))) for a in adj))


def ratios(m, x):
    full = 16*x*(x+m)/m
    adjacent = [16*m*(x+j)*(x+j+1)/((j+1)*(m-j)) for j in range(m)]
    return full, adjacent


def arithmetic():
    for m, target in [(2,F(49,81)), (3,F(115,243))]:
        full, adj = ratios(m,F(64,17))
        pair("C ratio", full/min(adj), target, full/adj[-1])
    full, adj = ratios(2, F(64,17))
    # Adjacent sufficiency fails even at a rational common shear.
    pair("C adjacency gap", full < 14**2, True, min(adj) < 14**2)
    pair("C wrong generator", adj[1]/4 < full, True, adj[1] < full)
    pair("C shear", full, F(224,17)**2, F(288,17)**2)
    pair("C adjacent", min(adj), F(288,17)**2, max(adj))
    for m in range(2,25):
        q = m//2
        bound = F((q+1)*(m-q+1), 2*(2*q*(m-q)+m))
        pair("C lower bound", sign(bound-F(1,4)), 1, sign(bound-F(1,2)))
        for j in range(1,(m+1)//2):
            x0 = F(m*(j+1), m-2*j)
            full, adj = ratios(m,x0)
            at = F((j+1)*(m-j+1), 2*(2*j*(m-j)+m))
            left = ratios(m,x0-F(1,10))[1]
            right = ratios(m,x0+F(1,10))[1]
            pair("C switch", (adj[j-1],adj[j]), (min(adj),)*2, (left[j-1],left[j]))
            pair("C switch direction", left.index(min(left)), j-1, right.index(min(right)))
            pair("C after switch", right.index(min(right)), j, left.index(min(left)))
            pair("C value at tie", full/min(adj), at, full/max(adj))
        if m % 2:
            full, adj = ratios(m,F(m*(q+1)))
            pair("C odd minimum", full/min(adj), bound, F((q+1)**2,m*m))
        else:
            pair("C even infimum", max(F((j+1)*(m-j),m*m) for j in range(m)),
                 bound, F(1,4))
    # Symmetric powers in a rational monomial basis, with the induced metric.
    # b_j is the average of the weight-j binary tensors, ||b_j||²=1/binom(m,j).
    for m in range(2,8):
        r,t,s = F(3,4),F(1,2),F(4,3)
        d = [r**(m-j)*t**j for j in range(m+1)]
        lifted = two_pass([s*j for j in range(1,m+1)],d)
        for i in range(m):
            for j in range(i+1,m+1):
                coeff = comb(j,i)*(r*r)**(m-j)*(t*t)**i
                pair("C lift", lifted[i][j], coeff*(s*t*(r-t))**(j-i),
                     coeff*(s*r*(r-t))**(j-i))
        pair("C orthonormal first link squared", (s**2)*comb(m,1), m*s*s, s*s)


def bridge_interval():
    def coefficients(j):
        poly, scale = barrier_polynomial(DOUBLE,[S,S,j*BRIDGE,S,S])
        return [F(v,scale) for v in pascal(poly,1088)]
    data = [coefficients(j) for j in range(4)]
    relative = []
    for idx, (a,b,c,d) in enumerate(zip(*data)):
        # Newton differences at 0,1,4,9 in (1024 eps)^2.
        p = b-a
        q = ((c-b)/3-p)/4
        r = (((d-c)/5-(c-b)/3)/8-q)/9
        variation = abs(p-q+4*r) + abs(q-5*r) + abs(r)
        if idx <= 1082:
            relative.append(variation/abs(a))
        elif a or variation:
            raise ArithmeticError("endpoint zero lost")
    largest = max(relative)
    pair("C coefficient sensitivity", relative.index(largest), 1059, 1082)
    pair("C enclosure", largest < F(1,64), True, largest < F(1,100))
    for k, l in [(2,1),(8,7),(12,13),(18,17),(44,45),(122,121),(207,208)]:
        pair("C center", enclosed(DOUBLE,F(511,512),k,0), -1,
             enclosed(DOUBLE,F(511,512),l,0))


def weighted_dwell():
    poly, scale = barrier_polynomial(TRIPLE, [S,S], 4)
    alt, _ = barrier_polynomial(TRIPLE, [S,S])
    pair("H weighted runs", transformed(poly,64), '+'*26+'-'*30+'+'*8+'-',
         transformed(alt,64))
    pair("H triple at zero", sum(poly.values()), -27*scale, sum(alt.values()))
    def test(k):
        return leads(gram_defect(dwell(TRIPLE,F(32,33),k),1,4))
    for k, ref, null in [(0,(-1,1,-1),1), (1,(-1,-1,1),10),
                         (10,(1,1,-1),1), (31,(1,1,-1),32), (32,(1,1,1),31)]:
        pair("H weighted inertia",test(k),ref,test(null))


def horizon():
    pair("H two-pass", M, [[F(1,4),F(1,4)],[0,F(1,16)]],
         two_pass([4],[F(1,4),F(1,2)]))
    gram = mul(trans(M),M)
    trace = gram[0][0]+gram[1][1]
    pair("H non-normal trace", trace, F(33,256), sum(M[i][i]**2 for i in range(2)))
    pair("H Gram determinant", det(gram), F(1,4096), det(M))
    pair("H discriminant", trace**2-4*det(gram), F(1025,256**2), trace**2)
    lo = leads(gram_defect(M,F(126983,10**6)))
    hi = leads(gram_defect(M,F(126984,10**6)))
    pair("H K lower", lo, (1,-1), hi)
    pair("H K upper", hi, (1,1), lo)
    # At b=4, Gram determinant as a polynomial in shear squared.
    loss = lambda s: det(gram_defect(two_pass([s],[F(1,2),F(1,4)]),1,4))
    intercept, slope = loss(0), loss(1)-loss(0)
    pair("H shear", -intercept/slope, F(189,4), F(189,16))
    pair("H shear edge", sign(loss(6)), 1, sign(loss(7)))
    # A fixed second copy generally misses the aligned norm.
    fixed, alternating = mul(M,M), mul(trans(M),M)
    one = leads(gram_defect(fixed,F(1,64)))
    two = leads(gram_defect(alternating,F(1,64)))
    pair("H fixed", one, (1,1), two)
    pair("H alignment", two, (1,-1), one)
    # Closure, reverse feedback and averaging with a transverse sign change.
    proj = [[1,0],[0,0]]
    shift = [[0,0],[1,0]]
    pair("H closure", mul(proj,shift), [[0,0],[0,0]], mul(shift,proj))
    pair("H feedback", mul(proj,mul(trans(shift),shift)), proj, mul(mul(proj,shift),shift))
    avg = [[F(1,2),F(1,2)]]
    detail = [[1],[-1]]
    pair("H detail", mul(avg,detail), [[0]], mul(avg,mul([[1,0],[0,-1]],detail)))
    # Propagate single-level inputs explicitly, starting at every possible
    # first omitted index and on both sides of each cutoff.
    for m in (F(1,4), F(3,8), F(1,2), F(3,4)):
        g = 4*m*m
        for n in range(5):
            for l in range(4):
                values = []
                for k in range(n+4):
                    raw = []
                    for j in range(n+2):
                        for level in range(l+2):
                            val = F(1)
                            pos = j
                            approx = int(j<=n and level<=l)
                            for _ in range(k):
                                val *= m
                                pos += 1
                                approx = approx*m if pos<=n else F(0)
                            raw.append(4**pos*(val-approx)**2 / (8**j*3**level))
                    values.append(max(raw))
                    target = g**k*max(F(1,2**max(0,n+1-k)), F(1,3**(l+1)))
                    pair("H cutoff", values[-1], target, F(0))
                if g<=1:
                    peak = max(max(g,F(1,2))**(n+1),F(1,3**(l+1)))
                    pair("H time supremum",max(values),peak,
                         max(values)*g if g<1 else values[0])
                else:
                    pair("H growth", values[-1]/values[-2], g, F(1))
    weighted_dwell()


def chain(n, h2=4, shift=0, error=0):
    a = gram_defect(trans(M),1-error-shift,h2)
    for j in range(n):
        for i,row in enumerate(a):
            row.extend([-int(i==2*j), -int(i==2*j+1)])
        for l in range(2):
            a.append([-int(i==2*j+l) for i in range(2*j+2)]
                     + [(F(5,2)-shift)*int(l==m) for m in range(2)])
    return a


def schur():
    # Nilpotent realization of the encounter product.
    z = [F(0)]*4
    a = [[0,0]+row for row in M] + [z,z]
    pair("B nilpotent", mul(a,a), [z]*4, mul(a,trans(a)))
    pair("B dilation", minor(mul(a,trans(a)),range(2),range(2)), mul(M,trans(M)), mul(trans(M),M))
    pair("B transpose loss", det(gram_defect([[0,0],[2,0]])), -3, 5-2**2)
    pi = [[1,-3],[0,0]]
    good = [[F(1,2),F(1,4)],[F(1,4),F(1,2)]]
    pair("B oblique", mul(pi,good)[0][0], F(-1,4), good[0][0])
    g = 0
    for n in range(1,9):
        g = 1/(F(5,2)-g)
        expected = F(2*(4**n-1),4**(n+1)-1)
        pair("B recurrence", g, expected, F(1,2))
        head = gram_defect(trans(M),1-g,4)
        factor = F(4**(n+1)-1,3*2**n)
        pair("B elimination", det(chain(n)), det(head)*factor**2, det(head))
        pair("B finite vs uniform", 1-2*g, F(3,4**(n+1)-1), 0)
    for n, h, gap, value in [(2,4125015,12548,F(925,112896)),
                             (3,3983838,-1569,F(-1891,1849600))]:
        g = F(2*(4**n-1),4**(n+1)-1)
        pair("B residual", det(gram_defect(trans(M),1-g,4)), value,
             det(gram_defect(trans(M),1,4)))
        for key, lower in [('h2',h),('shift',gap)]:
            before, after = [chain(n,**{key:F(i,10**6)}) for i in (lower,lower+1)]
            pair("B lower", leads(before), (1,)*(2*n+2), leads(after))
            pair("B upper", sign(det(after)), -1, sign(det(before)))
    lo, hi = [leads(gram_defect(trans(M),F(1,2),F(i,10**6)))
              for i in (3937515,3937516)]
    pair("B uniform lower", lo, (1,1), hi)
    pair("B uniform upper", hi, (1,-1), lo)
    pair("B error ball", min(leads(chain(2,error=F(1,100)))), 1,
         min(leads(chain(3,error=F(1,100)))))
    def scalar(a=F(1,2), b=F(5,2), c=1):
        return det([[a,-c],[-c,b]])
    pair("B tail", scalar(b=2), 0, scalar())
    pair("B link", scalar(c=F(9,8)), F(-1,64), scalar())
    pair("B remainder", scalar(a=F(2,5)), 0, scalar())
    def skip(t):
        return det([[F(1,2),-1,-t],[-1,F(5,2),-1],[-t,-1,F(5,2)]])
    pair("B extra link", skip(F(1,4)), F(-17,32), skip(0))


def window(c,p,delta,x,peak,y):
    # Minimize the prefix slack on the actual continuous excursion.
    if not 0 <= x <= peak or not 0 <= y <= peak:
        return False
    z = min(peak,max(x,F(1,2)/c))
    return c*(x+delta+z*z)>=z and y<=p*x+c*(delta+peak*peak)


def basin():
    c,p,x,d,r = F(1), F(1,5), F(10,81), F(4,81), F(2,9)
    pair("D threshold", (1-p)**2/(4*c*c*(c+1-p)**2),d,(1-p)**2/(4*c*c))
    pair("D equality", window(c,p,d,x,r,x), True, window(c,p,d,x,r,x+F(1,81)))
    pair("D beyond", window(c,p,F(5,81),x,r,F(11,81)), True,
         window(c,p,d,x,r,F(11,81)))
    pair("D peak", c*(x+d+r*r), r, c*(x+d+x*x))
    pair("D end", p*x+c*(d+r*r), x, p*x+c*(d+x*x))
    pair("D jump", window(c,p,0,0,1,1), False, window(c,p,0,0,0,0))
    pair("D double root", window(c,0,0,F(1,4),1,1), True,
         window(c,0,0,F(1,5),1,1))
    pair("D endpoint needed", window(c,p,d,x,r,r), False, window(c,p,d,x,r,x))
    pair("D contraction", window(c,1,0,F(1,8),F(9,64),F(9,64)), True,
         window(c,p,0,F(1,8),F(9,64),F(9,64)))
    p,d,u = F(-3), F(4,25), F(1,5)
    pair("D negative p", window(c,p,d,0,u,u), True, window(c,p,d,0,2,2))
    pair("D second step", window(c,p,d,u,2,2), True, window(c,p,d,u,1,1))
    c,p,d,x = F(1,2),F(3,4),F(3,16),F(1,4)
    pair("D smaller C", c*(x+d+x*x), x, p*x+c*(d+x*x))
    pair("D smaller C threshold", (1-p)**2/(4*c*c*(c+1-p)**2), F(1,9), d)
    for c in (F(1),F(3,2),F(2),F(4)):
        for p in (F(0),F(1,5),F(1,2),F(9,10)):
            a = 1-p
            r = a/(2*c*(c+a)**2)
            peak = (c+a)*r
            cap = a*a/(4*c*c*(c+a)**2)
            pair("D parametric contact", window(c,p,cap,r,peak,r), True,
                 window(c,p,cap/2,r,peak,r))
            pair("D tangency", a/c-2*(c+a)**2*r, 0, a/c-(c+a)**2*r)


if __name__ == "__main__":
    horizon()
    schur()
    arithmetic()
    bands()
    bridge_interval()
    basin()
    for name in ("H","B","C","D"):
        print(f"{name}  {counts[name]} exact checks and matched controls")
    print("PASS",sum(counts.values()),"pairs | NO_FORCED_LINK to continuum PDE conclusions")
