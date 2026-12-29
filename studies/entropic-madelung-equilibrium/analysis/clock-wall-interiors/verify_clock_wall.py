"""CPU-only exact and high-precision checks of charged clock-wall obstructions.

Python 3.13, SymPy 1.14 and mpmath 1.3. All examples are deterministic.
No network, compiler, reference checkout or generated input is required.
"""
import argparse
import contextlib
import io
import os
from itertools import combinations
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""

import mpmath as mp
import sympy as sp


def require(condition, name):
    if not condition:
        raise ArithmeticError("failed: " + name)


def zero(expr, name):
    require(sp.cancel(expr) == 0, name)


def diagonal_curvature(coords, metric, target):
    """Direct Christoffel and Riemann calculation. Use SO(3) after differentiation."""
    pairs = tuple(combinations(range(4), 2))
    g = metric
    gamma = {}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                val = ((g[i].diff(coords[j]) if i == k else 0)
                       + (g[i].diff(coords[k]) if i == j else 0)
                       - (g[j].diff(coords[i]) if j == k else 0))
                gamma[i,j,k] = val/(2*g[i])
    for h, (i,j) in enumerate(pairs):
        for k,l in pairs:
            t = gamma[i,j,l].diff(coords[k])-gamma[i,j,k].diff(coords[l])
            t += sum(gamma[i,b,k]*gamma[b,j,l]-gamma[i,b,l]*gamma[b,j,k] for b in range(4))
            goal = target[h]*g[j] if (k,l)==(i,j) else 0
            zero((t-goal).subs(coords[2],sp.pi/2), "Riemann pair "+str((i,j,k,l)))


def invariants(X,Y,Z,W):
    ric = (X+2*Y,X+2*Z,Y+Z+W,Y+Z+W)
    R, R2 = sum(ric),sum(z*z for z in ric)
    K = 4*(X*X+2*Y*Y+2*Z*Z+W*W)
    return R, R2, K, 4*(X-Y-Z+W)**2/3


def check_clock():
    t,z,th,az = sp.symbols("t z theta az")
    a,r = [sp.Function(name)(t) for name in ("a","r")]
    u = a.diff(t)/a
    v = r.diff(t)/r
    x,y = a.diff(t,2)/a,r.diff(t,2)/r
    diagonal_curvature((t,z,th,az),(-sp.S.One,a*a,r*r,r*r*sp.sin(th)**2),
                       (x,y,y,u*v,u*v,v*v+1/r**2))
    X,Y,Z,W = sp.symbols("X Y Z W")
    R,R2,K2,C2 = invariants(X,Y,Z,W)
    zero(K2-2*R2+R**2/3-C2,"Weyl decomposition")
    zero(R-2*(X+2*Y+2*Z+W),"Ricci trace")

    a,r,s,k,E,C,Q,mu,N,ad,rd,vd,ph = sp.symbols("a r s k E C Q mu N ad rd vd ph")
    q,d,h = Q**2/r**4,mu/(a*r)**2,1/r**2
    u,v = k/3+2*s,k/3-s
    en = 6*s**2-2*h+2*q+2*d
    rate = h+3*s**2+E
    sd = -k*s+(h-2*q+d)/3
    kd,ed = (2*E/C-1)*rate,-4*k*rate/3
    vel = {r:r*v, a:a*u, s:sd, k:kd, E:ed, ph:rate}

    def dt(expr):
        return sum(expr.diff(i)*j for i,j in vel.items())

    def shell(expr,name):
        zero(expr.subs(E,en), name)

    # Reduced variational equations with time lapse varied before gauge fixing.
    lag = a*r*r*(2*N*h+sp.Rational(2,3)*(ad/a-rd/r)**2/N
                 +sp.Rational(4,3)*ph*(ad/a+2*rd/r)+N*E+2*vd**2/(a*a*N)-2*N*d)
    fix = {ad:a*u,rd:r*v,vd:-Q*a/r**2,N:1}
    shell(lag.diff(N).subs(fix),"Hamiltonian constraint")
    zero(lag.diff(vd).subs(fix)+4*Q,"Maxwell momentum")
    zero(lag.diff(ph).subs(fix)-a*r*r*4*k/3,"clock coupling")
    for var,speed in [(a,ad),(r,rd)]:
        shell(lag.diff(var).subs(fix)-dt(lag.diff(speed).subs(fix)), "scale equation")
    shell(dt(en)-ed, "constraint propagation")
    w = sp.symbols("w", positive=True)
    pot = C*sp.sin(w*ph)**2
    kk = -3*pot.diff(ph)/4
    require(sp.trigsimp((kk**2-3*pot*(1-pot/C)/2).subs(C,2/(3*w**2)))==0,"expansion")
    require(sp.trigsimp((kk.diff(ph)-(2*pot/C-1)).subs(C,2/(3*w**2)))==0,"clock derivative")
    zero(3*C/8-3*E*(1-E/C)/2-3*(C-2*E)**2/(8*C),"cap")
    floor = (sp.sqrt(1+2*C*Q*Q)-1)/C
    zero(C*floor**2+2*floor-2*Q**2,"charge floor")
    zero(dt(a*r*r*s)-a*(1-2*Q**2/r**2+mu/a**2)/3,"affine tail identity")
    D,L = E**2/(2*C),4*E*rate/(3*C)
    rho,pz,pt = q+d-D,-q+d+D-L,q+D-L
    zero(dt(rho)+u*(rho+pz)+2*v*(rho+pt),"stress conservation")
    X,Y,Z,W = dt(u)+u*u,dt(v)+v*v,u*v,h+v*v

    def on_law(expr,name):
        value = sp.expand(expr).subs(k**2,3*E*(1-E/C)/2)
        shell(value,name)

    on_law(2*Z+W-rho,"G00")
    on_law(-2*Y-W-pz,"Gzz")
    on_law(-X-Y-Z-pt,"Gtheta")
    on_law(2*(X+2*Y+2*Z+W)-(3*L-4*D),"trace")
    zero(rho+pz-2*d+L,"longitudinal NEC")
    zero(rho+pt-2*q-d+L,"angular NEC")
    zero(rho-pz-(2*q+L-2*D),"longitudinal DEC")
    zero(rho-pt-(d+L-2*D),"angular DEC")
    zero(3*L-8*D-4*E*(h+3*s*s)/C,"clock stress bound")
    xx = E/C
    shell(3*L-2*(q+d+D)-((3*xx-1)*E+(4*xx-2)*h+(12*xx+6)*s*s),"SEC threshold")
    shell(rate-q-d-E/2-6*s*s,"peak NEC deficit")
    zero(dt(D)+k*L,"clock energy derivative")
    chi = sp.Symbol("chi",positive=True)
    P = -sp.sqrt(2*chi)
    zero(P.diff(chi)+2*chi*P.diff(chi,2),"degenerate scalar kinetic coefficient")
    print("PASS clock action, curvature, charge floor, affine identity, NEC/WEC/SEC/DEC, scalar constraint")


def check_static():
    t,r,th,az,M,Q,beta = sp.symbols("t r theta az M Q beta", positive=True)
    f = sp.Function("f")(r)
    def section(g):
        return -g.diff(r,2)/2,-g.diff(r)/(2*r),(1-g)/r**2
    x,y,w = section(f)
    diagonal_curvature((t,r,th,az),(-f,1/f,r*r,r*r*sp.sin(th)**2),(x,y,y,y,y,w))
    rn = 1-2*M/r+Q**2/r**2
    x,y,w = section(rn)
    target = (0,4*Q**4/r**8,(48*(M*r-Q**2)**2+8*Q**4)/r**8,48*(M*r-Q**2)**2/r**8)
    for have,want in zip(invariants(x,y,y,w),target):
        zero(have-want,"RN curvature")
    inner,outer = sp.symbols("inner outer", positive=True)
    sub = {Q**2:inner*outer,M:(inner+outer)/2}
    zero(rn.subs(sub)-(r-inner)*(r-outer)/r**2,"RN factorization")
    for h,j in ((inner,outer),(outer,inner)):
        zero(rn.diff(r).subs(sub).subs(r,h)-(h-j)/(h*h),"RN surface gravity")
        for expr in target:
            zero(sp.limit(expr,r,sp.oo),"RN infinity")
            require(expr == 0 or expr.subs(r,h).is_rational_function(h,M,Q),"finite positive horizon")
    # Matched Vaidya jump and the independent integrating factor.
    delta,l = sp.symbols("delta l")
    f2 = rn.subs(M,M+delta)
    total_f = rn.diff(r)*rn/2+rn.diff(M)*l
    zero(l*(f2/rn-1)/delta+2*l/(r*rn),"Ori mass jump")
    zero(total_f/rn-rn.diff(r)/2+2*l/(r*rn),"Ori first integral")

    # Saturation response and static stress, including point charge.
    q = Q**2/r**4
    H = 2*M/r**3-q
    A = 3*H-q
    psi = (1-sp.exp(-beta*H))/beta
    W = sp.exp(-beta*H)
    F = 1-r*r*psi
    x,y,z = section(F)
    rho,pt = 2*y+z,-x-2*y
    zero(r*H.diff(r)+A,"charged H")
    zero(F.diff(r)/r-(A*W-2*psi),"charged slope")
    zero(rho-(3*psi-A*W),"log density")
    zero(rho+pt-W*(4*q+beta*A**2)/2,"log transverse NEC")
    zero(rho+pt+r*rho.diff(r)/2,"static conservation")
    zero(r*sp.diff(r/W,r)/(r/W)-(1-beta*A),"charged twist slope")
    hh = -sp.log(1-beta/r**2)*r**3/(2*beta)+Q**2/(2*r)
    zero((A*W-2*psi).subs(M,hh)-2*(1-beta/r**2)*hh.diff(r)/r**2,"mass curve slope")
    u = sp.Symbol("u",positive=True)
    neutral = {Q:0,M:u*r**3/(2*beta)}
    xn,yn,zn = [sp.cancel(v.subs(neutral)) for v in (x,y,z)]
    for c,p in zip((xn,yn,zn),(1+9*u*u/2,1+3*u/2,1)):
        zero(beta*c-1+p*sp.exp(-u),"neutral log curvature")
    for inv,lim in zip(invariants(xn,yn,yn,zn),(12/beta,36/beta**2,24/beta**2,0)):
        zero(sp.limit(sp.factor(inv),u,sp.oo)-lim,"de Sitter core")
        zero(inv.subs(u,0),"asymptotic flatness")
    zero((pt.diff(r)-(2-3*beta*H/2)*rho.diff(r)).subs(Q,0),"log pressure slope")
    zero((pt.subs(neutral)*beta*sp.exp(u)/3)-(1+u+3*u*u/2-sp.exp(u)),"SEC crossover")
    zero(((rho-pt).subs(neutral)*beta*sp.exp(u)/6)-(sp.exp(u)-1-u-3*u*u/4),"DEC crossover")
    with mp.workdps(60):
        f_log = lambda t: 1-2*t*t*(1-mp.exp(-1/t**3))
        b,c = [mp.findroot(f_log,z) for z in ((".71",".85"),("1.6","2.1"))]
        k = -mp.diff(f_log,b)/2
        require(0 < b < c and k > 0 and mp.diff(f_log,c)>0 and
                max(abs(f_log(z)) for z in (b,c)) < mp.mpf("1e-55"),"log horizon roots")
        print("log beta=1/2 M=1   r-={} r+={} |kappa-|={}".format(*(mp.nstr(t,16) for t in (b,c,k))))
    print("PASS static Riemann, RN, log curvature and stress, Ori matching")


def check_saturation():
    H,r,w,b,c,sigma,P,q = sp.symbols("H r w b c sigma P q")
    # b=w_H, c=w_HH, P=psi. One radial derivative with fixed mass and charge.
    A = 3*H-q
    def dr(g):
        return g.diff(r)-(A*(g.diff(H)+w*g.diff(P)+b*g.diff(w)+c*g.diff(b))
                          +4*q*g.diff(q))/r
    f = 1-r*r*P
    f1 = dr(f)
    f2 = dr(f1)
    f3 = dr(f2)
    zero(f1-r*(A*w-2*P),"first jet")
    zero(dr(r/w)*w-(1+A*b/w),"twist jet")
    d2 = f2.subs(P,A*w/2)
    zero(d2-(4*q*w-A*(w+A*b)),"second jet")
    zero(d2.subs({q:0,b:-sigma*w/H})+3*H*w*(1-3*sigma),"triple exponent")
    ds = sp.diff(-H*b/w,H)+b*sp.diff(-H*b/w,w)+c*sp.diff(-H*b/w,b)
    zero((f3+27*H*H*w*ds/r).subs({q:0,b:-w/(3*H)}),"third jet")

    z,inner,outer,eps = sp.symbols("z inner outer eps",positive=True)
    collar = 1-sp.exp(-z*z/(1-z*z))
    t = z*z/(1-z*z)
    zero(z*collar.diff(z)-2*t*(1+t)*sp.exp(-t),"collar derivative")
    g = ((r-inner)*(r-outer)*collar.subs(z,(r-inner)/eps))
    for j in range(4):
        zero(g.diff(r,j).subs(r,inner)-(0 if j<3 else 6*(inner-outer)/eps**2),"triple root")
    zero(invariants(0,0,0,1/inner**2)[2]-4/inner**4,"triple K")
    zero(invariants(0,0,0,1/inner**2)[3]-4/(3*inner**4),"triple Weyl")
    print("PASS saturation jets through order 3, twist threshold, compact collar")


def check_spin():
    r,Q,M,A,B,W,U,V,x = sp.symbols("r Q M A B W U V x",positive=True)
    # V=Omega_dot, U=B_dot. Direct 3-metric shear and Maxwell contractions.
    l = 1-x*x
    g = sp.Matrix([[A*A+r*r*l*W*W,0,r*r*l*W],[0,r*r/l,0],[r*r*l*W,0,r*r*l]])
    ia = g.inv()
    h,k,d = sp.symbols("h k d")
    gd = g.diff(A)*A*h+g.diff(r)*r*k+g.diff(W)*V
    mixed = (ia*gd/2).applyfunc(sp.cancel)
    zero(mixed.trace()-h-2*k,"trace free twist")
    shear = sp.cancel(sp.trace(mixed*mixed)-sp.trace(mixed)**2/3)
    elec = sp.Matrix([d,0,U*l])
    mag = sp.Matrix([[0,0,0],[0,0,-2*x*B],[0,2*x*B,0]])
    lag = sp.cancel(shear+2*elec.dot(ia*elec)+sp.trace((ia*mag)**2))
    eps = sp.Symbol("eps")
    quad = sp.expand(lag.subs({i:eps*i for i in (B,W,U,V)})).coeff(eps,2)
    lag2 = sp.integrate(quad.subs(d,-A*Q/r**2)*A*r*r,(x,-1,1))/2
    zero(3*lag2-(r**4*V**2/A+8*Q*W*U+4*A*U**2-8*A*B**2/r**2),"dipole action")
    zero(3*lag2.diff(V)/2-r**4*V/A,"twist momentum")
    zero(3*lag2.diff(W)/2-4*Q*U,"twist source")
    zero(3*lag2.diff(U)/8-A*U-Q*W,"light momentum")
    zero(3*lag2.diff(B)/8+2*A*B/r**2,"light source")
    aa = 2*M/r-1-Q**2/r**2
    bkn,wkn = Q/r,-(2*M*r-Q**2)/r**4
    zero(-r**4*wkn.diff(r)-4*Q*bkn+6*M,"KN dipole twist match")
    zero((-aa*bkn.diff(r)+Q*wkn).diff(r)-2*bkn/r**2,"KN dipole light match")
    # Evaluate the order-spin-squared maximal graph equation at its RN root.
    D = 2*M*r-r*r-Q**2
    root = {M:(2*r*r+Q**2)/(3*r)}
    zero((r*sp.sqrt(D)).diff(r).subs(root),"maximal base")
    zero(((r*sp.sqrt(D)).diff(r,2)*sp.sqrt(D)+4*r-3*M).subs(root),"Jacobi operator")
    source = x*x*sp.sqrt(D)/(2*r)-r/(2*sp.sqrt(D))
    zero((source.diff(r)*sp.sqrt(D)+1+x*x*D/r**2).subs(root),"spin source")
    gamma,eta = sp.symbols("gamma eta")
    sol = -(1+eta/3)/gamma-eta*(3*x*x-1)/(3*(gamma+6*r))
    zero(r*(l*sol.diff(x)).diff(x)-gamma*sol-1-eta*x*x,"maximal graph solution")
    print("PASS charged running dipole from action, Kerr-Newman match, maximal graph to spin squared")


def check_fading():
    t,z = sp.symbols("t z")
    a,r = (sp.Function(v)(t) for v in ("a","r"))
    mu = sp.Function("mu")(t)
    H,V = a.diff(t)/a,r.diff(t)/r
    d = mu/(a*r)**2
    zero(d.diff(t)+2*(H+V)*d-mu.diff(t)/(a*r)**2,"homogeneous stream residual")
    A,b = sp.symbols("A b")
    zero(A*(-b/A**2)+b/A,"inverse scale in conformal time")
    eta = sp.Function("eta")(t)
    beam = sp.Function("F")(z+eta)
    # k_- = (1/a,-1/a^2) in t,z coordinates. Spherical volume factor a r^2.
    dens = a*beam
    zero((sp.diff(dens/a,t)-sp.diff(dens/a**2,z)).subs(eta.diff(t),1/a),
         "transport of incoming null dust")
    zero(-1/a**2-a*a/a**4+2/a**2,"null pair inner product")
    zero(beam/r**2*(-2/a**2)**2*a*a-4*beam/(a*r)**2,"affine fluence")
    print("PASS fading probe transport, affine fluence, homogeneous conservation obstruction")


def check_rotation():
    """Cartan calculation for arbitrary m(r), plus a coordinate tensor check."""
    from itertools import combinations, product
    import sympy as s

    def equal(left, right, label):
        if s.cancel(left - right) != 0:
            raise ArithmeticError("rotation: " + label)

    # Local independent jets m, b=m', c=m''. Canonical coordinates tau,r,y,psi.
    r, y, a, m, b, c, p, q, d = s.symbols("r y a m b c p q d", real=True)
    S = r**2 + y**2
    Delta = r**2 + a**2 - 2*r*m
    Y = a**2 - y**2
    jet = {p**2: Delta/S, q**2: Y/S, d: 2*(r-m-r*b)}
    # p^2=Delta/S, q^2=Y/S, d=Delta'. Keep square roots formal.
    pr = (d - 2*r*p**2)/(2*S*p)
    qy = -y*(1+q**2)/(S*q)
    coframe = s.Matrix([[p, 0, 0, y**2*p], [0, 1/p, 0, 0],
                        [0, 0, 1/q, 0], [q, 0, 0, -r**2*q]])
    frame = coframe.inv()
    indices = range(4)
    pairs = tuple(combinations(indices, 2))
    sign = (-1, 1, 1, 1)

    def partial(v, i):
        if i == 1:
            return (v.diff(r) + v.diff(p)*pr - v.diff(q)*r*q/S
                    + v.diff(d)*(2-4*b-2*r*c))
        if i == 2:
            return v.diff(y) - v.diff(p)*y*p/S + v.diff(q)*qy
        return s.S.Zero

    # [e_j,e_k] = C^i_jk e_i. Compute -d(coframe) on frame pairs.
    C = dict.fromkeys(product(indices, repeat=3), s.S.Zero)
    for i in indices:
        for j, k in pairs:
            value = s.cancel(sum(
                partial(coframe[i, v], u)*(frame[v, j]*frame[u, k]
                                           - frame[u, j]*frame[v, k])
                for u in (1, 2) for v in indices))
            C[i, j, k], C[i, k, j] = value, -value
    # G^i_jk is the coefficient of e_i in nabla_{e_k} e_j.
    G = {(i, j, k): s.cancel((C[i, k, j] - sign[i]*sign[k]*C[k, j, i]
                              + sign[i]*sign[j]*C[j, i, k])/2)
         for i, j, k in product(indices, repeat=3)}

    def along(v, i):
        return (p if i == 1 else q)*partial(v, i)  # tau and psi derivatives vanish

    # Closed conformal Killing-Yano form h, with associated vector partial_tau.
    hform = s.zeros(4)
    hform[0, 1], hform[1, 0] = r, -r
    hform[2, 3], hform[3, 2] = y, -y
    eta = s.diag(*sign)
    tau_lower = eta*coframe[:, 0]
    for i, j, k in product(indices, repeat=3):
        dh = along(hform[j, k], i) - sum(
            G[f, j, i]*hform[f, k]+G[f, k, i]*hform[j, f] for f in indices)
        equal(dh, eta[i, j]*tau_lower[k]-eta[i, k]*tau_lower[j], "principal two-form")
    Xh = -s.trace((eta*hform)**2)/2
    Zh = sum(s.LeviCivita(i, j, k, l)*hform[i, j]*hform[k, l]
             for i, j, k, l in product(indices, repeat=4))/4
    equal(Xh, y**2-r**2, "principal tensor radial difference")
    equal(Xh**2+Zh**2, S**2, "principal tensor ring scalar")

    def component(i, j, k, l):
        val = along(G[i, j, l], k) - along(G[i, j, k], l)
        val += sum(G[i, f, k]*G[f, j, l] - G[i, f, l]*G[f, j, k]
                   - C[f, k, l]*G[i, j, f] for f in indices)
        return s.cancel(sign[i]*s.cancel(val).subs(jet))

    A = (2*b*(r**2-y**2)*S - c*r*S**2 - 2*m*r*(r**2-3*y**2))/S**3
    B = r*(m*(r**2-3*y**2)-b*r*S)/S**3
    D = 2*m*r*(r**2-3*y**2)/S**3
    V = y*(m*(3*r**2-y**2)-b*r*S)/S**3

    def table(x, z, w, v):
        mat = s.diag(x, z, z, -z, -z, w)
        for i, j, t in ((0, 5, 2*v), (1, 4, v), (2, 3, -v)):
            mat[i, j] = mat[j, i] = t
        return mat

    tensor = table(A, B, D, V)
    for i, ij in enumerate(pairs):
        for j, kl in enumerate(pairs):
            equal(component(*ij, *kl), tensor[i, j], str(ij+kl))

    # A second construction in coordinates. Use the 2-jet at each test point.
    def coordinate_test(r0, y0, a0, m0, b0, c0):
        mu = m0 + b0*(r-r0) + c0*(r-r0)**2/2
        gp, gq = Delta.subs({m: mu, a: a0})/S, Y.subs(a, a0)/S
        g = (coframe.T*s.diag(*sign)*coframe).subs({p**2: gp, q**2: gq})
        at = {r: r0, y: y0}
        ginv = g.subs(at).inv()
        coords = (s.Symbol("tau"), r, y, s.Symbol("psi"))
        g1 = [g.diff(u).subs(at) for u in coords]
        g2 = [[g.diff(u, v).subs(at) for u in coords] for v in coords]
        gamma = {(i, j): s.Matrix([(g1[i][h, j] + g1[j][h, i] - g1[h][i, j])/2
                                   for h in indices]) for i, j in product(indices, repeat=2)}

        def lower(i, j, k, l):
            linear = (g2[j][k][i, l]+g2[i][l][j, k]-g2[i][k][j, l]-g2[j][l][i, k])/2
            return (linear + gamma[i, l].dot(ginv*gamma[j, k])
                    - gamma[i, k].dot(ginv*gamma[j, l]))

        cov = s.Matrix([[lower(*ij, *kl) for kl in pairs] for ij in pairs])
        E = coframe.subs({p: s.sqrt(gp), q: s.sqrt(gq)}).subs(at)
        wedge = s.Matrix([[E[i, k]*E[j, l]-E[i, l]*E[j, k] for k, l in pairs]
                          for i, j in pairs])
        model = tensor.subs({**at, m: m0, b: b0, c: c0})
        if cov != wedge.T*model*wedge:
            raise ArithmeticError("rotation: coordinate Riemann mismatch")

    R = s.Rational
    coordinate_test(3, R(1, 3), R(4, 5), 1, R(1, 5), -R(2, 7))
    coordinate_test(2, 0, 1, R(1, 2), R(3, 7), R(4, 5))
    coordinate_test(R(1, 4), -R(1, 2), R(3, 4), R(1, 8), -1, 2)

    # Contract the 6x6 table using both antisymmetries.
    x, z, w, v = s.symbols("x z w v")
    t = table(x, z, w, v)
    K = 4*sum(sign[i]*sign[j]*sign[k]*sign[l]*t[h, f]**2
              for h, (i, j) in enumerate(pairs) for f, (k, l) in enumerate(pairs))
    lam, nu, U = -x-2*z, w-2*z, (-x+2*z+w)/6
    # Contract the first and third indices and raise the first Ricci index.
    entries = {}
    for h, (i, j) in enumerate(pairs):
        for f, (k, l) in enumerate(pairs):
            entries[i, j, k, l] = entries[j, i, l, k] = t[h, f]
            entries[j, i, k, l] = entries[i, j, l, k] = -t[h, f]
    mixed = s.Matrix(4, 4, lambda i, j: sum(
        sign[i]*sign[k]*entries.get((k, i, k, j), 0) for k in indices))
    if mixed != s.diag(lam, lam, nu, nu):
        raise ArithmeticError("rotation: mixed Ricci mismatch")
    equal(K-4*(lam**2+nu**2)+R(4, 3)*(lam+nu)**2, 48*(U**2-v**2), "Weyl")
    lam, nu, U = [s.factor(expr.subs({x: A, z: B, w: D})) for expr in (lam, nu, U)]
    equal(lam, (2*b*y**2+c*r*S)/S**2, "first Ricci pair")
    equal(nu, 2*b*r**2/S**2, "second Ricci pair")
    equal(U, (6*m*r*(r**2-3*y**2)+2*b*(y**2-2*r**2)*S+c*r*S**2)/(6*S**3), "electric")
    Weyl = 48*(U**2-V**2)
    Kretsch = Weyl + 4*(lam**2+nu**2) - R(4, 3)*(lam+nu)**2
    f = 1-2*m/r
    fp, fpp = 2*m/r**2-2*b/r, -4*m/r**3+4*b/r**2-2*c/r
    equal(Kretsch.subs(y, 0), fpp**2 + 4*(fp/r)**2 + 4*((1-f)/r**2)**2, "equator K")
    equal(Weyl.subs(y, 0), 4*(6*m-4*r*b+r**2*c)**2/(3*r**6), "equator C2")

    M, Q, k, u = s.symbols("M Q k u")

    # Horizon generator norm and its radial derivative at a root, fixed Omega.
    omega = s.Symbol("omega")
    chi2 = (-Delta*(1-Y*omega/a)**2 + Y*(1-(r**2+a**2)*omega/a)**2)/S
    horizon = {m: (r**2+a**2)/(2*r), omega: a/(r**2+a**2)}
    equal(chi2.subs(horizon), 0, "null generator")
    dchi = chi2.diff(r) + b*chi2.diff(m)
    equal(dchi.subs(horizon), (-2*(r-m-r*b)*S/(r**2+a**2)**2).subs(horizon),
          "Killing horizon slope")

    def apply_profile(expr, mass):
        return s.factor(expr.subs({m: mass, b: mass.diff(r), c: mass.diff(r, 2)}))

    kn = M-Q**2/(2*r)
    knw, knk = [apply_profile(expr, kn) for expr in (Weyl, Kretsch)]
    equal(knw, 48*((M*r*(r**2-3*y**2)-Q**2*(r**2-y**2))**2
                   - y**2*(M*(3*r**2-y**2)-2*Q**2*r)**2)/S**6, "KN")
    equal(knk-knw, 8*Q**4/S**4, "KN trace-free Ricci")
    equal(knk.subs(y, 0), (48*(M*r-Q**2)**2+8*Q**4)/r**8, "KN equator")
    equal(knw.subs(y, a).subs(r, 0), 48*(Q**4/a**8-M**2/a**6), "KN pole")
    cw, ck = [apply_profile(expr, k*r**3) for expr in (Weyl, Kretsch)]
    equal(cw.subs(y, u*r), 192*k**2*u**4*(u**4-6*u**2+1)/(1+u**2)**6, "cubic Weyl")
    equal(ck.subs(y, u*r), 96*k**2*(6*u**8-2*u**6+11*u**4+4*u**2+1)/(1+u**2)**6,
          "cubic K")
    for inv in (cw, ck):
        equal(inv.subs(y, a).subs(r, 0), 0, "cubic pole")
    equal((nu-lam).subs({m: k*r**3, b: 3*k*r**2, c: 6*k*r, y: u*r}),
          -12*k*u**2/(1+u**2)**2, "cubic transverse NEC")

    # A local, alignment-independent obstruction for clock + one Maxwell field.
    E = s.Matrix(s.symbols("e1:4"))
    H = s.Matrix(s.symbols("h1:4"))
    energy = (E.dot(E)+H.dot(H))/2
    flux = E.cross(H)
    stress = energy*s.eye(3)-E*E.T-H*H.T
    em = s.Matrix([[-energy]]).row_join(flux.T).col_join((-flux).row_join(stress))
    equal(s.trace(em), 0, "Maxwell trace")
    for val in em*em - (energy**2-flux.dot(flux))*s.eye(4):
        equal(val, 0, "Maxwell square")
    tracefree = mixed - s.trace(mixed)*s.eye(4)/4
    for val in tracefree**2 - ((s.trace(mixed)/4-(-x-2*z))**2)*s.eye(4):
        equal(val, 0, "trace-free Ricci square")
    diff = tracefree - em
    equal(sum(diff[i, j]*diff[j, k]*diff[k, i] for i, j, k in product(indices, repeat=3)),
          0, "cube trace residual")
    L = s.Symbol("L")
    equal(s.trace((s.diag(3, -1, -1, -1)*L/4)**3), 3*L**3/8, "clock cube")
    print("GG | 36 symbolic Riemann entries, 3 coordinate tensors, KN, cubic ring, clock obstruction OK")


def check_angular():
    """Angular Kerr-Schild comparison in a null coframe, p=Delta(r,y)/(2S)."""
    import sympy as s
    from itertools import product

    def zero(expr):
        if s.cancel(expr) != 0:
            raise ArithmeticError("angular Kerr-Schild mismatch")

    r, y, p, pr, py, prr, pry, pyy, q = s.symbols("r y p pr py prr pry pyy q")
    S = r**2+y**2
    E = s.Matrix([[1, 0, 0, y**2], [-p, 1, 0, -p*y**2],
                  [0, 0, 1/q, 0], [q, 0, 0, -q*r**2]])
    eta = s.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    ids = range(4)
    triples = list(product(ids, repeat=3))
    frame = E.inv()

    def partial(v, i):
        if i == 1:
            return v.diff(r)+pr*v.diff(p)+prr*v.diff(pr)+pry*v.diff(py)-r*q/S*v.diff(q)
        if i == 2:
            return v.diff(y)+py*v.diff(p)+pry*v.diff(pr)+pyy*v.diff(py)-y*(1+q**2)/(S*q)*v.diff(q)
        return s.S.Zero

    def along(v, i):
        return frame[1, i]*partial(v, 1)+frame[2, i]*partial(v, 2)

    C = {(i, j, k): s.cancel(sum(partial(E[i, v], u)*(frame[v, j]*frame[u, k]
                                                  - frame[u, j]*frame[v, k])
                                 for u in (1, 2) for v in ids)) for i, j, k in triples}
    # Raising or lowering an index exchanges the first two frame members.
    du = [1, 0, 2, 3]
    G = {(i, j, k): s.cancel((C[i, k, j]-C[du[k], j, du[i]]+C[du[j], du[i], k])/2)
         for i, j, k in triples}

    def component(i, j, k, l):
        return along(G[i, j, l], k) - along(G[i, j, k], l) + sum(
            G[i, f, k]*G[f, j, l]-G[i, f, l]*G[f, j, k]-C[f, k, l]*G[i, j, f] for f in ids)

    Ric = s.Matrix(4, 4, lambda j, l: s.cancel(sum(component(i, j, i, l) for i in ids)))
    a, m, b, c, h, j, k = s.symbols("a m b c h j k")
    delta = r**2+a**2-2*r*m
    F = delta/(2*S)

    def dr(f):
        return f.diff(r)+b*f.diff(m)+c*f.diff(b)+k*f.diff(h)

    def dy(f):
        return f.diff(y)+h*f.diff(m)+k*f.diff(b)+j*f.diff(h)

    jet = {p: F, pr: dr(F), prr: dr(dr(F)), py: dy(F), pry: dy(dr(F)),
           pyy: dy(dy(F)), q**2: (a**2-y**2)/S}
    lam, nu, X, Y, Z = s.symbols("lam nu X Y Z")
    template = s.Matrix([[Z, lam, X, Y], [lam, 0, 0, 0], [X, 0, nu, 0], [Y, 0, 0, nu]])
    model = template.subs({lam: (2*b*y**2+c*r*S)/S**2, nu: 2*b*r**2/S**2,
                           X: q*((y**2-r**2)*h+k*r*S)/S**2, Y: 2*q*r*y*h/S**2,
                           Z: dy((a**2-y**2)*dy(delta))/(2*S**2)})
    for val in Ric.subs(jet) - model:
        zero(val)
    N = eta*template - (lam+nu)*s.eye(4)/2
    # Only components with more 0 than 1 indices can depend on angular jets
    # of m. Contractions swap 0 and 1 and thus cannot see these terms.
    from itertools import combinations
    pairs = list(combinations(ids,2))
    for (i,u),(v,l) in product(pairs,pairs):
        idx = (i,u,v,l)
        if idx.count(0) <= idx.count(1):
            entry = s.cancel(component(du[i],u,v,l)).subs(jet)
            zero(entry-entry.subs({h:0,j:0,k:0}))
            if idx.count(0) < idx.count(1):
                zero(entry)
    zero(s.trace(N**3))
    if N[:, 1] != (lam-nu)*s.eye(4)[:, 1]/2:
        raise ArithmeticError("angular null eigenvector")
    # Trace expansion in the clock rest frame with arbitrary Maxwell data.
    E, B = s.Matrix(s.symbols("e1:4")), s.Matrix(s.symbols("b1:4"))
    L = s.Symbol("L")
    rho, flux = (E.dot(E)+B.dot(B))/2, E.cross(B)
    stress = rho*s.eye(3)-E*E.T-B*B.T
    M = s.Matrix([[-rho]]).row_join(flux.T).col_join((-flux).row_join(stress))
    total = M + s.diag(3, -1, -1, -1)*L/4
    zero(s.trace(total**3)-3*L**2*(L-4*rho)/8)
    zero(rho**2-flux.dot(flux)-(E.dot(E)-B.dot(B))**2/4-E.dot(B)**2)
    print("angular KS | scalar contractions, Ricci tensor, null eigenvector, Maxwell-clock trace and flux OK")


def check_bridge():
    """A clock-limited Hamiltonian drift and two directions of the #104 defect."""
    from fractions import Fraction as F
    from math import prod
    import sympy as sym

    def test(ok, name):
        if not ok:
            raise ArithmeticError("resolution: " + name)

    x, y = sym.symbols("x y")
    test(sym.expand(2*(x*x+y*y)*(x-y)**2 - (x*x-y*y)**2 - (x-y)**4) == 0,
         "pair bound")
    a, m = sym.symbols("a m", positive=True)
    ham = sym.sqrt(m**2 + x**2/a**2)
    test(sym.simplify(sym.diff(ham, x, 2) - m**2/(a**2*ham**3)) == 0,
         "geodesic shear derivative")
    # Initial constrained slice with m=a0=1, |Q|=1, mu=phi=0, r=2.
    ec, r, s, floor2 = 24, F(2), F(1, 4), F(1, 4)
    test(6*s**2 - 2/r**2 + 2/r**4 == 0 and ec*floor2**2 + 2*floor2 == 2,
         "slice and charge floor")
    test(3*ec == 8*3**2 and (ec+2/floor2)/6 < F(5, 2)**2, "B < 6")
    tau, hz, hp = F(1, 24), F(1, 60), F(1)
    amax = 1/(1-6*tau)
    test(amax**2+1 == F(5, 3)**2 and tau/(amax*F(5, 3)) > hz,
         "massive geodesic reaches the integer drift")
    grid = tuple((i, j) for i in range(4) for j in range(2))
    block = {v: v[0]//2 for v in grid}
    w = {v: (1, 1, 3, 2)[v[0]] for v in grid}
    norm = sum(z*z for z in w.values())
    shift = {v: ((v[0]+v[1]) % 4, v[1]) for v in grid}
    back = {v: ((v[0]-v[1]) % 4, v[1]) for v in grid}
    test(norm == 30 and all(back[shift[v]] == v for v in grid), "permutation")
    wf = {shift[v]: w[v] for v in grid}

    def fisher(u, axis, h):
        # Periodic z and free ends in p. Integer u is the unnormalized amplitude.
        e = {v: (v[0], v[1]+1) if axis else ((v[0]+1) % 4, v[1]) for v in grid}
        g = {v: F(0) for v in grid}
        energy = F(0)
        for i, j in e.items():
            if j in u:
                d = u[j]-u[i]
                energy += d*d
                g[i] += d/h**2
                g[j] -= d/h**2
        info = 4*energy/(norm*h**2)
        test(info == -4*sum(F(u[i]**2, norm)*(g[i]/u[i]) for i in grid),
             "Bohm summation by parts")
        return info

    iz, ip = fisher(w, 0, hz), fisher(w, 1, hp)
    jz, jp = fisher(wf, 0, hz), fisher(wf, 1, hp)
    test((iz, ip, jz, jp) == (5760, 0, iz, F(4, 5)) and jp <= (hz/hp)**2*iz,
         "transported Fisher information")
    rho = {v: F(w[v]**2, norm) for v in grid}
    end = {shift[v]: rho[v] for v in grid}

    def average(law, labels):
        def mean(key):
            vals = [law[v] for v in grid if labels[v] == key]
            return sum(vals)/len(vals)
        return {v: mean(labels[v]) for v in grid}

    test([sum(law[i] for i in grid if block[i] == 0) for law in (rho, end)]
         == [F(4, 30), F(7, 30)], "block counts")

    # Every mass is in 1/360 units. Encode entropy or divergence d by exp(360*d).
    def code(a, b=None):
        test(all((360*t).denominator == 1 for t in a.values()), "log weights")
        return prod(((a[i] if b else F(1))/(b[i] if b else a[i]))**int(360*a[i])
                    for i in grid)

    def bounds(value):
        # Range reduction and a positive finite geometric remainder for log.
        test(value >= 1, "positive encoded gap")
        k = value.numerator.bit_length()-value.denominator.bit_length()
        if value < 2**k:
            k -= 1

        def expansion(q):
            z = (q-1)/(q+1)
            test(0 <= z <= F(1, 3), "log range")
            lo = 2*sum(z**j/j for j in range(1, 16, 2))
            return lo, lo + 2*z**17/(17*(1-z*z))

        a, b = expansion(F(2))
        c, d = expansion(value/2**k)
        return (k*a+c)/360, (k*b+d)/360

    def direction(law, move, info_z, info_p):
        coarse = average(law, block)
        refine = average(law, {i: (block[i], block[move[i]]) for i in grid})

        def defect(a):
            return tuple(sum(a[i]-coarse[i] for i in grid if block[move[i]] == k)
                         for k in (0, 1))

        test(defect(law) == defect(refine), "one-step refinement")
        error = sum(map(abs, defect(law)))
        u, mismatch = code(law, refine), code(refine, coarse)
        test(code(coarse) == code(law)*u*mismatch and code(refine) == code(law)*u
             and code(law, coarse) == u*mismatch, "entropy chain")
        chi = sum((law[i]-coarse[i])**2/coarse[i] for i in grid)
        budget = ((2*hz)**2*info_z + (2*hp)**2*info_p)/8
        test(F(0) < bounds(u)[0] and error**2/2 < bounds(mismatch)[0]
             and bounds(u*mismatch)[1] < chi <= budget, "two-sided estimate")
        return code(coarse), u, mismatch, error

    ca, ua, ma, da = direction(rho, shift, iz, ip)
    cb, ub, mb, db = direction(end, back, jz, jp)
    test(code(rho) == code(end) and ua == ub and cb/ca == mb/ma,
         "reversible mismatch identity")
    test((da, db) == (F(1, 6), F(7, 15)), "directional defects")
    test(cb/ca == F(4**4*26**26, 7**7*23**23)**12, "histogram entropy")
    lo, hi = bounds(cb/ca)
    # A two-step Markov forecast forgets the conditional location.
    def memoryless(law, move):
        flat = average(law, block)
        return {move[v]: flat[v] for v in grid}

    predicted = memoryless(memoryless(rho, shift), back)
    returned = {back[v]: end[v] for v in grid}
    first = lambda law: sum(law[v] for v in grid if block[v] == 0)
    test(returned == rho and first(predicted) == F(49,120)
         and first(returned)-first(predicted) == -F(11,40), "echo feedback")
    Id = sym.eye(len(grid))
    P = sym.Matrix([[sym.Rational(int(block[u] == block[v]),4) for u in grid] for v in grid])
    U = sym.Matrix([[int(shift[u] == v) for u in grid] for v in grid])
    Qf = Id-P
    test(P*U.T*Qf*U*P == P-P*U.T*P*U*P and
         P*U.T*P*U*Qf+P*U.T*Qf*U*Qf == sym.zeros(8), "projection cancellation")
    test(F(150, 1000) < lo <= hi < F(151, 1000), "apparent entropy interval")
    print("PASS reversible drift: m_back-m_forward in (0.150,0.151) nats, defects 1/6 7/15")

# Taylor coefficients in the local coordinate (t-t0)/step. Fixed-point
# integers keep guard bits during convolutions. No interval claim is made.
_ONE = 1 << 320


def evolve(state, rhs, step, count, order, monitor):
    scale = _ONE
    y = [int(mp.nint(a * scale)) for a in state]
    dt = int(mp.nint(step * scale))

    def product(a, b):
        return sum(a[i] * b[n-i] for i in range(n+1)) // scale

    def store_jet(name, an):
        series = work.setdefault(name, [])
        series.append(an)
        return series

    def quotient(name, numerator, denom):
        q = work.setdefault(name, [])
        q.append((numerator*scale - sum(q[i]*denom[n-i] for i in range(n))) // denom[0])
        return q[n]

    def values():
        return tuple(mp.mpf(a) / scale for a in y)

    monitor(0, values())
    for k in range(1, count+1):
        work = {}
        jets = [[a] for a in y]
        for n in range(order):
            terms = rhs(jets, n, product, store_jet, quotient)
            for z, deriv in zip(jets, terms, strict=True):
                z.append((dt*deriv) // ((n+1)*scale))
        y = [sum(z) for z in jets]
        monitor(k, values())
    return values()


def ori_test(div, order):
    # First side M=1, Q^2=9/10, m(v)=1-v^(-3)/3. Positive jump.
    q2 = mp.mpf(9)/10
    b = 1-mp.sqrt(1-q2)
    kap = (1-b)/b**2
    v0 = 12
    x0 = 1/(b+mp.mpf("0.02"))
    z0 = mp.mpf(1)/v0
    f0 = 1-2*(1-z0**3/3)*x0+q2*x0*x0
    jump0 = mp.mpf("0.0001")
    sample = {}
    worst = mp.mpf(0)

    def equations(y, n, mul, keep, divjet):
        x, z, lograt, boost, vel, affine = y
        x2 = keep("x2", mul(x,x))
        z2 = keep("z2", mul(z,z))
        z4 = keep("z4", mul(z2,z2))
        m = keep("m", (_ONE if n == 0 else 0)-mul(z,z2)//3)
        f = keep("f", (_ONE if n == 0 else 0)-2*mul(m,x)+9*x2[n]//10)
        g = keep("g", 9*mul(x,x2)//10-mul(m,x2))
        logdot = divjet("ld", -2*mul(x,z4), f)
        return -mul(x2,f)//2, -z2[n], logdot, g[n], -mul(g,vel), vel[n]

    def monitor(k, y):
        nonlocal worst
        x, z, lograt, boost, vel, affine = y
        v = v0+mp.mpf(k)/div
        f = 1-2*(1-z**3/3)*x+q2*x**2
        require(f < 0 and vel > 0 and abs(z*v-1)<mp.mpf("1e-32"), "trapped shell and clock")
        worst = max(worst, abs(lograt-mp.log(f/f0)-boost), abs(vel*mp.exp(boost)-1))
        if v in (48,120,240):
            sample[int(v)] = (jump0*mp.exp(lograt),1/x,affine,-2*x*z**4/f)

    evolve((x0,z0,0,0,1,0),equations,mp.mpf(1)/div,(240-v0)*div,order,monitor)
    corrected = mp.log(16*sample[240][0]/sample[120][0])/120
    require(abs(corrected-kap)<mp.mpf("0.001"), "tail-corrected rate")
    return (*sample[240],corrected,kap,worst)


def bounce_test(div, order, stream):
    # M=1, Q=9/10, Ec=30. Axial variables are per unit J.
    Q = mp.mpf(9)/10
    r0 = (3+mp.sqrt(9-8*Q**2))/4
    a0 = mp.sqrt(2/r0-1-Q**2/r0**2)
    mu = mp.mpf(stream)/100
    s0 = mp.sqrt((1/r0**2-Q**2/r0**4-mu/(a0*r0)**2)/3)
    floor = mp.sqrt((mp.sqrt(1+60*Q**2)-1)/30)
    # x=1/r, a, i=1/a, shear, expansion, E, phi, affine, B, a Bdot, Omega
    spin = (0,0,0) if stream else (Q/r0,a0**2*Q/r0**2,-(2*r0-Q**2)/r0**4)
    init = (1/r0,a0,1/a0,s0,0,0,0,0,*spin)
    peak = mp.mpf(0)
    signs = []
    nodes = []
    bracket = []

    def equations(y,n,mul,keep,divjet):
        x,a,i,s,k,e,p,lam,B,U,W = y
        x2 = keep("xx",mul(x,x))
        x4 = keep("x4",mul(x2,x2))
        h = keep("h",k[n]//3+2*s[n])
        j = keep("j",k[n]//3-s[n])
        rate = keep("rate",x2[n]+3*mul(s,s)+e[n])
        d = 0
        if stream:
            i2 = keep("ii",mul(i,i))
            d = stream*mul(i2,x2)//100
        sd = -mul(k,s)+(x2[n]-162*x4[n]//100+d)//3
        ed = -4*mul(k,rate)//3
        kd = mul(e,rate)//15-rate[n]
        bd = ud = wd = 0
        if not stream:
            az = keep("ax4",mul(a,x4))
            aq = keep("ax2",mul(a,x2))
            wd = 36*mul(az,B)//10-6*az[n]
            bd,ud = mul(U,i),-2*mul(aq,B)-9*wd//10
        return -mul(x,j),mul(a,h),-mul(i,h),sd,kd,ed,rate[n],a[n],bd,ud,wd

    def monitor(k,y):
        nonlocal peak
        x,a,i,s,K,E,phi,lam,B,U,W = y
        q,d = Q**2*x**4,mu*i**2*x**2
        rate = x**2+3*s**2+E
        peak = max(peak,abs(6*s*s-2*x*x+2*q+2*d-E),
                   abs(E-30*mp.sin(phi/mp.sqrt(45))**2),
                   abs(K+mp.sqrt(45)*mp.sin(2*phi/mp.sqrt(45))/2),abs(a*i-1))
        require(1/x>=floor and a>0, "charge floor and longitudinal scale")
        j = K/3-s
        if signs and signs[-1]<0<=j:
            bracket.append((k-1,k))
        signs.append(j)
        nodes.append((k,1/x,lam,(2*d-4*E*rate/90)*i*i))

    y = evolve(init,equations,mp.mpf(1)/div,4*div,order,monitor)
    require(bracket and min(z[3] for z in nodes)<-1, "finite time bounce and negative null Ricci")
    k0,k1 = bracket[0]
    require(nodes[k1][2]>nodes[k0][2]>0, "affine time")
    x,a,i,s,K,E,phi,lam,B,U,omega = y
    h,j = K/3+2*s,K/3-s
    q,d = Q**2*x**4,mu*i**2*x**2
    rate = x**2+3*s**2+E
    kd,sd = (E/15-1)*rate,-K*s+(x**2-2*q+d)/3
    X,Y,Z,W = kd/3+2*sd+h*h,kd/3-sd+j*j,h*j,x*x+j*j
    R,R2,K2 = invariants(X,Y,Z,W)[:3]
    C2 = 4*(X-Y-Z+W)**2/3
    require(abs(K2-2*R2+R**2/3-C2)<mp.mpf("1e-55"), "numerical Weyl trace")
    D,L = E**2/60,4*E*rate/90
    rho,pz,pt = q+d-D,-q+d+D-L,q+D-L
    peak = max(peak,abs(R2-rho**2-pz**2-2*pt**2),abs(R-3*L+4*D))
    return (1/x,lam,phi/mp.sqrt(45)/mp.pi,B,U,omega,peak,
            mp.mpf(k0)/div,mp.mpf(k1)/div,R,R2,K2,C2)


def check_numerics():
    with mp.workdps(85):
        def fmt(x):
            return mp.nstr(x,16)
        def close(x,y):
            return abs(x-y)<mp.mpf("1e-24")*(1+abs(y))
        a,b = ori_test(1,40),ori_test(2,48)
        require(all(close(x,y) for x,y in zip(a[:-1],b[:-1])) and
                max(a[-1],b[-1])<mp.mpf("1e-23"), "Ori convergence and first integrals")
        print("RN Ori v=240   jump={} R={} affine={}".format(*map(fmt,b[:3])))
        print("RN log slope={} corrected={} |kappa|={}".format(*map(fmt,b[3:6])))
        for stream in (0,1):
            c,d = bounce_test(32,42,stream),bounce_test(64,48,stream)
            require(all(close(x,y) for x,y in zip(c[:6]+c[9:],d[:6]+d[9:])) and
                    max(c[6],d[6])<mp.mpf("1e-23"), "clock convergence and constraints")
            require(c[7]<=d[7]<d[8]<=c[8], "bounce bracketing")
            print("clock mu={}/100 t=4   r={} affine={} phase={}".format(stream,*map(fmt,d[:3])))
            print("first sampled -/+ rdot bracket [{},{}]".format(*map(fmt,d[7:9])))
            print("t=4   R={} Ric2={} K={} C2={}".format(*map(fmt,d[9:])))
            if not stream:
                print("dipole/J   B={} a*Bdot={} Omega={}".format(*map(fmt,d[3:6])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expect", nargs="?", const="REPORT.md",
                        help="check output bytes against R4.txt or the report's marked text block")
    args = parser.parse_args()
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        check_clock()
        check_static()
        check_saturation()
        check_spin()
        check_fading()
        check_rotation()
        check_angular()
        check_bridge()
        check_numerics()
        print("PASS all symbolic, rational and numerical checks")
    result = output.getvalue()
    if args.expect:
        raw = Path(args.expect).read_bytes()
        if args.expect.endswith(".md"):
            start = b"<!-- R4 -->\n```text\n"
            require(raw.count(start) == 1, "unique report receipt")
            raw, sep, _ = raw.split(start)[1].partition(b"```\n<!-- /R4 -->")
            require(bool(sep), "end of report receipt")
        require(result.encode("utf-8") == raw, "output differs from expected receipt")
    print(result, end="")


if __name__ == "__main__":
    main()
