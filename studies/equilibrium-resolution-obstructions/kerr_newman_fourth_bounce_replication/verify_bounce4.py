#!/usr/bin/env python3
"""Offline rational proofs and validation of recorded (sampled) experiments."""
import ast
import hashlib
import itertools
import json
import re
import sys
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PR = "PREREGISTRATION.json"
LOCK = "86d9d6994d2a25ca837a8b605f2e649a1672286004434203e44fff72ce193b50"
SRC = "b98f22e0b10f76672bcc8c80c89c436f1209f4f9d75f2289299b11ea7c74098b"
HEADS = ["5cc964c906658bd801d3234088987227ef74d7a8",
         "2e9959eabe8b045c8536794f34d79c5832788fb4",
         "c0f35dab73a16d5ab192cf0e0631540afb578397",
         "277882825fcd1e134c853247ef7ad8d30717d4ad"]
FLAGS = [["-I","-B"],["-I","-O","-B"],["-I","-B","-W","error"]]

class Rejected(ValueError):
    pass

def need(ok, key):
    if not ok:
        raise Rejected(key)

def digest(b):
    return hashlib.sha256(b).hexdigest()

def unique(pairs):
    obj = dict(pairs)
    need(len(obj)==len(pairs),"duplicate")
    return obj

def forbid(_):
    raise Rejected("decimal literal")

def parse(b):
    return json.loads(b,object_pairs_hook=unique,parse_float=forbid,parse_constant=forbid)

def load(name):
    return parse((ROOT/name).read_bytes())

def record(x):
    if isinstance(x,dict):
        return {k:record(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):
        return [record(v) for v in x]
    if isinstance(x,Q):
        return str(x)
    need(type(x) in (int,str),"exact value")
    return x

def compare(a,b,key):
    need(type(a) is type(b),key)
    if isinstance(a,dict):
        need(a.keys()==b.keys(),key)
        for k,v in b.items():
            compare(a[k],v,key+"/"+k)
    elif isinstance(a,list):
        need(len(a)==len(b),key)
        for k,v in enumerate(b):
            compare(a[k],v,key+"/"+str(k))
    else:
        need(a==b,key)

# Row-major two by two matrices with exact entries.
I=(Q(1),Q(0),Q(0),Q(1))
O=(Q(0),)*4
def plus(*v):
    return tuple(map(sum,zip(*v,strict=True)))

def scale(k,m):
    return tuple(k*x for x in m)

def mul(*factors):
    a,b,c,d=I
    for e,f,g,h in factors:
        a,b,c,d=a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
    return a,b,c,d

def tr(x):
    return x[0]+x[3]

def det(x):
    return x[0]*x[3]-x[1]*x[2]

def inv(x):
    a,b,c,d=x
    return scale(Q(1,det(x)),(d,-b,-c,a))

def comm(x,y):
    return plus(mul(x,y),scale(-1,mul(y,x)))

def sym(a,b,c):
    return tuple(map(Q,(a,b,b,c)))

def series(x,y):
    # log det of x+t*y, constant omitted. Independent determinant oracle.
    d=det(x)
    u=(det(plus(x,y))-d-det(y))/d
    return u,2*det(y)/d-u*u

def jets(g,b,h,e):
    # Xg=b. Wg=g+b. Both g and b vary affinely.
    x=mul(b,inv(g))
    v=mul(plus(e,scale(-1,mul(x,h))),inv(g))
    a=scale(-2,mul(v,h,inv(g)))
    out=dict(X=x,V=v,acceleration=a)
    for title,r,dr in [('X',b,e),('W',plus(g,b),plus(h,e))]:
        W=mul(r,inv(g))
        H=inv(W)
        u=mul(H,v)
        fx=tr(u),tr(mul(H,a))-tr(mul(u,u))
        fg=tuple(s-t for s,t in zip(series(r,dr),series(g,h)))
        need(fx==fg,"metric Hessian")
        out[title+"_log"]=fx
    H=inv(plus(I,x))
    gap=plus(scale(-1,H),I)
    need(mul(H,plus(I,x))==I,"stationary")
    need(plus(I,scale(-1,H),scale(-1,mul(H, x)))==O,"repaired")
    out.update(H=H,extra=tr(x),printed_gradient=gap,
               extra_jet=(tr(v),tr(a)),commutator=comm(x,v))
    return out

def prodjet(a,b):
    # factorial-normalised Taylor coefficients through second order
    return tuple(plus(*(mul(a[i],b[k-i]) for i in range(k+1))) for k in range(3))

def jordan(t):
    # N^2=0. Sixth powers vanish modulo e^3 by adjacent N's.
    n=scale(t,(1,1,-1,-1))
    v=(Q(2),Q(-1),Q(1),Q(3))
    need(mul(n,n)==O and comm(n,v)!=O,"Jordan assumptions")
    def analytic(x,log):
        y=(I,O,O)
        z=(O,O,O) if log else y
        coef=Q(1)
        for j in range(1,6):
            y=prodjet(y,x)
            coef=Q((-1)**(j+1),j) if log else coef/j
            z=tuple(plus(u,scale(coef,w)) for u,w in zip(z,y))
        need(prodjet(y,x)==(O,O,O),"termination")
        return z
    l=analytic((n,v,O),True)
    g=sym(1,0,-1)
    for z in (n,v):
        need(mul(z,g)[1]==mul(z,g)[2],"dual adjoint")
    need(l[0]==n and l[1]==plus(v,scale(Q(-1,2),plus(mul(n,v),mul(v,n))),scale(Q(1,3),mul(n,v,n))),"log derivative")
    w=plus(I,n)
    need(analytic(l,False)==(w,v,O),"exp log")
    bad=mul(inv(w),v)
    need(l[1]!=bad and (tr(l[1]),2*tr(l[2]))==series(w,v),"noncommuting")
    need(tr(n)==0 and det(w)==1 and inv(w)!=I,"nilpotent invisibility")
    return dict(N=n,logarithm=l[0],direction=v,first=l[1],second=scale(2,l[2]),
                wrong=bad,printed_slope=tr(mul(n,v)))

def operator_tests():
    g=sym(4,0,1)
    m=sym(8,2,5)
    r=sym(3,1,2)
    b=plus(m,scale(-1,r))
    need(all(comm(u,v)!=O for u,v in itertools.combinations((g,m,r),2)),"noncommuting data")
    x=mul(b,inv(g))
    a=(2,0,0,1)
    c=mul(inv(a),b,inv(a))
    need(x==mul(a,c,inv(a)) and tr(c)==tr(x) and det(c)==det(x),"congruence")
    need(b[0]>0 and det(b)>0,"positive")
    def scalar(t):
        H=1/(1+t)
        need(1/H==1+t,"scalar stationarity")
        on_shell=1-H-H*t
        printed=1-H-(H-1)*t
        need(on_shell==0 and printed-on_shell==t,"linear mismatch")
        return H,printed,-H,1-H
    scalar1,scalar0=scalar(Q(1)),scalar(Q(0))
    out=dict(metric=g,matter=m,ricci=r,whitened=c,scalar=(scalar1[0],scalar1[1],*scalar0[2:]))
    for j in range(1,5):
        h=sym(j,-1,1-j)
        e=sym(2-j,j,2)
        row=jets(g,b,h,e)
        need(row["commutator"]!=O,"noncommuting path")
        # A shear of the basis, followed by simultaneous congruence.
        f=lambda u:mul((1,j,0,1),u,(1,0,j,1))
        alt=jets(f(g),f(b),f(h),f(e))
        for k in ["extra_jet","W_log","X_log","extra"]:
            need(row[k]==alt[k],"basis change")
        row.update(h=h,e=e)
        out["path"+str(j)]=row
    out["jordan"]=[jordan(Q(t)) for t in [1,-2,11]]
    # Check a polynomial by direct noncommutative convolution and derivative.
    v=sym(2,1,-1)
    z=(I,O,O)
    rows=[]
    for k in range(1,8):
        z=prodjet(z,(x,v,O))
        first=k*tr(mul(*([x]*(k-1)),v))
        second=k*sum(tr(mul(*([x]*i+[v]+[x]*(k-i-2)+[v]))) for i in range(k-1))
        need((first,second)==(tr(z[1]),2*tr(z[2])),"power trace")
        rows.append((k,first,second))
    out["polynomial"]=rows
    # Singular approach vs indefinite Hessian of -tr log.
    out["boundary"]=[]
    for k in [2,7,97]:
        d=sym(Q(1,k),0,1)
        z=sym(1,0,0)
        need(series(d,z)==(k,-k*k),"boundary")
        out["boundary"].append((det(d),*series(d,z)))
    tangent=(0,1,-1,0)
    need(series(I,tangent)==(0,2) and series(I,I)==(2,-2),"saddle")
    out["indefinite"]=(det(sym(-1,0,-2)),series(I,tangent),series(I,I))
    # Repeated eigenvalue and the distinct-positive off-diagonal Hessian.
    e=sym(0,1,0)
    for j in (1,2):
        need(series(sym(1,0,j),e)==(0,Q(-2,j)),"off diagonal")
    out["log2_bounds"]=(Q(1,2),Q(1))
    return out

def geometry():
    # Exact rational Kasner points by intersecting a line through (0,0,1).
    rows=[]
    for u in map(Q,[-4,-2,0,1,2,4]):
        v=1+u+u*u
        p=((1+u)/v,u*(1+u)/v,-u/v)
        reflect=lambda x:tuple(Q(2,3)-y for y in x)
        y=reflect(p)
        need(sum(p)==sum(y)==sum(x*x for x in p)==sum(x*x for x in y)==1 and reflect(y)==p,"Kasner")
        rows.append((p,y))
    # sqrt(5) bounds imply exact bounds on cosine and the two cube roots.
    r=Q(223606797749,10**11)
    s=r+Q(1,10**11)
    need(r*r<5<s*s,"sqrt5")
    a,b=Q("0.95105651629"),Q("0.95105651630")
    need(a*a<(5+r)/8<(5+s)/8<b*b,"cos18")
    low,high=Q("0.6403"),Q("0.6406")
    need(low**3*(1+b)**2<1<high**3*(1+a)**2,"L")
    c,d=(r-1)/4,(s-1)/4
    lo,hi=Q("1.23734"),Q("1.23736")
    need(lo**3<(1+c)/(1-c)<(1+d)/(1-d)<hi**3,"T3")
    # Twist forcing powers, logarithmic term when primitive exponent is zero.
    density,drive,clock,background=Q(-2),Q(1,3),Q(-2),Q(2)
    p=density+drive+clock
    need(p==Q(-11,3) and 2*(p+1-density)-background==Q(-10,3),"twist")
    # Axis, scalar-floor and momentum controls
    axis=[]
    for t in [Q(-1),Q(0),Q(1,3),Q(1,2),Q(1),Q(5,2)]:
        shear=6*t*t
        delta=shear-1
        need(2*t*t+(-2*t)**2==1+delta,"isotropy")
        axis.append((t,-2*t,shear,delta))
    # Constraint data on a periodic tube. At phase where cosine is 1.
    tube=[]
    for k in (2,3,8,64,512):
        amp=Q(1,k**3)
        slope=k*k*amp
        bend=k**4*amp
        for j in (Q(0),Q(3,5),Q(1)):
            l2=slope*slope*(1-j*j)
            rho=1-l2
            R=(-2*l2,bend*j,-bend*j)
            need(sum(R)+8==6+2*rho and rho>=0,"exact Hamiltonian")
            norm=sum(x*x for x in R)
            need(3*norm>=sum(R)**2,"Frobenius")
            if j==1:
                need(norm==2*k*k and sum(R)==0,"unbounded trace-free")
            tube.append((k,j,rho,sum(R),norm))
    # Pure Kerr value and a simple model root in a^2.
    spin=Q(3,5)
    horizon=Q(1,5)
    need(horizon*horizon-2*horizon+spin*spin==0 and (1-horizon)/(2*horizon)==2,"Kerr")
    return dict(kasner=rows,axis=axis,tube=tube,kerr=(spin,horizon,Q(2)),
                L=(low,high),transverse=(lo,hi),axial=(1/hi**2,1/lo**2),
                exponents=(p,p+1-density,2*(p+1-density)-background))

def resolution():
    # Two potential differences. q=1-c^2, J=-Delta potential/4 on [-1,1].
    J=Q(3,7)
    def fields(x):
        q=1-x*x
        return -J*x*(3-x*x)+q*q*(x+x**3), Q(4,5)*x+q*x
    grids=[]
    for n in (3,5,9,16):
        u=[fields(2*Q(i,n)-1) for i in range(n+1)]
        dj=[v[0]-t[0] for t,v in zip(u,u[1:])]
        dq=[v[1]-t[1] for t,v in zip(u,u[1:])]
        need(sum(dj)==-4*J and sum(dq)==Q(8,5),"flux")
        u[1]=(u[1][0]+1,u[1][1]-1)
        need(u[-1]==fields(1) and u[1]!=fields(2*Q(1,n)-1),"local null")
        grids.append((n,dj,dq))
    # E = 2 K^2/3 /(1-E/Ec); cone: integral Gaussian curvature/2pi.
    cone=[]
    for k in (4,10,100):
        eps=Q(1,k**3)
        radius=Q(1,k**2)
        average=eps/radius**2
        need(average==k,"cap")
        cone.append((eps,radius,average))
    # Divergences represented by products raised to a common denominator.
    # Prior odds 1:1. Joint W and V are measured in eighths.
    W=[[2,2],[0,4]]
    V=[[1,3],[2,2]]
    def marginal(m):
        return [sum(row) for row in m]
    def kl(p,q):
        z=Q(1)
        for a,b in zip(p,q):
            if a:
                z*=Q(a,b)**a
        return z
    def conditional(w,v):
        t=Q(1)
        for x,y in zip(w,v):
            for a,b in zip(x,y):
                if a:
                    t*=Q(a*sum(y),b*sum(x))**a
        return t
    wt,vt=list(zip(*W)),list(zip(*V))
    d0=kl(marginal(W),marginal(V))
    m=conditional(W,V)
    b=conditional(wt,vt)
    d1=kl(marginal(wt),marginal(vt))
    need(d0*m==b*d1==kl(sum(W,[]),sum(V,[])) and b>1,"KL")
    # 4-cycle paths 001,011,110,100. Predicted uniform on 8.
    paths=[0,1,0,1,1,0,1,0]
    need(sum(paths)==4 and kl([2*x for x in paths],[1]*8)==2**8,"memory")
    # Quartic certificate integrated coefficient by coefficient.
    # 4 d^2 int(1-t)(h+2dt)^2 = 2d^2(h+2d/3)^2 + 4d^4/9.
    coeff=[Q(4*m,(j+1)*(j+2)) for j,m in enumerate((1,4,4))]
    need(coeff==[2,Q(8,3),Q(4,3)] and coeff[2]-Q(8,9)==Q(4,9),"quartic")
    return dict(remap=grids,cap=cone,KL8=(d0,m,b,d1),memory=paths,moments=coeff)

def witnesses():
    return record(dict(operator=operator_tests(),clock=geometry(),resolution=resolution()))

def mixed():
    g,b,h,e,k,r=(sym(*x) for x in [(4,0,1),(5,1,3),(1,-1,0),(1,1,2),(1,1,1),(1,-1,0)])
    def second(a,v,w):
        return -tr(mul(inv(a),v,inv(a),w))
    z=second(plus(g,b),plus(h,e),plus(k,r))-second(g,h,k)
    def y(v,u):
        return jets(g,b,v,u)["W_log"][1]
    need(2*z==y(plus(h,k),plus(e,r))-y(h,e)-y(k,r),"polarization")
    return z

def log_interval(q):
    """Positive rational x, reduce to [1,2], bound log by 2 atanh."""
    need(q>0,"log domain")
    s=0
    while q<1:
        s-=1
        q*=2
    while q>=2:
        s+=1
        q/=2
    def center(t):
        z=(t-1)/(t+1)
        return 2*sum(z**(2*j+1)/(2*j+1) for j in range(20))
    mid=center(q)+s*center(Q(2))
    rad=(1+abs(s))*Q(9,4*41*3**41)
    return mid-rad,mid+rad

def minima():
    target=[(".5",".3",".06915",".1103",".7245"),(".5",".6",".02924",".6456",".7210"),
            ("0",".3","-.00414","34.0708","10.1059"),("0",".6","-.04421","22.4629","9.0846"),
            ("0",".9","-.26726","19.8534","7.2876"),("0",".6","-.04421","22.4629","21.190"),
            (".9",".1",".02654","-.20559",".324"),(".5",".5",".05694",".24543","1.319"),
            (".2",".9","-.27747","16.00917","9.822"),("0",".6","-.04421","22.4629","21.294")]
    out=[]
    for j,(row,ref) in enumerate(zip(load("first_minimum.json"),target,strict=True)):
        q,a,s0,c0,k0=map(Q,ref)
        charge,spin,c,c2,h,S,E,ser=[Q(row[x]) for x in ["Q","a","c1","c2","h","S","Ec","series"]]
        need((charge,spin)==(q,a) and c>0,"parameters")
        multiplier=10**(4 if j<5 else 8)
        need((abs(E/c-multiplier)<Q("1e-13") if j<6 else E==10**9),"wall")
        d=h/(12*c*S)
        need(d>0 and abs(d*d+a*a+q*q-1)<Q("1e-22"),"S slope")
        need(abs(S/s0-1)<Q(".002"),"reported slope")
        l,u=log_interval(3*c)
        L,U=log_interval(E/c)
        need(0<u-l<Q("1e-16") and 0<U-L<Q("1e-16"),"log enclosure")
        for C,I0 in zip(map(Q,row["C"]),map(Q,row["I0"]),strict=True):
            v=-Q(1,8)+c2/(6*c*c)+2*S*(1+l)+I0/(3*d*c)
            need(abs(C-v)<Q("1e-10") and abs(C-c0)<max(1,abs(c0))*Q(".0002"),"C constant")
            need(abs(ser-C-S*L)<Q("1e-8"),"log fit")
        fit=[]
        for grid in row["grids"]:
            k,time,area,res=map(Q,grid)
            # Squared inversion of the definition, including the rounding in area.
            need(time>0 and area>0 and 0<=res<Q("1e-4"),"minimum")
            e2=c/E
            need(abs((3*area/2-k*e2)**2/e2-1)<Q("1e-12"),"kappa measurement")
            need(abs(k-k0)<(Q(".001") if j<6 else Q(".004")),"kappa replication")
            fit.append(k)
        need(len(fit)==2 and abs(fit[0]-fit[1])<Q(".001"),"grid minimum")
        out.append([*fit,ser,ser-fit[1]])
    return out

def added_proofs():
    # Degree <= 6 after clearing denominators. Seven nodes suffice.
    polynomial=[]
    for z in (Q(i,7) for i in range(7)):
        n=z*(3+z*z)
        den=(1+z*z)*(3-z*z)
        num=(3+3*z*z)*den-n*(4*z-4*z**3)-(1+z*z)*(3-z*z)**2
        need(num==16*z**4,"extremal derivative")
        polynomial.append(num)
    # Negative-real approach, still principal and self-adjoint in signature (1,1).
    g=sym(1,0,-1)
    J=(0,1,-1,0)
    rows=[]
    for t in map(Q,[1,3,21,256]):
        Y=plus(scale(-t,I),J)
        need(mul(J,J)==scale(-1,I) and mul(Y,g)[1]==mul(Y,g)[2],"rotation")
        need(det(Y)==t*t+1 and tr(Y)-2==-2*(t+1),"unbounded")
        rows.append((Y,tr(Y)-2,det(Y)))
    # A transfer preserving global charge and spin can fail on local caps.
    edges=[Q(0),Q(1,4),Q(1,2),Q(1)]
    c=Q(4,5)
    spin=Q(3,7)
    def primitive(x):
        return (-spin*(3*x-x**3)+(1-x*x)**2*(x+x**3),c*x+(1-x*x)*x)
    cap=[]
    for column,goal in enumerate((-2*spin,c)):
        v=[primitive(x)[column] for x in edges]
        def delta(f):
            return [y-x for x,y in itertools.pairwise(f)]
        before=delta(v)
        v[1]+=1
        after=delta(v)
        need(sum(before)==sum(after)==goal and [x-y for x,y in zip(after,before)]==[1,-1,0],"local flux")
        cap.append((before,after))
    # L has 2% relative error at the worst extremal scale deviation.
    e=Q(1,101)
    need((1+e)/(1-e)-1==Q(1,50),"ratio gate")
    # Rational clock states satisfy the exact relative error relation.
    wall=[]
    for k in (2,3,9,31):
        s=Q(2*k,1+k*k)
        z=Q(k*k-1,k*k+1)
        E=30*s*s
        K2=45*s*s*z*z
        need(s*s+z*z==1 and 1-Q(2,3)*K2/E==E/30,"wall loss")
        wall.append((E,K2,E/30))
    return record(dict(extremal=polynomial,negative=rows,caps=cap,wall=wall,epsilon=e))


def exact():
    obj=witnesses()
    obj["additional"]=added_proofs()
    obj["operator"]["mixed"]=str(mixed())
    s=load("symbolic.json")
    row=obj["operator"]["path1"]
    need(s["mixed"]==str(mixed()) and s["gap"]==row["extra_jet"] and
         s["X"]==row["X_log"] and s["W"]==row["W_log"],"CAS comparison")
    for k,target in (("L","L"),("mid","axial")):
        lo,hi=map(Q,obj["clock"][target])
        need(lo<Q(s[k])<hi,"root bracket")
    need(all(Q(x)<0 for x in s["c1"]) and Q(".99621677")<Q(s["root"])<Q(".99621678"),"angular")
    need([round(Q(x)) for x in s["nu"]]==[-16,-29,-117,-218,-221,-270,-375],"scales")
    return obj

def gap(x,y):
    return abs(x-y)/max(abs(x),abs(y)) if x or y else Q(0)

def apart(x,y):
    return max(gap(a,b) for a,b in zip(x,y,strict=True))

def verdict(t):
    t1,u,v,q=t[0],t[1:4],t[4:7],t[7]
    k=Q(".40825")
    tests=(Q(".99")<=t1<=Q("1.01"),
           all(abs(a-b)<=Q(".01") for a,b in zip(u,(k,k,-2*k),strict=True)),
           all(abs(a/b-1)<=Q(".01") for a,b in zip(v,map(Q,("1.23735","1.23735",".65315")),strict=True)),
           q<Q(".01"),max(t[8:11])<Q("1.01"),t[11]>t[12],t[13]>=Q(".95"))
    return "".join("P" if x else "F" for x in tests)

def tracefile(stem):
    # Claimed decimal measurements are treated as exact records only.
    data={"slice":{},"later":{}}
    for s in (ROOT/"runs"/(stem+".txt")).read_text().splitlines():
        tag,*words=s.split()
        if tag in ("slice","later"):
            d,*v=map(Q,words)
            need(len(v)==13 and d not in data[tag],"sample")
            need(all(x>=0 for x in v[:9]) and v[5]>0 and v[4]<=1,"range")
            data[tag][d]=v
        else:
            if tag=="rates":
                need(words.pop(3)=="growth","growth")
            need(tag in ("fit","tests","axis","ratio","rates") and tag not in data,"tag")
            data[tag]=list(map(Q,words))
    for tab in ("slice","later"):
        rows=data[tab]
        need(list(rows)==sorted(rows),"phase order")
        need(all(a[0]<b[0] for a,b in itertools.pairwise(rows.values())),"step order")
    return data

def measures(data,ec):
    r=data["slice"]
    mid=r[Q("0.5")]
    t1,t4,s2,ric,light,amin,base,H,M,own=data["tests"]
    rates=data["rates"]
    fit,error=data["fit"]
    need(len(rates)==6 and all(x>0 for x in rates[3:]) and abs(sum(rates[:3]))<Q("1e-10"),"lengths")
    need(0<=fit<=1 and error>=0 and (error<=Q(".02"))==(fit==1),"coverage")
    need(t4==mid[4] and gap(base,r[Q("-.1")][5]*Q("12.56637061435917"))<Q("1e-11"),"T4/T6")
    need(r[Q(".9")] and r[0],"complete")
    tol=1+Q("1e-11")
    for d,a in r.items():
        if d>=0:
            need(all(x<=y*ec*tol for x,y in zip(a[1:4],(s2,ric,light))) and
                 amin<=a[5]*Q("12.56637061436")*tol,"T5 extrema")
        if Q(".4")<=d<=Q(".6"):
            need(a[1]<=t1*ec*tol and a[6]<=H*tol and a[7]<=M*tol and a[8]<=own*tol,"window")
    t=[t1,*rates,t4,s2,ric,light,amin,base,fit]
    ratio=mid[2]/r[Q(".1")][2]
    need(gap(ratio,data["ratio"][0])<Q("1e-11"),"L")
    f=[]
    if "axis" in data:
        a=data["later"][Q(".5")]
        need(Q(".9") in data["later"],"fourth end")
        f=[a[1]/ec,*data["axis"],a[5]/mid[5],a[4],a[2]/ec,a[3]/ec]
    return dict(T=t,F=f,decision=verdict(t),L=ratio,mid=r[Q(".6")][2]/r[Q(".4")][2],
                constraints=[H,M,own],peakQJ=mid[9:11],T7max=error)

def flat(t):
    return [t["T1"],*t["T2"],*t["T3"],t["T4"],*t["T5"],*t["T6"],t["T7"][1]]

CASES={"A":("0.9","0.1","30"),"A1":("0.9","0.1","1"),"C1":("0.2","0.9","1"),
       "D1":("0","0.9","1"),"C03":("0.2","0.9","0.3"),"D03":("0","0.9","0.3"),
       "C031":("0.2","0.9","0.31"),"D031":("0","0.9","0.31")}
PATTERNS={"A":"PPPPPPP","A1":"PPPPPPP","C1":"PPPFPPF","D1":"PPPFPPF",
          "C03":"FFFFFPF","D03":"FFFFFPF"}
def pair(key):
    return (640,800) if key=="A" else (640,768) if key in ("C1","D1") else (448,608)

def analyse():
    refs=load("anchors.json")
    answer={}
    for key,case in CASES.items():
        q,j,ec=map(Q,case)
        files=[tracefile(key+"_"+str(g)) for g in pair(key)]
        rows=[measures(x,ec) for x in files]
        a,b=rows
        comparison=apart(a["T"],b["T"])
        need(comparison<Q(".05") and a["decision"]==b["decision"] and
             max(a["constraints"][:2]+b["constraints"][:2])<Q(".05"),key+" count")
        obj=dict(grids=list(pair(key)),gap=comparison,coarse=a,fine=b)
        if a["F"]:
            obj["Fgap"]=apart(a["F"],b["F"])
            need(obj["Fgap"]<=Q(".05"),"F grid")
        if key in PATTERNS:
            anchor=refs["third"][key]
            t=[list(map(Q,flat(g["T"]))) for g in anchor]
            need(apart(*t)<Q(".05") and all(verdict(x)==PATTERNS[key] for x in t)
                 and b["decision"]==PATTERNS[key],key+" pattern")
            obj["vs106"]=apart(b["T"],t[-1])
            need(obj["vs106"]<Q(".05"),"replication")
            if a["F"]:
                for d in files:
                    m=d["later"][Q(".5")]
                    need(max(abs(m[9]-q),abs(m[10]-j))<Q(".00014") and max(m[6:9])<Q(".05"),"F diagnostics")
                f=anchor[-1]["F"]
                target=list(map(Q,[f["F1"],*f["F2"],f["F3"],f["F4"],f["F5"],f["F6"]]))
                obj["Fvs106"]=max(abs(x/y-1) if y else abs(x) for x,y in zip(b["F"],target,strict=True))
                need(obj["Fvs106"]<=Q(".01") and (q or b["F"][-1]==0),"F targets")
        if key=="A":
            need(all(x["constraints"][2]>Q(".05") and abs(x["L"]/Q(".6404")-1)<Q(".02")
                     for x in rows),"denominator")
            cross=[]
            for d in files:
                z=d["slice"][0]
                vals=z[1:6]+z[11:13]
                need(apart(vals,list(map(Q,["2.694e-7","1.03e-5","4.40e-6",".661","3.446e18","2.1563","2.1438"])))<Q(".005"),"K0")
                cross.append(vals)
            obj["cross"]=cross
        if key in ("A","C031","D031"):
            # New prospective gates. Higher accuracy limits on the ratio inputs.
            for f in files:
                for tab in ["slice","later"]:
                    for d,r in f[tab].items():
                        need(max(r[6:8])<Q(".05"),"sampled H/M")
                        if d==Q(".5"):
                            need(max(abs(r[9]-q),abs(r[10]-j))<Q(".005"),"Q/J")
            if key=="A":
                for z in (Q(".4"),Q(".6")):
                    need(gap(*(f["slice"][z][2] for f in files))<Q(".02"),"ratio component")
        answer[key]=obj
    pred=load(PR)["predictions"]
    for row,(case,kind,index) in zip(pred,[("C031","F",5),("D031","F",6),("A100","L",None),
                                          ("C031","T",13),("A","mid",None)],strict=True):
        if case=="A100":
            continue
        need(tuple(row["case"])==CASES[case],"registration parameters")
        lo,hi=map(Q,row["band"])
        for g in ("coarse","fine"):
            u=answer[case][g][kind]
            val=u if index is None else u[index]
            need(lo<=val<=hi,"new prediction "+str(row["id"]))
    return record(answer)

FIXED={"first_minimum.json":"ec46feac63f422b476d0947fcda184ff91f50c1a006e5be85a2aaee22b92c6e5",
       "sources.json":SRC,PR:LOCK,
       "anchors.json":"6c031a7361774a96feb21e990663298e8946df5a4d5308fcbbc808e2abe65b53",
       "experiments.json":"65efd6bcb23d637e82a352cc7a9917b1ae0ac09a5c9841c18b7a5e4602248bf4"}
REPORT="REPORT.md"
COPY=[REPORT,"README.md","verification/AUDIT_LOG.md"]
STATIC=set(FIXED)|set(COPY)|set("""
verify_bounce4.py mutate_bounce4.py run_r4.py first_minimum.py initial.py evolution.cpp build_fast.py
replay.py symbolic_crosscheck.py symbolic.json surface.json witnesses.json audit.json
mutations.json R4.json
""".split())

def expected():
    return STATIC|{"runs/"+k+".txt" for k in load("experiments.json")}

def manifest(raw,names):
    lines=raw.splitlines(keepends=True)
    need(len(lines)==len(names),"manifest count")
    for line,name in zip(lines,sorted(names)):
        need(re.fullmatch(r"[0-9a-f]{64}",line[:64]) and line[64:]=="  "+name+"\n","manifest syntax")
        path=ROOT/name
        need(path.is_file() and not path.is_symlink() and path.resolve()==path,"manifest file")
        need(digest(path.read_bytes())==line[:64],"manifest digest")

def provenance():
    for k,v in FIXED.items():
        need(digest((ROOT/k).read_bytes())==v,"pinned "+k)
    refs=load("sources.json")
    for k,head,n,c,f in zip(["101","102","104","106"],HEADS,[1,54,5,7],[1,45,5,0],[2,51,4,53]):
        d=refs[k]
        need(d["head"]==d["commits"][-1][0]==head and len(d["commits"])==n,"commits")
        need(len(d["issue"])==c and not d["reviews"] and not d["comments"],"threads")
        need(len(d["files"])==f,"files")
    need(refs["101"]["issue"][0][:3]==[8178194690,"orda-aska","2026-12-29T07:33:43Z"],"comment")
    need(refs["102"]["issue"][-1][0]==8224238365,"update")
    for file in COPY:
        body=(ROOT/file).read_text()
        need(not re.search(r"[\u2013\u2014]|/home/|&mdash;|\\textemdash",body),"prose")
    tree=ast.parse((ROOT/"verify_bounce4.py").read_bytes())
    for node in ast.walk(tree):
        need(not isinstance(node,ast.Assert),"unconditional checks")
        if isinstance(node,ast.Constant):
            need(not isinstance(node.value,(float,complex)),"exact AST")

def supplements():
    anchor=load("anchors.json")["quiet"]
    out={}
    for label,file in zip(("0.9,0.1,30.0","0.9,0.1,100.0","0.5,0.5,30.0","0.5,0.5,100.0",
                           "0.5,0.5,300.0","0.2,0.9,30.0","0.2,0.9,100.0","0.0,0.6,30.0","0.0,0.6,100.0"),
                          ("A_800","A100_1280","B30_672","B_672","B300_1280","C30_1280","C_1280","K30_672","K100_1280")):
        rows=tracefile(file)["slice"]
        gaps=[apart(rows[-Q(1,10**i)][1:6],list(map(Q,anchor[label][str(i)]))) for i in range(1,5)]
        peak=max(a[4] for d,a in rows.items() if Q("-.1")<=d<0)
        need(max(gaps)<Q(".012") and peak>Q("1/2"),"quiet comparison")
        out[file]=dict(gaps=gaps,twist=peak,endpoint=rows[Q("-.0001")][1:11])
    r=tracefile("A_800")["slice"]
    growth=r[Q("-.01")][4]/r[Q("-.05")][4]
    need(5**33<growth**10<5**34,"twist growth")
    out["stretch"]=r[Q("-1e-7")][5]/r[Q("-1e-5")][5]
    need(114<out["stretch"]<115,"stretch")
    for label,target in [("early","-.000146799"),("limit1","-.000150899"),("limit2","-.000244954")]:
        vals=[]
        for g in (96,144):
            lines=(ROOT/f"runs/{label}_{g}.txt").read_text().splitlines()
            vals0=[list(map(Q,line.split()[1:])) for line in lines]
            need(len(vals0)==11 and min(row[1] for row in vals0)==vals0[5][1],"local min")
            need(max(max(row[2:]) for row in vals0)<Q("1e-6"),"early constraints")
            vals.append(vals0[5][1])
        need(all(abs(x-Q(target))<Q("3e-9") for x in vals),"early reproduction")
        out[label]=vals
    # The two alternative normalization rules really can disagree.
    bad=tracefile("A_224")
    need(bad["tests"][7]<Q(".05") and abs(bad["slice"][0][10])>1,"coarse drift")
    out["pilot"]=bad["tests"]
    out["minima"]=minima()
    for grid in ("768","1024"):
        m=tracefile("wave_"+grid)["slice"]
        v1,v2=(m[Q(d)] for d in ("-1e-11","-1e-15"))
        need(abs(v1[12]-Q(".0026"))<Q(".00005") and abs(v2[12]-Q(".0052"))<Q(".00005")
             and abs(v2[10]-Q(".5"))>1,"excluded wave")
        out["wave_"+grid]=[v1,v2]
    out["bridge_gaps"]=[gap(Q(a),Q(b)) for a,b in [("1.27","1.77"),("4.8","5.6"),("0.89","1.03")]]
    need(min(out["bridge_gaps"])>Q(".05"),"changed method")
    need(all(abs(Q(t)/Q(".6404")-1)<Q(".02") for t in [".647",".653"]),"reported L")
    need(all(abs(Q(t)/Q(".6404")-1)>Q(".02") for t in [".89","1.03"]),"reported L failure")
    for n in (560,704):
        trace=tracefile("direct_"+str(n))["slice"]
        row=trace[0]
        need(abs(row[10]-Q(".1"))>1 and abs(row[9]-Q(".9"))>Q(".005"),"drift veto")
        need(abs(row[11]-Q("2.015"))<Q(".001") and abs(row[12]-Q("2.002"))<Q(".001"),"clock anchor")
        out[str(n)]=dict(cross=row,last=max(trace),status="excluded")
    return record(out)

def audit():
    return {"pairs":analyse(),"supplement":supplements()}

def receipts():
    v=load("mutations.json")
    need(v["killed"]==len(v["names"])==len(set(v["names"]))>=80 and
         not v["survivors"] and v["integrity"]>=5 and v["semantic"]>=80 and
         v["integrity"]+v["semantic"]==v["killed"],"mutation receipt")
    return f'PASS exact operators | 8 grid pairs | 77 CPU records | 10 area pairs | {v["killed"]} mutations killed | 0 survivors\n'

def verify_core():
    provenance()
    compare(load("witnesses.json"),exact(),"proof")
    compare(load("audit.json"),audit(),"data")
    names=expected()
    need(len(load("experiments.json"))==77 and
         set(p.relative_to(ROOT).as_posix() for p in (ROOT/"runs").iterdir())==names-STATIC,"run inventory")
    for name,job in load("experiments.json").items():
        if job["args"][-1] in ["6.23","6.2876","4.6482"]:
            continue
        d=tracefile(name)
        if not name.startswith("direct_"):
            tab=d["later"] or d["slice"]
            need(max(tab)+(1 if d["later"] else 0)==Q(job["args"][5]),"end "+name)
    return receipts()

def check_receipt(obj,stdout):
    need(obj["CUDA_VISIBLE_DEVICES"]=="" and obj["PYTHONDONTWRITEBYTECODE"]=="1","environment")
    need(obj["stdout"]==stdout and [e["flags"] for e in obj["runs"]]==FLAGS,"modes")
    for e in obj["runs"]:
        need(e["exit"]==e["stderr_bytes"]==0 and e["sha256"]==digest(stdout.encode()),"parity")

def main():
    result=verify_core()
    check_receipt(load("R4.json"),result)
    manifest((ROOT/"SHA256SUMS").read_bytes().decode("ascii"),expected())
    sys.stdout.write(result)

if __name__=="__main__":
    main()
