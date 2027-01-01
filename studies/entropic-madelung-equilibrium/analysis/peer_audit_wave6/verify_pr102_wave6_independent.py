#!/usr/bin/env python3
"""Independent checks at 232730ce7c. No repository imports or input data.
CPU only. Python 3 with numpy and scipy, g++ (C++17). Run in any directory.
"""
import os
os.environ['CUDA_VISIBLE_DEVICES'] = ''
for variable in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[variable] = '1'
import math
from decimal import Decimal as D, localcontext
from functools import lru_cache
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def streams(mu, order=25):
    """Decimal power series in proper time. State = 1/r, s, sin(w phi)/w,
    cos(w phi), mu/(ar)^2, a, integral a dt. Detect sin=0 inside a step.
    Compute all products by convolution including the running clock rate.
    """
    with localcontext() as ctx:
        ctx.prec = 42
        charge2, w2 = D('.81'), D(1)/45
        b = 4 / (3+(9-8*charge2).sqrt())
        a = ((1-charge2*b*b)/3).sqrt()
        h = D(mu)*(b/a)**2
        state = [b, ((a*b)**2-h/3).sqrt(), D(0), D(1), h, a, D(0)]
        rows, worst = [], D(0)
        side = 1
        count = 0
        while len(rows) < 8:
            count += 1
            check(count < 20000, 'clock crossing')
            b, s, u, c, h, a, lam = [[v] for v in state]
            b2, k3, rate, H, G, dil = [], [], [], [], [], []
            def mul(X, Y):
                return sum(x*y for x, y in zip(X, reversed(Y)))
            for j in range(1, order+1):
                b2.append(mul(b,b))
                k3.append(-mul(u,c)/3)
                H.append(k3[-1]+2*s[-1])
                G.append(k3[-1]-s[-1])
                dil.append(-2*(H[-1]+G[-1]))
                rate.append(b2[-1]+3*mul(s,s)+2*mul(u,u)/3)
                delta = (-mul(b,G), (b2[-1]-2*charge2*mul(b2,b2)+h[-1])/3
                         -3*mul(k3,s), mul(c,rate), -w2*mul(u,rate),
                         mul(h,dil), mul(a,H), a[-1])
                for X, val in zip((b,s,u,c,h,a,lam),delta):
                    X.append(val/j)
            series = b,s,u,c,h,a,lam
            def value(poly, x):
                y = poly[-1]
                for coeff in poly[-2::-1]:
                    y = coeff+x*y
                return y
            dt = D('.25') / (rate[0].sqrt()+rate[0]*w2.sqrt())
            # Pick a step with a small last pair even if one term vanishes.
            scales = b[0],rate[0].sqrt(),rate[0].sqrt(),D(1),h[0],a[0],a[0]*dt
            while max((abs(X[-1])*dt+abs(X[-2]))/sc for X,sc in zip(series,scales))*dt**(order-1) > D('2e-26'):
                dt *= D('.75')
            crossing = side*value(u,dt) < 0
            if crossing:
                deriv = [j*v for j,v in enumerate(u) if j]
                for _ in range(9):
                    dt -= value(u,dt)/value(deriv,dt)
                check(dt > 0 and abs(value(u,dt)) < D('1e-32'), 'root in time')
            state = [value(poly,dt) for poly in series]
            B,S,U,C,F,A,L = state
            err = max(abs(1-C*C-w2*U*U),abs(F*(A/B)**2/D(mu)-1),
                      abs((3*S*S+charge2*B**4+F-B*B-U*U/3)/(B*B+U*U)))
            worst = max(worst,err)
            if crossing:
                side *= -1
                rows.append((L,A/B,1/B))
        return rows,worst,count


def kappa(q):
    d = math.sqrt(1-q*q)
    return d/(1+d)**2


def initial(q):
    r = (3+math.sqrt(9-8*q*q))/4
    return r,math.sqrt((1-(q/r)**2)/3)


def geometry(q, e, halves, dense=False, tol=1.6e-12):
    """Vacuum, independent theta = w phi. Evolve r, a, r*s, lambda.
    Reflect the angle in each second quadrant near a whole phase.
    """
    r,a = initial(q)
    w = math.sqrt(2/(3*e))
    y = [r,a,a,0.]
    records = []
    for j in range(halves):
        sign = 1 if j%2 == 0 else -1
        def rhs(x, state, sig=sign):
            R,A,U,_ = state
            v = R*math.sin(x)/w
            p = -sig*v*math.cos(x)/3
            step = sig*R/(w*(1+3*U*U+2*v*v/3))
            return (step*R*(p-U),step*A*(p+2*U),
                    step*((1-2*(q/R)**2)/3-U*(2*p+U)),step*A*R)
        ends = (0,math.pi/2) if sign>0 else (math.pi/2,0)
        s = solve_ivp(rhs,ends,y,method='DOP853',rtol=tol,atol=tol*.03,
                      dense_output=dense)
        check(s.success,'wall integration')
        y = s.y[:,-1]
        records.append(s if dense else y)
    return records


@lru_cache(None)
def charge(e,n):
    # Root of rs at the midpoint, with one-sided bracketing from below.
    def f(q):
        return geometry(q,e,n,tol=1.4e-13)[-1][2]
    lo,hi = 0.,0.04
    while f(hi)>0:
        lo,hi = hi,min(.99999999,hi*1.45)
        check(lo < hi,'bracket')
    return brentq(f,lo,hi,xtol=1e-15)


def roots():
    for e,refs in [(1,[.8882,.6881,.5366]),(10,[.6925,.3838,.2537]),
                   (100,[.4942,.1895,.1088]),(1000,[.3420,.0899,.0452]),
                   (10000,[.2343,.0420])]:
        for n,ref in enumerate(refs,1):
            q = charge(e,n)
            path = geometry(q,e,2*n,tol=1.4e-13)
            end,a,u,_ = path[-1]
            mass = (2*end+q*q/end)/3
            surf = -a/u*kappa(q/mass)/mass
            fixed = q if n%2==0 else q*math.sqrt(2/(1+math.sqrt(1+2*e*q*q)))
            err = max(abs(path[n-1][0]/fixed-1),abs(mass-1),abs(surf/kappa(q)-1))
            print('mirror %5g %d Q=%.12f residual %.2g'%(e,n,q,err))
            check(abs(ref-q)<.00005 and err<2e-8 and u<0,'mirror')


# A compact CPU kernel for 4th-order, two-node Magnus propagation of
# (psi, psi_eta). The exponential is a diagonal Pade approximant, so the
# two by two transfer matrix has determinant one even at finite step.
import ctypes as ct
from pathlib import Path
import subprocess
import tempfile

KERNEL = r"""
#include <cmath>
#include <complex>
#include <algorithm>
using Z = std::complex<double>;
struct Wave { Z y,p; };
struct Rate { double b,c; };   // [0 b; -c 0]
constexpr double gauss=.288675134594812882;
inline void advance(Wave& w, double h, Rate A, Rate B){
    double b=.5*h*(A.b+B.b), c=.5*h*(A.c+B.c);
    double d=.5*gauss*h*h*(A.b*B.c-B.b*A.c);
    double x=d*d-b*c;
    double even=1+x*(3./28+x/1680), odd=.5+x/84;
    double scale=2*odd/(even*even-x*odd*odd);
    double t=scale*even, m=1+scale*x*odd;
    w={ (m+d*t)*w.y+b*t*w.p, (m-d*t)*w.p-c*t*w.y };
}
// x = log(|r-r_h|/gap). Move from a free horizon mode toward the
// join, or from an outgoing wave at large r down to the outer horizon.
inline Wave rn(double mass,double q,double C,double end,double k,double L,
               double eps,int kind,double far,double *prob){
    bool outside=kind==1, inner=kind==-1;
    double gap=2*sqrt((mass-q)*(mass+q)), R=mass+(inner?-.5:.5)*gap;
    double sign=(outside||inner)?1:-1;
    auto ode = [&](double x){
        double u=exp(x), r=R+sign*gap*u, z=1+(outside?u:-u);
        double b=r*r/(C*gap*z);
        double c=b*k*k+(outside?-1:1)*C*gap*u/(r*r)*(L+2*(mass-q*q/r)/r);
        return Rate{b,c};
    };
    double top=log(fabs(end-R)/gap), base=-41.;
    Wave w={1.,Z(0,-k)};
    if(outside){
        double r=R+(far+8*sqrt(L))/k, v=1/r, f=1-2*mass*v+q*q*v*v;
        double df=2*v*v*(mass-q*q*v), g=L*v*v+v*df;
        double dg=-2*L*v*v*v+v*v*v*v*(-6*mass+8*q*q*v);
        double p=sqrt(k*k-f*g);
        w={sqrt(k/p),sqrt(k/p)*Z(f*(df*g+f*dg)/(4*p*p),p)};
        top=log((r-R)/gap);
    }
    double x=outside?top:base, finish=outside?base:top;
    double dir=outside?-1.:1., logs=0;
    while(dir*(finish-x)>0){
        Rate now=ode(x);
        double step=eps/std::max(2.,sqrt(fabs(now.b*now.c)));
        double h=dir*std::min(step,fabs(finish-x));
        advance(w,h,ode(x+(.5-gauss)*h),ode(x+(.5+gauss)*h));
        x+=h;
        if(outside && norm(w.y)>1.e120){
            w.y*=1.e-60; w.p*=1.e-60; logs+=60*log(10.);
        }
    }
    if(outside){
        Z plus=w.y+Z(0,-1/k)*w.p;
        *prob=4*exp(-2*logs)/norm(plus);
        w.y=2.*w.y/plus-1.;
    }
    return w;
}
extern "C" void propagate(int nk,int nl,int rows,double *grid,double *freq,
    double *Ls,double *config,double *out){
    double q=config[0],r0=config[1],m=config[2],scale=config[3],rend=config[4];
    double eps=config[5], cap=config[6],far=config[7];
    int mode=int(config[8]); // 0 full, 1 reflected, -1 RN inner horizon
    for(int i=0;i<nk;i++) for(int j=0;j<nl;j++){
        double k=freq[i],L=Ls[j],trans=1;
        Wave u=rn(1,q,1,r0,k,L,eps,0,0,&trans);
        for(int p=0;p<rows;p++){
            const double* g=grid+7*p;
            auto at=[&](int d){return Rate{g[d],g[d]*k*k+g[d+1]*L+g[d+2]};};
            advance(u,g[0],at(1),at(4));
        }
        Wave v=mode==1 ? u : rn(m,q,scale,rend,k,L,eps,mode,0,&trans);
        // e^{-ik eta} on right corresponds to conjugation and time reversal.
        Z alpha=(u.y*v.p+u.p*v.y)/Z(0,-2*k);
        Z beta=(u.y*conj(v.p)+u.p*conj(v.y))/Z(0,2*k);
        Z rho=0.;
        if(k<cap) rho=rn(1,q,1,r0,k,L,eps,1,far,&trans).y;
        *out++=alpha.real(); *out++=alpha.imag(); *out++=beta.real();
        *out++=beta.imag(); *out++=rho.real(); *out++=rho.imag(); *out++=trans;
    }
}
"""


@lru_cache(None)
def engine():
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        lib = str(Path(tmp)/'magnus.so')
        subprocess.run(['g++','-std=c++17','-O3','-fPIC','-shared','-x','c++',
                        '-','-o',lib],input=KERNEL,text=True,check=True)
        call = ct.CDLL(lib).propagate
        call.argtypes = [ct.c_int]*3+[np.ctypeslib.ndpointer(dtype='float64',flags='C_CONTIGUOUS')]*5
        call.restype = None
    return call


class Scatter:
    def __init__(self,q,e=0,n=1,mirror=False):
        self.q,self.e,self.k0=q,e,kappa(q)
        self.r0=initial(q)[0]
        self.mode = int(mirror) if e else -1
        self.parts = geometry(q,e,n if mirror else 2*n,True,2e-13) if e else []
        self.scale,self.mass,self.end=1.,1.,self.r0
        self.wall = max([self.k0]+[v.y[1].max()*math.sqrt(e) for v in self.parts])
        self.kn = self.k0
        if self.mode==0:
            r,a,u,_ = self.parts[-1].y[:,-1]
            check(u<0,'expanding exit required')
            self.scale,self.mass,self.end = -a/u,(2*r+q*q/r)/3,r
            self.kn = self.scale*kappa(q/self.mass)/self.mass
        if self.mode<0:
            d=math.sqrt(1-q*q)
            self.kn=d/(1-d)**2

    def coeff(self,sol,sig,x):
        r,a,U,_=sol.sol(x)
        w=math.sqrt(2/(3*self.e))
        s=U/r
        K=-sig*np.sin(x)*np.cos(x)/w
        rate=1/r**2+3*s*s+self.e*np.sin(x)**2
        shear_dot=-K*s+(1-2*(self.q/r)**2)/(3*r*r)
        accel=(K/3-s)*(2*K/3+s)-np.cos(2*x)*rate/3-shear_dot
        speed=1/(w*rate*a)
        return speed,speed*(a/r)**2,-speed*a*a*accel

    def grid(self,kmax,Lmax,h):
        # Equidistribute a positive estimate of total phase on each quadrant.
        chunks=[]
        for j,sol in enumerate(self.parts):
            sig=(-1)**j
            x=np.linspace(0,np.pi/2,2049)
            b,u,v=self.coeff(sol,sig,x)
            cost=5+b*kmax+np.sqrt(b*(Lmax*u+abs(v)))
            cum=np.r_[0.,np.cumsum((cost[1:]+cost[:-1])*(np.pi/8192))]
            count=math.ceil(cum[-1]/h)
            edges=np.interp(np.linspace(0,cum[-1],count+1),cum,x)[::sig]
            widths=abs(np.diff(edges))
            mid=(edges[:-1]+edges[1:])/2
            shift=widths*sig/math.sqrt(12)
            chunks.append(np.column_stack([widths,*self.coeff(sol,sig,mid-shift),
                                            *self.coeff(sol,sig,mid+shift)]))
        return np.vstack(chunks) if chunks else np.empty((0,7))

    def modes(self,k,ell,h=.05,far=180.):
        k,ell=np.array(k,dtype=float),np.array(ell,dtype=float)
        ang=ell*(ell+1)
        grid=self.grid(max(k),max(ang),h)
        opts=np.array([self.q,self.r0,self.mass,self.scale,self.end,h,
                       12*self.k0,far,self.mode])
        result=np.empty((len(k),len(ell),7))
        engine()(len(k),len(ell),len(grid),grid,k,ang,opts,result)
        x,y,z,t,r,i,trans=result.transpose(2,0,1)
        A,B,rho=x+1j*y,z+1j*t,r+1j*i
        def bath(kap):
            return 1/np.expm1(np.minimum(700,2*np.pi*k[:,None]/kap))
        old,new=bath(self.k0),bath(self.kn)
        # Square completion avoids subtracting two large nearly equal numbers.
        arriving=abs(A*rho*np.sqrt(old)+B.conj()*np.sqrt(old+1))**2+abs(A)**2*old*trans
        defects=[np.max(abs(abs(A)**2-abs(B)**2-1)),np.max(abs(abs(rho)**2+trans-1))]
        return arriving,new,defects,abs(B)**2,trans


def flux(sc, last=12, h=.095, points=7, cutoff=7., far=180.):
    from scipy.special import roots_legendre
    x,w=roots_legendre(points)
    ell=np.arange(last+1)
    ref=min(sc.k0,sc.kn)*.6
    tmax=math.asinh(cutoff*max(sc.wall,sc.kn)/ref)
    count=math.ceil(tmax/.72)
    half=tmax/(2*count)
    pieces=[]
    worst=np.zeros(2)
    for j in range(count):
        arg=(2*j+1+x)*half
        k=ref*np.sinh(arg)
        wt=ref*np.cosh(arg)*half*w
        out,th,defects,_,_=sc.modes(k,ell,h,far)
        worst=np.maximum(worst,defects)
        pieces.append(((k*wt)@(out-th))*(2*ell+1)*24/sc.k0**2)
    arr=np.array(pieces)
    return arr.sum(axis=0),worst,arr[-1].sum()


def tail(sc,ell,k):
    """Local C^3 matching prediction for fixed k and ell -> infinity."""
    from scipy.integrate import quad
    width=0.
    for j,sol in enumerate(sc.parts):
        sig=(-1)**j
        def weight(x,sol=sol,sig=sig):
            r,a=sol.sol(x)[:2]
            return sc.coeff(sol,sig,x)[0]*a/r
        width+=quad(weight,0,np.pi/2,epsabs=1.e-12,epsrel=1.e-12)[0]
    if sc.mode==1:
        width*=2
    gap=math.sqrt(sc.mass**2-sc.q**2)
    right=math.acos((sc.end-sc.mass)/gap)
    def jump(r):
        return (2-(sc.q/r)**2)**3/(18*sc.e*r*r)
    L=np.asarray(ell)+.5
    y=jump(sc.r0)*np.sin(2*L*(right+width))-jump(sc.end)*np.sin(2*L*right)
    return -y/(L**4*math.sinh(math.pi*k/sc.kn))


def spin():
    # Three independent log scale factors, trace-free gradients of
    # spatial curvature minus spin energy. Include the r degeneracy.
    e,J=30.,2.
    c=math.sqrt(3/(4*e))
    R=math.sqrt((2+math.sqrt(4-6*(J/4)**2))/3)
    B=math.hypot(R,J/math.sqrt(8)/R)
    fall=math.sqrt((2-R*R-(J/R)**2/8))/R
    hr=-fall/R
    hb=hr*(2*(R/B)**2-1)
    state=[fall*R/B,R,B,-2*hr-hb,hr,hb,0.]
    vals=[]
    def rhs(x,Y,sig):
        a,r,b,u,v,z,_=Y
        theta=x*sig
        E=e*math.sin(theta)**2
        K=-2*c*e*math.sin(2*theta)/3
        spin_energy=2*J*J/(r*b)**4
        rate=c*(E/3+u*u+2*v*v+z*z+spin_energy)
        curv=b*b/r**4
        gr=-8/r**2+4*curv+2*spin_energy
        gb=-4*curv+4*spin_energy
        avg=(2*gr+gb)/4
        return np.array([a*(K/4+u),r*(K/4+v),b*(K/4+z),
                         -K*u-avg/2,-K*v+(gr-avg)/2,-K*z+(gb-avg)/2,a])*(sig/rate)
    for i in range(7):
        sig=(-1)**i
        sol=solve_ivp(rhs,(0,math.pi/2)[::sig],state,args=(sig,),method='DOP853',
                      atol=1.e-17,rtol=1.e-13)
        check(sol.success,'spin')
        state=sol.y[:,-1]
        if sig>0:
            vals.append(float(state[-1]))
    print('5D lambda at half turns', ' '.join('%.9f'%x for x in vals))
    return vals


def anomaly(q,amount):
    """Use acceleration as the auxiliary unknown for the 2D equations."""
    e=30.
    w=math.sqrt(2/(3*e))
    mu=amount*kappa(q)**2
    R,A=initial(q)
    U=math.sqrt((3*A*A-mu/A**2)/(3-4*amount/R**2))
    state=[R,A,U,0.]
    vals=[]
    err=0.
    def rhs(x,Y,sig):
        r,a,u,_=Y
        b=amount/r**2
        s=u/r
        K=-sig*math.sin(x)*math.cos(x)/w
        H=K/3+2*s
        G=K/3-s
        C=math.cos(2*x)
        rho=mu/(a*r)**2-b*H**2
        base=(1/r**2-2*q*q/r**4+rho)/3-K*s
        classical=1/r**2+3*s*s+e*math.sin(x)**2
        acc=(H*H+2*base-C*classical/3)/(1-b*(4-C)/3)
        ds=base+2*b*acc/3
        return np.array([r*G,a*H,G*u+r*ds,a])*(sig/(w*(classical+b*acc)))
    for i in range(16):
        sig=(-1)**i
        sol=solve_ivp(rhs,(0,math.pi/2)[::sig],state,args=(sig,),method='DOP853',
                      atol=2.e-15,rtol=1.e-13)
        check(sol.success,'anomaly')
        state=sol.y[:,-1]
        r,a,u,_=sol.y
        v=r*np.sin(sol.t)/w
        res=3*u*u+(q/r)**2+mu/a**2-amount*((2*u-sig*v*np.cos(sol.t)/3)/r)**2-1-v*v/3
        err=max(err,max(abs(res)/(1+v*v)))
        if sig<0:
            vals.append(float(state[-1]))
    print('2D Q=%g q=%g length 1,4,8'% (q,amount),
          ' '.join('%.9f'%vals[j] for j in (0,3,7)), 'constraint %.2g'%err)
    return vals,err


def classical():
    roots()
    for e,n in [(1,1),(10,1),(100,1),(1000,1),(10,2),(100,2)]:
        q=charge(e,2*n)
        r,a,u,_=geometry(q,e,2*n,tol=1.4e-13)[-1]
        print('constant sphere E=%g n=%d Q=%.12f a/(Q*kappa)=%.8f'%(e,n,q,a/(q*kappa(q))))
        check(abs(r-q)+abs(u)<1e-9,'constant-radius threshold')
        for step in [-1.e-5,1.e-5]:
            check(step*geometry(q+step,e,2*n)[-1][2]<0,'local threshold signs')
    for q,e,count in [(.9,30,5),(.9,300,5),(.5,30,7),(.2,300,7)]:
        mat=np.array(geometry(q,e,count,tol=8e-14))
        seq=np.diff(mat[::2,-1])
        ratio=seq[-1]/seq[-2]
        print('half-phase intervals Q=%.1f E=%g ratio %.8f'%(q,e,ratio))
        check(abs(ratio-1/3)<.004,'half-phase contraction')
        if q==.9 and e==30:
            r,a,u,l=mat[3]
            low=-3*a*r*u
            print('lambda through phase 2 %.10f  plus tail gives %.12f to %.12f'%
                  (l,l+low,l+low/(1-2*(q/r)**2)))
            check(abs(l+low-1.097142257)<1.e-8,'tail')
            X=-mat[:,0]*mat[:,1]*mat[:,2]
            print('successive X quotients',*(format(x,'.8f') for x in X[2:]/X[1:-1]))
    mat=np.array(geometry(.1,30,5,tol=8.e-14))
    for x in [np.r_[0.,mat[1::2,-1]],mat[::2,-1]]:
        l1,l2=np.diff(x)
        print('early Q=.1 E=30 %.9f %.9f ratio %.9f'%(l1,l2,l2/l1))
        check(l2>l1,'transient increase')
    vals=spin()
    check(max(abs(np.array(vals)-[.38213,.61908,.63009,.63041]))<2e-5,'spin sequence')
    a,ea,na=streams('.0001',25)
    b,eb,nb=streams('.0001',31)
    diff=max(abs(x[0]-y[0]) for x,y in zip(a,b))
    print('Taylor steps',na,nb,'max constraint %.3g, lambda difference %.3g'%(max(ea,eb),diff))
    check(max(ea,eb,diff)<D('1e-20'),'Taylor precision')
    for i,(l,ar,r) in enumerate(b,1):
        print('mu=.0001 %d lambda=%s ar=%.9f r=%.9f'%(i,format(l,'.19f'),ar,r))
        check(ar*ar>D('.0002')/40 and r>D('.448'),'phase floors')
    check(b[-1][0]>15,'weak radiation')
    for q,amount,ref in [(.9,.01,29.43),(.5,.01,149.87),(.5,.0001,8.96)]:
        vals,err=anomaly(q,amount)
        check(err<1e-8 and abs(vals[-1]-ref)<.01,'2D complete examples')


def waves():
    for q in [.4,.55]:
        sc=Scatter(q,100)
        k=sc.k0*.1
        low=np.array([0,1,4,8,12,16])
        p,t,d,be,tr=sc.modes([k],low,.015)
        ratio=(p/t)[0,2:]
        print('takeover Q=%.2f kn/k0=%.9f'% (q,sc.kn/sc.k0),
              ' '.join('%.9f'%v for v in ratio))
        print('transmission probabilities',' '.join('%.4g'%v for v in tr[0]))
        print('raw beta^2',' '.join('%.5g'%v for v in be[0]))
        check(abs(ratio[-1]-1)<1e-5 and max(d)<1e-8,'takeover')
        ell=np.array([32,42,50,64,79,85,92])
        first=tail(sc,ell,k)
        p,t,d,_,_=sc.modes([k],ell,.0035)
        observed=(p-t)[0]
        print('ell 32 42 50 64 79 85 92')
        print('C3 prediction',' '.join('%.6g'%v for v in first))
        print('observed     ',' '.join('%.6g'%v for v in observed))
        check(np.linalg.norm(observed-first)<.13*np.linalg.norm(first),'tail scaling')
    for q,sign in [(.9675,1),(.968,-1)]:
        a,err,_=flux(Scatter(q),9,.035,9,7.)
        print('RN control %.4f D=%.9f'%(q,a.sum()))
        check(sign*a.sum()>0 and max(err)<1.e-8,'RN flux')
    cases=[(1,1,90.4),(10,1,3.09e3),(100,1,1.294e5),(10,2,3.665e4),
           (1000,1,5.785e6),(100,2,1.293e6)]
    for e,n,ref in cases:
        sc=Scatter(charge(e,n),e,n,True)
        a,erra,_=flux(sc,12,.105,7,6.)
        b,errb,last=flux(sc,25,.062,11,11.)
        change=abs(a.sum()/b.sum()-1)
        print('equal E=%g n=%d D=%.9g %.9g shift %.3g'%(e,n,a.sum(),b.sum(),change))
        print(' shares',' '.join('%.6f'%v for v in b[:3]/b.sum()),
              'ell>16 sum %.4g last band %.4g W %.3g grey %.3g'%(b[17:].sum(),last,*np.maximum(erra,errb)),flush=True)
        check(change<2e-4 and abs(b.sum()/ref-1)<.0015 and
              max(*erra,*errb)<1.e-7,'two grids')
    for e,q,sign in [(1,.6885,1),(100,.206,-1),(100,.2065,1),(1000,.101,-1),(1000,.102,1)]:
        sc=Scatter(q,e)
        a,err,last=flux(sc,20,.085,8,7.)
        print('off mirror E=%g Q=%g M=%.9f D16=%.9g D20=%.9g last=%.5g W=%.3g'%
              (e,q,sc.mass,a[:17].sum(),a.sum(),a[-1],err[0]),flush=True)
        check(sign*a.sum()>0 and sign*a[:17].sum()>0 and max(err)<1e-6,'off mirror signs')
        if e==1:
            check(a.sum()>100,'edge is not minimum')


if __name__=='__main__':
    classical()
    waves()
    print('PASS independent finite checks')
