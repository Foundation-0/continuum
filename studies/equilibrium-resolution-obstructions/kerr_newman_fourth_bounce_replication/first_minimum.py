"""Independent CMC asymptotics and early PDE replay. Optional numerical tools."""
import os
os.environ.update(OPENBLAS_NUM_THREADS="1",CUDA_VISIBLE_DEVICES="",PYTHONDONTWRITEBYTECODE="1")
from pathlib import Path
import subprocess
import tempfile
import json
import sys
import numpy as np
from scipy.special import roots_legendre
from mpmath import mp
import runpy

base=Path(__file__).resolve().parent
mp.dps=50
cases=[("0.5","0.3"),("0.5","0.6"),("0","0.3"),("0","0.6"),("0","0.9")]
# r = b + u/p^2 + v/p^4 on the GR slices K = -p.
def coefficients(charge,spin):
    a,q=mp.mpf(spin),mp.mpf(charge)
    d=mp.sqrt(1-a*a-q*q)
    b=1-d
    A=b*b+a*a
    def profile(x):
        c,s=mp.cos(x),mp.sin(x)
        H=b*b+a*a*c*c
        u=d/(2*H)
        w=2*u*a*a*c*s/H
        z=2*u*a*a*(c*c-s*s)/H+2*w*w/u
        L=2*b*d*u/H-u+z+w*c/s-a*a*c*s*w/H-w*w/(2*u)
        v=2*u*(L-d*b*u/H)/d+(u*u+w*w)/(2*d)
        return u,w,L,v
    def function(x,j):
        u,w,L,v=profile(x)
        s=mp.sin(x)
        if j==2:
            return L*s
        t=2*d*u
        G1=(4*A*b*u+t*a*a*s*s)/(A*A)
        R1=w*w/t
        if j==0:
            return (G1-R1)*s/2
        dv=mp.diff(lambda y:profile(y)[3],x)
        T=2*d*v-u*u
        G2=(4*A*b*v+(2*A+4*b*b)*u*u+T*a*a*s*s)/(A*A)
        R2=(2*w*dv-R1*T)/t
        return ((G2-R2-G1*R1)/2-(G1-R1)**2/8)*s
    c,k,h=[mp.quad(lambda x:function(x,j),[0,mp.pi/2]) for j in range(3)]
    return c,k-c*c/2,h,d

# Independent collocation of the strong Euler equation in y=(r-b)(1+p^2).
def finite_part(charge,spin,n,H3):
    a,q=float(spin),float(charge)
    d=np.sqrt(1-q*q-a*a)
    b=1-d
    x=np.pi*(np.arange(n)+.5)/(2*n)
    c,s=np.cos(x),np.sin(x)
    k=2*np.arange(n)
    X=x[:,None]*k
    T=2*np.cos(X.T)/n
    T[0]/=2
    weights=(1/(1-k*k))@T
    first=(-k*np.sin(X))@T
    second=(-k*k*np.cos(X))@T
    y=np.full(n,d+d*d/2)
    def value(p):
        nonlocal y
        z=1/(1+p*p)
        def equation(y,f,g):
            r=b+z*y
            H=r*r+a*a*c*c
            t=y*(2*d-z*y)-z*f*f
            return (r*z*t/H+d-z*y+z*(g+c*f/s)
                    +z*f*((r*z*f-a*a*s*c)/H+f*(z*g+z*y-d)/t)-p*np.sqrt(z)*np.sqrt(H*t))
        for _ in range(20):
            f,g=first@y,second@y
            e=equation(y,f,g)
            if np.max(np.abs(e))<2e-10:
                break
            h=1e-23j
            u,v,w=[equation(y+h*(j==0),f+h*(j==1),g+h*(j==2)).imag/h.imag for j in range(3)]
            correction=np.linalg.solve(np.diag(u)+v[:,None]*first+w[:,None]*second,e)
            y-=correction
        else:
            raise ArithmeticError((p,max(abs(e))))
        V=weights@np.sqrt(((b+z*y)**2+a*a*c*c)*z*(y*(2*d-z*y)-z*f*f))
        return p*(p*V-d)
    # Subtract d*p and h/p analytically. Integrate in log p above one.
    nodes,w=roots_legendre(16)
    total=sum(v*value((x+1)/2)/2 for x,v in zip(nodes,w))
    tail=[]
    for j in range(22):
        z=0.
        for node,weight in zip(nodes,w):
            p=2**(j+(node+1)/2)
            z+=weight*(p*value(p)-H3)*np.log(2)/2
        total+=z
        tail.append(total)
        if 2**(j+1)>350/b:
            break
    # Cancel the p^-2, then the p^-4 tail.
    return (64*tail[-1]-20*tail[-2]+tail[-3])/45

def minimum(exe,coeff,q,a,E,c,n):
    t=(9*c*E)**mp.mpf("0.25")
    args=[str(exe),str(n),q,a,str(E),"0.28","0",str(t)]
    seq=subprocess.check_output(args,input="\n".join(coeff)+"\n",text=True)
    rows=[[mp.mpf(x) for x in s.split()[1:]] for s in seq.splitlines()]
    j=min(range(len(rows)),key=lambda j:rows[j][1])
    if not 2<=j<len(rows)-2:
        raise ArithmeticError((j,q,a))
    # Quartic interpolation of log area in log clock at the lowest sample.
    t0=rows[j][0]
    window=rows[j-2:j+3]
    co=mp.lu_solve(mp.matrix([[mp.log(r[0]/t0)**k for k in range(5)] for r in window]),
                   mp.matrix([r[1] for r in window]))
    y=mp.findroot(lambda x:sum(k*co[k]*x**(k-1) for k in range(1,5)),0)
    if abs(y)>mp.mpf(".002"):
        raise ArithmeticError("interpolation")
    area=mp.polyval(list(co)[::-1],y)
    e=mp.sqrt(c/E)
    return [mp.nstr(x,15) for x in ((3*area/(2*e)-1)/e,t0*mp.exp(y),area,max(max(r[2:]) for r in rows))]

def main():
    solve=runpy.run_path(str(base/"initial.py"))["surface"]
    mp.dps=50
    src=(base/"evolution.cpp").read_text()
    old="for(int j=-5;j<=5;j++)stops.push_back(-2+(center+j*0.01L)*w/pi);"
    new="for(int j=-140;j<=240;j++)stops.push_back(-2+center*expl(j*0.002L)*w/pi);"
    if src.count(old)!=1:
        raise RuntimeError("sampling")
    out=[]
    with tempfile.TemporaryDirectory() as folder:
        exe=Path(folder)/"area"
        subprocess.run(["g++","-O3","-march=native","-std=c++17","-x","c++","-","-o",str(exe)],
                       text=True,input=src.replace(old,new).replace("setprecision(14)","setprecision(19)"),check=True)
        jobs=[(q,a,4) for q,a in cases]+[("0","0.6",8)]+[(q,a,9) for q,a in
                [("0.9","0.1"),("0.5","0.5"),("0.2","0.9"),("0","0.6")]]
        for q,a,order in jobs:
            c,c2,h,d=coefficients(q,a)
            S=h/(12*d*c)
            C=lambda i:-mp.mpf(1)/8+c2/(6*c*c)+2*S*(1+mp.log(3*c))+i/(3*d*c)
            integrals=[finite_part(q,a,n,float(h)) for n in (80,128)]
            E=c*10**order if order!=9 else mp.mpf(10)**9
            coeff=solve(q,a,28)
            row=dict(Q=q,a=a,Ec=mp.nstr(E,25),c1=mp.nstr(c,25),c2=mp.nstr(c2,25),
                     h=mp.nstr(h,25),S=mp.nstr(S,25),I0=[str(i) for i in integrals],
                     C=[mp.nstr(C(i),14) for i in integrals],
                     series=mp.nstr(C(integrals[-1])+S*mp.log(E/c),15),
                     grids=[minimum(exe,coeff,q,a,E,c,n) for n in (224,352)])
            print(q,a,order,row["S"],row["C"],row["grids"],file=sys.stderr,flush=True)
            out.append(row)
    print(json.dumps(out,indent=1))
if __name__=="__main__":
    main()
