"""Independent continuous-flux experiment. All C builds are temporary and local."""
import ctypes as ct
from pathlib import Path
import tempfile, subprocess, os, json, math
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

root=Path(__file__).resolve().parent
os.environ['TMPDIR']=str(root)
def build(tmp):
    dest=Path(tmp)/'transport.so'
    subprocess.run(['gcc','-O3','-fno-fast-math','-fPIC','-shared','-Wall','-Werror',str(root/'transport.c'),'-lm','-o',str(dest)],check=True)
    dll=ct.CDLL(str(dest))
    vector=np.ctypeslib.ndpointer(dtype='float64',flags='C_CONTIGUOUS')
    real=ct.c_double
    sig=[ct.c_int]+[real]*5
    dll.flow.argtypes=sig+[real,vector,vector,vector]
    dll.advance.argtypes=sig+[real,real,ct.c_int,vector]
    dll.advance.restype=dll.flow.restype=None
    return dll

def integrate(dll,case,n,solver):
    name,m,b,q,p,s,g,K=case
    if n%4 or n>200: raise ValueError(n)
    def geom(r,mass):
        H=(2*mass-q/r)/r**3
        z=b*H
        if s==0: psi=-np.expm1(-z)/b
        elif s<0: psi=H/(1+z**(-s))**(-1/s)
        elif s==1: psi=np.log1p(z)/b
        else: psi=np.expm1((1-s)*np.log1p(z))/(b*(1-s))
        return r*r*psi-1
    rm=brentq(lambda r: geom(r,m),max(.1,q/(2*m)),m*(1 if q else 1.35),xtol=1e-15)
    kap=geom(rm+1e-20j,m).imag/2e-20
    wm=geom(rm,m+1e-20j).imag*rm/2e-20
    gamma=kap*g
    t0=12.
    base=m-(.05*math.exp(-gamma*t0)/gamma if g else t0**(1-p)/(p-1))
    rstart=rm+.014
    pstart=.004
    x=np.linspace(0,1,n+1)
    u=x**3
    radii=rstart-pstart*u
    initial=solve_ivp(lambda a,z:K*geom(rstart-pstart*a,z)/(2*pstart),(0,1),[base],
                      t_eval=u,method='DOP853',rtol=5e-14,atol=1e-15)
    mass=initial.y[0]
    F=geom(radii,mass)
    if min(F)<=0 or min(radii)<=rm or kap<=0: raise ValueError(case)
    state=np.concatenate((radii,mass,np.log(F),np.full(n+1,math.log(pstart))))
    args=(n,s,b,q,p,gamma)
    def rhs(v,y):
        out=np.empty_like(y)
        dll.flow(*args,v,y,out,obs)
        return out
    obs=np.empty((3,n+1))
    times=[12,60,120,180,240,300,480,600] if g else [12,60,120,202,240,300,480,600,960,1200,1920,2400,3840,4800,7680,9600]
    if solver=='DOP853':
        sol=solve_ivp(rhs,(12,times[-1]),state,method=solver,rtol=2e-12,atol=1e-14,t_eval=times)
        if not sol.success: raise ArithmeticError(sol.message)
    mu=kap*rm**3/(2*b)
    info=dict(case=name,params=case,n=n,solver=solver,rm=rm,kap=kap,wm=wm,mu=mu,
              initial_F_min=float(min(F)),initial_r_min=float(min(radii)))
    rays=[n//4,n//2,n]
    # Fixed seven-node derivative weights, including a one-sided endpoint.
    def stencil(i):
        nodes=np.arange(min(i-3,n-6),min(i-3,n-6)+7)
        weights=np.linalg.solve(np.vander((nodes-i).astype(float),7,increasing=True).T,np.eye(7)[1])*n
        return nodes,weights
    weights=[stencil(i) for i in rays]
    history=[]
    for j,v in enumerate(times):
        if solver=='DOP853': state=np.ascontiguousarray(sol.y[:,j])
        elif j:
            step=(2 if times[j-1]<120 or g else 8)/n
            dll.advance(*args,times[j-1],v,round((v-times[j-1])/step),state)
        dy=rhs(v,state).reshape(4,-1)
        r,M,lf,lp=state.reshape(4,-1)
        if not np.isfinite(state).all() or not np.isfinite(obs).all() or np.min(r)<=0: raise ArithmeticError((case,n,solver,v))
        constraint=float(max(abs(geom(r,M)-np.exp(lf))/(1+np.exp(lf))))
        diff=np.abs(np.gradient(M,1/n,edge_order=2)-3*x*x*K*np.exp(np.where(x>0,lf-lp,0.))/2)
        record=dict(v=v,F_error=constraint,mass_error=float(max(diff)/max(abs(3*x*x*K*np.exp(np.where(x>0,lf-lp,0.))/2))),
                    r=r[rays].tolist(),M=M[rays].tolist(),Mv=dy[1,rays].tolist(),logW=obs[0,rays].tolist(),
                    logR=obs[1,rays].tolist(),loga=obs[2,rays].tolist(),logp=lp[rays].tolist())
        local=[]
        for i,(nodes,coeff) in zip(rays,weights):
            mx=coeff@(M[nodes]-M[i])
            rx=coeff@(r[nodes]-r[i])
            target=3*x[i]**2*K*math.exp(lf[i]-lp[i])/2
            local.append([abs(mx/target-1),abs(rx+3*x[i]**2*math.exp(lp[i]))])
        record['constraint_M_relative_r_absolute']=local
        history.append(record)
    info['history']=history
    return info

def cases():
    for z,m,b,p,K in [('A',1,.5,4,.012),('B',1.2,.6,3.25,.024)]:
        for s in [0,-1,-2,-3,-4]:
            yield (z+('log' if s==0 else 'n'+str(-s)),m,b,0,p,s,0,K)
        for s,label in zip([.25,1/3,.5,2/3,1],['1_4','1_3','1_2','2_3','1']):
            yield (z+'s'+label,m,.1 if z=='A' else .125,.9 if z=='A' else 1.22,p,s,0,K)
    for g in [.2,.35,.5,.5003,.501,.65,.8,1,1.5,2,2.5]:
        yield ('exp'+str(g),1,.5,0,4,0,g,.012)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=root) as temp:
        dll=build(temp)
        data=[]
        for case in cases():
            for n in [20,40,80]:
                for solver in ['RK4','DOP853']:
                    row=integrate(dll,case,n,solver)
                    data.append(row)
                    print(row['case'],n,solver,'%.4g'%max(t['F_error'] for t in row['history']),
                          '%.6g'%row['history'][-1]['Mv'][1],flush=True)
        (root/'horizon.json').write_text(json.dumps(data,allow_nan=False,separators=(',',':'))+'\n')
