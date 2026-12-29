"""Independent NumPy RHS with integrated ninth-degree interpolation for difficult endpoint constraints."""
from pathlib import Path
import math, runpy, json
import numpy as np
from scipy.special import roots_legendre
from scipy.interpolate import BarycentricInterpolator

path=Path(__file__).resolve()
experiment=runpy.run_path(str(path.with_name('horizon.py')))
class HigherOrder:
    def __init__(self,n):
        x=np.arange(n+1)/n
        self.jac=3*x*x
        self.weights=np.zeros((n,n+1))
        points,weights=roots_legendre(5)
        nodes=np.arange(10)
        # Barycentric coefficients of equally spaced nodes are signed binomials.
        interpolation=BarycentricInterpolator(nodes,np.eye(10),wi=[(-1)**j*math.comb(9,j) for j in nodes])
        for i in range(n):
            start=max(0,min(i-4,n-9))
            self.weights[i,start:start+10]=weights@interpolation(i-start+.5*(points+1))/(2*n)
        self.weights=self.weights.cumsum(axis=0)
        if np.max(abs(self.weights@(x**9)-x[1:]**10/10))>1e-13: raise ArithmeticError('quadrature')
    def flow(self,n,s,b,q,power,gamma,v,y,out,obs):
        if q or gamma or s>0: raise ValueError('neutral power-law diagnostic only')
        r,m,L,P=y.reshape(4,n+1)
        h=2*m/r**3
        logw=-b*h if s==0 else (1/s-1)*np.log1p((b*h)**(-s))
        F=np.exp(L)
        g=2*(1+F)/r-3*r*h*np.exp(logw)
        I=obs[2]
        I[0]=0
        I[1:]=self.weights@(self.jac*g*np.exp(P-L))
        logflux=-power*math.log(v)
        rv,mv,lv,pv=out.reshape(4,n+1)
        rv[:]=-.5*np.exp(L[0]-I)
        I+=L-L[0]
        mv[:]=np.exp(logflux+I)
        pv[:]=g*rv/F
        lv[:]=pv+2*np.exp(logw-L)*mv/r
        obs[0]=logw
        obs[1]=math.log(8)+logflux+2*I+logw-2*np.log(r)
data=[]
grid=HigherOrder(80)
for case in experiment['cases']():
    if case[0][1:] in ['log','n2','n3','n4']:
        result=experiment['integrate'](grid,case,80,'DOP853')
        data.append(result)
        print(case[0],result['history'][-1]['constraint_M_relative_r_absolute'],flush=True)
path.with_suffix('.json').write_text(json.dumps(data,allow_nan=False,separators=(',',':'))+'\n')
