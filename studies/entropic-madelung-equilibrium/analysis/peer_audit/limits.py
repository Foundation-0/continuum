"""Controls for the soft endpoint and two-horizon statement. Frozen coefficients are a separate approximation."""
from pathlib import Path
import math,json
import sympy as s
from scipy.optimize import brentq
from scipy.integrate import solve_ivp

path=Path(__file__).resolve()
r=s.symbols('r',positive=True)
# Neutral soft wall sigma=1/2, m=1, beta=1/10
F=20*r**2*(s.sqrt(1+1/(5*r**3))-1)-1
polynomial=40*r**2-80*r+1
roots=s.solve(polynomial,r)
for z in roots:
    if s.simplify((1+1/(5*z**3))-(1+1/(20*z**2))**2)!=0: raise ArithmeticError('roots')
if s.limit(F,r,0)!=-1 or s.limit(F,r,s.oo)!=-1 or not F.subs(r,1)>0: raise ArithmeticError('sign')
def fun(r): return 4/r/(math.sqrt(1+1/(5*r**3))+1)-1
numerical=[brentq(fun,*br) for br in [(1e-6,1),(1,3)]]
if max(abs(a-float(b)) for a,b in zip(numerical,roots))>1e-12: raise ArithmeticError('root solver')
obs={}
for row in json.loads(path.with_name('horizon.json').read_text()):
    if row['case'] not in ['As1','Bs1'] or row['solver']!='DOP853' or row['n']!=80: continue
    name,m,b,q,p,sigma,_,K=row['params']
    final=row['history'][-1]
    for i,ray in enumerate('abc'):
        radius=final['r'][i]
        def gf(y):
            t=math.log1p(b*(2*math.exp(y)-q/radius)/radius**3)
            return radius**2*t/b-1,t
        y0=math.log(final['M'][i])
        c0=final['Mv'][i]/gf(y0)[0]
        # x=ln(v), y=ln(M). Hold r and (L/F0)exp(I) at their final values.
        def rhs(x,y): return [math.exp(x-y[0])*c0*gf(y[0])[0]]
        times=[math.log(9600),20,40,80,160,320]
        results=[]
        for tol in [1e-9,1e-12]:
            sol=solve_ivp(rhs,(times[0],times[-1]),[y0],method='DOP853',rtol=tol,atol=tol*.01,t_eval=times)
            if not sol.success: raise ArithmeticError(sol.message)
            checks=[]
            for x,y in zip(times,sol.y[0]):
                mass_slope=rhs(x,[y])[0]
                Fval,t=gf(y)
                dt=mass_slope*math.exp(y-t)*2*b/radius**3
                curvature_slope=p+dt*(2*radius**2/(b*Fval)-1)
                checks.append([x,mass_slope,curvature_slope,math.exp(y-x)/x/(c0*radius**2/b)])
            results.append(checks)
        obs[name+ray]=results
result=dict(roots=list(map(str,roots)),numerical=numerical,endpoint=obs)
payload=json.dumps(result,indent=2,allow_nan=False)
path.with_suffix('.json').write_text(payload+'\n')
print(payload)
