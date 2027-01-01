"""Local twist equations, charge test and independent inward transfer experiments."""
import math, json
from fractions import Fraction
from pathlib import Path
import sympy as sy
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar

checks=[]
def zero(label,expr):
    rem=sy.simplify(expr)
    if rem!=0: raise ArithmeticError((label,rem))
    checks.append(label)
r,t,x,v,Lam,z=sy.symbols('r t x v lambda z',real=True)
A,B,Z,G,J,D=[sy.Function(a)(r) for a in ('A','B','Z','Gtt','Gtr','Grr')]
U,V=[sy.Function(a)(t,r) for a in ('At','Ar')]
def el(lag,u):
    return sum(sy.diff(sy.diff(lag,u.diff(i)),i) for i in [t,r])-lag.diff(u)
# A/B>0 on either patch. Use positive density d and B=A/d^2.
d=sy.Function('density')(r)
metric=sy.diag(-A,1/B,r**2,r**2*(1-x*x))
jac=sy.eye(4)
jac[0,3]=v
tilt=(jac.T*metric*jac)[0,3]/metric[3,3]
S=1/(1-x*x)
zero('coordinate pullback',tilt+v*A*S/r**2)
zero('angular continuation',sy.diff((1-x**2)**2*S.diff(x),x)-2*(1-x**2)*S)
F=V.diff(t)-U.diff(r)
twoform=sy.Matrix([[0,F],[-F,0]])
inv=metric[:2,:2].inv()
kinetic=-d*Z*r**4*sum(a*b for a,b in zip(twoform,inv*twoform*inv))/4
lag=(kinetic-d*Lam*r**2*(G*U**2+2*J*U*V+D*V**2)/2).subs(B,A/d**2)
e1,e2=el(lag,U),el(lag,V)
P=Z*r**4/d
mixed=-A*G
rel={U:A/r**2,V:sy.S.Zero,Lam:-2}
zero('t EL, mixed index',e1.subs(rel).doit()-sy.diff(P*sy.diff(A/r**2,r),r)-2*d*mixed)
zero('r EL off diagonal',e2.subs(rel).doit()+2*d*J*A)
zero('general static At',e1.subs({U:A,V:sy.S.Zero}).doit()-sy.diff(P*A.diff(r),r)+Lam*d*r**2*mixed)
f,h,T,Q=[sy.Function(a)(r) for a in ('f','hp','Tp','Q')]
# Static metric with gtt=-f. Dualize by introducing the flux as an auxiliary.
dual=Q*F-Q**2/(2*h*r**4)-Lam*r**2*T*(-U**2/f+f*V**2)/2
zero('auxiliary EL',-dual.diff(Q)+F-Q/(h*r**4))
Ut=sy.solve(el(dual,U),U)[0]
zero('static elimination',el(dual,V).subs(V,0).doit())
zero('flux SL equation',(Lam*dual.diff(Q)).subs({U:Ut,V:sy.S.Zero}).doit()
     -sy.diff(f*Q.diff(r)/(T*r**2),r)+Lam*Q/(h*r**4))
m,b,q,sig=sy.symbols('m b q sig',positive=True)
H=(2*m*r-q)/r**4
zero('charged logarithmic derivative',1+sig*r*H.diff(r)/H-(1-sig*(3-q/(2*m*r-q))))
danger=-r*H.diff(r)
rc=8*q/(9*m)
zero('unique maximum derivative',danger.diff(r)-(16*q-18*m*r)/r**5)
factor=Fraction(6)*Fraction(9,8)**3-4*Fraction(9,8)**4
zero('threshold',danger.subs(r,rc)-sy.Rational(factor.numerator,factor.denominator)*m**4/q**3)
y=b*H
W=sy.exp(-y)
stat=1+r**2*(W-1)/b
zero('static integrated flux',r**4*sy.diff(stat/r**2,r)/W-(6*m-4*q/r-2*r/W))
zero('static T derivative',(W*sy.diff(r/W,r)).subs(q,0)-(1-3*y.subs(q,0)))
zero('spherical static reduction',-f.diff(r)/r-2*(1-f)/r**2-r*sy.diff((1-f)/r**2,r))
zero('monotonic T integral',sy.diff(-3*m/r**2,r)-6*m/r**3)
zero('bounded wall obstruction',sy.diff(3*r**sy.Rational(2,3)/2,r)-r**(-sy.Rational(1,3)))
a,p,K,L,w,Y=sy.symbols('a p K L w Y',positive=True)
gi=sy.Matrix([[0,-a/p],[-a/p,0]])
psi=(1-w)/b
box=-r*(2*psi-3*Y*w/b)
hess=sy.Matrix([[-K*w/r,-p*box/(2*a)],[-p*box/(2*a),-L*w/r]])
cone=gi/w+b/w**2*(2*(gi*hess*gi-gi*box)/r-2*psi*gi)
zero('null mixed coefficient',cone[0,1]/gi[0,1]-(1-3*Y)/w)
zero('null cone ratio',cone[0,0]*cone[1,1]/cone[0,1]**2-4*b**2*a**2*L*K/(p**2*r**4*(3*Y-1)**2))
# Analytically differentiated coefficients. Inward variables (Q,-P Q').
def coeff(r,ell,gr=False):
    y=1/r**3
    w=1 if gr else math.exp(-y)
    f=1-2/r if gr else 1+2*r*r*math.expm1(-y)
    return (1 if gr else 1-3*y)*r*r/(w*f),(ell**2+ell-2)*w/r**4
def transfer(ell,N):
    q,j=1.,0.
    step=.660/N
    for i in range(N):
        c,e=coeff(1.413-step*(i+.5),ell)
        if min(c,e)<=0: raise ValueError('sign')
        k=math.sqrt(c*e)
        C,S=math.cosh(step*k),math.sinh(step*k)/k
        q,j=C*q+S*c*j,C*j+S*e*q
    return math.log10(q)
def shoot(ell,method,tol,gr=False):
    def fun(x,state):
        c,e=coeff(1.413-x,ell,gr)
        value,j=state
        if method=='DOP853': return c*j,e-c*j*j
        return c*j,e*value
    init=[0.,0.] if method=='DOP853' else [1.,0.]
    sol=solve_ivp(fun,[0,.660],init,method=method,rtol=tol,atol=tol*.001,dense_output=True)
    if not sol.success: raise ArithmeticError(sol.message)
    if method=='DOP853': return sol.y[0,-1]/math.log(10)
    return math.log10(max(abs(sol.sol(np.linspace(0,.660,4097))[0])))
results={}
for ell,target in zip([5,10,20],[5.2,10.,19.3]):
    values=[transfer(ell,N) for N in [256,512,1024,2048,4096]]
    shots={method:[shoot(ell,method,tol) for tol in [1e-7,1e-10,1e-12]] for method in ['Radau','DOP853']}
    ext=(4*values[-1]-values[-2])/3
    order=math.log2((values[-3]-values[-2])/(values[-2]-values[-1]))
    results[ell]=dict(midpoint=values,order=order,extrap=ext,shots=shots,target=target)
    if abs(shots['Radau'][-1]-shots['DOP853'][-1])>1e-8: raise ArithmeticError('ODE mismatch')
critical=brentq(lambda y:2*math.expm1(y)-3*y,.1,1)
def mmin(y): return y/2/(-math.expm1(-y))**1.5
charged=lambda r: 1+5*r*r*math.expm1(-.2*(2*r-.81)/r**4)
roots=[brentq(charged,*br) for br in [(.5,1),(1,2)]]
scan=[]
for M,beta in [(1,.2),(1.5,.4),(.8,.12)]:
    for rel in [.99,1.,1.01]:
        Q2=(rel*float(factor)*beta*M**4)**(1/3)
        result=minimize_scalar(lambda r:1-beta*(6*M*r-4*Q2)/r**4,bounds=(.2*Q2/M,3*Q2/M),method='bounded',options={'xatol':1e-13})
        if abs(result.fun-(1-1/rel))>1e-11: raise ArithmeticError('charge')
        scan.append([M,beta,rel,Q2,result.x,result.fun])
out=dict(symbolic=checks,modes=results,gr20=shoot(20,'Radau',1e-11,True),ycrit=critical,mcrit=mmin(critical),mbad=mmin(1/3),
         charge=str(factor),scan=scan,horizons=roots,local_mass=roots[0]**3/1.2+.54/roots[0],minimum=1-.2*float(factor)/.9**6)
payload=json.dumps(out,indent=2,allow_nan=False)
Path(__file__).with_suffix('.json').write_text(payload+'\n')
print(payload)
