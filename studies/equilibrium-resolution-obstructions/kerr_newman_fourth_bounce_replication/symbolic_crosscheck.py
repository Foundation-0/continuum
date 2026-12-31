"""Independent optional CAS path. Requires SymPy and mpmath."""
import json
from pathlib import Path
import sympy as sy
from mpmath import mp
mp.dps=65
def check(x):
    if not x:
        raise ArithmeticError('symbolic cross-check')
t,u,m=sy.symbols('t u m')
I=sy.eye(2)
mat=lambda a,b,c:sy.Matrix([[a,b],[b,c]])
g=mat(4,0,1)+t*mat(1,-1,0)
M=mat(8,2,5)+t*mat(1,1,2)
B=M-mat(3,1,2)
x=(B*g.inv()).applyfunc(sy.cancel)
w=x+I
def values(z):
    return [str(sy.cancel(z.diff(t,k).subs(t,0))) for k in [1,2]]
res={}
for name,y in [('X',x),('W',w)]:
    res[name]=values(sy.log(y.det()))
    a=y.inv()*y.diff(t)
    check(res[name]==[str(sy.simplify(z.subs(t,0))) for z in (a.trace(),a.diff(t).trace())])
check(res['X']==['15/28','69/784'] and res['W']==['69/140','4689/19600'])
H=w.inv()
check((H*w-I).applyfunc(sy.cancel)==sy.zeros(2))
res['gap']=values((I-H-(H-I)*x).trace())
check(res['gap']==['39/16','93/32'])
# Separate mixed directions with moving metric and pencil.
gu=g+u*mat(1,1,1)
bu=B+u*mat(1,-1,0)
y=bu*gu.inv()+I
y0=lambda v:v.subs({t:0,u:0})
mixed=y0(sy.diff(sy.log(y.det()),t,u))
P=y0(y).inv()
check(mixed==(P*y0(y.diff(t,u))-P*y0(y.diff(t))*P*y0(y.diff(u))).trace())
res['mixed']=str(mixed)
# Indefinite Jordan direction, direct local logarithm expansion.
N=m*sy.Matrix([[1,1],[-1,-1]])
V=sy.Matrix([[2,-1],[1,3]])
J=N+t*V
Z=sum(((-1)**(k-1)*J**k/k for k in range(1,6)),sy.zeros(2))
check(sy.simplify(Z.diff(t).subs(t,0)-V+(N*V+V*N)/2-N*V*N/3)==sy.zeros(2))
check(sy.simplify(Z.trace().diff(t,2).subs(t,0)+((I-N)*V*(I-N)*V).trace())==0)
# Direct metric curvature computation for two Killing fields.
r=sy.Function('r')(t)
metric=sy.diag(1,sy.exp(2*r),sy.exp(-2*r))
coords=t,u,m
G=metric.inv()
def gamma(i,j,k):
    return G[i,i]*(metric[i,j].diff(coords[k])+metric[i,k].diff(coords[j])-metric[j,k].diff(coords[i]))/2
def ric(j):
    return sy.simplify(G[j,j]*sum(gamma(i,j,j).diff(coords[i])-gamma(i,i,j).diff(coords[j])+
            sum(gamma(i,i,k)*gamma(k,j,j)-gamma(i,j,k)*gamma(k,i,j) for k in range(3)) for i in range(3)))
check([ric(j) for j in range(3)]==[-2*r.diff(t)**2,-r.diff(t,2),r.diff(t,2)])
# Kerr-Newman coefficient from angular quadrature only.
z=sy.Symbol('z',positive=True)
f=z*(3+z*z)/((1+z*z)*(3-z*z))-sy.atan(z)
check(sy.factor(f.diff(z)-16*z**4/((1+z*z)**2*(3-z*z)**2))==0)
def c1(a,Q):
    d=mp.sqrt(1-a*a-Q*Q)
    r=1-d
    A=r*r+a*a
    def density(x):
        H=r*r+a*a*x*x
        return d*(2*r+d*a*a*(1-x*x)/A)/(2*H*A)-a**4*x*x*(1-x*x)/(2*H**3)
    return mp.quad(density,[0,1])
root=mp.findroot(lambda a:c1(a,0),(mp.mpf('0.996'),mp.mpf('0.9965')))
check(abs(root-mp.mpf('0.99621677'))<mp.mpf('1e-8'))
res['root']=mp.nstr(root,40)
res['c1']=[mp.nstr(c1(mp.mpf(a),mp.mpf(q)),32) for a,q in [('0.999','0'),('0.9','0.4355')]]
res['L']=mp.nstr((mp.cos(mp.pi/4)/mp.cos(mp.pi/20))**(mp.mpf(4)/3),40)
res['mid']=mp.nstr((mp.cos(3*mp.pi/10)/mp.cos(mp.pi/5))**(mp.mpf(4)/3),40)
res['nu']=[mp.nstr(-i/mp.log(10),16) for i in [37,66,269,502,509,621,863]]
print(json.dumps(res,indent=2,sort_keys=True))
