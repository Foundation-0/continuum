"""Vacuum and matrix identities using local variations and curvature components."""
from pathlib import Path
import json
import sympy as s
import mpmath as mp

proof={}
def check(name,expr):
    value=s.simplify(expr)
    if value!=0: raise ValueError((name,value))
    proof[name]='0'

b,H,N,h=s.symbols('beta H N h',positive=True)
v,j,d,Np,eps,t,omega,x,cc=s.symbols('v j d Np epsilon t omega x chi')
# Bianchi I with no spatial derivatives. Connections from g_ii=a_i^2, g_00=-N^2.
# gamma^0_ii=a_i^2 h_i/N^2, gamma^i_0i=h_i, gamma^0_00=N'/N.
def ricci(rates,slopes):
    theta=sum(rates)
    spatial=[(a+u*(theta-Np/N))/N**2 for u,a in zip(rates,slopes)]
    temporal=(sum(slopes)+sum(u**2 for u in rates)-theta*Np/N)/N**2
    return [temporal,*spatial]
def logact(ev):
    return -sum(s.log(1-b*z) for z in ev)/b
# First vary the lapse. Background volume derivative is 3h.
background={N:1,Np:0,h:H,v:0,j:0}
ev=ricci([h]*3,[v]*3)
results={}
for name,blocks,degree in [('Ricci',ev,1),('scalar',[sum(ev)],3)]:
    lag=N*logact(blocks)
    mom=lag.diff(Np)
    eom=lag.diff(N)-3*h*mom-v*mom.diff(h)-j*mom.diff(v)
    coef=[s.factor(eom.diff(z).subs(background)) for z in (h,v,j)]
    X=b*blocks[0].subs(background)
    res=eom.subs(background)
    check(name+' vacuum',res*b-len(blocks)*(-s.log(1-X)-X/(2*(1-X))))
    check(name+' friction',coef[1]/coef[2]-3*H)
    check(name+' mass',coef[0]/coef[2]-(1-2*X)/(degree*b))
    results[name]=[str(z) for z in coef]
# TT shear with fixed determinant. v=u', j=u''. Weighted total derivative.
eigen=ricci([H+eps*v,H-eps*v,H],[eps*j,-eps*j,0])
action=logact(eigen).subs({N:1,Np:0})
quad=s.factor(action.diff(eps,2).subs(eps,0)/2)
w=1-3*b*H**2
check('TT quadratic density',quad-2*v**2/w-b*(j+3*H*v)**2/w**2)
def adj(expr):
    return 3*H*expr+j*expr.diff(v)+d*expr.diff(j)+omega*expr.diff(d)
EL=adj(adj(quad.diff(j)))-adj(quad.diff(v))
z=s.symbols('z')
poly=s.factor(EL.subs({v:z,j:z**2,d:z**3,omega:z**4}))
mode=z*(z+3*H)
check('TT variation',poly-2*b/w**2*mode*(mode-2*w/b))
# Flat Hessian for an arbitrary diagonal spatial perturbation with logarithmic rates.
u=s.symbols('u:3')
weights=s.symbols('w:3')
def flat(amps):
    R=ricci([eps*c*z for c in amps],[eps*c*z**2 for c in amps])
    R=[i.subs({N:1,Np:0}) for i in R]
    # double-sum eigenvalues = twice sectional curvatures
    K=[2*(eps*c*z**2+eps**2*c**2*z**2) for c in amps]+[2*eps**2*amps[i]*amps[j]*z**2 for i in range(3) for j in range(i)]
    density=sum(a*logact(e) for a,e in zip(weights,[[sum(R)],R,K]))
    # coefficient of opposite frequency pair, replacing volume*acceleration by parts
    return s.expand(density.diff(eps,2).subs(eps,0)/2-2*sum(weights)*sum(amps)**2*z**2)
a0,a1,a2=weights
check('weighted TT',flat([1,-1,0])-2*sum(weights)*z**2-b*(a1+4*a2)*z**4)
check('weighted trace',flat([1,1,1])+6*sum(weights)*z**2-6*b*(3*a0+a1+a2)*z**4)
curve=-2*s.log(1-x)-x/(1-x)
check('fold',curve.diff(x)-(1-2*x)/(1-x)**2)
potential=(s.exp(cc)-1-cc)*s.exp(-2*cc)/(2*b)
check('potential derivative',2*b*s.exp(2*cc)*potential.diff(cc)-(1+2*cc-s.exp(cc)))
mp.mp.dps=90
root=mp.findroot(lambda X:-2*mp.log1p(-X)-X/(1-X),(.69,.74))
other=1+1/(2*mp.lambertw(-1/(2*mp.sqrt(mp.e)),-1))
if abs(root-other)>mp.mpf('1e-80'): raise ArithmeticError('root')
numbers={key:mp.nstr(value,50) for key,value in dict(x=root,w=1-root,ricci=1-2*root,scalar=(1-2*root)/3,spin2=-2*(1-root),merge=2*mp.log(2)-1).items()}
# Palatini metric derivative: covariant variation inside aG + C with fixed C.
a,W,alpha,m,field=s.symbols('a W alpha m phi',positive=True)
bare=s.symbols('Lambda')
D=1-2*s.log(W)-b*bare
A=W*D
V=(A-W)*W/b
check('Einstein frame force',V.diff(W)/A.diff(W)-2*W/b)
check('scalar mass force',s.diff(1+alpha*m**2*field**2,field)*2*W/alpha-4*m**2*field*W)
check('fold condition',A.diff(W)-D+2)
check('massless branch',(W*D-1).subs({bare:curve/b}).subs(W,1-x))
# Non-diagonal Lorentz example for density and all ten metric directions.
g=s.diag(-2,1,2,3)
G=s.Matrix([[-3,1,0,0],[1,3,1,0],[0,1,4,0],[0,0,0,5]])
det=(G*g.inv()).det()
q=G/s.sqrt(det)
check('connection density',
      (s.sqrt(-q.det())*q.inv()-s.sqrt(-g.det())*G.inv()).norm())
for i in range(4):
    for k in range(i,4):
        E=s.zeros(4)
        E[i,k]=E[k,i]=1
        metric=g+eps*E
        ratio=(G+eps*a*E).det()/metric.det()
        lag=s.sqrt(-metric.det())*(-s.log(ratio)-2*b*bare)
        predicted=((1-s.log(det)/2-b*bare)*g.inv()-a*G.inv())*E
        check('metric direction '+str(i)+str(k),lag.diff(eps).subs(eps,0)/s.sqrt(-g.det())-s.trace(predicted))
# Curvature operator from a general diagonal base. Coordinates t,x,theta,phi.
th,ph=s.symbols('theta phi')
coords=(t,x,th,ph)
U,B,R=[s.Function(n)(t,x) for n in ('U','B','R')]
from functools import cache
def sectors(diag):
    @cache
    def c(i,j,k):
        return (int(i==k)*diag[i].diff(coords[j])+int(i==j)*diag[i].diff(coords[k])-int(j==k)*diag[j].diff(coords[i]))/(2*diag[i])
    def cur(i,j,k,l):
        return s.trigsimp(s.simplify((c(i,l,j).diff(coords[k])-c(i,k,j).diff(coords[l])+
             sum(c(i,k,n)*c(n,l,j)-c(i,l,n)*c(n,k,j) for n in range(4)))/diag[j]))
    return cur
general=sectors([-U**2,B**2,R**2,R**2*s.sin(th)**2])
check('sphere curvature',general(2,3,2,3)-(1+R.diff(t)**2/U**2-R.diff(x)**2/B**2)/R**2)
for i,jj in [(0,1),(0,2),(0,3),(1,2),(1,3)]:
    check('sphere mixing '+str(i)+str(jj),general(i,jj,2,3))
f=s.Function('f')(x)
static=sectors([-f,1/f,x**2,x**2*s.sin(th)**2])
Y,M=s.symbols('Y M',positive=True)
repair=1+x**2*(s.exp(-2*b*M/x**3)-1)/b
for i,jj,Q in [(0,1,1+9*Y**2/2),(0,2,1+3*Y/2),(1,2,1+3*Y/2),(2,3,s.S.One)]:
    curvature=static(i,jj,i,jj)
    val=(1-b*curvature.subs(f,repair).doit()).subs(M,Y*x**3/(2*b))
    check('sector '+str(i)+str(jj),val-Q*s.exp(-Y))
peak=1+s.sqrt(7)/3
numbers['wall_peak']=str(s.N((1+9*peak**2/2)*s.exp(-peak),20))
# Positive-r cubic roots, and local orientation on the (r, Im z) plane.
rho=s.symbols('rho',positive=True)
arg=s.symbols('arg')
check('ring factorization',arg**3-rho**3-(arg-rho)*(arg**2+rho*arg+rho**2))
check('ring local simple zero',(1-rho**3/arg**3).diff(arg).subs(arg,rho)-3/rho)
check('other sector',arg**3+rho**3-(arg+rho)*(arg**2-rho*arg+rho**2))
eta=s.diag(-1,1)
rot=s.Matrix([[s.cos(t),-s.sin(t)],[s.sin(t),s.cos(t)]])
check('Lorentz self adjoint',(rot.T*eta-eta*rot).norm())
check('unit determinant',rot.det()-1)
check('rotation trace',s.trace(rot)-2*s.cos(t))
check('unbounded family determinant',s.diag(1,1).det()-s.Matrix([[-W,1],[-1,-W]]).det()/(1+W**2))
out=dict(zeros=proof,values=numbers,lapse_coefficients=results,TT_density=str(quad),TT_characteristic=str(poly),palatini=str(A))
payload=json.dumps(out,allow_nan=False,indent=2)
Path(__file__).with_suffix('.json').write_text(payload+'\n')
print(payload)
