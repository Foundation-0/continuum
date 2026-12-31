"""Maximal initial surface via strong-form cosine collocation. Optional mpmath."""
from mpmath import mp
import json
mp.dps=60
def surface(Q,a,n):
    Q,a=map(mp.mpf,(Q,a))
    angles=[(2*j+1)*mp.pi/(4*n) for j in range(n)]
    co=[[mp.cos(2*k*x) for k in range(n)] for x in angles]
    si=[[-2*k*mp.sin(2*k*x) for k in range(n)] for x in angles]
    cc=[[-4*k*k*t for k,t in enumerate(row)] for row in co]
    def equation(*b):
        f=[]
        for x,u,v,z in zip(angles,co,si,cc):
            r,y,w=(mp.fdot(b,row) for row in (u,v,z))
            c,s=mp.cos(x),mp.sin(x)
            D=1-Q**2-a*a-(r-1)**2
            H=r*r+(a*c)**2
            t=D-y*y
            f.append(r*t/H+1-r+w+c*y/s+y*((r*y-a*a*c*s)/H+y*(w+r-1)/t))
        return f
    sol=mp.findroot(equation,[1+(1-Q*Q-a*a)/2]+[0]*(n-1),tol=mp.mpf('1e-50'))
    return [mp.nstr(q,40) for q in sol]
if __name__=='__main__':
    data={}
    for Q,a in [('0.9','0.1'),('0.2','0.9'),('0','0.9'),('0.5','0.5'),('0','0.6'),('0.2','0.1'),('0.2','0.5'),('0','0.999'),('0.4355','0.9')]:
        data[Q+','+a]=surface(Q,a,28)
        print(Q,a,data[Q+','+a][::9],flush=True)
        with open('surface.json','w') as out:
            json.dump(data,out,indent=1)
