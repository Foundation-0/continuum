# Mutation test: each planted error must make its section of verify_entropic_madelung.py fail.
# Run: python -I -B mutation_test_entropic_madelung.py verify_entropic_madelung.py
import subprocess,sys,os,tempfile,concurrent.futures as cf
TMP=tempfile.mkdtemp()
src=open(sys.argv[1]).read(); py=sys.executable
M=[("aux","rep = sp.log(h.det()) + (-h + I - h * X).trace()","rep = sp.log(h.det()) + (-h + I + h * X).trace()"),
("aux","e**2 * X2.trace() / 2 + e**3","e**2 * X2.trace() / 3 + e**3"),
("cone","A = sp.diag(-1, -2)\n","A = sp.diag(-1, -1)\n"),
("cone","sp.cos(p), -sp.sin(p)]","sp.cos(p), sp.sin(p)]"),
("flrw","- sum(gi[l, s] * (DD(l, a, s, b) + DD(l, b, s, a)) for l, s in nz)","+ sum(gi[l, s] * (DD(l, a, s, b) + DD(l, b, s, a)) for l, s in nz)"),
("sph","- 2 / BE * sp.log(1 - BE * lam)","- 1 / BE * sp.log(1 - BE * lam)"),
("madelung","- 4 * m**2 * U","- m**2 * U"),
("madelung","nu = sp.Rational(1, 2)","nu = sp.Rational(1, 3)"),
("linear","f = -X1.trace() + (X1 * X1).trace() / 2","f = -X1.trace() - (X1 * X1).trace() / 2"),
("linear","BE**2 * sq2 / 2","BE**2 * sq2"),
("horizon","dr = -s * d0 / c1","dr = s * d0 / c1"),
("horizon","K = (r**2 + a**2) * E - a * n","K = (r**2 + a**2) * E + a * n"),
("kerr","2 * M * r * a**2 * s2 / S)","M * r * a**2 * s2 / S)"),
("kerr","v[r] - sp.I * v[a] * v[x])**3","v[r] - sp.I * v[a] * v[x])**2"),
("entropy","addlog(acc, p, p / q)","addlog(acc, p, q / p)"),
("entropy","(v * v for v in c) != sum((v - w)**2","(v * v for v in c) != 2 * sum((v - w)**2"),
("arrow","(2 * y - x) % N)","(2 * y + x) % N)"),
("arrow","+ Kq[t_] * Q","+ Kq[t_]"),
("current","if k < 2 else ((b - 1) % 3, 2)","if k < 3 else ((b - 1) % 3, 2)"),
("generic","[0, -p / m, p**2 / (m**2 * T)]","[0, p / m, p**2 / (m**2 * T)]"),
("squarefree","for p in (2, 3):","for p in (3,):")]
def run(i):
    s,a,b=M[i]
    if src.count(a)<1: return i,s,"NOT APPLIED"
    f=os.path.join(TMP,f"mut_{i}.py"); open(f,"w").write(src.replace(a,b,1))
    r=subprocess.run([py,"-I","-B",f,s],capture_output=True,text=True,timeout=100)
    os.remove(f); return i,s,("caught: "+(r.stderr.strip().splitlines() or ["?"])[-1][:90]) if r.returncode else "SURVIVED"
with cf.ThreadPoolExecutor(7) as ex: res=list(ex.map(run,range(len(M))))
for r in res: print(*r)
print("caught",sum(r[2].startswith("caught") for r in res),"of",len(M))
os.rmdir(TMP)
if not all(r[2].startswith("caught") for r in res): raise SystemExit(1)
