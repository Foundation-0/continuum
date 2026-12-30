"""Independent negative controls. No source overwrite, no digest fallback for semantics."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy
import sys

v=runpy.run_path(str(Path(__file__).with_name("verify_bounce4.py")))
need=v["need"]
names=[]
alive=[]

def attack(name,fn,reason):
    need(name not in names,"duplicate control")
    names.append(name)
    try:
        fn()
    except v["Rejected"] as err:
        need(str(err)==reason,"unrelated rejection "+str(err))
    else:
        alive.append(name)

def corrupt(source,derived,path):
    sample=deepcopy(source)
    tokens=path.split("/")
    obj=sample
    for t in tokens[:-1]:
        obj=obj[int(t) if type(obj)==list else t]
    k=int(tokens[-1]) if type(obj)==list else tokens[-1]
    old=obj[k]
    obj[k]=str(Q(old)+1) if "decision" not in path else old.translate(str.maketrans("PF","FP"))
    attack(path,lambda:v["compare"](sample,derived,"case"),"case/"+path)

def run():
    proof=v["load"]("witnesses.json")
    calc=v["exact"]()
    v["compare"](proof,calc,"baseline")
    def change(path):
        corrupt(proof,calc,path)
    for j in range(1,5):
        for field in ["X/2","V/0","acceleration/1","X_log/0","X_log/1","W_log/0","W_log/1",
                      "H/1","extra","extra_jet/0","extra_jet/1","commutator/2"]:
            change("operator/path"+str(j)+"/"+field)
    for j in range(3):
        for field in ["first/1","second/3","wrong/2","printed_slope","N/2"]:
            change(f"operator/jordan/{j}/"+field)
        change(f"operator/boundary/{j}/2")
        change(f"resolution/remap/{j}/1/0")
        change(f"resolution/remap/{j}/2/1")
        change(f"resolution/cap/{j}/2")
    for j in range(6):
        change(f"clock/axis/{j}/3")
        change(f"clock/kasner/{j}/1/2")
    for j in range(4):
        change(f"resolution/KL8/{j}")
    for key in ["operator/mixed","operator/indefinite/1/1","clock/L/0","clock/transverse/1",
                "clock/kerr/2","clock/tube/14/4","clock/exponents/2","resolution/moments/2"]:
        change(key)
    data=v["load"]("audit.json")
    calc=v["audit"]()
    v["compare"](data,calc,"baseline")
    for case in v["CASES"]:
        for field in ["T/7","T/13","decision","L","constraints/1"]:
            corrupt(data,calc,"pairs/"+case+"/fine/"+field)
    # Isolate the counting checks independently of content comparisons.
    a=v["tracefile"]("A_800")
    original=v["measures"](a,Q(30))["T"]
    for which,entry,new in [(1,0,".989"),(1,0,"1.011"),(2,1,".39"),(2,2,".45"),(2,3,"-.79"),
                            (3,4,"1.3"),(3,5,"1.22"),(3,6,".68"),(4,7,".01"),(5,8,"1.01"),
                            (5,9,"1.01"),(5,10,"1.01"),(6,11,str(original[12])),(7,13,".94999")]:
        x=original.copy()
        x[entry]=Q(new)
        target="P"*(which-1)+"F"+"P"*(7-which)
        need(v["verdict"](x)==target,"non-isolated gate")
        attack(f"threshold/{entry}/{new}",lambda:need(v["verdict"](x)=="PPPPPPP","decision"),"decision")
    for i,why in [(0,"window"),(1,"T4/T6"),(2,"T5 extrema"),(3,"T5 extrema"),(4,"T5 extrema"),
                  (6,"T4/T6"),(7,"window"),(8,"window"),(9,"window")]:
        sample=deepcopy(a)
        sample["tests"][i]=Q(0)
        attack("window/"+str(i),lambda:v["measures"](sample,Q(30)),why)
    for j in range(10):
        corrupt(data,calc,f"supplement/minima/{j}/1")
    # Mutate the actual rational operators in memory. Execute only our own
    # local source, with __main__ disabled and no filesystem changes.
    original_code=(v["ROOT"]/"verify_bounce4.py").read_text()
    for before,after,fn,reason in [
        ("-tr(mul(u,u))","+tr(mul(u,u))","operator_tests","metric Hessian"),
        ("a=scale(-2,mul(v,h","a=scale(-1,mul(v,h","operator_tests","metric Hessian"),
        ("scale(-1,mul(x,h))","scale(-1,mul(h,x))","operator_tests","metric Hessian"),
        ("H=inv(plus(I,x))","H=inv(x)","operator_tests","stationary"),
        ("scale(-1,mul(H, x))","scale(1,mul(H, x))","operator_tests","repaired"),
        ("Q((-1)**(j+1),j)","Q(1,j)","operator_tests","log derivative"),
        ("second=k*sum(","second=(k+1)*sum(","operator_tests","power trace"),
        ("return -tr(mul(inv(a),v","return tr(mul(inv(a),v","mixed","polarization"),
        ("tuple(Q(2,3)-y","tuple(Q(1,3)-y","geometry","Kasner"),
        ("drive,clock,background=Q(-2),Q(1,3)","drive,clock,background=Q(-2),Q(2,3)","geometry","twist"),
        ("R=(-2*l2,bend*j,-bend*j)","R=(-2*l2,bend*j,bend*j)","geometry","exact Hamiltonian"),
        ("return -J*x*(3-x*x)","return -J*x*(2-x*x)","resolution","flux"),
        ("Q(a*sum(y),b*sum(x))","Q(a,b)","resolution","KL"),
        ("coeff=[Q(4*m","coeff=[Q(3*m","resolution","quartic"),
        ("den-n*(4*z-4*z**3)","den-n*(4*z+4*z**3)","added_proofs","extremal derivative"),
        ("Q(1,101)","Q(1,100)","added_proofs","ratio gate"),
        ("K2=45*s*s*z*z","K2=45*s*s","added_proofs","wall loss"),
    ]:
        need(original_code.count(before)==1,"source location "+before)
        space={"__file__":v["__file__"],"__name__":"negative_control"}
        exec(compile(original_code.replace(before,after),"<operator control>","exec"),space)
        try:
            space[fn]()
        except space["Rejected"] as exc:
            need(str(exc)==reason,"source reason "+str(exc))
        else:
            alive.append(before)
        names.append("source/"+before+" -> "+after)
    sem=len(names)
    for txt in ['{"K":1,"K":2}','[0.1]','[NaN]','[Infinity]']:
        attack(txt,lambda:v["parse"](txt),"duplicate" if "K" in txt else "decimal literal")
    # Use a real clean manifest line before each class of integrity attack.
    fname="witnesses.json"
    h=v["digest"]((v["ROOT"]/fname).read_bytes())
    line=h+"  "+fname+"\n"
    test=lambda s:v["manifest"](s,{fname})
    test(line)
    for kind,bad,why in [("deleted","","count"),("duplicate",line+line,"count"),
                         ("traversal",line.replace(fname,"../"+fname),"syntax"),
                         ("newline",line.rstrip(),"syntax"),("spacing",line.replace("  "," "),"syntax"),
                         ("uppercase",h.upper()+line[64:],"syntax"),("forged","0"*64+line[64:],"digest")]:
        attack(kind,lambda:test(bad),"manifest "+why)
    need(sem>=80 and not alive,"survivors "+repr(alive))
    return dict(names=names,semantic=sem,integrity=len(names)-sem,killed=len(names),survivors=alive)

if __name__=="__main__":
    result=run()
    if sys.argv[1:]==["--json"]:
        print(json.dumps(result,indent=1))
    else:
        v["compare"](v["load"]("mutations.json"),result,"mutation list")
        print("PASS",result["semantic"],"semantic +",result["integrity"],"integrity =",result["killed"],"killed, 0 survivors")
