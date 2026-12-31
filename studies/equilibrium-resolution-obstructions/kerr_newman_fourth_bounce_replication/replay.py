"""Reintegrate one or more recorded experiments into a new directory, CPU only."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
os.environ.update(CUDA_VISIBLE_DEVICES="",PYTHONDONTWRITEBYTECODE="1")
# case label, Q, a, wall, n, arithmetic, step multiplier, endpoint, tuning
def experiments():
    jobs={}
    def add(key,q,j,e,grids,fast=False,step="1",end="0.9",param=None):
        for n in grids:
            args=[str(n),q,j,e,step,end]
            if param:
                args.append(param)
            jobs[key+"_"+str(n)]=dict(args=args,precision="binary64" if fast else "long double")
    add("A","0.9","0.1","30",[224,384,512,640,800])
    add("half","0.9","0.1","30",[480,640],True,"0.5")
    add("direct","0.9","0.1","100",[416,560,704],True,param="-0.8")
    for name,q,a in [("A","0.9","0.1"),("C","0.2","0.9"),("D","0","0.9")]:
        if name!="A":
            add(name+"1",q,a,"1",[384,512,640,768])
            add(name+"031",q,a,"0.31",[448,608],end="1.9")
        add(name+("1" if name=="A" else "03"),q,a,"1" if name=="A" else "0.3",[384,448,512,608],end="1.9")
    for key,q,j,e in [("A100","0.9","0.1","100"),("B300","0.5","0.5","300"),("B","0.5","0.5","100"),
                      ("B30","0.5","0.5","30"),("C30","0.2","0.9","30"),("C","0.2","0.9","100"),
                      ("K30","0","0.6","30"),("K100","0","0.6","100")]:
        add(key,q,j,e,[480],end="-0.0001")
        if key in {"B","B30","K30"}:
            add(key,q,j,e,[672],end="-0.0001")
        else:
            add(key,q,j,e,[576,768],end="-0.0001",param="-0.45")
            add(key,q,j,e,[960,1280],True,"0.8","-0.000001","-0.45")
    add("wave","0.5","0.5","100",[768,1024],True,"0.8","-1e-15","-0.45")
    add("K30","0","0.6","30",[1280,1600],True,"0.8","-0.0001","-0.45")
    add("C","0.2","0.9","100",[1536,1792],True,"0.65","-0.0001","-0.4")
    add("early","0","0.999","1e6",[96,144],False,"0.35","0","6.23")
    add("limit1","0","0.999","1e14",[96,144],False,"0.15","0","6.2876")
    add("limit2","0.4355","0.9","1e14",[96,144],False,"0.15","0","4.6482")
    return jobs

def main():
    jobs=experiments()
    ap=argparse.ArgumentParser()
    ap.add_argument('cases',nargs='*',default=['C03_448'])
    ap.add_argument('--out',type=Path,default=Path("repeat"))
    args=ap.parse_args()
    if args.cases==["list"]:
        print(json.dumps(jobs,indent=1))
        return
    surface=json.loads((ROOT/"surface.json").read_text())
    args.out.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        for key in (jobs if args.cases==["all"] else args.cases):
            job=jobs[key]
            p=Path(folder)/job["precision"].replace(" ","_")
            if not p.exists():
                flags=["g++","-std=c++17","-O3","-march=native","-Wall","-o",str(p)]
                if job["precision"]=="binary64":
                    source=subprocess.check_output([sys.executable,"-I","-B",str(ROOT/"build_fast.py")])
                    subprocess.run(flags+["-fno-math-errno","-x","c++","-"],input=source,check=True)
                else:
                    subprocess.run(flags+[str(ROOT/"evolution.cpp")],check=True)
            cmd=job["args"]
            init="\n".join(surface[cmd[1]+","+cmd[2]])+"\n"
            result=subprocess.run([str(p)]+cmd,input=init,text=True,capture_output=True)
            (args.out/(key+".txt")).write_text(result.stdout)
            print(key,result.returncode,result.stdout.splitlines()[-1],flush=True)
            if result.returncode:
                print(result.stderr,file=sys.stderr)
                if not key.startswith("direct_"):
                    raise SystemExit(result.returncode)
if __name__=="__main__":
    main()
