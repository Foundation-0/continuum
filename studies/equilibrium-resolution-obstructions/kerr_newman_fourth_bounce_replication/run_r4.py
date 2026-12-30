"""Reproduce parity. Default is read-only. --seal builds the local bundle."""
from pathlib import Path
import json
import os
import runpy
import subprocess
import sys

root=Path(__file__).resolve().parent
v=runpy.run_path(str(root/"verify_bounce4.py"))
env=dict(os.environ,CUDA_VISIBLE_DEVICES="",PYTHONDONTWRITEBYTECODE="1")
def write(name,value):
    (root/name).write_text(json.dumps(value,indent=1,sort_keys=True)+"\n")

def trial():
    rows=[]
    outputs=[]
    for flags in v["FLAGS"]:
        p=subprocess.run([sys.executable,*flags,"verify_bounce4.py"],cwd=root,env=env,capture_output=True)
        if p.returncode or p.stderr:
            raise RuntimeError((flags,p.returncode,p.stderr))
        rows.append(dict(flags=flags,exit=p.returncode,stderr_bytes=len(p.stderr),sha256=v["digest"](p.stdout)))
        outputs.append(p.stdout)
    v["need"](len(set(outputs))==1,"stdout differs")
    return dict(CUDA_VISIBLE_DEVICES="",PYTHONDONTWRITEBYTECODE="1",runs=rows,stdout=outputs[0].decode())

def seal(receipt):
    write("R4.json",receipt)
    lines=[v["digest"]((root/p).read_bytes())+"  "+p+"\n" for p in sorted(v["expected"]())]
    (root/"SHA256SUMS").write_text("".join(lines))

if __name__=="__main__":
    if sys.argv[1:]==["--seal"]:
        write("witnesses.json",v["exact"]())
        write("audit.json",v["audit"]())
        p=subprocess.check_output([sys.executable,"-I","-B","mutate_bounce4.py","--json"],cwd=root,env=env)
        write("mutations.json",json.loads(p))
        # Bootstrap the expected record locally, then seal actual measurements
        # and repeat against the final bytes. No self-hash cycle.
        s=v["verify_core"]()
        seed=[dict(flags=f,exit=0,stderr_bytes=0,sha256=v["digest"](s.encode())) for f in v["FLAGS"]]
        seal(dict(CUDA_VISIBLE_DEVICES="",PYTHONDONTWRITEBYTECODE="1",runs=seed,stdout=s))
        seal(trial())
    measured=trial()
    v["compare"](v["load"]("R4.json"),measured,"R4")
    print("3/3 equal, empty stderr,",measured["runs"][0]["sha256"])
