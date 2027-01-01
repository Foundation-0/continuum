"""Exact rational projection and pushforward. Natural log KL evaluated separately."""
import json, math, random
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import mpmath as mp
import numpy as np

seed=104102
rng=random.Random(seed)
def partition_average(law,keys):
    groups=defaultdict(list)
    for i,key in enumerate(keys): groups[key].append(i)
    output=[None]*len(law)
    for block in groups.values():
        value=sum(law[i] for i in block)/len(block)
        for i in block: output[i]=value
    return output
def kl(a,b):
    return math.fsum(float(x)*math.log(float(x/y)) for x,y in zip(a,b) if x)
def draw(style,trial):
    k=rng.randint(2,6)
    width=rng.randint(3,8)
    n=k*width
    block=[i//width for i in range(n)]
    destinations=list(range(n))
    rng.shuffle(destinations)
    if style.startswith('random'):
        block=list(range(k))+rng.choices(range(k),k=n-k)
        rng.shuffle(block)
    if style=='random_map': destinations=rng.choices(range(n),k=n)
    if style=='cyclic': destinations=[(i+1)%n for i in range(n)]
    if style=='lumpable': destinations=[((i//width+1)%k)*width+rng.randrange(width) for i in range(n)]
    if style=='transposed':
        width=k
        n=k*k
        block=[i//k for i in range(n)]
        destinations=[(i%k)*k+i//k for i in range(n)]
    if style=='random_kernel':
        rows=[rng.choices(range(n),k=12) for i in range(n)]
    elif style=='structured_kernel':
        rows=[[i]*9+[(i+1)%n]*3 for i in range(n)]
    else: rows=[[j] for j in destinations]
    raw=[rng.randrange(1,100) for i in range(n)]
    if trial%10==0:
        raw=[0]*n
        raw[rng.randrange(n)]=1
    if trial%10==1: raw=[int(i%3==1)*rng.randrange(1,100) for i in range(n)]
    total=sum(raw)
    return block,rows,[F(x,total) for x in raw]
def experiment(block,rows,law):
    k=max(block)+1
    # Rows list equiprobable fine destinations, repeats allowed.
    def push(values):
        out=[F(0)]*len(values)
        for mass,row in zip(values,rows):
            for target in row: out[target]+=mass/len(row)
        return [sum(out[i] for i,label in enumerate(block) if label==j) for j in range(k)]
    def profile(row):
        return tuple(F(sum(block[y]==i for y in row),len(row)) for i in range(k))
    key=[(a,profile(row)) for a,row in zip(block,rows)]
    base=partition_average(law,block)
    fine=partition_average(law,key)
    observed=push(law)
    guess=push(base)
    err=[a-b for a,b in zip(observed,guess)]
    if err!=push([a-b for a,b in zip(fine,base)]) or partition_average(fine,block)!=base:
        raise ArithmeticError('projection')
    norm=float(sum(map(abs,err)))
    full=kl(law,base)
    refined=kl(fine,base)
    visible=kl(observed,guess)
    residual=abs(full-refined-kl(law,fine))
    if max(residual,norm**2/2-visible,visible-refined,refined-full)>2e-14:
        raise ArithmeticError((norm,visible,refined,full))
    return [refined/full if law!=base else None,norm/math.sqrt(2*refined) if fine!=base else None,
            residual,visible,refined,full]
record={}
summary={}
for style in ['random_permutation','random_map','cyclic','lumpable','transposed','random_kernel','structured_kernel']:
    rows=[experiment(*draw(style,i)) for i in range(300)]
    record[style]=rows
    ratios=[r[0] for r in rows if r[0] is not None]
    sharp=[r[1] for r in rows if r[1] is not None]
    summary[style]=dict(count=len(ratios),mean=float(np.mean(ratios)),quantiles=np.quantile(ratios,[0,.1,.5,.9,1]).tolist(),
                        sharp_max=max(sharp,default=None),max_residual=max(r[2] for r in rows))
mp.mp.dps=100
sharpness={}
for exponent in [1,2,4,8,16,25]:
    delta=mp.mpf(10)**(-exponent)
    divergence=sum((mp.mpf('.5')+t)*mp.log1p(2*t) for t in [delta,-delta])
    value=2*delta/mp.sqrt(2*divergence)
    if not 0<value<1: raise ArithmeticError('sharpness')
    sharpness[exponent]=[mp.nstr(value,48),mp.nstr(1-value,24)]
# Same support is insufficient for stochastic inputs. Two rows, same destinations.
bad=[[0,0,0,2],[0,2,2,2],[2,2,2,2]]
counter=experiment([0,0,1],bad,[F(1),F(0),F(0)])
out=dict(seed=seed,rows=record,summary=summary,sharpness=sharpness,profile_counter_control=counter)
Path(__file__).with_suffix('.json').write_text(json.dumps(out,separators=(',',':'),allow_nan=False)+'\n')
print(json.dumps([summary,sharpness,counter],indent=2))
