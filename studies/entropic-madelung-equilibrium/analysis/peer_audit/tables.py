"""Convergence and falsification ledger for reported observables."""
import json, math
from pathlib import Path
from collections import defaultdict
here=Path(__file__).resolve().parent
def read(name): return json.loads((here/(name+'.json')).read_text())
cases=defaultdict(dict)
for row in read('horizon'):
    cases[row['case']][row['solver'],row['n']]=row
ref={t['case']:t for t in read('refine')}
if len(cases)!=31 or len(ref)!=8: raise ValueError('missing cases')
def values(row,i,index=-1):
    name,m,b,q,P,s,g,K=row['params']
    a=row['history'][index-1]
    z=row['history'][index]
    step=math.log(z['v']/a['v'])
    dt=(z['v']-a['v'])*row['kap']
    if s==0:
        return dict(mu=z['Mv'][i]/row['mu'],W=(z['logW'][i]-a['logW'][i])/dt,
                    R=(z['logR'][i]-a['logR'][i])/dt)
    return dict(M=math.log(z['M'][i]/a['M'][i])/step,R=(z['logR'][i]-a['logR'][i])/step)
def compare(nums):
    a,b,c=nums
    dif=b-c
    order=None
    if (a-b)*dif>0 and min(abs(a-b),abs(dif))>2e-13*max(1,abs(c)):
        order=math.log2((a-b)/dif)
    return dict(grid=nums,p=order,richardson=c-dif/15)
led=[]
for case,runs in cases.items():
    row=runs['DOP853',80]
    name,m,b,q,P,s,g,K=row['params']
    for i,ray in enumerate('abc'):
        c=(row['rm']/row['history'][-1]['r'][i])**3
        if s==0:
            target={'mu':1-g,'W':-c*(1-g),'R':g-c*(1-g)} if g<1 else {'mu':0,'W':0,'R':2-g}
        elif s<0: target={'M':1,'R':P+s-1}
        else: target={'M':1/s,'R':P+2/s-3}
        for key,goal in target.items():
            record=dict(case=name,ray=ray,quantity=key,target=goal,c=c)
            for method in ['RK4','DOP853']:
                record[method]=compare([values(runs[method,n],i)[key] for n in [20,40,80]])
            fine=record['DOP853']['grid'][-1]
            cross=values(ref[case],i)[key] if case in ref else None
            bar=max(abs(record[method]['grid'][j]-fine) for method in ['RK4','DOP853'] for j in [1,2])
            bar=max(bar,abs(fine-cross) if cross is not None else 0.)
            record.update(cross=cross,spread=bar,delta=fine-goal)
            if not g:
                record['earlier']=[values(row,i,j)[key] for j in [7,9,11,13]]
            led.append(record)
def pick(label):
    if label=='log': return [r for r in led if 'log' in r['case']]
    return [r for r in led if r['case'].startswith('exp')] if label=='exp' else [r for r in led if r['case'][1]==label]
stats={}
for kind in ['log','s','n','exp']:
    group=pick(kind)
    for key in ['M','R','mu','W']:
        rr=[r for r in group if r['quantity']==key]
        if not rr: continue
        stats[kind+'_'+key]=[max(r['spread'] for r in rr),max(abs(r['delta']) for r in rr),
                            max(abs(r['delta']) for r in rr if r['case'] not in ['As1','Bs1','exp1'])]
if max(row['spread'] for row in led)>1e-3: raise ArithmeticError('large spread')
def residuals(data):
    return dict(geometry=max(h['F_error'] for r in data for h in r['history']),
                global_M=max(h['mass_error'] for r in data for h in r['history']),
                final_M=max(a[0] for r in data for a in r['history'][-1]['constraint_M_relative_r_absolute']),
                final_r=max(a[1] for r in data for a in r['history'][-1]['constraint_M_relative_r_absolute']))
res={str(n):residuals([runs['DOP853',n] for runs in cases.values()]) for n in [20,40,80]}
res['higher']=residuals(list(ref.values()))
out=dict(statistics=stats,residuals=res,ledger=led)
(here/'tables.json').write_text(json.dumps(out,allow_nan=False,indent=1)+'\n')
print(json.dumps([stats,res],indent=1))
def fmt(z): return '·' if z is None else f'{z:.12g}'
lines=['## Appendix A. Complete grid ledger','','The quantity μ denotes Mᵥ divided by the power-tail limit. W and R for log and exponential cases are secant rates of ln w and ln R_VV in units of κ. Other M and R entries are logarithmic exponents. All rates use the last interval. Columns 20, 40 and 80 give values at dx = 0.05, 0.025 and 0.0125. The first triple uses RK4, the second DOP853. Orders below the difference floor or with a reversal are marked ·. X₄ is the formal fourth-order extrapolation of DOP853 in space. Higher uses the alternate quadrature. Δ is the fine DOP853 value minus target. Spread is the empirical error estimate defined in N1.','','|Case|Ray|Qty|RK20|RK40|RK80|p RK|D20|D40|D80|p D|X₄|Higher|Spread|Target|Δ|','|---|---|---|'+'---:|'*13]
for r in led:
    fields=[r['case'],r['ray'],r['quantity']]
    for method in ['RK4','DOP853']:
        series=r[method]
        fields.extend(map(fmt,series['grid']))
        fields.append('·' if series['p'] is None else f"{series['p']:.2f}")
    fields+=list(map(fmt,[r['DOP853']['richardson'],r['cross'],r['spread'],r['target'],r['delta']]))
    lines.append('|'+'|'.join(fields)+'|')
lines+=['','## Appendix B. Finite-time drift','','Fine-grid DOP853 with the same units as Appendix A. Columns give the upper endpoint of each secant, starting at 0.8 times that endpoint. μ uses the endpoint directly.','','|Case|Ray|Qty|600|1200|2400|4800|9600|Target|','|---|---|---|---:|---:|---:|---:|---:|---:|']
for r in led:
    if 'earlier' in r:
        lines.append('|'+'|'.join([r['case'],r['ray'],r['quantity']]+list(map(fmt,r['earlier']+[r['DOP853']['grid'][-1],r['target']])))+'|')
(here/'grid.md').write_text('\n'.join(lines)+'\n')
