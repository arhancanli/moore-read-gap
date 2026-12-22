#!/usr/bin/env python3
"""coverage and table from the logs of both verifiers.  table.py name1,name2,..   (certificates ../cert/NAME.json.gz, logs ../verA_NAME.log, ../verB_NAME.log)
demands: RESULT VERIFIED in both logs, the SHA-256 printed by both equal to that of the file, same blocks and dimensions in A and B, every integer Q >= 2 covered (exact fractions)."""
import re,os,sys,hashlib
from fractions import Fraction
from math import floor
here=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'); good={}; prob=[]; prog={'A':set(),'B':set()}
for c in sys.argv[1].split(','):
    f=os.path.join(here,'cert',c+'.json.gz'); h=hashlib.sha256(open(f,'rb').read()).hexdigest(); R={}
    for x in 'AB':
        lf=os.path.join(here,f'ver{x}_{c}.log')
        if not os.path.exists(lf): prob.append(f'{c}: no log {x}'); continue
        T=open(lf).read(); m=re.search(rf'^{x} sha256 certificate (\w+) programs (\w+ \w+)',T,re.M)
        if not m or m[1]!=h: prob.append(f'{c}: hash {x}')
        else: prog[x].add(m[2])
        if not re.search(rf'^RESULT {x} \S+ +VERIFIED blocks \d+ bad \[\]',T,re.M): prob.append(f'{c}: {x} not VERIFIED')
        for l in T.splitlines():
            m=re.match(rf'{x} (?:point Q=(\d+)|segment \d+ u in \[([\d/]+),([\d/]+)\]) (\w+) g>=(\S+) F3=(\S+) theta=(\S+) dims (\S+)',l)
            if m: R.setdefault(('Q',int(m[1])) if m[1] else ('S',Fraction(m[2]),Fraction(m[3])),{})[x]=(m[4],m[5],m[6],m[7],m[8])
    for k,v in R.items():
        if set(v)!={'A','B'} or v['A'][0]!='ok' or v['B'][0]!='ok': prob.append(f'{c}: {k} not accepted by both'); continue
        if v['A'][3:]!=v['B'][3:]: prob.append(f'{c}: {k} theta or dimensions differ'); continue
        g=min(Fraction(v[x][1]) for x in 'AB'); f3=max(Fraction(v[x][2]) for x in 'AB'); th=Fraction(v['A'][3])
        if g<Fraction(1,20) or not f3<th: prob.append(f'{c}: {k} printed bounds'); continue
        good[k]=max(good.get(k,(0,))[0],g),f3,th,c
print('problems:',prob); print('program hashes',prog)
seg=sorted((k[1],k[2]) for k in good if k[0]=='S'); pts={k[1] for k in good if k[0]=='Q'}
u=Fraction(0); used=[]                       # chain of segments from 0 upwards with touching end points
while True:
    n=[b for a,b in seg if a<=u<b]
    if not n: break
    u=max(n)
cov=lambda Q: Q in pts or any(a<=Fraction(1,Q)<=b for a,b in seg)
print('segments cover [0,%s] without a hole'%u if u>0 else 'NO SEGMENT STARTS AT 0'); Qm=floor(1/u) if u else 100000
miss=[Q for Q in range(2,max(Qm,20000)+1) if not cov(Q)]; print('integers Q >= 2 not covered:',miss[:20],'(all Q >= %s are in the chain)'%(-(-u.denominator//u.numerator)) if u else 'infinitely many')
best={}
for Q in range(2,400):
    v=[good['Q',Q][0]] if Q in pts else []; v+=[good['S',a,b][0] for a,b in seg if a<=Fraction(1,Q)<=b]
    if v: best[Q]=max(v)
print('points: '+', '.join(f'{Q}: {float(best[Q]):.4f}' for Q in sorted(best) if Q in pts))
for a,b in seg: g,f3,th,c=good['S',a,b]; print(f'segment [{a},{b}] g>={float(g):.5f} f3<={float(f3):.5f} theta {th} ({c})')
print('RESULT table', 'COMPLETE: every Q >= 1, smallest g %.5f'%float(min(v[0] for v in good.values())) if not prob and not miss and u>0 else 'INCOMPLETE')
