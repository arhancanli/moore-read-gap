#!/usr/bin/env python3
"""negative controls: nine changed certificates and one changed formula; both programs must refuse every one.  usage: controls.py cert.json.gz cert_Lonly.json.gz"""
import sys,json,gzip,copy,subprocess,os,tempfile
C=json.load(gzip.open(sys.argv[1],'rt')); here=os.path.dirname(os.path.abspath(__file__)); py=sys.executable; tmp=tempfile.mkdtemp()
def run(name,c,extra=[]):
    f=os.path.join(tmp,'c.json.gz'); h=gzip.open(f,'wt'); json.dump(c,h); h.close(); res=[]
    for prog in ('progA.py','progB.py'):
        out=subprocess.run([py,'-I',os.path.join(here,prog),f]+extra,capture_output=True,text=True); l=[x for x in (out.stdout+out.stderr).split('\n') if x.startswith('RESULT') or 'Error' in x]
        res.append(l[-1][:260] if l else 'no result')
    ok=all(r.startswith('RESULT') and 'REFUSED' in r for r in res); print(f'CONTROL {name}:'); [print('   ',r,flush=True) for r in res]; return ok
good=[]
def sub(shapes):    # keep only operators with the given (creators, annihilators)
    c=copy.deepcopy(C)
    for F in c['families']:
        k=[i for i,o in enumerate(F['ops']) if (len(o[0]),len(o[1])) in shapes]; F['ops']=[F['ops'][i] for i in k]; F['rows']=[[r[i] for i in k] for r in F['rows']]
    c['families']=[F for F in c['families'] if F['ops']]; return c
good.append(run('1a Laughlin-type operators only (T, c+cT kept from the certificate)',sub({(0,0),(1,1)})))
c=copy.deepcopy(C); F=max(c['families'],key=lambda F:max(abs(x) for r in F['rows'] for x in r)); i,j=max(((i,j) for i in range(len(F['rows'])) for j in range(len(F['ops']))),key=lambda ij:abs(F['rows'][ij[0]][ij[1]]))
F['rows'][i][j]=-F['rows'][i][j]; good.append(run(f'2a largest coefficient: sign changed (family {F["charge"],F["t"]}, operator {F["ops"][j]})',c))
c=copy.deepcopy(C); F=[F for F in c['families'] if (F['charge'],F['t'])==(0,3)][0]; j=max(range(len(F['ops'])),key=lambda j:abs(F['rows'][0][j])); F['rows'][0][j]=F['rows'][0][j]*11//10; good.append(run(f'2b one coefficient of family (0,3) changed by 10 per cent, operator {F["ops"][j]}',c))
good.append(run('3 wrong statistical factor (A: average 1 instead of 3/n; B: also Bose factor sqrt(n) dropped)',C,['--break']))
c=copy.deepcopy(C); c['theta']='1/10'; good.append(run('4 theta = 1/10',c))
c=copy.deepcopy(C); c['theta']='1/40' if False else '3/100'; good.append(run('4b theta = 3/100',c))
c=copy.deepcopy(C); c['a5']={}; good.append(run('5 five-body allowances removed',c))
c=copy.deepcopy(C); c['e5']={};c['e6']={}; good.append(run('6 identity allowances removed',c))
c=copy.deepcopy(C); c['theta']='1/250'; good.append(run('7 theta = 1/250: (F1) holds, (F3) must fail',c))
if len(sys.argv)>2:
    A=json.load(gzip.open(sys.argv[2],'rt')); A['cap6']=-1   # no six-body operator present: (1-theta)C6 >= 0 holds by itself
    good.append(run('1b best Laughlin-type certificate at cut-off 10: (F1) holds, (F2) must fail',A))
print('RESULT CONTROLS all refused by both programs:',all(good),good)
