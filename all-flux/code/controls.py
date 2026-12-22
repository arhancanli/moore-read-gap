#!/usr/bin/env python3
"""red controls.  controls.py points.json.gz Q seg.json.gz seg0.json.gz : writes ../cert/red/*.json.gz and ../cert/red/expect.txt (name, expected outcome).
Every control is a change of the certificate; a refusal must name a block, F2, F3 or the input rule that failed (a crash does not count)."""
import sys,json,gzip,os,copy
from fractions import Fraction
here=os.path.dirname(os.path.abspath(__file__)); out=os.path.join(here,'..','cert','red'); os.makedirs(out,exist_ok=True); E=open(os.path.join(out,'expect.txt'),'w')
load=lambda f: json.load(gzip.open(f,'rt'))
P=load(sys.argv[1]); Q=int(sys.argv[2]); S=load(sys.argv[3]); S0=load(sys.argv[4])
def one(kind):
    C=P if kind=='p' else S if kind=='s' else S0; c={k:v for k,v in C.items() if k not in ('nodes','segs','points')}; c['points']=[];c['segs']=[]
    if kind=='p': p=dict([x for x in P['points'] if x['Q']==Q][0]); c['nodes']=[copy.deepcopy(P['nodes'][p['node']])]; p['node']=0; c['points']=[p]; return c,p
    s=copy.deepcopy(C['segs'][0]); c['nodes']=[copy.deepcopy(C['nodes'][s['a']]),copy.deepcopy(C['nodes'][s['b']])]; s['a']=0; s['b']=1; c['segs']=[s]; return c,s
def scale(c,x):
    for nd in c['nodes']:
        for f in nd['families']: f['rows']=[[int(round(v*x)) for v in r] for r in f['rows']]
def sign(c):
    nd=c['nodes'][0]; f=max(nd['families'],key=lambda f: max(abs(v) for r in f['rows'] for v in r)); r=max(f['rows'],key=lambda r: max(map(abs,r))); i=max(range(len(r)),key=lambda i: abs(r[i])); r[i]=-r[i]
def adda(c,x):
    for nd in c['nodes']: nd['a4']['9']=str(Fraction(nd['a4'].get('9','0'))+Fraction(x))
def do(kind,name,expect,f=lambda c,t: None):
    c,t=one(kind); f(c,t)
    with gzip.open(os.path.join(out,name+'.json.gz'),'wt') as h: json.dump(c,h,separators=(',',':'))
    E.write(f'{name} {expect}\n')
do('p','ok_point','VERIFIED')
do('p','p_scale','block',lambda c,t: scale(c,1.005))
do('p','p_sign','block',lambda c,t: sign(c))
do('p','p_theta','block',lambda c,t: t.update(theta='1/2'))
do('p','p_smalltheta','F3',lambda c,t: t.update(theta='1/2000'))
do('p','p_theta0','rule',lambda c,t: t.update(theta='0'))
do('p','p_fluxup','block',lambda c,t: t.update(Q=Q+3))
do('p','p_fluxdown','any',lambda c,t: t.update(Q=Q-3))
do('p','p_noa5','block',lambda c,t: c['nodes'][0].update(a5={}))
do('p','p_nodel','block',lambda c,t: t.update({'del':{}}))
do('p','p_f2','F2',lambda c,t: adda(c,sys.argv[5]))                       # only f_2 is spoilt: between 19/20 and 1
do('p','p_cap6','rule',lambda c,t: c['nodes'][0].update(caps=[c['nodes'][0]['caps'][0],c['nodes'][0]['caps'][0]+1]))
do('p','p_op','rule',lambda c,t: c['nodes'][0]['families'][0]['ops'][0].__setitem__(2,40))
do('p','p_mode','rule',lambda c,t: t.update(Q=5))
do('p','p_nega','rule',lambda c,t: c['nodes'][0]['a4'].update({'9':'-1/1000'}))
do('p','p_negdel','rule',lambda c,t: t['del'].update({'5,17':'-1/1000000'}))
def common(k,m):
    do(k,m+'_scale','block',lambda c,t: scale(c,1.1)); do(k,m+'_nodel','block',lambda c,t: t.update({'del':{}})); do(k,m+'_f2','F2',lambda c,t: adda(c,sys.argv[6 if k=='s' else 7]))
do('s','ok_seg','VERIFIED'); common('s','s')
do('s','s_sign','block',lambda c,t: sign(c))
do('s','s_theta','block',lambda c,t: t.update(theta='1/2'))
do('s','s_smalltheta','F3',lambda c,t: t.update(theta='1/2000'))
do('s','s_stretched','block',lambda c,t: t.update(ua=str(Fraction(t['ua'])/2)))
do('s','s_swapped','block',lambda c,t: t.update(a=1,b=0))
do('s','s_negdel','rule',lambda c,t: t['del'].update({'5,17':'-1/1000000'}))
common('0','z'); E.close(); print('controls',len(open(os.path.join(out,'expect.txt')).read().splitlines()))
