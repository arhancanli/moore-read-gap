#!/usr/bin/env python3
"""VERIFIER A for the explicit-flux certificate.  Substitution of coinciding points; EXACT DEGREE route for whole intervals of u = 1/Q.
A highest vector of degree D in Sym^n U_Q is a translation-invariant symmetric polynomial phi (degree <= Q in each variable); f(x;z) = phi(x,x,x,z).
Raising: x^p z^A -> (3-u p) x^(p+1) z^A + sum_j (1-u A_j) z_j x^p z^A.   Everything below is divided by n!.
Every tested matrix, times its explicit positive denominator, is a polynomial in u of degree <= 2 cap + 1.  It is recovered from its values at 2 cap + 2 rational points
(one more point is a test), written in the Bernstein basis of the interval, and every Bernstein coefficient is shown positive definite (LDL^T in ball arithmetic).
usage: verA.py chain.json.gz [red-control]      chain = nodes (Gram matrices), segs (u-intervals), points (single integer Q)"""
import sys,json,gzip,time,math
from collections import defaultdict
from itertools import permutations,combinations
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import fmpz,fmpq,fmpz_mat,fmpq_mat,arb,arb_mat,ctx
ctx.prec=600; T0=time.time(); say=lambda *a: print('A:',*a,f'[{time.time()-T0:.0f}s]',flush=True)
fac=[fmpz(1)]
for i in range(1,400): fac.append(fac[-1]*i)
import hashlib,flint
F2MAX=fmpq(19,20)                         # the theorem needs f_2 <= 19/20, i.e. H^2 >= H/20
sha=lambda fn: hashlib.sha256(open(fn,'rb').read()).hexdigest()
def dn(x): return f"{math.floor(float(x.lower())*1e5-1e-7)/1e5:.5f}" if x.is_finite() else 'nan'       # printed bounds are rounded towards safety
def up(x): return f"{math.ceil(float(x.upper())*1e5+1e-7)/1e5:.5f}" if x.is_finite() else 'nan'
def need(c,msg):
    if not c: print('RESULT REFUSED by an input rule:',msg,flush=True); raise SystemExit(1)
def dimtag(d): return f"dims {len(d)}:{sum(d.values())}:"+hashlib.sha256(';'.join(f'{n},{D}:{r}' for (n,D),r in sorted(d.items())).encode()).hexdigest()[:12]
def fp(L):
    r=fmpz(1)
    for i in L: r*=fac[i]
    return r
def rat(s): a,_,b=str(s).partition('/'); return fmpq(int(a),int(b or 1))
def pr(u,D,c=1):
    r=arb(1)
    for i in range(D): r*=1-u*i/c
    return r
def ph(u,D,n):
    r=arb(1)
    for i in range(D): r*=1-u*(D-1+i)/n
    return r
def keys(n,m): 
    k=n-3; out=[]
    def rec(j,lo,rem,cur):
        if j==0: out.append((rem,tuple(cur))); return
        for a in range(lo,rem+1): rec(j-1,a,rem-a,cur+[a])
    rec(k,0,m,[]); return out
KEY={}
def key(n,m):
    if (n,m) not in KEY: L=keys(n,m); KEY[n,m]=(L,{a:i for i,a in enumerate(L)})
    return KEY[n,m]
# ---------- spaces E_{n,D}
def partitions(n,D,Q):
    out=[]
    def rec(j,hi,rem,cur):
        if j==0:
            if rem==0: out.append(tuple(cur))
            return
        for a in range(min(hi,rem),-1,-1):
            if a*j<rem: break
            rec(j-1,a,rem-a,cur+[a])
    rec(n,min(Q,D),D,[]); return out
ES={}
def space(n,D,Q):
    """basis (rows, on keys of degree D) of the restrictions f of translation-invariant symmetric polynomials of degree D, degree <= Q per variable"""
    q=min(Q,D)
    if (n,D,q) in ES: return ES[n,D,q]
    P=partitions(n,D,q); Pl=partitions(n,D-1,q) if D else []; ix={a:i for i,a in enumerate(Pl)}; col={a:i for i,a in enumerate(P)}
    L=fmpq_mat(max(1,len(Pl)),max(1,len(P)))
    for lam,i in ix.items():             # coefficient of z^lam in (sum d_i) phi = sum_i (lam_i+1) phi[lam+e_i]
        for a in range(n):
            mu=list(lam); mu[a]+=1
            if mu[a]<=q: L[i,col[tuple(sorted(mu,reverse=True))]]+=lam[a]+1
    R,rk=L.rref(); piv=[]; r=0
    for j in range(len(P)):
        if r<rk and R[r,j]==1 and all(R[i,j]==0 for i in range(len(Pl)) if i!=r): piv.append(j); r+=1
    assert len(piv)==rk; free=[j for j in range(len(P)) if j not in piv]; phis=[]
    for j in free:
        v=[fmpq(0)]*len(P); v[j]=fmpq(1)
        for i,pj in enumerate(piv): v[pj]=-R[i,j]
        phis.append(v)
    K,ki=key(n,D); rows=[]
    for v in phis:
        w=[]
        for p,A in K:
            s=fmpq(0)
            for i in range(p+1):
                for j in range(p-i+1):
                    a=tuple(sorted((i,j,p-i-j)+A,reverse=True)); c=col.get(a)
                    if c is not None: s+=v[c]
            w.append(s)
        rows.append(w)
    if not rows: ES[n,D,q]=None; return None
    M=fmpq_mat(rows); R,rk=M.transpose().rref(); piv=[]; r=0
    for j in range(len(rows)):
        if r<rk and R[r,j]!=0: piv.append(j); r+=1
    ES[n,D,q]=fmpq_mat([rows[j] for j in piv]) if rk else None
    return ES[n,D,q]
toarb=lambda M: arb_mat([[arb(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())])
# ---------- operators -> n-body coefficients, by Wick contraction, kept apart by the contracted modes
class Node:
    def __init__(s,nd,caps,q,mut=''):
        s.caps=caps; s.a={4:{int(k):rat(v) for k,v in nd['a4'].items()},5:{int(k):rat(v) for k,v in nd['a5'].items()},6:{}}; s.X={}; s.nsq=0
        need(all(v>=0 for x in s.a.values() for v in x.values()),'negative a'); need(caps[1]<=caps[0],'cut-offs'); X=defaultdict(lambda:defaultdict(fmpq)); s.maxmode=0
        for f_i,f in enumerate(nd['families']):
            ops=[(tuple(o[0]),tuple(o[1]),int(o[2]),int(o[3])) for o in f['ops']]; R=[[int(v) for v in r] for r in f['rows']]; s.nsq+=len(R)
            if mut=='sign' and f_i==len(nd['families'])//2: R[0][0]=-3*R[0][0]-2**(q-6)
            ts={p+sum(J)-sum(I) for I,J,p,e in ops}; ch={len(J)-len(I) for I,J,p,e in ops}; need(len(ts)==1 and len(ch)==1,'family')
            for I,J,p,e in ops:
                need((len(I),len(J)) in ((0,0),(1,1),(0,1),(1,2),(1,0),(2,1)) and p+sum(I)+sum(J)<=(caps[1] if len(I)+len(J)==3 else caps[0]),'operator above the cut-off'); s.maxmode=max((s.maxmode,)+I+J)
            M=fmpz_mat(R); G=M.transpose()*M; w=[fmpq(fac[p]*fp(I)*fp(J),fmpz(2)**(e+q)) for I,J,p,e in ops]
            for i,(I,J,p,_) in enumerate(ops):
                for j,(I2,J2,p2,_) in enumerate(ops):
                    g=G[i,j]
                    if g==0: continue
                    b=w[i]*w[j]*g
                    for r in range(min(len(I),len(I2))+1):
                        for S in combinations(range(len(I)),r):
                            for T in permutations(range(len(I2)),r):
                                if all(I[a]==I2[c] for a,c in zip(S,T)):
                                    con=tuple(sorted(I[a] for a in S)); A=tuple(sorted(J+tuple(I2[c] for c in range(len(I2)) if c not in T))); B=tuple(sorted(J2+tuple(I[a] for a in range(len(I)) if a not in S)))
                                    X[3+len(A),p+sum(A),con][(p,A),(p2,B)]+=b/fp(con)
        assert caps[1]<=caps[0] and all(m<=caps[n==6] for (n,m,con) in X)      # no coefficient outside the listed blocks
        s.et=[]
        for (n,m,con),d in X.items():
            if n==3: s.et.append((m,con,sum(d.values(),fmpq(0))*6*fmpq(fmpz(3)**m,fac[m]))); continue
            K,ix=key(n,m); Z=arb_mat(len(K),len(K))
            for (a,b),v in d.items(): Z[ix[a],ix[b]]+=arb(v)
            s.X.setdefault((n,m),[]).append((con,Z))
        s.val={}
    def eta(s,u):
        r=arb(0)
        for m,con,v in s.et:
            x=arb(v)*pr(u,m,3)
            for c in con: x*=pr(u,c)
            r+=x
        return r
    def Xu(s,n,m,u):
        Z=None
        for con,M in s.X.get((n,m),[]):
            w=arb(1)
            for c in con: w*=pr(u,c)
            Z=M*w if Z is None else Z+M*w
        return Z
    def K(s,u,Q=10**9):
        """K_{n,D}(u)/n! on E_{n,D}, u an exact rational; Q (integer) only limits the spaces and the length of the descent"""
        out={}; X={k:s.Xu(*k,u) for k in s.X}
        for n in (4,5,6):
            cap=s.caps[n==6]
            for D in range(cap+1):
                if 2*D>n*Q: continue
                E=space(n,D,Q)
                if E is None: continue
                F=toarb(E); Z=arb_mat(E.nrows(),E.nrows()); c=arb(1); m=D
                while True:
                    k=m-D
                    if (n,m) in X: Z+=F*X[n,m]*F.transpose()*c
                    if m==cap or k+1>n*Q-2*D: break
                    KK,ix=key(n,m); K2,_=key(n,m+1); R=arb_mat(len(KK),len(K2))
                    for j,(p,B) in enumerate(K2):
                        if p: R[ix[p-1,B],j]+=3-u*(p-1)
                        for a in range(len(B)):
                            if B[a]: R[ix[p,tuple(sorted(B[:a]+(B[a]-1,)+B[a+1:]))],j]+=1-u*(B[a]-1)
                    F=F*R; m+=1; k+=1; c=c/(k*(n-u*(2*D+k-1)))
                out[n,D]=Z*((3+u)/(n+u-2*D*u))
        return out
def parts(n,D,Q):
    """H*_{n,D}/n!, W*_{n,D}/n! (planar forms on the fixed space)"""
    E=space(n,D,Q); K,_=key(n,D); r=E.nrows(); W=arb_mat(len(K),len(K))
    for i,(p,A) in enumerate(K):
        o=fmpz(1)
        for x in set(A): o*=fac[A.count(x)]
        W[i,i]=arb(fmpq(fac[p]*fp(A),6*fmpz(3)**p*o))
    F=toarb(E); H=F*W*F.transpose(); v=arb_mat(r,1)
    for i in range(r): v[i,0]=arb(sum((E[i,j] for j,(p,A) in enumerate(K) if p==0),fmpq(0)) if n>3 else 0)
    # f(0;1,..,1) = sum over all ordered exponents; keys are sorted, so weight by the number of orderings
    for i in range(r):
        s_=fmpq(0)
        for j,(p,A) in enumerate(K):
            if p==0:
                c=fac[len(A)]
                for x in set(A): c=c/fac[A.count(x)]
                s_+=E[i,j]*c
        v[i,0]=arb(s_)
    cst={4:fmpq(4,3)**D*fac[D]/6,5:fmpq(5,6)**D*fac[D]/12,6:fmpq(2,3)**D*fac[D]/36}[n]
    if n==6 and D%2: assert all(v[i,0]==0 for i in range(r))
    return H,v*v.transpose()*arb(cst)
def pos(M):
    n=M.nrows(); A=[[M[i,j] for j in range(n)] for i in range(n)]
    for k in range(n):
        d=A[k][k]
        if not d>0: return False
        for i in range(k+1,n):
            f=A[i][k]/d
            for j in range(k+1,i+1): A[i][j]-=f*A[j][k]
            for j in range(k+1,i): A[j][i]=A[i][j]
    return True
def cplan(n,D): return 3*fmpq(-(n-3),3)**D if n<6 else fmpq(1)
def ratioC(n,D,u): return ph(u,D,n)/pr(u,D,3)**2
def blocks_ok(n): return True
if __name__=='__main__':
    C=json.load(gzip.open(sys.argv[1],'rt')); ctl=sys.argv[2] if len(sys.argv)>2 else ''; theta0=rat(C['theta']); q=int(C['q']); bad=[]
    print('A sha256 certificate',sha(sys.argv[1]),'programs',sha(os.path.abspath(__file__))[:16],sha(os.path.join(os.path.dirname(os.path.abspath(__file__)),'pricesA.py'))[:16],'python-flint',flint.__version__,'f2 limit',F2MAX,flush=True)
    nodes=[Node(nd,tuple(nd['caps']),q,ctl if i==0 else '') for i,nd in enumerate(C['nodes'])]; say('nodes',len(nodes),'squares',[n.nsq for n in nodes])
    minpiv=None; nb=0; res={}
    from pricesA import seg_costs,pt_costs
    def dele(x): return {(int(k.split(',')[0]),int(k.split(',')[1])):rat(v) for k,v in x.items()}
    # single fluxes
    for P in C.get('points',[]):
        Q=int(P['Q']); theta=rat(P.get('theta',theta0)); need(0<theta<1,'theta'); dims={}; u=arb(1)/Q; N=nodes[P['node']]; need(N.maxmode<=Q,'mode above Q'); dl={} if ctl=='nodel' else dele(P['del']); need(all(v>=0 for v in dl.values()),'negative del'); K=N.K(u,Q); f=[]
        if ctl=='K101': K={k:v*arb('1.01') for k,v in K.items()}
        for (n,D),Z in K.items():
            H,W=parts(n,D,Q); dims[n,D]=Z.nrows(); c=arb(cplan(n,D))*ratioC(n,D,u) if n<6 or D%2==0 else arb(0)
            if n==6: c*=1-arb(theta)
            else: c+=arb(N.a[n].get(D,fmpq(0)))
            nb+=1
            if not pos(W*c+H*arb(dl.get((n,D),fmpq(0)))-Z): f.append((n,D))
        f2,f3,info=pt_costs(Q,N,dl); ok=not f and f2<=arb(F2MAX) and f3<arb(theta); res['Q',Q]=ok; f+=([] if f2<=arb(F2MAX) else ['F2'])+([] if f3<arb(theta) else ['F3'])
        print(f"A point Q={Q} {'ok' if ok else 'REFUSED'} g>={dn(1-f2)} F3={up(f3)} theta={theta} {dimtag(dims)} {info} failed {f[:8]}",flush=True)
        if not ok: bad.append(('Q',Q))
    S=C.get('segs',[])
    if S:
        cm=max(max(n.caps) for n in nodes); NP=2*cm+3; us=[fmpq(i,30*NP) for i in range(NP)]
        for N in nodes: N.val=[N.K(arb(x)) for x in us]; 
        say('values at',NP,'points done')
        if ctl=='K101': 
            for N in nodes: N.val=[{k:v*arb('1.01') for k,v in V.items()} for V in N.val]
    for si,sg in enumerate(S):
        Na,Nb=nodes[sg['a']],nodes[sg['b']]; ua,ub=rat(sg['ua']),rat(sg['ub']); theta=rat(sg.get('theta',theta0)); need(0<theta<1,'theta'); dims={}; dl={} if ctl=='nodel' else dele(sg['del']); need(all(v>=0 for v in dl.values()),'negative del'); f=[]; assert 0<=ua<ub and ub*max(Na.caps+Nb.caps)<=1
        for n in (4,5,6):
            cap=max(Na.caps[n==6],Nb.caps[n==6]); dg=2*cap+1; pts=us[:dg+1]; tst=us[dg+1]; pieces=int(sg.get('pieces',1))
            def B1(i,D,H,W):          # value of the cleared matrix at us[i]
                x=us[i]; u=arb(x); sx=arb((x-ua)/(ub-ua)); d1=(n+u-2*D*u)
                for k in range(1,cap-D+1): d1*=n-u*(2*D+k-1)
                c=arb(cplan(n,D))*ph(u,D,n)*d1 if n<6 or D%2==0 else arb(0); d2=pr(u,D,3)**2
                if n==6: c*=1-arb(theta)
                else: c+=((1-sx)*arb(Na.a[n].get(D,fmpq(0)))+sx*arb(Nb.a[n].get(D,fmpq(0))))*d1*d2
                Z=W*c+H*(arb(dl.get((n,D),fmpq(0)))*d1*d2)
                for N,y in ((Na,1-sx),(Nb,sx)):
                    if (n,D) in N.val[i]: Z=Z-N.val[i][n,D]*(y*d1*d2)
                return Z
            assert (2*cap)*ub<n and (2*cap)*ub<3*2     # denominators positive on [0,ub]: 2D+k-1 <= 2 cap, D-1 < 3/u
            Ls=[]
            for pc in range(pieces):
                a=ua+(ub-ua)*pc/pieces; b=ua+(ub-ua)*(pc+1)/pieces; V=fmpq_mat(dg+1,dg+1)
                for i,x in enumerate(pts):
                    y=(x-a)/(b-a)
                    for j in range(dg+1): V[i,j]=math.comb(dg,j)*y**j*(1-y)**(dg-j)
                Ls.append(V.inv())
            sx=(tst-ua)/(ub-ua); tv=[]
            for i,x in enumerate(pts):
                w=fmpq(1)
                for j,y in enumerate(pts):
                    if j!=i: w*=(tst-y)/(x-y)
                tv.append(arb(w))
            for D in range(cap+1):
                E=space(n,D,10**9)
                if E is None: continue
                H,W=parts(n,D,10**9); vals=[B1(i,D,H,W) for i in range(dg+1)]; r=E.nrows(); nb+=1; dims[n,D]=r
                t=B1(dg+1,D,H,W); 
                for i in range(dg+1): t=t-vals[i]*tv[i]
                if not all(t[i,j].contains(0) and t[i,j].rad()<1e-20 for i in range(r) for j in range(r)): f.append(('degree',n,D))
                L=[[[v[i,j] for v in vals] for j in range(i+1)] for i in range(r)]
                for Lm in Ls:
                    good=True
                    for j in range(dg+1):
                        co=[arb(Lm[j,i]) for i in range(dg+1)]; Z=arb_mat(r,r)
                        for a in range(r):
                            for b in range(a+1): Z[a,b]=arb.dot(co,L[a][b]) if hasattr(arb,'dot') else sum((x*y for x,y in zip(co,L[a][b])),arb(0)); Z[b,a]=Z[a,b]
                        if not pos(Z): good=False; break
                    if not good: f.append((n,D)); break
        f2,f3,info=seg_costs(ua,ub,Na,Nb,dl); ok=not f and f2<=arb(F2MAX) and f3<arb(theta); res['S',si]=ok; f+=([] if f2<=arb(F2MAX) else ['F2'])+([] if f3<arb(theta) else ['F3'])
        print(f"A segment {si} u in [{sg['ua']},{sg['ub']}] {'ok' if ok else 'REFUSED'} g>={dn(1-f2)} F3={up(f3)} theta={theta} {dimtag(dims)} {info} failed {f[:8]} [{time.time()-T0:.0f}s]",flush=True)
        if not ok: bad.append(('S',si))
    print('RESULT A',sys.argv[1].split('/')[-1],ctl,'REFUSED' if bad else 'VERIFIED','blocks',nb,'bad',bad[:6],f'time {time.time()-T0:.0f}s',flush=True)
