#!/usr/bin/env python3
"""VERIFIER B for the explicit-flux certificate.  Shares no code with verA.py.  Explicit N-body Fock states (N = 3..6) of the sphere at flux Q = 1/u in NORMALISED
modes, 300-bit balls: S_+ and T_p with their Clebsch-Gordan coefficients at that flux, F^dag F as a matrix on N-body states, n-body parts by inclusion-exclusion over N (no Wick
ordering), H^2 likewise, highest vectors by the extremal projector.  Whole intervals of u: Y(u) = C_n(u) - K_n(u) on a fixed space is interpolated at Chebyshev points of [0,U]
with the error bound 4 M rho^-d/(rho-1) (M = majorant on a Bernstein ellipse), then Bernstein coefficients on each segment are shown positive (Gershgorin after congruence).
usage: verB.py chain.json.gz [K101|theta|nodel|norm]"""
import sys,json,gzip,math,time
import numpy as np
from fractions import Fraction
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import arb,arb_mat,fmpz_mat,fmpq,ctx
ctx.prec=300; T0=time.time(); say=lambda *a: print('B:',*a,f'[{time.time()-T0:.0f}s]',flush=True)
fa=math.factorial
fr=lambda s: Fraction(s)
ar=lambda x: arb(fmpq(Fraction(x).numerator,Fraction(x).denominator))
import hashlib,flint
F2MAX=Fraction(19,20)                         # the theorem needs f_2 <= 19/20, i.e. H^2 >= H/20
sha=lambda fn: hashlib.sha256(open(fn,'rb').read()).hexdigest()
def dn(x): return f"{math.floor(float(x.lower())*1e5-1e-7)/1e5:.5f}" if x.is_finite() else 'nan'       # printed bounds are rounded towards safety
def up(x): return f"{math.ceil(float(x.upper())*1e5+1e-7)/1e5:.5f}" if x.is_finite() else 'nan'
def need(c,msg):
    if not c: print('RESULT REFUSED by an input rule:',msg,flush=True); raise SystemExit(1)
def dimtag(d): return f"dims {len(d)}:{sum(d.values())}:"+hashlib.sha256(';'.join(f'{n},{D}:{r}' for (n,D),r in sorted(d.items())).encode()).hexdigest()[:12]
sp={}
def gen(k,top,rem):
    if k==0:
        if rem==0: yield ()
        return
    for x in range(min(top,rem),-1,-1):
        if x*k<rem: break
        for y in gen(k-1,x,rem-x): yield (x,)+y
def space(n,M,Q):
    q=min(Q,max(M,0))
    if (n,M,q) not in sp: L=list(gen(n,q,M)) if M>=0 else []; sp[n,M,q]=(L,{s:i for i,s in enumerate(L)})
    return sp[n,M,q]
rt=[arb(k).sqrt() for k in range(60)]
def minus(s,m): i=s.index(m); return s[:i]+s[i+1:]
def plus(s,m):
    i=0
    while i<len(s) and s[i]>=m: i+=1
    return s[:i]+(m,)+s[i:]
def mat(d,r,c):
    Z=arb_mat(r,c)
    for (i,j),v in d.items(): Z[i,j]=v
    return Z
class Flux:
    """all operators at one value of u (arb); Q = largest mode"""
    def __init__(s,u,Q=10**9): s.u=u; s.Q=Q; s.f=[1-u*i for i in range(26)]; s.c={}; s.A={}; s.T={}; s.pq=[arb(1)]; s.p3=[arb(1)]; s.J={}
    def P(s,j):
        while len(s.pq)<=j: s.pq.append(s.pq[-1]*s.f[len(s.pq)-1])
        return s.pq[j]
    def P3(s,j):
        while len(s.p3)<=j: s.p3.append(s.p3[-1]*(1-s.u*(len(s.p3)-1)/3))
        return s.p3[j]
    def cm(s,m,n,M):
        if (m,n,M) not in s.c:
            L,_=space(n,M,s.Q); _,ix=space(n-1,M-m,s.Q); s.c[m,n,M]=mat({(ix[minus(x,m)],j):rt[x.count(m)] for j,x in enumerate(L) if m in x},len(ix),len(L))
        return s.c[m,n,M]
    def Sp(s,n,M):                 # S_+/sqrt Q : (n,M) -> (n,M-1), matrix elements sqrt(m(1-(m-1)u))
        if (n,M) not in s.A:
            L,_=space(n,M,s.Q); _,ix=space(n,M-1,s.Q); d={}
            for j,x in enumerate(L):
                for m in set(x):
                    if m: y=minus(x,m); w=plus(y,m-1); k=(ix[w],j); d[k]=d.get(k,arb(0))+rt[m]*s.f[m-1].sqrt()*rt[x.count(m)]*rt[w.count(m-1)]
            s.A[n,M]=mat(d,len(ix),len(L))
        return s.A[n,M]
    def Tr(s,p):                   # T_p = sum over multisets of coefficient * c_i c_j c_k
        out=[]
        for t in gen(3,min(p,s.Q),p):
            i,j,k=t; mult=6//math.prod(fa(t.count(x)) for x in set(t)); out.append((t,mult*(ar(Fraction(fa(p),fa(i)*fa(j)*fa(k)*3**p))*s.P(i)*s.P(j)*s.P(k)/s.P3(p)/6).sqrt()))
        return out
    def Tm(s,p,n,M):               # T_p : (n,M) -> (n-3,M-p)
        if (p,n,M) not in s.T:
            L,_=space(n,M,s.Q); _,ix=space(n-3,M-p,s.Q); d={}; tr=s.Tr(p)
            for col,x in enumerate(L):
                for t,co in tr:
                    y=x; v=co
                    for m in t:
                        if m not in y: v=None; break
                        v=v*rt[y.count(m)]; y=minus(y,m)
                    if v is not None: k=(ix[y],col); d[k]=d.get(k,arb(0))+v
            s.T[p,n,M]=mat(d,len(ix),len(L))
        return s.T[p,n,M]
    def cJT(s,J,p,n,M):
        if (J,p,n,M) not in s.J:
            if not J:
                Z=s.Tm(p,n,M); O=space(n-3,M-p,s.Q)[0]; l=[(O[i],j,Z[i,j]) for i in range(len(O)) for j in range(Z.ncols()) if Z[i,j]!=0]
            else: l=[(minus(x,J[0]),j,v*rt[x.count(J[0])]) for x,j,v in s.cJT(J[1:],p,n,M) if J[0] in x]
            s.J[J,p,n,M]=l
        return s.J[J,p,n,M]
    def FF(s,fams,n,M,absG=False):
        d=len(space(n,M,s.Q)[0]); K=[[arb(0)]*d for _ in range(d)]
        for ch,t,ops,G in fams:
            if n-3+ch<0 or M-t<0: continue
            rows={}
            for k,(I,J,p,w) in enumerate(ops):
                if n<3+len(J) or M<p+sum(J): continue
                ww=w if absG else w*s.wt(I,J,p)
                for x,j,v in s.cJT(J,p,n,M):
                    for i in I: y=plus(x,i); v=v*rt[y.count(i)]; x=y
                    r=rows.setdefault(x,{}).setdefault(k,{}); r[j]=r.get(j,arb(0))+v*ww
            for x,R in rows.items():
                ks=list(R); cs=sorted({j for r in R.values() for j in r}); pos_={j:a for a,j in enumerate(cs)}; O=arb_mat(len(ks),len(cs))
                for a,k in enumerate(ks):
                    for j,v in R[k].items(): O[a,pos_[j]]=v
                X=(O.transpose()*(arb_mat([[arb(abs(G[k][l]) if absG else G[k][l]) for l in ks] for k in ks])*O)).tolist()
                for a,ja in enumerate(cs):
                    Ka=K[ja]; Xa=X[a]
                    for b,jb in enumerate(cs): Ka[jb]+=Xa[b]
        return arb_mat(K) if d else arb_mat(0,0)
    def wt(s,I,J,p):               # Ot = c^dag_I c_J T_p / (g_I g_J g_p)
        z=s.P3(p)
        for i in I+J: z=z*s.P(i)
        return z.sqrt()
    def lift(s,Y,n,M):
        d=len(space(n,M,s.Q)[0]); Z=arb_mat(d,d)
        for m in range(min(M,s.Q)+1):
            if len(space(n-1,M-m,s.Q)[0]) and M-m in Y: c=s.cm(m,n,M); Z=Z+c.transpose()*(Y[M-m]*c)
        return Z
    def coeffs(s,fams,caps):
        """X_n[M]: n-body part of sum F^dag F;  CC_n[M]: n-body part of H^2 - H (both on all states of degree M)"""
        top={3:max(caps),4:caps[0],5:caps[0],6:caps[1]}; kap={3:{M:s.FF(fams,3,M) for M in range(top[3]+1)}}; LK={3:{3:kap[3]}}; LC={3:{}}; CC={}; s.H={}
        for n in (4,5,6):
            LK[n]={k:{M:s.lift(LK[n-1][k],n,M)*(arb(1)/(n-k)) for M in range(top[n]+1)} for k in range(3,n)}; LC[n]={k:{M:s.lift(LC[n-1][k],n,M)*(arb(1)/(n-k)) for M in range(top[n]+1)} for k in range(4,n)}; LK[n][n]={}; LC[n][n]={}
            for M in range(top[n]+1):
                X=s.FF(fams,n,M)
                for k in range(3,n): X=X-LK[n][k][M]
                LK[n][n][M]=X; d=X.nrows(); H=arb_mat(d,d)
                for p in range(M+1):
                    if len(space(n-3,M-p,s.Q)[0]) and p<=3*s.Q: t=s.Tm(p,n,M); H=H+t.transpose()*t
                s.H[n,M]=H; Y=H*H-H
                for k in range(4,n): Y=Y-LC[n][k][M]
                LC[n][n][M]=Y
            s.J.clear()
        s.X={n:LK[n][n] for n in (4,5,6)}; s.CC={n:LC[n][n] for n in (4,5,6)}; s.x3=kap[3]
        s.eta=arb(0)
        for p in range(top[3]+1):
            if p<=3*s.Q: t=s.Tm(p,3,p); s.eta+=(t*kap[3][p]*t.transpose())[0,0]
def load(nd,q,ctl):
    fams=[]; caps=nd['caps']; mx=0; ms=0
    if caps[1]>caps[0]: need(False,'cut-offs')
    for F in nd['families']:
        L=fmpz_mat(F['rows']); G=(L.transpose()*L).tolist(); ops=[]
        for I,J,p,e in F['ops']:
            lim=caps[1] if len(I)+len(J)==3 else caps[0]
            if [len(I),len(J)] not in [[0,0],[1,1],[0,1],[1,2],[1,0],[2,1]] or p+sum(I)+sum(J)>lim or len(I)-len(J)!=F['charge']*(1 if False else 1) or p+sum(J)-sum(I)!=F['t']: need(False,'operator above the cut-off')
            ops.append((tuple(I),tuple(J),p,(arb(math.prod(fa(x) for x in I+J)*6*fa(p))*arb(3)**p).sqrt()*arb(2)**(-e-q))); mx=max([mx]+I+J); ms=max(ms,sum(I))
        if ctl=='K101': G=[[x*101 for x in r] for r in G]
        fams.append((F['charge'],F['t'],ops,G))
    if ctl=='K101': fams=[(c,t,[(I,J,p,w/10) for I,J,p,w in o],G) for c,t,o,G in fams]
    a={n:{int(k):Fraction(v) for k,v in nd[f'a{n}'].items()} for n in (4,5)}; a[6]={}
    if any(v<0 for x in a.values() for v in x.values()): need(False,'negative a')
    return dict(f=fams,caps=caps,a=a,mx=mx,ms=ms)
flo=lambda Z: np.array([[float(x.mid()) for x in r] for r in Z.tolist()]) if Z.nrows() and Z.ncols() else np.zeros((Z.nrows(),Z.ncols()))
def highest(F,n,D):
    """balls: basis of (highest vectors of degree D) / ker H, by the extremal projector sum (-1)^k S_-^k S_+^k/(k! prod(2J+1+i)), in units of Q"""
    d=len(space(n,D,F.Q)[0]); 
    if d==0: return None
    H=F.H[n,D]; Hf=flo(H); ker=np.eye(d)
    if D and len(space(n,D-1,F.Q)[0]): u_,s_,vt=np.linalg.svd(flo(F.Sp(n,D))); ker=vt[int((s_>1e-8).sum()):].T
    if ker.shape[1]==0: return None
    ev,U=np.linalg.eigh(ker.T@Hf@ker); W=ker@U[:,ev>1e-8]
    if W.shape[1]==0: return None
    y=arb_mat([[arb(float(x)) for x in r] for r in W]); R=y; z=y; c=arb(1)
    for k in range(1,D+1):
        z=F.Sp(n,D-k+1)*z; x=z; c=-c/(k*(n-2*D*F.u+(1+k)*F.u))
        for l in range(k): x=F.Sp(n,D-k+l+1).transpose()*x
        R=R+x*c
    return R
def planar_w(F,n,D,psi):
    """square of the planar functional <0|(e_D or f_D or T_D) T_0 phi>, times (n/3)^D, for normalised coordinate vectors psi at flux u"""
    L,_=space(n,D,F.Q); row=arb_mat(1,len(L)); k=n-3
    if k==1: pairs=[((D,),arb(1))]
    elif k==2: pairs=[((max(i,D-i),min(i,D-i)),(ar(Fraction(math.comb(D,i),2**D))/2).sqrt()) for i in range(D+1)]
    else: pairs=[(t,v) for t,v in Flux(arb(0)).Tr(D)]
    for J,v in pairs:
        if max(J)>F.Q: continue
        g=arb(1)
        for j in J: g*=F.P(j)
        for x,j,z in F.cJT(tuple(J),0,n,D): row[0,j]+=z*v*g.sqrt()
    F.J.clear(); y=row*psi; return y.transpose()*y*ar(Fraction(n,3)**D)
def Kblock(F,n,D,psi,cap):
    Z=arb_mat(psi.ncols(),psi.ncols()); c=(3+F.u)/(n+F.u-2*D*F.u)
    for M in range(D,cap+1):
        k=M-D; Z=Z+psi.transpose()*(F.X[n][M]*psi)*c
        if M==cap or k+1>n*F.Q-2*D: break
        psi=F.Sp(n,M+1).transpose()*psi; c=c/((k+1)*(n-(2*D+k)*F.u))
    return Z
def posdef(S):
    d=S.nrows(); V=arb_mat(d,d)
    for i in range(d): V[i,i]=arb(1)
    for it in range(12):
        E=V.transpose()*S*V; L=E.tolist()
        if any(L[i][i]<0 for i in range(d)): return False
        if all(L[i][i]>sum((abs(L[i][j]) for j in range(d) if j!=i),arb(0)) for i in range(d)): return True
        dg=[math.sqrt(max(float(L[i][i].mid()),1e-300)) for i in range(d)]; A=np.array([[float((L[i][j]/dg[i]/dg[j]).mid()) for j in range(d)] for i in range(d)])
        if not np.isfinite(A).all(): return False
        try: e,U=np.linalg.eigh((A+A.T)/2)
        except np.linalg.LinAlgError: return False
        W=(U/np.sqrt(np.maximum(e,1e-12)))/np.array(dg)[:,None]; V=V*arb_mat([[arb(float(x)) for x in r] for r in W])
    return False
def coefC(n,D,u):          # planar C_n coefficient times its flux ratio (Lemma 2.2 and section 2), used for the majorant only
    return None
def majorant(nd,R0,n,D,r,cap,Fp):
    """entrywise bound of |Y_ij(u)| for |u| <= r: every constant replaced by its modulus, 1-au by 1+a r, 1/(1-au) by 1/(1-a r);
    normal-ordered coefficients are bounded by the N-body matrix of |F|^dag |F| in the plane times the largest contraction factor"""
    psi=arb_mat([[abs(x) for x in row] for row in R0.tolist()]); wm=arb(1)
    for i in range(max(nd['mx'],nd['ms'])): wm*=1+i*r
    fl=Flux(-r); Z=arb_mat(psi.ncols(),psi.ncols()); c=(3+r)/(n-abs(2*D-1)*r); p2=psi
    for M in range(D,cap+1):
        k=M-D; key=(n,M)
        if key not in nd['abs']: nd['abs'][key]=Fp.FF(nd['f'],n,M,absG=True); Fp.J.clear()
        Z=Z+p2.transpose()*(nd['abs'][key]*p2)*c*wm
        if M==cap: break
        L,_=space(n,M,10**9); _,ix=space(n,M+1,10**9); d={}
        for j,x in enumerate(L):          # planar-normalised raising with 1-u m -> 1+r m
            for m in set(x): y=plus(minus(x,m),m+1); kk=(ix[y],j); d[kk]=d.get(kk,arb(0))+rt[m+1]*(1+m*r)*rt[x.count(m)]*rt[y.count(m+1)]
        p2=mat(d,len(ix),len(L))*p2; c=c/((k+1)*(n-(2*D+k)*r))
    # C_n part: planar value times prod(1+(D-1+i)r/n)/prod(1-i r/3)^2
    q=arb(1)
    for i in range(D): q*=(1+(D-1+i)*r/n)/(1-i*r/3)**2
    w=planar_w(Fp,n,D,R0); w=arb_mat([[abs(x) for x in row] for row in w.tolist()]); return Z+w*(q*(3*ar(Fraction(n-3,3)**D) if n<6 else 1))
if __name__=='__main__':
    import pricesB
    C=json.load(gzip.open(sys.argv[1],'rt')); ctl=sys.argv[2] if len(sys.argv)>2 else ''; q=C['q']; theta0=Fraction(C['theta']); bad=[]; nb=0
    print('B sha256 certificate',sha(sys.argv[1]),'programs',sha(os.path.abspath(__file__))[:16],sha(os.path.join(os.path.dirname(os.path.abspath(__file__)),'pricesB.py'))[:16],'python-flint',flint.__version__,'f2 limit',F2MAX,flush=True)
    nodes=[load(nd,q,ctl if i==0 or ctl=='K101' else '') for i,nd in enumerate(C['nodes'])]; say('nodes',len(nodes)); dd=lambda x: {} if ctl=='nodel' else {tuple(int(t) for t in k.split(',')):Fraction(v) for k,v in x.items()}
    for P in C['points']:
        Q=int(P['Q']); theta=Fraction(P.get('theta',theta0)); need(0<theta<1,'theta'); dims={}; nd=nodes[P['node']]; need(nd['mx']<=Q,'mode above Q'); F=Flux(arb(1)/Q,Q); F.coeffs(nd['f'],nd['caps']); dl=dd(P['del']); need(all(v>=0 for v in dl.values()),'negative del'); f=[]
        for n in (4,5,6):
            cap=nd['caps'][n==6]
            for D in range(min(cap,n*Q//2)+1):
                R=highest(F,n,D)
                if R is None: continue
                psi=R; dims[n,D]=R.ncols(); cc=R.transpose()*(F.CC[n][D]*R); S=cc*(1-ar(theta)) if n==6 else cc; a=nd['a'][n].get(D)
                if a: S=S+planar_w(F,n,D,R)*ar(a)
                e=dl.get((n,D))
                if e: S=S+pricesB.planarH(F,n,D,R,space)*ar(e); F.J.clear()
                S=S-Kblock(F,n,D,psi,cap); nb+=1
                if not posdef((S+S.transpose())*arb(0.5)): f.append((n,D))
        f2,f3=pricesB.point(Q,F.eta,nd,dl); f+=([] if f2<=ar(F2MAX) else ['F2'])+([] if f3<ar(theta) else ['F3']); ok=not f
        print(f"B point Q={Q} {'ok' if ok else 'REFUSED'} g>={dn(1-f2)} F3={up(f3)} theta={theta} {dimtag(dims)} failed {f[:8]} [{time.time()-T0:.0f}s]",flush=True)
        if not ok: bad.append(('Q',Q))
    if C['segs']:
        U0=min(Fraction(s['ua']) for s in C['segs']); U=max(Fraction(s['ub']) for s in C['segs']); d=int(C.get('chebB',18)); r=arb(0.066); pi=arb.pi(); c0=ar((U+U0)/2); cu=ar((U-U0)/2); h=(r-c0)/cu; rho=h+(h*h-1).sqrt(); assert 0<=U0<U and h>1 and max(n['caps'][0] for n in nodes)*U<=1; say('interpolation on',U0,U,'ellipse rho',float(rho),'nodes',d+1)
        F0=Flux(arb(0)); F0.H={}; cp=max(max(n['caps']) for n in nodes)
        us=[c0+cu*(pi*(2*i+1)/(2*d+2)).cos() for i in range(d+1)]; bw=[(-1)**i*(pi*(2*i+1)/(2*d+2)).sin() for i in range(d+1)]; R0={}; Y=[{} for _ in nodes]; et=[]
        for n in (4,5,6):
            for D in range(max(nd['caps'][n==6] for nd in nodes)+1):
                HH=arb_mat(len(space(n,D,10**9)[0]),len(space(n,D,10**9)[0]))
                for p in range(D+1): t=F0.Tm(p,n,D); HH=HH+t.transpose()*t
                F0.H[n,D]=HH; x=highest(F0,n,D)
                if x is not None: R0[n,D]=x
        for ni,nd in enumerate(nodes):
            nd['abs']={}; vals={}
            for u in us:
                F=Flux(u); F.coeffs(nd['f'],nd['caps'])
                for (n,D),R in R0.items():
                    cap=nd['caps'][n==6]
                    if D>cap: continue
                    L=space(n,D,10**9)[0]; psi=arb_mat([[x/math.prod([F.P(j) for j in L[i]],start=arb(1)).sqrt() for x in row] for i,row in enumerate(R.tolist())])
                    if D:
                        z=F.Sp(n,D)*psi
                        if not all(x.contains(0) and x.rad()<1e-40 for row in z.tolist() for x in row): bad.append('highest')
                    vals.setdefault((n,D),[]).append((psi.transpose()*(F.CC[n][D]*psi),Kblock(F,n,D,psi,cap)))
            Fp=Flux(arb(0)); worst=0
            for k,v in vals.items():
                M=majorant(nd,R0[k],k[0],k[1],r,nd['caps'][k[0]==6],Fp); err=M*(4*rho**(-d)/(rho-1)); worst=max([worst]+[float(x.upper()) for row in err.tolist() for x in row]); Y[ni][k]=(v,err)
            say('node',ni,'interpolated, worst error bound %.1e'%worst)
        def lag(x):            # Lagrange basis at exact rational x (barycentric, Chebyshev points)
            t=[b/(ar(x)-u) for b,u in zip(bw,us)]; s=sum(t,arb(0)); return [y/s for y in t]
        for si,sg in enumerate(C['segs']):
            a,b=nodes[sg['a']],nodes[sg['b']]; ua,ub=Fraction(sg['ua']),Fraction(sg['ub']); dl=dd(sg['del']); need(all(v>=0 for v in dl.values()),'negative del'); theta=Fraction(sg.get('theta',theta0)); need(0<theta<1,'theta'); dims={}; f=[]; pcs=int(sg.get('piecesB',2)); m=d+1; assert U0<=ua<ub<=U
            th=ar(theta); BI=[]
            V=[[Fraction(math.comb(m,j)*i**j*(m-i)**(m-j),m**m) for j in range(m+1)] for i in range(m+1)]; from flint import fmpq_mat
            Vi=fmpq_mat([[fmpq(x.numerator,x.denominator) for x in row] for row in V]).inv(); Vi=[[arb(Vi[j,i]) for i in range(m+1)] for j in range(m+1)]
            for pc in range(pcs):
                xs=[ua+(ub-ua)*Fraction(pc*m+i,pcs*m) for i in range(m+1)]; BI.append([(x,lag(x),ar((x-ua)/(ub-ua))) for x in xs])
            for (n,D),R in R0.items():
                if D>max(a['caps'][n==6],b['caps'][n==6]): continue
                rr=R.ncols(); dims[n,D]=rr; W=planar_w(F0,n,D,R); H0=R.transpose()*(F0.H[n,D]*R); e=dl.get((n,D),0); nb+=1; bl=True
                for lst in BI:
                    vals=[]
                    for x,lg,s in lst:
                        S=H0*ar(e)+W*((1-s)*ar(a['a'][n].get(D,0))+s*ar(b['a'][n].get(D,0)))
                        for N,y in ((sg['a'],1-s),(sg['b'],s)):
                            have=(n,D) in Y[N]; src=Y[N][n,D] if have else Y[sg['b'] if N==sg['a'] else sg['a']][n,D]
                            for (cc,kk),l in zip(src[0],lg):
                                S=S+cc*(l*y*(1-th if n==6 else 1))
                                if have: S=S-kk*(l*y)
                        vals.append(S)
                    er=Y[sg['a']].get((n,D),(0,arb_mat(rr,rr)))[1]+Y[sg['b']].get((n,D),(0,arb_mat(rr,rr)))[1]; E=arb_mat([[arb(0,float(x.upper())*1.0001) for x in row] for row in er.tolist()])
                    for j in range(m+1):
                        Z=E
                        for i in range(m+1): Z=Z+vals[i]*Vi[j][i]
                        if not posdef((Z+Z.transpose())*arb(0.5)): bl=False; break
                    if not bl: break
                if not bl: f.append((n,D))
            f2,f3=pricesB.segment(ua,ub,a,b,dl); f+=([] if f2<=ar(F2MAX) else ['F2'])+([] if f3<ar(theta) else ['F3']); ok=not f
            print(f"B segment {si} u in [{ua},{ub}] {'ok' if ok else 'REFUSED'} g>={dn(1-f2)} F3={up(f3)} theta={theta} {dimtag(dims)} failed {f[:8]} [{time.time()-T0:.0f}s]",flush=True)
            if not ok: bad.append(('S',si))
    print('RESULT B',sys.argv[1].split('/')[-1],ctl,'REFUSED' if bad else 'VERIFIED','blocks',nb,'bad',bad[:6],f'time {time.time()-T0:.0f}s',flush=True)
