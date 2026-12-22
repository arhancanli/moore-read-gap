"""prices of the explicit-flux theorem in ball arithmetic (used by verA.py only).  See EXPLICIT-20261222.md, sections 3 and 4."""
import math
from flint import arb,fmpq,fmpz
AK={4:(2,1),5:(6,6),6:(42,54)}            # (a_k,b_k) of Lemma 4.6
def ball(a,b): return arb(a).union(arb(b))
def ub(x): return arb(x.upper())
def pr(u,D,c=1):
    r=arb(1)
    for i in range(D): r*=1-u*i/c
    return r
def ph(u,D,n):
    r=arb(1)
    for i in range(D): r*=1-u*(D-1+i)/n
    return r
def G(m): m=arb(m); return ((m+1).lgamma()+m-(m*m.log() if m>0 else 0)).exp()
def thinv(D): return arb(D).exp()*arb(math.factorial(D))/arb(D)**D if D else arb(1)
def jensen(n,D,u,sg):
    """upper bound of pi/ratioW for t = x sg u (formula of section 3); None if t >= 1 somewhere"""
    k=n-3; x=fmpq(D*(3+k),3*k)*sg; t=arb(x)*u
    if not t<1: return None
    hi=arb(t.upper()); lo=arb(t.lower()); Lh=-(1-hi).log()/hi if hi>0 else arb(1); f=(-(1-lo).log()/lo if lo>0 else arb(1)).union(Lh)      # L is increasing
    E=(3-D*u)*(k-D*u)/((3+k)-2*D*u); r=(n+u-2*D*u)/(3+u)
    return r*arb(math.factorial(D))/(arb(sg)*D)**D*(arb(x)*f*E).exp()
def bestsg(n,D,u0):
    k=n-3; x0=D*(3+k)/(3*k); E=(3-D*u0)*(k-D*u0)/((3+k)-2*D*u0); best=(1e99,None)
    for j in range(50,161):
        s=j/100; t=x0*s*u0
        if t>=0.97: break
        v=-D*math.log(s)+x0*s*(-math.log(1-t)/t if t>1e-12 else 1)*E
        if v<best[0]: best=(v,fmpq(j,100))
    return best[1]
def museg(n,D,sg,ubq):
    """max_q Bin(3Q,t)(q), t = x sg/Q, for every integer Q >= 1/ubq"""
    k=n-3; l=fmpq(D*(3+k),k)*sg; Q0=int(math.ceil(1/float(ubq)-1e-9)); A=3*Q0; q=int(math.floor(float(l)))
    if fmpq(q)>l: q-=1
    if 2*(A+1)*l/A>A: return arb(1)       # t(A+1) <= A/2 needed
    v=thinv(q)**-1*G(A)/G(A-q) if q else arb(1); return v if v<1 else arb(1)
def crude(n,D): k=n-3; return 3*arb(fmpq(k,3))**D*arb(fmpq(n,6))*arb(2).exp()*(D+1)**2
def delp(n,D,u,u_hi):
    k=n-3; c=[]
    if D*u<1: c.append((n+u-2*D*u)/(3+u)*math.comb(D+k-1,k-1)*thinv(D)/math.factorial(k)/pr(u,D))
    if u>0: c.append((1/u+1)**k/math.factorial(k))
    return min(c,key=lambda z: float(z.upper()))
def acc(c): return [arb(0),arb(0)]
def tau_rec(n,D,t,Q):
    """tau_D(t) of Lemma 4.3 as a sum of positive terms, by recurrence, in balls"""
    k=n-3; A=3*Q; B=k*Q; a=A-D; b=B-D; y=1-arb(t); z=arb(1); s=arb(1)
    for j in range(b): z=z*((a-j)*(b-j))/((j+1)*(j+1))*y; s+=z
    return arb(fmpq(fmpz(math.comb(B,D)*math.perm(A,D)),fmpz(math.perm(A+B-D+1,D)*math.comb(a+b,a))))*arb(t)**D*s
def mode(A,t):
    """max_j Bin(A,t)(j), attained at j = floor((A+1)t)"""
    z=t*(A+1); j=min(A,int(z.p//z.q)); return arb((arb(math.comb(A,j))*arb(t)**j*((1-arb(t))**(A-j) if A>j else 1)).upper())
_IP={}
def intprice(n,D,Q):
    """(pi_D, mu_D) at the integer flux Q; t is chosen in floating point, the prices are balls"""
    if (n,D,Q) in _IP: return _IP[n,D,Q]
    import numpy as np
    k=n-3; a=3*Q-D; b=k*Q-D; c=[fmpq(D*(3+k)*j,3*k*40*Q) for j in range(28,72,2)]+[fmpq(j,40) for j in range(1,40)]; c=[t for t in c if t<fmpq(995,1000)]; tf=np.array([float(t) for t in c]); j=np.arange(b)
    lc=np.concatenate([[0.0],np.cumsum(np.log((a-j)*(b-j)/(j+1.0)**2))]); L=lc[None,:]+np.arange(b+1)[None,:]*np.log1p(-tf)[:,None]; m=L.max(1); t=c[int(np.argmax(D*np.log(tf)+m+np.log(np.exp(L-m[:,None]).sum(1))))]
    _IP[n,D,Q]=(arb(fmpq(n*Q+1-2*D,3*Q+1))/tau_rec(n,D,t,Q),mode(3*Q,t)); return _IP[n,D,Q]
def seg_int(ua,ub_,Na,Nb,dl,top=61):
    """segments with u_a >= 1/200: every integer Q with 1/Q in [ua,ub], prices from the exact sum of Lemma 4.3; odd D > top by the crude bound"""
    c5=max(Na.caps[0],Nb.caps[0]); Q0=int(-((-ub_.q)//ub_.p)); Q1=int(ua.q//ua.p); assert Q0<=Q1 and Q0>c5 and fmpq(1,Q0)<=ub_ and fmpq(1,Q1)>=ua and fmpq(1,Q1+1)<ua and (Q0==1 or fmpq(1,Q0-1)>ub_)
    rest=sum((crude(n,D)*2 for n in (4,5) for D in range(top+2,200,2)),arb(0))*2; f2=f3=None; first=None; Ds=[(n,D) for n in (4,5) for D in range(0,c5+1) if Na.a[n].get(D,0)!=0 or Nb.a[n].get(D,0)!=0]; assert all(D>=1 for n,D in Ds)
    for Q in range(Q0,Q1+1):
        u=arb(1)/Q; s=arb((fmpq(1,Q)-ua)/(ub_-ua)); e=Na.eta(u)*(1-s)+Nb.eta(u)*s; A=[arb(0),arb(0)]; T=[rest,rest]; L=[arb(0),arb(0)]
        for n,D in Ds:
            k=n-3; v=arb(Na.a[n].get(D,fmpq(0)))*(1-s)+arb(Nb.a[n].get(D,fmpq(0)))*s; p,m=intprice(n,D,Q); p=p*v*pr(u,D,k)*pr(u,D,3)/ph(u,D,n)
            if n==4: A[0]+=2*p; A[1]+=p*m
            else: A[0]+=p; A[1]+=2*p*m
        for n in (4,5):
            k=n-3
            for D in range(c5+1,min(top,k*Q)+1):
                if D%2==0: continue
                p,m=intprice(n,D,Q); p=p*3*arb(fmpq(k,3))**D*pr(u,D,k)/pr(u,D,3)
                if n==4: T[0]+=2*p; T[1]+=p*m
                else: T[0]+=p; T[1]+=2*p*m
        for (n,D),v in dl.items(): p=delp(n,D,u,None)*arb(v); L[0]+=AK[n][0]*p; L[1]+=AK[n][1]*p
        y=e+A[0]+T[0]+L[0]; z=A[1]+T[1]+L[1]; f2=y if f2 is None else arb(max(f2.upper(),y.upper())); f3=z if f3 is None else arb(max(f3.upper(),z.upper()))
        if first is None: first=[float(v.mid()) for v in (e,A[0],T[0],L[0],A[1],T[1],L[1])]
    return arb(f2.upper()),arb(f3.upper()),f'Q={Q0}..{Q1}, at Q={Q0}: eta %.5f a %.5f tail %.5f del %.5f | %.5f %.5f %.5f'%tuple(first)
def seg_costs(ua,ub_,Na,Nb,dl,M=300):
    if ua>=fmpq(1,200): return seg_int(ua,ub_,Na,Nb,dl)
    cap5=max(Na.caps[0],Nb.caps[0]); um=float(ua+ub_)/2; Ds={(n,D) for N in (Na,Nb) for n in (4,5) for D in N.a[n]}; Ds={(n,D) for n,D in Ds if Na.a[n].get(D,0)!=0 or Nb.a[n].get(D,0)!=0}; assert all(D>=1 for n,D in Ds)
    sg={(n,D):bestsg(n,D,um) for n,D in Ds}; mu={z:museg(*z,sg[z],ub_) for z in sg}
    tl=[(n,D) for n in (4,5) for D in range(cap5+1,122) if D%2]; ts={}
    for z in tl:
        s=bestsg(*z,float(ub_)); ts[z]=(s,museg(*z,s,ub_)) if s is not None else None
    f2=None; f3=None; parts=[0,0,0,0]
    rest=sum((crude(n,D)*2 for n in (4,5) for D in range(123,200,2)),arb(0))*2
    for i in range(M):
        x0=ua+(ub_-ua)*i/M; x1=ua+(ub_-ua)*(i+1)/M; u=ball(x0,x1); s=(u-arb(ua))/arb(ub_-ua); ea=Na.eta(u); eb=Nb.eta(u); e=ea+(eb-ea)*s; A=[arb(0),arb(0)]; T=[rest,rest]; L=[arb(0),arb(0)]
        for n,D in Ds:
            a=arb(Na.a[n].get(D,fmpq(0)))*(1-s)+arb(Nb.a[n].get(D,fmpq(0)))*s; p=jensen(n,D,u,sg[n,D]); assert p is not None; p=p*a
            if n==4: A[0]+=2*p; A[1]+=p*mu[n,D]
            else: A[0]+=p; A[1]+=2*p*mu[n,D]
        for n,D in tl:
            c=crude(n,D); h=c; m=arb(1)
            if ts[n,D]:
                j=jensen(n,D,u,ts[n,D][0])
                if j is not None and D*u<n-3:
                    j=j*3*arb(fmpq(n-3,3))**D*ph(u,D,n)/pr(u,D,3)**2
                    if j<c: h=j; m=ts[n,D][1]
            if n==4: T[0]+=2*h; T[1]+=h*m
            else: T[0]+=h; T[1]+=2*h*m
        for (n,D),v in dl.items():
            p=delp(n,D,u,ub_)*arb(v); L[0]+=AK[n][0]*p; L[1]+=AK[n][1]*p
        y=e+A[0]+T[0]+L[0]; z=A[1]+T[1]+L[1]; f2=y if f2 is None else arb(max(f2.upper(),y.upper())); f3=z if f3 is None else arb(max(f3.upper(),z.upper()))
        if i==0: parts=[float(v.mid()) for v in (e,A[0],T[0],L[0],A[1],T[1],L[1])]
    return arb(f2.upper()),arb(f3.upper()),'at ua: eta %.5f a %.5f tail %.5f del %.5f | %.5f %.5f %.5f'%tuple(parts)
def tauexact(n,D,t,Q):
    k=n-3; A=3*Q; B=k*Q; a=A-D; b=B-D; s=arb(0); y=1-t
    for j in range(b+1): s+=arb(math.comb(a,j)*math.comb(b,j))*(y**j if j else 1)
    return arb(fmpq(fmpz(math.comb(B,D)*math.perm(A,D)),fmpz(math.perm(A+B-D+1,D)*math.comb(a+b,a))))*t**D*s
def ftau(n,D,t,Q):
    k=n-3; a=3*Q-D; b=k*Q-D; lb=lambda x,y: math.lgamma(x+1)-math.lgamma(y+1)-math.lgamma(x-y+1); L=[lb(a,j)+lb(b,j)+(j*math.log(1-t) if t<1 else (0 if j==0 else -1e9)) for j in range(b+1)]; m=max(L)
    return D*math.log(t)+m+math.log(sum(math.exp(x-m) for x in L))
def ptprice(n,D,Q):
    """pi and mu at a single flux, t chosen on a grid"""
    k=n-3; ts=[fmpq(j,200) for j in range(1,200)]+([fmpq(1)] if D==k*Q else []); t=max(ts,key=lambda t: ftau(n,D,float(t),Q))
    pi=arb(fmpq(n*Q+1-2*D,3*Q+1))/tauexact(n,D,arb(t),Q); A=3*Q
    mu=arb(max((arb(math.comb(A,j))*arb(t)**j*((1-arb(t))**(A-j) if A>j else 1) for j in range(A+1)),key=lambda z: float(z.upper())).upper()); return pi,mu
def pt_costs(Q,N,dl):
    u=arb(1)/Q; cap5=N.caps[0]; e=N.eta(u); A=[arb(0),arb(0)]; T=[arb(0),arb(0)]; L=[arb(0),arb(0)]
    for n in (4,5):
        for D,v in N.a[n].items():
            if v==0: continue
            k=n-3; assert 1<=D<=k*Q; p,m=ptprice(n,D,Q); p=p*arb(v)*pr(u,D,k)*pr(u,D,3)/ph(u,D,n)
            if n==4: A[0]+=2*p; A[1]+=p*m
            else: A[0]+=p; A[1]+=2*p*m
        for D in range(cap5+1,(n-3)*Q+1):
            if D%2==0: continue
            k=n-3; p,m=ptprice(n,D,Q); p=p*3*arb(fmpq(k,3))**D*pr(u,D,k)/pr(u,D,3)
            if n==4: T[0]+=2*p; T[1]+=p*m
            else: T[0]+=p; T[1]+=2*p*m
    for (n,D),v in dl.items(): p=delp(n,D,u,u)*arb(v); L[0]+=AK[n][0]*p; L[1]+=AK[n][1]*p
    return arb((e+A[0]+T[0]+L[0]).upper()),arb((A[1]+T[1]+L[1]).upper()),'eta %.5f a %.5f tail %.5f del %.5f | %.5f %.5f %.5f'%tuple(float(v.mid()) for v in (e,A[0],T[0],L[0],A[1],T[1],L[1]))
