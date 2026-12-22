"""prices for verB.py (written separately from pricesA.py).  Integer fluxes one by one; only Q >= 5000 is treated with an interval of u.
tau_D(t) is computed from the Clebsch-Gordan series: product of a highest vector (spin 3Q/2) and a coherent vector (spin kQ/2)."""
import math
from fractions import Fraction
from functools import lru_cache
from flint import arb,fmpq,arb_mat
ar=lambda x: arb(fmpq(Fraction(x).numerator,Fraction(x).denominator))
CO={4:(2,1),5:(6,6),6:(42,54)}
@lru_cache(None)
def invth(D): return arb(1).exp()**D*ar(Fraction(math.factorial(D),D**D)) if D else arb(1)
def planarH(F,n,D,psi,space):
    Z=arb_mat(psi.ncols(),psi.ncols())
    for p in range(min(D,3*F.Q)+1):
        L=space(n-3,D-p,F.Q)[0]
        if not L: continue
        y=(F.Tm(p,n,D)*psi).tolist(); y=arb_mat([[x*(F.P3(p)*math.prod([F.P(j) for j in s],start=arb(1))).sqrt() for x in row] for s,row in zip(L,y)]); Z=Z+y.transpose()*y
    return Z
def fall(x,D):
    r=arb(1)
    for i in range(D): r*=x-i
    return r
def eta_terms(nd):
    if 'et' not in nd:
        l={}
        for ch,t,ops,G in nd['f']:
            for i,(I,J,p,w) in enumerate(ops):
                if J: continue
                for j,(I2,J2,p2,w2) in enumerate(ops):
                    if not J2 and p2==p and sorted(I2)==sorted(I) and G[i][j]!=0: k=(p,tuple(sorted(I))); l[k]=l.get(k,arb(0))+w*w2*arb(G[i][j])*math.prod(math.factorial(I.count(x)) for x in set(I))
        nd['et']=l
    return nd['et']
def eta(nd,u):
    top=30; P=[arb(1)]; P3=[arb(1)]
    for i in range(top): P.append(P[-1]*(1-u*i)); P3.append(P3[-1]*(1-u*i/3))
    return sum((v*P3[p]*math.prod([P[i] for i in I],start=arb(1)) for (p,I),v in eta_terms(nd).items()),arb(0))
def tau_series(k,D,t,Q):
    A=3*Q; B=k*Q; s0=ar(Fraction(math.perm(A,D),math.perm(A+B-D+1,D))); tot=arb(0); g=Fraction(1); y=1-t
    for q in range(D,B+1):
        m=q-D
        if m: g*=Fraction((D+m)*(B-D-m+1),m*(A+B-2*D-m+1))
        tot+=ar(g*math.comb(B,q))*t**q*(y**(B-q) if B>q else 1)
    return s0*tot
def tau_float(k,D,t,Q):
    A=3*Q; B=k*Q; lg=math.lgamma; tot=0.0; g=0.0
    for q in range(D,B+1):
        m=q-D
        if m: g+=math.log((D+m)*(B-D-m+1)/(m*(A+B-2*D-m+1)))
        if t==1 and q<B: continue
        tot+=math.exp(g+lg(B+1)-lg(q+1)-lg(B-q+1)+q*math.log(t)+((B-q)*math.log(1-t) if q<B else 0))
    return tot
def point_price(n,D,Q):
    k=n-3; t=max([Fraction(j,160) for j in range(1,161)],key=lambda t: tau_float(k,D,float(t),Q)); tt=ar(t)
    pi=ar(Fraction(n*Q+1-2*D,3*Q+1))/tau_series(k,D,tt,Q); A=3*Q; mu=arb(0)
    for j in range(A+1):
        v=ar(Fraction(math.comb(A,j))*t**j*(1-t)**(A-j))
        if v.upper()>mu: mu=arb(v.upper())
    return pi,mu
def wratio(n,D,Q):         # flux ratio of w w^T
    k=n-3; r=arb(1)
    for i in range(D): r*=ar(Fraction(n*Q-(D-1+i),n*Q)/(Fraction(k*Q-i,k*Q)*Fraction(3*Q-i,3*Q)))
    return r
def allowance(n,D,Q):      # price of delta * H at integer flux
    k=n-3; c=[ar(Fraction((Q+1)**k,math.factorial(k)))]
    if D<=Q: c.append(ar(Fraction(n*Q+1-2*D,3*Q+1)*Fraction(math.comb(D+k-1,k-1),math.factorial(k))*Fraction(Q**D,math.perm(Q,D)))*invth(D))
    return min(c,key=lambda z: float(z.mid()))
def point(Q,et,nd,dl):
    e2=eta(nd,arb(1)/Q); assert (e2-et).contains(0); f2=et; f3=arb(0)
    for n in (4,5):
        k=n-3
        for D in range(1,k*Q+1):
            v=nd['a'][n].get(D,0); c=arb(0)
            if v: c+=ar(v)/wratio(n,D,Q)
            if D>nd['caps'][0] and D%2: c+=ar(3*Fraction(math.perm(k*Q,D),math.perm(3*Q,D)))
            if v or (D>nd['caps'][0] and D%2): p,m=point_price(n,D,Q); f2+=c*p*(2 if n==4 else 1); f3+=c*p*m*(1 if n==4 else 2)
        assert not any(D>k*Q and v for D,v in nd['a'][n].items()) and not nd['a'][n].get(0,0)
    for (n,D),v in dl.items(): p=allowance(n,D,Q)*ar(v); f2+=CO[n][0]*p; f3+=CO[n][1]*p
    return f2,f3
def tau_lower(k,D,s,u):
    """lower bound of tau_D(t) at t = s u (Jensen, Lemma 4.3); u an arb, exact 1/Q or an interval at 0"""
    r=arb(1)
    for i in range(D): r*=(k-i*u)*(3-i*u)/((3+k)-(D-1+i)*u)
    t=ar(s)*u
    if not t<1: return None
    lo=-(1-t).log()/t if t.rad()<1e-60 and t>0 else arb(1).union(1/(1-arb(t.upper())))      # 1 <= -log(1-t)/t <= 1/(1-t)
    return r*ar(s)**D/math.factorial(D)*(-ar(s)*lo*(3-D*u)*(k-D*u)/((3+k)-2*D*u)).exp()
def mode_bound(l,A):
    """bound of max_q Bin(A',t)(q) for A' >= A, A' t = l, through the pmf at its best point"""
    q=int(l)
    if q==0 or 2*l*(A+1)>A*A: return arb(1)
    v=ar(Fraction(math.comb(A,q)))*(ar(Fraction(q,A))**q)*(ar(Fraction(A-q,A))**(A-q)); return v
def tau_cg(k,D,t,Q,ball=True):
    """the Clebsch-Gordan series of tau_series by a two-term recurrence (all terms positive)"""
    A=3*Q; B=k*Q; one=arb(1) if ball else 1.0; t=ar(t) if ball else float(t); r=t/(1-t); z=one; tot=one
    lg=0.0
    for q in range(D+1,B+1):
        m=q-D; z=z*((D+m)*(B-D-m+1)*(B-q+1))/(m*(A+B-2*D-m+1)*q)*r; tot=tot+z
        if not ball and tot>1e200: z/=1e200; tot/=1e200; lg+=math.log(1e200)
    if ball: return ar(Fraction(math.perm(A,D)*math.comb(B,D),math.perm(A+B-D+1,D)))*t**D*(1-t)**(B-D)*tot
    return D*math.log(t)+(B-D)*math.log(1-t)+math.log(tot)+lg
_cp={}
def int_price(n,D,Q):
    """(pi,mu) at integer flux Q, t near the optimum of the float series"""
    if (n,D,Q) not in _cp:
        k=n-3; x=Fraction(D*(3+k),3*k*Q); c=[x*Fraction(j,20) for j in (17,19,20,21,22,23,25,27,30)]+[Fraction(j,20) for j in (8,11,14,16,17,18,19)]; c=[t for t in c if t<=Fraction(24,25)]; t=max(c,key=lambda t: tau_cg(k,D,t,Q,False))
        A=3*Q; tt=ar(t); z=(1-tt)**A; mu=arb(z.upper())
        for j in range(1,A+1):
            z=z*(A-j+1)/j*tt/(1-tt)
            if z.upper()>mu: mu=arb(z.upper())
        _cp[n,D,Q]=(ar(Fraction(n*Q+1-2*D,3*Q+1))/tau_cg(k,D,t,Q),mu)
    return _cp[n,D,Q]
def segment_int(ua,ub,a,b,dl,top=61):
    """every integer Q with 1/Q in [ua,ub], ua >= 1/200"""
    c5=max(a['caps'][0],b['caps'][0]); f2=arb(-1); f3=arb(-1); n_q=0; far=sum((3*ar(Fraction(n-3,3)**D*Fraction(n,6))*arb(2).exp()*(D+1)**2 for n in (4,5) for D in range(top+1,260) if D%2),arb(0))*4
    for Q in range(1,math.floor(1/ua)+1):
        if not ua<=Fraction(1,Q)<=ub: continue
        assert Q>c5; n_q+=1; x=ar((Fraction(1,Q)-ua)/(ub-ua)); u=arb(1)/Q; y=eta(a,u)*(1-x)+eta(b,u)*x+far; z=far
        for n in (4,5):
            k=n-3; assert not a['a'][n].get(0,0) and not b['a'][n].get(0,0) and max(list(a['a'][n])+list(b['a'][n])+[0])<=c5
            for D in range(1,min(top,k*Q)+1):
                va,vb=a['a'][n].get(D,0),b['a'][n].get(D,0); c=arb(0)
                if va or vb: c+=(ar(va)*(1-x)+ar(vb)*x)/wratio(n,D,Q)
                if D>c5 and D%2: c+=ar(3*Fraction(math.perm(k*Q,D),math.perm(3*Q,D)))
                if va or vb or (D>c5 and D%2): p,m=int_price(n,D,Q); y+=c*p*(2 if n==4 else 1); z+=c*p*m*(1 if n==4 else 2)
        for (n,D),v in dl.items(): p=allowance(n,D,Q)*ar(v); y+=CO[n][0]*p; z+=CO[n][1]*p
        f2=arb(max(f2.upper(),y.upper())); f3=arb(max(f3.upper(),z.upper()))
    assert n_q>0; return f2,f3
def segment(ua,ub,a,b,dl):
    if ua>=Fraction(1,200): return segment_int(ua,ub,a,b,dl)
    c5=max(a['caps'][0],b['caps'][0]); al=[(n,D) for n in (4,5) for D in range(1,c5+1) if a['a'][n].get(D,0) or b['a'][n].get(D,0)]; tl=[(n,D) for n in (4,5) for D in range(c5+1,100) if D%2]
    Q0=math.ceil(1/ub); big=5000; Qs=[] ; um=float(ub+ua)/2; ch={}
    if ua==0: Qs=list(range(Q0,max(big,Q0)))
    else: Qs=list(range(Q0,math.floor(1/ua)+1))
    us=[(arb(1)/Q,Q) for Q in Qs]
    if ua==0: N=160; us+=[(arb(fmpq(i,N*max(big,Q0))).union(arb(fmpq(i+1,N*max(big,Q0)))),None) for i in range(N)]
    for n,D in al+tl:
        k=n-3; x0=D*(3+k)/(3*k); best=(-1e99,None)
        for j in range(20,61):
            s=Fraction(D*(3+k)*j,3*k*40); t=float(s)*um
            if float(s)*float(ub)>=0.98: break
            v=D*math.log(float(s))-float(s)*(-math.log(1-t)/t)*(3-D*um)*(k-D*um)/((3+k)-2*D*um)
            if v>best[0]: best=(v,s)
        ch[n,D]=(best[1],mode_bound(3*best[1],3*Q0) if best[1] else None)
    out2=arb(-1); out3=arb(-1); cr={(n,D):3*ar(Fraction(n-3,3)**D*Fraction(n,6))*arb(2).exp()*(D+1)**2 for n in (4,5) for D in range(c5+1,260) if D%2}; far=sum((v for (n,D),v in cr.items() if D>=100),arb(0))*2; assert float(far.mid())<1e-9; far=far*2
    for u,Q in us:
        x=(u-ar(ua))/ar(ub-ua); f2=eta(a,u)*(1-x)+eta(b,u)*x+far; f3=far
        for n,D in al:
            k=n-3; v=ar(a['a'][n].get(D,0))*(1-x)+ar(b['a'][n].get(D,0))*x; r=arb(1)
            for i in range(D): r*=(1-(D-1+i)*u/n)/((1-i*u/k)*(1-i*u/3))
            p=(n+u-2*D*u)/(3+u)/tau_lower(k,D,ch[n,D][0],u)*v/r; f2+=p*(2 if n==4 else 1); f3+=p*ch[n,D][1]*(1 if n==4 else 2)
        for n,D in tl:
            k=n-3
            if Q and D>k*Q: continue
            p=cr[n,D]; m=arb(1); s=ch[n,D][0]
            if s and D*u<k:
                tt=tau_lower(k,D,s,u)
                if tt is not None:
                    cc=arb(3)
                    for i in range(D): cc*=(k-i*u)/(3-i*u)
                    z=cc*(n+u-2*D*u)/(3+u)/tt
                    if z<p: p=z; m=ch[n,D][1]
            f2+=p*(2 if n==4 else 1); f3+=p*m*(1 if n==4 else 2)
        for (n,D),v in dl.items():
            k=n-3
            if Q: p=allowance(n,D,Q)
            else:
                p=(n+u-2*D*u)/(3+u)*ar(Fraction(math.comb(D+k-1,k-1),math.factorial(k)))*invth(D)
                for i in range(D): p=p/(1-i*u)
            f2+=CO[n][0]*p*ar(v); f3+=CO[n][1]*p*ar(v)
        if not f2.is_finite(): return f2,f3
        out2=arb(max(out2.upper(),f2.upper())); out3=arb(max(out3.upper(),f3.upper()))
    return out2,out3
