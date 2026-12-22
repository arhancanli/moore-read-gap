#!/usr/bin/env python3
"""Exact diagonalisation on the sphere (floating point; not used in the proof), H = sum over triples of the projector on spin 3Q/2, coefficient one.
Every multiplet has a member in the sector L_z = 0 (or 1/2), so that sector gives the smallest positive energy over the whole space, and the number of
zero eigenvalues there is the number of zero-energy multiplets, compared with occupation patterns n_j+n_{j+1} <= 2.
usage: python3 exact_diagonalisation.py MAXDIM   (the log was made with MAXDIM = 3200)"""
import numpy as np, math, itertools, time, sys
import scipy.sparse as sp, scipy.sparse.linalg as sl
t0=time.time()
def sector(N,Q,M):
    lvl={(0,0):np.zeros((1,0),dtype=np.int8)}     # rows = nondecreasing index lists, built from the largest index down
    memo={}
    def rec(n,hi,rem):
        if (n,hi,rem) in memo: return memo[n,hi,rem]
        if n==0: r=np.zeros((1 if rem==0 else 0,0),dtype=np.int8)
        elif rem<0 or rem>n*hi: r=np.zeros((0,n),dtype=np.int8)
        else: r=np.concatenate([np.hstack([(b:=rec(n-1,x,rem-x)),np.full((len(b),1),x,dtype=np.int8)]) for x in range(hi+1)])
        memo[n,hi,rem]=r; return r
    L=rec(N,Q,M); O=np.zeros((len(L),Q+1),dtype=np.int64)
    for j in range(Q+1): O[:,j]=(L==j).sum(1)
    return O
def ham(N,Q,M,free=False):
    O=sector(N,Q,M); d=len(O); pw=(N+1)**np.arange(Q+1,dtype=object); assert (N+1)**(Q+1)<2**63; pw=pw.astype(np.int64); H=sp.csr_matrix((d,d)); Ts=[]
    for p in range(3*Q+1):
        if M-p<0 or M-p>(N-3)*Q: continue
        O2=sector(N-3,Q,M-p); key=O2@pw; od=np.argsort(key); ks=key[od]; r=[];c=[];v=[]
        for i,j in itertools.combinations_with_replacement(range(Q+1),2):
            k=p-i-j
            if k<j or k>Q: continue
            A=O.copy(); w=np.ones(d)
            for x in (i,j,k): w*=np.sqrt(np.maximum(A[:,x],0)); A[:,x]-=1
            I=np.nonzero(w)[0]
            if not len(I): continue
            m=6//math.prod(math.factorial((i,j,k).count(x)) for x in {i,j,k}); co=m*math.sqrt(math.comb(Q,i)*math.comb(Q,j)*math.comb(Q,k)/math.comb(3*Q,p)/6)
            r.append(od[np.searchsorted(ks,A[I]@pw)]); c.append(I); v.append(co*w[I])
        if r:
            T=sp.csr_matrix((np.concatenate(v),(np.concatenate(r),np.concatenate(c))),shape=(len(O2),d))
            if free: Ts.append(T)
            else: H=H+T.T@T
    if free:
        T=sp.vstack(Ts).tocsr(); del Ts; Tt=T.T.tocsr(); return O,sl.LinearOperator((d,d),matvec=lambda x: Tt@(T@x),dtype=float)
    return O,H.tocsr()
def run(N,Q):
    M=N*Q//2; O,H=ham(N,Q,M,math.comb(N+Q,N)/math.sqrt(2*math.pi*N*Q*(N+Q+1)/12)>20000); d=len(O); z=int(((O[:,:-1]+O[:,1:]).max(1)<=2).sum()) if Q else 0
    if d<=3200: e=np.linalg.eigvalsh(H.toarray())
    else: e=np.sort(sl.eigsh(H,k=z+3,which='SA',tol=1e-9,ncv=max(60,3*z+30),maxiter=20000,return_eigenvectors=False))
    k=int((e<1e-7).sum()); return d,k,z,e[k]
if __name__=='__main__':
    rows=[]; mx=int(sys.argv[1])
    for N in range(4,15):
        for Q in range(2,31):
            if (N+1)**(Q+1)>=2**63: continue
            est=math.comb(N+Q,N)/math.sqrt(2*math.pi*max(N*Q*(N+Q+1)/12,1))
            if est>(230000 if Q==N-2 else 22000 if Q in(N-3,N-1) else mx): continue
            d,k,z,g=run(N,Q); rows.append((N,Q,d,k,z,g)); print(f'N={N} Q={Q} dim {d} zero multiplets {k} pattern {z} gap {g:.5f} {"MR" if Q==N-2 else ""} [{time.time()-t0:.0f}s]',flush=True)
    print('RESULT cases',len(rows),'kernel = pattern count in',sum(r[3]==r[4] for r in rows),'least gap',min((r[5],r[0],r[1]) for r in rows),'MR even',[(r[0],round(r[5],4)) for r in rows if r[1]==r[0]-2 and r[0]%2==0],'MR odd (E0)',[(r[0],round(r[5],4)) for r in rows if r[1]==r[0]-2 and r[0]%2],'zero modes at MR flux',[r[3] for r in rows if r[1]==r[0]-2])
