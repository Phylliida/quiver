# Mechanical checks of the Target-A undecidability construction ('prover logs 33.txt') on random small instances.
import random, sys
from math import gcd
from functools import reduce
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut
def bud(B,v,k): return sum(max(B[k][j],0)*v[j] for j in range(len(B)))
def perm(B,s): return [[B[s[i]][s[j]] for j in range(len(B))] for i in range(len(B))]
def build(m, frames, D, E):
    S=2*m; nc=2*S                                  # sites s=0..S-1 (block i: sites 2i,2i+1), controls 2s+eps
    P=[[(-1)**(e+h)*E[s][t] for t in range(S) for h in (0,1)] for s in range(S) for e in (0,1)]
    coef=[]
    for d in frames: coef.append([2*d[k//2] for k in range(nc)])
    for i in range(m):
        Mi=[0]*nc; Ni=[0]*nc
        for off,(a,b) in enumerate(zip((1,-1,1,-1),(1,-1,-1,1))): Mi[4*i+off]=2*a; Ni[4*i+off]=2*b
        coef+= [Mi,Ni]
    coef+= [[-x for x in r] for r in coef]          # negative copies
    nf=len(coef); n=nc+nf
    C=[[0]*n for _ in range(n)]
    for a in range(nc):
        for b in range(nc): C[a][b]=P[a][b]
    for f,r in enumerate(coef):
        for k in range(nc): C[nc+f][k]=r[k]; C[k][nc+f]=-r[k]
    return C,nc,nf
def rand_instance(m):
    S=2*m; D=[[0]*S for _ in range(S)]
    for s in range(S): D[s][s]=2
    for i in range(m):
        for j in range(i+1,m):
            al=-2*random.randint(1,3); be=-2*random.randint(1,3)
            for (s,t,val) in [(2*i,2*j,al),(2*i+1,2*j+1,al),(2*i,2*j+1,be),(2*i+1,2*j,be)]: D[s][t]=D[t][s]=val
    E=[[0]*S for _ in range(S)]
    for s in range(S):
        for t in range(s+1,S):
            if D[s][t]: x=random.choice((1,-1))*(-D[s][t]); E[s][t]=x; E[t][s]=-x
    frames=[]
    for a in range(4):
        d=[0]*S
        for i in range(m): y=random.randint(-5,5); d[2*i]=y; d[2*i+1]=-y
        frames.append(d)
    return D,E,frames
def sigma(D,s,y):
    z=[y[t]-D[s][t]*y[s] for t in range(len(y))]; z[s]=-y[s]; return z
ok_rows=ok_move=ok_kernel=ok_strict=ok_tri=ok_gcd=True
random.seed(5)
for trial in range(40):
    m=random.choice((2,3)); D,E,frames=rand_instance(m)
    C,nc,nf=build(m,frames,D,E); n=nc+nf
    ok_rows&=all(sum(r)==0 for r in C)
    # block move at a random block: mutate its 4 controls, swap labels within each site
    i=random.randrange(m); B=C
    for k in range(4*i,4*i+4): B=mut(B,k)
    sw=list(range(n)); sw[4*i],sw[4*i+1]=4*i+1,4*i; sw[4*i+2],sw[4*i+3]=4*i+3,4*i+2
    B=perm(B,sw)
    newframes=[sigma(D,2*i+1,sigma(D,2*i,d)) for d in frames]
    C2,_,_=build(m,newframes,D,E)
    ok_move&= (B==C2)
    # prime scaling + two heavy triangles per coefficient
    K=max(2,max(abs(x) for r in C for x in r[:nc]))
    primes=[p for p in range(K+1,10**5) if all(p%q for q in range(2,int(p**0.5)+1))][:3*nf]
    pf=primes[:nf]; qf=primes[nf:]
    N=n+4*nf; Bt=[[0]*N for _ in range(N)]
    lam=[1]*nc+pf
    for a in range(n):
        for b in range(n): Bt[a][b]=lam[a]*C[a][b]*lam[b]
    for f in range(nf):
        F=nc+f
        for h in range(2):
            a_=n+4*f+2*h; b_=a_+1; H=2*pf[f]*qf[2*f+h]
            for (u,w) in [(F,a_),(a_,b_),(b_,F)]: Bt[u][w]=H; Bt[w][u]=-H
    L=reduce(lambda x,y:x*y, pf)
    x=[L]*nc+[L//p for p in pf]+[L//pf[f] for f in range(nf) for _ in range(4)]
    ok_kernel&= all(sum(Bt[r][c]*x[c] for c in range(N))==0 for r in range(N)) and all(t>0 for t in x)
    ok_strict&= all(bud(Bt,x,k)>2*x[k] for k in range(N)) and all(e%2==0 for r in Bt for e in r)
    # gcd pattern: coefficient f has row gcd exactly 2 p_f; private vertices H; controls <= K
    g=[reduce(gcd,[abs(e) for e in Bt[r]]) for r in range(N)]
    ok_gcd&= all(g[nc+f]==2*pf[f] for f in range(nf)) and all(g[k]<=K for k in range(nc))
    # block move on the big matrix keeps triangles and lifts
    Bb=Bt
    for k in range(4*i,4*i+4): Bb=mut(Bb,k)
    sw2=list(range(N)); sw2[4*i],sw2[4*i+1]=4*i+1,4*i; sw2[4*i+2],sw2[4*i+3]=4*i+3,4*i+2
    Bb=perm(Bb,sw2)
    ok_tri&= all(Bb[r][c]==Bt[r][c] for r in range(n,N) for c in range(N)) and all(Bb[a][b]==lam[a]*C2[a][b]*lam[b] for a in range(n) for b in range(n))
print("all row sums of C zero:", ok_rows)
print("block move restores P, markers, negative copies, coefficient block; frames move by sigma_{i+} sigma_{i-}:", ok_move)
print("scaled+triangles: positive integer kernel vector:", ok_kernel, "; all budgets strict and all-even:", ok_strict)
print("row gcds: coefficient = 2p_f exactly, controls <= K:", ok_gcd)
print("block move on the big matrix: triangles intact, lifts the scaled move:", ok_tri)
