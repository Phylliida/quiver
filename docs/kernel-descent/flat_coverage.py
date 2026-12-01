# Coverage of the weak-source decidability theorem (FLAT-DECIDABILITY.md, Theorem 3).
# A class is covered iff it contains an all-even corank-1 quiver whose primitive kernel generator v is positive
# with weak budgets S_k(B,v) >= 2 v_k. Descent test: take the positive kernel generator, mutate at any k with
# S_k < 2 v_k; covered iff descent never produces a coordinate <= 0 (then it ends at a weak source).
import random, itertools, sys
from fractions import Fraction
from math import gcd
def mut(B,k):
    n=len(B); C=[r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else: C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return C
def kernel(B):
    n=len(B); M=[[Fraction(x) for x in r] for r in B]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,n) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; M[r]=[x/M[r][c] for x in M[r]]
        for i in range(n):
            if i!=r and M[i][c]!=0: M[i]=[a-M[i][c]*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]
    basis=[]
    for f in free:
        v=[Fraction(0)]*n; v[f]=Fraction(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        basis.append(v)
    return basis
def primitive(v):
    den=1
    for x in v: den=den*x.denominator//gcd(den,x.denominator)
    w=[int(x*den) for x in v]; g=0
    for x in w: g=gcd(g,abs(x))
    return [x//g for x in w]
def covered(B, maxsteps=10000):
    K=kernel(B)
    if len(K)!=1: return None            # Theorem 3 needs corank exactly 1
    v=primitive(K[0])
    if all(x<=0 for x in v): v=[-x for x in v]
    if not all(x>0 for x in v): return False
    n=len(B)
    for _ in range(maxsteps):
        k=next((k for k in range(n) if sum(max(B[k][j],0)*v[j] for j in range(n))<2*v[k]),None)
        if k is None: return True
        S=sum(max(B[k][j],0)*v[j] for j in range(n)); B=mut(B,k); v=v[:]; v[k]=S-v[k]
        if v[k]<=0: return False
    return None
def markovC(a,b,c): return a*a+b*b+c*c-a*b*c
if __name__=="__main__":
    # n = 3, exhaustive, even entries in [-2K, 2K]
    K=6; vals=range(-2*K,2*K+1,2); tot=cov=agree=0
    for x,y,z in itertools.product(vals,repeat=3):
        B=[[0,x,-z],[-x,0,y],[z,-y,0]]
        if x==y==z==0: continue
        tot+=1; c=covered(B)
        cyc = x*y*z!=0 and ((x>0)==(y>0)==(z>0))   # cyclic orientation 0->1->2->0 or reverse
        bbh = cyc and markovC(abs(x),abs(y),abs(z))<=4   # BBH: mutation-cyclic iff weights >=2 and C<=4
        cov+=bool(c); agree+=(bool(c)==bbh)
    print(f"n=3 even, |entries|<= {2*K}: {tot} quivers, covered {cov} ({100*cov/tot:.1f}%), agrees with BBH mutation-cyclic: {agree}/{tot}")
    random.seed(1)
    for n,ent,trials in [(5,[0,2,4],4000),(5,[2,4,6,8],4000),(7,[0,2,4],2000),(7,[2,4,6,8],2000),(9,[2,4,6,8],1000)]:
        res={True:0,False:0,None:0}
        for _ in range(trials):
            B=[[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1,n):
                    e=random.choice(ent)*random.choice((1,-1)); B[i][j]=e; B[j][i]=-e
            res[covered(B)]+=1
        print(f"n={n} even, |entries| in {ent}: covered {res[True]}/{trials} ({100*res[True]/trials:.1f}%), corank!=1 or undecided {res[None]}")
