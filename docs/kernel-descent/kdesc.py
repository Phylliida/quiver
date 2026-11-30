# Sanity check (numerics only): kernel-vector descent for even skew B with positive kernel vector v
# and strict budgets (sum_j pos(B_kj) v_j > 2 v_k for all k). Claim: from any T reachable from such a
# strict source S, greedy descent (mutate any k with budget_k < 2 v_k, transporting v) returns exactly to S,
# and v at T is the primitive positive kernel vector of T times gcd(v_S) when ker is 1-dimensional.
import random, math
from fractions import Fraction
pos=lambda x: x if x>0 else 0
def mutate(B,k):
    n=len(B); return [[-B[i][j] if (i==k or j==k) else B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j]) for j in range(n)] for i in range(n)]
def budget(B,v,k): return sum(pos(B[k][j])*v[j] for j in range(len(B)))
def transport(B,v,k): w=list(v); w[k]=budget(B,v,k)-v[k]; return w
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
    if len(free)!=1: return None
    f=free[0]; v=[Fraction(0)]*n; v[f]=Fraction(1)
    for i,c in enumerate(piv): v[c]=-M[i][f]
    L=math.lcm(*[x.denominator for x in v]); v=[int(x*L) for x in v]; g=math.gcd(*v); v=[x//g for x in v]
    if all(x<=0 for x in v): v=[-x for x in v]
    return v
def descend(B,v,maxsteps=10**5):
    steps=0
    while steps<maxsteps:
        ks=[k for k in range(len(B)) if budget(B,v,k)<2*v[k]]
        if not ks: return B,v,steps
        k=random.choice(ks); v=transport(B,v,k); B=mutate(B,k); steps+=1
        if min(v)<=0: return None
    return None
random.seed(1); found=0; trials=0; ok=0; bad=0
while found<300 and trials<10**6:
    trials+=1; n=random.choice([3,5,7])
    B=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            x=2*random.randint(-3,3); B[i][j]=x; B[j][i]=-x
    v=kernel(B)
    if v is None or min(v)<=0: continue
    if not all(budget(B,v,k)>2*v[k] for k in range(n)): continue
    found+=1
    for _ in range(5):
        T,w=B,v
        for _ in range(random.randint(1,14)):
            k=random.randrange(n); w=transport(T,w,k); T=mutate(T,k)
        assert kernel(T)==w, "transported vector != primitive positive kernel vector"
        res=descend(T,w)
        if res and res[0]==B and res[1]==v: ok+=1
        else: bad+=1
print("strict sources found",found,"trials",trials,"| descents back to S:",ok,"failures:",bad)
