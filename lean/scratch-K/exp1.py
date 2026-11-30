# Sanity checks (numerics only) for BLUEPRINT-K.
import random, math, itertools, sys
from fractions import Fraction
pos=lambda x: x if x>0 else 0
def mutate(B,k):
    n=len(B); return tuple(tuple(-B[i][j] if (i==k or j==k) else B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j]) for j in range(n)) for i in range(n))
def budget(B,v,k): return sum(pos(B[k][j])*v[j] for j in range(len(B)))
def transport(B,v,k): w=list(v); w[k]=budget(B,v,k)-v[k]; return tuple(w)
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            f=M[i][c]/M[c][c]
            if f: M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return int(d)
def adj(B):
    n=len(B)
    return tuple(tuple((-1)**(i+j)*det([[B[r][c] for c in range(n) if c!=i] for r in range(n) if r!=j]) for j in range(n)) for i in range(n))
def rank(B):
    M=[[Fraction(x) for x in r] for r in B]; n=len(M); m=len(M[0]); r=0
    for c in range(m):
        p=next((i for i in range(r,n) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(n):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
def kvec(B):
    A=adj(B); n=len(B)
    for i in range(n):
        c=[A[r][i] for r in range(n)]
        if any(c):
            g=0
            for x in c: g=math.gcd(g,x)
            c=[x//g for x in c]
            if all(x>0 for x in c): return tuple(c)
            if all(x<0 for x in c): return tuple(-x for x in c)
            return None
    return None
def strict(B,v): return all(v[k]>0 and budget(B,v,k)>2*v[k] for k in range(len(B)))
def descend(B,v,fuel):
    steps=0
    for _ in range(fuel):
        ks=[k for k in range(len(B)) if budget(B,v,k)<2*v[k]]
        if not ks: break
        k=ks[0]; v=transport(B,v,k); B=mutate(B,k); steps+=1
    return B,v,steps
def canon(B):
    n=len(B); return min(tuple(tuple(B[p[i]][p[j]] for j in range(n)) for i in range(n)) for p in itertools.permutations(range(n)))
def kdSource(B):
    n=len(B)
    if any(B[i][j]!=-B[j][i] or B[i][j]%2 for i in range(n) for j in range(n)): return None
    p=kvec(B)
    if p is None: return None
    S,w,_=descend(B,p,sum(p))
    return S if strict(S,w) else None
def randskew(n,R=3):
    B=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            x=2*random.randint(-R,R); B[i][j]=x; B[j][i]=-x
    return tuple(map(tuple,B))
random.seed(7)
# 1. adj = p p^T for odd skew; columns are kernel vectors; rank n-1 iff adj != 0
cnt=0
for _ in range(400):
    n=random.choice([3,5,7]); B=randskew(n); A=adj(B)
    r=rank(B)
    assert (r==n-1)==any(any(row) for row in A)
    if r==n-1:
        cnt+=1
        for i in range(n):
            assert all(sum(B[a][b]*A[b][i] for b in range(n))==0 for a in range(n))
        # symmetric rank one
        assert all(A[i][j]==A[j][i] for i in range(n) for j in range(n))
        assert all(A[i][j]*A[k][l]==A[i][l]*A[k][j] for i in range(n) for j in range(n) for k in range(n) for l in range(n))
print("adj checks ok on",cnt,"rank n-1 matrices")
# 2. sources, reachable states, decision procedure
srcs=[]; tries=0
while len(srcs)<150 and tries<10**6:
    tries+=1; n=random.choice([3,5,7]); B=randskew(n)
    if rank(B)!=n-1: continue
    v=kvec(B)
    if v is None or not strict(B,v): continue
    srcs.append((B,v))
ok=0; Ls=[]
for (S,v) in srcs:
    n=len(S)
    for g in [1,3]:
        T,w=S,tuple(g*x for x in v)
        word=[random.randrange(n) for _ in range(random.randint(0,12))]
        for k in word: w=transport(T,w,k); T=mutate(T,k)
        p=kvec(T); assert p is not None and tuple(g*x for x in p)==w, "w != gcd*prim"
        perm=list(range(n)); random.shuffle(perm)
        Tp=tuple(tuple(T[perm[i]][perm[j]] for j in range(n)) for i in range(n))
        Sx=kdSource(Tp); assert Sx is not None and canon(Sx)==canon(S)
        Sf,wf,L=descend(T,w,10**6); Ls.append((L,sum(w)))
        # all greedy orders same length: random choice
        for _ in range(3):
            B2,w2,L2=T,w,0
            while True:
                ks=[k for k in range(n) if budget(B2,w2,k)<2*w2[k]]
                if not ks: break
                k=random.choice(ks); w2=transport(B2,w2,k); B2=mutate(B2,k); L2+=1
            assert (B2,w2,L2)==(Sf,wf,L) and Sf==S
        ok+=1
print("decision/descent checks ok:",ok, "max L",max(l for l,_ in Ls))
# 3. non-members: random even skew rank n-1 with positive kernel vector but not reachable to strict source
rej=acc=0
for _ in range(3000):
    n=random.choice([3,5]); B=randskew(n)
    if rank(B)!=n-1: continue
    p=kvec(B)
    if p is None: continue
    if kdSource(B) is None: rej+=1
    else: acc+=1
print("random even skew with positive kernel: accepted",acc,"rejected",rej)
