# Search: in kernel dim >= 2, can a mutation class contain two non-isomorphic strict-source matrices?
import random, math, itertools, sys
from fractions import Fraction
sys.path.insert(0,'.')
pos=lambda x: x if x>0 else 0
def mutate(B,k):
    n=len(B); return tuple(tuple(-B[i][j] if (i==k or j==k) else B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j]) for j in range(n)) for i in range(n))
def budget(B,v,k): return sum(pos(B[k][j])*v[j] for j in range(len(B)))
def transport(B,v,k): w=list(v); w[k]=budget(B,v,k)-v[k]; return tuple(w)
def strict(B,v): return all(v[k]>0 and budget(B,v,k)>2*v[k] for k in range(len(B)))
def kerbasis(B):
    n=len(B); M=[[Fraction(x) for x in r] for r in B]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,n) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; M[r]=[x/M[r][c] for x in M[r]]
        for i in range(n):
            if i!=r and M[i][c]!=0: M[i]=[a-M[i][c]*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; basis=[]
    for f in free:
        v=[Fraction(0)]*n; v[f]=Fraction(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        L=math.lcm(*[x.denominator for x in v]); basis.append(tuple(int(x*L) for x in v))
    return basis
def strict_vectors(B,R=12):
    bs=kerbasis(B); out=[]
    if len(bs)!=2: return out
    a,b=bs
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            if math.gcd(x,y)!=1: continue
            v=tuple(x*a[i]+y*b[i] for i in range(len(B)))
            if strict(B,v): out.append(v)
    return out
def canon(B):
    n=len(B); return min(tuple(tuple(B[p[i]][p[j]] for j in range(n)) for p2 in [0] for i in range(n)) for p in itertools.permutations(range(n)))
def randskew(n,R):
    B=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            x=2*random.randint(-R,R); B[i][j]=x; B[j][i]=-x
    return tuple(map(tuple,B))
random.seed(3); found=0; tested=0
for trial in range(200000):
    S=randskew(4,3)
    if S[0][1]*S[2][3]-S[0][2]*S[1][3]+S[0][3]*S[1][2]!=0: continue
    if not any(any(r) for r in S): continue
    sv=strict_vectors(S)
    if not sv: continue
    tested+=1
    # BFS over matrix class, depth 5
    seen={canon(S):S}; frontier=[S]
    for d in range(5):
        nf=[]
        for T in frontier:
            for k in range(4):
                U=mutate(T,k); c=canon(U)
                if c not in seen: seen[c]=U; nf.append(U)
        frontier=nf
        if len(seen)>400: break
    others=[c for c,T in seen.items() if c!=canon(S) and strict_vectors(T)]
    if others:
        found+=1
        if found<=3:
            print("S=",S,"strict v=",sv[:3]); T=seen[others[0]]; print("  other strict source T=",T,"v'=",strict_vectors(T)[:3], "class size seen",len(seen))
    if tested>=60: break
print("tested",tested,"classes with >=2 noniso strict-source matrices:",found)
