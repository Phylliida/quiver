"""Random: A acyclic, Z = mu_j mu_k A with d(Z)=2 (Z not acyclic, no neighbour acyclic); for i with M(mu_i Z)<M(Z):
is mu_i Z adjacent to an acyclic quiver (d=1)?  Also count i in {k, other}."""
import sys, random
from collections import Counter
from load import mutate, Mx, acyclic_on
random.seed(int(sys.argv[3])); n=int(sys.argv[1]); R=int(sys.argv[2]); T=int(sys.argv[4])
cnt=Counter(); ex=[]
def adjac(Z): return any(acyclic_on(mutate(Z,x),range(n)) for x in range(n))
for t in range(T):
    B=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(a+1,n):
            w=random.randint(0,R); B[a][b]=w; B[b][a]=-w
    for k in range(n):
        W=mutate(B,k)
        for j in range(n):
            if j==k: continue
            Z=mutate(W,j)
            if acyclic_on(Z,range(n)) or adjac(Z): continue
            m=Mx(Z)
            for i in range(n):
                if i==j: continue
                Y=mutate(Z,i)
                if Mx(Y)<m:
                    typ='i=k' if i==k else 'other'
                    ok=adjac(Y)
                    cnt[(typ,ok)]+=1
                    if not ok and len(ex)<5: ex.append((B,k,j,i,Z,Y))
print(cnt)
for e in ex: print(e)
