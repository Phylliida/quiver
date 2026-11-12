"""Random test: A acyclic, j,k adjacent, Z = mu_j mu_k A, i != j: does mu_i keep M (or a max entry)?"""
import sys, random, itertools
from load import mutate, Mx, acyclic_on
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
n=int(sys.argv[1]); R=int(sys.argv[2]); T=200000
bad=0; badkeep=0; tot=0; ex=[]
for t in range(T):
    B=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(a+1,n):
            w=random.randint(0,R); B[a][b]=w; B[b][a]=-w
    for k in range(n):
        for j in range(n):
            if j==k or B[j][k]==0: continue
            W=mutate(B,k); Z=mutate(W,j); m=Mx(Z)
            for i in range(n):
                if i==j: continue
                Y=mutate(Z,i); tot+=1
                if Mx(Y)<m:
                    bad+=1
                    # is Z within distance 1 of an acyclic quiver?
                    near=any(acyclic_on(mutate(Z,x),range(n)) for x in range(n)) or acyclic_on(Z,range(n))
                    if len(ex)<5: ex.append((B,k,j,i,Z,Y,near))
                    if not near: badkeep+=1
print('tot',tot,'Mlower',bad,'Mlower with d(Z)>=2 (not adjacent to acyclic)',badkeep)
for e in ex: print(e)
