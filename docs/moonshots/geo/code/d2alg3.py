"""Unconditional test: A acyclic, j!=k, Z=mu_j mu_k A, i notin {j,k}: M(mu_i Z) >= M(Z)? and keeps a max entry?
Also the i=k case: |b^A_jk| and which x makes mu_x mu_k Z acyclic."""
import sys, random
from collections import Counter
from load import mutate, Mx, acyclic_on
random.seed(int(sys.argv[3])); n=int(sys.argv[1]); R=int(sys.argv[2]); T=int(sys.argv[4])
cnt=Counter(); ex=[]
for t in range(T):
    B=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(a+1,n):
            w=random.randint(0,R); B[a][b]=w; B[b][a]=-w
    for k in range(n):
        W=mutate(B,k)
        for j in range(n):
            if j==k: continue
            Z=mutate(W,j); m=Mx(Z)
            for i in range(n):
                if i in (j,k): continue
                Y=mutate(Z,i)
                if Mx(Y)<m:
                    cnt['P1 fail']+=1
                    if len(ex)<4: ex.append(('P1',B,k,j,i))
                keep=any(abs(Z[p][q])==m and abs(Y[p][q])>=m for p in range(n) for q in range(n))
                if not keep: cnt['P1 nokeep']+=1
                cnt['P1 tests']+=1
            Y=mutate(Z,k)
            if Mx(Y)<m:
                xs=[x for x in range(n) if acyclic_on(mutate(Y,x),range(n))]
                cnt[('i=k lowers', 'bjk=%d'%min(abs(B[j][k]),3), 'acyc nbr via '+('j' if j in xs else '')+('k' if k in xs else '')+('o' if any(x not in (j,k) for x in xs) else ''))]+=1
print(cnt)
for e in ex: print(e)
