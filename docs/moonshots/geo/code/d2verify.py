"""Exhaustive/random verification of Lemma D2 structure claims for A acyclic (topological order 0..n-1)."""
import sys, random, itertools
from load import mutate, Mx, acyclic_on
n=int(sys.argv[1]); R=int(sys.argv[2]); mode=sys.argv[3]
def keeps(Z,Y,m): return any(abs(Z[p][q])==m and abs(Y[p][q])>=m for p in range(n) for q in range(n))
def gen():
    m=n*(n-1)//2
    if mode=='all':
        for t in itertools.product(range(R+1),repeat=m): yield t
    else:
        random.seed(5)
        for _ in range(int(sys.argv[4])): yield tuple(random.randint(0,R) for _ in range(m))
bad={'Zj_cyclic':0,'outk':0,'a':0,'b':0,'c':0,'tests':0}
for t in gen():
    A=[[0]*n for _ in range(n)]; p=0
    for x in range(n):
        for y in range(x+1,n): A[x][y]=t[p]; A[y][x]=-t[p]; p+=1
    for k in range(n):
        W=mutate(A,k)
        for j in range(n):
            if j==k: continue
            Z=mutate(W,j); m=Mx(Z); b=abs(A[j][k]); bad['tests']+=1
            if b>0:
                if not acyclic_on(Z,[v for v in range(n) if v!=j]): bad['Zj_cyclic']+=1
                if A[k][j]>0 and any(Z[k][x]>0 for x in range(n) if x!=j): bad['outk']+=1
                if A[j][k]>0 and any(Z[x][k]>0 for x in range(n) if x!=j): bad['outk']+=1
            for i in range(n):
                if i in (j,k): continue
                if not keeps(Z,mutate(Z,i),m): bad['a']+=1
            sinksrc = all(A[j][x]>=0 for x in range(n)) or all(A[j][x]<=0 for x in range(n))
            if b>=2 or (b==1 and not sinksrc):
                if not keeps(Z,mutate(Z,k),m): bad['b']+=1
            if b==1 and sinksrc:
                if not acyclic_on(mutate(mutate(Z,k),j),range(n)): bad['c']+=1
            if b==0 and mutate(Z,k)!=mutate(A,j): bad['c']+=1
print(n,R,mode,bad)
