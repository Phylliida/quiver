"""d=2 nodes: M-lowering moves, relation to decompositions Z = mu_j mu_k A."""
import sys, itertools
from collections import Counter
from load import load, mutate, Mx, acyclic_on
n=int(sys.argv[1]); paths=sys.argv[2:]
cnt=Counter(); ex={}
def note(k,v):
    cnt[k]+=1
    if k not in ex: ex[k]=v
for (path, seed, Rdone, d, B, nd) in load(paths, n, maxd=2):
    if d!=2: continue
    cnt['d2']+=1
    allv=list(range(n))
    decs=[]
    for j in range(n):
        W=mutate(B,j)
        if nd[j]!=1: continue
        for k in range(n):
            if k==j: continue
            A=mutate(W,k)
            if acyclic_on(A,allv): decs.append((j,k,B and W[j][k]))
    m=Mx(B)
    for i in range(n):
        Y=mutate(B,i)
        if Mx(Y)<m:
            typ='closer' if nd[i]==1 else ('same' if nd[i]==2 else 'AWAY')
            # relation: is i a j (first undo) for some decomposition? adjacent to j? to k?
            rel=set()
            for (j,k,bjk) in decs:
                if i==j: rel.add('i=j')
                elif i==k: rel.add('i=k')
                else:
                    rel.add('b_ij=%d,b_ik=%d,b_jk=%d'%(min(abs(B[i][j]),2),min(abs(B[i][k]),2),min(abs(bjk),2)))
            note((typ,tuple(sorted(rel))[:3]),(B,i,decs))
for k in sorted(cnt, key=str): print(k,cnt[k], ex.get(k,''))
