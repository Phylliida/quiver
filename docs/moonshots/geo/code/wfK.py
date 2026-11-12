"""For each node: does some K subset of C(Z) (resp. of K(Z)) satisfy Lemma WF hypotheses?"""
import sys, itertools
from collections import Counter
from load import load, mutate, Mx, acyclic_on
n=int(sys.argv[1]); maxd=int(sys.argv[2]); paths=sys.argv[3:]
def wf(B,K):
    if any(B[a][b]!=0 for a,b in itertools.combinations(K,2)): return False
    if not acyclic_on(B,[v for v in range(n) if v not in K]): return False
    for a,b,c in itertools.combinations(range(n),3):
        if (B[a][b]>0 and B[b][c]>0 and B[c][a]>0) or (B[a][b]<0 and B[b][c]<0 and B[c][a]<0):
            ks=[v for v in (a,b,c) if v in K]
            if len(ks)!=1: return False
            k=ks[0]; o=[v for v in (a,b,c) if v!=k]
            if abs(B[o[0]][o[1]])<max(abs(B[k][o[0]]),abs(B[k][o[1]])): return False
    return True
cnt=Counter(); ex={}
for (path, seed, Rdone, d, B, nd) in load(paths, n, maxd=maxd):
    if d==0 or d>min(maxd,Rdone-1): continue
    C=[k for k in range(n) if nd[k]==d-1]; KK=[k for k in range(n) if nd[k]<=d]
    okC=any(wf(B,list(K)) for r in range(1,len(C)+1) for K in itertools.combinations(C,r))
    okK=okC or any(wf(B,list(K)) for r in range(1,len(KK)+1) for K in itertools.combinations(KK,r))
    cnt[(d,'nodes')]+=1
    if not okC:
        cnt[(d,'noWF in C')]+=1; ex.setdefault((d,'noWF in C'),(B,C,KK))
    if not okK:
        cnt[(d,'noWF in K')]+=1; ex.setdefault((d,'noWF in K'),(B,C,KK))
for k in sorted(cnt): print(k,cnt[k],ex.get(k,''))
