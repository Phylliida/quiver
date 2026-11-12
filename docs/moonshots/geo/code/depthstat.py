import sys, itertools
from collections import Counter
from load import load, mutate, Mx, acyclic_on
n=int(sys.argv[1]); paths=sys.argv[2:]
cnt=Counter(); ex={}
for (path, seed, Rdone, d, B, nd) in load(paths, n):
    if d==0 or d>Rdone-1: continue
    C=[k for k in range(n) if nd[k]==d-1]
    cnt[(d,'nodes')]+=1
    if not any(acyclic_on(B,[v for v in range(n) if v!=c]) for c in C):
        cnt[(d,'no closer c with X-c acyclic')]+=1; ex.setdefault(d,(B,C))
    if not acyclic_on(B,[v for v in range(n) if v not in C]): cnt[(d,'V-C cyclic')]+=1
    ml=[k for k in range(n) if Mx(mutate(B,k))<Mx(B)]
    if any(nd[k]==d for k in ml): cnt[(d,'Mlower same')]+=1
for k in sorted(cnt): print(k,cnt[k])
for d in ex: print(d, ex[d])
