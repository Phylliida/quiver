import random, sys
from seeds import *
def colabs(C,a): return [abs(C[i][a]) for i in range(len(C))]
tot=0; bad=0; exs=[]; stats={}
for B0,B,C in random_seeds(int(sys.argv[2]), 3, int(sys.argv[3]), int(sys.argv[4]), seed=int(sys.argv[1])):
    n=len(B)
    if is_sp(C): continue
    tot+=1
    good=[]
    for k in range(n):
        C2=mutate(B,C,k)[1]
        ok=True; strict=False
        for a in range(n):
            u=colabs(C2,a); v=colabs(C,a)
            if any(u[i]>v[i] for i in range(n)): ok=False;break
            if u!=v: strict=True
        if ok and strict: good.append(k)
    if not good:
        bad+=1
        if len(exs)<3: exs.append((B0,B,C))
print(tot,bad)
for e in exs: print(e)
