import random, sys
from seeds import *
def rvec(C):
    n=len(C); return [sum(abs(C[i][a]) for a in range(n)) for i in range(n)]
tot=0; bad=0; multi=0; exs=[]
for B0,B,C in random_seeds(int(sys.argv[2]), 3, int(sys.argv[3]), int(sys.argv[4]), seed=int(sys.argv[1])):
    n=len(B)
    if is_sp(C): continue
    tot+=1
    r=rvec(C)
    good=[]
    for k in range(n):
        r2=rvec(mutate(B,C,k)[1])
        if all(r2[i]<=r[i] for i in range(n)) and r2!=r: good.append(k)
    if not good:
        bad+=1
        if len(exs)<3: exs.append((B0,B,C))
    if len(good)>1: multi+=1
print(tot,bad,multi)
for e in exs: print(e)
