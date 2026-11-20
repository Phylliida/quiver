import random, sys
from seeds import *
# test descent of f_lambda for random positive lambda and for lambda = e_j (weak)
tot=0; bad_pos=0; bad_ej=0; bad_ej_strict=0; exs=[]
for B0,B,C in random_seeds(3000, 3, 6, 30, seed=int(sys.argv[1]) if len(sys.argv)>1 else 1):
    n=len(B)
    if is_sp(C): continue
    tot+=1
    lam=[random.randint(1,20) for _ in range(n)]
    f=fl(C,lam)
    if min(fl(mutate(B,C,k)[1],lam) for k in range(n))>=f:
        bad_pos+=1
        if len(exs)<3: exs.append((B0,B,C,lam))
    # rows
    for j in range(n):
        lj=[int(i==j) for i in range(n)]
        r=fl(C,lj)
        if r>1:
            if min(fl(mutate(B,C,k)[1],lj) for k in range(n))>=r: bad_ej+=1
print(tot,bad_pos,bad_ej)
for e in exs: print(e)
