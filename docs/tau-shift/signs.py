import random, sys
exec(open(sys.argv[2]).read().split("random.seed")[0])
random.seed(int(sys.argv[1]))
from collections import Counter
cnt=Counter()
def sgn(v):
    if all(x>=0 for x in v): return 1
    if all(x<=0 for x in v): return -1
    return 0
for trial in range(250):
    n=random.randint(3,5); B0=rand_quiver(n,2)
    U=companion(B0); Phi=-U.inv()*U.T
    P=[U.inv().T*sp.Matrix([int(i==a) for i in range(n)]) for a in range(n)]
    Pl=[list(p) for p in P]
    src=list(range(n))
    for _ in range(5):
        ks=[random.randrange(n) for _ in range(random.randint(0,7))]
        k=random.randrange(n)
        BA,CA=seed(B0,ks); BB,CB=seed(B0,src+ks)
        DA=dual(B0,CA)
        cA=[CA[r][k] for r in range(n)]; cB=[CB[r][k] for r in range(n)]
        flip = sgn(cA)!=sgn(cB)
        cAp = any(cA==p or cA==[-x for x in p] for p in Pl)
        dexc = any(DA[:,j]==-P[a] for j in range(n) for a in range(n))
        dkexc = any(DA[:,k]==-P[a] for a in range(n))
        cnt[(flip,cAp,dkexc)]+=1
for key,v in sorted(cnt.items()): print("flip=%s c_k=±p_i:%s d_k=-p_i:%s"%key, v)
