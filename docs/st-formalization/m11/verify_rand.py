import sys
from nc import *
from collections import Counter
cnt=Counter()
w=tuple(int(t) for t in sys.argv[5].split(','))
for B0,B,C in random_seeds(int(sys.argv[2]),3,int(sys.argv[3]),int(sys.argv[4]),seed=int(sys.argv[1]),weights=w,cap=20000):
    n=len(C)
    if is_sp(C): cnt['sp']+=1; continue
    fam,hom,ext=family(B0,C)
    S=[sum(fam[a][1]) for a in range(n)]
    pos=[a for a in range(n) if fam[a][0]==1]; neg=[a for a in range(n) if fam[a][0]==-1]
    H=[k for k in range(n) if (fam[k][0]==1 and any(hom[k][b]>0 for b in neg)) or (fam[k][0]==-1 and any(hom[a][k]>0 for a in pos))]
    if not H: cnt['FAIL H empty']+=1; continue
    m=min(S[k] for k in H); D=termwise_desc(B,C)
    cnt['ok' if all(k in D for k in H if S[k]==m) else 'FAIL']+=1
print(cnt)
