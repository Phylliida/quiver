import sys, random
from nc import *
from collections import deque, Counter
random.seed(int(sys.argv[1])); cnt=Counter()
def key(C): 
    n=len(C); cols=sorted(tuple(C[i][a] for i in range(n)) for a in range(n)); return tuple(cols)
for q in range(int(sys.argv[2])):
    n=random.randint(3,int(sys.argv[3]))
    B0=randB(n,(0,0,1,1,2,3,4))
    I=[[int(i==j) for j in range(n)] for i in range(n)]
    seen={key(I)}; dq=deque([(B0,I,0)])
    while dq:
        B,C,d=dq.popleft()
        if not is_sp(C):
            fam,hom,ext=family(B0,C)
            S=[sum(fam[a][1]) for a in range(n)]
            pos=[a for a in range(n) if fam[a][0]==1]; neg=[a for a in range(n) if fam[a][0]==-1]
            H=[k for k in range(n) if (fam[k][0]==1 and any(hom[k][b]>0 for b in neg)) or (fam[k][0]==-1 and any(hom[a][k]>0 for a in pos))]
            if not H: cnt['FAIL H empty']+=1; continue
            m=min(S[k] for k in H); D=termwise_desc(B,C)
            ok=all(k in D for k in H if S[k]==m)
            cnt['ok' if ok else 'FAIL']+=1
        else: cnt['sp']+=1
        if d>=int(sys.argv[4]): continue
        for k in range(n):
            B2,C2=mutate(B,C,k)
            kk=key(C2)
            if kk in seen: continue
            seen.add(kk); dq.append((B2,C2,d+1))
print(cnt)
