import sys
from nc import *
from collections import Counter
cnt=Counter()
def ge(u,v): return leq(v,u)
for B0,B,C in random_seeds(int(sys.argv[2]),3,int(sys.argv[3]),int(sys.argv[4]),seed=int(sys.argv[1])):
    n=len(C)
    if is_sp(C):
        continue
    fam,hom,ext=family(B0,C)
    S=[sum(fam[a][1]) for a in range(n)]
    pos=[a for a in range(n) if fam[a][0]==1]; neg=[a for a in range(n) if fam[a][0]==-1]
    for X in pos:
        for N in neg:
            h=hom[X][N]
            if h==0: continue
            x=fam[X][1]; nn=fam[N][1]
            c1 = leq(x,nn) or leq(nn,x); cnt[('1 comparable',c1)]+=1
            if any(ext[X][Y]>0 for Y in pos): cnt[('2 n<=x',leq(nn,x) and nn!=x)]+=1
            if any(ext[M][N]>0 for M in neg): cnt[('3 x<=n',leq(x,nn) and nn!=x)]+=1
            k=[h*a-b for a,b in zip(x,nn)]
            if leq(x,nn) and all(t>=0 for t in k):
                cnt[('4 k<=x',leq(k,x))]+=1
            c=[h*b-a for a,b in zip(x,nn)]
            if leq(nn,x) and all(t>=0 for t in c):
                cnt[('5 c<=n',leq(c,nn))]+=1
    H=[k for k in range(n) if (fam[k][0]==1 and any(hom[k][b]>0 for b in neg)) or (fam[k][0]==-1 and any(hom[a][k]>0 for a in pos))]
    cnt[('6 H nonempty',bool(H))]+=1
    m=min(S[k] for k in H)
    D=termwise_desc(B,C)
    cnt[('7 all minimal H in D',all(k in D for k in H if S[k]==m))]+=1
for x,y in sorted(cnt.items(),key=str): print(x,y)
