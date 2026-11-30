# Sanity check (numerics only) of size-reduction idea (A): along Tang pair moves on the main component,
# marker–marker entries of the frozen–frozen block never change (so their gadgets are unnecessary),
# while marker–data and data–data entries do change.
import random
pos=lambda x: max(x,0)
def mutate(B,k):
    n=len(B); return [[-B[i][j] if (i==k or j==k) else B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j]) for j in range(n)] for i in range(n)]
random.seed(7); changed={'mm':0,'md':0,'dd':0}; trials=0
for t in range(300):
    m=random.choice([3,4,5]); R=4
    E=[[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1,m):
            x=2*random.randint(1,3)*random.choice([-1,1]); E[i][j]=x; E[j][i]=-x
    kp=[(s,e) for s in range(m) for e in (0,1)]; sg=lambda e: -1 if e else 1
    nK=len(kp); n=nK+m+R
    B=[[0]*n for _ in range(n)]
    for a,(s,e) in enumerate(kp):
        for b,(u,f) in enumerate(kp): B[a][b]=sg(e)*sg(f)*E[s][u]
    d=[[random.randint(-3,3) for _ in range(m)] for _ in range(R)]
    for s in range(m):                      # markers 4(e_{s0}-e_{s1})
        for a,(u,e) in enumerate(kp):
            if u==s: B[nK+s][a]=4*sg(e); B[a][nK+s]=-4*sg(e)
    for c in range(R):                      # data rows 4 d_c(fst)
        for a,(u,e) in enumerate(kp): B[nK+m+c][a]=4*d[c][u]; B[a][nK+m+c]=-4*d[c][u]
    pairs={s:(2*s,2*s+1) for s in range(m)}  # current positions of each pair (sigma tracked by swapping)
    for step in range(12):
        s=random.randrange(m); k0,k1=pairs[s]
        B=mutate(mutate(B,k0),k1); pairs[s]=(k1,k0); trials+=1
        for f in range(nK,n):
            for g in range(nK,n):
                if f<g and B[f][g]!=0:
                    kind=('mm' if g<nK+m else 'md') if f<nK+m else 'dd'
                    changed[kind]+=1
print("pair moves:",trials,"| nonzero frozen-frozen entries seen: marker-marker",changed['mm'],
      " marker-data",changed['md']," data-data",changed['dd'])
