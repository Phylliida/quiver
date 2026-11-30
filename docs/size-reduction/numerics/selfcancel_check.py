# Sanity check (numerics only) of the "self-cancelling" architecture: main component on blocks i with
# vertices (i,+,0),(i,+,1),(i,-,0),(i,-,1); P_{(s,e),(t,h)} = (-1)^{e+h} E_{st}, E even skew, E zero inside a block.
# Frozen: 4 data rows constant on mates, antisymmetric between (i,+) and (i,-); 2 global markers
# M1=(c,-c,c,-c), M2=(c,-c,-c,c) per block. Apply random FULL four-vertex moves; check the frozen-frozen block
# never changes and markers stay "invisible" (equal to the original up to the mate swaps).
import random
pos=lambda x: max(x,0)
def mut(B,k):
    n=len(B); return [[-B[i][j] if (i==k or j==k) else B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j]) for j in range(n)] for i in range(n)]
random.seed(3); bad=0; trials=0
for t in range(40):
    m=random.choice([2,3,4]); K=[(i,b) for i in range(m) for b in (0,1)]; nK=len(K)
    E=[[0]*nK for _ in range(nK)]
    L={}; A={}
    for i in range(m):
        for j in range(i+1,m):
            A[(i,j)]=2*random.randint(-3,3); L[(i,j)]=random.choice([4,6,8,10,12])+abs(A[(i,j)])//2
    for a in range(nK):
        for b in range(a+1,nK):
            (i,s1),(j,s2)=K[a],K[b]
            if i!=j:
                ii,jj=min(i,j),max(i,j); st=(1 if s1==0 else -1)*(1 if s2==0 else -1)
                x=L[(ii,jj)]-st*A[(ii,jj)]//2
                x=x*random.choice([-1,1]); E[a][b]=x; E[b][a]=-x
    V=[(s,e) for s in range(nK) for e in (0,1)]; n=len(V); sg=lambda e: -1 if e else 1
    N=n+6; B=[[0]*N for _ in range(N)]
    for p,(s,e) in enumerate(V):
        for q,(u,h) in enumerate(V): B[p][q]=sg(e)*sg(h)*E[s][u]
    rows=[]
    for c in range(4):                     # data rows: value x_s on both mates of s, x_{(i,-)} = -x_{(i,+)}
        x=[0]*nK
        for i in range(m): v=2*random.randint(-3,3); x[2*i]=v; x[2*i+1]=-v
        rows.append([x[s] for (s,e) in V])
    for kind in (0,1):                     # global markers
        r=[]
        for (s,e) in V:
            i,b=K[s]; c=4*(i+1); base=c*sg(e)    # (c,-c) on mates
            r.append(base if (kind==0 or b==0) else -base)
        rows.append(r)
    for f,r in enumerate(rows):
        for p in range(n): B[n+f][p]=r[p]; B[p][n+f]=-r[p]
    for f in range(6):
        for g in range(f+1,6): x=2*random.randint(-2,2); B[n+f][n+g]=x; B[n+g][n+f]=-x
    F0=[row[n:] for row in B[n:]]; M0=[B[n+4][:n],B[n+5][:n]]
    for step in range(8):
        i=random.randrange(m)
        for s in (2*i,2*i+1):
            for e in (0,1): B=mut(B,2*s+e)
        trials+=1
        if [row[n:] for row in B[n:]]!=F0: bad+=1
    # markers after moves equal original up to mate swaps: compare absolute values per vertex
    if [[abs(x) for x in B[n+k][:n]] for k in (4,5)]!=[[abs(x) for x in M0[k-4]] for k in (4,5)]: bad+=1000
print("full four-vertex moves:",trials,"| frozen-frozen block changed:",bad)
