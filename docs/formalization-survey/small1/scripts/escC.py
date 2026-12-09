import re,sys
src=open('/home/bepis/math/quiver-mutation/lean/QuiverMutation/SignCoherence/Walk.lean').read()
m=re.search(r'def escB : Mat 18 := !!\[(.*?)\]',src,re.S)
rows=[[int(x) for x in r.split(',')] for r in m.group(1).replace('\n',' ').split(';')]
n=16
B=[r[:16] for r in rows[:16]]
C=[[1 if i==j else 0 for j in range(n)] for i in range(n)]  # frozen rows u (index), columns mutable j
def mut(B,C,k):
    nB=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: nB[i][j]=-B[i][j]
            else:
                a,b=B[i][k],B[k][j]
                nB[i][j]=B[i][j]+(abs(a)*b+a*abs(b))//2
    nC=[[0]*n for _ in range(n)]
    for u in range(n):
        for j in range(n):
            if j==k: nC[u][j]=-C[u][j]
            else:
                a,b=C[u][k],B[k][j]
                nC[u][j]=C[u][j]+(abs(a)*b+a*abs(b))//2
    return nB,nC
T=int(sys.argv[1]) if len(sys.argv)>1 else 80
for t in range(T+1):
    flat=[abs(x) for r in C for x in r]
    z=sum(1 for x in flat if x==0)
    if t%4==0 or z>0 and t>32:
        print(t,'zeros',z,'min',min(flat),'minnz',min(x for x in flat if x>0))
    B,C=mut(B,C,t%16)

def run(T):
    B=[r[:16] for r in rows[:16]]
    C=[[1 if i==j else 0 for j in range(n)] for i in range(n)]
    out=[]
    for t in range(T):
        k=t%16
        col=[C[u][k] for u in range(n)]
        s=set((x>0)-(x<0) for x in col)-{0}
        out.append((t,k,s))
        B,C=mut(B,C,k)
    return out,B,C
