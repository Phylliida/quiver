# 'collatz quiver.txt' lines 3042-3403: 18-vertex exact mutation-distance construction. Replays the claimed
# optimal word (K^{m-1} H A0^{m-1})^n B0^n, i.e. reflections applied right-to-left, 4 mutations each.
import sys, itertools
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut
def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def adj(X): return [[X[1][1],-X[0][1]],[-X[1][0],X[0][0]]]
def pair(X,Y): A=adj(X); return sum(A[i][k]*Y[k][i] for i in range(2) for k in range(2))
I=[[1,0],[0,1]]; U=[[1,4],[0,1]]; V=[[1,0],[4,1]]; Ui=adj(U); Vi=adj(V)
G=[I,U,V,mm(U,V)]
E=[[0,0,14,16,34,36,46,64],[0,0,16,14,36,34,64,46],[-14,-16,0,0,82,68,94,96],[-16,-14,0,0,68,82,96,94],
   [-34,-36,-82,-68,0,0,114,116],[-36,-34,-68,-82,0,0,116,114],[-46,-64,-94,-96,-114,-116,0,0],[-64,-46,-96,-94,-116,-114,0,0]]
X=[[[1,0],[0,0]],[[0,0],[1,0]]]; p=[3,5]
def Bof(W):
    n=18; B=[[0]*n for _ in range(n)]
    for i in range(16):
        for j in range(16): B[i][j]=(-1)**(i+j)*E[i//2][j//2]
    for f in range(2):
        Y=mm(W,X[f])
        for b in range(4):
            c=4*p[f]*pair(Y,G[b])
            for off,sg in enumerate((1,1,-1,-1)):
                B[16+f][4*b+off]=c*sg; B[4*b+off][16+f]=-c*sg
    return B
def run(blocks):
    B=Bof(I)
    for b in blocks:
        for k in range(4*b,4*b+4): B=mut(B,k)
    return B
def word(m,n):
    # pair-composition word, rightmost applied first; returns block order of application
    H=[3,1]; K=[3,2]; A0=[0,1]; B0=[0,2]           # r_g r_h listed as [g,h]
    w=[]
    for _ in range(n): w+= K*(m-1)+H+A0*(m-1)
    w+= B0*n
    return list(reversed(w))
def comm(m,n):
    W=I
    for M in [U]*m+[V]*n+[Ui]*m+[Vi]*n: W=mm(W,M)
    return W
swapall=[i^1 for i in range(16)]+[16,17]
for (m,n) in [(1,1),(1,2),(2,1),(2,2),(3,2)]:
    Bfin=run(word(m,n)); T=Bof(comm(m,n))
    sw=[[Bfin[swapall[i]][swapall[j]] for j in range(18)] for i in range(18)]
    print(f"m={m} n={n}: {4*len(word(m,n))} mutations; equals target: {Bfin==T}; equals target after swapping all pairs: {sw==T}")
# Lower bound, group side: shortest even reflection word realizing ([U^m,V^n], I) in the pair representation
# r_g r_h = (g h^-1, g^-1 h); BFS over distinct pairs.
def key(a,b): return (tuple(map(tuple,a)),tuple(map(tuple,b)))
steps=[(mm(g,adj(h)), mm(adj(g),h)) for g in G for h in G]
for (m,n) in [(1,1),(1,2),(2,1)]:   # (2,2) needs 8 BFS layers; too large
    target=key(comm(m,n),I); frontier={key(I,I):(I,I)}; seen=set(frontier); L=0; found=None
    while found is None and L<4*m*n:
        L+=2; new={}
        for (a,b) in frontier.values():
            for (s,t) in steps:
                a2=mm(a,s); b2=mm(b,t); k=key(a2,b2)
                if k not in seen: seen.add(k); new[k]=(a2,b2)
        frontier=new
        if target in seen: found=L
    print(f"m={m} n={n}: shortest reflection word length = {found} (claimed 4mn = {4*m*n}); distinct pairs explored {len(seen)}")
