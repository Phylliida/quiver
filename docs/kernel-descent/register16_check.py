# improved-gadget-3.txt: 16-vertex four-batch architecture with invisible relations, and its 24-vertex data/marker version.
import sys
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut, kernel
A=[[0,12,6,18],[-12,0,-6,6],[-6,6,0,12],[-18,-6,-12,0]]
Bm=[[0,0,2,2],[0,0,2,2],[-2,-2,0,0],[-2,-2,0,0]]
E=[[0]*8 for _ in range(8)]
for i in range(4):
    for j in range(4):
        s,d=A[i][j]+Bm[i][j],A[i][j]-Bm[i][j]
        blk=[[s//2,d//2],[d//2,s//2]]
        for a in range(2):
            for b in range(2): E[2*i+a][2*j+b]=blk[a][b]
D2=[[1,-1],[-1,1]]
P=[[E[p//2][q//2]*D2[p%2][q%2] for q in range(16)] for p in range(16)]
def bud(B,v,k): return sum(max(B[k][j],0)*v[j] for j in range(len(B)))
one=[1]*16
print("skew:", all(P[i][j]==-P[j][i] for i in range(16) for j in range(16)), " even:", all(x%2==0 for r in P for x in r),
      " corank:", len(kernel(P)), " P1=0:", all(sum(r)==0 for r in P), " min budget:", min(bud(P,one,k) for k in range(16)))
def run(B,u,word):
    for k in word:
        S=bud(B,u,k); B=mut(B,k); u=u[:]; u[k]=S-u[k]
    return B,u
w=list(range(8))*2
Bw,_=run(P,one,w); print("w = (1..8)(1..8) restores P:", Bw==P)
def hidden(a,b,c,d): return [x for val in (a,a,b,b,c,c,d,d) for x in (val,val)]
def visible(x,y,z,t): return [q for val in (x,-x,y,-y,z,-z,t,-t) for q in (val,val)]
_,h=run(P,hidden(1,1,1,1),w); print("hidden (1,1,1,1) ->", (h[0],h[4],h[8],h[12]), "(claimed 5161, 61513, 1, 1)")
ok=True
for vec in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(3,-2,5,7)]:
    _,v=run(P,visible(*vec),w); ok&= v==visible(*vec)
print("w acts as identity on the visible space:", ok)
# 24-vertex version: 4 data rows + 4 markers
kerA=[(-1,-1,2,0),(1,-3,0,2)]; kerB=[(-1,1,0,0),(0,0,-1,1)]
rows=[]
for i in range(4):                                   # data: batch i entries (2,2,-2,-2) on its 4 vertices
    r=[0]*16; r[4*i:4*i+4]=[2,2,-2,-2]; rows.append(r)
for u in kerA:                                       # marker coefficient c on a pair -> (2c,-2c); batch i pairs get (u_i,u_i)
    r=[0]*16
    for i in range(4):
        for p in (2*i,2*i+1): r[2*p],r[2*p+1]=2*u[i],-2*u[i]
    rows.append(r)
for u in kerB:                                       # (u_i, -u_i)
    r=[0]*16
    for i in range(4):
        for p,c in ((2*i,u[i]),(2*i+1,-u[i])): r[2*p],r[2*p+1]=2*c,-2*c
    rows.append(r)
QP=all(sum(rows[f][k]*P[k][j] for k in range(16))==0 for f in range(8) for j in range(16))
Q1=all(sum(r)==0 for r in rows)
N=24; Bf=[[0]*N for _ in range(N)]
for i in range(16):
    for j in range(16): Bf[i][j]=P[i][j]
for f,r in enumerate(rows):
    for k in range(16): Bf[16+f][k]=r[k]; Bf[k][16+f]=-r[k]
print("24-vertex: QP=0:", QP, " Q1=0:", Q1, " corank of full matrix:", len(kernel(Bf)), "(claimed 4)")
