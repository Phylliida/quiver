# improved-gadget-3.txt lines 6186-7206: connected 11-vertex F2 x F2 register.
import sys
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut, kernel
def bud(B,v,k): return sum(max(B[k][j],0)*v[j] for j in range(len(B)))
P5=[[0,0,6,6,-6],[0,0,-6,-6,6],[-6,6,0,0,0],[-6,6,0,0,0],[6,-6,0,0,0]]; r=[0,0,6,6,-6]
n=11; P=[[0]*n for _ in range(n)]
for i in range(5):
    for j in range(5): P[i][j]=P5[i][j]; P[5+i][5+j]=P5[i][j]
for i in range(5):
    P[10][i]=r[i]; P[i][10]=-r[i]; P[10][5+i]=r[i]; P[5+i][10]=-r[i]
v=[1,2,2,2,4,1,2,2,2,4,1]
print("skew:", all(P[i][j]==-P[j][i] for i in range(n) for j in range(n)), " corank:", len(kernel(P)), " rank:", n-len(kernel(P)))
print("Pv=0:", all(sum(P[i][j]*v[j] for j in range(n))==0 for i in range(n)), " budgets:", [bud(P,v,k) for k in range(n)],
      " strict:", all(bud(P,v,k)>2*v[k] for k in range(n)))
# connectivity
seen={0}; todo=[0]
while todo:
    a=todo.pop()
    for b in range(n):
        if P[a][b] and b not in seen: seen.add(b); todo.append(b)
print("connected:", len(seen)==n)
words={"U1":[0,1,2,4]*2,"V1":[0,1,3,4]*2,"U2":[5,6,7,9]*2,"V2":[5,6,8,9]*2}
for name,w in words.items():
    B=P
    for k in w: B=mut(B,k)
    print(f"  {name} restores P11:", B==P)
# kernel transport of U1 on (x,x,y,z,y+z, 0...0)
def run(B,u,w):
    for k in w:
        S=bud(B,u,k); B=mut(B,k); u=u[:]; u[k]=S-u[k]
    return u
cols=[]
for e in [(1,0,0),(0,1,0),(0,0,1)]:
    x,y,z=e; u=run(P,[x,x,y,z,y+z]+[0]*6,words["U1"]); cols.append((u[0],u[2],u[3]))
print("  R_U1 on (x,y,z):", [[cols[j][i] for j in range(3)] for i in range(3)])
