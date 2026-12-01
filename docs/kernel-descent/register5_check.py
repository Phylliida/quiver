# improved-gadget-3.txt lines 4301-4797: five-vertex corank-3 free-group register.
import random, sys
sys.path.insert(0, 'docs/kernel-descent')
from flat_coverage import mut, kernel
def bud(B,v,k): return sum(max(B[k][j],0)*v[j] for j in range(len(B)))
def perm(B,s): return [[B[s[i]][s[j]] for j in range(len(B))] for i in range(len(B))]
P=[[0,0,6,6,-6],[0,0,-6,-6,6],[-6,6,0,0,0],[-6,6,0,0,0],[6,-6,0,0,0]]
v0=[1,1,1,1,2]
print("corank:", len(kernel(P)), " Pv0=0:", all(sum(P[i][j]*v0[j] for j in range(5))==0 for i in range(5)),
      " budgets:", [bud(P,v0,k) for k in range(5)], " 2v:", [2*x for x in v0])
def run(B,v,word):
    for k in word:
        S=bud(B,v,k); B=mut(B,k); v=v[:]; v[k]=S-v[k]
    return B,v
for name,w,s in [("A",[0,1],[1,0,2,3,4]),("B",[2,4],[0,1,4,3,2]),("C",[3,4],[0,1,2,4,3])]:
    B,_=run(P,v0,w); print(f"  {name} restores P after relabel:", perm(B,s)==P)
xyz=lambda v:(v[0],v[2],v[3])
for name,w in [("w_U",[0,1,2,4,0,1,2,4]),("w_V",[0,1,3,4,0,1,3,4])]:
    B,v=run(P,v0,w); print(f"  {name} restores labelled P:", B==P, " transported v0:", v)
# kernel matrices on (x,y,z): v(x,y,z) = (x,x,y,z,y+z)
def R(word):
    cols=[]
    for e in [(1,0,0),(0,1,0),(0,0,1)]:
        x,y,z=e; B,v=run(P,[x,x,y,z,y+z],word); cols.append(xyz(v))
    return [[cols[j][i] for j in range(3)] for i in range(3)]
RU=R([0,1,2,4,0,1,2,4]); RV=R([0,1,3,4,0,1,3,4]); print("  R_U =",RU,"\n  R_V =",RV)
D=[[2,-6,-6],[-6,2,1],[-6,1,2]]
al=[(1,0,0),(1,6,0),(1,0,6)]
G=[[sum(a[i]*D[i][j]*b[j] for i in range(3) for j in range(3)) for b in al] for a in al]
print("  Gram of conjugated normals:", G)
Q=lambda t: sum(t[i]*D[i][j]*t[j] for i in range(3) for j in range(3))
mv=lambda M,t: tuple(sum(M[i][j]*t[j] for j in range(3)) for i in range(3))
print("  quadratic form at (1,1,1):", Q((1,1,1)), " preserved by R_U, R_V:", Q(mv(RU,(1,1,1)))==-16 and Q(mv(RV,(3,5,7)))==Q((3,5,7)))
# freeness smoke test: random reduced words in U^{±1}, V^{±1} never give identity
def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def inv(M):
    # integer inverse via adjugate (det = 1 assumed)
    a=M; det=(a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
    cof=[[(a[(j+1)%3][(i+1)%3]*a[(j+2)%3][(i+2)%3]-a[(j+1)%3][(i+2)%3]*a[(j+2)%3][(i+1)%3]) for j in range(3)] for i in range(3)]
    return [[c//det for c in r] for r in cof], det
RUi,dU=inv(RU); RVi,dV=inv(RV)
gens=[RU,RUi,RV,RVi]; I=[[1,0,0],[0,1,0],[0,0,1]]; bad=0
for _ in range(3000):
    w=[]; 
    while len(w)<random.randint(1,10):
        l=random.randrange(4)
        if w and l==w[-1]^1: continue
        w.append(l)
    M=I
    for l in w: M=mm(M,gens[l])
    bad+= (M==I)
print("  det R_U, R_V:", dU, dV, " identity among 3000 random reduced words:", bad)
