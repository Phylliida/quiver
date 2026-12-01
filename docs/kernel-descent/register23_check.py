# improved-gadget-3.txt (~line 14600+): 23-vertex selector quiver B23 = [[P, -Q^T],[Q, 0]], P = E10 (x) [[1,-1],[-1,1]].
import sys
from fractions import Fraction
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut, kernel
exec(open('docs/kernel-descent/register18_check.py').read().split('D2=[[1')[0].split('E=[[0,0,-18')[0])
E8=[[0,0,-12,12,16,14,10,8],[0,0,12,12,-14,16,8,10],[12,-12,0,0,-8,-10,16,14],[-12,-12,0,0,-10,-8,14,16],
    [-16,14,8,10,0,0,12,12],[-14,-16,10,8,0,0,12,12],[-10,-8,-16,-14,-12,-12,0,0],[-8,-10,-14,-16,-12,-12,0,0]]
U=[[12,10],[10,12],[12,10],[10,12],[12,12],[12,12],[10,12],[12,10]]
E10=[[0]*10 for _ in range(10)]
for i in range(8):
    for j in range(8): E10[i][j]=E8[i][j]
    for j in range(2): E10[i][8+j]=U[i][j]; E10[8+j][i]=-U[i][j]
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            f=M[i][c]/M[c][c]; M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return d
D2=[[1,-1],[-1,1]]
P=[[E10[p//2][q//2]*D2[p%2][q%2] for q in range(20)] for p in range(20)]
def vis(d): return [x for di in d for x in (di,di,-di,-di)]
def hid(h): return [x for hi in h for x in (hi,hi,hi,hi)]
Q=[vis([2,0,-4,-2,-2]), vis([0,2,2,-4,-4]), hid([0,-2960,154,6,0])]
N=23; B=[[0]*N for _ in range(N)]
for i in range(20):
    for j in range(20): B[i][j]=P[i][j]
for f in range(3):
    for k in range(20): B[20+f][k]=Q[f][k]; B[k][20+f]=-Q[f][k]
def bud(M,v,k): return sum(max(M[k][j],0)*v[j] for j in range(len(M)))
v=[x for c in (3,3,57,17,17) for x in (c,c,c,c)]+[0,0,0]
print("det E10 =", det(E10), "(claimed 225085722624);  skew/even:", all(B[i][j]==-B[j][i] for i in range(N) for j in range(N)), all(x%2==0 for r in B for x in r))
print("Bv=0 with v = (3,3,57,17,17)-batches, 0 on data:", all(sum(B[i][j]*v[j] for j in range(N))==0 for i in range(N)),
      " strict budgets on computational vertices:", all(bud(B,v,k)>2*v[k] for k in range(20)))
batch={'A':0,'B':1,'C':2,'D':3,'E':4}
def run(M,word):
    for ch in word:
        for k in range(4*batch[ch],4*batch[ch]+4): M=mut(M,k)
    return M
w='DABC'; u1=w*2; words={'u1':u1,'v1':'A'+u1+'A','u2':'AE'+u1+'EA','v2':'E'+u1+'E'}
for name,wd in words.items():
    M=run(B,wd)
    princ=all(M[i][j]==B[i][j] for i in range(20) for j in range(20))
    sel=[M[22][4*i] for i in range(5)]; selpat=all(M[22][4*i+a]==M[22][4*i] for i in range(5) for a in range(4))
    ff=[[M[20+a][20+b]-B[20+a][20+b] for b in range(3)] for a in range(3)]
    d1=[M[20][4*i] for i in range(5)]; d2=[M[21][4*i] for i in range(5)]
    print(f"  {name}: principal restored {princ}; selector batches {sel} (constant {selpat}); data rows {d1} {d2}; frozen-block change {ff}")
