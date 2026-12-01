# improved-gadget-3.txt: 18-vertex ordinary quiver (16-vertex register with invertible E + 2 data rows).
import sys
from fractions import Fraction
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut, kernel
E=[[0,0,-18,18,10,8,28,26],[0,0,18,18,-8,10,26,28],[18,-18,0,0,-8,-10,10,8],[-18,-18,0,0,-10,-8,8,10],
   [-10,8,8,10,0,0,18,18],[-8,-10,10,8,0,0,18,18],[-28,-26,-10,-8,-18,-18,0,0],[-26,-28,-8,-10,-18,-18,0,0]]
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
P=[[E[p//2][q//2]*D2[p%2][q%2] for q in range(16)] for p in range(16)]
q1=[2,-2,0,0,-4,4,-2,2]; q2=[0,0,2,-2,2,-2,-4,4]
def rowsQ(a,b): return [[x for val in a for x in (val,val)],[x for val in b for x in (val,val)]]
def full(qa,qb):
    Q=rowsQ(qa,qb); N=18; B=[[0]*N for _ in range(N)]
    for i in range(16):
        for j in range(16): B[i][j]=P[i][j]
    for f in range(2):
        for k in range(16): B[16+f][k]=Q[f][k]; B[k][16+f]=-Q[f][k]
    return B
B=full(q1,q2)
def bud(M,v,k): return sum(max(M[k][j],0)*v[j] for j in range(len(M)))
v=[1]*16+[0,0]
print("det E =", det(E), "(claimed 429981696);  corank P:", len(kernel(P)), " full rank:", 18-len(kernel(B)),
      " Bv=0:", all(sum(B[i][j]*v[j] for j in range(18))==0 for i in range(18)),
      " min principal budget:", min(bud(B,v,k) for k in range(16)), " even:", all(x%2==0 for r in B for x in r))
batch={'A':[0,1,2,3],'B':[4,5,6,7],'C':[8,9,10,11],'D':[12,13,14,15]}
def run(M,word):
    for ch in word:
        for k in batch[ch]: M=mut(M,k)
    return M
for word in ['ABAB','DABC','BADC']:
    M=run(B,word)
    princ=all(M[i][j]==B[i][j] for i in range(16) for j in range(16)); dd=M[16][17]==B[16][17]
    r1=[M[16][2*p] for p in range(8)]; r2=[M[17][2*p] for p in range(8)]
    pairc=all(M[16+f][2*p]==M[16+f][2*p+1] for f in range(2) for p in range(8))
    print(f"  {word}: principal restored {princ}, data-data restored {dd}, data rows pair-constant {pairc}, rows {r1} {r2}")
