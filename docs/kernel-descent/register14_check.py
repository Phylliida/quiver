# improved-gadget-3.txt: 14-vertex amplified register P = [[0, A(x)D], [-A^T(x)D, 0]], A 3x4 of rank 2.
import sys
from fractions import Fraction
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut, kernel
exec(open('docs/kernel-descent/rank4_spectral_check.py').read().split('def charpoly')[1].join(['def charpoly','']) if False else '')
A=[[0,-10,6,8],[10,0,-6,-8],[-10,10,0,0]]; Dm=[[1,-1],[-1,1]]
L,R=3,4; n=2*L+2*R; P=[[0]*n for _ in range(n)]
for i in range(L):
    for j in range(R):
        for a in range(2):
            for b in range(2):
                P[2*i+a][2*L+2*j+b]=A[i][j]*Dm[a][b]; P[2*L+2*j+b][2*i+a]=-A[i][j]*Dm[a][b]
def bud(B,v,k): return sum(max(B[k][j],0)*v[j] for j in range(len(B)))
one=[1]*n
print("corank:", len(kernel(P)), " rank:", n-len(kernel(P)), " even:", all(x%2==0 for r in P for x in r),
      " P1=0:", all(sum(r)==0 for r in P), " min budget:", min(bud(P,one,k) for k in range(n)))
def run(B,u,word):
    for k in word:
        S=bud(B,u,k); B=mut(B,k); u=u[:]; u[k]=S-u[k]
    return B,u
w=list(range(n)); Bw,_=run(P,one,w); print("w = 1..14 restores P:", Bw==P)
cols=[]
for e in range(L+R):
    u=[0]*n; u[2*e]=1; u[2*e+1]=1
    _,u2=run(P,u,w); cols.append([u2[2*p] for p in range(L+R)])
M=[[cols[j][i] for j in range(L+R)] for i in range(L+R)]
def charpoly(M):
    k=len(M); Mk=[[Fraction(x) for x in r] for r in M]; c=[Fraction(1)]; AM=[[Fraction(0)]*k for _ in range(k)]
    for t in range(1,k+1):
        AM=[[sum(Mk[i][l]*(AM[l][j]+(c[-1] if l==j else 0)) for l in range(k)) for j in range(k)] for i in range(k)]
        c.append(-sum(AM[i][i] for i in range(k))/t)
    return [int(x) for x in c]
def polymul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
claimed=polymul(polymul([1,1],[1,-398,1]),polymul([1,-98,1],[1,-98,1]))
print("char poly on 7-dim pair-constant space matches (λ+1)(λ²−398λ+1)(λ²−98λ+1)²:", charpoly(M)==claimed)
