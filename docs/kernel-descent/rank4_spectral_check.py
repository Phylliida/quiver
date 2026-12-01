# improved-gadget-3.txt: rank-4, 12-vertex P_3 = [[0, A(x)D],[-A^T(x)D, 0]] with A_ij = 4(i-j), D = [[1,-1],[-1,1]].
# Checks: rank, P1=0, strict budgets; T = (all left)(all right) restores P; char poly of transport on the 6-dim
# pair-constant kernel subspace; the 24-mutation pair word w and its claimed char poly.
import sys
from fractions import Fraction
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut, kernel
m=3
A=[[4*(i-j) for j in range(m)] for i in range(m)]; Dm=[[1,-1],[-1,1]]
n=4*m; P=[[0]*n for _ in range(n)]
for i in range(m):
    for j in range(m):
        for a in range(2):
            for b in range(2):
                P[2*i+a][2*m+2*j+b]=A[i][j]*Dm[a][b]; P[2*m+2*j+b][2*i+a]=-A[i][j]*Dm[a][b]
def bud(B,v,k): return sum(max(B[k][j],0)*v[j] for j in range(len(B)))
one=[1]*n
print("corank:", len(kernel(P)), " P1=0:", all(sum(r)==0 for r in P), " strict budgets:", all(bud(P,one,k)>2 for k in range(n)))
def run(B,u,word):
    for k in word:
        S=bud(B,u,k); B=mut(B,k); u=u[:]; u[k]=S-u[k]
    return B,u
T=list(range(2*m))+list(range(2*m,4*m))
BT,_=run(P,one,T); print("T = L R restores P:", BT==P)
# transport matrix on pair-constant subspace (coords: one value per pair, 2m pairs)
def transport_matrix(word):
    cols=[]
    for e in range(2*m):
        u=[0]*n; u[2*e]=1; u[2*e+1]=1
        _,u2=run(P,u,word); cols.append([u2[2*p] for p in range(2*m)])
    return [[cols[j][i] for j in range(2*m)] for i in range(2*m)]
def charpoly(M):
    # Faddeev-LeVerrier with Fractions
    k=len(M); I=[[Fraction(int(i==j)) for j in range(k)] for i in range(k)]
    Mk=[[Fraction(x) for x in r] for r in M]; c=[Fraction(1)]; AM=[[Fraction(0)]*k for _ in range(k)]
    for t in range(1,k+1):
        AM=[[sum(Mk[i][l]*(AM[l][j]+(c[-1] if l==j else 0)) for l in range(k)) for j in range(k)] for i in range(k)]
        c.append(-sum(AM[i][i] for i in range(k))/t)
    return [int(x) for x in c]
print("char poly of T on pair-constant subspace:", charpoly(transport_matrix(T)))
w_pairs=[1,2,5,6,2,3,6,4,3,1,4,5]
w=[x for p in w_pairs for x in (2*(p-1),2*(p-1)+1)]
Bw,_=run(P,one,w); print("pair word w restores labelled P:", Bw==P)
print("char poly of w on pair-constant subspace:", charpoly(transport_matrix(w)), "(claimed [1,-69766,-125283825,-268337940,-125283825,-69766,1])")
