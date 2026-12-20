# Check of the prover claim (2026-12-20, #quiverproofs): on the acyclic root of the 8(d) example, X = e2, Y = e1+e2 are quasi-simple, a_m = chi(U, tau^m V) > 0 for m >= 2, only the mouth is rigid.
from fractions import Fraction
import itertools
n = 5
arrows = {(0,3):2,(0,4):3,(1,2):1,(1,4):1,(2,4):1,(3,1):1}
E = [[(1 if i==j else 0) - arrows.get((i,j),0) for j in range(n)] for i in range(n)]
def mat_inv(M):
    n=len(M); A=[[Fraction(x) for x in r]+[Fraction(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        pv=A[c][c]; A[c]=[x/pv for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    return [r[n:] for r in A]
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
Ei = mat_inv(E); ET=[list(r) for r in zip(*E)]
Phi = [[-x for x in r] for r in mm(Ei, ET)]
# char poly via Faddeev-LeVerrier
def charpoly(A):
    n=len(A); I=[[Fraction(int(i==j)) for j in range(n)] for i in range(n)]; M=[[Fraction(0)]*n for _ in range(n)]; c=[Fraction(1)]
    for k in range(1,n+1):
        M=[[ (mm(A,M)[i][j] if k>1 else 0) + c[-1]*I[i][j] for j in range(n)] for i in range(n)]
        AM=mm(A,M); ck=-sum(AM[i][i] for i in range(n))/k; c.append(ck)
    return c
print('charpoly coeffs (t^5 ... 1):', [int(x) for x in charpoly(Phi)])
chi = lambda x,y: sum(x[i]*E[i][j]*y[j] for i in range(n) for j in range(n))
ap = lambda M,v: [sum(M[i][j]*v[j] for j in range(n)) for i in range(n)]
X=[0,0,1,0,0]; Y=[0,1,1,0,0]
print('chi(X,X), chi(Y,Y), chi(X,Y), chi(Y,X):', chi(X,X), chi(Y,Y), chi(X,Y), chi(Y,X))
for U,V,nm in ((X,X,'XX'),(X,Y,'XY'),(Y,X,'YX'),(Y,Y,'YY')):
    vals=[]; W=V
    for m in range(0,25):
        vals.append(chi(U,W)); W=ap(Phi,W)
    print(nm, 'a_0..a_5 =', [int(v) for v in vals[:6]], ' all a_m>0 for 2<=m<25:', all(v>0 for v in vals[2:]))
for U,nm in ((X,'X'),(Y,'Y')):
    s=[0]*n; W=U; norms=[]
    for l in range(1,8):
        s=[a+b for a,b in zip(s,W)]; norms.append(int(chi(s,s))); W=ap(Phi,W)
    print('Euler norms of quasi-length 1..7 in comp of', nm, norms)
# Regularity test of the five witness modules and Phi e1, Phi e2 (P11-REGULAR, last subsection).
print('Phi e1 =', [int(x) for x in ap(Phi,[1,0,0,0,0])], ' Phi e2 =', [int(x) for x in ap(Phi,[0,1,0,0,0])])
Phinv = mat_inv(Phi)
vecs = {'X':[0,0,1,0,0],'A':[3,0,1,6,1],'B':[0,0,0,1,0],'C':[0,1,1,1,0],'Y':[0,1,1,0,0]}
for P,nm in ((Phi,'Phi'),(Phinv,'Phi^-1')):
    mins=[None]*4; ok=True
    for v in vecs.values():
        pw=[v]
        for _ in range(4): pw.append(ap(P,pw[-1]))
        ok &= all(x>=0 for x in pw[1])
        diffs=[[a-b for a,b in zip(pw[2],pw[0])],[a-b for a,b in zip(pw[2],pw[1])],[a-b for a,b in zip(pw[3],pw[2])],[a-b for a,b in zip(pw[4],pw[3])]]
        for i,d in enumerate(diffs): m=min(d); mins[i]=m if mins[i] is None else min(mins[i],m)
    print(nm, 'Pv>=0 all:', ok, ' minima of P2-P0, P2-P1, P3-P2, P4-P3:', [int(m) for m in mins])
print('(prover labels, zero-based) Phi e_1 =', [int(x) for x in ap(Phi,[0,1,0,0,0])], ' Phi e_2 =', [int(x) for x in ap(Phi,[0,0,1,0,0])])
