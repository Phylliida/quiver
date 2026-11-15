import random, sys
from fractions import Fraction
import sympy as sp

def pos(x): return max(x,0)
def mutate_seed(k,B,C):
    n=len(B)
    B2=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: B2[i][j]=-B[i][j]
            else: B2[i][j]=B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j])
    C2=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if j==k: C2[i][j]=-C[i][j]
            else: C2[i][j]=C[i][j]+pos(C[i][k])*pos(B[k][j])-pos(-C[i][k])*pos(-B[k][j])
    return B2,C2
def seed(B0,ks):
    n=len(B0); B=[r[:] for r in B0]; C=[[int(i==j) for j in range(n)] for i in range(n)]
    for k in ks: B,C=mutate_seed(k,B,C)
    return B,C
def companion(B0):
    n=len(B0); return sp.Matrix(n,n,lambda a,b: 1 if a==b else (-B0[a][b] if a<b else 0))
def dual(B0,C):
    U=companion(B0); Cm=sp.Matrix(C)
    # D^T U C = I  => D^T = (U C)^{-1} => D = ((U C)^{-1})^T
    return ((U*Cm).inv()).T
def rand_quiver(n,maxw):
    while True:
        B=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                w=random.randint(0,maxw); B[i][j]=w; B[j][i]=-w
        # connected
        adj={i:set() for i in range(n)}
        for i in range(n):
            for j in range(n):
                if B[i][j]!=0: adj[i].add(j)
        seen={0}; st=[0]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        if len(seen)<n: continue
        U=companion(B); Phi=-U.inv()*U.T
        x=sp.symbols('x')
        ev=[abs(complex(r)) for r in sp.Poly(Phi.charpoly(x).as_expr(),x).nroots(n=10, maxsteps=500)]
        if max(ev)>1+1e-6: return B
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
bad=0; tot=0; exc=0
for trial in range(300):
    n=random.randint(3,5); B0=rand_quiver(n,2)
    U=companion(B0); Phi=-U.inv()*U.T
    P=[U.inv().T*sp.Matrix([int(i==a) for i in range(n)]) for a in range(n)]
    src=list(range(n))
    for _ in range(6):
        ks=[random.randrange(n) for _ in range(random.randint(0,8))]
        B1,C1=seed(B0,ks); D1=dual(B0,C1)
        B2,C2=seed(B0,src+ks); D2=dual(B0,C2)
        assert B1==B2
        for k in range(n):
            d=D1[:,k]; tot+=1
            ip=[a for a in range(n) if d==-P[a]]
            pred = P[ip[0]] if ip else Phi*d
            if ip: exc+=1
            if pred!=D2[:,k]:
                bad+=1
                if bad<=3: print("FAIL",B0,ks,k,list(d),list(D2[:,k]),list(pred))
print("total",tot,"exceptions",exc,"failures",bad)
