import random
from fractions import Fraction
def pos(x): return max(x,0)
def mutate(B,k):
    n=len(B); C=[row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else: C[i][j]=B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j])
    return C
# 1. gadget with general b: indices 0..3 gadget, 4=f,5=g
P=[[0,2,0,-2],[-2,0,2,0],[0,-2,0,2],[2,0,-2,0]]
qf=[2,-2,2,-2]; qg=[0,2,-2,0]
def gad(b):
    B=[[0]*6 for _ in range(6)]
    for i in range(4):
        for j in range(4): B[i][j]=P[i][j]
    for j in range(4):
        B[4][j]=qf[j]; B[j][4]=-qf[j]; B[5][j]=qg[j]; B[j][5]=-qg[j]
    B[4][5]=b; B[5][4]=-b
    return B
ok=True
for b in range(-50,51):
    B=gad(b)
    for k in [0,2,1,3]: B=mutate(B,k)
    if B!=gad(b+8): ok=False
print("gadget +8 for all b in [-50,50]:",ok)
# 4. linear independence
def conj(j): return [1+16*j,-64*j*j,4,1-16*j]
vs=[[1,0,0,1],conj(1),conj(2),conj(3)]
J=[[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]]
import itertools
def det(M):
    n=len(M)
    if n==1: return M[0][0]
    return sum((-1)**c*M[0][c]*det([r[:c]+r[c+1:] for r in M[1:]]) for c in range(n))
JV=[[sum(J[r][c]*v[c] for c in range(4)) for r in range(4)] for v in vs]
print("det of [J v_i] rows:",det(JV), " det vs:",det(vs))
print("vs:",vs)
