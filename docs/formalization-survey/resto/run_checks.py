import sys, random, itertools
sys.path.insert(0, '.')
from restoring_bfs import *
import sympy as sp

def analyse(name, P, v, depth):
    rest, kd, ns = bfs(P, v, depth)
    K = kernel_basis(P); r = len(K)
    Rs = [restrict(T, K) for (_, T) in rest]
    I = sp.eye(r)
    tors = [R for R in Rs if R != I and any(R**j == I for j in range(1, 13))]
    nc = 0
    if r == 2:
        d1 = [R for R in Rs if R.det() == 1]
        nc = sum(1 for A in d1 for B in d1 if A*B != B*A)
    print(f"{name}: corank {r}, states {ns}, restoring found {len(rest)}, kernel-det consistent {kd}, "
          f"torsion {len(tors)}, noncommuting det1 pairs (corank 2) {nc}, dets {sorted(set(int(R.det()) for R in Rs))}")
    return Rs

C4 = [[0,4,0,-4],[-4,0,4,0],[0,-4,0,4],[4,0,-4,0]]
analyse("weight-4 4-cycle", C4, [1,1,1,1], 12)
S = [[0,6,-6,0],[-6,0,4,2],[6,-4,0,-2],[0,-2,2,0]]
analyse("D2 S", S, [5,6,6,3], 12)
P5 = [[0,0,6,6,-6],[0,0,-6,-6,6],[-6,6,0,0,0],[-6,6,0,0,0],[6,-6,0,0,0]]
analyse("P5 register", P5, [1,1,1,1,2], 10)

rng = random.Random(1)
found = 0; tries = 0
while found < 25 and tries < 200000:
    tries += 1
    n = 4
    b = {}
    for i in range(n):
        for j in range(i+1, n):
            b[(i,j)] = 2*rng.randint(-4, 4)
    P = [[0]*n for _ in range(n)]
    for (i,j),x in b.items(): P[i][j] = x; P[j][i] = -x
    if P[0][1]*P[2][3] - P[0][2]*P[1][3] + P[0][3]*P[1][2] != 0: continue
    if sp.Matrix(P).rank() != 2: continue
    v = strict_v(P, 8)
    if v is None: continue
    found += 1
    analyse(f"rand4 #{found} P={P} v={v}", P, v, 11)
