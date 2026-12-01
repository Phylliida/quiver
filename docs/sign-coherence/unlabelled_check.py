"""Robustness: is the walk (1,3,2,4)^k on the weight-4 4-cycle still a geodesic when seeds are identified up to
simultaneous relabelling of mutable vertices (B -> sBs^-1, C -> C s; the frozen rows are the fixed initial
coefficients and are not permuted)?  GN's definition uses labelled seeds; this is a stricter test."""
from itertools import permutations
import sys
def mutate(M, k, n):
    R = [row[:] for row in M]
    for i in range(len(M)):
        for j in range(n):
            if i == k or j == k: R[i][j] = -M[i][j]
            else: R[i][j] = M[i][j] + (abs(M[i][k]) * M[k][j] + M[i][k] * abs(M[k][j])) // 2
    return R
n = 4; P = list(permutations(range(n)))
def canon(M):
    best = None
    for s in P:   # new index j <- old index s[j]
        Bp = tuple(M[s[i]][s[j]] for i in range(n) for j in range(n))
        Cp = tuple(M[n + u][s[j]] for u in range(n) for j in range(n))
        t = Bp + Cp
        if best is None or t < best: best = t
    return best
B = [[0,4,0,-4],[-4,0,4,0],[0,-4,0,4],[4,0,-4,0]]
start = [r[:] for r in B] + [[int(i == j) for j in range(n)] for i in range(n)]
R = int(sys.argv[1]) if len(sys.argv) > 1 else 9
dist = {canon(start): 0}; layer = [start]
for d in range(1, R + 1):
    nxt = []
    for M in layer:
        for k in range(n):
            N = mutate(M, k, n); c = canon(N)
            if c not in dist: dist[c] = d; nxt.append(N)
    layer = nxt
W = [start]
for k in [0, 2, 1, 3] * 5:
    if len(W) > R: break
    W.append(mutate(W[-1], k, n))
res = [(k, dist.get(canon(w))) for k, w in enumerate(W)]
print(f"unlabelled BFS radius {R}: {len(dist)} seed classes")
print("walk (step, unlabelled distance):", res)
print("geodesic:", all(d == k for k, d in res))
