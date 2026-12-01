"""Numerical verification of every step of the proposed counterexample to the Gekhtman-Nakanishi asymptotic sign
coherence conjecture (arXiv:1904.00971, Conj. 2.3):
  B = directed 4-cycle 1->2->3->4->1 with all weights 4, mu = (1,3,2,4)^infinity (0-indexed: 0,2,1,3), rows a and -a
  with a pair-constant (a_1 = a_3, a_2 = a_4).
Checks, by BFS over the exchange graph of the principal framing up to radius R:
  (1) the walk is a geodesic: dist(W_k) = k;
  (2) the grading map seed -> (B, v) with v = C^{-1} v0 is a graph homomorphism (v transports by Tang's rule);
  (3) no flat steps (budget_k != 2 v_k) at any visited seed;
  (4) h(seed) := length of a greedy descent run of its graded state satisfies |h(child) - h(parent)| = 1 on every edge,
      h <= dist, and h(W_k) = k;
  (5) rows a and -a stay exact negatives after every pair move, and are nonzero."""
import sys
from fractions import Fraction as Fr

def mutate(M, k, n):
    R = [row[:] for row in M]
    for i in range(len(M)):
        for j in range(n):
            if i == k or j == k: R[i][j] = -M[i][j]
            else: R[i][j] = M[i][j] + (abs(M[i][k]) * M[k][j] + M[i][k] * abs(M[k][j])) // 2
    return R
def key(M): return tuple(x for r in M for x in r)
def solve(C, b):
    n = len(C); A = [[Fr(C[i][j]) for j in range(n)] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]; A[r] = [x - f*y for x, y in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]
def budget(B, v, k): return sum(max(B[i][k], 0) * v[i] for i in range(len(B)))
def transport(B, v, k):
    w = list(v); w[k] = -v[k] + budget(B, v, k); return w
def height(B, v):
    n = len(B); h = 0
    while True:
        d = next((k for k in range(n) if budget(B, v, k) < 2 * v[k]), None)
        if d is None: return h, (B, v)
        v = transport(B, v, d); B = mutate(B, d, n); h += 1

e = 4; n = 4
B0 = [[0, e, 0, -e], [-e, 0, e, 0], [0, -e, 0, e], [e, 0, -e, 0]]
v0 = [1, 1, 1, 1]
assert all(sum(B0[i][j] * v0[j] for j in range(n)) == 0 for i in range(n))
R = int(sys.argv[1]) if len(sys.argv) > 1 else 9
start = [r[:] for r in B0] + [[int(i == j) for j in range(n)] for i in range(n)]
def gv(M):  # v = C^{-1} v0 where C = bottom block (column k = c-vector of k)
    C = [M[n + i][:] for i in range(n)]
    return [int(x) for x in solve(C, v0)] if True else None
dist = {key(start): 0}; layer = [start]; edges_bad = flats = hbad = 0; nedges = 0
hcache = {}
def H(M):
    kk = key(M)
    if kk not in hcache:
        B = [r[:] for r in M[:n]]; hcache[kk] = height(B, gv(M))[0]
    return hcache[kk]
for d in range(1, R + 1):
    nxt = []
    for M in layer:
        B = [r[:] for r in M[:n]]; v = gv(M)
        for k in range(n):
            if budget(B, v, k) == 2 * v[k]: flats += 1
            N = mutate(M, k, n); nedges += 1
            if gv(N) != transport(B, v, k): edges_bad += 1
            if abs(H(N) - H(M)) != 1: hbad += 1
            kk = key(N)
            if kk not in dist: dist[kk] = d; nxt.append(N)
    layer = nxt
print(f"BFS radius {R}: {len(dist)} seeds, {nedges} edges examined")
print("(2) grading map is a homomorphism on all examined edges:", edges_bad == 0)
print("(3) no flat steps at any examined seed:", flats == 0)
print("(4) |dh| = 1 on all examined edges:", hbad == 0, "; h <= dist everywhere:",
      all(H([list(kk[i*n:(i+1)*n]) for i in range(2*n)]) <= dd for kk, dd in dist.items()))
walk = [start]; seq = [0, 2, 1, 3] * 10
for k in seq[:R]: walk.append(mutate(walk[-1], k, n))
print("(1)+(4) walk (step, dist, h):", [(k, dist.get(key(W)), H(W)) for k, W in enumerate(walk)])
a = [1, 2, 1, 2]
M = [r[:] for r in B0] + [a[:], [-x for x in a]]; ok = True; signs = []
for t in range(40):
    p = t % 2; M = mutate(mutate(M, p * 1 if p == 1 else 0, n), 3 if p == 1 else 2, n)
    ok &= M[n] == [-x for x in M[n + 1]] and any(M[n]); signs.append(tuple((x > 0) - (x < 0) for x in M[n]))
print("(5) a and -a exact negatives and nonzero after each of 40 pair moves:", ok)
print("    sign vectors of a after the first pair moves:", signs[:6])
