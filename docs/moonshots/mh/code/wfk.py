"""WF_K test with K = non-away vertices {k: d(mu_k Z) <= d(Z)} on exact balls.
WF_K: (1) Z - K acyclic; (2) every oriented 3-cycle (k,q,j) with k in K, j not in K: |b_qj| >= |b_kq| (only needed when
|b_kq| = M(Z) and j a descent; we test the max-restricted version (2m) and the full version (2f))."""
import sys, os, json
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, is_acyclic, mat, acyclic_on, M
from ball import acyclic_set, bfs

def test(Z, n, K):
    A = mat(Z, n); m0 = M(Z)
    c1 = acyclic_on(A, [v for v in range(n) if v not in K])
    c2f = c2m = True
    for k in K:
        for q in range(n):
            for j in range(n):
                if len({k, q, j}) < 3 or j in K: continue
                cyc = (A[k][q] > 0 and A[q][j] > 0 and A[j][k] > 0) or (A[k][q] < 0 and A[q][j] < 0 and A[j][k] < 0)
                if not cyc: continue
                if abs(A[q][j]) < abs(A[k][q]):
                    c2f = False
                    if abs(A[k][q]) == m0: c2m = False
    return c1, c2f, c2m

n, R, limit = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
c = Counter(); ex = []
for l in open(sys.argv[4]):
    s = tuple(json.loads(l)); S = acyclic_set(s, n)
    while True:
        dist, Rok = bfs(S, n, 2 * R, limit)
        new = [x for x, dx in dist.items() if dx > 0 and is_acyclic(x, n)]
        if not new: break
        for x in new: S |= acyclic_set(x, n)
    Rd = min(R, Rok // 2)
    for Z, dz in dist.items():
        if dz == 0 or dz >= Rd: continue
        K = [k for k in range(n) if dist.get(mutate(Z, k, n), 99) <= dz]
        r = test(Z, n, K)
        c[r] += 1
        if not (r[0] and r[2]) and len(ex) < 5: ex.append((Z, dz, K, r))
print(sorted(c.items())); print(ex)
