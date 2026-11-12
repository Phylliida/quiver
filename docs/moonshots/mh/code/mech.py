"""Mechanism classification for away moves (exact distances from ball.bfs fixpoint).
For Z non-fork with d(Z)=d<=R-1 and j with d(mu_j Z) = d+1:
 (a) some max entry of Z keeps |.| >= M under mu_j  (not reduced)
 (b) all max entries reduced, but some row-j entry has |.| >= M
 (c) all max entries reduced, no row-j witness, some other entry rises to >= M
 (x) M drops  (= violation of G at mu_j Z)"""
import sys, os, json
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, is_acyclic, mat
from ball import acyclic_set, bfs

def classify(Z, j, n):
    Y = mutate(Z, j, n); m0 = M(Z)
    A = mat(Z, n); B = mat(Y, n)
    maxpairs = [(p, q) for p in range(n) for q in range(p + 1, n) if abs(A[p][q]) == m0]
    if any(abs(B[p][q]) >= m0 for p, q in maxpairs):
        return 'a'
    if any(abs(A[j][q]) >= m0 for q in range(n)):
        return 'b'
    if M(Y) >= m0:
        return 'c'
    return 'x'

def run(seed, n, R, limit):
    S = acyclic_set(seed, n)
    while True:
        dist, Rok = bfs(S, n, 2 * R, limit)
        new = [x for x, dx in dist.items() if dx > 0 and is_acyclic(x, n)]
        if not new: break
        for x in new: S |= acyclic_set(x, n)
    Rd = min(R, Rok // 2)
    c = Counter()
    for Z, dz in dist.items():
        if dz == 0 or dz >= Rd: continue
        for j in range(n):
            Y = mutate(Z, j, n)
            if dist.get(Y) == dz + 1:
                c[classify(Z, j, n)] += 1
    return c

if __name__ == '__main__':
    n, R, limit = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    tot = Counter()
    for l in open(sys.argv[4]):
        s = tuple(json.loads(l))
        tot += run(s, n, R, limit)
    print(dict(tot))
