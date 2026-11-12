"""Enumerate trees on n vertices up to isomorphism; group by Alexander polynomial det(tU - U^T) (U = I - N, edges i<j).
Prints the collision groups with edge lists (1-based) in a canonical-ish labelling."""
import sys, itertools
from sympy import Matrix, symbols, factor_list, Poly
t = symbols('t')
def canon(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    # centres
    deg = [len(x) for x in adj]; leaves = [i for i in range(n) if deg[i] <= 1]; rem = n
    while rem > 2:
        rem -= len(leaves); new = []
        for l in leaves:
            for nb in adj[l]:
                deg[nb] -= 1
                if deg[nb] == 1: new.append(nb)
            deg[l] = 0
        leaves = new
    def enc(v, p): return '(' + ''.join(sorted(enc(c, v) for c in adj[v] if c != p)) + ')'
    return min(enc(c, -1) for c in leaves) if n > 1 else '()'
def trees(n):
    cur = {canon(1, []): []}
    for m in range(2, n + 1):
        nxt = {}
        for e in cur.values():
            for v in range(m - 1):
                e2 = e + [(v, m - 1)]; c = canon(m, e2)
                if c not in nxt: nxt[c] = e2
        cur = nxt
    return list(cur.values())
def alex(n, edges):
    U = Matrix.eye(n)
    for a, b in edges: U[min(a, b), max(a, b)] = -1
    return Poly((t * U - U.T).det(), t)
n = int(sys.argv[1]); T = trees(n); groups = {}
for e in T: groups.setdefault(tuple(alex(n, e).all_coeffs()), []).append(e)
print('trees', len(T), 'distinct polynomials', len(groups))
for k, v in groups.items():
    if len(v) > 1:
        print('POLY', list(k))
        for e in v: print('   ', [[a + 1, b + 1] for a, b in e], 'degrees', sorted([sum(1 for x in e if i in x) for i in range(n)], reverse=True))
