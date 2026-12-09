# Enumerate trees up to isomorphism as parent arrays; Alexander polynomials via leaf recursion.
import itertools, json, sys
from functools import lru_cache

def adj_of(par):
    n = len(par) + 1
    A = [set() for _ in range(n)]
    for k, p in enumerate(par):
        A[k+1].add(p); A[p].add(k+1)
    return A

def canon_rooted(A, r, parent):
    ch = sorted(canon_rooted(A, c, r) for c in A[r] if c != parent)
    return '(' + ''.join(ch) + ')'

def centers(A):
    n = len(A)
    deg = [len(a) for a in A]
    leaves = [v for v in range(n) if deg[v] <= 1]
    rem = n; removed = set()
    while rem > 2:
        nl = []
        for v in leaves:
            removed.add(v); rem -= 1
            for u in A[v]:
                if u not in removed:
                    deg[u] -= 1
                    if deg[u] == 1: nl.append(u)
        leaves = nl
    return [v for v in range(n) if v not in removed]

def canon(A):
    return min(canon_rooted(A, c, -1) for c in centers(A))

def bfs_par(A, root=0):
    # relabel so that parent < child; returns (par, perm old->new)
    order = [root]; seen = {root}; i = 0
    while i < len(order):
        v = order[i]; i += 1
        for u in sorted(A[v]):
            if u not in seen: seen.add(u); order.append(u)
    new = {v: k for k, v in enumerate(order)}
    par = [None]*(len(A)-1)
    for v in order[1:]:
        p = [u for u in A[v] if new[u] < new[v]]
        assert len(p) == 1
        par[new[v]-1] = new[p[0]]
    return par

def enumerate_trees(N):
    L = {1: [[]]}
    for n in range(1, N):
        seen = {}
        for P in L[n]:
            for v in range(n):
                Q = P + [v]
                c = canon(adj_of(Q))
                if c not in seen: seen[c] = Q
        L[n+1] = list(seen.values())
    return L

# polynomials as little-endian int lists
def padd(a, b):
    m = max(len(a), len(b)); r = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m)]
    while r and r[-1] == 0: r.pop()
    return r
def pmulX(a): return [0] + a if a else []
def pmulXm1(a): return padd(pmulX(a), [-x for x in a])

def alex(par):
    n = len(par) + 1
    pa = [None] + par
    @lru_cache(None)
    def f(S):  # S: sorted tuple
        if not S: return (1,)
        v = S[-1]; Sp = S[:-1]
        r = pmulXm1(list(f(Sp)))
        if v > 0 and pa[v] in Sp:
            r = padd(r, pmulX(list(f(tuple(x for x in Sp if x != pa[v])))))
        return tuple(r)
    return list(f(tuple(range(n))))

if __name__ == '__main__':
    L = enumerate_trees(9)
    print({n: len(L[n]) for n in L})
    out = {}
    for n in L:
        polys = [tuple(alex(P)) for P in L[n]]
        from collections import Counter
        c = Counter(polys)
        coll = [(i, j) for i in range(len(polys)) for j in range(i+1, len(polys)) if polys[i] == polys[j]]
        uniq = sum(1 for p in polys if c[p] == 1)
        print(n, 'unique', uniq, 'collisions', coll)
        out[n] = {'trees': L[n], 'alex': [list(p) for p in polys]}
    json.dump(out, open('/tmp/coq4/trees.json', 'w'))
