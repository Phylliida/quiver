"""SURF4 quiver toolkit: mutation, canonical forms (cached), classes with BFS parent pointers,
infinite-path search, F3 extension search."""
import itertools, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts')
from quivers import mutate, relabel, canon as canon0, from_arrows

_cc = {}
def canon(M):
    r = _cc.get(M)
    if r is None:
        r = canon0(M); _cc[M] = r
    return r

def maxabs(M):
    return max(abs(x) for r in M for x in r)

def conn(M):
    n = len(M); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if M[i][j] and j not in seen: seen.add(j); st.append(j)
    return len(seen) == n

def mclass(M, limit=10**6):
    """BFS over canonical forms (bound 2). Returns dict canon -> (parent canon, k) or None if infinite."""
    C0 = canon(M)[0]
    par = {C0: None}; L = [C0]; i = 0
    while i < len(L):
        C = L[i]; i += 1
        for k in range(len(C)):
            N = mutate(C, k)
            if maxabs(N) > 2: return None
            D = canon(N)[0]
            if D not in par:
                par[D] = (C, k); L.append(D)
                if len(L) > limit: return None
    return par

def inf_path(M, limit=200000):
    """shortest labelled mutation path from M to a quiver with |b|>=3 (BFS over canonical forms,
    labelled representative kept). Returns list of vertices or None if the class is finite."""
    from collections import deque
    C0 = canon(M)[0]
    seen = {C0}; dq = deque([(M, [])])
    while dq:
        X, path = dq.popleft()
        for k in range(len(X)):
            Y = mutate(X, k)
            if maxabs(Y) > 2: return path + [k]
            D = canon(Y)[0]
            if D not in seen:
                seen.add(D); dq.append((Y, path + [k]))
                if len(seen) > limit: raise Exception('limit')
    return None

def allowed3():
    A = set()
    for w in itertools.product(range(-2, 3), repeat=3):
        if sum(1 for x in w if x) < 2: continue
        M = ((0, w[0], -w[2]), (-w[0], 0, w[1]), (w[2], -w[1], 0))
        if mclass(M, limit=1000) is not None: A.add(w)
    return A
A3 = allowed3()

def tri_ok(x, y, z):
    """triple (B01, B12, B20) connected => allowed"""
    if sum(1 for t in (x, y, z) if t) < 2: return True
    return (x, y, z) in A3

def ext(R, col):
    m = len(R)
    M = [list(r) + [-col[i]] for i, r in enumerate(R)]
    M.append(list(col) + [0])
    return tuple(tuple(r) for r in M)

def survivors(R):
    """columns c (c[i] = B[v][i], v = new last vertex) with all triples (a, b, v) allowed, c != 0"""
    m = len(R); res = []
    def rec(ws):
        k = len(ws)
        if k == m:
            if any(ws): res.append(tuple(ws))
            return
        for x in range(-2, 3):
            ok = True
            for a in range(k):
                # triple (a, k, v): B a k, B k v, B v a  = R[a][k], -x, ws[a]
                if not tri_ok(R[a][k], -x, ws[a]): ok = False; break
            if ok: rec(ws + [x])
    rec([])
    return res
