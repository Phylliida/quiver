"""SURF4 certificate computation: codes, permutations, equivalence/infinite paths, FibSys finder."""
import sys, itertools
sys.path.insert(0, '.')
from qlib import *

def code(M):
    n = len(M); c = 0
    for i in range(n):
        for j in range(n):
            c |= (M[i][j] + 2) << (3 * (n * i + j))
    return c

def perm_code(p):
    """p: list with Y[a][b] = T[p[a]][p[b]]; fields 0..n-1 = p, fields n..2n-1 = inverse"""
    n = len(p); inv = [0] * n
    for a in range(n): inv[p[a]] = a
    c = 0
    for a in range(n): c |= p[a] << (4 * a)
    for t in range(n): c |= inv[t] << (4 * (n + t))
    return c

def find_perm(Y, T):
    """p with Y[a][b] == T[p[a]][p[b]]"""
    CY, pY = canon(Y); CT, pT = canon(T)
    assert CY == CT
    # CY = relabel(Y, pY): CY[a][b] = Y[pY[a]][pY[b]]; CT[a][b] = T[pT[a]][pT[b]]
    # Y[x][y] = CY[pYinv x][pYinv y] = T[pT[pYinv x]][...]
    n = len(Y); pYinv = [0] * n
    for a in range(n): pYinv[pY[a]] = a
    p = [pT[pYinv[x]] for x in range(n)]
    assert all(Y[a][b] == T[p[a]][p[b]] for a in range(n) for b in range(n))
    return p

class Target:
    """a mutation-finite class with a chosen representative and BFS parent pointers"""
    def __init__(self, rep, name=None):
        self.rep = rep; self.name = name
        self.par = mclass(rep)
        assert self.par is not None
        self.C0 = canon(rep)[0]
    def __contains__(self, X):
        return canon(X)[0] in self.par
    def path(self, X):
        """vertices ks with mutateSeq ks X = relabel p rep; returns (ks, p)"""
        Y = X; ks = []
        while canon(Y)[0] != self.C0:
            P, _ = self.par[canon(Y)[0]]
            for j in range(len(Y)):
                Z = mutate(Y, j)
                if maxabs(Z) <= 2 and canon(Z)[0] == P:
                    Y = Z; ks.append(j); break
            else:
                raise Exception('no parent step')
        return ks, find_perm(Y, self.rep)

def cert_for(X, targets):
    """('eq', ks, pcode, t) or ('inf', ks)"""
    for t, T in enumerate(targets):
        if X in T:
            ks, p = T.path(X)
            return ('eq', ks, perm_code(p), t)
    ks = inf_path(X)
    assert ks is not None, 'finite class not among targets'
    return ('inf', ks)

# ---------- FibSys finder ----------
def tri_mat(n, F):
    M = [[0] * n for _ in range(n)]
    for i in range(3):
        for v in F[i]:
            for w in F[(i + 1) % 3]:
                M[v][w] += 1; M[w][v] -= 1
    return M

def find_fibsys(B, maxtri=20):
    n = len(B)
    R = [list(r) for r in B]
    slots = [0] * n     # number of triangles containing v
    excl = [False] * n  # v in a 2-element fibre
    sol = []
    def avail(v):
        return not excl[v] and slots[v] < 2
    def rec():
        # first nonzero entry
        pair = None
        for u in range(n):
            for w in range(n):
                if R[u][w] > 0: pair = (u, w); break
            if pair: break
        if pair is None: return True
        if len(sol) >= maxtri: return False
        u, w = pair
        others = [x for x in range(n) if x not in (u, w)]
        # F0 contains u, F1 contains w; options
        for F0x in [None] + others:
            for F1x in [None] + others:
                if F1x is not None and F1x == F0x: continue
                rest = [x for x in others if x not in (F0x, F1x)]
                F2opts = [()] + [(x,) for x in rest] + list(itertools.combinations(rest, 2))
                for F2 in F2opts:
                    F0 = (u,) if F0x is None else (u, F0x)
                    F1 = (w,) if F1x is None else (w, F1x)
                    F = (F0, F1, tuple(F2))
                    vs = [v for f in F for v in f]
                    ok = all(avail(v) for v in vs)
                    # 2-fibre vertices must be in no other triangle
                    for f in F:
                        if len(f) == 2 and any(slots[v] > 0 for v in f): ok = False
                    if not ok: continue
                    T = tri_mat(n, F)
                    for a in range(n):
                        for b in range(n): R[a][b] -= T[a][b]
                    for f in F:
                        for v in f:
                            slots[v] += 1
                            if len(f) == 2: excl[v] = True
                    sol.append(F)
                    if rec(): return True
                    sol.pop()
                    for f in F:
                        for v in f:
                            slots[v] -= 1
                            if len(f) == 2: excl[v] = False
                    for a in range(n):
                        for b in range(n): R[a][b] += T[a][b]
        return False
    if rec(): return [tuple(tuple(f) for f in F) for F in sol]
    return None

# ---------- 4-vertex star test (matches Lean okNew4) ----------
QSET = None
def _qset():
    global QSET
    if QSET is None:
        m = int(open('/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts4/quadmask.txt').read())
        QSET = m
    return QSET
def qbit(t): return (_qset() >> t) & 1 == 1
def qidx6(e): return sum((x + 2) * 5 ** p for p, x in enumerate(e))
def survivors4(R):
    m = len(R); res = []
    def rec(ws):
        c = len(ws)
        if c == m:
            if any(ws): res.append(tuple(ws))
            return
        for x in range(-2, 3):
            ok = all(tri_ok(R[a][c], -x, ws[a]) for a in range(c))
            if ok and x != 0:
                for b in range(c):
                    for a in range(b):
                        if ws[a] != 0 and ws[b] != 0 and not qbit(qidx6([R[a][b], R[a][c], R[b][c], -ws[a], -ws[b], -x])):
                            ok = False; break
                    if not ok: break
            if ok: rec(ws + [x])
    rec([])
    return res

def prefixes4(R, d):
    """valid prefixes of length d in Lean search order (okNew4)"""
    m = len(R); res = []
    def okx(ws, x):
        c = len(ws)
        if not all(tri_ok(R[a][c], -x, ws[a]) for a in range(c)): return False
        if x == 0: return True
        for b in range(c):
            for a in range(b):
                if ws[a] != 0 and ws[b] != 0 and not qbit(qidx6([R[a][b], R[a][c], R[b][c], -ws[a], -ws[b], -x])):
                    return False
        return True
    def rec(ws):
        if len(ws) == d: res.append(tuple(ws)); return
        for x in range(-2, 3):
            if okx(ws, x): rec(ws + [x])
    rec([])
    return res, okx

def completions4(R, pre):
    m = len(R); res = []
    _, okx = prefixes4(R, 0)
    def rec(ws):
        if len(ws) == m:
            if any(ws): res.append(tuple(ws))
            return
        for x in range(-2, 3):
            if okx(ws, x): rec(ws + [x])
    rec(list(pre))
    return res

def _inv(M):
    return tuple(sorted(tuple(sorted(r)) for r in M))

def inf_path2(M, limit=200000, beam=2000, depth=40):
    """BFS with cheap invariant dedup; then beam search on sum |b|. Returns path or None (finite or failed)."""
    from collections import deque
    seen = {_inv(M)}; dq = deque([(M, [])])
    while dq and len(seen) < limit:
        X, path = dq.popleft()
        for k in range(len(X)):
            Y = mutate(X, k)
            if maxabs(Y) > 2: return path + [k]
            I = _inv(Y)
            if I not in seen:
                seen.add(I); dq.append((Y, path + [k]))
    if not dq: return None   # explored everything (up to invariant): treat as finite
    # beam search
    layer = [(M, [])]
    seen2 = {_inv(M)}
    for _ in range(depth):
        nxt = []
        for X, path in layer:
            for k in range(len(X)):
                Y = mutate(X, k)
                if maxabs(Y) > 2: return path + [k]
                I = _inv(Y)
                if I not in seen2:
                    seen2.add(I); nxt.append((sum(abs(x) for r in Y for x in r), Y, path + [k]))
        nxt.sort(key=lambda t: -t[0])
        layer = [(Y, p) for _, Y, p in nxt[:beam]]
        if not layer: return None
    raise Exception('beam failed')

def cert_for2(X, targets):
    for t, T in enumerate(targets):
        if X in T:
            ks, p = T.path(X)
            return ('eq', ks, perm_code(p), t)
    ks = inf_path2(X)
    assert ks is not None, 'finite class not among targets'
    return ('inf', ks)
