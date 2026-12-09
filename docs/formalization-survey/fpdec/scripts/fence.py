"""Transcription of FPSTConj.fq (Fence.lean) and graded mutation helpers (FPST/Graded.lean conventions)."""
from collections import Counter
import itertools, random

def lvl(w, x): return w[x][1] if x < len(w) else 0
def has_prev(w, e): return any(w[p][1] == w[e][1] for p in range(e))
def prv(w, e):
    c = [p for p in range(e) if w[p][1] == w[e][1]]
    return c[-1] if c else e  # findGreatest default e
def sgnL(w, x): return 1 if w[x][0] else -1
def white(w, s, x): return (w[x][1] + 1 == s and w[x][0]) or (w[x][1] == s and not w[x][0])
def hor(w, s, u, v):
    if white(w, s, u) and not white(w, s, v): return 1
    if (not white(w, s, u)) and white(w, s, v): return -1
    return 0
def adjT(w, e, f):
    if w[f][1] == w[e][1] + 1 and max(prv(w, e), prv(w, f)) < min(e, f):
        return hor(w, w[f][1], max(prv(w, e), prv(w, f)), min(e, f))
    return 0
def fq(w, e, f):
    r = 0
    if w[f][1] == w[e][1] and prv(w, f) == e: r += sgnL(w, e)
    if w[e][1] == w[f][1] and prv(w, e) == f: r -= sgnL(w, f)
    return r + adjT(w, e, f) - adjT(w, f, e)
def faces(w): return [e for e in range(len(w)) if has_prev(w, e)]
def FQ(w):
    F = faces(w)
    return F, {(e, f): fq(w, e, f) for e in F for f in F}

def down_grading(w, F, B):
    """GArrows: deg[(i,j)] = Counter of degrees of arrows i->j; degree 1 iff lvl j < lvl i."""
    D = {}
    for i in F:
        for j in F:
            b = B[(i, j)]
            D[(i, j)] = Counter({(1 if w[j][1] < w[i][1] else 0): b}) if b > 0 else Counter()
    return D

def premut_L(F, D, k):
    E = {}
    for i in F:
        for j in F:
            if i == k:
                E[(i, j)] = Counter({1 - r: m for r, m in D[(j, k)].items()})
            elif j == k:
                E[(i, j)] = Counter({-r: m for r, m in D[(k, i)].items()})
            else:
                c = Counter(D[(i, j)])
                for r1, m1 in D[(i, k)].items():
                    for r2, m2 in D[(k, j)].items():
                        c[r1 + r2] += m1 * m2
                E[(i, j)] = c
    return E

def cancel(F, E):
    """Cancel 2-cycles in balanced pairs (deg r with 1-r). Return (D', ok)."""
    E = {key: Counter(v) for key, v in E.items()}
    ok = True
    for a, b in itertools.combinations(F, 2):
        X, Y = E[(a, b)], E[(b, a)]
        # match greedily degree r in X with 1-r in Y
        for r in list(X.keys()):
            m = min(X[r], Y[1 - r])
            if m > 0:
                X[r] -= m; Y[1 - r] -= m
        X += Counter(); Y += Counter()
        if sum(X.values()) > 0 and sum(Y.values()) > 0:
            ok = False
        E[(a, b)], E[(b, a)] = X, Y
    return E, ok

def gauge_equiv(F, D1, D2):
    """Are the (simply graded) GArrows D1, D2 on the same arrows gauge-equivalent? Returns (bool, h)."""
    # arrows must match as counts
    for key in D1:
        if sum(D1[key].values()) != sum(D2[key].values()):
            return False, 'count'
    # each multiset must be single-valued difference: require D2 = D1 shifted by h(j)-h(i)
    adj = {i: [] for i in F}
    for (i, j), c in D1.items():
        if sum(c.values()) == 0: continue
        if len(c) != 1 or len(D2[(i, j)]) != 1: return False, 'multi'
        (r1,), (r2,) = c.keys(), D2[(i, j)].keys()
        adj[i].append((j, r2 - r1)); adj[j].append((i, -(r2 - r1)))
    h = {}
    for s in F:
        if s in h: continue
        h[s] = 0; st = [s]
        while st:
            u = st.pop()
            for v, dlt in adj[u]:
                if v not in h:
                    h[v] = h[u] + dlt; st.append(v)
                elif h[v] != h[u] + dlt:
                    return False, 'cycle'
    return True, h
