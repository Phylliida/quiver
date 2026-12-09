"""Local necessary condition C(B, x) for block-decomposability (fibre-system view), brute force."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts')
from quivers import *
from exceptional import Q

def subsets_le2(S):
    S = list(S)
    yield ()
    for a in S: yield (a,)
    for a, b in itertools.combinations(S, 2): yield (a, b)

def contrib(tri, u, n):
    """row of u from triangle tri = (F0,F1,F2)"""
    r = [0] * n
    for i in range(3):
        if u in tri[i]:
            for w in tri[(i + 1) % 3]: r[w] += 1
            for w in tri[(i - 1) % 3]: r[w] -= 1
    return r

def triangles_with(x, n):
    """triangles with x in fibre 0 (rotation normalised)"""
    others = [v for v in range(n) if v != x]
    for F0rest in [()] + [(u,) for u in others]:
        F0 = (x,) + F0rest
        rem = [v for v in others if v not in F0rest]
        for F1 in subsets_le2(rem):
            rem2 = [v for v in rem if v not in F1]
            for F2 in subsets_le2(rem2):
                if len(F1) + len(F2) == 0: continue
                yield (F0, F1, F2)

def C(B, x):
    n = len(B)
    row = list(B[x])
    def dead_ok(tri, other):
        for i in range(3):
            if len(tri[i]) == 2:
                for u in tri[i]:
                    if other is not None and any(u in f for f in other): return False
                    if contrib(tri, u, n) != list(B[u]): return False
        return True
    tris = list(triangles_with(x, n))
    if all(v == 0 for v in row): return True
    for t1 in tris:
        c1 = contrib(t1, x, n)
        if c1 == row and dead_ok(t1, None): return ('one', t1)
    singles = [t for t in tris if len(t[0]) == 1]
    for a in range(len(singles)):
        t1 = singles[a]; c1 = contrib(t1, x, n)
        for b in range(a, len(singles)):
            t2 = singles[b]; c2 = contrib(t2, x, n)
            if [p + q for p, q in zip(c1, c2)] != row: continue
            # shared vertices must be in singleton fibres of both
            ok = True
            for v in range(n):
                if v == x: continue
                f1 = [f for f in t1 if v in f]; f2 = [f for f in t2 if v in f]
                if f1 and f2 and (len(f1[0]) != 1 or len(f2[0]) != 1): ok = False
            if ok and dead_ok(t1, t2) and dead_ok(t2, t1): return ('two', t1, t2)
    return False

if __name__ == '__main__':
    for name in sys.argv[1:]:
        L = mutclass(Q[name], limit=10000, bound=2)
        res = []
        for idx, M in enumerate(L):
            bad = [x for x in range(len(M)) if C(M, x) is False]
            if bad: res.append((idx, bad))
        print(name, len(L), 'members refuted locally:', len(res), res[:10])
