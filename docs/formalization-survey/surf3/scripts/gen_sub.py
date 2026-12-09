"""Find, for X in a class, a full subquiver of Y mutation equivalent to X: (g, ks) with mu_ks X = Y[g, g]."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts')
from quivers import *
from exceptional import Q, ARROWS

def inv(p):
    q = [0] * len(p)
    for a, x in enumerate(p): q[x] = a
    return q

def mutseq(M, ks):
    for k in ks: M = mutate(M, k)
    return M

def find(xname, yname):
    X = Q[xname]; Y = Q[yname]; m = len(X); n = len(Y)
    # BFS over labelled matrices from X, keyed by canonical form
    C0, _ = canon(X)
    seen = {C0: (X, [])}
    frontier = [C0]
    targets = {}
    for S in itertools.combinations(range(n), m):
        YS = tuple(tuple(Y[S[a]][S[b]] for b in range(m)) for a in range(m))
        targets.setdefault(canon(YS)[0], (S, YS))
    while frontier:
        nxt = []
        for C in frontier:
            M, ks = seen[C]
            if C in targets:
                S, YS = targets[C]
                _, pM = canon(M); _, pY = canon(YS)
                pMi = inv(pM)
                tau = [pY[pMi[x]] for x in range(m)]
                g = [S[tau[i]] for i in range(m)]
                assert all(M[i][j] == Y[g[i]][g[j]] for i in range(m) for j in range(m))
                assert mutseq(X, ks) == M
                return g, ks
            for k in range(m):
                N = mutate(M, k)
                D, _ = canon(N)
                if D not in seen:
                    seen[D] = (N, ks + [k]); nxt.append(D)
        frontier = nxt
    return None

if __name__ == '__main__':
    for xy in sys.argv[1:]:
        x, y = xy.split(':')
        r = find(x, y)
        print(x, y, r)
