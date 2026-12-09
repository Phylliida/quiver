"""Quiver utilities for SURF3 certificates (mutation, canonical forms, class enumeration)."""
import itertools, sys

def mutate(M, k):
    n = len(M)
    R = [list(r) for r in M]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                R[i][j] = -M[i][j]
            else:
                a, b = M[i][k], M[k][j]
                R[i][j] = M[i][j] + max(a, 0) * max(b, 0) - max(-a, 0) * max(-b, 0)
    return tuple(tuple(r) for r in R)

def relabel(M, p):
    """relabel p M: position (a,b) is M[p[a]][p[b]]"""
    n = len(M)
    return tuple(tuple(M[p[a]][p[b]] for b in range(n)) for a in range(n))

def refine(M):
    n = len(M)
    col = [0] * n
    while True:
        sig = [(col[i], tuple(sorted((col[j], M[i][j]) for j in range(n) if j != i))) for i in range(n)]
        keys = sorted(set(sig))
        new = [keys.index(s) for s in sig]
        if len(set(new)) == len(set(col)) and all((new[i] == new[j]) == (col[i] == col[j]) for i in range(n) for j in range(n)):
            return new
        col = new

def canon(M):
    """returns (C, p) with C = relabel(M, p) canonical"""
    n = len(M)
    col = refine(M)
    cells = {}
    for i in range(n):
        cells.setdefault(col[i], []).append(i)
    order = [cells[c] for c in sorted(cells)]
    best = None
    bestp = None
    for choice in itertools.product(*[itertools.permutations(c) for c in order]):
        p = [x for cell in choice for x in cell]
        C = relabel(M, p)
        if best is None or C < best:
            best, bestp = C, p
    return best, tuple(bestp)

def mutclass(M, limit=200000, bound=None):
    """BFS over canonical forms. Returns list of canonical matrices, or None if an entry exceeds bound."""
    C0, _ = canon(M)
    seen = {C0: 0}
    L = [C0]
    i = 0
    while i < len(L):
        C = L[i]; i += 1
        for k in range(len(C)):
            N = mutate(C, k)
            if bound is not None and max(abs(x) for r in N for x in r) > bound:
                return None
            D, _ = canon(N)
            if D not in seen:
                seen[D] = len(L); L.append(D)
                if len(L) > limit:
                    return None
    return L

def from_arrows(n, arrows):
    M = [[0] * n for _ in range(n)]
    for (i, j, w) in arrows:
        M[i][j] += w; M[j][i] -= w
    return tuple(tuple(r) for r in M)
