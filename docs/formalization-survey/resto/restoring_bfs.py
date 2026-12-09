# RESTO numerics (sanity checks only, never used as proof steps).
# BFS over lifted states (B, u) reachable from a strict source (P, v); records the kernel transport of every
# restoring state (B == P), checks kernel determination (two paths to one lifted state act identically on a random
# frozen extension, frozen-frozen block included), and probes the corank-2 claims (no involutions; the det-1 part
# is abelian) and torsion in general.
import random, sys, itertools
import sympy as sp

def mut(B, k):
    n = len(B); C = [row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                C[i][j] = -B[i][j]
            else:
                a, b = B[i][k], B[k][j]
                C[i][j] = B[i][j] + max(a, 0) * max(b, 0) - max(-a, 0) * max(-b, 0)
    return C

def bud(B, u, k, n=None):
    n = len(u) if n is None else n
    return sum(max(B[k][j], 0) * u[j] for j in range(n))

def tmat(B, k, n):
    # linear transport at k on the first n coordinates: u'_k = sum_j [b_kj]_+ u_j - u_k
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    E[k] = [max(B[k][j], 0) for j in range(n)]
    E[k][k] = -1
    return E

def mm(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def key(B, u):
    return (tuple(map(tuple, B)), tuple(u))

def extend(P, m, rng):
    # random skew frozen extension of P by m frozen rows (frozen-frozen block included)
    n = len(P); N = n + m
    E = [[0] * N for _ in range(N)]
    for i in range(n):
        for j in range(n):
            E[i][j] = P[i][j]
    for a in range(n, N):
        for j in range(a):
            x = rng.randint(-5, 5)
            if j < n or True:
                E[a][j] = x; E[j][a] = -x
    for a in range(N):
        E[a][a] = 0
    return E

def bfs(P, v, depth, m=2, seed=0, limit=400000):
    n = len(P); rng = random.Random(seed)
    E0 = extend(P, m, rng)
    start = key(P, v)
    # state -> (transport matrix T (n x n), extended matrix after the BFS-tree path)
    seen = {start: ([[int(i == j) for j in range(n)] for i in range(n)], E0)}
    frontier = [(P, v)]
    restoring = []
    kd_ok = True
    for d in range(depth):
        nxt = []
        for B, u in frontier:
            T, Ex = seen[key(B, u)]
            for k in range(n):
                B2 = mut(B, k)
                u2 = u[:]; u2[k] = bud(B, u, k) - u[k]
                T2 = mm(tmat(B, k, n), T)
                Ex2 = mut(Ex, k)
                kk = key(B2, u2)
                if kk in seen:
                    T1, Ex1 = seen[kk]
                    if Ex1 != Ex2:
                        kd_ok = False
                    continue
                seen[kk] = (T2, Ex2)
                nxt.append((B2, u2))
                if B2 == P:
                    restoring.append((u2, T2))
        frontier = nxt
        if len(seen) > limit:
            break
    return restoring, kd_ok, len(seen)

def kernel_basis(P):
    M = sp.Matrix(P)
    ns = M.nullspace()
    out = []
    for w in ns:
        den = sp.ilcm(*[sp.fraction(x)[1] for x in w])
        out.append([int(x * den) for x in w])
    return out

def restrict(T, K):
    # matrix of T on span(K) in the basis K (rational)
    Km = sp.Matrix(K).T
    TK = sp.Matrix(T) * Km
    sol = (Km.T * Km).inv() * Km.T * TK
    assert Km * sol == TK
    return sol

def strict_v(P, bound=12):
    K = kernel_basis(P)
    n = len(P); best = None
    r = len(K)
    for coeffs in itertools.product(range(-bound, bound + 1), repeat=r):
        u = [sum(c * K[i][j] for i, c in enumerate(coeffs)) for j in range(n)]
        if all(x > 0 for x in u) and all(bud(P, u, k) > 2 * u[k] for k in range(n)):
            if best is None or sum(u) < sum(best):
                best = u
    return best
