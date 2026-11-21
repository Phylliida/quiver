import sys, itertools, sympy, mpmath
k = int(sys.argv[1]); W = int(sys.argv[2]) if len(sys.argv) > 2 else 2
idx = [(i, j) for i in range(k) for j in range(i + 1, k)]
seen = set(); out = []
def canon(vals):
    best = None
    for es in itertools.product((1, -1), repeat=k - 1):
        e = (1,) + es
        t = tuple(vals[t_] * e[i] * e[j] for t_, (i, j) in enumerate(idx))
        if best is None or t < best: best = t
    return best
for vals in itertools.product(range(-W, W + 1), repeat=len(idx)):
    cv = canon(vals)
    if cv in seen: continue
    seen.add(cv)
    A = [[2 if i == j else 0 for j in range(k)] for i in range(k)]
    for t_, (i, j) in enumerate(idx): A[i][j] = A[j][i] = vals[t_]
    ev = mpmath.eigsy(mpmath.matrix(A), eigvals_only=True)
    if min(ev) < -1e-9: continue
    r = sum(1 for e in ev if e > 1e-9)
    if r < 2 or k - r < 2: continue
    # rank-1 triple present in the initial basis?
    tri = any(abs(A[a][b]) == 2 and abs(A[a][c]) == 2 and abs(A[b][c]) == 2 and A[a][b]*A[a][c]*A[b][c] == 8 for a, b, c in itertools.combinations(range(k), 3))
    # connected?
    G = sympy.eye(k)
    for t_, (i, j) in enumerate(idx): G[i, j] = vals[t_]
    Am = G + G.T; c = -G.inv() * G.T
    P = (sympy.eye(k) - c).columnspace()
    R = Am.nullspace()
    # det of A restricted to the quotient: discriminant of M/R via Smith-like: product of nonzero ev
    import math
    disc = 1
    for e in ev:
        if e > 1e-9: disc *= e
    out.append((vals, r, tri, round(float(disc), 3)))
    print(vals, 'r=%d' % r, 'tri' if tri else 'notri', 'disc(M/R)~%.3f' % disc, flush=True)
print(len(out))
