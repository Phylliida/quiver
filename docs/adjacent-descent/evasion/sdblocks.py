"""Enumerate upper unitriangular integer G (k x k, entries in [-2,2]) with A = G + G^T positive
semidefinite of corank >= 2 and rank r >= 2 (so not rank-one), up to the obvious sign symmetry
(conjugation by diagonal signs).  Report whether c_G = -G^{-1}G^T is an involution, and the image
(1-c_G)Z^k.  Usage: sdblocks.py k"""
import sys, itertools
from fractions import Fraction
import sympy
k = int(sys.argv[1])
idx = [(i, j) for i in range(k) for j in range(i + 1, k)]
seen = set(); res = []
def canon(vals):
    # sign classes: conjugate by diag(e), e_0 = 1
    best = None
    for es in itertools.product((1, -1), repeat=k - 1):
        e = (1,) + es
        t = tuple(vals[t_] * e[i] * e[j] for t_, (i, j) in enumerate(idx))
        if best is None or t < best: best = t
    return best
cnt = 0
for vals in itertools.product(range(-2, 3), repeat=len(idx)):
    cv = canon(vals)
    if cv in seen: continue
    seen.add(cv)
    G = sympy.eye(k)
    for t_, (i, j) in enumerate(idx): G[i, j] = vals[t_]
    A = G + G.T
    # PSD test via principal minors is costly; use eigenvalues of integer symmetric matrix numerically
    import mpmath
    ev = mpmath.eigsy(mpmath.matrix([[int(A[i, j]) for j in range(k)] for i in range(k)]), eigvals_only=True)
    if min(ev) < -1e-9: continue
    r = sum(1 for e in ev if e > 1e-9)
    if r < 2 or k - r < 2: continue
    cnt += 1
    c = -G.inv() * G.T
    inv = (c * c == sympy.eye(k))
    res.append((vals, r, inv))
    if inv: print('INVOL', vals, 'r=%d' % r, flush=True)
print('k=%d: %d semidefinite corank>=2 rank>=2 classes; involutions: %d' % (k, cnt, sum(1 for x in res if x[2])))
