# For each pattern graph (simple, weights 1 unless given), find a small positive integer v with A v <= -1
# componentwise (A = 2I - adjacency). Try v = -A^{-1} 1 scaled; else a small exhaustive/iterative search.
from fractions import Fraction as F
import itertools, sympy
def amat(n, edges):
    A = [[0]*n for _ in range(n)]
    for i in range(n): A[i][i] = 2
    for (i, j, *w) in edges:
        w = w[0] if w else 1
        A[i][j] -= w; A[j][i] -= w
    return A
def witness(A):
    n = len(A); M = sympy.Matrix(A)
    if M.det() != 0:
        u = -(M.inv() * sympy.ones(n, 1))
        if all(x > 0 for x in u):
            den = sympy.ilcm(*[sympy.fraction(x)[1] for x in u]); v = [int(x*den) for x in u]
            g = sympy.igcd(*v); return [x//g for x in v] if all(sum(A[i][j]*(v[j]//g) for j in range(n)) <= -1 for i in range(n)) else v
    # fallback: iterative: start all ones, raise coordinates violating
    v = [1]*n
    for _ in range(100000):
        bad = [i for i in range(n) if sum(A[i][j]*v[j] for j in range(n)) > -1]
        if not bad: return v
        for i in bad:
            # increasing neighbours' values lowers row i; increase v of the largest-degree neighbour
            nb = [j for j in range(n) if j != i and A[i][j] < 0]
            for j in nb: v[j] += 1
    return None
def path(start, length, nxt):  # helper
    return [(start + k, start + k + 1) for k in range(length)]
pats = {}
pats['pair3'] = amat(2, [(0, 1, 3)])
pats['A1t+pend'] = amat(3, [(0, 1, 2), (0, 2)])
for g in range(3, 9):
    pats[f'C{g}+pend'] = amat(g + 1, [(k, (k + 1) % g) for k in range(g)] + [(0, g)])
pats['K15'] = amat(6, [(0, k) for k in range(1, 6)])
pats['K14+leafpend'] = amat(6, [(0, k) for k in range(1, 5)] + [(1, 5)])
def T(a, b, c):
    n = 1 + a + b + c; E = []; idx = 1
    for arm in (a, b, c):
        prev = 0
        for k in range(arm): E.append((prev, idx)); prev = idx; idx += 1
    return amat(n, E)
for t in [(1, 2, 6), (1, 3, 4), (2, 2, 3)]: pats[f'T{t}'] = T(*t)
# Dtilde_{d+4}: path x=0..d, leaves at 0 and d, plus pendant w
def Dt(d, attach):
    # vertices: path 0..d, leaves d+1,d+2 at 0, d+3,d+4 at d, pendant d+5 attached to `attach`
    E = [(k, k + 1) for k in range(d)] + [(0, d + 1), (0, d + 2), (d, d + 3), (d, d + 4), (attach, d + 5)]
    return amat(d + 6, E)
for d in range(1, 10):
    pats[f'Dt{d}+leaf'] = Dt(d, d + 1)
    for t in range(1, d):
        if t <= d - t: pats[f'Dt{d}+int{t}'] = Dt(d, t)
res = {}
for name, A in pats.items():
    v = witness(A)
    n = len(A)
    ok = v is not None and all(x >= 1 for x in v) and all(sum(A[i][j]*v[j] for j in range(n)) <= -1 for i in range(n))
    res[name] = (n, v, ok)
    print(name, n, ok, max(v) if v else None, v)
