"""Robust (any-step) counterexample search: U with a principal Markov block (entries +-2, product 8) at
positions 0..2 and heights at s satisfying the triple-Euclid condition: normalized Gram of the block all
+2, h1 > h0, h1 > h2, h0 + h2 > h1. Scan s = k/100 and report intervals."""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt, sympy
from mpmath import mp, mpf
mp.dps = 40
n, W, N, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
def cond(U, ed, s):
    phi = tt.beacon(ed, s); e = [1 if x > 0 else -1 for x in phi[:3]]
    if any(e[j] * e[k] * U[j][k] != 2 for j, k in ((0, 1), (0, 2), (1, 2))): return False
    h = [abs(x) for x in phi[:3]]
    return h[1] > h[0] and h[1] > h[2] and h[0] + h[2] > h[1]
cnt = 0
for t in range(N):
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-W, W)
    a, b = rng.choice([2, -2]), rng.choice([2, -2]); U[0][1], U[0][2], U[1][2] = a, b, 8 // (a * b)
    ed = tt.eigdata(U)
    if ed is None: continue
    ok = [k for k in range(5, 400, 2) if cond(U, ed, mpf(k) / 100)]
    if not ok: continue
    x = sympy.Symbol('x'); Um = sympy.Matrix(U); f = (-Um.inv() * Um.T).charpoly(x).as_expr()
    irr = len(sympy.factor_list(f)[1]) == 1
    cnt += 1
    print(U, 'rho', mp.nstr(ed[0], 8), 'sig', tt.signature(U), 'irr', irr, 's-range', (min(ok) / 100, max(ok) / 100, len(ok)), flush=True)
    if cnt >= 12: break
