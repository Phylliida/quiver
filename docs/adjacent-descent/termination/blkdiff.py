"""Check the rank-4 block DIFF from blk4.log: find first divergence between dps 30 and 60 greedy runs."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt, nstr
G = [[1, 3, -1, -3], [0, 1, 3, 2], [0, 0, 1, 4], [0, 0, 0, 1]]
coef = [(4, 6, 0), (-7, 3, 3), (3, 5, 5), (9, 4, 8)]
for dps in (30, 60, 120):
    mp.dps = dps; h = [a + b * sqrt(2) + c * sqrt(3) for a, b, c in coef]
    tr = []; r = tt.descent(G, h, max_steps=100, trace=tr)
    print(dps, r[0], r[2], [(m[1:], nstr(m[0], 25)) for m, _ in tr[:3]])
mp.dps = 60; h = [a + b * sqrt(2) + c * sqrt(3) for a, b, c in coef]
n = 4; ht = lambda v: sum(h[k] * v[k] for k in range(n))
V = [[int(i == j) for j in range(n)] for i in range(n)]; V = [[-x for x in v] if ht(v) < 0 else v for v in V]
Gm = [[tt.chi(G, V[a], V[b]) for b in range(n)] for a in range(n)]; R = tt.prec_matrix(Gm); hh = [ht(v) for v in V]
for m in tt.moves(Gm, hh, R, mpf(10) ** (-40)): print('  start move', m[1:], 'decrease', nstr(m[0], 40))
