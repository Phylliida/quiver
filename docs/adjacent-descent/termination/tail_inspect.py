"""Inspect a greedy run at s*: at each step print the admissible moves and Gram matrix."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt, nstr
U = eval(sys.argv[1]); i, j, sg = map(int, sys.argv[2:5]); mp.dps = int(sys.argv[5]); N = int(sys.argv[6])
rho, lp, lm = tt.eigdata(U); u = U[i][j]
tr = (-u + sg * sqrt(u * u - 4)) / 2
s = sqrt(-(lm[i] + tr * lm[j]) / (lp[i] + tr * lp[j]))
print('rho', nstr(rho, 20), 's*', nstr(s, 20), 'sig', tt.signature(U))
print('lp', [nstr(x, 12) for x in lp]); print('lm', [nstr(x, 12) for x in lm])
phi = tt.beacon((rho, lp, lm), s); n = len(U)
ht = lambda v: sum(phi[k] * v[k] for k in range(n))
G = [[int(a == b) for b in range(n)] for a in range(n)]
G = [[-x for x in v] if ht(v) < 0 else v for v in G]
tol = mpf(10) ** (-(mp.dps * 2) // 3)
for step in range(N):
    Gm = [[tt.chi(U, G[a], G[b]) for b in range(n)] for a in range(n)]
    R = tt.prec_matrix(Gm); h = [ht(v) for v in G]
    mv = tt.moves(Gm, h, R, tol)
    print(step, 'Gram', [Gm[a][a + 1:] for a in range(n)], 'h', [nstr(x, 6) for x in h])
    print('    moves', [(nstr(m[0], 4), m[1], m[2], m[3], m[4]) for m in mv])
    print('    vecs', G)
    if not mv: break
    m = max(mv, key=lambda t: t[0]); G = tt.apply_move(G, Gm, R, m, ht)
