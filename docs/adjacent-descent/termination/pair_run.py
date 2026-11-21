"""Run the greedy adjacent descent at s* (pair mechanism) at several precisions."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt, nstr
U = eval(sys.argv[1]); i, j, sg = map(int, sys.argv[2:5])
for dps in (40, 80, 160):
    mp.dps = dps
    rho, lp, lm = tt.eigdata(U); u = U[i][j]
    tr = (-u + sg * sqrt(u * u - 4)) / 2
    s = sqrt(-(lm[i] + tr * lm[j]) / (lp[i] + tr * lp[j]))
    phi = tt.beacon((rho, lp, lm), s)
    for pol in ('greedy', 'first'):
        tr_ = []
        res, G, st = tt.descent(U, phi, max_steps=3000, policy=pol, trace=tr_)
        n = len(U); hts = [nstr(sum(phi[k] * v[k] for k in range(n)), 5) for v in G]
        print(dps, pol, res, st, 'last moves', [(m[1], m[2], m[3], m[4]) for m, h in tr_[-3:]], 'heights', hts, flush=True)
