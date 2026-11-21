"""How common is mechanism D?  Random U with a front Markov block U01 = U02 = U12 = 2 such that
beta = e0 - e1 + e2 lies in ker lambda_+ ∩ ker lambda_- (so K = 0 at every s).  For each hit: is beta a real
root (mod-2 test)? does the first-found run at the algebraic s look infinite (steps grow 60 -> 120)?
usage: dtype_search.py n count seed w"""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt, ff
from mpmath import mp, mpf
from certify_firstfound import mod2_orbit
n, count, seed, w = map(int, sys.argv[1:5]); rng = random.Random(seed)
hits = 0; tested = 0; inf = 0
for t in range(count):
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-w, w)
    U[0][1] = U[0][2] = U[1][2] = 2
    mp.dps = 50; ed = tt.eigdata(U)
    if ed is None: continue
    tested += 1
    rho, lp, lm = ed
    if abs(lp[0] - lp[1] + lp[2]) > mpf(10) ** -30 or abs(lm[0] - lm[1] + lm[2]) > mpf(10) ** -30: continue
    hits += 1
    A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    isroot = tuple([1, 1, 1] + [0] * (n - 3)) in mod2_orbit(A)
    r1 = ff.ff_run(U, None, 60, 3000)[:2]; r2 = ff.ff_run(U, None, 120, 3000)[:2]
    grows = r2[1] > 1.4 * r1[1] and r1[1] > 20
    inf += grows and not isroot
    print('HIT', U, 'rho', mp.nstr(rho, 6), 'sig', tt.signature(U), 'beta-root-class' if isroot else 'beta-nonroot', 'ff alg', r1, r2, 'INFINITE?' if grows else '', flush=True)
print('n', n, 'tested', tested, 'hits', hits, 'precision-limited (beta non-root)', inf, flush=True)
