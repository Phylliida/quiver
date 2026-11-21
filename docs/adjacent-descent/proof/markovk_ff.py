"""Rank-k state with rank-1 symmetric form: G_ij = 2 l_i l_j (i<j), l_i = +-1; random generic psi
(combination of 1, sqrt2, sqrt3, sqrt5, sqrt7); first-found at two precisions; report long runs."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import ff
from mpmath import mp, mpf, sqrt
k = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3]); cap = int(sys.argv[4])
random.seed(seed)
stats = {}; worst = []
for it in range(N):
    l = [random.choice((1, -1)) for _ in range(k)]
    G = [[(1 if i == j else (2 * l[i] * l[j] if j > i else 0)) for j in range(k)] for i in range(k)]
    co = [[random.randint(-6, 6) for _ in range(5)] for _ in range(k)]
    res = []
    for dps in (40, 80):
        mp.dps = dps
        r = [mpf(1), sqrt(2), sqrt(3), sqrt(5), sqrt(7)]
        psi = [sum(c * x for c, x in zip(co[i], r)) for i in range(k)]
        if any(abs(p) < mpf(10)**-10 for p in psi): res = None; break
        st, steps, C = ff.ff_run(G, None, dps, max_steps=cap, psi=psi)
        res.append((st, steps))
    if res is None: continue
    stats[res[0][0]] = stats.get(res[0][0], 0) + 1
    if res[0] != res[1] or res[0][1] > 100: worst.append((res, l, co))
print('stats', stats)
for w in sorted(worst, key=lambda w: -w[0][0][1])[:20]: print(w)
