"""Random rank-k states (Gram = random upper unitriangular), random functional with no rational zero
(psi_i = q_i0 + q_i1 sqrt2 + q_i2 sqrt3 + q_i3 sqrt5 with random small integers; generic), first-found
adjacent descent at two precisions. Reports long runs and precision dependence."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import ff
from mpmath import mp, mpf, sqrt
k = int(sys.argv[1]); W = int(sys.argv[2]); N = int(sys.argv[3]); seed = int(sys.argv[4]); cap = int(sys.argv[5])
random.seed(seed)
stats = {}
worst = []
for it in range(N):
    G = [[0]*k for _ in range(k)]
    for i in range(k):
        G[i][i] = 1
        for j in range(i+1, k): G[i][j] = random.randint(-W, W)
    if all(G[i][j] <= 0 for i in range(k) for j in range(i+1, k)): continue
    co = [[random.randint(-5, 5) for _ in range(4)] for _ in range(k)]
    res = []
    for dps in (40, 80):
        mp.dps = dps
        r = [mpf(1), sqrt(2), sqrt(3), sqrt(5)]
        psi = [sum(c * x for c, x in zip(co[i], r)) for i in range(k)]
        if any(abs(p) < mpf(10)**-10 for p in psi): res = None; break
        st, steps, C = ff.ff_run(G, None, dps, max_steps=cap, psi=psi)
        res.append((st, steps))
    if res is None: continue
    key = res[0][0]
    stats[key] = stats.get(key, 0) + 1
    if res[0] != res[1] or res[0][1] > 200:
        worst.append((res, G, co))
print('stats', stats)
for w in sorted(worst, key=lambda w: -w[0][0][1])[:15]: print(w)
