"""Rank-3 (or rank-k) block descents with an arbitrary functional: random unitriangular G (entries in
[-w,w]) and algebraic heights h_i = a_i + b_i sqrt2 + c_i sqrt3 > 0. Flag precision-dependent runs."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt
k, count, seed, w = map(int, sys.argv[1:5]); rng = random.Random(seed); tally = {}
for t in range(count):
    G = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    for i in range(k):
        for j in range(i + 1, k): G[i][j] = rng.randint(-w, w)
    coef = []
    for i in range(k):
        while True:
            a, b, c = rng.randint(-9, 9), rng.randint(-9, 9), rng.randint(-9, 9)
            if a + b * 1.41421356 + c * 1.7320508 > 0.05: break
        coef.append((a, b, c))
    for pol in ('greedy', 'first', 'last', 'random'):
        out = []
        for dps in (30, 60):
            mp.dps = dps
            h = [a + b * sqrt(2) + c * sqrt(3) for a, b, c in coef]
            res, Gf, st = tt.descent(G, h, max_steps=3000, policy=pol, rng=random.Random(t))
            out.append((res, st))
        key = (pol, out[0][0], 'same' if out[0] == out[1] else 'DIFF')
        tally[key] = tally.get(key, 0) + 1
        if out[0] != out[1]: print('DIFF', G, coef, pol, out, flush=True)
for kk in sorted(tally): print(kk, tally[kk])
