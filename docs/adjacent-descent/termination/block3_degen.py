"""Degenerate rank-3 blocks (det(G+G^T)=0) under greedy and first/last policies with precision doubling."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt
rng = random.Random(11); tally = {}
grams = []
for a, b, c in itertools.product(range(-6, 7), repeat=3):
    if 8 + 2 * a * b * c - 2 * (a * a + b * b + c * c) == 0: grams.append((a, b, c))
print('degenerate types', len(grams), grams[:20])
for (a, b, c) in grams:
    G = [[1, a, b], [0, 1, c], [0, 0, 1]]
    for t in range(12):
        coef = [(rng.randint(-20, 20), rng.randint(-9, 9), rng.randint(-9, 9)) for i in range(3)]
        for pol in ('greedy', 'first', 'last'):
            out = []
            for dps in (30, 60):
                mp.dps = dps
                h = [x + y * sqrt(2) + z * sqrt(3) for x, y, z in coef]
                if any(abs(v) < 0.01 for v in h): out = None; break
                r = tt.descent(G, h, max_steps=4000, policy=pol)
                out.append((r[0], r[2]))
            if out is None: continue
            key = (pol, 'same' if out[0] == out[1] else 'DIFF')
            tally[key] = tally.get(key, 0) + 1
            if out[0] != out[1]: print('DIFF', (a, b, c), coef, pol, out, flush=True)
print(tally)
