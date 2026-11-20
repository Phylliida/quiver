"""Adversarial search for non-termination of the adjacent descent: plant a rank-1 triple
(Gram entries a,b,c in {+-2}, abc = 8) as a principal block of U at random positions, fill the rest
randomly, and run adj_descent at 60 and 120 digits. Flag timeouts and precision-dependent runs."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
import adj_experiment as AE
from mpmath import mp, mpf

rank, count, seed = map(int, sys.argv[1:4]); rng = random.Random(seed); tally = {}
for t in range(count):
    U = [[1 if i == j else 0 for j in range(rank)] for i in range(rank)]
    for i in range(rank):
        for j in range(i + 1, rank): U[i][j] = rng.randint(-4, 4)
    p = sorted(rng.sample(range(rank), 3))
    a, b = rng.choice([2, -2]), rng.choice([2, -2]); c = 8 // (a * b)
    U[p[0]][p[1]], U[p[0]][p[2]], U[p[1]][p[2]] = a, b, c
    for s in ('1.12', '0.77', '1.61'):
        out = []
        for dps in (60, 120):
            mp.dps = dps
            bv, err = S.beacon(U, mpf(s))
            if err: out = None; break
            res, G, steps = AE.adj_descent(U, bv, max_steps=20000)
            out.append((res, steps))
        if out is None: tally['beacon err'] = tally.get('beacon err', 0) + 1; continue
        key = (out[0][0], 'same' if out[0] == out[1] else 'DIFF')
        tally[key] = tally.get(key, 0) + 1
        tally['maxsteps'] = max(tally.get('maxsteps', 0), out[0][1])
        if out[0] != out[1] or out[0][0] == 'timeout':
            print('SUSPECT', U, p, s, out, flush=True)
print(tally, flush=True)
