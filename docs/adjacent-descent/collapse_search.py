"""Search provably-NO quivers (containing a Markov-type cyclic triangle on vertices 0,1,2, hence not
mutation-acyclic since full subquivers of mutation-acyclic quivers are mutation-acyclic) for orders
where the user's descent collapses (some heights < 1e-25 at 60 digits = precision exhausted)."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf
mp.dps = 60
rank, count, seed = map(int, sys.argv[1:4]); rng = random.Random(seed)
tri = [(2, 2, 2), (3, 3, 3), (3, 3, 4), (2, 3, 3), (4, 4, 4), (2, 2, 3)]
for t in range(count):
    a, b, c = rng.choice(tri)
    if a * a + b * b + c * c - a * b * c > 4: continue
    B = [[0] * rank for _ in range(rank)]
    B[0][1], B[1][2], B[2][0] = a, b, c
    for i in range(rank):
        for j in range(rank):
            if i < j and not (i < 3 and j < 3): B[i][j] = rng.randint(-5, 5)
    B[0][2] = -c
    for i in range(rank):
        for j in range(i + 1, rank): B[j][i] = -B[i][j]
    for order in itertools.permutations(range(rank)):
        if rng.random() > 0.25: continue
        U = S.companion(B, list(order))
        r = S.user_run(U, s=mpf('1.12'), max_steps=3000)
        if 'error' in r and not r['error'].startswith('no termination'): continue
        hs = r.get('heights')
        if r.get('error') or (hs and min(hs) < 1e-25):
            print('COLLAPSE', (a, b, c), B, order, len(r.get('steps', [])), r.get('error', ''), [float('%.3g' % h) for h in hs] if hs else None, flush=True)
print('done', flush=True)
