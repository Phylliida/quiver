"""Kernel-vector Markov family: compute SELECT's order (totally proper order + Perron rule + sign test)
and run the first-found adjacent descent there (algebraic s and rational s), checking precision dependence."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
import mutation_acyclic as M
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read().split('rank, count, seed, W')[0].split('import user_v2_sim as S')[1])
class SS: selected_order = staticmethod(selected_order)
from mpmath import mp, mpf
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('rng = random.Random')[0])
n, seed, trials = map(int, sys.argv[1:4]); rng = random.Random(seed); tally = {}
for t in range(trials):
    B = [[0]*n for _ in range(n)]
    B[0][1], B[1][2], B[2][0] = 2, 2, 2
    for i in range(3, n):
        x, y = rng.randint(-5, 5), rng.randint(-5, 5); B[i][0], B[i][1], B[i][2] = x, y, -x - y
        for j in range(3, i): B[i][j] = rng.randint(-5, 5)
    for i in range(n):
        for j in range(n):
            if B[i][j] != 0: B[j][i] = -B[i][j]
    try:
        order, why = SS.selected_order(B)
    except Exception as e:
        order, why = None, 'exc ' + type(e).__name__
    tally[why] = tally.get(why, 0) + 1
    if order is None: continue
    U = S.companion(B, list(order))
    for name, s in (('alg', mpf(2)**(mpf(1)/(2*(n+1)))), ('1.12', mpf('1.12')), ('0.77', mpf('0.77'))):
        mp.dps = 60; r1 = run(U, s, 6000); mp.dps = 120; r2 = run(U, s, 6000)
        key = (r1[0] if isinstance(r1, tuple) else r1, 'same' if r1 == r2 else 'DIFF')
        tally[key] = tally.get(key, 0) + 1
        if r1 != r2 or (isinstance(r1, tuple) and r1[0] == 'cap'):
            print('SUSPECT', B, order, name, r1, r2, flush=True)
print(tally, flush=True)
