"""Adjacent first-found descent (user's adj.sage rule) at SELECT's order for random quivers; flags
precision-dependent stops or caps (possible non-termination)."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import mutation_acyclic as M
import user_v2_sim as S
from mpmath import mp, mpf
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('rng = random.Random')[0])
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read().split('rank, count, seed, W')[0].split('import user_v2_sim as S')[1])
n, seed, trials, W = map(int, sys.argv[1:5]); rng = random.Random(seed); tally = {}
for t in range(trials):
    B = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            x = rng.randint(-W, W); B[i][j] = x; B[j][i] = -x
    if not M.is_connected(B): continue
    try: order, why = selected_order(B)
    except Exception as e: order, why = None, 'exc'
    tally[why] = tally.get(why, 0) + 1
    if order is None: continue
    U = S.companion(B, list(order))
    for name, s in (('alg', mpf(2)**(mpf(1)/(2*(n+1)))), ('1.12', mpf('1.12'))):
        mp.dps = 60; r1 = run(U, s, 6000); mp.dps = 120; r2 = run(U, s, 6000)
        key = (r1[0] if isinstance(r1, tuple) else 'err', 'same' if r1 == r2 else 'DIFF')
        tally[key] = tally.get(key, 0) + 1
        if isinstance(r1, tuple): tally['maxsteps'] = max(tally.get('maxsteps', 0), r1[1])
        if r1 != r2 or (isinstance(r1, tuple) and r1[0] == 'cap'):
            print('SUSPECT', B, order, name, r1, r2, flush=True)
print(tally, flush=True)
