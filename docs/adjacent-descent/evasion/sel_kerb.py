"""kerB family (Markov triangle on 3 random vertices, other rows with zero row-sum on it) at SELECT's
order, with the detector: confirm every non-halting run contains a rank-1 triple.
usage: sel_kerb.py n count seed W"""
import sys, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import core
import mutation_acyclic as M
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1])
n, count, seed, W = map(int, sys.argv[1:5]); rng = random.Random(seed)
tally = {}; t0 = time.time()
def bump(k): tally[k] = tally.get(k, 0) + 1
for t in range(count):
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n): x = rng.randint(-W, W); B[i][j] = x; B[j][i] = -x
    v = rng.sample(range(n), 3)
    for (i, j) in ((v[0], v[1]), (v[1], v[2]), (v[2], v[0])): B[i][j] = 2; B[j][i] = -2
    for l in range(n):
        if l in v: continue
        x, y = rng.randint(-W - 1, W + 1), rng.randint(-W - 1, W + 1)
        for (i, val) in ((v[0], x), (v[1], y), (v[2], -x - y)): B[l][i] = val; B[i][l] = -val
    if not M.is_connected(B): continue
    try: order, why = selected_order(B)
    except Exception: continue
    if order is None: bump('select-fail'); continue
    U = core.companion(B, list(order))
    for s in ('alg', '28/25'):
        out, vv = core.ladder(U, s, Ds=(60, 120), cap=3000)
        if not out: bump('noeig'); continue
        if vv == 'halt': bump('halt'); continue
        out, vv = core.ladder(U, s, Ds=(60, 120, 240), cap=3000)
        trip = [i['triple'][0] if i['triple'] else None for _, i in out]
        key = vv + ('/tri' if all(x is not None for x in trip) else '/NOTRI'); bump(key)
        print('FLAG', key, 's=' + s, 'U=', U, core.summarize(out, vv), flush=True)
print('SUMMARY', n, W, tally, '%.0fs' % (time.time() - t0), flush=True)
