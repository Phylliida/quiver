"""B-level tubular planting at SELECT's order.  B_II = B_G for a period-2 class G (random), outside rows
restricted to I = random integer combinations of rows of B_II (so ker B_II = P is in ker B at every
order), outside-outside entries random in [-W, W]; random relabeling.  Keep connected inputs that pass
SELECT and are NO (vortex / subquiver / decide); run the user's first-found at SELECT's order, alg s
(+ 28/25), ladder 60/120(/240), and record detector / block-only status.
usage: select_plant.py n count seed W C   (C bounds the row-combination coefficients)"""
import sys, random, time, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import core
import mutation_acyclic as M
from iso_block import block_from
from mpmath import mp, mpf
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1])
n, count, seed, W, Cb = map(int, sys.argv[1:6])
rng = random.Random(seed)
classes = [eval(l.split('G ')[1].split(' per')[0]) for l in open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion/d4p2.txt')]
def gen():
    G = block_from(rng.choice(classes), 6)
    BI = [[G[j][i] - G[i][j] for j in range(6)] for i in range(6)]
    B = [[0] * n for _ in range(n)]
    for i in range(6):
        for j in range(6): B[i][j] = BI[i][j]
    for j in range(6, n):
        co = [rng.randint(-Cb, Cb) for _ in range(6)]
        row = [sum(co[t] * BI[t][i] for t in range(6)) for i in range(6)]
        for i in range(6): B[j][i] = row[i]; B[i][j] = -row[i]
    for i in range(6, n):
        for j in range(i + 1, n): x = rng.randint(-W, W); B[i][j] = x; B[j][i] = -x
    p = list(range(n)); rng.shuffle(p)
    Bp = [[B[p[i]][p[j]] for j in range(n)] for i in range(n)]
    block = set(p.index(i) for i in range(6))
    return Bp, block
def is_no(B):
    if M.vortex_filter(B) is not None: return 'NO(vortex)'
    if M.subquiver_filter(B) is not None: return 'NO(subquiver)'
    try: a = M.decide(B, verify=False).answer
    except Exception: return 'exc'
    return 'NO(hard)' if a == 'NO' else a
tally = {}; t0 = time.time()
def bump(k): tally[k] = tally.get(k, 0) + 1
for t in range(count):
    B, block = gen()
    if max(abs(x) for r in B for x in r) > 12 or not M.is_connected(B): bump('skip'); continue
    try: order, why = selected_order(B)
    except Exception as e: order, why = None, 'exc'
    if order is None: bump('select:' + why.split()[0]); continue
    verdict = is_no(B); bump(verdict)
    if not verdict.startswith('NO'): continue
    U = core.companion(B, list(order))
    pos_block = [i for i in range(n) if order[i] in block]
    for s in ('alg', '28/25'):
        out, v = core.ladder(U, s, Ds=(60, 120), cap=3000)
        if not out: bump('noeig'); break
        if v == 'halt': bump('halt'); continue
        out, v = core.ladder(U, s, Ds=(60, 120, 240), cap=3000)
        trip = any(i['triple'] for _, i in out)
        key = v + ('/tri' if trip else '/notri'); bump(key)
        print('FLAG', key, 's=' + s, 'B=', B, 'order=', list(order), 'blockpos=', pos_block, 'U=', U, core.summarize(out, v), flush=True)
    if t % 500 == 0: print('progress', t, tally, '%.0fs' % (time.time() - t0), flush=True)
print('SUMMARY', n, W, Cb, tally, '%.0fs' % (time.time() - t0), flush=True)
