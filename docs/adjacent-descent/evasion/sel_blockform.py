"""For B-level tubular plantings that pass SELECT (NO or YES), classify the induced form on the block
vertices in SELECT's order: signature of A restricted, c^2 = I?, and whether it is one of the 40 classes."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import core, sympy
import mutation_acyclic as M
from iso_block import block_from
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1])
n, count, seed, W, Cb = map(int, sys.argv[1:6]); rng = random.Random(seed)
classes = [eval(l.split('G ')[1].split(' per')[0]) for l in open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion/d4p2.txt')]
tally = {}
for t in range(count):
    G = block_from(rng.choice(classes), 6)
    BI = [[G[j][i] - G[i][j] for j in range(6)] for i in range(6)]
    B = [[0] * n for _ in range(n)]
    for i in range(6):
        for j in range(6): B[i][j] = BI[i][j]
    for j in range(6, n):
        co = [rng.randint(-Cb, Cb) for _ in range(6)]
        row = [sum(co[s] * BI[s][i] for s in range(6)) for i in range(6)]
        for i in range(6): B[j][i] = row[i]; B[i][j] = -row[i]
    for i in range(6, n):
        for j in range(i + 1, n): x = rng.randint(-W, W); B[i][j] = x; B[j][i] = -x
    if not M.is_connected(B): continue
    try: order, why = selected_order(B)
    except Exception: continue
    if order is None: continue
    U = core.companion(B, list(order))
    pos = sorted(i for i in range(n) if order[i] < 6)
    Gb = [[U[a][b] for b in pos] for a in pos]
    A = [[Gb[a][b] + Gb[b][a] for b in range(6)] for a in range(6)]
    sig = core.sig_int(A)
    Gm = sympy.Matrix(Gb); c = -Gm.inv() * Gm.T
    inv = c * c == sympy.eye(6)
    key = 'sig%s%s contiguous=%s' % (sig, '/INVOL' if inv else '', pos == list(range(pos[0], pos[0] + 6)))
    tally[key] = tally.get(key, 0) + 1
print(tally)
