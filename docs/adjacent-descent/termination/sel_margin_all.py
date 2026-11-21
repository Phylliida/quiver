"""Run sel_margin over all distinct kerB SELECT suspects (chunk k of K): at s = alg, dps 300, up to 1500 steps.
Reports moves used, and every candidate pair examined before the chosen move with its best ratio."""
import sys, ast, glob
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '.')
import user_v2_sim as S
from sel_margin import margins
from mpmath import mp
k, K = int(sys.argv[1]), int(sys.argv[2])
seen = {}
for f in sorted(glob.glob('ffh/sel_kerB_*.log')):
    for line in open(f):
        if not line.startswith('SUSPECT'): continue
        i = line.index('[['); j = line.index(']]', i) + 2; B = ast.literal_eval(line[i:j])
        a = line.index('order', j) + 6; b = line.index(']', a) + 1; order = ast.literal_eval(line[a:b])
        seen[(str(B), str(order))] = (B, order)
items = sorted(seen.values(), key=str)
for idx, (B, order) in enumerate(items):
    if idx % K != k: continue
    U = S.companion(B, order)
    try:
        st, worst, moves, mh = margins(U, 'alg', 300, 1500)
    except Exception as e:
        print('ERR', idx, type(e).__name__, flush=True); continue
    cand = {key: (mp.nstr(r, 5), c) for key, (r, c) in worst.items()}
    blk = sorted(set((a, b) for (a, b, kd) in moves))
    print('S%02d' % idx, 'n', len(B), 'steps', st, 'minh', mp.nstr(mh, 3), 'move pairs', blk, 'candidates-before', cand, '| B', B, 'order', order, flush=True)
