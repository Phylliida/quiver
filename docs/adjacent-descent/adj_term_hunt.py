"""Does the adjacent (braid) descent terminate where the full descent collapses? Part 1: rerun every
COLLAPSE case logged by collapse_search.py. Part 2: random orders of random quivers in ranks 4-6, all
signatures; flag timeouts and runs whose step count changes with precision."""
import sys, re, ast, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
import adj_experiment as AE
from mpmath import mp, mpf

def run(U, s, dps, cap):
    mp.dps = dps
    bv, err = S.beacon(U, mpf(s))
    if err: return 'err', 0
    res, G, steps = AE.adj_descent(U, bv, max_steps=cap)
    return res, steps

mode = sys.argv[1]
tally = {}
if mode == 'logs':
    for f in sys.argv[2:]:
        for line in open(f):
            if not line.startswith('COLLAPSE'): continue
            m = re.search(r'(\[\[.*?\]\]) (\([0-9, ]*\))', line)
            B = ast.literal_eval(m.group(1)); order = list(ast.literal_eval(m.group(2)))
            U = S.companion(B, order)
            r60 = run(U, '1.12', 60, 20000); r120 = run(U, '1.12', 120, 20000)
            key = (r60[0], 'same' if r60 == r120 else 'DIFF')
            tally[key] = tally.get(key, 0) + 1
            if r60 != r120 or r60[0] == 'timeout':
                print('SUSPECT', B, order, r60, r120, flush=True)
else:
    rank, count, seed = map(int, sys.argv[2:5]); rng = random.Random(seed)
    for t in range(count):
        B = [[0] * rank for _ in range(rank)]
        for i in range(rank):
            for j in range(i + 1, rank):
                x = rng.randint(-5, 5); B[i][j] = x; B[j][i] = -x
        order = list(range(rank)); rng.shuffle(order)
        U = S.companion(B, order)
        for s in ('1.12', '0.77'):
            r60 = run(U, s, 60, 20000)
            if r60[0] == 'err': continue
            r120 = run(U, s, 120, 20000)
            key = (r60[0], 'same' if r60 == r120 else 'DIFF')
            tally[key] = tally.get(key, 0) + 1
            if r60 != r120 or r60[0] == 'timeout':
                print('SUSPECT', B, order, s, r60, r120, flush=True)
            tally['maxsteps'] = max(tally.get('maxsteps', 0), r60[1])
print(tally, flush=True)
