"""Run the user's descent at the order SELECT picks (Perron rule class O+), for random quivers where
Lambda(B) is nonempty and the Perron rule passes; report collapses (heights < 1e-25 at 60 digits,
i.e. precision exhausted) and the exact decider's verdict."""
import sys, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import mutation_acyclic as M
import user_v2_sim as S
from mpmath import mp, mpf
mp.dps = 60

def selected_order(B):
    n = len(B); lam0 = M.winding_order(B)
    if lam0 is None: return None, 'Lambda empty'
    O0 = M.orientation(B, lam0)
    od0 = M.ExactOrder(B, M.linear_extension(n, O0), dominance=False)
    if od0.type != 'wild': return None, 'type ' + od0.type
    s = [od0.R.sign(p) for p in M.perron_vectors(od0)[0]]
    if 0 in s: return None, 'perron zero'
    O = frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O0)
    if M.flip_potential(B, O0, O) is None: return None, 'not in flip class'
    od = M.ExactOrder(B, M.linear_extension(n, O), dominance=False)
    if not M.sign_test(od, od.lp): return None, 'sign test fails'
    return od.order, 'ok'

rank, count, seed, W = map(int, sys.argv[1:5]); rng = random.Random(seed)
tally = {}
for t in range(count):
    B = [[0] * rank for _ in range(rank)]
    for i in range(rank):
        for j in range(i + 1, rank):
            x = rng.randint(-W, W); B[i][j] = x; B[j][i] = -x
    if not M.is_connected(B): continue
    try:
        order, why = selected_order(B)
    except Exception as e:
        order, why = None, 'exc ' + type(e).__name__
    tally[why] = tally.get(why, 0) + 1
    if order is None: continue
    U = S.companion(B, list(order))
    for s in ('1.12', '0.77'):
        r = S.user_run(U, s=mpf(s), max_steps=4000)
        hs = r.get('heights'); err = r.get('error', '')
        bad = err.startswith('no termination') or (hs and min(hs) < 1e-25)
        key = 'collapse' if bad else ('halt' if not err else 'err')
        tally[key] = tally.get(key, 0) + 1
        if bad:
            print('COLLAPSE', B, order, s, len(r.get('steps', [])), err, flush=True)
print(tally, flush=True)
