"""Search for a GREEDY infinite run via the pair mechanism: random U, start pairs with s*, run greedy
descent at s* at dps 40 and 80; report runs whose step counts grow with precision."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt, nstr
rank, count, seed, wmax = map(int, sys.argv[1:5]); rng = random.Random(seed)
tally = {}
def sstar(U, ed, i, j, sg):
    rho, lp, lm = ed; u = U[i][j]
    tr = (-u + sg * sqrt(u * u - 4)) / 2
    s2 = -(lm[i] + tr * lm[j]) / (lp[i] + tr * lp[j])
    return sqrt(s2) if s2 > 0 else None
for t in range(count):
    U = [[1 if i == j else 0 for j in range(rank)] for i in range(rank)]
    for i in range(rank):
        for j in range(i + 1, rank): U[i][j] = rng.randint(-wmax, wmax)
    mp.dps = 40
    ed = tt.eigdata(U)
    if ed is None: continue
    R = tt.prec_matrix(U)
    cands = [(i, j, sg) for i in range(rank) for j in range(i + 1, rank) for sg in (1, -1)
             if abs(U[i][j]) >= 3 and not any(R[i][r] and R[r][j] for r in range(i + 1, j))]
    for (i, j, sg) in cands:
        out = []
        for dps in (40, 80):
            mp.dps = dps; ed = tt.eigdata(U)
            if ed is None: out = None; break
            s = sstar(U, ed, i, j, sg)
            if s is None: out = None; break
            res, G, st = tt.descent(U, tt.beacon(ed, s), max_steps=2000)
            out.append((res, st))
        if out is None: continue
        key = (out[0][0], 'same' if out[0] == out[1] else 'DIFF')
        tally[key] = tally.get(key, 0) + 1
        if out[0] != out[1]: print('GREEDY-DIFF', U, (i, j, sg), out, flush=True)
print(tally, flush=True)
