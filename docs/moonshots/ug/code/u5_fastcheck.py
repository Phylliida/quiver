"""u5: exact check of slp_fast against the naive SLP (same end state p, q, H, same kind, same number of firings,
macro count = naive macro_count) on random rank-3 Lorentzian games with A~1 pairs; then large-budget runs
(X up to 400) with slp_fast only. usage: u5_fastcheck.py OUT SEED N"""
import sys, json, random
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ug/code')
from slp import slp, macro_count
from slp_fast import slp_fast

def gcm3(a, b, c): return [[2, -a, -b], [-a, 2, -c], [-b, -c, 2]]

def task(seed):
    rng = random.Random(seed)
    while True:
        e = [rng.choice([0, 1, 2, 2, 3, 4]) for _ in range(3)]
        a, b, c = e
        if a * a + b * b + c * c + a * b * c > 4 and (a > 0) + (b > 0) + (c > 0) >= 2 and 2 in e: break
    A = gcm3(a, b, c); M = rng.choice([3, 30, 300, 3000])
    p = [rng.randint(-M, M) for _ in range(3)]
    h = [Fr(rng.randint(1, 30), rng.randint(1, 30)) for _ in range(3)]
    hmin = min(h)
    X = rng.choice([4, 8, 12, 16]); H = hmin * 2 ** X * Fr(rng.randint(50, 100), 100)
    naive = slp(A, p, h, H, cap=300000)
    fast = slp_fast(A, p, h, H)
    same = (naive['kind'] == fast['kind'] and naive['p'] == fast['p'] and naive['H'] == fast['H']
            and len(naive['seq']) == fast['firings'])
    rec = dict(seed=seed, ent=e, X=X, kind=naive['kind'], same=same, firings=len(naive['seq']),
               macro_naive=macro_count(naive['seq'], A), macro_fast=fast['macros'])
    # big budget, fast only
    Xb = rng.choice([50, 100, 200, 400]); Hb = hmin * 2 ** Xb
    fb = slp_fast(A, p, h, Hb)
    rec.update(Xbig=Xb, kind_big=fb['kind'], macro_big=fb['macros'], firings_big_log2=len(bin(fb['firings'])) - 2)
    return rec

if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    from multiprocessing import Pool
    with Pool(48) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=8):
            fo.write(json.dumps(rec) + '\n')
