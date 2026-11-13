"""E1: SLP (closed-form A~1 runs) on random symmetric GCMs of rank 4..8, all signatures; random starts.
Records macro-steps vs X and the max number of macro-steps whose first value lies in one dyadic range.
usage: e1_random.py OUT SEED N"""
import sys, json, random
from itertools import combinations
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from slpr import slp_fast, inertia, random_gcm

ENTRY_SETS = {'noaff': [0, 0, 3, 4, 5, 8], 'cusp2': [0, 0, 2, 3, 4], 'big': [0, 3, 10, 30]}


def has_commuting_A1t(A):
    r = len(A)
    pairs = [(i, j) for i in range(r) for j in range(i + 1, r) if A[i][j] == -2]
    for (a, b), (c, d) in combinations(pairs, 2):
        if len({a, b, c, d}) == 4 and all(A[u][v] == 0 for u in (a, b) for v in (c, d)):
            return True
    return False


def task(seed):
    rng = random.Random(seed)
    r = rng.choice([4, 5, 6, 7, 8])
    es = rng.choice(list(ENTRY_SETS))
    A = random_gcm(r, ENTRY_SETS[es], rng)
    inert = inertia(A)
    M = rng.choice([3, 30, 3000])
    p = [rng.randint(-M, M) for _ in range(r)]
    h = [rng.randint(1, 30) for _ in range(r)]
    X = rng.choice([20, 40, 80, 160])
    H = min(h) * 2 ** X
    res = slp_fast(A, p, h, H, cap=20000, trace=True)
    ranges = {}
    for t in res['trace']:
        v = t[-1]
        k = v.bit_length() - 1
        ranges[k] = ranges.get(k, 0) + 1
    return dict(seed=seed, r=r, es=es, inert=inert, comm=has_commuting_A1t(A), X=X, kind=res['kind'],
                macros=res['macros'], firings=res['firings'], runs=res['runs'],
                maxrange=max(ranges.values()) if ranges else 0, A=A, p=p, h=h)


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    from multiprocessing import Pool
    with Pool(48) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=4):
            fo.write(json.dumps(rec) + '\n')
