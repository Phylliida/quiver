"""E2: adversarial search. For random GCMs (rank 4..7, all signatures) hill-climb the start p (and heights h) to
maximise the number of SLP macro-steps (closed-form A~1 runs) at fixed X, and the max number of macro-steps whose
first value lies in one dyadic range.  usage: e2_search.py OUT SEED N"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from slpr import slp_fast, inertia, random_gcm

ENTRY_SETS = {'noaff': [0, 0, 3, 4, 5, 8], 'cusp2': [0, 0, 2, 3, 4], 'big': [0, 3, 10, 30], 'one': [0, 1, 3, 4]}


def score(A, p, h, X):
    H = min(h) * 2 ** X
    res = slp_fast(A, p, h, H, cap=5000, trace=True)
    ranges = {}
    for t in res['trace']:
        k = t[-1].bit_length() - 1
        ranges[k] = ranges.get(k, 0) + 1
    return res['macros'], (max(ranges.values()) if ranges else 0), res['kind']


def task(seed):
    rng = random.Random(seed)
    r = rng.choice([4, 5, 6, 7])
    es = rng.choice(list(ENTRY_SETS))
    A = random_gcm(r, ENTRY_SETS[es], rng)
    inert = inertia(A)
    X = 40
    p = [rng.randint(-5, 5) for _ in range(r)]
    h = [rng.randint(1, 5) for _ in range(r)]
    best = score(A, p, h, X)
    for it in range(400):
        p2 = list(p)
        h2 = list(h)
        k = rng.randrange(r)
        if rng.random() < 0.8:
            p2[k] += rng.choice([-3, -2, -1, 1, 2, 3]) * (1 if rng.random() < 0.7 else rng.randint(1, 100))
        else:
            h2[k] = max(1, h2[k] + rng.choice([-1, 1]) * rng.randint(1, 3))
        s = score(A, p2, h2, X)
        if (s[1], s[0]) >= (best[1], best[0]):
            p, h, best = p2, h2, s
    # scaling test: macros at X = 20, 40, 80, 160 for the best start
    scal = [score(A, p, h, XX)[:2] for XX in (20, 40, 80, 160)]
    return dict(seed=seed, r=r, es=es, inert=inert, A=A, p=p, h=h, best=best, scal=scal)


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    from multiprocessing import Pool
    with Pool(48) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=1):
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
