"""E6: higher signature stress test. SLP with closed-form affine star blocks (code/slp_aff.py, all connected affine J), generic f' (random g),
random symmetric GCMs of rank 4..8 with entries in {0,1,2,3,...} (A~k, D~k, E~k subdiagrams occur), all signatures.
Hill-climbing over starts p and heights h (X = 40) maximising the per-dyadic-range macro count, then scaling
X = 40, 80, 160, 320.  usage: e4_affine.py OUT SEED N"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from slpr import inertia, random_gcm
from slp_aff import slp_aff
from affine import AffineBlock, affine_components

ENTRY_SETS = {'one': [0, 0, 1, 1, 1, 2, 3], 'one2': [0, 1, 1, 2, 4], 'mixed': [0, 0, 1, 2, 3, 5, 10], 'clusters': [0, 0, 0, 1, 2, 6, 12]}


def score(A, p, h, g, X, blocks):
    H = min(h) * 2 ** X
    try:
        res = slp_aff(A, p, h, H, g=g, cap=3000, blocks=blocks, trace=True)
    except RuntimeError:
        return (-1, -1, 'err', 0)
    ranges = {}
    for t in res['trace']:
        k = t[-1].bit_length() - 1
        ranges[k] = ranges.get(k, 0) + 1
    return res['macros'], (max(ranges.values()) if ranges else 0), res['kind'], res['blocks']


def task(seed):
    rng = random.Random(seed)
    while True:
        r = rng.choice([4, 4, 5, 5, 6])
        es = rng.choice(list(ENTRY_SETS))
        A = random_gcm(r, ENTRY_SETS[es], rng)
        if inertia(A)[1] >= 2:
            break
    comps = affine_components(A)
    blocks = [AffineBlock(A, J) for J in comps]
    inert = inertia(A)
    X = 60
    p = [rng.randint(-5, 5) for _ in range(r)]
    h = [rng.randint(1, 5) for _ in range(r)]
    g = [rng.randint(10 ** 6, 2 * 10 ** 6) for _ in range(r)]
    best = score(A, p, h, g, X, blocks)
    for it in range(300):
        p2 = list(p)
        h2 = list(h)
        k = rng.randrange(r)
        if rng.random() < 0.8:
            p2[k] += rng.choice([-3, -2, -1, 1, 2, 3]) * (1 if rng.random() < 0.7 else rng.randint(1, 100))
        else:
            h2[k] = max(1, h2[k] + rng.choice([-1, 1]) * rng.randint(1, 3))
        s = score(A, p2, h2, g, X, blocks)
        if (s[1], s[0]) >= (best[1], best[0]):
            p, h, best = p2, h2, s
    scal = [score(A, p, h, g, XX, blocks)[:2] for XX in (60, 160, 320, 640)]
    return dict(seed=seed, r=r, es=es, inert=inert, affJ=[len(J) for J in comps], A=A, p=p, h=h, g=g,
                best=best, scal=scal)


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    from multiprocessing import Pool
    with Pool(40) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=1):
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
