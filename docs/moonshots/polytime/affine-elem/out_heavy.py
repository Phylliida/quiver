"""extra batch: up to 5 outside nodes with entries up to -10, heights spread 1..1000 (ratio tests).
usage: out_heavy.py OUT SEED0 N NPROC"""
import sys, json, random, time
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/affine-elem')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
from affine_elem import AffineComponent
import gen
from test_elem import check_instance, tpos, KINDS, make_start


def task(seed):
    rng = random.Random(seed)
    kind = rng.choice(KINDS)
    size, edges = gen.affine_edges(*kind)
    nout = rng.randint(3, 5)
    r = size + nout
    nodes = list(range(r))
    rng.shuffle(nodes)
    Cn = nodes[:size]
    A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
    for (a, b, w) in edges:
        A[Cn[a]][Cn[b]] = A[Cn[b]][Cn[a]] = -w
    ins = set(Cn)
    for i in range(r):
        for j in range(i + 1, r):
            if i in ins and j in ins:
                continue
            A[i][j] = A[j][i] = -rng.choice([0, 0, 1, 4, 10])
    C = sorted(Cn)
    ac = AffineComponent(A, C)
    rec = dict(seed=seed, typ='%s%d' % kind, nout=nout, mode='heavy')
    try:
        for _ in range(20):
            p, h, H, level, hmode, X = make_start(rng, A, C, ac.delta)
            h = [rng.choice([1, 7, 100, 1000]) for _ in range(r)]
            H = min(h) * 2 ** X * rng.choice([1, 10, 1000])
            if tpos(p, h, H) is None:
                break
        rec.update(level=level, X=X)
        check_instance(ac, A, C, p, h, H, rng, 'heavy', rec)
        rec.pop('ops', None); rec.pop('bits', None)
    except Exception as ex:
        import traceback
        rec['err'] = type(ex).__name__ + ' ' + str(ex)[:200] + traceback.format_exc()[-500:]
    return rec


if __name__ == '__main__':
    out, s0, n, npr = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    from multiprocessing import Pool
    cnt = dict(n=0, fail=0, err=0)
    with Pool(npr) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=2):
            fo.write(json.dumps(rec, default=str) + '\n')
            cnt['n'] += 1
            cnt['fail'] += bool(rec.get('fails'))
            cnt['err'] += 'err' in rec
            if rec.get('fails') or 'err' in rec:
                print('BAD', rec, flush=True)
    print('final', cnt, flush=True)
