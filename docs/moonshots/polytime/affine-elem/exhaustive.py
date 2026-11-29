"""Exhaustive small-box tests: every p_C in [-R,R]^n for small affine types, with outside-node configurations,
equal / unequal heights and a ladder of total heights H (small H -> many T-stops and equality ties).
Plus the edge family p_C = c*(1,...,1) (forces the second choice of b) for every type.
usage: exhaustive.py OUT [NPROC]"""
import sys, json, random, itertools, time
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/affine-elem')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
from affine_elem import AffineComponent
import gen
from test_elem import check_instance, tpos, KINDS

OUTCFG = ['none', 'w1', 'w2x2', 'two']
HS = [2, 3, 5, 8, 13, 64, 1024, Fr(7, 2)]


def build(kind, outcfg):
    size, edges = gen.affine_edges(*kind)
    nout = {'none': 0, 'w1': 1, 'w2x2': 1, 'two': 2}[outcfg]
    r = size + nout
    A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
    for (a, b, w) in edges:
        A[a][b] = A[b][a] = -w
    if outcfg == 'w1':
        A[0][size] = A[size][0] = -1
    elif outcfg == 'w2x2':
        A[0][size] = A[size][0] = -2
        A[size - 1][size] = A[size][size - 1] = -2
    elif outcfg == 'two':
        A[0][size] = A[size][0] = -1
        A[1][size + 1] = A[size + 1][1] = -1
        A[size][size + 1] = A[size + 1][size] = -3
    return A, list(range(size))


_AC = {}


def job(args):
    kind, outcfg, pC, hmode, seed = args
    rng = random.Random(seed)
    A, C = build(kind, outcfg)
    key = (kind, outcfg)
    if key not in _AC:
        _AC[key] = AffineComponent(A, C)
    ac = _AC[key]
    r = len(A)
    n = len(C)
    out = []
    for H in HS:
        p = list(pC) + [rng.choice([-1, 0, 1]) for _ in range(r - n)]
        h = [1] * r if hmode == 'equal' else [1 + (i % 3) for i in range(r)]
        if not any(p[j] > 0 for j in C):
            continue
        if tpos(p, h, H):
            continue
        rec = dict(typ='%s%d' % kind, out=outcfg, p=p, h=hmode, H=str(H), seed=seed)
        try:
            ac.ops.c.clear()
            check_instance(ac, A, C, p, h, H, rng, 'exh' if rng.random() > 0.1 else 'closed', rec)
            rec.pop('ops', None)
            rec.pop('bits', None)
        except Exception as ex:
            import traceback
            rec['err'] = type(ex).__name__ + ' ' + str(ex)[:200] + traceback.format_exc()[-500:]
        out.append(rec)
    return out


if __name__ == '__main__':
    outf = sys.argv[1]
    npr = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    jobs = []
    seed = 0
    for kind, R in [(('A1t', 1), 3), (('At', 2), 2), (('At', 3), 2), (('Dt', 4), 1), (('At', 4), 1)]:
        size = gen.affine_edges(*kind)[0]
        for pC in itertools.product(range(-R, R + 1), repeat=size):
            if not any(x > 0 for x in pC):
                continue
            for hmode in ('equal', 'unequal'):
                seed += 1
                jobs.append((kind, OUTCFG[seed % 4], pC, hmode, seed))
    for kind in KINDS:                       # edge family p_C = c * ones
        size = gen.affine_edges(*kind)[0]
        for c in (1, 2, 3):
            for oc in OUTCFG:
                for hmode in ('equal', 'unequal'):
                    seed += 1
                    jobs.append((kind, oc, tuple([c] * size), hmode, seed))
    print('jobs', len(jobs), flush=True)
    from multiprocessing import Pool
    t0 = time.time()
    cnt = dict(inst=0, fail=0, err=0)
    with Pool(npr) as pool, open(outf, 'w') as fo:
        for recs in pool.imap_unordered(job, jobs, chunksize=8):
            for rec in recs:
                fo.write(json.dumps(rec, default=str) + '\n')
                cnt['inst'] += 1
                cnt['fail'] += bool(rec.get('fails'))
                cnt['err'] += 'err' in rec
                if rec.get('fails') or 'err' in rec:
                    print('BAD', rec, flush=True)
    print('final', cnt, round(time.time() - t0), flush=True)
