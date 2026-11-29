"""T2b: adversarial hill-climbing for slow REDUCE instances.  For random symmetric GCMs (ranks 3..8, all
signatures), mutate the start p, the heights h and (sometimes) one entry of A, keeping the change when the objective
does not decrease.  Objectives: 'phases' (phases per (X+1), ties broken by steps), 'steps' (steps per (X+1)),
'resets_r' (resets per (X+1), restricted to matrices without affine sub-diagrams of rank >= 2? no: any).
Then scaling: the best instance is re-run at X = 60, 120, 240, 480 (exact; endpoints verified).
usage: t2_search.py OUT SEED0 N [NPROC]"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from reduce import reduce_game, verify, inertia
import gen

ENTRY_SETS = {'noaff': [0, 0, 3, 4, 5, 8], 'cusp2': [0, 0, 2, 3, 4], 'one': [0, 0, 1, 1, 1, 2, 3], 'one2': [0, 1, 1, 2, 4],
              'mixed': [0, 0, 1, 2, 3, 5, 10], 'sl3': [0, 0, 1, 1, 3], 'sl': [0, 1], 'outside': [0, 0, 2, 2, 10, 10, 1],
              'sl2': [0, 0, 1, 1, 2], 'sl2s': [0, 0, 0, 1, 2]}
X0 = 60
RANKS = [3, 4, 5, 6, 7, 8]
ESETS = None
OBJS = ['phases', 'steps', 'steps']
ITERS = 250


class TO(Exception):
    pass


def _alarm(s, f):
    raise TO()


def run(A, p, h, X, seed=0):
    H = min(h) * 2 ** X
    G, st, _ = reduce_game(A, p, h, H, rng=random.Random(seed))
    v = verify(A, p, h, H, G)
    if v is not None:
        raise AssertionError('verify ' + v)
    return st


def score(obj, st, X):
    if obj == 'phases':
        return (st['phases'] / (X + 1), st['steps'])
    if obj == 'resets':
        return (st['resets'] / (X + 1), st['steps'])
    return (st['steps'] / (X + 1), st['phases'])


def task(seed):
    rng = random.Random(seed)
    obj = rng.choice(OBJS)
    r = rng.choice(RANKS)
    es = rng.choice(ESETS or list(ENTRY_SETS))
    A = gen.random_gcm(r, ENTRY_SETS[es], rng)
    p, h = gen.start(rng, r, M=5, hmax=5)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(1500)
    rec = dict(seed=seed, obj=obj, es=es, r=r)
    try:
        best = score(obj, run(A, p, h, X0), X0)
        for it in range(ITERS):
            A2 = [row[:] for row in A]
            p2 = list(p)
            h2 = list(h)
            u = rng.random()
            k = rng.randrange(r)
            if u < 0.6:
                p2[k] += rng.choice([-3, -2, -1, 1, 2, 3]) * (1 if rng.random() < 0.7 else rng.randint(1, 100))
            elif u < 0.8:
                h2[k] = max(1, h2[k] + rng.choice([-1, 1]) * rng.randint(1, 3))
            else:
                i, j = rng.sample(range(r), 2)
                e = rng.choice(ENTRY_SETS[es] + [0, 1, 2, 3])
                A2[i][j] = A2[j][i] = -e
                if not gen.is_connected(A2):
                    continue
            if all(x <= 0 for x in p2):
                continue
            s = score(obj, run(A2, p2, h2, X0), X0)
            if s >= best:
                A, p, h, best = A2, p2, h2, s
        rec.update(A=A, p=p, h=h, inert=inertia(A), best=best)
        scal = []
        for X in (60, 120, 240, 480):
            st = run(A, p, h, X)
            scal.append(dict(X=X, steps=st['steps'], phases=st['phases'], resets=st['resets'], single=st['single'],
                             fin=st['fin'], aff=st['aff'], maxsel=st['maxsel'], maxfin=st['maxfin'], end=st['end']))
        rec['scal'] = scal
    except TO:
        rec['timeout'] = 1
        return rec
    except Exception as ex:
        rec['err'] = type(ex).__name__ + ' ' + str(ex)[:300]
        return rec
    finally:
        signal.alarm(0)
    signal.alarm(600)
    try:
        from slp_aff import slp_aff
        g = [rng.randint(10 ** 6, 2 * 10 ** 6) for _ in range(r)]
        rec['slp'] = []
        for X in (60, 120, 240, 480):
            res = slp_aff(A, p, h, min(h) * 2 ** X, g=g, cap=20000)
            rec['slp'].append([X, res['kind'], res['macros']])
    except TO:
        rec['slp_to'] = 1
    except Exception as ex:
        rec['slp_err'] = type(ex).__name__ + ' ' + str(ex)[:100]
    finally:
        signal.alarm(0)
    return rec


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    npr = int(sys.argv[4]) if len(sys.argv) > 4 else 56
    if len(sys.argv) > 5:                        # RANKS ESETS OBJS ITERS, e.g. 4,6,8,10 sl,sl2 phases 400
        RANKS = [int(x) for x in sys.argv[5].split(',')]
        ESETS = sys.argv[6].split(',')
        OBJS = sys.argv[7].split(',')
        ITERS = int(sys.argv[8])
    from multiprocessing import Pool
    t0 = time.time()
    worst = dict(phases=0.0, steps=0.0)
    with Pool(npr) as pool, open(out, 'w') as fo:
        for k, rec in enumerate(pool.imap_unordered(task, range(s0, s0 + n), chunksize=1)):
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
            if 'err' in rec:
                print('ERR', rec['seed'], rec['err'][:200], flush=True)
            if 'scal' in rec:
                for sc in rec['scal']:
                    for key in ('phases', 'steps'):
                        q = sc[key] / (sc['X'] + 1)
                        if q > worst[key]:
                            worst[key] = q
                            print('worst %s/(X+1) %.3f seed %d r %d X %d %s' % (key, q, rec['seed'], rec['r'], sc['X'], sc), flush=True)
            if (k + 1) % 100 == 0:
                print('done', k + 1, round(time.time() - t0), flush=True)
    print('final', round(time.time() - t0), flush=True)
