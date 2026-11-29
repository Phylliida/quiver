"""T2d: REDUCE on exactly the games of the ugr experiments, compared with the straight-line-play counts recorded
there (ugr/out/*.jsonl): e1 (slp_fast macros), e2 (slp_fast, scaling X = 20..160), e3 (slp_naive firings, Lorentzian
games with crossings outside H^{r-1}; h replayed from the e3 generator, A and p checked against the record),
e4 (slp_aff, affine blocks, X = 40..320), e6 (slp_aff, >= 2 negative eigenvalues, X = 60..640).  Exact.
usage: t2_ugr_same.py OUT [NPROC]"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from reduce import reduce_game, verify
UGR = '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/out/'


class TO(Exception):
    pass


def _alarm(s, f):
    raise TO()


def e3_replay(seed):
    from slpr import random_gcm, inertia
    rng = random.Random(seed)
    while True:
        if seed >= 300000:
            r = rng.choice([4, 5])
            A = random_gcm(r, [0, 0, 2, 2, 10, 10, 1], rng)
        else:
            r = rng.choice([4, 5, 6]) if seed < 200000 else rng.choice([4, 5, 6, 7])
            A = random_gcm(r, [0, 1, 2, 3, 3, 4, 5] if seed < 200000 else [0, 0, 1, 2, 3, 6, 10], rng)
        if inertia(A) == (r - 1, 1, 0):
            break
    M = rng.choice([5, 50, 500])
    p = [rng.randint(-M, M) for _ in range(r)]
    h = [rng.randint(1, 20) for _ in range(r)]
    X = rng.choice([12, 20, 30]) if seed < 100000 else rng.choice([80, 150, 250]) if seed < 200000 else rng.choice([40, 100])
    return A, p, h, X


def red(A, p, h, X, seed):
    H = min(h) * 2 ** X
    G, st, _ = reduce_game(A, p, h, H, rng=random.Random(seed))
    v = verify(A, p, h, H, G)
    return dict(X=X, steps=st['steps'], phases=st['phases'], resets=st['resets'], aff=st['aff'], end=st['end'], ok=v is None)


def task(item):
    src, rec = item
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(900)
    out = dict(src=src, seed=rec['seed'], r=rec['r'], inert=rec.get('inert'))
    try:
        if src == 'e1':
            out['runs'] = [dict(red(rec['A'], rec['p'], rec['h'], rec['X'], rec['seed']), slp=rec['macros'], slp_kind=rec['kind'])]
        elif src == 'e2':
            out['runs'] = [dict(red(rec['A'], rec['p'], rec['h'], X, rec['seed']), slp=m[0]) for X, m in zip((20, 40, 80, 160), rec['scal'])]
        elif src.startswith('e3'):
            if 'A' not in rec:
                return dict(out, skip=1)
            A, p, h, X = e3_replay(rec['seed'])
            if A != rec['A'] or p != rec['p'] or X != rec['X']:
                return dict(out, replay='mismatch')
            out['runs'] = [dict(red(A, p, h, X, rec['seed']), slp=rec['n'], slp_kind=rec['kind'], nout=rec['nout'])]
        elif src == 'e4':
            out['runs'] = [dict(red(rec['A'], rec['p'], rec['h'], X, rec['seed']), slp=m[0]) for X, m in zip((40, 80, 160, 320), rec['scal'])]
        elif src == 'e6':
            out['runs'] = [dict(red(rec['A'], rec['p'], rec['h'], X, rec['seed']), slp=m[0]) for X, m in zip((60, 160, 320, 640), rec['scal'])]
    except TO:
        out['timeout'] = 1
    except Exception as ex:
        out['err'] = type(ex).__name__ + ' ' + str(ex)[:200]
    finally:
        signal.alarm(0)
    return out


if __name__ == '__main__':
    out = sys.argv[1]
    npr = int(sys.argv[2]) if len(sys.argv) > 2 else 48
    items = []
    for src, f in [('e1', 'e1_random'), ('e2', 'e2_search'), ('e3', 'e3_outside'), ('e3big', 'e3_outside_big'),
                   ('e3bigX', 'e3_outside_bigX'), ('e4', 'e4_affine'), ('e6', 'e6_highsig')]:
        for l in open(UGR + f + '.jsonl'):
            items.append((src, json.loads(l)))
    print('items', len(items), flush=True)
    from multiprocessing import Pool
    t0 = time.time()
    with Pool(npr) as pool, open(out, 'w') as fo:
        for k, rec in enumerate(pool.imap_unordered(task, items, chunksize=4)):
            fo.write(json.dumps(rec) + '\n')
            if 'err' in rec or 'timeout' in rec or rec.get('replay'):
                print('PROBLEM', rec, flush=True)
            if (k + 1) % 2000 == 0:
                print('done', k + 1, round(time.time() - t0), flush=True)
    print('final', round(time.time() - t0), flush=True)
