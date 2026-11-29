"""T1: validate the closed-form affine macro against the naive restricted SLP (same g) inside REDUCE.
Every affine macro is run both ways from the same state ('both' mode) and the endpoints (positions, height,
displacement, number of firings) must be identical; every REDUCE endpoint is checked by reduce.verify.
Also runs REDUCE with the 'naive-least' affine macro (a different legal play) and records its counts.
usage: t1_validate.py OUT SEED0 N [NPROC]"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
from reduce import reduce_game, verify, Cap, inertia
import gen

AFF_KINDS = [None, ['A1t'], ['At'], ['Dt'], ['E6t', 'E7t', 'E8t']]


class TO(Exception):
    pass


def _alarm(s, f):
    raise TO()


def task(seed):
    rng = random.Random(seed)
    mode = rng.choice(['planted', 'planted', 'planted', 'random'])
    if mode == 'planted':
        kinds = rng.choice(AFF_KINDS)
        r = rng.choice([2, 3, 4, 5, 6, 7, 8, 9]) if kinds != ['E6t', 'E7t', 'E8t'] else rng.choice([7, 8, 9])
        if kinds == ['Dt'] and r < 5:
            r = 5
        A, typ = gen.planted(r, rng, rng.choice([[0, 0, 1, 2, 3], [0, 0, 0, 1], [0, 1, 1, 2], [0, 0, 3, 5]]), kinds)
    else:
        r = rng.choice([3, 4, 5, 6, 7, 8])
        A = gen.random_gcm(r, rng.choice([[0, 0, 1, 1, 1, 2, 3], [0, 1, 1, 2, 4], [0, 0, 1, 2]]), rng)
        typ = 'random'
    p, h = gen.start(rng, r, M=rng.choice([3, 10, 100]), hmax=rng.choice([1, 5, 20]))
    X = rng.choice([4, 8, 12, 16, 20])
    H = min(h) * 2 ** X
    rec = dict(seed=seed, r=r, typ=typ, inert=inertia(A), X=X, A=A, p=p, h=h)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(600)
    try:
        t0 = time.time()
        G, st, _ = reduce_game(A, p, h, H, macro='both', rng=random.Random(seed), fire_cap=3 * 10 ** 5)
        rec['sec'] = round(time.time() - t0, 3)
        rec['verify'] = verify(A, p, h, H, G)
        rec.update({k: v for k, v in st.items()})
        try:
            G2, st2, _ = reduce_game(A, p, h, H, macro='naive-least', rng=random.Random(seed), fire_cap=3 * 10 ** 5)
            rec['least'] = dict(steps=st2['steps'], phases=st2['phases'], resets=st2['resets'],
                                aff_fir=st2['aff_fir'], verify=verify(A, p, h, H, G2))
        except Cap:
            rec['least'] = 'cap'
    except Cap:
        rec['cap'] = 1
    except TO:
        rec['timeout'] = 1
    except AssertionError as ex:
        rec['err'] = 'assert ' + str(ex)[:300]
    except Exception as ex:
        rec['err'] = type(ex).__name__ + ' ' + str(ex)[:300]
    finally:
        signal.alarm(0)
    return rec


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    npr = int(sys.argv[4]) if len(sys.argv) > 4 else 32
    from multiprocessing import Pool
    t0 = time.time()
    cnt = dict(n=0, err=0, cap=0, to=0, both=0, aff_fir=0, bad=0)
    with Pool(npr) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=2):
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
            cnt['n'] += 1
            cnt['err'] += 'err' in rec
            cnt['cap'] += 'cap' in rec
            cnt['to'] += 'timeout' in rec
            cnt['both'] += rec.get('both_ok', 0)
            cnt['aff_fir'] = max(cnt['aff_fir'], rec.get('aff_fir', 0))
            cnt['bad'] += rec.get('verify') is not None and 'verify' in rec
            if 'err' in rec:
                print('ERR', rec['seed'], rec['err'][:200], flush=True)
            if cnt['n'] % 500 == 0:
                print(cnt, round(time.time() - t0), flush=True)
    print('final', cnt, round(time.time() - t0), flush=True)
