"""T2a: REDUCE (closed affine macro) on random games, ranks 2..8, all signatures, X up to 400; exact.
Records steps, phases, resets, single / finite / affine macro counts versus X and r, checks every endpoint
(reduce.verify: legal play, positive height, T-position), and compares with the ugr straight-line play with
closed-form affine blocks (slp_aff, same game, generic g) and the plain SLP with A~1 runs (slpr.slp_fast).
usage: t2_random.py OUT SEED0 N [NPROC]"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from reduce import reduce_game, verify, inertia
import gen

ENTRY_SETS = {'noaff': [0, 0, 3, 4, 5, 8], 'cusp2': [0, 0, 2, 3, 4], 'big': [0, 3, 10, 30], 'one': [0, 0, 1, 1, 1, 2, 3],
              'one2': [0, 1, 1, 2, 4], 'mixed': [0, 0, 1, 2, 3, 5, 10], 'clusters': [0, 0, 0, 1, 2, 6, 12],
              'outside': [0, 0, 2, 2, 10, 10, 1], 'sl': [0, 1], 'sl_sparse': [0, 0, 0, 1], 'sl3': [0, 0, 1, 1, 3]}
RANKS = [2, 3, 4, 5, 6, 7, 8]


class TO(Exception):
    pass


def _alarm(s, f):
    raise TO()


def make(rng):
    cat = rng.choice(['random', 'random', 'planted', 'lor', 'highsig'])
    r = rng.choice(RANKS)
    es = rng.choice(list(ENTRY_SETS))
    if cat == 'random' or r == 2:
        A = gen.random_gcm(r, ENTRY_SETS[es], rng)
        cat = 'random'
    elif cat == 'planted':
        A, t = gen.planted(r, rng, ENTRY_SETS[es])
        cat = 'planted:' + t
    elif cat == 'lor':
        A = gen.lorentzian(r, rng, ENTRY_SETS[rng.choice(['outside', 'mixed', 'one2', 'cusp2'])])
    else:
        r = max(r, 4)
        A = gen.highsig(r, rng, ENTRY_SETS[rng.choice(['one', 'one2', 'mixed', 'clusters'])], 2)
        if A is None:
            A = gen.random_gcm(r, ENTRY_SETS[es], rng)
            cat = 'random'
    M = rng.choice([3, 30, 3000])
    p, h = gen.start(rng, r, M=M, hmax=rng.choice([1, 5, 30]))
    X = rng.choice([10, 40, 100, 200, 400])
    return cat, es, A, p, h, X


def task(seed):
    rng = random.Random(seed)
    cat, es, A, p, h, X = make(rng)
    r = len(A)
    H = min(h) * 2 ** X
    rec = dict(seed=seed, cat=cat, es=es, r=r, inert=inertia(A), X=X, A=A, p=p, h=h)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(900)
    try:
        t0 = time.time()
        G, st, tr = reduce_game(A, p, h, H, macro='closed', rng=random.Random(seed), trace=True)
        rec['sec'] = round(time.time() - t0, 3)
        rec['verify'] = verify(A, p, h, H, G)
        rec.update({k: v for k, v in st.items() if k not in ('evals',)})
        rec['evals'] = st.get('evals', 0)
        # fired values by dyadic range (single firings and selection firings only)
        rng_cnt = {}
        for e in tr:
            if e[0] in ('sel', 'fin'):
                k = e[2].bit_length() - 1
                rng_cnt[k] = rng_cnt.get(k, 0) + 1
        rec['maxrange'] = max(rng_cnt.values()) if rng_cnt else 0
        rec['phase_len'] = None
        # phase structure: number of selections in each phase
        lens = []
        cur = 0
        for e in tr:
            if e[0] == 'sel':
                cur += 1
            if e[0] == 'reset':
                lens.append(cur)
                cur = 0
        lens.append(cur)
        rec['maxphase_sel'] = max(lens)
    except TO:
        rec['timeout'] = 1
        return rec
    except Exception as ex:
        rec['err'] = type(ex).__name__ + ' ' + str(ex)[:300]
        return rec
    finally:
        signal.alarm(0)
    # straight-line play comparisons
    signal.alarm(600)
    try:
        from slp_aff import slp_aff
        g = [rng.randint(10 ** 6, 2 * 10 ** 6) for _ in range(r)]
        t0 = time.time()
        res = slp_aff(A, p, h, H, g=g, cap=20000)
        rec['slp_aff'] = dict(kind=res['kind'], macros=res['macros'], blocks=res['blocks'], sec=round(time.time() - t0, 3))
    except TO:
        rec['slp_aff'] = 'timeout'
    except Exception as ex:
        rec['slp_aff'] = 'err ' + type(ex).__name__ + ' ' + str(ex)[:100]
    finally:
        signal.alarm(0)
    return rec


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    npr = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    if len(sys.argv) > 5:
        RANKS = [int(x) for x in sys.argv[5].split(',')]
    from multiprocessing import Pool
    t0 = time.time()
    worst = 0.0
    cnt = dict(n=0, err=0, to=0, bad=0)
    with Pool(npr) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=2):
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
            cnt['n'] += 1
            cnt['err'] += 'err' in rec
            cnt['to'] += 'timeout' in rec
            cnt['bad'] += rec.get('verify') is not None and 'steps' in rec
            if 'steps' in rec:
                q = rec['steps'] / (rec['X'] + 1)
                if q > worst:
                    worst = q
                    print('worst steps/(X+1) %.3f seed %d r %d X %d steps %d phases %d resets %d' %
                          (q, rec['seed'], rec['r'], rec['X'], rec['steps'], rec['phases'], rec['resets']), flush=True)
            if 'err' in rec:
                print('ERR', rec['seed'], rec['err'][:200], flush=True)
            if cnt['n'] % 1000 == 0:
                print(cnt, round(time.time() - t0), flush=True)
    print('final', cnt, round(time.time() - t0), flush=True)
