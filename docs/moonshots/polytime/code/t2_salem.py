"""T2c: slow-growth diagrams.  Hill-climbing (as t2_search) on (a) the simply-laced trees T_{p,q,r} with small Salem
growth (T_{2,3,7} = E10 Lehmer, T_{2,4,5}, T_{3,3,4}, T_{2,3,8}, ...), A fixed, mutating p and h; (b) random
simply-laced or {0,1,3}-matrices of rank 9..10 with A mutations.  Objectives phases / steps per (X+1) at X = 60,
then scaling to X = 480.  usage: t2_salem.py OUT SEED0 N [NPROC]"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
from reduce import inertia
import gen
from t2_search import run, score, TO, _alarm

TPQR = [(2, 3, 7), (2, 4, 5), (3, 3, 4), (2, 3, 8), (2, 4, 6), (3, 3, 5), (2, 5, 5), (3, 4, 4)]
X0 = 60


def Tpqr(p, q, r):
    n = p + q + r - 2
    A = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    nxt = 1
    for L in (p, q, r):
        prev = 0
        for k in range(L - 1):
            A[prev][nxt] = A[nxt][prev] = -1
            prev = nxt
            nxt += 1
    return A


def task(seed):
    rng = random.Random(seed)
    obj = rng.choice(['phases', 'steps'])
    mode = rng.choice(['tpqr', 'tpqr', 'rand'])
    if mode == 'tpqr':
        t = rng.choice(TPQR)
        A = Tpqr(*t)
        es = None
        name = 'T%d%d%d' % t
    else:
        r = rng.choice([9, 10])
        es = rng.choice([[0, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 3]])
        A = gen.random_gcm(r, es, rng)
        name = 'rand'
    r = len(A)
    p, h = gen.start(rng, r, M=3, hmax=3)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(2400)
    rec = dict(seed=seed, obj=obj, mode=name, r=r)
    try:
        best = score(obj, run(A, p, h, X0), X0)
        for it in range(200):
            A2 = [row[:] for row in A]
            p2 = list(p)
            h2 = list(h)
            u = rng.random()
            k = rng.randrange(r)
            if u < 0.65 or (es is None and u >= 0.85):
                p2[k] += rng.choice([-3, -2, -1, 1, 2, 3]) * (1 if rng.random() < 0.7 else rng.randint(1, 100))
            elif u < 0.85:
                h2[k] = max(1, h2[k] + rng.choice([-1, 1]) * rng.randint(1, 3))
            else:
                i, j = rng.sample(range(r), 2)
                e = rng.choice(es)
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
    except Exception as ex:
        rec['err'] = type(ex).__name__ + ' ' + str(ex)[:300]
    finally:
        signal.alarm(0)
    return rec


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    npr = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    from multiprocessing import Pool
    t0 = time.time()
    with Pool(npr) as pool, open(out, 'w') as fo:
        for k, rec in enumerate(pool.imap_unordered(task, range(s0, s0 + n), chunksize=1)):
            fo.write(json.dumps(rec) + '\n')
            fo.flush()
            if 'scal' in rec:
                sc = rec['scal'][-1]
                print(rec['seed'], rec['mode'], rec['obj'], 'X=480 steps %d phases %d resets %d fin %d aff %d' % (
                    sc['steps'], sc['phases'], sc['resets'], sc['fin'], sc['aff']), flush=True)
            else:
                print(rec['seed'], 'ERR/TO', rec.get('err'), flush=True)
    print('final', round(time.time() - t0), flush=True)
