"""T1b: validate the closed affine macro against the naive restricted SLP (same g) at frames (heights in Z[rho]):
ACCEL-R + REDUCE with macro='both' (every affine macro computed both ways from the same state, endpoints must be
identical, else AssertionError).  Naive firing cap per macro 2*10^5 (runs whose naive macro hits the cap are
reported as 'cap' and not counted).  usage: t1b_frames.py OUT GEN N SEED0 NTASKS [NPROC]"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/thmg/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import accelr_reduce as AR
import xaccelr as XA
import alib
import x2_validate as X2
import mutation_acyclic as M
from reduce import Cap as RCap

GEN = None
N = None


class TO(Exception):
    pass


def _alarm(sig, frm):
    raise TO()


def task(seed):
    rng = random.Random(seed)
    kind, B0, path = X2.make(rng, GEN, N)
    B = [r[:] for r in B0]
    for v in path:
        B = M.mutate(B, v)
        if alib.beta(B).bit_length() > 3000:
            return dict(seed=seed, skip='big')
    if M.is_acyclic(B) or not M.is_connected(B):
        return dict(seed=seed, skip=1)
    rec = dict(seed=seed, gen=GEN, n=N, log2beta=alib.beta(B).bit_length(), runs=[])
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(1200)
    try:
        od, why = alib.select_od(B)
        if od is None:
            rec['skip'] = why
            return rec
        for s in od.grid()[1:]:
            try:
                a1 = AR.XAccelRReduce(od, s, macro='both', fire_cap=2 * 10 ** 5).run()
                a2 = AR.XAccelRReduce(od, s, macro='closed').run()
                naff = sum(e['aff'] for e in a1.episodes)
                affir = max([e['aff_fir'] for e in a1.episodes], default=0)
                rec['runs'].append(dict(s=str(s), naff=naff, maxaffir=affir if affir < 10 ** 15 else -1,
                                        same=(a1.st.G == a2.st.G and a1.macros == a2.macros)))
            except (XA.Zero,):
                rec['runs'].append(dict(s=str(s), zero=1))
            except RCap:
                rec['runs'].append(dict(s=str(s), cap=1))
            except TO:
                raise
            except Exception as ex:
                rec['runs'].append(dict(s=str(s), err=type(ex).__name__ + ' ' + str(ex)[:200]))
    except TO:
        rec['timeout'] = 1
    finally:
        signal.alarm(0)
    return rec


def init(g, n):
    global GEN, N
    GEN = g
    N = n


if __name__ == '__main__':
    out, gen, n, s0, nt = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    npr = int(sys.argv[6]) if len(sys.argv) > 6 else 8
    cnt = dict(inst=0, runs=0, naff=0, err=0, cap=0, notsame=0, maxaffir=0)
    with Pool(npr, initializer=init, initargs=(gen, n)) as pool, open(out, 'w') as f:
        for r in pool.imap_unordered(task, range(s0, s0 + nt), chunksize=1):
            f.write(json.dumps(r) + '\n')
            f.flush()
            cnt['inst'] += 1
            for rr in r.get('runs', []):
                cnt['runs'] += 1
                cnt['naff'] += rr.get('naff', 0)
                cnt['err'] += 'err' in rr
                cnt['cap'] += 'cap' in rr
                cnt['notsame'] += (rr.get('same') is False)
                cnt['maxaffir'] = max(cnt['maxaffir'], rr.get('maxaffir', 0))
                if 'err' in rr:
                    print('ERR', r['seed'], rr['err'], flush=True)
    print('final', cnt, flush=True)
