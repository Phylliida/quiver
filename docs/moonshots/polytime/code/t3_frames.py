"""T3: exact ACCEL-R with REDUCE top reductions at the selected class O+ (frames as in thmg x2_validate / ugr e5).
For each instance and each grid value s (od.grid()[1:]):
  - ACCEL-R + REDUCE (closed affine macro): total macro-steps, REDUCE steps per episode, phases, resets;
    NoProgress must never be raised; every REDUCE endpoint is checked exactly (accelr_reduce.top_reduce);
  - ACCEL-R + straight-line play (thmg xaccelr.XAccelR, the published experiments): end and macro count;
  - reference end: plain exact Descent if log2(beta) <= PLAIN_BITS, else exact ACCEL (xalgn.accel);
    the REDUCE end must equal the reference end (as a set of rows; both are Pi_phi).
usage: t3_frames.py OUT GEN N SEED0 NTASKS [NPROC]   (GEN in e1, e2, deep, hyp, rand)"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/thmg/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import accelr_reduce as AR
import xaccelr as XA
import xalgn, alib
import x2_validate as X2
import mutation_acyclic as M

PLAIN_BITS = 24
GEN = None
N = None
TLIM = 1800


class TO(Exception):
    pass


def _alarm(sig, frm):
    raise TO()


def comp(ep):
    return [ep['level'], ep['r'], ep['steps'], ep['phases'], ep['resets'], ep['aff'], ep['X'], ep['kind'],
            ep['inert'][1], ep['inert'][2], ep['fir'] if ep['fir'] < 10 ** 15 else -1]


def one(od, s, plain):
    t0 = time.time()
    rec = dict(s=str(s))
    try:
        ar = AR.XAccelRReduce(od, s).run()
    except XA.Zero:
        rec['zero'] = 1
        return rec
    except AR.NoProgress as ex:
        rec['noprog'] = str(ex)
        return rec
    rec['sec'] = round(time.time() - t0, 2)
    rec['maxbits'] = ar.maxbits
    st = ar.st
    hmin = st.H[0]
    for p in st.H:
        if st.lt(p, hmin):
            hmin = p
    lh = st.log2(hmin)
    l0 = [st.log2(p) - lh for p in ar.H0]
    eps = ar.episodes
    rec.update(T=ar.T, E=ar.E, D=ar.D, mac=ar.macros, red=ar.red_steps, X=round(max(l0), 3), Psi0=round(sum(l0), 3),
               maxep=max([e['steps'] for e in eps], default=0), maxph=max([e['phases'] for e in eps], default=0),
               maxres=max([e['resets'] for e in eps], default=0), naff=sum(e['aff'] for e in eps),
               maxr=max([e['r'] for e in eps], default=0), neg2=sum(1 for e in eps if e['inert'][1] >= 2),
               dp_n=len(ar.dprime), dp_ok=all(d[1] and d[3] for d in ar.dprime), eps=[comp(e) for e in eps])
    # ACCEL-R with the straight-line play (thmg)
    t1 = time.time()
    try:
        sl = XA.XAccelR(od, s).run()
        rec['slp_mac'] = sl.macros
        rec['slp_same'] = XA.same_end(sl.st.G, st.G)
        rec['slp_sec'] = round(time.time() - t1, 2)
    except TO:
        raise
    except Exception as ex:
        rec['slp_err'] = type(ex).__name__ + ' ' + str(ex)[:80]
    if plain:
        kind, G = XA.run_plain(od, s)
        rec['ref'] = 'plain'
    else:
        r = xalgn.accel(od, s)
        kind, G = r['kind'], r['G']
        rec['ref'] = 'accel'
    rec['ref_ok'] = (kind == 'obtuse' and XA.same_end(st.G, G))
    return rec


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
    bits = alib.beta(B).bit_length()
    rec = dict(seed=seed, gen=GEN, kind=kind, n=N, L=len(path), log2beta=bits)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(TLIM)
    try:
        od, why = alib.select_od(B)
        if od is None:
            rec['skip'] = 'select:' + why
            return rec
        rec['runs'] = []
        for s in od.grid()[1:]:
            try:
                rec['runs'].append(one(od, s, bits <= PLAIN_BITS))
            except AssertionError as ex:
                rec['runs'].append(dict(s=str(s), err='assert ' + str(ex)[:120]))
            except TO:
                raise
            except Exception as ex:
                rec['runs'].append(dict(s=str(s), err=type(ex).__name__ + ' ' + str(ex)[:120]))
    except TO:
        rec['timeout'] = 1
    finally:
        signal.alarm(0)
    return rec


def init(g, n, tl):
    global GEN, N, TLIM
    GEN = g
    N = n
    TLIM = tl


if __name__ == '__main__':
    out, gen, n, s0, nt = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    npr = int(sys.argv[6]) if len(sys.argv) > 6 else 32
    tl = int(sys.argv[7]) if len(sys.argv) > 7 else 1800
    t0 = time.time()
    cnt = dict(inst=0, runs=0, ok=0, bad=0, err=0, noprog=0, to=0, maxmac=0, maxep=0, maxq=0.0)
    with Pool(npr, initializer=init, initargs=(gen, n, tl)) as pool, open(out, 'w') as f:
        for r in pool.imap_unordered(task, range(s0, s0 + nt), chunksize=1):
            f.write(json.dumps(r) + '\n')
            f.flush()
            cnt['inst'] += 1
            cnt['to'] += 'timeout' in r
            for rr in r.get('runs', []):
                if 'zero' in rr:
                    continue
                cnt['runs'] += 1
                if 'err' in rr:
                    cnt['err'] += 1
                    print('ERR seed', r['seed'], rr['err'], flush=True)
                    continue
                if 'noprog' in rr:
                    cnt['noprog'] += 1
                    print('NOPROG seed', r['seed'], rr, flush=True)
                    continue
                if rr.get('ref_ok'):
                    cnt['ok'] += 1
                else:
                    cnt['bad'] += 1
                    print('MISMATCH seed', r['seed'], rr.get('s'), flush=True)
                cnt['maxmac'] = max(cnt['maxmac'], rr['mac'])
                cnt['maxep'] = max(cnt['maxep'], rr['maxep'])
                cnt['maxq'] = max(cnt['maxq'], round(rr['mac'] / (rr['X'] + 1), 3))
            if cnt['inst'] % 50 == 0:
                print(cnt, round(time.time() - t0), flush=True)
    print('final', cnt, round(time.time() - t0), flush=True)
