"""T4: YES instances (random mutation walks from random acyclic quivers). decide() with exact certificates;
compare the orders admitting a certificate with the linearisations (rotations) of proper cyclic orders (Fomin-Neville)."""
import sys, random, time
sys.path.insert(0, 'src')
from e19_decide import *
import coq
from multiprocessing import Pool

def work(args):
    B0, B, n = args
    t0 = time.time()
    try:
        ans, cl, st = decide(B, always_descend=True)
    except Exception as e:
        return ('ERR', repr(e), tuple_from_mat(B))
    want = refl_class(B0)
    q = tuple_from_mat(B)
    po = coq.proper_orders(q, n)
    rot = set()
    for p in po:
        for r in range(n): rot.add(tuple(p[r:] + p[:r]))
    certorders = set(st['certorders'])
    # orders with a certificate but failing the asymptotic sign test are counted in st['certnosign'] (not listed in cl)
    return (ans, list(cl.keys()) == [want], len(po), len(rot), len(certorders), len(certorders - rot), len(rot - certorders),
            st['cert'][1] if st['cert'] else None, st['nocert'], st['certnosign'], st['mixed'], st['unknown'], dict(st['pat']), q, round(time.time()-t0, 1))

if __name__ == '__main__':
    n = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3]); procs = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    rnd = random.Random(seed); jobs = []
    while len(jobs) < N:
        B0 = rand_acyclic(n, rnd.choice([1, 2, 3]), rnd)
        U = companion(B0, list(range(n)))
        if spectral(U)[0] != 'wild': continue
        B = B0; last = -1
        for _ in range(rnd.randint(2, 10)):
            k = rnd.choice([x for x in range(n) if x != last]); B = mutate(B, k); last = k
        if max(abs(x) for r in B for x in r) > 10**7: continue
        jobs.append((B0, B, n))
    with Pool(procs) as pool: res = pool.map(work, jobs, chunksize=1)
    agg = dict(Y=0, classok=0, cert_not_rot=0, rot_not_cert=0, nocert=0, certnosign=0, mixed=0, unknown=0); ms = {}; pats = {}
    for r in res:
        if r[0] == 'ERR': print('ERR', r); continue
        ans, ok, npo, nrot, ncert, cnr, rnc, m, nocert, cns, mixed, unk, pat, q, dt = r
        agg['Y'] += ans == 'Y'; agg['classok'] += ok; agg['cert_not_rot'] += cnr > 0; agg['rot_not_cert'] += rnc > 0
        agg['nocert'] += nocert; agg['certnosign'] += cns; agg['mixed'] += mixed; agg['unknown'] += unk
        ms[m] = ms.get(m, 0) + 1
        for k, v in pat.items(): pats[k] = pats.get(k, 0) + v
        if ans != 'Y' or not ok or cnr or rnc or nocert: print('FLAG', r)
    print('SUMMARY n', n, 'N', len(res), agg, 'cert m hist', sorted(ms.items(), key=str), 'pats', pats, 'maxtime', max(r[-1] for r in res if r[0] != 'ERR'))
