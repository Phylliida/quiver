"""T6: decide() / decide_proper() against ground truth, with the extra rigorous NO-criterion "N-alex":
if Q is mutation-acyclic then (Neville) it has a totally proper cyclic order sigma, which is proper, and (FN, Alexander invariance)
charpoly(-U(sigma)^{-1}U(sigma)^T) is the Coxeter polynomial of a connected acyclic quiver Q_0.  So Q is NOT mutation-acyclic if for
EVERY proper cyclic order: (unit) all roots cyclotomic [Q_0 Dynkin/affine => class finite] and the class is infinite or has no acyclic quiver;
or (other) dominant root not simple positive real strictly dominant [Ringel]; or (table) polynomial not among the Coxeter polynomials of
connected acyclic quivers with sum w^2 <= n - c1 (trace formula).
usage: e19_T6.py n W limit bmax [sample] [seed] [procs]"""
import sys, itertools, random, time, os, pickle
sys.path.insert(0, 'src')
from e19_decide import *
from e19_T3c import bad_triangle, connected
from e19_T5 import deep2
from coq import proper_orders
from multiprocessing import Pool

def _polys_chunk(args):
    n, bound, pre = args; m = n*(n-1)//2; out = set(); wmax = int(bound**0.5)
    def rec(pre, left):
        if len(pre) == m:
            B = mat_from_tuple(pre, n)
            seen = {0}; st = [0]
            while st:
                i = st.pop()
                for j in range(n):
                    if B[i][j] and j not in seen: seen.add(j); st.append(j)
            if len(seen) < n: return
            out.add(tuple(charpoly(coxeter(companion(B, list(range(n)))))))
            return
        for w in range(0, wmax+1):
            if w*w > left: break
            rec(pre + (w,), left - w*w)
    rec(pre, bound - sum(x*x for x in pre))
    return out

def acyclic_polys(n, bound, procs=48):
    fn = 'out_polys_n%d_b%d.pkl' % (n, bound)
    if os.path.exists(fn): return pickle.load(open(fn, 'rb'))
    wmax = int(bound**0.5)
    pres = [(a, b) for a in range(wmax+1) for b in range(wmax+1) if a*a + b*b <= bound]
    out = set()
    with Pool(procs) as pool:
        for s in pool.imap_unordered(_polys_chunk, [(n, bound, p) for p in pres]): out |= s
    pickle.dump(out, open(fn, 'wb'))
    return out

POLYS = None; BMAX = 0

def alex_truth(q, n):
    """-> 'N-noproper' | 'N-alex' | None (no conclusion)"""
    B = mat_from_tuple(q, n); po = proper_orders(q, n)
    if not po: return 'N-noproper'
    need_inf = False
    for p in po:
        U = companion(B, list(p)); s = spectral(U)
        if s[0] == 'unit': need_inf = True
        elif s[0] == 'other': pass
        elif s[0] == 'wild':
            cp = tuple(charpoly(coxeter(U)))
            if n - cp[1] > BMAX or cp in POLYS: return None
        else: return None
    if need_inf and finite_fallback(B) != 'N': return None
    return 'N-alex'

def work(args):
    q, n, limit = args; t0 = time.time()
    tr_, wit = deep2(q, n, limit)
    if tr_ == '?':
        a = alex_truth(q, n)
        if a: tr_ = a
    B = mat_from_tuple(q, n)
    try:
        ans, cl, st = decide(B)
        ansp, clp, stp = decide_proper(B)
    except Exception as e:
        return (q, tr_, 'ERR', repr(e), None, None, {}, 0)
    cls_ok = None
    if tr_ == 'Y' and ans == 'Y':
        cls_ok = (set(cl.keys()) == {refl_class(mat_from_tuple(wit, n))}) if cl else 'fallback'
    same = (ans == ansp) and (set(cl.keys()) == set(clp.keys()))
    st = {k: v for k, v in st.items() if k not in ('cert', 'certorders', 'pat')}
    return (q, tr_, ans, cls_ok, ansp, same, st, round(time.time() - t0, 2))

def init(polys, bmax):
    global POLYS, BMAX
    POLYS, BMAX = polys, bmax

if __name__ == '__main__':
    n, W, limit, bmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    sample = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 48
    t0 = time.time(); polys = acyclic_polys(n, bmax, procs); print('acyclic Coxeter polynomials (sum w^2 <= %d):' % bmax, len(polys), round(time.time()-t0, 1), 's', flush=True)
    m = n*(n-1)//2; rnd = random.Random(seed); qs = set()
    if sample:
        while len(qs) < sample:
            q = tuple(rnd.randint(-W, W) for _ in range(m))
            if max(abs(x) for x in q) == W and connected(q, n) and not qm.is_acyclic(q, n): qs.add(qm.canon(q, n))
    else:
        for q in itertools.product(range(-W, W+1), repeat=m):
            if max(abs(x) for x in q) == W and connected(q, n) and not qm.is_acyclic(q, n): qs.add(qm.canon(q, n))
    qs = sorted(qs); print('n', n, 'W', W, 'cyclic connected canonical quivers with max |b| = W:', len(qs), flush=True)
    summ = {}; tmax = 0; unknown = []
    with Pool(procs, initializer=init, initargs=(polys, bmax)) as pool:
        for q, tr_, ans, cls_ok, ansp, same, st, dt in pool.imap_unordered(work, [(q, n, limit) for q in qs], chunksize=1):
            key = (tr_, ans, cls_ok, ansp, same); summ[key] = summ.get(key, 0) + 1; tmax = max(tmax, dt)
            if tr_ == '?': unknown.append((q, ans))
            if ans == 'ERR' or ans == '?' or (tr_ != '?' and ans != tr_[0]) or cls_ok is False or not same or st.get('mixed') or st.get('nocert'):
                print('FLAG', q, 'truth', tr_, 'decide', ans, cls_ok, 'proper', ansp, same, st, dt, flush=True)
    print('SUMMARY n', n, 'W', W, 'tmax', tmax, 'total time', round(time.time()-t0), flush=True)
    for k, v in sorted(summ.items(), key=str): print('  ', k, v)
    print('UNKNOWN-TRUTH', len(unknown), unknown[:200])
