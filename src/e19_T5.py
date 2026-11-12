"""T5: decide() (all orders, exact certificates) and decide_proper() against ground truth.
usage: e19_T5.py n W limit [sample] [seed] [procs]
ground truth (BFS over the forkless part, up to `limit` canonical quivers): Y = acyclic quiver found; N = mutation-cyclic triangle somewhere
(hereditary + BBH), or a quiver without proper cyclic order (Neville), or finite forkless part without acyclic quiver (Warkentin); else ?."""
import sys, itertools, random, time
sys.path.insert(0, 'src')
from e19_decide import *
from e19_T3c import bad_triangle, connected
from coq import proper_orders
from multiprocessing import Pool
from collections import deque

def deep2(q0, n, limit):
    q0 = tuple(q0)
    if qm.is_acyclic(q0, n): return 'Y', q0
    seen = {qm.canon(q0, n)}; dq = deque([q0])
    while dq:
        q = dq.popleft()
        if bad_triangle(q, n): return 'N-tri', None
        if not proper_orders(q, n): return 'N-noproper', None
        for k in range(n):
            r = qm.mutate(q, k, n)
            if k in qm.fork_points(r, n): continue
            cr = qm.canon(r, n)
            if cr not in seen:
                if qm.is_acyclic(r, n): return 'Y', r
                seen.add(cr); dq.append(r)
                if len(seen) > limit: return '?', None
    return 'N-finite', None

def work(args):
    q, n, limit = args; t0 = time.time()
    tr_, wit = deep2(q, n, limit); B = mat_from_tuple(q, n)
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

if __name__ == '__main__':
    n, W, limit = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    sample = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    procs = int(sys.argv[6]) if len(sys.argv) > 6 else 48
    m = n*(n-1)//2; rnd = random.Random(seed); qs = set()
    if sample:
        while len(qs) < sample:
            q = tuple(rnd.randint(-W, W) for _ in range(m))
            if max(abs(x) for x in q) == W and connected(q, n) and not qm.is_acyclic(q, n): qs.add(qm.canon(q, n))
    else:
        for q in itertools.product(range(-W, W+1), repeat=m):
            if connected(q, n) and not qm.is_acyclic(q, n): qs.add(qm.canon(q, n))
    qs = sorted(qs); print('n', n, 'W', W, 'cyclic connected canonical quivers', len(qs), flush=True)
    summ = {}; tmax = 0; unknown = []
    with Pool(procs) as pool:
        for q, tr_, ans, cls_ok, ansp, same, st, dt in pool.imap_unordered(work, [(q, n, limit) for q in qs], chunksize=1):
            key = (tr_, ans, cls_ok, ansp, same); summ[key] = summ.get(key, 0) + 1; tmax = max(tmax, dt)
            if tr_ == '?': unknown.append((q, ans))
            if ans == 'ERR' or ans == '?' or (tr_ != '?' and ans != tr_[0]) or cls_ok is False or not same or st.get('mixed') or st.get('nocert'):
                print('FLAG', q, 'truth', tr_, 'decide', ans, cls_ok, 'proper', ansp, same, st, dt, flush=True)
    print('SUMMARY n', n, 'W', W, 'tmax', tmax, flush=True)
    for k, v in sorted(summ.items(), key=str): print('  ', k, v)
    print('UNKNOWN-TRUTH', unknown)
