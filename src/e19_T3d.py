"""T3d: deeper ground truth for quivers where truth2 says '?': BFS with criteria acyclic (Y), mutation-cyclic triangle (N),
no proper cyclic ordering (N, by Neville's theorem mutation-acyclic => totally proper). usage: e19_T3d.py n W limit [procs]"""
import sys, itertools, time
sys.path.insert(0, 'src')
import qm
from coq import proper_orders
from e19_T3c import bad_triangle, connected
from multiprocessing import Pool
from collections import deque

def deep(args):
    q0, n, limit = args; q0 = tuple(q0)
    if qm.is_acyclic(q0, n): return q0, 'Y', 0, 0
    seen = {qm.canon(q0, n)}; dq = deque([(q0, 0)])
    while dq:
        q, d = dq.popleft()
        if bad_triangle(q, n): return q0, 'N-tri', d, len(seen)
        if not proper_orders(q, n): return q0, 'N-noproper', d, len(seen)
        for k in range(n):
            r = qm.mutate(q, k, n)
            if k in qm.fork_points(r, n): continue
            cr = qm.canon(r, n)
            if cr not in seen:
                if qm.is_acyclic(r, n): return q0, 'Y', d+1, len(seen)
                seen.add(cr); dq.append((r, d+1))
                if len(seen) > limit: return q0, '?', d, len(seen)
    return q0, 'N-finite', -1, len(seen)

if __name__ == '__main__':
    n, W, limit = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    m = n*(n-1)//2; qs = set()
    for q in itertools.product(range(-W, W+1), repeat=m):
        if connected(q, n) and not qm.is_acyclic(q, n): qs.add(qm.canon(q, n))
    qs = sorted(qs); summ = {}; unk = []
    with Pool(procs) as pool:
        for q, res, d, sz in pool.imap_unordered(deep, [(q, n, limit) for q in qs], chunksize=1):
            summ[res] = summ.get(res, 0) + 1
            if res == '?': unk.append(q)
            if res.startswith('N-') and d >= 3: print('deepN', q, res, 'depth', d, 'seen', sz, flush=True)
    print('SUMMARY', n, W, limit, sorted(summ.items()), flush=True)
    print('UNKNOWN', sorted(unk), flush=True)
