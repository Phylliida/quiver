"""T3c: rank-n test of decide() against forkless-BFS ground truth. usage: e19_T3c.py n W [sample] [seed] [procs]"""
import sys, itertools, random, time
sys.path.insert(0, 'src')
from e19_decide import *
from multiprocessing import Pool

def bad_triangle(q, n):
    """does q contain a mutation-cyclic rank-3 full subquiver (Beineke-Bruestle-Hille)?"""
    M = qm.mat(q, n)
    for a, b, c in itertools.combinations(range(n), 3):
        x, y, z = M[a][b], M[b][c], M[c][a]
        if (x > 0 and y > 0 and z > 0) or (x < 0 and y < 0 and z < 0):
            x, y, z = abs(x), abs(y), abs(z)
            if min(x, y, z) >= 2 and x*x + y*y + z*z - x*y*z <= 4: return True
    return False

def truth2(q, n, limit=4000):
    """ground truth: 'Y' + acyclic quiver found; 'N' (finite forkless part without acyclic quiver, or a quiver in the class contains a
    mutation-cyclic triangle -- mutation-acyclicity is hereditary); '?'."""
    from collections import deque
    q0 = tuple(q)
    if qm.is_acyclic(q0, n): return 'Y', q0
    if bad_triangle(q0, n): return 'N', 'tri0'
    seen = {qm.canon(q0, n)}; dq = deque([q0])
    while dq:
        q = dq.popleft()
        for k in range(n):
            r = qm.mutate(q, k, n)
            if k in qm.fork_points(r, n): continue
            cr = qm.canon(r, n)
            if cr not in seen:
                if qm.is_acyclic(r, n): return 'Y', r
                if bad_triangle(r, n): return 'N', 'tri'
                seen.add(cr); dq.append(r)
                if len(seen) > limit: return '?', None
    return 'N', len(seen)

def work(args):
    q, n = args; t0 = time.time()
    tr_, wit = truth2(q, n)
    try:
        ans, cl, stt = decide(mat_from_tuple(q, n))
    except Exception as e:
        return (q, tr_, 'ERR', repr(e), {}, 0)
    cls_ok = None
    if tr_ == 'Y' and ans == 'Y':
        cls_ok = (set(cl.keys()) == {refl_class(mat_from_tuple(wit, n))}) if cl else 'fallback'
    return (q, tr_ + (str(wit) if tr_ == 'N' and isinstance(wit, str) else ''), ans, cls_ok, stt, round(time.time() - t0, 2))

def connected(q, n):
    B = mat_from_tuple(q, n); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if B[i][j] and j not in seen: seen.add(j); st.append(j)
    return len(seen) == n

if __name__ == '__main__':
    n, W = int(sys.argv[1]), int(sys.argv[2])
    sample = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    procs = int(sys.argv[5]) if len(sys.argv) > 5 else 48
    m = n*(n-1)//2; rnd = random.Random(seed); qs = set()
    if sample:
        while len(qs) < sample:
            q = tuple(rnd.randint(-W, W) for _ in range(m))
            if max(abs(x) for x in q) == W and connected(q, n) and not qm.is_acyclic(q, n): qs.add(qm.canon(q, n))
    else:
        for q in itertools.product(range(-W, W+1), repeat=m):
            if connected(q, n) and not qm.is_acyclic(q, n): qs.add(qm.canon(q, n))
    qs = sorted(qs); print('n', n, 'W', W, 'cyclic connected canonical quivers', len(qs), flush=True)
    summ = {}; tmax = 0
    with Pool(procs) as pool:
        for q, tr_, ans, cls_ok, stt, dt in pool.imap_unordered(work, [(q, n) for q in qs], chunksize=1):
            key = (tr_, ans, cls_ok); summ[key] = summ.get(key, 0) + 1; tmax = max(tmax, dt)
            if ans == 'ERR' or tr_[0] == '?' or (tr_[0] in 'YN' and ans != tr_[0]) or cls_ok is False or stt.get('mixed'):
                print('FLAG', q, 'truth', tr_, 'decide', ans, cls_ok, stt, dt, flush=True)
    print('SUMMARY n', n, 'W', W, 'tmax', tmax, sorted(summ.items(), key=str), flush=True)
