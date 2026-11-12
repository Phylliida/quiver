"""For YES quivers: which classes of Lambda(B) certify as a single order? and do rotation orbits always meet them?"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from tp_classes import classes
from multiprocessing import Pool
def orient(B, lam):
    n = len(B); pos = {v: i for i, v in enumerate(lam)}
    return tuple(sorted((v, w) for v in range(n) for w in range(n) if B[v][w] and pos[v] < pos[w]))
def work(u):
    B = M.from_upper(tuple(u)); n = len(B)
    if len(M.components(B)) > 1 or M.is_acyclic(B): return None
    cl = classes(B); res = {}
    for lam in cl:
        r = M._decide_connected(B, [lam]); res[orient(B, lam)] = (r.answer == 'YES')
    # rotation orbits: for each class rep, do its rotations meet a certifying class?
    orbit_ok = all(any(res[orient(B, lam[r:] + lam[:r])] for r in range(n)) for lam in cl)
    return u, len(cl), sum(res.values()), orbit_ok
if __name__ == '__main__':
    us = []
    for f in sys.argv[1:]:
        for l in open(f):
            rec = json.loads(l)
            if rec['answer'] == 'YES': us.append(rec['u'])
    tot = allc = orb = 0; dist = {}
    with Pool(12) as pool:
        for r in pool.imap_unordered(work, us, chunksize=1):
            if r is None: continue
            u, k, c, ok = r; tot += 1; allc += (c == k); orb += ok; dist[(k, c)] = dist.get((k, c), 0) + 1
            if not ok: print('ROTATION ORBIT MISSES', u, k, c, flush=True)
    print('YES quivers', tot, 'all classes certify:', allc, 'rotation-orbit property:', orb, 'dist (classes, certifying):', sorted(dist.items()), flush=True)
