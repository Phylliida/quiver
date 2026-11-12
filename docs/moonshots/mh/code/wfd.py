"""For exact-distance balls: fraction of non-fork Z at each distance d with wF1' at some closer vertex."""
import sys, os, json
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, is_acyclic
from ball import acyclic_set, bfs
from wf2 import wf2
n, R, limit = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
c = Counter(); ex = {}
for l in open(sys.argv[4]):
    s = tuple(json.loads(l)); S = acyclic_set(s, n)
    while True:
        dist, Rok = bfs(S, n, 2 * R, limit)
        new = [x for x, dx in dist.items() if dx > 0 and is_acyclic(x, n)]
        if not new: break
        for x in new: S |= acyclic_set(x, n)
    Rd = min(R, Rok // 2)
    for Z, dz in dist.items():
        if dz == 0 or dz > Rd: continue
        closer = [k for k in range(n) if dist.get(mutate(Z, k, n)) == dz - 1]
        ok = any(wf2(Z, n, k) for k in closer)
        c[(dz, ok)] += 1
        if not ok and dz not in ex: ex[dz] = (Z, closer)
print(sorted(c.items())); print(ex)
