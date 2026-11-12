import sys, json, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from conjP_check import prescribed_ok
def classes(B):
    n = len(B); seen = {}
    for rest in itertools.permutations(range(1, n)):
        o = (0,) + rest
        if not prescribed_ok(B, o): continue
        for r in range(n):
            lam = o[r:] + o[:r]; pos = {v: i for i, v in enumerate(lam)}
            key = tuple(sorted((v, w) for v in range(n) for w in range(n) if B[v][w] and pos[v] < pos[w]))
            seen.setdefault(key, lam)
    return list(seen.values())
from collections import Counter
if __name__ != "__main__": sys.argv = sys.argv[:1]
for f in sys.argv[1:]:
    cnt = Counter(); tot = 0
    for l in open(f):
        rec = json.loads(l); B = M.from_upper(tuple(rec['u']))
        if len(M.components(B)) > 1 or M.is_acyclic(B): continue
        k = len(classes(B)); n = len(B); cnt[(n, k)] += 1; tot += 1
    print(f.split('/')[-1], tot, sorted(cnt.items()))
