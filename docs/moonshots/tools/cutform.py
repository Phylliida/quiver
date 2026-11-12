import sys, json, itertools
ARGS = __import__("sys").argv[1:]
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from conjP_check import prescribed_ok
from tp_classes import classes
def topo_lin(n, arcs):
    indeg = {v: 0 for v in range(n)}
    for a, b in arcs: indeg[b] += 1
    out = []; rem = set(range(n))
    while rem:
        c = [v for v in sorted(rem) if all(not (a in rem and b == v) for a, b in arcs)]
        if not c: return None
        out.append(c[0]); rem.discard(c[0])
    return out
def cut_classes(B):
    n = len(B); res = {}
    for mask in range(1 << n):
        G = {v for v in range(n) if mask >> v & 1}
        arcs = []
        for u in range(n):
            for v in range(n):
                if B[u][v] > 0: arcs.append((v, u) if (u not in G and v in G) else (u, v))
        lam = topo_lin(n, arcs)
        if lam is None or not prescribed_ok(B, lam): continue
        res.setdefault(tuple(sorted(arcs)), (lam, frozenset(G)))
    return res
if __name__ == '__main__':
    from collections import Counter
    for f in ARGS:
        cnt = Counter()
        for l in open(f):
            rec = json.loads(l); B = M.from_upper(tuple(rec['u'])); n = len(B)
            if len(M.components(B)) > 1 or M.is_acyclic(B): continue
            k = len(classes(B)); c = len(cut_classes(B)); cnt[(n, k, c, rec['answer'])] += 1
        print(f.split('/')[-1], '(n, |Lambda/~|, cut-form classes, answer): count'); [print('   ', k, v) for k, v in sorted(cnt.items())]
