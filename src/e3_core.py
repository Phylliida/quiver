import sys, itertools, time
sys.path.insert(0, 'src')
from qm import *
from cells import finite_type
n = int(sys.argv[1]); R = int(sys.argv[2]); caps = [int(x) for x in sys.argv[3].split(',')]
N = n * (n - 1) // 2
def explore(c, cap, limit=300000):
    seen = {c}; st = [c]; adj = {}
    while st:
        x = st.pop()
        nb = set()
        for k in range(n):
            y = canon(mutate(x, k, n), n)
            if height(y) <= cap:
                nb.add(y)
                if y not in seen:
                    seen.add(y); st.append(y)
        nb.discard(x)
        adj[x] = nb
        if len(seen) > limit: return None
    return adj
def two_core(adj):
    deg = {x: len(nb) for x, nb in adj.items()}
    alive = set(adj); st = [x for x in adj if deg[x] <= 1]
    while st:
        x = st.pop()
        if x not in alive: continue
        alive.discard(x)
        for y in adj[x]:
            if y in alive:
                deg[y] -= 1
                if deg[y] <= 1: st.append(y)
    return alive
if __name__ != "__main__": raise SystemExit
seen_global = set(); rows = []
for q in itertools.product(range(-R, R + 1), repeat=N):
    c = canon(q, n)
    if c != q or c in seen_global: continue
    M = mat(c, n); comp = {0}; st = [0]
    while st:
        v = st.pop()
        for w in range(n):
            if M[v][w] != 0 and w not in comp: comp.add(w); st.append(w)
    if len(comp) < n or finite_type(c, n): continue
    res = []
    for cap in caps:
        adj = explore(c, cap)
        if adj is None: res.append((-1, -1, -1)); continue
        core = two_core(adj)
        nf = sum(1 for x in adj if not fork_points(x, n))
        res.append((len(adj), nf, len(core)))
        seen_global.update(adj.keys())
    m = min(adj, key=lambda x: (height(x), x)) if adj else c
    rows.append((m, res))
print('n', n, 'R', R, 'caps', caps, 'classes', len(rows))
grow = [r for r in rows if r[1][-1][2] > r[1][0][2]]
print('classes whose 2-core grows with cap:', len(grow))
for m, res in sorted(rows, key=lambda r: -r[1][-1][2])[:40]:
    print(m, ' '.join('%d/%d/%d' % t for t in res))
import collections
print('final core size histogram', sorted(collections.Counter(r[1][-1][2] for r in rows).items()))
