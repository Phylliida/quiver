"""Iterative repair of a descent path: replace any window of k consecutive moves by a shortest path
between its end states (bounded BFS), repeat until no window improves. Compare with the BFS optimum."""
import sys, json
from collections import deque
sys.path.insert(0, '/home/bepis/math/quiver-mutation/user-impl/dataset')
exec(open('/home/bepis/math/quiver-mutation/user-impl/dataset/gen_dataset.py').read().split('count, seed, outp')[0])
key = lambda Vs: frozenset(tuple(v) for v in Vs)
def states_of(V0, path):
    S = [[list(v) for v in V0]]
    for m in path: S.append([m['new'] if v == m['old'] else v for v in S[-1]])
    return S
def bounded_bfs(A, Bk, U, ht, maxd):
    """shortest move list from state A to the state with key Bk, of length <= maxd, or None."""
    seen = {key(A): None}; q = deque([(A, 0)])
    while q:
        Vs, d = q.popleft()
        if key(Vs) == Bk:
            path = []; k = key(Vs)
            while seen[k] is not None: m, pk = seen[k]; path.append(m); k = pk
            return list(reversed(path))
        if d == maxd: continue
        for m in moves_from_set(order_of(Vs, U), U, ht):
            W = [m['new'] if v == m['old'] else v for v in Vs]; kw = key(W)
            if kw not in seen: seen[kw] = (m, key(Vs)); q.append((W, d + 1))
    return None
def repair(V0, path, U, ht, k):
    changed = True
    while changed:
        changed = False; S = states_of(V0, path)
        for i in range(len(path)):
            j = min(len(path), i + k)
            sub = bounded_bfs(S[i], key(S[j]), U, ht, j - i - 1)
            if sub is not None and len(sub) < j - i:
                path = path[:i] + sub + path[j:]; changed = True; break
    return path
R = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl')] + \
    [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_long_clean.jsonl')]
res = {k: [0, 0] for k in (2, 3, 4, 5, 6)}
for r in R:
    U = r['U']; n = r['n']; s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
    bv, err = RB.beacon(U, s); ht = lambda v, bv=bv: sum(v[i] * bv[i] for i in range(len(v)))
    g, _ = run_rule(r['start'], U, ht, 'greedy')
    if len(g) == r['len_shortest']: continue
    for k in res:
        p = repair(r['start'], g, U, ht, k)
        res[k][0] += 1; res[k][1] += (len(p) == r['len_shortest'])
        print('instance n=%d greedy %d optimal %d  window k=%d -> %d' % (n, len(g), r['len_shortest'], k, len(p)), flush=True)
print({k: '%d/%d optimal' % (v[1], v[0]) for k, v in res.items()})
