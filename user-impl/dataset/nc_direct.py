"""Seeds (ST-noncrossing vertices) joined by DIRECT edges (one adjacent reflection) in the descent
graph: degrees, components, whether start and Pi are joined by a path through seeds only (that path
is then a sequence of mutations from B's seed to the acyclic seed), and a mutation check per edge."""
import sys, json, collections
from collections import deque
sys.path.insert(0, '/home/bepis/math/quiver-mutation/user-impl/dataset')
exec(open('/home/bepis/math/quiver-mutation/user-impl/dataset/seed_graph.py').read().split("\nif __name__ == '__main__':")[0])
R = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl')]
picks = [r for r in R if r['len_shortest'] and 2 <= r['len_shortest'] <= 7][:int(sys.argv[1])]
for r in picks:
    U = r['U']; n = r['n']; s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
    g = explore(U, s, maxv=40000)
    if g is None: print('n=%d too big' % n, flush=True); continue
    V, marks = g['V'], g['marks']; NC = {k for k in V if marks[k][1]}
    adj = collections.defaultdict(set); dedges = []
    for e in g['E']:
        a, b = tuple(e)
        if a in NC and b in NC: adj[a].add(b); adj[b].add(a); dedges.append((a, b))
    comp = {}; nc_ = 0
    for a in NC:
        if a in comp: continue
        nc_ += 1; q = deque([a]); comp[a] = nc_
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in comp: comp[y] = nc_; q.append(y)
    Pi = [k for k in V if marks[k][0]][0]; st = g['start']
    d = {st: 0}; q = deque([st])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in d: d[y] = d[x] + 1; q.append(y)
    mut = sum(1 for a, b in dedges if any(one_mutation(x, y, U) or one_mutation(y, x, U)
                                           for x in sign_splits(list(map(list, a)), U) for y in sign_splits(list(map(list, b)), U)))
    degs = collections.Counter(len(adj[a]) for a in NC)
    print('n=%d mutations=%s shortest=%d | V %d, seeds %d, direct seed edges %d (of which one mutation: %d), max seed degree %d (n=%d), components %d, start-Pi through seeds only: %s'
          % (n, r['mutations'], r['len_shortest'], len(V), len(NC), len(dedges), mut, max(degs) if degs else 0, n, nc_, ('distance %d' % d[Pi]) if Pi in d else 'NO'), flush=True)
