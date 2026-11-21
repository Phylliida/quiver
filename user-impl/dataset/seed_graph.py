"""Seed graph of a descent graph: noncrossing vertices, joined when a path between them has only
crossing interior vertices. Reports degrees, connectivity, direct NC-NC edges, crossing-path lengths,
whether joined seeds differ by one mutation (signed c-vector check), and seeds along the greedy path."""
import sys, json, itertools, collections
from collections import deque
sys.path.insert(0, '/home/bepis/math/quiver-mutation/user-impl/dataset')
exec(open('/home/bepis/math/quiver-mutation/user-impl/dataset/descent_graph.py').read().split("if __name__ == '__main__':")[0])

def sign_splits(Vs, U):
    n = len(Vs); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    bil = lambda x, y: sum(x[i] * A[i][j] * y[j] for i in range(n) for j in range(n))
    _, clo = precedence(Vs, U); out = []
    for mask in range(1 << n):
        P = [i for i in range(n) if mask >> i & 1]; N = [i for i in range(n) if not mask >> i & 1]
        if any(bil(Vs[a], Vs[b]) > 0 for S in (P, N) for a, b in itertools.combinations(S, 2)): continue
        if any(clo[b][a] for a in P for b in N): continue
        out.append(frozenset(tuple(Vs[i]) if mask >> i & 1 else tuple(-x for x in Vs[i]) for i in range(n)))
    return out

def one_mutation(S1, S2, U):
    """signed c-vector sets S1, S2: is S2 = mu_k(S1) for some k? mutation: c_k -> -c_k, c_j -> c_j + [sgn(c_k) b_kj]_+ c_k
    with b_kj = skew form between c-vectors, here chi(c_k, c_j) - chi(c_j, c_k)."""
    L1 = list(S1); n = len(L1)
    for k in range(n):
        ck = L1[k]; sg = 1 if sum(ck) > 0 else -1   # c-vectors are sign-coherent in Q_Pi coords; use psi-sign proxy below
        new = []
        for j in range(n):
            if j == k: new.append(tuple(-x for x in ck)); continue
            bkj = chi(U, list(ck), list(L1[j])) - chi(U, list(L1[j]), list(ck))
            for sgn in (1, -1):
                pass
            new.append(None)
        # try both sign conventions for the exchange term
        for sgn in (1, -1):
            cand = [tuple(-x for x in ck)]
            for j in range(n):
                if j == k: continue
                bkj = chi(U, list(ck), list(L1[j])) - chi(U, list(L1[j]), list(ck))
                t = max(sgn * bkj, 0)
                cand.append(tuple(L1[j][i] + t * ck[i] for i in range(n)))
            if frozenset(cand) == S2: return True
    return False

def analyze(U, s):
    g = explore(U, s)
    V, marks = g['V'], g['marks']; adj = collections.defaultdict(set)
    for e in g['E']:
        a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    NC = [k for k in V if marks[k][1]]; NCset = set(NC)
    direct = sum(1 for e in g['E'] if all(x in NCset for x in e))
    sg = collections.defaultdict(set); plen = collections.Counter()
    for a in NC:
        dist = {a: 0}; q = deque([a])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in dist: continue
                dist[y] = dist[x] + 1
                if y in NCset: sg[a].add(y); plen[dist[y]] += 1
                else: q.append(y)
    degs = collections.Counter(len(sg[a]) for a in NC)
    # connectivity of seed graph
    comp = {}; ncomp = 0
    for a in NC:
        if a in comp: continue
        ncomp += 1; q = deque([a]); comp[a] = ncomp
        while q:
            x = q.popleft()
            for y in sg[x]:
                if y not in comp: comp[y] = ncomp; q.append(y)
    # mutation check on seed-graph edges (signed versions)
    mut_ok = 0; mut_tot = 0
    for a in NC:
        for b in sg[a]:
            if b < a if False else False: pass
            mut_tot += 1
            Sa = sign_splits(list(map(list, a)), U); Sb = sign_splits(list(map(list, b)), U)
            if any(one_mutation(x, y, U) for x in Sa for y in Sb): mut_ok += 1
    acyc = [k for k in V if marks[k][0]][0]
    # seed-graph distance start -> Pi
    d = {g['start']: 0}; q = deque([g['start']])
    while q:
        x = q.popleft()
        for y in sg[x]:
            if y not in d: d[y] = d[x] + 1; q.append(y)
    return dict(V=len(V), E=len(g['E']), NC=len(NC), direct_nc_edges=direct, crossing_path_lengths=dict(sorted(plen.items())),
                seed_degrees=dict(sorted(degs.items())), seed_components=ncomp, seedgraph_edges_one_mutation='%d/%d' % (mut_ok, mut_tot),
                seed_dist_start_to_Pi=d.get(acyc))

if __name__ == '__main__':
    R = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl')]
    picks = [r for r in R if r['len_shortest'] and 3 <= r['len_shortest'] <= 6][:int(sys.argv[1])]
    for r in picks:
        U = r['U']; n = r['n']; s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
        res = analyze(U, s)
        print('n=%d shortest=%d mutations=%s' % (n, r['len_shortest'], r['mutations']), res, flush=True)
