"""Descent graph of a mutation-acyclic instance (fixed U, s).
Vertices: states (sets of vectors with unitriangular chi-Gram in some order; sign-normalized so every
vector has positive height) reachable from the start (+-e_i) by adjacent Hurwitz moves in EITHER
direction, with total height (energy) <= that of the start. Edges: one adjacent reflection.
Marks: acyclic (obtuse Gram) and Speyer-Thomas noncrossing (some sign split P|N: same-side pairs have
symmetric pairing <= 0 and no N-vector precedes a P-vector)."""
import sys, json, itertools
from collections import deque
sys.path.insert(0, '/home/bepis/math/quiver-mutation/user-impl/dataset')
exec(open('/home/bepis/math/quiver-mutation/user-impl/dataset/gen_dataset.py').read().split('count, seed, outp')[0])
key = lambda Vs: frozenset(tuple(v) for v in Vs)

def precedence(Vs, U):
    n = len(Vs); rel = [[i != j and chi(U, Vs[i], Vs[j]) != 0 for j in range(n)] for i in range(n)]
    clo = [row[:] for row in rel]
    for k in range(n):
        for i in range(n):
            if clo[i][k]:
                for j in range(n):
                    if clo[k][j]: clo[i][j] = True
    return rel, clo

def all_moves(Vs, U, ht):
    n = len(Vs); rel, clo = precedence(Vs, U); out = []
    for i in range(n):
        for j in range(n):
            if not rel[i][j] or any(clo[i][r] and clo[r][j] for r in range(n)): continue
            al = chi(U, Vs[i], Vs[j]); x, y = Vs[i], Vs[j]
            for moved, piv in ((y, x), (x, y)):
                r = [moved[k] - al * piv[k] for k in range(n)]
                h = ht(r)
                if abs(h) < TOL: continue
                v = [-t for t in r] if h < 0 else r
                out.append([v if w == moved else w for w in Vs])
    return out

def acyclic(Vs, U):
    rel, _ = precedence(Vs, U)
    return all(chi(U, Vs[i], Vs[j]) <= 0 for i in range(len(Vs)) for j in range(len(Vs)) if rel[i][j])

def noncrossing(Vs, U):
    n = len(Vs); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    bil = lambda x, y: sum(x[i] * A[i][j] * y[j] for i in range(n) for j in range(n))
    _, clo = precedence(Vs, U)
    for mask in range(1 << n):
        P = [i for i in range(n) if mask >> i & 1]; N = [i for i in range(n) if not mask >> i & 1]
        if any(bil(Vs[a], Vs[b]) > 0 for S in (P, N) for a, b in itertools.combinations(S, 2)): continue
        if any(clo[b][a] for a in P for b in N): continue
        return True
    return False

def explore(U, s, maxv=100000):
    n = len(U); bv, err = RB.beacon(U, s); ht = lambda v: sum(v[k] * bv[k] for k in range(n))
    V0 = [[int(i == j) for j in range(n)] for i in range(n)]; V0 = [[-x for x in v] if ht(v) < 0 else v for v in V0]
    E0 = sum(ht(v) for v in V0) + TOL
    seen = {key(V0): V0}; edges = set(); q = deque([V0])
    while q:
        Vs = q.popleft()
        for W in all_moves(Vs, U, ht):
            if sum(ht(v) for v in W) > E0: continue
            kw = key(W)
            if kw == key(Vs): continue
            edges.add(frozenset((key(Vs), kw)))
            if kw not in seen:
                seen[kw] = W; q.append(W)
                if len(seen) > maxv: return None
    E = {k: float(sum(ht(list(v)) for v in k)) for k in seen}
    marks = {k: (acyclic(list(map(list, k)), U), noncrossing(list(map(list, k)), U)) for k in seen}
    return dict(start=key(V0), V=seen, E=edges, energy=E, marks=marks, n=n)

if __name__ == '__main__':
    R = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl')]
    picks = [r for r in R if r['len_shortest'] and r['len_shortest'] >= int(sys.argv[1])][:int(sys.argv[2])]
    for r in picks:
        U = r['U']; n = r['n']; s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
        g = explore(U, s)
        if g is None: print('too big'); continue
        ac = [k for k, m in g['marks'].items() if m[0]]; nc = [k for k, m in g['marks'].items() if m[1]]
        print('n=%d B=%s order=%s shortest=%d: vertices %d, edges %d, acyclic %d, noncrossing %d, start noncrossing %s, acyclic is noncrossing %s'
              % (n, r['B'], r['order'], r['len_shortest'], len(g['V']), len(g['E']), len(ac), len(nc), g['marks'][g['start']][1], all(g['marks'][k][1] for k in ac)), flush=True)
