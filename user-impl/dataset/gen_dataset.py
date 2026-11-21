"""Dataset of mutation-acyclic quivers with adjacent-descent sequences to an acyclic (obtuse) basis.

For each instance: a random connected wild acyclic quiver Q0 (rank n), a random mutation sequence
giving B (mutation-acyclic by construction), SELECT's order sigma (totally proper order + Perron rule
+ sign test), U = companion(B, sigma), the beacon psi at the user's algebraic s = 2^(1/(2(n+1))), and:
  * the first-found run (user's adj.sage rule) and the greedy run (largest decrease), move by move;
  * the SHORTEST descent sequence, by breadth-first search over all admissible adjacent moves
    (states = sets of vectors, which determine the order up to wiggles);
  * the final Gram matrix, the acyclic quiver it defines, and the certificate exponent m.
Each move: {kind: 'sigma' (replace the later vector y by +-(y - a x), placed before x) or 'sigma_inv'
(replace the earlier x by +-(x - a y), placed after y), pivot, old, new, alpha, h_old, h_new}.
Usage: python3 gen_dataset.py COUNT SEED OUT.jsonl [MINMUT MAXMUT]"""
import sys, json, random, itertools
from collections import deque
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import mutation_acyclic as M
import user_v2_sim as S
import robust_beacon as RB
from mpmath import mp, mpf
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read().split('rank, count, seed, W')[0].split('import user_v2_sim as S')[1])
mp.dps = 80
TOL = mpf(10) ** -60

def chi(U, x, y): return sum(x[i] * U[i][j] * y[j] for i in range(len(U)) for j in range(len(U)))

def moves_from_set(Vs, U, ht):
    """all admissible adjacent moves from a state given as a list of vectors (any order)."""
    n = len(Vs); out = []
    rel = [[i != j and chi(U, Vs[i], Vs[j]) != 0 for j in range(n)] for i in range(n)]
    clo = [row[:] for row in rel]
    for k in range(n):
        for i in range(n):
            if clo[i][k]:
                for j in range(n):
                    if clo[k][j]: clo[i][j] = True
    for i in range(n):
        for j in range(n):
            if not rel[i][j] or any(clo[i][r] and clo[r][j] for r in range(n)): continue   # i before j, wiggle-adjacent
            al = chi(U, Vs[i], Vs[j])
            if al <= 0: continue
            x, y = Vs[i], Vs[j]
            for kind, moved, piv, idx in (('sigma', y, x, j), ('sigma_inv', x, y, i)):
                r = [moved[k] - al * piv[k] for k in range(n)]
                if abs(ht(r)) < ht(moved) - TOL:
                    v = [-t for t in r] if ht(r) < 0 else r
                    out.append(dict(kind=kind, pivot=list(piv), old=list(moved), new=v, alpha=int(al),
                                    h_old=float(ht(moved)), h_new=float(ht(v)), idx=idx))
    return out

def order_of(Vs, U):
    n = len(Vs); rem = list(range(n)); order = []
    while rem:
        for v in rem:
            if all(not (u != v and chi(U, Vs[u], Vs[v]) != 0) for u in rem): order.append(v); rem.remove(v); break
    return [Vs[i] for i in order]

def run_rule(V0, U, ht, rule, cap=5000):
    Vs = [list(v) for v in V0]; seq = []
    for _ in range(cap):
        ms = moves_from_set(order_of(Vs, U), U, ht)
        if not ms: break
        if rule == 'greedy': m = max(ms, key=lambda m: m['h_old'] - m['h_new'])
        else: m = ms[0]   # first in (earlier, later) scan of the topological order
        Vs = [m['new'] if v == m['old'] else v for v in Vs]; seq.append({k: m[k] for k in m if k != 'idx'})
    return seq, Vs

def bfs_shortest(V0, U, ht, maxstates=200000):
    key = lambda Vs: frozenset(tuple(v) for v in Vs)
    start = [list(v) for v in V0]; seen = {key(start): None}; q = deque([start]); par = {}
    while q:
        Vs = q.popleft(); ms = moves_from_set(order_of(Vs, U), U, ht)
        if not ms:
            path = []; k = key(Vs)
            while seen[k] is not None: m, pk = seen[k]; path.append(m); k = pk
            return list(reversed(path)), Vs, len(seen)
        for m in ms:
            W = [m['new'] if v == m['old'] else v for v in Vs]; kw = key(W)
            if kw not in seen:
                seen[kw] = ({k2: m[k2] for k2 in m if k2 != 'idx'}, key(Vs)); q.append(W)
                if len(seen) > maxstates: return None, None, len(seen)
    return None, None, len(seen)

def certify(U, Vs, mmax=40):
    import sympy
    n = len(U); c = sympy.Matrix(U).inv() * sympy.Matrix(U).T * -1; Gi = sympy.Matrix(Vs).inv()
    for m in [0] + [k * t for k in range(1, mmax + 1) for t in (1, -1)]:
        Cm = (c ** m).T * Gi; eps = []
        for k in range(n):
            row = list(Cm.row(k))
            if all(x >= 0 for x in row) and any(row): eps.append(1)
            elif all(x <= 0 for x in row) and any(row): eps.append(-1)
            else: eps = None; break
        if eps is None: continue
        if S.st_ok(U, eps) is None or S.st_ok(U, [-e for e in eps]) is None: return m
    return None

count, seed, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; rng = random.Random(seed); done = 0
LMIN, LMAX = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (1, 8)
with open(outp, 'w') as f:
    while done < count:
        n = rng.choice([3, 3, 4, 4, 5]); W = rng.choice([2, 3, 4, 5])
        Q0 = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n): x = rng.randint(0, W); Q0[i][j] = x; Q0[j][i] = -x
        if not M.is_connected(Q0): continue
        ks = [rng.randrange(n) for _ in range(rng.randint(LMIN, LMAX))]; B = [row[:] for row in Q0]
        for k in ks: B = M.mutate(B, k)
        try: order, why = selected_order(B)
        except Exception: continue
        if order is None: continue
        U = S.companion(B, list(order)); s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
        bv, err = RB.beacon(U, s)
        if err: continue
        ht = lambda v: sum(v[k] * bv[k] for k in range(n))
        V0 = [[int(i == j) for j in range(n)] for i in range(n)]; V0 = [[-x for x in v] if ht(v) < 0 else v for v in V0]
        ff, Vff = run_rule(V0, U, ht, 'first'); gr, Vgr = run_rule(V0, U, ht, 'greedy')
        sp, Vsp, nst = bfs_shortest(V0, U, ht)
        Vend = order_of(Vff, U); G = [[chi(U, a, b) for b in Vend] for a in Vend]
        obtuse = all(G[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
        rec = dict(n=n, Q0=Q0, mutations=ks, B=B, order=list(order), U=U, s=f'2^(1/{2*(n+1)})', beacon=[float(x) for x in bv],
                   start=V0, first_found=ff, greedy=gr, shortest=sp, bfs_states=nst,
                   len_first=len(ff), len_greedy=len(gr), len_shortest=(len(sp) if sp is not None else None),
                   same_end=(sorted(map(tuple, Vff)) == sorted(map(tuple, Vgr))), end=Vend, end_gram=G, obtuse=obtuse,
                   acyclic_quiver=[[G[a][b] - G[b][a] for b in range(n)] for a in range(n)] if obtuse else None,
                   certify_m=certify(U, Vend) if obtuse else None)
        f.write(json.dumps(rec) + '\n'); f.flush(); done += 1
print('wrote', done, 'instances to', outp)
