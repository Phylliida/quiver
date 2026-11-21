"""Systematic survey of rank-3 blocks: for each Gram (a,b,c) in [-w,w]^3 and several random algebraic
functionals, run greedy to a cap and a DFS (any-step) longest-branch search. Report Gram types with
deep runs."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt
mp.dps = 40
w = int(sys.argv[1]); M = int(sys.argv[2]); rng = random.Random(7)
def dfs_longest(G, h, depth, cap):
    n = 3; best = 0; nodes = 0
    stack = [([[int(i == j) for j in range(n)] for i in range(n)], 0)]
    ht = lambda v: sum(h[k] * v[k] for k in range(n))
    tol = mpf(10) ** (-25)
    while stack:
        V, d = stack.pop(); nodes += 1
        if nodes > cap: return best, 'cap'
        best = max(best, d)
        if d >= depth: return best, 'deep'
        V = [[-x for x in v] if ht(v) < 0 else v for v in V]
        Gm = [[tt.chi(G, V[a], V[b]) for b in range(n)] for a in range(n)]
        R = tt.prec_matrix(Gm); hh = [ht(v) for v in V]
        for mv in tt.moves(Gm, hh, R, tol):
            stack.append((tt.apply_move([list(v) for v in V], Gm, R, mv, ht), d + 1))
    return best, 'done'
res = {}
for a, b, c in itertools.product(range(-w, w + 1), repeat=3):
    G = [[1, a, b], [0, 1, c], [0, 0, 1]]
    for t in range(M):
        coef = [(rng.randint(1, 20), rng.randint(-9, 9), rng.randint(-9, 9)) for i in range(3)]
        h = [x + y * sqrt(2) + z * sqrt(3) for x, y, z in coef]
        if min(h) <= 0: h = [abs(x) + mpf(1) / 7 for x in h]
        r1 = tt.descent(G, h, max_steps=3000)
        r2 = dfs_longest(G, h, 150, 20000)
        key = (a, b, c)
        cur = res.get(key, [0, 0, 0])
        cur[0] = max(cur[0], r1[2]); cur[1] = max(cur[1], r2[0]); cur[2] += (r2[1] != 'done')
        res[key] = cur
for key, v in sorted(res.items(), key=lambda kv: -kv[1][1]):
    if v[1] >= 40 or v[0] >= 40: print(key, 'greedy max', v[0], 'dfs longest', v[1], 'non-done', v[2])
print('done')
