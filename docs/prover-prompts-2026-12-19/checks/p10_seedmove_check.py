# Check the step in the prover's L1 argument: if a seed t (initial seed an acyclic E, c-vectors = columns of C) has
# seed order O (positive c-vectors first, C^T E C upper unitriangular, sign condition), then for every k the proper
# mutation mu_k^{s} of (B_t, O), s = sign of c_k, lands in the wiggle class of a seed order of mu_k(t).
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import tup, orient, plus_ok, minus_ok, mut
from p10_check import rand_acyclic
def mutX(X, k, n):
    Y = [r[:] for r in X]
    for i in range(len(X)):
        for j in range(n):
            if i == k or j == k: Y[i][j] = -X[i][j]
            else:
                a, b = X[i][k], X[k][j]
                if a > 0 and b > 0: Y[i][j] = X[i][j] + a * b
                elif a < 0 and b < 0: Y[i][j] = X[i][j] - a * b
    return Y
def seed_classes(E, X, n):
    C = X[n:]; cols = [[C[i][c] for i in range(n)] for c in range(n)]
    sg = [1 if all(x >= 0 for x in v) else -1 for v in cols]
    G = [[sum(cols[a][x] * E[x][y] * cols[b][y] for x in range(n) for y in range(n)) for b in range(n)] for a in range(n)]
    out = set()
    for O in itertools.permutations(range(n)):
        ok = True
        for p in range(n):
            for q in range(p + 1, n):
                a, b = O[p], O[q]
                if G[b][a] != 0 or (sg[a] == sg[b] and G[a][b] > 0) or ((sg[a], sg[b]) == (-1, 1) and G[a][b] != 0): ok = False; break
            if not ok: break
        if ok: out.add(orient(X[:n], O))
    return out, sg
def mu_sign(B, O, k, s):
    res = set()
    n = len(B)
    for O2 in itertools.permutations(range(n)):
        if orient(B, O2) != orient(B, O): continue
        j = plus_ok(B, list(O2), k) if s > 0 else minus_ok(B, list(O2), k)
        if j is None: continue
        L = [v for v in O2 if v != k]
        q = (L.index(j) + 1 if j != k else O2.index(k)) if s > 0 else (L.index(j) if j != k else O2.index(k))
        L.insert(q, k); res.add(orient(mut(B, k), L))
    return res
if __name__ == "__main__":
    seed, cnt, n, depth = map(int, sys.argv[1:5]); rng = random.Random(seed); st = {'steps': 0, 'ok': 0, 'bad': 0}
    for _ in range(cnt):
        B0 = rand_acyclic(rng, n)
        # Euler matrix in a topological order (labels kept)
        E = [[1 if i == j else (-B0[i][j] if B0[i][j] > 0 else 0) for j in range(n)] for i in range(n)]
        X = [r[:] for r in B0] + [[int(i == j) for j in range(n)] for i in range(n)]
        for _ in range(depth):
            k = rng.randrange(n); cls, sg = seed_classes(E, X, n); X2 = mutX(X, k, n); cls2, _ = seed_classes(E, X2, n)
            B = [list(r) for r in X[:n]]
            for a in cls:
                O = next(O for O in itertools.permutations(range(n)) if orient(B, O) == a)
                st['steps'] += 1
                if mu_sign(B, O, k, sg[k]) & cls2: st['ok'] += 1
                else: st['bad'] += 1; print('BAD', B, sorted(a), k, sg[k], flush=True)
            X = X2
    print(seed, n, depth, st)
