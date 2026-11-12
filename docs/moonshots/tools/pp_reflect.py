"""Seed t fixed (B = mu_w(Q)). For every acyclic seed Q' reachable from Q by sink/source mutations, compute the
orientation of the seed order of t relative to Q'. Compare: set over Q' vs Lambda(B)/~ vs certifying classes."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from tp_classes import classes
from pp_single import orient
from multiprocessing import Pool
def ulabel(Q):
    n = len(Q); return [[1 if i == j else -max(Q[i][j], 0) for j in range(n)] for i in range(n)]
def seed_orient(Q, path):  # orientation of a seed order of t = mu_path(Q) relative to initial seed Q
    n = len(Q); B, C = Q, M.identity(n)
    for k in path: B, C = M.extended_mutate(B, C, k)
    U = ulabel(Q); cols = [[C[i][v] for i in range(n)] for v in range(n)]
    X = [[sum(cols[v][i] * U[i][j] * cols[w][j] for i in range(n) for j in range(n)) for w in range(n)] for v in range(n)]
    rem = set(range(n)); lam = []
    while rem:
        c = [v for v in sorted(rem) if all(X[u][v] == 0 for u in rem if u != v)]
        if not c: return B, None
        lam.append(c[0]); rem.discard(c[0])
    return B, orient(B, lam)
def work(args):
    n, W, L, seed = args; rnd = random.Random(seed)
    while True:
        Q = M.from_upper(tuple(rnd.randint(0, W) for _ in range(n * (n - 1) // 2)), n)
        if M.is_connected(Q): break
    w = [rnd.randrange(n) for _ in range(rnd.randint(2, L))]
    B, o0 = seed_orient(Q, w)
    if M.is_acyclic(B): return None
    # BFS over acyclic seeds reachable by sink/source mutations; path from Q' to t = (reverse of path Q->Q') + w
    seen = set(); queue = [(Q, [])]; S = set(); nQ = 0
    while queue:
        Qp, p = queue.pop(0)
        path = list(reversed(p)) + w
        Bt, C = Qp, M.identity(n)
        for k in path: Bt, C = M.extended_mutate(Bt, C, k)
        key = str(Qp) + str(C)
        if key in seen: continue
        seen.add(key); nQ += 1
        Bt, o = seed_orient(Qp, path); assert Bt == B; S.add(o)
        if len(p) >= 4 * n: continue
        for v in range(n):
            if all(Qp[v][j] >= 0 for j in range(n)) or all(Qp[v][j] <= 0 for j in range(n)):
                queue.append((M.mutate(Qp, v), p + [v]))
    F = {orient(B, lam): lam for lam in classes(B)}
    cert = {k for k, lam in F.items() if M._decide_connected(B, [lam]).answer == 'YES'}
    return n, nQ, len(F), len(S), S <= set(F), len(S & set(F)) == len(F), cert <= S, len(cert)
if __name__ == '__main__':
    jobs = [(n, W, 6, 1000 * n + 10 * W + i) for n, W, cnt in [(3, 3, 60), (4, 2, 80), (4, 3, 60), (5, 1, 40), (5, 2, 30)] for i in range(cnt)]
    agg = {}
    with Pool(12) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            if r is None: continue
            n, nQ, nF, nS, sub, full, certsub, nc = r; a = agg.setdefault(n, [0, 0, 0, 0, 0])
            a[0] += 1; a[1] += sub; a[2] += full; a[3] += certsub; a[4] += (nc == nF)
            if not sub or not certsub: print('NOTE', r, flush=True)
    for n, a in sorted(agg.items()): print('n', n, 'seeds', a[0], 'S subset F', a[1], 'S = F (all classes realised by some acyclic initial seed)', a[2], 'certifying subset S', a[3], 'all classes certify', a[4], flush=True)
