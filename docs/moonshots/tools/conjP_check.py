"""Numerical check of Theorem P (former Conjecture P) on random seeds of acyclic cluster patterns."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M

def gram(C, U0):  # X[v][w] = chi_0(c_v, c_w), c_v = column v of C
    n = len(C); cols = [[C[i][v] for i in range(n)] for v in range(n)]
    return [[sum(cols[v][i] * U0[i][j] * cols[w][j] for i in range(n) for j in range(n)) for w in range(n)] for v in range(n)]

def topo(X):  # a linear order making X upper unitriangular, or None
    n = len(X); rem = set(range(n)); out = []
    while rem:
        c = [v for v in sorted(rem) if all(X[u][v] == 0 for u in rem if u != v)]
        if not c: return None
        out.append(c[0]); rem.discard(c[0])
    return out

def chordless_cycles(B):
    n = len(B); adj = lambda a, b: B[a][b] != 0; out = []
    for k in range(3, n + 1):
        for S in itertools.combinations(range(n), k):
            if any(sum(adj(a, b) for b in S if b != a) != 2 for a in S): continue
            cyc = [S[0]]; prev = None
            while len(cyc) < k:
                nxt = [b for b in S if adj(cyc[-1], b) and b != prev and b not in cyc]
                if not nxt: break
                prev = cyc[-1]; cyc.append(nxt[0])
            if len(cyc) == k and adj(cyc[-1], cyc[0]): out.append(cyc)
    return out

def wind(B, cyc, pos):
    k = len(cyc); w = 0
    for i in range(k):
        a, b = cyc[i], cyc[(i + 1) % k]
        if B[a][b] > 0 and pos[a] > pos[b]: w += 1
        if B[a][b] < 0 and pos[a] < pos[b]: w -= 1
    return w

def prescribed_ok(B, order):
    pos = {v: i for i, v in enumerate(order)}
    for cyc in chordless_cycles(B):
        k = len(cyc); fwd = all(B[cyc[i]][cyc[(i + 1) % k]] > 0 for i in range(k)); bwd = all(B[cyc[i]][cyc[(i + 1) % k]] < 0 for i in range(k))
        target = 1 if fwd else -1 if bwd else 0
        if wind(B, cyc, pos) != target: return False
    return True

def norm(cyc):
    i = cyc.index(0); return tuple(cyc[i:] + cyc[:i])

def wiggle_class(B, order):
    n = len(B); start = norm(list(order)); seen = {start}; st = [start]
    while st:
        o = st.pop()
        for i in range(n):
            a, b = o[i], o[(i + 1) % n]
            if B[a][b] == 0:
                l = list(o); l[i], l[(i + 1) % n] = b, a; t = norm(l)
                if t not in seen: seen.add(t); st.append(t)
    return seen

def vertex_proper(B, o, v):
    n = len(B); pos = {x: i for i, x in enumerate(o)}
    for u in range(n):
        for w in range(n):
            if B[u][v] > 0 and B[v][w] > 0:
                if not ((pos[v] - pos[u]) % n < (pos[w] - pos[u]) % n): return False
    return True

def fn_proper(B, order):
    cls = wiggle_class(B, order)
    return all(any(vertex_proper(B, o, v) for o in cls) for v in range(len(B)))

def naive_proper(B, order):
    return all(vertex_proper(B, order, v) for v in range(len(B)))

def refl(beta, S):
    n = len(beta); Sb = [sum(S[i][j] * beta[j] for j in range(n)) for i in range(n)]
    return [[int(i == j) - beta[i] * Sb[j] for j in range(n)] for i in range(n)]

def main(n, trials, W, L, seed):
    rnd = random.Random(seed); stats = dict(seeds=0, X_tri=0, Xmatch=0, fn_proper=0, wind_ok=0, naive_proper=0, st_orders=0, st_tri=0)
    bad = []
    for _ in range(trials):
        while True:
            B0 = M.from_upper(tuple(rnd.randint(0, W) for _ in range(n * (n - 1) // 2)), n)
            if M.is_connected(B0): break
        U0 = M.companion(B0, list(range(n))); S0 = M.sym(U0); Phi = M.coxeter(U0)
        B, C = B0, M.identity(n)
        for _ in range(rnd.randint(1, L)):
            B, C = M.extended_mutate(B, C, rnd.randrange(n))
        stats['seeds'] += 1
        X = gram(C, U0); sigma = topo(X)
        if sigma is None or any(X[v][v] != 1 for v in range(n)): bad.append(('X not unitriangular', B0, B)); continue
        stats['X_tri'] += 1
        if all(X[w][v] - X[v][w] == B[v][w] for v in range(n) for w in range(n)): stats['Xmatch'] += 1
        else: bad.append(('X^T-X != B', B0, B))
        if fn_proper(B, sigma): stats['fn_proper'] += 1
        else: bad.append(('closure of seed order not FN-proper', B0, B, sigma))
        if prescribed_ok(B, sigma): stats['wind_ok'] += 1
        else: bad.append(('winding numbers wrong', B0, B, sigma))
        if naive_proper(B, sigma): stats['naive_proper'] += 1
        # all positives-first orders with product = Phi: is X unitriangular there?
        cols = [[C[i][v] for i in range(n)] for v in range(n)]; sg = [1 if max(c) > 0 else -1 for c in cols]
        for perm in itertools.permutations(range(n)):
            if any(sg[perm[a]] < sg[perm[a + 1]] for a in range(n - 1)): continue
            P = M.identity(n)
            for v in perm: P = M.mat_mul(P, refl(cols[v], S0))
            if P != Phi: continue
            stats['st_orders'] += 1
            pos = {v: i for i, v in enumerate(perm)}
            if all(X[v][w] == 0 for v in range(n) for w in range(n) if pos[v] > pos[w]): stats['st_tri'] += 1
            else: bad.append(('ST positives-first order not unitriangular', B0, B, perm))
    print('n', n, 'W', W, stats, 'bad', len(bad), flush=True)
    for b in bad[:5]: print('  BAD', b)

if __name__ == '__main__':
    for n, trials, W, L in [(3, 300, 3, 8), (4, 300, 2, 8), (4, 200, 3, 6), (5, 150, 2, 6), (6, 40, 1, 6)]:
        main(n, trials, W, L, seed=n * 1000 + W)
