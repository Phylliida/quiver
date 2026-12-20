# Seed orders of a fixed quiver B and their wiggle classes (acyclic orientations of the underlying graph K_B).
# A seed order: an order O of B's vertices such that some seed t (BFS from the acyclic E, principal coefficients)
# with B_t = relabelling of B has C^T E C upper unitriangular in O and satisfies the sign condition (paper (2.4)).
# Question: are all classes among the n cuts (up to linear wiggles) of ONE cyclic ordering? How many classes?
import itertools, sys, json
def mut(X, k, n):
    Y = [r[:] for r in X]
    for i in range(len(X)):
        for j in range(n):
            if i == k or j == k: Y[i][j] = -X[i][j]
            else:
                a, b = X[i][k], X[k][j]
                if a > 0 and b > 0: Y[i][j] = X[i][j] + a * b
                elif a < 0 and b < 0: Y[i][j] = X[i][j] - a * b
    return Y
def sgn(v): return 1 if all(x >= 0 for x in v) else -1
def seed_orders(E, B, depth):
    n = len(E)
    B0 = [[E[j][i] - E[i][j] for j in range(n)] for i in range(n)]
    X0 = [r[:] for r in B0] + [[int(i == j) for j in range(n)] for i in range(n)]
    seen = {str(X0)}; frontier = [X0]; allX = [X0]
    for _ in range(depth):
        nf = []
        for X in frontier:
            for k in range(n):
                Y = mut(X, k, n)
                s = str(Y)
                if s not in seen: seen.add(s); nf.append(Y); allX.append(Y)
        frontier = nf
    perms = list(itertools.permutations(range(n)))
    orders = set()
    for X in allX:
        Bt = X[:n]; C = X[n:]
        cols = [[C[i][c] for i in range(n)] for c in range(n)]
        for pi in perms:  # B vertex v <-> seed vertex pi[v]
            if any(Bt[pi[i]][pi[j]] != B[i][j] for i in range(n) for j in range(n)): continue
            gram = [[sum(cols[pi[a]][x] * E[x][y] * cols[pi[b]][y] for x in range(n) for y in range(n)) for b in range(n)] for a in range(n)]
            sg = [sgn(cols[pi[a]]) for a in range(n)]
            for O in perms:
                ok = True
                for p in range(n):
                    for q in range(p + 1, n):
                        a, b = O[p], O[q]
                        if gram[b][a] != 0: ok = False; break
                        if sg[a] == sg[b] and gram[a][b] > 0: ok = False; break
                        if (sg[a], sg[b]) == (-1, 1) and gram[a][b] != 0: ok = False; break
                    if not ok: break
                if ok: orders.add(O)
    return orders
def cls(O, B):  # acyclic orientation of K_B induced by O
    n = len(B); pos = {v: i for i, v in enumerate(O)}
    return frozenset((a, b) for a in range(n) for b in range(n) if B[a][b] != 0 and pos[a] < pos[b])
def cut_classes(sigma, B):
    n = len(sigma); return {cls(tuple(sigma[i:] + sigma[:i]), B) for i in range(n)}
def analyse(E, B, depth, name):
    n = len(B)
    orders = seed_orders(E, B, depth)
    classes = {cls(O, B) for O in orders}
    good = []
    for sigma in itertools.permutations(range(n)):
        if sigma[0] != 0: continue
        if classes <= cut_classes(list(sigma), B): good.append(sigma)
    print(name, 'n=%d' % n, 'seed orders', len(orders), 'classes', len(classes), 'cyclic orders covering all:', good[:4], len(good))
    return classes, good
if __name__ == '__main__':
    # wild acyclic star l1=0, l2=1 -> c=2 -> l3=3, weights 2 (topological order 0,1,2,3)
    def euler(n, arrows):
        E = [[int(i == j) for j in range(n)] for i in range(n)]
        for (i, j, w) in arrows: E[i][j] = -w
        return E
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    E = euler(4, [(0, 2, 2), (1, 2, 2), (2, 3, 2)])
    B = [[E[j][i] - E[i][j] for j in range(4)] for i in range(4)]
    analyse(E, B, depth, 'star acyclic B')
    for ks in [[2], [1, 2], [2, 0, 3], [3, 1, 2, 0]]:
        X = [r[:] for r in B]
        for k in ks: X = mut(X, k, 4)
        analyse(E, X, depth, 'star mu%s' % ks)
    E = euler(3, [(0, 1, 1), (2, 1, 1)])   # A3 path 0->1<-2 (topological 0,2,1 needs upper: relabel)
