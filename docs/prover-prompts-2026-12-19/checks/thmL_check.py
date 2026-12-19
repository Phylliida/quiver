# Sanity check for Theorem L (prompt P9): for B mutation-acyclic with PSD symmetrization, some acyclic Q' = mu_ks(B)
# has: C := c-vector matrix of the seed B w.r.t. initial Q' (mutate (Q'; I) along reversed ks) with a row of C^{-1} >= 0.
# Also checks the leaf lemma: if row v of C^{-1} = r >= 0, then attaching w with arrows w->i of multiplicity 3 r_i to Q'
# and mutating along reversed ks gives B with leaf w->v (3 arrows) exactly.
import random, sys, itertools
from fractions import Fraction
def mut(X, k, n):
    m = len(X); Y = [row[:] for row in X]
    for i in range(m):
        for j in range(n):
            if i == k or j == k: Y[i][j] = -X[i][j]
            else:
                a, b = X[i][k], X[k][j]
                if a > 0 and b > 0: Y[i][j] = X[i][j] + a * b
                elif a < 0 and b < 0: Y[i][j] = X[i][j] - a * b
    return Y
def acyclic(B):
    n = len(B); indeg = [sum(1 for i in range(n) if B[i][j] > 0) for j in range(n)]; seen = 0
    st = [j for j in range(n) if indeg[j] == 0]
    while st:
        i = st.pop(); seen += 1
        for j in range(n):
            if B[i][j] > 0:
                indeg[j] -= 1
                if indeg[j] == 0: st.append(j)
    return seen == n
def inv(C):
    n = len(C); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(C)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [[int(x) for x in r[n:]] for r in A]
TYPES = {  # undirected edges with weights (Dynkin / affine)
 'A4': [(0,1,1),(1,2,1),(2,3,1)], 'D4': [(0,1,1),(0,2,1),(0,3,1)], 'D5': [(0,1,1),(1,2,1),(2,3,1),(2,4,1)],
 'A2~': [(0,1,1),(1,2,1),(0,2,1)], 'A3~': [(0,1,1),(1,2,1),(2,3,1),(0,3,1)], 'D4~': [(0,1,1),(0,2,1),(0,3,1),(0,4,1)],
 'Kron': [(0,1,2)], 'E6': [(0,1,1),(1,2,1),(2,3,1),(3,4,1),(2,5,1)]}
rng = random.Random(int(sys.argv[1])); stats = {}
for trial in range(int(sys.argv[2])):
    name = rng.choice(list(TYPES)); E = TYPES[name]; n = 1 + max(max(a, b) for a, b, _ in E)
    while True:  # random acyclic orientation
        perm = list(range(n)); rng.shuffle(perm); pos = {v: i for i, v in enumerate(perm)}
        Q = [[0]*n for _ in range(n)]
        for a, b, w in E:
            if pos[a] < pos[b]: Q[a][b], Q[b][a] = w, -w
            else: Q[b][a], Q[a][b] = w, -w
        if acyclic(Q): break
    B = Q
    for _ in range(rng.randint(1, 8)): B = mut(B, rng.randrange(n), n)
    # BFS from B to acyclic quivers, depth <= 7
    found = False; frontier = [([], B)]; seenM = {str(B)}
    for depth in range(8):
        for ks, M in frontier:
            if acyclic(M):
                X = [r[:] for r in M] + [[int(i == j) for j in range(n)] for i in range(n)]
                for k in reversed(ks): X = mut(X, k, n)
                assert [r[:] for r in X[:n]] == B
                C = [r[:] for r in X[n:]]; Ci = inv(C)
                for v in range(n):
                    if all(x >= 0 for x in Ci[v]):
                        r = Ci[v]
                        # leaf check: Qhat = M + w (index n) with arrows w -> i mult 3 r_i
                        Qh = [M[i][:] + [-3 * r[i]] for i in range(n)] + [[3 * r[j] for j in range(n)] + [0]]
                        for k in reversed(ks): Qh = mut(Qh, k, n + 1)
                        assert [Qh[i][:n] for i in range(n)] == B, 'top'
                        assert Qh[n][:n] == [3 * int(j == v) for j in range(n)], ('leaf row', Qh[n], v, r)
                        unit = sorted(r) == [0]*(n-1) + [1]; stats.setdefault("unit_rows", [0, 0]); stats["unit_rows"][0] += 1; stats["unit_rows"][1] += unit
                        found = True; break
            if found: break
        if found: break
        nf = []
        for ks, M in frontier:
            for k in range(n):
                if ks and ks[-1] == k: continue
                M2 = mut(M, k, n)
                if str(M2) not in seenM: seenM.add(str(M2)); nf.append((ks + [k], M2))
        frontier = nf
    stats.setdefault(name, [0, 0]); stats[name][0] += 1; stats[name][1] += found
print(stats)
