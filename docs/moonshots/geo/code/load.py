"""Load ballinfo dumps: records (d, B (n x n list), nd (neighbour exact distances; fork neighbours = d+1))."""
import sys, glob


def tri_to_B(t, n):
    B = [[0] * n for _ in range(n)]
    p = 0
    for i in range(n):
        for j in range(i + 1, n):
            B[i][j] = t[p]
            B[j][i] = -t[p]
            p += 1
    return B


def mutate(B, k):
    n = len(B)
    C = [row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                C[i][j] = -B[i][j]
            else:
                a, b = B[i][k], B[k][j]
                if a > 0 and b > 0:
                    C[i][j] = B[i][j] + a * b
                elif a < 0 and b < 0:
                    C[i][j] = B[i][j] - a * b
    return C


def Mx(B):
    return max(abs(x) for row in B for x in row)


def acyclic_on(B, V):
    V = list(V)
    indeg = {v: 0 for v in V}
    for a in V:
        for c in V:
            if B[a][c] > 0:
                indeg[c] += 1
    st = [v for v in V if indeg[v] == 0]
    seen = 0
    while st:
        a = st.pop()
        seen += 1
        for c in V:
            if B[a][c] > 0:
                indeg[c] -= 1
                if indeg[c] == 0:
                    st.append(c)
    return seen == len(V)


def load(paths, n, maxd=None):
    """yield (seedidx, Rdone, d, B, nd) for nodes; nd[k] exact distance of mu_k X (all exact for d<=Rdone)."""
    for path in paths:
        seed = None
        Rdone = None
        with open(path) as f:
            for line in f:
                if line.startswith('S '):
                    w = line.split()
                    seed = int(w[1]); Rdone = int(w[3])
                elif line.startswith('N '):
                    a, b = line[2:].split('|')
                    a = list(map(int, a.split()))
                    d = a[0]
                    if maxd is not None and d > maxd:
                        continue
                    t = a[1:]
                    nd = list(map(int, b.split()))
                    yield (path, seed, Rdone, d, tri_to_B(t, n), nd)
