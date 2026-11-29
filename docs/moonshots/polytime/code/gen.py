"""Instance generators for numbers games (A, p, h, H): random symmetric GCMs of all signatures, planted affine
sub-diagrams of every simply-laced affine type, Lorentzian, >= 2 negative eigenvalues."""
import random
from reduce import inertia


def is_connected(A):
    r = len(A)
    seen = {0}
    st = [0]
    while st:
        i = st.pop()
        for j in range(r):
            if A[i][j] and j not in seen:
                seen.add(j)
                st.append(j)
    return len(seen) == r


def random_gcm(r, entries, rng, connected=True):
    while True:
        A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
        for i in range(r):
            for j in range(i + 1, r):
                e = rng.choice(entries)
                A[i][j] = A[j][i] = -e
        if not connected or is_connected(A):
            return A


def affine_edges(kind, k):
    """edge list of an affine diagram on nodes 0..size-1; returns (size, edges with weights)."""
    if kind == 'A1t':
        return 2, [(0, 1, 2)]
    if kind == 'At':                      # A~k, k >= 2: cycle of k+1 nodes
        return k + 1, [(i, (i + 1) % (k + 1), 1) for i in range(k + 1)]
    if kind == 'Dt':                      # D~k, k >= 4: k+1 nodes
        if k == 4:
            return 5, [(0, i, 1) for i in range(1, 5)]
        # path 0 - 1 - ... - (k-2), leaves k-1, k at node 0? use: centre path c_0..c_{k-4}, leaves
        path = list(range(k - 3))            # k-3 path nodes
        e = [(path[i], path[i + 1], 1) for i in range(len(path) - 1)]
        a, b, c, d = k - 3, k - 2, k - 1, k
        e += [(path[0], a, 1), (path[0], b, 1), (path[-1], c, 1), (path[-1], d, 1)]
        return k + 1, e
    if kind == 'E6t':
        return 7, [(0, 1, 1), (1, 2, 1), (0, 3, 1), (3, 4, 1), (0, 5, 1), (5, 6, 1)]
    if kind == 'E7t':
        return 8, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1), (5, 6, 1), (0, 7, 1)]
    if kind == 'E8t':
        return 9, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (0, 6, 1), (6, 7, 1), (0, 8, 1)]
    raise ValueError(kind)


def planted(r, rng, entries, kinds=None):
    """random GCM of rank r with a planted affine sub-diagram (type chosen among those that fit)."""
    opts = [('A1t', 1)]
    for k in range(2, r):
        opts.append(('At', k))
    for k in range(4, r):
        opts.append(('Dt', k))
    if r >= 7:
        opts.append(('E6t', 6))
    if r >= 8:
        opts.append(('E7t', 7))
    if r >= 9:
        opts.append(('E8t', 8))
    if kinds:
        opts = [o for o in opts if o[0] in kinds] or opts
    kind, k = rng.choice(opts)
    size, edges = affine_edges(kind, k)
    while True:
        nodes = rng.sample(range(r), size)
        A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
        inside = set(nodes)
        for i in range(r):
            for j in range(i + 1, r):
                if i in inside and j in inside:
                    continue
                e = rng.choice(entries)
                A[i][j] = A[j][i] = -e
        for (a, b, w) in edges:
            A[nodes[a]][nodes[b]] = A[nodes[b]][nodes[a]] = -w
        if is_connected(A):
            return A, '%s%d' % (kind, k)


def lorentzian(r, rng, entries):
    while True:
        A = random_gcm(r, entries, rng)
        if inertia(A) == (r - 1, 1, 0):
            return A


def highsig(r, rng, entries, nneg=2):
    for _ in range(100000):
        A = random_gcm(r, entries, rng)
        if inertia(A)[1] >= nneg:
            return A
    return None


def start(rng, r, M=5, hmax=5):
    p = [rng.randint(-M, M) for _ in range(r)]
    if all(x <= 0 for x in p):
        p[rng.randrange(r)] = rng.randint(1, M)
    h = [rng.randint(1, hmax) for _ in range(r)]
    return p, h
