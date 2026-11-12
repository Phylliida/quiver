"""Core quiver-mutation utilities. Quiver = tuple of upper-triangular entries b_ij (i<j), row-major.
b_ij > 0 means b_ij arrows i -> j."""
import itertools, heapq
from functools import lru_cache

@lru_cache(None)
def tables(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    idx = {}
    for p, (i, j) in enumerate(pairs):
        idx[(i, j)] = (p, 1)
        idx[(j, i)] = (p, -1)
    # for each k: list of (p_ij, p_ik, s_ik, p_kj, s_kj) for pairs i<j not containing k; and list of pairs containing k
    mut = []
    for k in range(n):
        flip = [p for p, (i, j) in enumerate(pairs) if k in (i, j)]
        upd = []
        for p, (i, j) in enumerate(pairs):
            if k in (i, j):
                continue
            pik, sik = idx[(i, k)]
            pkj, skj = idx[(k, j)]
            upd.append((p, pik, sik, pkj, skj))
        mut.append((flip, upd))
    perms = []
    for perm in itertools.permutations(range(n)):
        # new quiver q' with q'[i][j] = q[perm[i]][perm[j]]
        row = []
        for (i, j) in pairs:
            row.append(idx[(perm[i], perm[j])])
        perms.append(tuple(row))
    return pairs, idx, mut, perms

def mutate(q, k, n):
    _, _, mut, _ = tables(n)
    flip, upd = mut[k]
    r = list(q)
    for p in flip:
        r[p] = -q[p]
    for (p, pik, sik, pkj, skj) in upd:
        a = sik * q[pik]
        b = skj * q[pkj]
        if a > 0 and b > 0:
            r[p] = q[p] + a * b
        elif a < 0 and b < 0:
            r[p] = q[p] - a * b
    return tuple(r)

def height(q):
    return sum(abs(x) for x in q)

def canon(q, n):
    _, _, _, perms = tables(n)
    best = None
    for row in perms:
        c = tuple(s * q[p] for (p, s) in row)
        if best is None or c < best:
            best = c
    return best

def mat(q, n):
    _, idx, _, _ = tables(n)
    M = [[0] * n for _ in range(n)]
    for (i, j), (p, s) in idx.items():
        M[i][j] = s * q[p]
    return M

def from_mat(M):
    n = len(M)
    return tuple(M[i][j] for i in range(n) for j in range(i + 1, n))

def _acyclic(M, verts):
    verts = list(verts)
    # Kahn
    indeg = {v: sum(1 for u in verts if M[u][v] > 0) for v in verts}
    stack = [v for v in verts if indeg[v] == 0]
    seen = 0
    while stack:
        v = stack.pop()
        seen += 1
        for w in verts:
            if M[v][w] > 0:
                indeg[w] -= 1
                if indeg[w] == 0:
                    stack.append(w)
    return seen == len(verts)

def fork_points(q, n):
    """Return list of points of return r making q a fork (Warkentin). Requires abundant,
    r neither source nor sink."""
    M = mat(q, n)
    if any(abs(x) < 2 for x in q):
        return []
    res = []
    for r in range(n):
        ins = [i for i in range(n) if M[i][r] > 0]
        outs = [j for j in range(n) if M[r][j] > 0]
        if not ins or not outs:
            continue
        ok = all(M[j][i] > M[i][r] and M[j][i] > M[r][j] for i in ins for j in outs)
        if ok and _acyclic(M, ins) and _acyclic(M, outs):
            res.append(r)
    return res

def is_acyclic(q, n):
    return _acyclic(mat(q, n), range(n))

def minimax(q0, n, cap, unlabeled=True, limit=None):
    """Explore mutation class of q0 through quivers of height <= cap.
    Returns dict quiver -> pass height (min over paths from q0 of max height on path)."""
    key = (lambda q: canon(q, n)) if unlabeled else (lambda q: q)
    r0 = key(q0)
    best = {r0: height(r0)}
    heap = [(height(r0), r0)]
    done = set()
    while heap:
        p, q = heapq.heappop(heap)
        if q in done:
            continue
        done.add(q)
        if limit and len(done) > limit:
            break
        for k in range(n):
            r = key(mutate(q, k, n))
            h = height(r)
            if h > cap:
                continue
            pr = p if p > h else h
            if r not in best or pr < best[r]:
                best[r] = pr
                heapq.heappush(heap, (pr, r))
    return {q: best[q] for q in done}
