"""Forks moonshot: core library.

Quiver = tuple of upper-triangular entries b_ij (i<j), row-major (same convention as src/qm.py and the solver's
--upper): b_ij > 0 means b_ij arrows i -> j.

Fork (Warkentin, thesis Def. 2.1): abundant (all |b_ij| >= 2), not acyclic, and a vertex r (point of return) with
 (F1) b_ji > b_ir and b_ji > b_rj for all i in Q^-(r), j in Q^+(r);
 (F2) Q^-(r), Q^+(r) acyclic.
The point of return is unique (thesis Lemma 2.3e).
"""
import itertools, random
from functools import lru_cache
from collections import deque


@lru_cache(None)
def tables(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    idx = {}
    for p, (i, j) in enumerate(pairs):
        idx[(i, j)] = (p, 1)
        idx[(j, i)] = (p, -1)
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
    return pairs, idx, mut


def mutate(q, k, n):
    _, _, mut = tables(n)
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


def mutate_seq(q, seq, n):
    for k in seq:
        q = mutate(q, k, n)
    return q


def W(q):
    return sum(abs(x) for x in q)


def M(q):
    return max(abs(x) for x in q) if q else 0


def mat(q, n):
    _, idx, _ = tables(n)
    A = [[0] * n for _ in range(n)]
    for (i, j), (p, s) in idx.items():
        A[i][j] = s * q[p]
    return A


def from_mat(A):
    n = len(A)
    return tuple(A[i][j] for i in range(n) for j in range(i + 1, n))


def nverts(q):
    m = len(q)
    n = 1
    while n * (n - 1) // 2 < m:
        n += 1
    assert n * (n - 1) // 2 == m
    return n


def acyclic_on(A, verts):
    verts = list(verts)
    indeg = {v: sum(1 for u in verts if A[u][v] > 0) for v in verts}
    stack = [v for v in verts if indeg[v] == 0]
    seen = 0
    while stack:
        v = stack.pop()
        seen += 1
        for w in verts:
            if A[v][w] > 0:
                indeg[w] -= 1
                if indeg[w] == 0:
                    stack.append(w)
    return seen == len(verts)


def is_acyclic(q, n):
    return acyclic_on(mat(q, n), range(n))


def fork_points(q, n, A=None):
    """All r satisfying Warkentin's Def. 2.1 (list; length <= 1 by Lemma 2.3e)."""
    if any(abs(x) < 2 for x in q):
        return []
    if A is None:
        A = mat(q, n)
    res = []
    for r in range(n):
        ins = [i for i in range(n) if A[i][r] > 0]
        outs = [j for j in range(n) if A[r][j] > 0]
        if not ins or not outs:
            continue
        if all(A[j][i] > A[i][r] and A[j][i] > A[r][j] for i in ins for j in outs) \
                and acyclic_on(A, ins) and acyclic_on(A, outs):
            res.append(r)
    return res


def por(q, n):
    """Point of return of q, or None if q is not a fork."""
    f = fork_points(q, n)
    assert len(f) <= 1, (q, f)
    return f[0] if f else None


def is_fork(q, n):
    return por(q, n) is not None


def unfork(q, n, maxsteps=10 ** 7, trace=False):
    """Follow points of return.  Returns dict:
       status: 'nonfork' (reached a non-fork root), 'center' (fork F with mu_r F a fork with the same por r:
               whole mutation graph is a tree of forks, Warkentin Cor 4.4/Tree Lemma), or 'cap'.
       root: final quiver, steps: number of mutations, path: list of vertices, Ws: weights along the chain."""
    path = []
    Ws = [W(q)]
    r = por(q, n)
    steps = 0
    while r is not None:
        q2 = mutate(q, r, n)
        r2 = por(q2, n)
        if r2 == r:
            return dict(status='center', root=q, steps=steps, path=path, Ws=Ws, por=r)
        q = q2
        path.append(r)
        steps += 1
        if trace:
            Ws.append(W(q))
        r = r2
        if steps >= maxsteps:
            return dict(status='cap', root=q, steps=steps, path=path, Ws=Ws)
    if not trace:
        Ws.append(W(q))
    return dict(status='nonfork', root=q, steps=steps, path=path, Ws=Ws)


def forkless_bfs(q0, n, cap=None, limit=10 ** 6):
    """Labelled forkless part containing the non-fork q0 (BFS through non-fork neighbours).
       cap: optional bound on max|b|; quivers above the cap are not expanded (recorded as 'over').
       Returns (seen: dict q->dist, finite: bool (closed without cap/limit), nforkedges, over)."""
    assert not is_fork(q0, n)
    seen = {q0: 0}
    dq = deque([q0])
    nfe = 0
    over = 0
    finite = True
    while dq:
        q = dq.popleft()
        d = seen[q]
        for k in range(n):
            r = mutate(q, k, n)
            if r in seen:
                continue
            if is_fork(r, n):
                nfe += 1
                continue
            if cap is not None and M(r) > cap:
                over += 1
                finite = False
                continue
            seen[r] = d + 1
            dq.append(r)
            if len(seen) >= limit:
                return seen, False, nfe, over
    return seen, finite, nfe, over


def random_acyclic(n, R, rng, pzero=0.0, lo=0):
    """random acyclic quiver with entries in [lo, R] (|b|), oriented by a random linear order"""
    perm = list(range(n))
    rng.shuffle(perm)
    pos = {v: i for i, v in enumerate(perm)}
    q = []
    for i in range(n):
        for j in range(i + 1, n):
            w = 0 if rng.random() < pzero else rng.randint(min(lo, R), R)
            q.append(w if pos[i] < pos[j] else -w)
    return tuple(q)


def random_walk(q, n, L, rng):
    last = None
    seq = []
    for _ in range(L):
        k = rng.randrange(n)
        while k == last:
            k = rng.randrange(n)
        q = mutate(q, k, n)
        seq.append(k)
        last = k
    return q, seq


@lru_cache(None)
def perms(n):
    _, idx, _ = tables(n)
    pairs = tables(n)[0]
    out = []
    for perm in itertools.permutations(range(n)):
        out.append(tuple(idx[(perm[i], perm[j])] for (i, j) in pairs))
    return out


def canon(q, n, opp=False):
    best = None
    for row in perms(n):
        c = tuple(s * q[p] for (p, s) in row)
        if best is None or c < best:
            best = c
        if opp:
            c = tuple(-x for x in c)
            if c < best:
                best = c
    return best
