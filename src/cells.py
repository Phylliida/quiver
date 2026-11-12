import sys, itertools, heapq
sys.path.insert(0, 'src')
from qm import *

_ft_cache = {}
def sub(q, n, I):
    M = mat(q, n)
    return tuple(M[I[a]][I[b]] for a in range(len(I)) for b in range(a + 1, len(I)))

def finite_type(sq, r):
    """2-finite test (FZ): all quivers in the mutation class have |b| <= 1."""
    if r <= 1:
        return True
    c = canon(sq, r)
    if c in _ft_cache:
        return _ft_cache[c]
    seen = {c}; st = [c]; ok = True
    while st and ok:
        x = st.pop()
        if any(abs(v) > 1 for v in x):
            ok = False; break
        for k in range(r):
            y = canon(mutate(x, k, r), r)
            if y not in seen:
                seen.add(y); st.append(y)
    for x in seen:
        _ft_cache[x] = ok
    return ok

def max_ft_subsets(q, n):
    fts = []
    for r in range(n, 1, -1):
        for I in itertools.combinations(range(n), r):
            if any(set(I) <= set(J) for J in fts):
                continue
            if finite_type(sub(q, n, I), r):
                fts.append(I)
    return fts

def cell_orbit(q, n, I):
    seen = {q}; st = [q]
    while st:
        x = st.pop()
        for k in I:
            y = mutate(x, k, n)
            if y not in seen:
                seen.add(y); st.append(y)
    return seen

def cell_neighbors(q, n):
    res = set()
    for k in range(n):
        res.add(mutate(q, k, n))
    for I in max_ft_subsets(q, n):
        res |= cell_orbit(q, n, I)
    res.discard(q)
    return res

def minimax_cells(q0, n, cap, limit=None):
    r0 = canon(q0, n)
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
        for y in cell_neighbors(q, n):
            h = height(y)
            if h > cap:
                continue
            r = canon(y, n)
            pr = p if p > h else h
            if r not in best or pr < best[r]:
                best[r] = pr
                heapq.heappush(heap, (pr, r))
    return {q: best[q] for q in done}
