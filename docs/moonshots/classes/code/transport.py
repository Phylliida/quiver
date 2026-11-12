"""Transport between the candidate orders of Lambda(B) (moonshot 'classes').

Vertex coordinates.  For an acyclic orientation O of the underlying graph of B (= class of a linear order under swaps of
adjacent unjoined vertices) put  X_O[x][y] = 1 (x = y), -b_xy (x before y in O), 0 otherwise.  X_O is the unipotent
companion U(B, lambda) for any linear extension lambda of O, with rows/columns indexed by vertices instead of positions.

Flip of a source x of O (O' = O with all edges at x reversed):  T_x = I + e_x b_x  (b_x = row x of B), and
T_x^T X_O T_x = X_O'.  Along a flip sequence x_1..x_r from O0:  T = T_x1 ... T_xr maps L_O' -> L_O0 isometrically.
"""
import sys, itertools
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M

# ----------------------------------------------------------------------------------------------------------------------
# small matrix helpers
# ----------------------------------------------------------------------------------------------------------------------
I_ = M.identity
mm = M.mat_mul
tr = M.transpose

def inv(A):
    X = M.int_inverse(A)
    assert X is not None, 'not unimodular'
    return X

def neg(A): return [[-x for x in r] for r in A]

# ----------------------------------------------------------------------------------------------------------------------
# orientations, companions, transvections
# ----------------------------------------------------------------------------------------------------------------------

def orient(B, lam):
    """class key of the linear order lam: frozenset of arcs (x, y), x before y, over joined pairs."""
    n = len(B); pos = {v: i for i, v in enumerate(lam)}
    return frozenset((x, y) for x in range(n) for y in range(n) if B[x][y] and pos[x] < pos[y])

def lin_ext(n, O):
    """a linear extension of the acyclic orientation O (smallest-label source first)."""
    indeg = [0] * n
    for a, b in O: indeg[b] += 1
    out = []; rem = set(range(n))
    while rem:
        v = min(x for x in rem if indeg[x] == 0)
        out.append(v); rem.discard(v)
        for a, b in O:
            if a == v: indeg[b] -= 1
    return tuple(out)

def vcomp(B, O):
    n = len(B)
    return [[1 if x == y else (-B[x][y] if (x, y) in O else 0) for y in range(n)] for x in range(n)]

def vcox(X):
    """Coxeter matrix c = -X^{-1} X^T (vertex coordinates)."""
    return neg(mm(inv(X), tr(X)))

def Tflip(B, x):
    n = len(B); T = I_(n)
    for y in range(n): T[x][y] += B[x][y]
    return T

def Tflip_inv(B, x):
    n = len(B); T = I_(n)
    for y in range(n): T[x][y] -= B[x][y]
    return T

def sources(n, O):
    tgt = {b for a, b in O}; return [x for x in range(n) if x not in tgt]

def sinks(n, O):
    src = {a for a, b in O}; return [x for x in range(n) if x not in src]

def flip(O, x):
    return frozenset((b, a) if x in (a, b) else (a, b) for a, b in O)

def vrefl(X, x):
    """reflection s_{e_x} for the symmetric form X + X^T (vertex coordinates), as a matrix acting on columns."""
    n = len(X); S = [[X[i][j] + X[j][i] for j in range(n)] for i in range(n)]
    R = I_(n)
    for j in range(n): R[x][j] -= S[x][j]
    return R

# ----------------------------------------------------------------------------------------------------------------------
# chordless cycles, winding numbers, one element of Lambda(B)
# ----------------------------------------------------------------------------------------------------------------------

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

def cycle_targets(B):
    out = []
    for cyc in chordless_cycles(B):
        k = len(cyc)
        fwd = all(B[cyc[i]][cyc[(i + 1) % k]] > 0 for i in range(k))
        bwd = all(B[cyc[i]][cyc[(i + 1) % k]] < 0 for i in range(k))
        out.append((cyc, 1 if fwd else -1 if bwd else 0))
    return out

def wind(B, cyc, pos):
    k = len(cyc); w = 0
    for i in range(k):
        a, b = cyc[i], cyc[(i + 1) % k]
        if B[a][b] > 0 and pos[a] > pos[b]: w += 1
        if B[a][b] < 0 and pos[a] < pos[b]: w -= 1
    return w

def find_lambda(B, targets=None):
    """one linear order in Lambda(B) by depth-first search with pruning (cycles checked once all their vertices are
    placed), or None if Lambda(B) is empty.  Vertex 0 is placed first (winding numbers are rotation invariant)."""
    n = len(B)
    if targets is None: targets = cycle_targets(B)
    last = {}
    for cyc, t in targets: pass
    pos = {}; order = []
    def ok_partial():
        for cyc, t in targets:
            if all(v in pos for v in cyc) and wind(B, cyc, pos) != t: return False
        return True
    def rec():
        if len(order) == n: return True
        for v in range(n):
            if v in pos: continue
            pos[v] = len(order); order.append(v)
            if ok_partial() and rec(): return True
            order.pop(); del pos[v]
        return False
    pos[0] = 0; order.append(0)
    return tuple(order) if rec() else None

def in_lambda(B, lam, targets=None):
    if targets is None: targets = cycle_targets(B)
    pos = {v: i for i, v in enumerate(lam)}
    return all(wind(B, cyc, pos) == t for cyc, t in targets)

# ----------------------------------------------------------------------------------------------------------------------
# the Pretzel flip class with transports and potentials
# ----------------------------------------------------------------------------------------------------------------------

def flip_class(B, lam0, max_classes=None):
    """BFS over acyclic orientations reachable from O0 = orient(lam0) by source->sink and sink->source flips.
    Returns list of dicts: O, lam (linear extension), T (vertex-coordinate isometry L_O -> L_O0), k (potential:
    net number of source->sink flips per vertex; normalised so that min k = 0 is NOT imposed)."""
    n = len(B); O0 = orient(B, lam0)
    start = dict(O=O0, lam=lin_ext(n, O0), T=I_(n), k=(0,) * n)
    seen = {O0: start}; queue = [start]
    while queue:
        cur = queue.pop(0)
        O, T, k = cur['O'], cur['T'], cur['k']
        moves = [(x, +1) for x in sources(n, O)] + [(x, -1) for x in sinks(n, O)]
        for x, d in moves:
            O2 = flip(O, x)
            if O2 in seen: continue
            T2 = mm(T, Tflip(B, x) if d > 0 else Tflip_inv(B, x))
            k2 = tuple(k[i] + (d if i == x else 0) for i in range(n))
            rec = dict(O=O2, lam=lin_ext(n, O2), T=T2, k=k2)
            seen[O2] = rec; queue.append(rec)
            if max_classes and len(seen) >= max_classes: return list(seen.values())
    return list(seen.values())

def normalise_potentials(cls):
    m = min(min(r['k']) for r in cls)
    for r in cls: r['k0'] = tuple(v - m for v in r['k'])
    return cls
