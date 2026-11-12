"""Exact Perron selection of the sign-passing classes (moonshot 'select').

Vertex coordinates. For an acyclic orientation O (a class of Lambda(B)), X_O[x][x] = 1, X_O[x][y] = -b_xy if x ->_O y.
z^{O,+} spans ker(X_O + rho X_O^T)   (= rho^{-1}-eigenvector of c_O; lambda_+^O = X_O^T z^{O,+}),
z^{O,-} spans ker(X_O + rho^-1 X_O^T) (= rho-eigenvector of c_O;    lambda_-^O = X_O^T z^{O,-}).
Under a source->sink flip at x: z^+_x -> -rho z^+_x, z^-_x -> -rho^{-1} z^-_x (classes moonshot, Thm 2).

Perron rule: O^{+-} = O_0 with every edge joining vertices of opposite signs of z^{O_0,+-} reversed.
Theorem (select/NOTES.md, REPORT): if B is mutation-acyclic of wild type, O^+ (resp. O^-) is in the flip class of
Lambda(B) and is the unique class passing the lambda_+ (resp. lambda_-) sign test.
All arithmetic exact (polynomials in rho, signs via mutation_acyclic.Rho).
"""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from functools import cmp_to_key

# ---------------------------------------------------------------------------------------------------------------------
# orientations
# ---------------------------------------------------------------------------------------------------------------------

def orient(B, lam):
    n = len(B); pos = {v: i for i, v in enumerate(lam)}
    return frozenset((x, y) for x in range(n) for y in range(n) if B[x][y] and pos[x] < pos[y])

def lin_ext(n, O):
    indeg = [0] * n; out_adj = [[] for _ in range(n)]
    for a, b in O: indeg[b] += 1; out_adj[a].append(b)
    import heapq
    h = [v for v in range(n) if indeg[v] == 0]; heapq.heapify(h); out = []
    while h:
        v = heapq.heappop(h); out.append(v)
        for b in out_adj[v]:
            indeg[b] -= 1
            if indeg[b] == 0: heapq.heappush(h, b)
    if len(out) < n: return None            # not acyclic
    return tuple(out)

def potential(B, O0, O):
    """flip potential k of O relative to O0 (k(x)-k(y) in {0,1} on edges x->_{O0} y), or None if O is not in the
    source/sink flip class of O0 (B connected)."""
    n = len(B); k = {0: 0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if not B[x][y]: continue
            if (x, y) in O0: d = 0 if (x, y) in O else 1; ky = k[x] - d
            else: d = 0 if (y, x) in O else 1; ky = k[x] + d
            if y in k:
                if k[y] != ky: return None
            else: k[y] = ky; st.append(y)
    if len(k) < n: return None
    return tuple(k[x] for x in range(n))

def reverse_cut(O, J):
    """reverse every edge of O joining J to its complement."""
    J = set(J)
    return frozenset(((b, a) if ((a in J) != (b in J)) else (a, b)) for a, b in O)

def cutform(B, G):
    """O_G: arrows of B, with every arrow from outside G into G reversed."""
    n = len(B); O = set()
    for u in range(n):
        for v in range(n):
            if B[u][v] > 0: O.add((v, u) if (u not in G and v in G) else (u, v))
    return frozenset(O)

# ---------------------------------------------------------------------------------------------------------------------
# one element of Lambda(B) from a chordless cycle basis (polynomial up to the final search, see below)
# ---------------------------------------------------------------------------------------------------------------------

def chordless_cycle_basis(B):
    """a basis of the cycle space consisting of chordless cycles: fundamental cycles of a BFS tree, each repeatedly
    replaced by a strictly shorter chordless half that keeps the family independent over GF(2)."""
    n = len(B); par = {0: None}; order = [0]; q = [0]
    while q:
        x = q.pop(0)
        for y in range(n):
            if B[x][y] and y not in par: par[y] = x; q.append(y); order.append(y)
    depth = {0: 0}
    for v in order[1:]: depth[v] = depth[par[v]] + 1
    def tree_path(a, b):
        pa, pb = [a], [b]
        while pa[-1] != pb[-1]:
            if depth[pa[-1]] >= depth[pb[-1]]: pa.append(par[pa[-1]])
            else: pb.append(par[pb[-1]])
        return pa + pb[-2::-1]
    tree = {frozenset((v, par[v])) for v in par if par[v] is not None}
    edges = [frozenset((a, b)) for a in range(n) for b in range(a + 1, n) if B[a][b]]
    eidx = {e: i for i, e in enumerate(edges)}
    def vec(cyc):
        v = 0
        for i in range(len(cyc)): v ^= 1 << eidx[frozenset((cyc[i], cyc[(i + 1) % len(cyc)]))]
        return v
    def independent(vs):
        piv = {}
        for r in vs:
            for p in sorted(piv, reverse=True):
                if r >> p & 1: r ^= piv[p]
            if r == 0: return False
            piv[r.bit_length() - 1] = r
        return True
    fam = []
    for e in edges:
        if e in tree: continue
        a, b = tuple(e); fam.append(tree_path(a, b))
    vecs = [vec(c) for c in fam]
    for idx in range(len(fam)):
        while True:
            cyc = fam[idx]; k = len(cyc); chord = None
            for i in range(k):
                for j in range(i + 2, k):
                    if (i, j) == (0, k - 1): continue
                    if B[cyc[i]][cyc[j]]: chord = (i, j); break
                if chord: break
            if not chord: break
            i, j = chord; h1 = cyc[i:j + 1]; h2 = cyc[j:] + cyc[:i + 1]
            v1 = vecs[:idx] + [vec(h1)] + vecs[idx + 1:]
            if independent(v1): fam[idx] = h1; vecs = v1
            else: fam[idx] = h2; vecs = vecs[:idx] + [vec(h2)] + vecs[idx + 1:]
    basis = fam
    return basis

def targets(B, cycles):
    out = []
    for cyc in cycles:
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

def lambda_from_basis(B):
    """a linear order whose closure has winding number 1 on every oriented and 0 on every non-oriented cycle of a
    chordless cycle basis. If B is mutation-acyclic this order lies in Lambda(B) (winding numbers are additive on
    H_1 [FN, Obs. 2.13] and the totally proper class has these values on all chordless cycles [Ne, FN Cor 14.10]).
    Search: DFS insertion with pruning (FN Thm 2.16 gives a polynomial LP instead; not implemented)."""
    n = len(B); tg = targets(B, chordless_cycle_basis(B))
    order = []; seen = set(); queue = [0]
    while len(order) < n:
        if not queue: queue = [min(v for v in range(n) if v not in seen)]
        v = queue.pop(0)
        if v in seen: continue
        seen.add(v); order.append(v); queue += [w for w in range(n) if B[v][w] and w not in seen]
    closes = {k: [(c, t) for c, t in tg if order[k] in c and all(order.index(x) <= k for x in c)] for k in range(n)}
    sys.setrecursionlimit(10000)
    def rec(k, cyc):
        if k == n: return cyc
        v = order[k]
        for p in range(1, len(cyc) + 1):
            c2 = cyc[:p] + [v] + cyc[p:]; pos = {x: i for i, x in enumerate(c2)}
            if all(wind(B, c, pos) == t for c, t in closes[k]):
                r = rec(k + 1, c2)
                if r: return r
        return None
    r = rec(1, [order[0]])
    return tuple(r) if r else None

# ---------------------------------------------------------------------------------------------------------------------
# exact Perron vectors
# ---------------------------------------------------------------------------------------------------------------------

def zpolys(B, od):
    """exact z^{O,+-} (polynomials in rho, vertex coordinates) at the order od.order: z = X^{-T} lambda."""
    n = len(B); UiT = M.transpose(M.inv_unitri(od.U)); R = od.R; out = {}
    for tag, lam in (('+', od.lp), ('-', od.lm)):
        zpos = [R.reduce(M.lin(UiT[a], lam)) for a in range(n)]
        z = [None] * n
        for a in range(n): z[od.order[a]] = zpos[a]
        out[tag] = z
    return out

def signs(R, polys): return [R.sign(p) for p in polys]

def perron_orientation(O0, s):
    if 0 in s: return None
    return frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O0)

def lam_pass(od, tag):
    """exact sign test at od for lambda_tag: StOk(U, +- sgn lambda)."""
    lam = od.lp if tag == '+' else od.lm
    sg = [od.R.sign(p) for p in lam]
    if 0 in sg: return False
    return M.st_ok(od.U, sg) or M.st_ok(od.U, [-x for x in sg])

def select(B, lam0=None):
    """Perron selection. Returns dict with the base order, type, and for tag in +-: orientation O, status in
    {'pass', 'zero', 'notinclass', 'fail'} and the ExactOrder at O (if computed)."""
    n = len(B)
    if lam0 is None: lam0 = lambda_from_basis(B)
    if lam0 is None: return dict(status='nolambda')
    O0 = orient(B, lam0); lam_ref = lin_ext(n, O0)
    od0 = M.ExactOrder(B, lam_ref)
    res = dict(O0=O0, od0=od0, type=od0.type)
    if od0.type != 'wild': return res
    Z = zpolys(B, od0)
    for tag in '+-':
        s = signs(od0.R, Z[tag]); res['s' + tag] = s
        if 0 in s: res[tag] = dict(status='zero'); continue
        O = perron_orientation(O0, s)
        k = potential(B, O0, O)
        if k is None: res[tag] = dict(status='notinclass', O=O); continue
        od = M.ExactOrder(B, lin_ext(n, O))
        res[tag] = dict(status='pass' if lam_pass(od, tag) else 'fail', O=O, od=od, k=k)
    return res

# ---------------------------------------------------------------------------------------------------------------------
# predicted certifying classes: O^+ with cuts along initial u-segments of the transjective positions
# ---------------------------------------------------------------------------------------------------------------------

def predicted_certifying(B, odp, Op):
    """odp = ExactOrder at O^+, Op = O^+. V_tr = {x : z+_x z-_x < 0} (solver's relative sign normalisation);
    sort V_tr by |z+_x / z-_x| (proportional to u of the transjective summand); return (list of orientations
    O^+ (+) cut(J) over initial segments J respecting ties, V_tr, groups)."""
    n = len(B); R = odp.R; Z = zpolys(B, odp)
    zp, zm = Z['+'], Z['-']; sp = signs(R, zp); sm = signs(R, zm)
    Vtr = [x for x in range(n) if sp[x] * sm[x] < 0]
    def cmp(a, b):   # sign(|zp_a/zm_a| - |zp_b/zm_b|) = sign(|zp_a zm_b| - |zp_b zm_a|)
        d = M.psub(M.pscale(M.pmul(zp[a], zm[b]), sp[a] * sm[b]), M.pscale(M.pmul(zp[b], zm[a]), sp[b] * sm[a]))
        return R.sign(R.reduce(d))
    Vs = sorted(Vtr, key=cmp_to_key(cmp))
    groups = []
    for x in Vs:
        if groups and cmp(groups[-1][0], x) == 0: groups[-1].append(x)
        else: groups.append([x])
    outs = [Op]; J = set()
    for g in groups:
        J |= set(g); outs.append(reverse_cut(Op, J))
    return outs, Vtr, groups
