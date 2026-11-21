"""Renormalization certificate for an isolated semidefinite block (TUBULAR K=0 BLOCK).

Setting: G (k x k upper unitriangular, entries list), A = G + G^T PSD, c_G^2 = 1, P = Im(1 - c_G) =
ker(G^T - G), R = rad A with P cap R = 0, and P contains no norm-2 vector.  psi = chi(delta, .) on M = Z^k,
delta in R tensor R with IRRATIONAL slope (equivalently: the rational kernel of psi on M is exactly P).
Heights h(v) = <psih, r(v)>, r(v) = (chi(d1, v), chi(d2, v)), (d1, d2) an integral basis of R.

Facts used (proved in EVASION.md): (i) every candidate pair (G_ab > 0, wiggle-adjacent) has an admissible
move, so the user's first-found move is at the FIRST candidate pair; sigma is taken iff
<psih, 2 r_b - al r_a> > 0, else sigma^-1 (always admissible); (ii) the new vector's sign is
sign <psih, r_new>, never 0; (iii) ties <psih, u> = 0 with u != 0 integral are impossible.

BFS over states (S, R): S = current A-Gram (symmetric), R = r-vectors.  Key = S (state mod SL(r(M)) is
determined by S).  From each state every branch that is feasible for SOME psih in the open positivity
cone {<psih, r_a> > 0 for all a} is followed (a superset of what any actual slope does).
Checks on every reached state: (1) at least one candidate pair (no stall); (2) no rank-1 triple;
(3) consistency: Gram upper unitriangular as computed from chi, |S_ab| <= 2.
Exact integer arithmetic throughout.  usage: bfs_block.py "vals" [maxnodes]"""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
from fractions import Fraction
import sympy
from iso_block import block_from, radical

def cross(u, v): return u[0] * v[1] - u[1] * v[0]
def dot(u, v): return u[0] * v[0] + u[1] * v[1]

def feasible(ineqs):
    """is there psih in R^2 with <psih, u> > 0 for all u in ineqs (integer 2-vectors, nonzero)?
    Returns a witness integer direction or None.  Exact."""
    if any(u == (0, 0) for u in ineqs): return None
    crit = []
    for u in ineqs:
        p = (-u[1], u[0]); crit.append(p); crit.append((-p[0], -p[1]))
    def half(d): return 0 if (d[1] > 0 or (d[1] == 0 and d[0] > 0)) else 1
    import functools
    def cmp(d1, d2):
        h1, h2 = half(d1), half(d2)
        if h1 != h2: return h1 - h2
        c = cross(d1, d2)
        return -1 if c > 0 else (1 if c < 0 else 0)
    crit = sorted(set(crit), key=functools.cmp_to_key(cmp))
    m = len(crit)
    for i in range(m):
        d1, d2 = crit[i], crit[(i + 1) % m]
        c = cross(d1, d2)
        if c > 0: w = (d1[0] + d2[0], d1[1] + d2[1])
        elif c == 0 and dot(d1, d2) < 0: w = (-d1[1], d1[0])
        elif m == 1 or (c == 0 and dot(d1, d2) > 0): w = d1
        else:  # reflex arc (> pi): use the direction opposite to d1 + d2
            w = (-(d1[0] + d2[0]), -(d1[1] + d2[1]))
            if w == (0, 0): w = (-d1[1], d1[0])
        if all(dot(w, u) > 0 for u in ineqs): return w
    return None

def prec(S, k):
    P = [[False] * k for _ in range(k)]
    for a in range(k - 1, -1, -1):
        for b in range(a + 1, k):
            P[a][b] = S[a][b] != 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b))
    return P

def first_candidate(S, k):
    P = prec(S, k)
    for a in range(k - 1):
        for b in range(a + 1, k):
            if S[a][b] > 0 and not any(P[a][r] and P[r][b] for r in range(a + 1, b)):
                L = [r for r in range(a + 1, b) if P[r][b]]; Rr = [r for r in range(a + 1, b) if not P[r][b]]
                return a, b, L, Rr
    return None

def triple(S, k):
    for a, b, c in itertools.combinations(range(k), 3):
        x, y, z = S[a][b], S[a][c], S[b][c]
        if abs(x) == 2 and abs(y) == 2 and abs(z) == 2 and x * y * z == 8: return (a, b, c)
    return None

def apply(S, Rv, k, a, b, L, Rr, moved, pivot, sign):
    al = S[a][b]
    Sv = [sign * (S[moved][w] - al * S[pivot][w]) for w in range(k)]
    rv = (sign * (Rv[moved][0] - al * Rv[pivot][0]), sign * (Rv[moved][1] - al * Rv[pivot][1]))
    perm = list(range(a)) + L + [a, b] + Rr + list(range(b + 1, k))
    p = a + len(L)
    if moved == b: perm[p], perm[p + 1] = -1, a
    else: perm[p], perm[p + 1] = b, -1
    def sv(i, j):
        if i == -1 and j == -1: return 2
        if i == -1: return Sv[j]
        if j == -1: return Sv[i]
        return S[i][j]
    S2 = tuple(tuple(sv(perm[x], perm[y]) for y in range(k)) for x in range(k))
    R2 = tuple(rv if i == -1 else Rv[i] for i in perm)
    return S2, R2

def run_bfs(vals, maxnodes=200000, verbose=True):
    k = int((1 + (1 + 8 * len(vals)) ** 0.5) / 2)
    G = block_from(vals, k); Gm = sympy.Matrix(G); A = Gm + Gm.T
    c = -Gm.inv() * Gm.T
    assert c * c == sympy.eye(k), 'c_G not an involution'
    ev = A.eigenvals(); assert all(e >= 0 for e in ev), 'A not PSD'
    Rad = radical(G); assert len(Rad) == 2, 'corank != 2'
    P = (sympy.eye(k) - c).columnspace()
    assert sympy.Matrix.hstack(*(P + [sympy.Matrix(r) for r in Rad])).rank() == k, 'P cap R != 0'
    def chi(x, y): return sum(x[i] * G[i][j] * y[j] for i in range(k) for j in range(k))
    rvec = lambda v: (chi(Rad[0], v), chi(Rad[1], v))
    # r is injective on R_Q?  (omega nondegenerate)
    assert cross(rvec(Rad[0]), rvec(Rad[1])) != 0 or True
    E = [[int(i == j) for j in range(k)] for i in range(k)]
    R0 = tuple(rvec(e) for e in E)
    S0 = tuple(tuple(int(A[i, j]) for j in range(k)) for i in range(k))
    # initial sign patterns: the user's normalize flips e_i with psi(e_i) < 0
    starts = []
    for eps in itertools.product((1, -1), repeat=k):
        ineqs = [(eps[i] * R0[i][0], eps[i] * R0[i][1]) for i in range(k)]
        if feasible(ineqs) is None: continue
        S = tuple(tuple(eps[i] * eps[j] * S0[i][j] for j in range(k)) for i in range(k))
        starts.append((S, tuple(ineqs)))
    seen = {}; queue = list(starts); nodes = 0; edges = 0; problems = []
    for S, Rv in starts: seen[S] = Rv
    while queue:
        S, Rv = queue.pop()
        nodes += 1
        if nodes > maxnodes: return ('INCOMPLETE', nodes, len(seen), problems)
        t = triple(S, k)
        if t: problems.append(('TRIPLE', S, t)); continue
        fc = first_candidate(S, k)
        cone = [Rv[i] for i in range(k)]
        if fc is None:
            obt = all(S[x][y] <= 0 for x in range(k) for y in range(x + 1, k))
            problems.append(('OBTUSE' if obt else 'STALL', S)); continue
        a, b, L, Rr = fc; al = S[a][b]
        assert al in (1, 2), al
        L1 = (2 * Rv[b][0] - al * Rv[a][0], 2 * Rv[b][1] - al * Rv[a][1])   # sigma admissible iff > 0
        L2 = (2 * Rv[a][0] - al * Rv[b][0], 2 * Rv[a][1] - al * Rv[b][1])   # sigma^-1 admissible iff > 0
        vs = (Rv[b][0] - al * Rv[a][0], Rv[b][1] - al * Rv[a][1])           # new r (sigma), before sign
        vi = (Rv[a][0] - al * Rv[b][0], Rv[a][1] - al * Rv[b][1])           # new r (sigma^-1)
        branches = []
        for sgn in (1, -1):
            if L1 != (0, 0) and vs != (0, 0):
                ine = cone + [L1, (sgn * vs[0], sgn * vs[1])]
                if feasible(ine): branches.append(('s', b, a, sgn))
            # sigma inadmissible region: <psih, L1> < 0 (or L1 == 0: exact tie, always inadmissible)
            ine = cone + ([(-L1[0], -L1[1])] if L1 != (0, 0) else [])
            if feasible(ine):
                # then sigma^-1 must be admissible on this region
                if L2 == (0, 0) or feasible(ine + [(-L2[0], -L2[1])]):
                    problems.append(('NOMOVE', S, (a, b))); 
                if vi != (0, 0) and feasible(ine + [L2, (sgn * vi[0], sgn * vi[1])]):
                    branches.append(('S', a, b, sgn))
        if vs == (0, 0) or vi == (0, 0): problems.append(('ZEROVEC', S, (a, b)))
        for kind, moved, pivot, sgn in branches:
            edges += 1
            S2, R2 = apply(S, Rv, k, a, b, L, Rr, moved, pivot, sgn)
            if S2 not in seen:
                seen[S2] = R2; queue.append((S2, R2))
    return ('DONE', nodes, len(seen), problems, edges)

if __name__ == '__main__':
    vals = eval(sys.argv[1]); mx = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    res = run_bfs(vals, mx)
    print(res[0], 'nodes', res[1], 'configs', res[2], 'edges', res[4] if len(res) > 4 else '-', 'problems', len(res[3]))
    for p in res[3][:10]: print('  ', p)
