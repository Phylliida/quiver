"""Independent library for audit2 (does NOT import select_lib or mutation_acyclic).
Conventions of the writeup: b_ij > 0 means i -> j; U(B,order)_{ab} = -b_{sigma_a sigma_b} (a<b); chi(x,y) = x^T U y;
Phi = -U^{-1} U^T; c-vectors = columns of the bottom half of the extended matrix (principal coefficients).
Vertex coordinates for an acyclic orientation O: X_O[x][x] = 1, X_O[x][y] = -b_xy if x ->_O y, else 0.
"""
from fractions import Fraction
import itertools, random
import mpmath as mp

# ----------------------------------------------------------------------------------------------------------------
# integer linear algebra
# ----------------------------------------------------------------------------------------------------------------
def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]

def T(A): return [list(r) for r in zip(*A)]

def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]

def inv_frac(A):
    n = len(A); M = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [r[n:] for r in M]

def inv_int(A):
    I = inv_frac(A)
    assert all(x.denominator == 1 for r in I for x in r)
    return [[int(x) for x in r] for r in I]

def det_frac(A):
    n = len(A); M = [[Fraction(x) for x in r] for r in A]; d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]; M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d

# ----------------------------------------------------------------------------------------------------------------
# quivers
# ----------------------------------------------------------------------------------------------------------------
def from_upper(u, n=None):
    if n is None:
        n = 1
        while n * (n - 1) // 2 < len(u): n += 1
    B = [[0] * n for _ in range(n)]; it = iter(u)
    for i in range(n):
        for j in range(i + 1, n):
            v = next(it); B[i][j] = v; B[j][i] = -v
    return B

def upper(B): n = len(B); return tuple(B[i][j] for i in range(n) for j in range(i + 1, n))

def mutate(B, k):
    n = len(B); N = [r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k: N[i][j] = -B[i][j]
            else: N[i][j] = B[i][j] + max(B[i][k], 0) * max(B[k][j], 0) - max(-B[i][k], 0) * max(-B[k][j], 0)
    return N

def mutate_ext(B, C, k):
    """extended mutation of [B; C] at k (C = bottom n x n part, columns = c-vectors)."""
    n = len(B); B2 = mutate(B, k); C2 = [r[:] for r in C]
    for i in range(n):
        for j in range(n):
            if j == k: C2[i][j] = -C[i][j]
            else: C2[i][j] = C[i][j] + max(C[i][k], 0) * max(B[k][j], 0) - max(-C[i][k], 0) * max(-B[k][j], 0)
    return B2, C2

def is_connected(B):
    n = len(B); seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if B[x][y] and y not in seen: seen.add(y); st.append(y)
    return len(seen) == n

def is_acyclic(B):
    n = len(B); indeg = [sum(1 for i in range(n) if B[i][j] > 0) for j in range(n)]
    q = [v for v in range(n) if indeg[v] == 0]; cnt = 0
    while q:
        v = q.pop(); cnt += 1
        for w in range(n):
            if B[v][w] > 0:
                indeg[w] -= 1
                if indeg[w] == 0: q.append(w)
    return cnt == n

def companion(B, order):
    n = len(B)
    return [[1 if a == b else (-B[order[a]][order[b]] if a < b else 0) for b in range(n)] for a in range(n)]

def sym(U): return [[U[i][j] + U[j][i] for j in range(len(U))] for i in range(len(U))]

def coxeter(U):
    """Phi = -U^{-1} U^T (exact integers)."""
    Ui = inv_int(U); return [[-x for x in r] for r in mat_mul(Ui, T(U))]

def is_real_root(x, S):
    """x in Delta (real roots of the symmetric GCM S): reduce |x| by simple reflections."""
    n = len(x)
    if all(v <= 0 for v in x): x = [-v for v in x]
    if not all(v >= 0 for v in x) or not any(x): return False
    if sum(x[i] * S[i][j] * x[j] for i in range(n) for j in range(n)) != 2: return False
    while True:
        if sum(x) == 1: return True
        for i in range(n):
            p = sum(S[i][j] * x[j] for j in range(n))
            if p > 0:
                x = x[:]; x[i] -= p
                break
        else: return False
        if any(v < 0 for v in x): return False

# ----------------------------------------------------------------------------------------------------------------
# orientations, flip classes
# ----------------------------------------------------------------------------------------------------------------
def edges(B):
    n = len(B); return [(x, y) for x in range(n) for y in range(x + 1, n) if B[x][y]]

def orient_from_order(B, order):
    pos = {v: i for i, v in enumerate(order)}
    return frozenset((x, y) if pos[x] < pos[y] else (y, x) for x, y in edges(B))

def lin_ext(n, O):
    indeg = [0] * n; adj = [[] for _ in range(n)]
    for a, b in O: indeg[b] += 1; adj[a].append(b)
    q = sorted(v for v in range(n) if indeg[v] == 0); out = []
    while q:
        v = q.pop(0); out.append(v)
        for b in adj[v]:
            indeg[b] -= 1
            if indeg[b] == 0: q.append(b)
        q.sort()
    return tuple(out) if len(out) == n else None

def flip_class(n, O0, cap=5000):
    """all acyclic orientations reachable from O0 by source/sink flips (BFS)."""
    seen = {O0}; fr = [O0]
    while fr:
        nx = []
        for O in fr:
            for v in range(n):
                outs = [e for e in O if e[0] == v]; ins = [e for e in O if e[1] == v]
                if (not ins and outs) or (not outs and ins):
                    O2 = frozenset([e for e in O if v not in e] + [(e[1], e[0]) for e in O if v in e])
                    if O2 not in seen:
                        seen.add(O2); nx.append(O2)
                        if len(seen) > cap: return None
        fr = nx
    return seen

def XO(B, O):
    n = len(B); X = [[int(i == j) for j in range(n)] for i in range(n)]
    for x, y in O: X[x][y] = -B[x][y]
    return X

def stok_O(B, O, eps):
    """StOk(X_O, eps) in vertex form: for each edge x->_O y: (eps_x,eps_y) != (-,+) and eps_x=eps_y => b_xy > 0."""
    for x, y in O:
        if eps[x] < 0 < eps[y]: return False
        if eps[x] == eps[y] and B[x][y] <= 0: return False
    return True

def reverse_cut(O, J):
    J = set(J); return frozenset(((b, a) if ((a in J) != (b in J)) else (a, b)) for a, b in O)

# ----------------------------------------------------------------------------------------------------------------
# spectral data (mpmath)
# ----------------------------------------------------------------------------------------------------------------
def kernel_vec(A):
    n = A.rows
    U, S, V = mp.svd_r(A)
    return [V[n - 1, j] for j in range(n)], S[n - 1], S[n - 2]

def spectral_O(B, O, dps=60):
    """rho, z+ = ker(X + rho X^T), z- = ker(X + rho^-1 X^T) with the solver's relative sign (x^T X x > 0 for
    x = z+ + z-), lam_+- = X^T z_+-. Returns None if not wild (rho real > 1 simple strictly dominant)."""
    mp.mp.dps = dps
    n = len(B); X = mp.matrix(XO(B, O)); c = -mp.inverse(X) * X.T
    ev = mp.eig(c, left=False, right=False)
    mods = sorted(ev, key=lambda e: -abs(e))
    rho = mods[0]
    if abs(mp.im(rho)) > mp.mpf(10) ** (-dps // 2) or mp.re(rho) <= 1 + mp.mpf(10) ** (-dps // 3): return None
    rho = mp.re(rho)
    if abs(mods[1]) > rho - mp.mpf(10) ** (-dps // 3): return None
    zp, s0, s1 = kernel_vec(X + rho * X.T); zm, t0, t1 = kernel_vec(X + X.T / rho)
    zp = list(zp); zm = list(zm)
    xx = [zp[i] + zm[i] for i in range(n)]
    q = sum(xx[i] * X[i, j] * xx[j] for i in range(n) for j in range(n))
    if q < 0: zm = [-v for v in zm]
    lp = [sum(X[i, j] * zp[i] for i in range(n)) for j in range(n)]
    lm = [sum(X[i, j] * zm[i] for i in range(n)) for j in range(n)]
    return dict(rho=rho, zp=zp, zm=zm, lp=lp, lm=lm, X=X)

def sgn(v, tol):
    return 0 if abs(v) < tol else (1 if v > 0 else -1)

def lam_pass(B, O, lam, tol):
    s = [sgn(v, tol) for v in lam]
    if 0 in s: return False
    return stok_O(B, O, s) or stok_O(B, O, [-v for v in s])

def G_nonempty(B, O, lp, lm, tol):
    """does G(O) contain some theta > 0?  breakpoints -lm_k/lp_k > 0, merged with relative tolerance."""
    n = len(B); bps = []
    for k in range(n):
        if abs(lp[k]) < tol: return None
        t = -lm[k] / lp[k]
        if t > 0: bps.append(t)
    bps.sort(); merged = []
    for t in bps:
        if merged and abs(t - merged[-1]) <= tol * max(1, abs(t)): continue
        merged.append(t)
    pts = []
    if not merged: pts = [mp.mpf(1)]
    else:
        pts.append(merged[0] / 2)
        for a, b in zip(merged, merged[1:]): pts.append((a + b) / 2)
        pts.append(merged[-1] * 2)
    for th in pts:
        e = [sgn(th * lp[k] + lm[k], tol) for k in range(n)]
        if 0 in e: continue
        if stok_O(B, O, e) or stok_O(B, O, [-v for v in e]): return True
    return False

def perron_orientation(O0, z, tol):
    s = [sgn(v, tol) for v in z]
    if 0 in s: return None
    return frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O0)

# ----------------------------------------------------------------------------------------------------------------
# seeds
# ----------------------------------------------------------------------------------------------------------------
def seed_orientation(B0, C):
    """orientation of B^t given by the c-vectors (columns of C): x -> y iff chi_0(c_x, c_y) != 0 (seed order)."""
    n = len(B0); U0 = companion(B0, tuple(range(n)))
    cv = [[C[i][j] for i in range(n)] for j in range(n)]
    G = [[sum(cv[a][i] * U0[i][j] * cv[b][j] for i in range(n) for j in range(n)) for b in range(n)] for a in range(n)]
    O = set()
    for a in range(n):
        for b in range(a + 1, n):
            if G[a][b] and G[b][a]: return None
            if G[a][b]: O.add((a, b))
            elif G[b][a]: O.add((b, a))
    return frozenset(O), G

def random_acyclic(n, rnd, weights=(0, 1, 1, 2, 3)):
    while True:
        u = [rnd.choice(weights) for _ in range(n * (n - 1) // 2)]
        B = from_upper(u, n)
        if is_connected(B): return B
