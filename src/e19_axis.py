"""E19': Coxeter-axis tools.
 U = unitriangular companion (U_ab = -b_{s_a s_b}, a<b), c = -U^{-1}U^T, l^+- = left eigenvectors of c for rho^{+-1}.
 sign test (Criterion E), height descent (Algorithm BO), reflection classes of acyclic quivers."""
import sys, random, itertools
from fractions import Fraction
from mpmath import mp, mpf, mpc, polyroots, matrix as mpm, det as mpdet
mp.dps = 120

def mul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def ident(n): return [[int(i == j) for j in range(n)] for i in range(n)]

def mat_from_tuple(q, n):
    B = [[0]*n for _ in range(n)]; p = 0
    for i in range(n):
        for j in range(i+1, n):
            B[i][j] = q[p]; B[j][i] = -q[p]; p += 1
    return B
def tuple_from_mat(B):
    n = len(B); return tuple(B[i][j] for i in range(n) for j in range(i+1, n))

def mutate(B, k):
    n = len(B); B2 = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == k or j == k: B2[i][j] = -B[i][j]
            else:
                a, b = B[i][k], B[k][j]
                B2[i][j] = B[i][j] + (a*b if (a > 0 and b > 0) else (-a*b if (a < 0 and b < 0) else 0))
    return B2
def mutate_ext(B, C, k):
    n = len(B); B2 = mutate(B, k); C2 = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if j == k: C2[i][j] = -C[i][j]
            else:
                a, b = C[i][k], B[k][j]
                C2[i][j] = C[i][j] + (a*b if (a > 0 and b > 0) else (-a*b if (a < 0 and b < 0) else 0))
    return B2, C2

def companion(B, order):
    n = len(B)
    return [[1 if a == b else (-B[order[a]][order[b]] if a < b else 0) for b in range(n)] for a in range(n)]
def inv_unitri(U):
    n = len(U); X = [[0]*n for _ in range(n)]
    for j in range(n):
        for i in range(n-1, -1, -1):
            X[i][j] = int(i == j) - sum(U[i][k]*X[k][j] for k in range(i+1, n))
    return X
def coxeter(U): return [[-x for x in r] for r in mul(inv_unitri(U), tr(U))]

def charpoly(A):
    """Faddeev-LeVerrier; returns integer coefficients [1, c1, ..., cn] of det(x - A)."""
    n = len(A); M = ident(n); cs = [1]
    for k in range(1, n+1):
        AM = mul(A, M)
        c = -Fraction(sum(AM[i][i] for i in range(n)), k)
        cs.append(c)
        M = [[AM[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    assert all(c.denominator == 1 for c in cs[1:])
    return [int(c) for c in cs]

def _sdet(M):
    try: return mpdet(M)
    except (TypeError, ZeroDivisionError): return mpf(0)   # mpmath LU fails on an exactly zero column

def kernel_vec(M):
    """kernel vector of a numerically singular n x n mp matrix (rank n-1) via cofactors."""
    n = M.rows; best = None
    for r in range(n):
        v = []
        for j in range(n):
            sub = mpm(n-1, n-1); ii = 0
            for i in range(n):
                if i == r: continue
                jj = 0
                for l in range(n):
                    if l == j: continue
                    sub[ii, jj] = M[i, l]; jj += 1
                ii += 1
            v.append((-1)**(r+j) * _sdet(sub) if n > 1 else mpf(1))
        nv = max(abs(x) for x in v)
        if best is None or nv > best[0]: best = (nv, v)
    return best[1]

def axis_data(U):
    """returns (rho, lp, lm) with lp, lm left eigenvectors of c = -U^{-1}U^T for rho, 1/rho; None if the spectral radius is not a
    simple real eigenvalue > 1."""
    n = len(U); c = coxeter(U); cp = charpoly(c)
    try: roots = polyroots(cp, maxsteps=2000, extraprec=400)
    except Exception: return None
    roots = sorted(roots, key=lambda z: -abs(z))
    rho = roots[0]
    if abs(rho.imag) > mpf(10)**(-60) or rho.real <= 1 + mpf(10)**(-40): return None
    if len(roots) > 1 and abs(abs(roots[1]) - abs(rho)) < mpf(10)**(-40): return None
    rho = rho.real
    Um = mpm(U); Ut = Um.T
    def left(mu):   # l = y^T U with (U^T + mu^{-1} U) y = 0  (y right eigenvector for 1/mu)
        y = kernel_vec(Ut + Um/mu)
        return [sum(y[i]*Um[i, j] for i in range(n)) for j in range(n)]
    lp, lm = left(rho), left(1/rho)
    cm = mpm(c)
    for l, mu in ((lp, rho), (lm, 1/rho)):   # residual check  l c = mu l
        res = max(abs(sum(l[i]*cm[i, j] for i in range(n)) - mu*l[j]) for j in range(n))
        assert res < mpf(10)**(-50) * max(abs(x) for x in l), "eigenvector residual"
    return rho, lp, lm

def sgn(x, eps=mpf(10)**(-40)): return 1 if x > eps else (-1 if x < -eps else 0)

def st_ok(U, eps):
    """Speyer-Thomas sign conditions in the calibrated convention: same sign a<b: u_ab<=0; negative before positive: u_ab = 0."""
    n = len(U)
    if any(e == 0 for e in eps): return False
    for a in range(n):
        for b in range(a+1, n):
            if eps[a] == eps[b] and U[a][b] > 0: return False
            if eps[a] == -1 and eps[b] == 1 and U[a][b] != 0: return False
    return True

def sign_test(U):
    """Criterion E: list of the asymptotic patterns (tagged) that satisfy the S-T conditions."""
    ad = axis_data(U)
    if ad is None: return None
    rho, lp, lm = ad
    out = []
    for name, l in (('+', lp), ('-', lm)):
        scale = max(abs(x) for x in l)
        e = [sgn(x/scale) for x in l]
        for g in (1, -1):
            if st_ok(U, [g*x for x in e]): out.append((name, g, tuple(g*x for x in e)))
    return out

def descent(U, phi, maxsteps=200000):
    """height descent w.r.t. functional phi (list of mp numbers). returns (Gamma columns as list of int vectors, steps) or None."""
    n = len(U); S = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    G = [[int(i == j) for i in range(n)] for j in range(n)]          # G[i] = i-th vector
    def ht(v): return sum(phi[k]*v[k] for k in range(n))
    def ip(v, w): return sum(v[i]*S[i][j]*w[j] for i in range(n) for j in range(n))
    h = [ht(v) for v in G]
    for i in range(n):
        if h[i] < 0: G[i] = [-x for x in G[i]]; h[i] = -h[i]
    steps = 0
    while steps < maxsteps:
        best = None
        for i in range(n):
            for j in range(n):
                if i == j: continue
                a = ip(G[i], G[j])
                if a <= 0: continue
                nh = abs(h[i] - a*h[j])
                if nh < h[i] and (best is None or h[i] - nh > best[0]): best = (h[i] - nh, i, j, a)
        if best is None:
            acute = any(ip(G[i], G[j]) > 0 for i in range(n) for j in range(i+1, n))
            return (G, steps, not acute)
        _, i, j, a = best
        G[i] = [G[i][k] - a*G[j][k] for k in range(n)]; h[i] = ht(G[i])
        if h[i] < 0: G[i] = [-x for x in G[i]]; h[i] = -h[i]
        steps += 1
    return None

def gram(U, G):
    n = len(U)
    return [[sum(G[i][a]*U[a][b]*G[j][b] for a in range(n) for b in range(n)) for j in range(n)] for i in range(n)]

def tri_order(Gm):
    """order pi making the Gram matrix upper unitriangular, or None."""
    n = len(Gm); rem = set(range(n)); order = []
    if any(Gm[i][i] != 1 for i in range(n)): return None
    while rem:
        c = [v for v in rem if all(Gm[x][v] == 0 for x in rem if x != v)]
        if not c: return None
        v = min(c); order.append(v); rem.discard(v)
    return order

def is_acyclic(B):
    n = len(B); rem = set(range(n))
    while rem:
        s = [v for v in rem if all(B[v][w] <= 0 for w in rem)]
        if not s: return False
        rem.discard(s[0])
    return True

def canon(B):
    n = len(B); best = None
    for p in itertools.permutations(range(n)):
        t = tuple(B[p[i]][p[j]] for i in range(n) for j in range(i+1, n))
        if best is None or t < best: best = t
    return best

def refl_class(B):
    """canonical representative of the sink/source reflection class of an acyclic quiver."""
    n = len(B); seen = {canon(B): B}; stack = [B]
    while stack:
        X = stack.pop()
        for v in range(n):
            if all(X[v][w] <= 0 for w in range(n)) or all(X[v][w] >= 0 for w in range(n)):
                Y = mutate(X, v); cY = canon(Y)
                if cY not in seen: seen[cY] = Y; stack.append(Y)
    return min(seen)

def bo(U, tries=(1, 3, mpf(1)/3, 10, mpf(1)/10), verbose=False, rels=(1, -1), maxsteps=200000):
    """Algorithm BO: try to find an obtuse root basis Gamma with triangular Gram matrix. returns dict or None."""
    ad = axis_data(U)
    if ad is None: return None
    rho, lp, lm = ad; n = len(U)
    sp, sm = max(abs(x) for x in lp), max(abs(x) for x in lm)
    res = {'obtuse_nontri': 0, 'stuck': 0, 'timeout': 0, 'log': []}
    for rel in rels:
        for s in tries:
            phi = [s*lp[k]/sp + rel*lm[k]/sm/s for k in range(n)]
            d = descent(U, phi, maxsteps)
            if d is None: res['timeout'] += 1; res['log'].append((rel, float(s), 'timeout')); continue
            G, steps, obt = d
            if not obt: res['stuck'] += 1; res['log'].append((rel, float(s), 'stuck', steps)); continue
            Gm = gram(U, G); pi = tri_order(Gm)
            if pi is None: res['obtuse_nontri'] += 1; res['log'].append((rel, float(s), 'obtuse_nontri', steps, G)); continue
            B = [[0]*n for _ in range(n)]
            for a in range(n):
                for b in range(a+1, n):
                    i, j = pi[a], pi[b]; B[i][j] = -Gm[i][j]; B[j][i] = Gm[i][j]
            if any(B[pi[a]][pi[b]] < 0 for a in range(n) for b in range(a+1, n)): res['obtuse_nontri'] += 1; continue
            res.update(Gamma=G, order=pi, B=B, steps=steps, rel=rel, s=s)
            return res
    return res

def rand_acyclic(n, W, rnd, connected=True):
    while True:
        q = [rnd.randint(0, W) for _ in range(n*(n-1)//2)]
        B = mat_from_tuple(q, n)
        if connected:
            seen = {0}; st = [0]
            while st:
                i = st.pop()
                for j in range(n):
                    if B[i][j] and j not in seen: seen.add(j); st.append(j)
            if len(seen) < n: continue
        return B

def T1(trials=300, seed=1):
    """is the fundamental chamber on the Coxeter axis?  exists s: s^2 l^+_i + l^-_i > 0 for all i (some relative sign)."""
    rnd = random.Random(seed); stats = {}
    for t in range(trials):
        n = rnd.choice([3, 4, 5, 6]); B = rand_acyclic(n, rnd.choice([2, 3, 5]), rnd)
        U = companion(B, list(range(n))); ad = axis_data(U)
        if ad is None: stats['nonwild'] = stats.get('nonwild', 0) + 1; continue
        rho, lp, lm = ad; found = False
        for e1 in (1, -1):
            for e2 in (1, -1):
                lo, hi = mpf(0), mpf('inf'); ok = True
                for i in range(n):
                    a, b = e1*lp[i], e2*lm[i]      # need x*a + b > 0, x = s^2 > 0
                    if a > 0: lo = max(lo, -b/a)
                    elif a < 0: hi = min(hi, -b/a)
                    elif b <= 0: ok = False
                if ok and lo < hi: found = True
        key = ('onaxis' if found else 'OFFAXIS', n)
        stats[key] = stats.get(key, 0) + 1
        if not found and stats[key] <= 3: print("  off-axis example", tuple_from_mat(B))
    print("T1", sorted(stats.items(), key=str))

if __name__ == '__main__':
    T1()
