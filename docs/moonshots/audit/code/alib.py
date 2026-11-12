"""Independent audit library (does not import the moonshot code; imports nothing from the solver).

Conventions as in writeup/acyclicity.tex: B skew-symmetric, b_ij > 0 means i -> j; U(B,sigma)_ab = -b_{sigma_a sigma_b}
(a<b); c = -U^{-1} U^T; chi_U(x,y) = x^T U y; <x,y> = chi(x,y)+chi(y,x).
Eigen-data in mpmath (high precision), with a recorded decision margin so that float decisions can be audited."""
import itertools, random
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 80

# ------------------------------------------------------------------ integer linear algebra
def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def mv(A, v): return [sum(a * b for a, b in zip(r, v)) for r in A]

def inv_unitri_upper(U):
    n = len(U); X = eye(n)
    for j in range(n):
        for i in range(j - 1, -1, -1):
            X[i][j] = -sum(U[i][k] * X[k][j] for k in range(i + 1, j + 1))
    return X

def frac_inv(A):
    n = len(A); M = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]; pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [r[n:] for r in M]

def int_inv(A):
    X = frac_inv(A)
    if X is None: return None
    if any(x.denominator != 1 for r in X for x in r): return None
    return [[int(x) for x in r] for r in X]

# ------------------------------------------------------------------ quivers
def mutate(B, k):
    n = len(B); C = [r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k: C[i][j] = -B[i][j]
            else:
                a, b = B[i][k], B[k][j]
                C[i][j] = B[i][j] + (a * b if a > 0 and b > 0 else (-a * b if a < 0 and b < 0 else 0))
    return C

def ext_mutate(B, C, k):
    """principal coefficients: C has the c-vectors as columns (bottom half of the extended matrix)."""
    n = len(B); C2 = [r[:] for r in C]
    for i in range(n):
        for j in range(n):
            if j == k: C2[i][j] = -C[i][j]
            else:
                a, b = C[i][k], B[k][j]
                C2[i][j] = C[i][j] + (a * b if a > 0 and b > 0 else (-a * b if a < 0 and b < 0 else 0))
    return mutate(B, k), C2

def from_upper(u, n):
    B = [[0] * n for _ in range(n)]; t = 0
    for i in range(n):
        for j in range(i + 1, n): B[i][j] = u[t]; B[j][i] = -u[t]; t += 1
    return B

def upper(B): n = len(B); return tuple(B[i][j] for i in range(n) for j in range(i + 1, n))

def connected(B):
    n = len(B); seen = {0}; st = [0]
    while st:
        a = st.pop()
        for b in range(n):
            if B[a][b] and b not in seen: seen.add(b); st.append(b)
    return len(seen) == n

def is_acyclic(B):
    n = len(B); rem = set(range(n))
    while rem:
        src = [v for v in rem if all(B[u][v] <= 0 for u in rem)]
        if not src: return False
        rem.discard(src[0])
    return True

def rand_acyclic(n, W, rng, p=0.7):
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p: w = rng.randint(1, W); B[i][j] = w; B[j][i] = -w
        if connected(B): return B

def random_seed(B0, L, rng):
    n = len(B0); B = [r[:] for r in B0]; C = eye(n); prev = None; path = []
    for _ in range(L):
        k = rng.choice([v for v in range(n) if v != prev]); prev = k; path.append(k)
        B, C = ext_mutate(B, C, k)
    return B, C, path

def companion(B, order):
    n = len(B); return [[1 if a == b else (-B[order[a]][order[b]] if a < b else 0) for b in range(n)] for a in range(n)]

def coxeter(U): return [[-x for x in r] for r in mm(inv_unitri_upper(U), tr(U))]
def sym(U): return [[U[i][j] + U[j][i] for j in range(len(U))] for i in range(len(U))]

def seed_order(B0, C):
    """an order sigma making (chi_0(c_v, c_w)) upper unitriangular (a seed order, Prop seedorder) and the Gram X."""
    n = len(B0); U0 = companion(B0, list(range(n)))
    cols = [[C[i][v] for i in range(n)] for v in range(n)]
    X = [[sum(cols[v][i] * U0[i][j] * cols[w][j] for i in range(n) for j in range(n)) for w in range(n)] for v in range(n)]
    rem = set(range(n)); out = []
    while rem:
        c = [v for v in sorted(rem) if all(X[u][v] == 0 for u in rem if u != v)]
        if not c: return None, X
        out.append(c[0]); rem.discard(c[0])
    return out, X

# ------------------------------------------------------------------ char poly / spectral data
def charpoly(c):
    """exact integer characteristic polynomial det(xI - c), coefficients high -> low (Faddeev-LeVerrier)."""
    n = len(c); M = [[Fraction(0)] * n for _ in range(n)]; coeffs = [Fraction(1)]; I = eye(n)
    for k in range(1, n + 1):
        M = [[sum(Fraction(c[i][t]) * M[t][j] for t in range(n)) + coeffs[-1] * I[i][j] for j in range(n)] for i in range(n)]
        ck = -sum(sum(Fraction(c[i][t]) * M[t][i] for t in range(n)) for i in range(n)) / k
        coeffs.append(ck)
    return [int(x) for x in coeffs]

def adjugate_mp(A):
    n = len(A); out = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            minor = mp.matrix([[A[r, s] for s in range(n) if s != i] for r in range(n) if r != j]) if n > 1 else None
            out[i, j] = (-1) ** (i + j) * (mp.det(minor) if n > 1 else 1)
    return out

def poly_roots(coeffs):
    """all complex roots of a squarefree integer polynomial (high -> low), to working precision."""
    import numpy as np
    d = len(coeffs) - 1
    if d == 1: return [mp.mpc(-mp.mpf(coeffs[1]) / coeffs[0])]
    big = max(abs(c) for c in coeffs)
    try:
        return list(mp.polyroots(coeffs, maxsteps=3000, extraprec=4 * mp.mp.prec + 40 * d * len(str(big))))
    except mp.NoConvergence:
        pass
    f = lambda z: mp.polyval(coeffs, z)
    out = []
    for z0 in np.roots([float(c) for c in coeffs]):
        out.append(mp.findroot(f, mp.mpc(complex(z0)), tol=mp.mpf(10) ** (-mp.mp.dps + 5), maxsteps=200))
    return out

class Spec:
    """spectral data of an order: type in {'wild','unit','other'}; rho, lam_p, lam_m as mp vectors, with the
    solver's normalisation (first nonzero row of adj(rho - c) and of rho^{n-1} adj(rho^{-1} - c)) and sign rule."""
    def __init__(self, U):
        self.U = U; n = len(U); self.n = n; c = coxeter(U); self.c = c
        f = charpoly(c); self.f = f
        import sympy as sy
        x = sy.Symbol('x'); P = sy.Poly(f, x)
        _, facs = sy.factor_list(P)
        noncyc = [(g, e) for g, e in facs if not sy.Poly(g, x).is_cyclotomic]
        if not noncyc: self.type = 'unit'; return
        roots = []
        for g, e in facs:
            for z in poly_roots([int(cc) for cc in sy.Poly(g, x).all_coeffs()]):
                roots.append((z, e))
        roots.sort(key=lambda t: -abs(t[0]))
        r0, e0 = roots[0]
        if abs(mp.im(r0)) > mp.mpf(10) ** (-30) or mp.re(r0) <= 1 or e0 > 1 or abs(abs(roots[1][0]) - abs(r0)) < mp.mpf(10) ** (-30):
            self.type = 'other'; return
        rho = mp.re(r0); self.rho = rho
        C = mp.matrix(c)
        Ap = adjugate_mp(rho * mp.eye(n) - C); Am = adjugate_mp(mp.mpf(1) / rho * mp.eye(n) - C) * rho ** (n - 1)
        def first_row(A):
            for i in range(n):
                row = [A[i, j] for j in range(n)]
                if max(abs(x) for x in row) > mp.mpf(10) ** (-mp.mp.dps // 2): return row
        lp, lm = first_row(Ap), first_row(Am)
        Ui = inv_unitri_upper(U)
        ph = [a + b for a, b in zip(lp, lm)]
        q = sum(ph[j] * ph[k] * Ui[j][k] for j in range(n) for k in range(n))   # chi_U(x,x), x = U^{-T} ph
        self.flip = q < 0
        if q < 0: lm = [-x for x in lm]
        self.lp, self.lm = lp, lm; self.type = 'wild'
        self.qsign_margin = abs(q)

    def phi(self, theta):
        """the descent functional theta*lam_+ + lam_- (= s(s lam_+ + lam_-/s) for theta = s^2)."""
        return [theta * a + b for a, b in zip(self.lp, self.lm)]

    def breakpoints(self):
        return [-b / a for a, b in zip(self.lp, self.lm)]

def st_ok(U, eps):
    n = len(U)
    if any(e == 0 for e in eps): return False
    for a in range(n):
        for b in range(a + 1, n):
            if eps[a] == eps[b] and U[a][b] > 0: return False
            if eps[a] == -1 and eps[b] == 1 and U[a][b] != 0: return False
    return True

def G_set(sp):
    """intervals of G(sigma) in theta (open), as list of (lo, hi) with hi = mp.inf allowed."""
    raw = sorted(t for t in sp.breakpoints() if t > 0); bps = []
    for t in raw:   # merge algebraically equal breakpoints (coinciding walls) that differ by float noise
        if not bps or t - bps[-1] > mp.mpf(10) ** (-mp.mp.dps // 2) * t: bps.append(t)
    pts = [mp.mpf(0)] + bps + [mp.inf]; out = []
    for lo, hi in zip(pts[:-1], pts[1:]):
        mid = (lo + hi) / 2 if hi != mp.inf else (lo * 2 + 1)
        eps = [int(mp.sign(x)) for x in sp.phi(mid)]
        if st_ok(sp.U, eps) or st_ok(sp.U, [-e for e in eps]): out.append((lo, hi))
    return out

# ------------------------------------------------------------------ descent (own implementation)
def descent(U, Phi, N_cap=10 ** 5, rule='greedy', record=False):
    """greedy height descent (writeup Alg. 2). Phi = list of mp heights of e_1..e_n. Returns dict with kind in
    {obtuse, stuck, zero, cap}, G (rows), steps, minimal decision margin."""
    n = len(U); S = sym(U); G = eye(n); H = list(Phi); margin = mp.inf
    scale = max(abs(x) for x in H)
    for i in range(n):
        margin = min(margin, abs(H[i]) / scale)
        if abs(H[i]) < mp.mpf(10) ** (-mp.mp.dps // 2) * scale: return dict(kind='zero', G=G, steps=0, margin=margin)
        if H[i] < 0: G[i] = [-x for x in G[i]]; H[i] = -H[i]
    Gs = mm(mm(G, S), tr(G)); steps = 0; trace = []
    while steps < N_cap:
        best = None
        for i in range(n):
            for j in range(n):
                al = Gs[i][j]
                if i == j or al <= 0: continue
                val = 2 * H[i] - al * H[j]
                margin = min(margin, abs(val) / scale)
                if val > 0:
                    dec = min(al * H[j], val)
                    if best is None or dec > best[3]: best = (i, j, al, dec)
        if best is None:
            kind = 'stuck' if any(Gs[i][j] > 0 for i in range(n) for j in range(i + 1, n)) else 'obtuse'
            return dict(kind=kind, G=G, steps=steps, margin=margin, trace=trace)
        i, j, al, _ = best
        v = [G[i][k] - al * G[j][k] for k in range(n)]; hv = H[i] - al * H[j]; e = 1
        margin = min(margin, abs(hv) / scale)
        if abs(hv) < mp.mpf(10) ** (-mp.mp.dps // 2) * scale: return dict(kind='zero', G=G, steps=steps, margin=margin)
        if hv < 0: v = [-x for x in v]; hv = -hv; e = -1
        if record: trace.append((i, j, al, e, [r[:] for r in G]))
        G[i] = v; H[i] = hv
        for k in range(n):
            if k != i: Gs[i][k] = e * (Gs[i][k] - al * Gs[j][k]); Gs[k][i] = Gs[i][k]
        steps += 1
    return dict(kind='cap', G=G, steps=steps, margin=margin, trace=trace)

def gram(U, G): return mm(mm(G, U), tr(G))

def tri_order(Gm):
    n = len(Gm)
    if any(Gm[i][i] != 1 for i in range(n)): return None
    rem = set(range(n)); out = []
    while rem:
        c = [v for v in sorted(rem) if all(Gm[x][v] == 0 for x in rem if x != v)]
        if not c: return None
        out.append(c[0]); rem.discard(c[0])
    return out

def triangular_obtuse(U, G):
    Gm = gram(U, G); pi = tri_order(Gm)
    if pi is None: return None
    for a in range(len(pi)):
        for b in range(a + 1, len(pi)):
            if Gm[pi[a]][pi[b]] > 0: return None
    return pi

def certify_m(U, c, G, m):
    """Certify at a fixed m: rows = Gamma-coordinates of c^m e_k. -> sign vector or None."""
    n = len(U); Gi = int_inv(G)
    cm = eye(n)
    if m > 0:
        for _ in range(m): cm = mm(c, cm)
    elif m < 0:
        ci = int_inv(c)
        for _ in range(-m): cm = mm(ci, cm)
    Cm = mm(tr(cm), Gi); eps = []
    for r in Cm:
        if all(x >= 0 for x in r) and any(r): eps.append(1)
        elif all(x <= 0 for x in r) and any(r): eps.append(-1)
        else: return None
    if st_ok(U, eps) or st_ok(U, [-e for e in eps]): return eps
    return None

# ------------------------------------------------------------------ Lambda(B)
def chordless_cycles(B):
    n = len(B); out = []
    for k in range(3, n + 1):
        for Sset in itertools.combinations(range(n), k):
            if any(sum(1 for b in Sset if b != a and B[a][b]) != 2 for a in Sset): continue
            cyc = [Sset[0]]
            while len(cyc) < k:
                nxt = [b for b in Sset if B[cyc[-1]][b] and b not in cyc]
                if not nxt: break
                cyc.append(nxt[0])
            if len(cyc) == k and B[cyc[-1]][cyc[0]]: out.append(cyc)
    return out

def winding(B, cyc, pos):
    k = len(cyc); w = 0
    for i in range(k):
        a, b = cyc[i], cyc[(i + 1) % k]
        if B[a][b] > 0 and pos[a] > pos[b]: w += 1
        if B[a][b] < 0 and pos[a] < pos[b]: w -= 1
    return w

def in_Lambda(B, order, cycles):
    pos = {v: i for i, v in enumerate(order)}
    for cyc in cycles:
        k = len(cyc)
        fwd = all(B[cyc[i]][cyc[(i + 1) % k]] > 0 for i in range(k))
        bwd = all(B[cyc[i]][cyc[(i + 1) % k]] < 0 for i in range(k))
        tgt = 1 if fwd else (-1 if bwd else 0)
        if winding(B, cyc, pos) != tgt: return False
    return True

def orientation(B, order):
    pos = {v: i for i, v in enumerate(order)}; n = len(B)
    return frozenset((v, w) for v in range(n) for w in range(n) if B[v][w] and pos[v] < pos[w])

def Lambda_classes(B):
    """one linear order per class (= acyclic orientation) of Lambda(B); brute force over n! orders."""
    n = len(B); cyc = chordless_cycles(B); seen = {}
    for o in itertools.permutations(range(n)):
        if in_Lambda(B, o, cyc): seen.setdefault(orientation(B, o), o)
    return list(seen.values())

# ------------------------------------------------------------------ Perron data of an acyclic quiver (topological labels)
class AcyclicPerron:
    """Q0 with b_ij >= 0 for i<j. y_p, y_m positive eigenvectors of Phi for rho^{+-1}; p, q functionals."""
    def __init__(self, B0):
        n = len(B0); self.n = n; self.U0 = companion(B0, list(range(n))); self.Phi = coxeter(self.U0)
        P = mp.matrix(self.Phi); E, ER = mp.eig(P)
        k = max(range(n), key=lambda i: mp.re(E[i])); self.rho = mp.re(E[k])
        km = min(range(n), key=lambda i: abs(E[i] - 1 / self.rho))
        yp = [mp.re(ER[i, k]) for i in range(n)]; ym = [mp.re(ER[i, km]) for i in range(n)]
        if yp[0] < 0: yp = [-x for x in yp]
        if ym[0] < 0: ym = [-x for x in ym]
        self.yp, self.ym = yp, ym
    def chi(self, x, y): return sum(x[i] * self.U0[i][j] * y[j] for i in range(self.n) for j in range(self.n))
    def p(self, w): return -self.chi(self.ym, w)
    def q(self, w): return -self.chi(self.yp, w)
    def transjective(self, w): return self.p(w) * self.q(w) > 0

# ------------------------------------------------------------------ depth in a chamber
def depth_in(G, U, v):
    """Brink-Howlett depth of v (in U-coordinates) w.r.t. the simple system given by the rows of G (sign-normalised
    so that v is a nonnegative combination). Returns None if v is not sign-coherent in that basis."""
    n = len(U); Gi = frac_inv(G)
    x = [sum(Fraction(v[a]) * Gi[a][i] for a in range(n)) for i in range(n)]
    if any(t.denominator != 1 for t in x): return None
    x = [int(t) for t in x]
    if all(t <= 0 for t in x): x = [-t for t in x]
    if any(t < 0 for t in x): return None
    S = mm(mm(G, sym(U)), tr(G)); d = 1
    while sum(x) > 1:
        for k in range(n):
            pr = sum(x[i] * S[i][k] for i in range(n))
            if pr > 0: x[k] -= pr; d += 1; break
        else: return None
        if any(t < 0 for t in x): return None
    return d
