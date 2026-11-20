"""Exact simulation of the user's Sage implementation (v2, 2026-11-20) and comparison with the
paper's checks (obtuse end, triangular Gram, certificate). mpmath at 60 digits for heights; all
lattice data exact integers."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as MA
from mpmath import mp, mpf, matrix as mpm, polyroots, mpc
mp.dps = 60

def mat_mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
def inv_unitri(U):
    n = len(U); X = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in range(j - 1, -1, -1):
            X[i][j] = -sum(U[i][k] * X[k][j] for k in range(i + 1, j + 1))
    return X
def companion(B, order):
    n = len(B); return [[1 if a == b else (-B[order[a]][order[b]] if a < b else 0) for b in range(n)] for a in range(n)]

def charpoly(c):
    import sympy
    return [int(x) for x in sympy.Matrix(c).charpoly().all_coeffs()]

def left_eigvec(c, lam):
    # nonzero row v with v c = lam v, normalized like Sage (first nonzero entry = 1)
    n = len(c); M = mpm([[c[j][i] - (lam if i == j else 0) for j in range(n)] for i in range(n)])
    # null vector by Gaussian elimination with pivoting
    A = [[M[i, j] for j in range(n)] for i in range(n)]
    piv_cols = []; r = 0
    for col in range(n):
        p = max(range(r, n), key=lambda i: abs(A[i][col])) if r < n else None
        if p is None or abs(A[p][col]) < mpf(10) ** (-40): continue
        A[r], A[p] = A[p], A[r]
        for i in range(n):
            if i != r:
                f = A[i][col] / A[r][col]; A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        piv_cols.append(col); r += 1
    free = [j for j in range(n) if j not in piv_cols]
    assert len(free) == 1, "eigenspace not 1-dim"
    f = free[0]; v = [mpf(0)] * n; v[f] = mpf(1)
    for i, col in enumerate(piv_cols): v[col] = -A[i][f] / A[i][col]
    first = next(x for x in v if abs(x) > mpf(10) ** (-40))
    return [x / first for x in v]

def beacon(U, s):
    n = len(U); c = [[-x for x in row] for row in mat_mul(inv_unitri(U), T(U))]
    try:
        roots = polyroots(charpoly(c), maxsteps=500, extraprec=300)
    except Exception:
        import sympy
        xs = sympy.Symbol('x'); P = sympy.Poly(charpoly(c), xs)
        if P.degree() > 0 and sympy.degree(sympy.gcd(P, P.diff(xs))) > 0:
            return None, "assert: eigen tie (repeated eigenvalues)"
        roots = [mpc(complex(r)) for r in sympy.Poly(charpoly(c), xs).nroots(n=50)]
    roots = sorted(roots, key=lambda z: abs(z))
    lp, lm = roots[-1], roots[0]
    if not abs(abs(roots[-2]) - abs(lp)) > mpf(10) ** (-30) or abs(abs(lp) - abs(1 / lm)) > 1e-4:
        return None, "assert: eigen tie / unexpected eigenvalues"
    if abs(mpc(lp).imag) > mpf(10) ** (-30): return None, "assert: unexpected entry (complex)"
    vp = left_eigvec(c, mpc(lp).real); vm = left_eigvec(c, mpc(lm).real)
    w = [vp[k] + vm[k] for k in range(n)]
    UiT = T(inv_unitri(U)); x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
    wx = sum(w[i] * x[i] for i in range(n))
    if wx < 0: vm = [-t for t in vm]
    if abs(wx) < mpf(10) ** (-40): return None, "assert: w*x == 0"
    return [s * vp[k] + vm[k] / s for k in range(n)], None

def user_run(U, s=mpf('1.12'), max_steps=2000, trace=False):
    n = len(U); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    bv, err = beacon(U, s)
    if err: return dict(error=err)
    ht = lambda v: sum(v[k] * bv[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-t for t in v] if ht(v) < 0 else v for v in C]
    steps = []
    for st in range(max_steps):
        done = True
        for i, j in itertools.product(range(n), repeat=2):
            if i == j: continue
            a = sum(C[i][p] * A[p][q] * C[j][q] for p in range(n) for q in range(n))
            r = [C[i][k] - C[j][k] * a for k in range(n)]
            if abs(ht(r)) < ht(C[i]) * (1 - mpf(10) ** (-40)):
                old = ht(C[i]); r = [-t for t in r] if ht(r) < 0 else r
                C[i] = r; steps.append((i, j, a, float(old), float(ht(r)))); done = False
                break
        if done: break
    else:
        return dict(error="no termination within %d steps" % max_steps, steps=steps)
    B = [[U[j][i] - U[i][j] for j in range(n)] for i in range(n)]   # B = U^T - U
    R = [[sum(C[i][p] * B[p][q] * C[j][q] for p in range(n) for q in range(n)) for i in range(n)] for j in range(n)]
    G = [[sum(C[a][p] * U[p][q] * C[b][q] for p in range(n) for q in range(n)) for b in range(n)] for a in range(n)]
    pairing = [[G[a][b] + G[b][a] for b in range(n)] for a in range(n)]
    return dict(C=C, steps=steps, heights=[float(ht(v)) for v in C], R=R, G=G, pairing=pairing,
                R_acyclic=MA.is_acyclic(R), obtuse=all(pairing[a][b] <= 0 for a in range(n) for b in range(n) if a != b),
                tri=tri_order(G))

def tri_order(G):
    n = len(G); rem = set(range(n)); order = []
    if any(G[i][i] != 1 for i in range(n)): return None
    while rem:
        cand = [v for v in rem if all(G[x][v] == 0 for x in rem if x != v)]
        if not cand: return None
        order.append(min(cand)); rem.discard(min(cand))
    if any(G[order[a]][order[b]] > 0 for a in range(n) for b in range(a + 1, n)): return None
    return order

def st_ok(U, eps):
    n = len(U)
    for a in range(n):
        for b in range(a + 1, n):
            if eps[a] == eps[b] and U[a][b] > 0: return (a, b, 'same-sign pair with U_ab > 0')
            if eps[a] == -1 and eps[b] == 1 and U[a][b] != 0: return (a, b, 'negative before positive with U_ab != 0')
    return None

def cert_report(U, C, window=6):
    import sympy
    n = len(U); c = sympy.Matrix(U).inv() * sympy.Matrix(U).T * -1
    Gi = sympy.Matrix(C).inv(); out = []
    for m in [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6][:2 * window + 1]:
        Cm = (c ** m).T * Gi
        rows = [list(Cm.row(k)) for k in range(n)]
        sc = []
        for r in rows:
            if all(x >= 0 for x in r) and any(x != 0 for x in r): sc.append(1)
            elif all(x <= 0 for x in r) and any(x != 0 for x in r): sc.append(-1)
            else: sc.append(0)
        viol = None
        if 0 not in sc:
            v1 = st_ok(U, sc); v2 = st_ok(U, [-e for e in sc])
            viol = None if (v1 is None or v2 is None) else v1
            if viol is None: return dict(certified=True, m=m, rows=[[int(x) for x in r] for r in rows], signs=sc)
        out.append((m, [[int(x) for x in r] for r in rows], sc, viol))
    return dict(certified=False, attempts=out)
