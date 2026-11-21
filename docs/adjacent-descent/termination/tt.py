"""Tools for the termination study of the adjacent descent (docs/adjacent-descent/TERMINATION.md).
Eigen data with the sign rule, beacon psi_s, adjacent descent with move policies, block descents."""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf, mpc, polyroots, sqrt, eigsy, matrix as mpmat

def coxeter(U):
    return [[-x for x in row] for row in S.mat_mul(S.inv_unitri(U), S.T(U))]

def left_eigvec(c, lam):
    """Row v with v c = lam v, first nonzero entry 1 (Sage echelon normalization). Tolerance ~10^(-dps/2)."""
    n = len(c); A = [[c[j][i] - (lam if i == j else 0) for j in range(n)] for i in range(n)]
    scale = max(abs(x) for r in A for x in r); tol = scale * mpf(10) ** (-mp.dps // 2)
    piv_cols = []; r = 0
    for col in range(n):
        if r >= n: break
        p = max(range(r, n), key=lambda i: abs(A[i][col]))
        if abs(A[p][col]) < tol: continue
        A[r], A[p] = A[p], A[r]
        for i in range(n):
            if i != r:
                f = A[i][col] / A[r][col]; A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        piv_cols.append(col); r += 1
    free = [j for j in range(n) if j not in piv_cols]
    if len(free) != 1: return None
    f = free[0]; v = [mpf(0)] * n; v[f] = mpf(1)
    for i, col in enumerate(piv_cols): v[col] = -A[i][f] / A[i][col]
    first = next(x for x in v if abs(x) > tol)
    return [x / first for x in v]

def eigdata(U):
    """(rho, lp, lm) with lp c = rho lp, lm c = lm/rho, Sage-like normalization, sign rule applied:
    chi_U(x,x) > 0 for x = U^{-T}(lp+lm). Returns None if rho is not a strictly dominant real eigenvalue."""
    n = len(U); c = coxeter(U)
    try:
        roots = sorted(polyroots(S.charpoly(c), maxsteps=2000, extraprec=6 * mp.dps), key=lambda z: abs(z))
    except Exception:
        return None
    lp, lm = roots[-1], roots[0]
    if abs(abs(roots[-2]) - abs(lp)) < mpf(10) ** (-mp.dps // 3): return None
    if abs(mpc(lp).imag) > mpf(10) ** (-mp.dps // 3): return None
    rho = mpc(lp).real
    if abs(rho) <= 1 + mpf(10) ** (-10): return None
    vp = left_eigvec(c, rho); vm = left_eigvec(c, 1 / rho)
    if vp is None or vm is None: return None
    w = [vp[k] + vm[k] for k in range(n)]
    UiT = S.T(S.inv_unitri(U)); x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
    wx = sum(w[i] * x[i] for i in range(n))
    if abs(wx) < mpf(10) ** (-mp.dps // 2): return None
    if wx < 0: vm = [-t for t in vm]
    return rho, vp, vm

def beacon(ed, s):
    rho, vp, vm = ed; return [s * vp[k] + vm[k] / s for k in range(len(vp))]

def signature(U):
    n = len(U); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    ev = list(eigsy(mpmat(A), eigvals_only=True))
    tol = mpf(10) ** (-mp.dps // 2)
    return (sum(e > tol for e in ev), sum(e < -tol for e in ev), sum(abs(e) <= tol for e in ev))

def chi(U, x, y):
    n = len(U); return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n) if U[i][j])

def prec_matrix(Gm):
    n = len(Gm); R = [[False] * n for _ in range(n)]
    for a in range(n - 1, -1, -1):
        for b in range(a + 1, n):
            if Gm[a][b] != 0 or any(Gm[a][r] != 0 and R[r][b] for r in range(a + 1, b)):
                R[a][b] = True
    return R

def moves(Gm, h, R, tol):
    """All admissible moves (decrease, a, b, kind, alpha)."""
    n = len(Gm); out = []
    for a in range(n):
        for b in range(a + 1, n):
            al = Gm[a][b]
            if al <= 0: continue
            if any(R[a][r] and R[r][b] for r in range(a + 1, b)): continue
            for kind in (1, 2):
                old, new = (h[b], abs(h[b] - al * h[a])) if kind == 1 else (h[a], abs(h[a] - al * h[b]))
                if new < old * (1 - tol): out.append((old - new, a, b, kind, al))
    return out

def apply_move(G, Gm, R, mv, ht):
    _, a, b, kind, al = mv; n = len(G)
    mid = list(range(a + 1, b))
    L = [r for r in mid if R[r][b]]; Mi = [r for r in mid if not R[r][b]]
    order = list(range(a)) + L + [a, b] + Mi + list(range(b + 1, n))
    G = [G[i] for i in order]; p = a + len(L)
    x, y = G[p], G[p + 1]
    if kind == 1:
        v = [y[k] - al * x[k] for k in range(len(x))]; v = [-t for t in v] if ht(v) < 0 else v
        G[p], G[p + 1] = v, x
    else:
        v = [x[k] - al * y[k] for k in range(len(x))]; v = [-t for t in v] if ht(v) < 0 else v
        G[p], G[p + 1] = y, v
    return G

def descent(U, phi, max_steps=5000, policy='greedy', rng=None, tol=None, start=None, trace=None):
    """Adjacent descent on the lattice of U with functional phi (list). policy: greedy | first | random | last."""
    n = len(U); tol = mpf(10) ** (-(mp.dps * 2) // 3) if tol is None else tol
    ht = lambda v: sum(phi[k] * v[k] for k in range(n) if v[k])
    G = [list(v) for v in start] if start else [[int(i == j) for j in range(n)] for i in range(n)]
    G = [[-x for x in v] if ht(v) < 0 else v for v in G]
    for step in range(max_steps):
        Gm = [[chi(U, G[a], G[b]) for b in range(n)] for a in range(n)]
        R = prec_matrix(Gm); h = [ht(v) for v in G]
        mv = moves(Gm, h, R, tol)
        if not mv:
            obt = all(Gm[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
            return ('obtuse' if obt else 'stall'), G, step
        if policy == 'greedy': m = max(mv, key=lambda t: t[0])
        elif policy == 'first': m = mv[0]
        elif policy == 'last': m = mv[-1]
        else: m = rng.choice(mv)
        if trace is not None: trace.append((m, [float(x) for x in h]))
        G = apply_move(G, Gm, R, m, ht)
    return 'timeout', G, max_steps

def companion(B, order): return S.companion(B, order)
