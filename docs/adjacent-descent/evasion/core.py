"""Core tools for the evasion search (docs/adjacent-descent/EVASION.md).

Simulator of the user's first-found adjacent descent (user-impl/is_mutation_acyclic_adj.sage,
descend_adjacent) on the pair (S, h):
  S = symmetric A-Gram matrix of the current vectors (S[a][b] = G_ab for a < b, Gram upper unitriangular),
  h = heights, as EXACT integers for a fixed-point beacon psi~ = round(psi * 10^D).
Moves are linear, so S, h and the vectors C update exactly.  Ties |h_m - al h_p| = h_m up to relative
10^(-2D/3) count as inadmissible (as termination/ff.py; exact ties come from V).
The candidate detector (three current vectors with pairwise Gram entries +-2 and product +8) and rule R1
are evaluated on every state (before each step) and only RECORDED (first firing step); the run itself
is the user's run, unaltered.
"""
import sys, itertools
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
from mpmath import mp, mpf
import robust_beacon as RB


def s_value(s, n):
    if s == 'alg': return mpf(2) ** (mpf(1) / (2 * (n + 1)))
    if isinstance(s, Fraction): return mpf(s.numerator) / s.denominator
    if isinstance(s, str) and '/' in s:
        a, b = s.split('/'); return mpf(int(a)) / int(b)
    return mpf(s)


def beacon_rel(U, s):
    """as robust_beacon.beacon, but 'first nonzero entry' uses a RELATIVE threshold (10^(-dps/2) * max|v|)."""
    import user_v2_sim as S
    from mpmath import eig, matrix as mpm
    n = len(U); c = [[-x for x in row] for row in S.mat_mul(S.inv_unitri(U), S.T(U))]
    E, ER = eig(mpm([[c[j][i] for j in range(n)] for i in range(n)]))
    idx = sorted(range(n), key=lambda k: abs(E[k]))
    kp, km = idx[-1], idx[0]
    if abs(abs(E[idx[-2]]) - abs(E[kp])) < mpf(10) ** (-mp.dps // 2): return None, 'tie'
    if abs(E[kp].imag) > mpf(10) ** (-mp.dps // 2): return None, 'complex'
    def norm(k):
        v = [ER[r, k].real for r in range(n)]
        mx = max(abs(x) for x in v)
        f = next(x for x in v if abs(x) > mpf(10) ** (-mp.dps // 2) * mx)
        return [x / f for x in v]
    vp, vm = norm(kp), norm(km)
    w = [vp[k] + vm[k] for k in range(n)]
    UiT = S.T(S.inv_unitri(U)); x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
    wx = sum(w[i] * x[i] for i in range(n))
    if abs(wx) < mpf(10) ** (-mp.dps // 3) * (1 + max(abs(t) for t in w)) ** 2: return None, 'wx=0'
    if wx < 0: vm = [-t for t in vm]
    return [s * vp[k] + vm[k] / s for k in range(n)], None


def psi_float(U, s, dps):
    """beacon psi (list of mpf) at working precision dps, or (None, reason)."""
    mp.dps = dps
    n = len(U)
    try:
        psi, err = beacon_rel(U, s_value(s, n))
    except Exception as e:
        return None, 'exc ' + type(e).__name__
    return psi, err


def psi_fixed(U, s, D, extra=40, psi=None):
    """integer fixed-point beacon round(psi * 10^D)."""
    old = mp.dps
    if psi is None:
        psi, err = psi_float(U, s, D + extra)
        if psi is None:
            mp.dps = old; return None, err
    else:
        mp.dps = D + extra
    sc = mpf(10) ** D
    out = [int(mp.nint(x * sc)) for x in psi]
    mp.dps = old
    return out, None


def prec_rel(S, n):
    P = [[False] * n for _ in range(n)]
    for a in range(n - 1, -1, -1):
        Pa = P[a]; Sa = S[a]
        for b in range(a + 1, n):
            if Sa[b] != 0: Pa[b] = True
            else:
                for r in range(a + 1, b):
                    if Pa[r] and P[r][b]: Pa[b] = True; break
    return P


def triple_fire(S, n):
    """first rank-1 triple (a,b,c) among current vectors: |S| = 2 pairwise, product +8."""
    for a in range(n):
        Sa = S[a]
        for b in range(a + 1, n):
            x = Sa[b]
            if x != 2 and x != -2: continue
            for c in range(b + 1, n):
                y = Sa[c]
                if y != 2 and y != -2: continue
                z = S[b][c]
                if (z == 2 or z == -2) and x * y * z == 8: return (a, b, c)
    return None


def r1_fire(S, h, n, D):
    """R1: pair with A = al >= 3 and psi(x) = mu psi(y), mu^2 - al mu + 1 = 0 (relative 10^(-D/2))."""
    thr = 10 ** (D // 2)
    for a in range(n):
        for b in range(a + 1, n):
            al = S[a][b]
            if al >= 3 or al <= -3:
                q = h[a] * h[a] - al * h[a] * h[b] + h[b] * h[b]
                if abs(q) * thr < abs(h[a] * h[b]): return (a, b, al)
    return None


def run(U, psi, D, cap=4000, start=None, keep_C=True, tail=0, stop_on_detect=False, r1=True, kblock=None):
    """User's first-found run with integer beacon psi (units 10^-D).
    start: optional list of starting vectors (rows); default identity (as the user).
    Returns dict with status in {obtuse, stall, cap, zero}, steps, first detector firings, final data."""
    n = len(U)
    A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    if start is None:
        C = [[int(i == j) for j in range(n)] for i in range(n)]
    else:
        C = [list(v) for v in start]
    h = [sum(psi[k] * v[k] for k in range(n) if v[k]) for v in C]
    S = [[sum(C[a][i] * A[i][j] * C[b][j] for i in range(n) for j in range(n) if C[a][i] and C[b][j])
          for b in range(n)] for a in range(n)]
    # normalize
    for i in range(n):
        if h[i] < 0:
            h[i] = -h[i]; C[i] = [-x for x in C[i]]
            for j in range(n):
                if j != i: S[i][j] = -S[i][j]; S[j][i] = -S[j][i]
    zthr = 10 ** (D // 3)
    tolden = 10 ** ((2 * D) // 3)
    info = {'triple': None, 'R1': None, 'zero': None, 'moves': [], 'last_out': None, 'n_out': 0}
    ident = list(range(n))
    hmax0 = max(h)
    step = 0
    while True:
        if info['zero'] is None and min(h) < zthr: info['zero'] = step
        if info['triple'] is None:
            t = triple_fire(S, n)
            if t is not None:
                info['triple'] = (step, t)
                if stop_on_detect: info['status'] = 'detect'; break
        if r1 and info['R1'] is None:
            t = r1_fire(S, h, n, D)
            if t is not None:
                info['R1'] = (step, t)
        if step >= cap: info['status'] = 'cap'; break
        P = prec_rel(S, n)
        mv = None
        for a in range(n - 1):
            Sa = S[a]; Pa = P[a]
            for b in range(a + 1, n):
                al = Sa[b]
                if al <= 0: continue
                blocked = False
                for r in range(a + 1, b):
                    if Pa[r] and P[r][b]: blocked = True; break
                if blocked: continue
                for moved, pivot in ((b, a), (a, b)):
                    hm = h[moved]; hr = hm - al * h[pivot]
                    if (hm - abs(hr)) * tolden > hm:
                        mv = (a, b, moved, pivot, al, hr); break
                if mv: break
            if mv: break
        if mv is None:
            obt = all(S[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
            info['status'] = 'obtuse' if obt else 'stall'
            break
        a, b, moved, pivot, al, hr = mv
        sg = -1 if hr < 0 else 1
        Sv = [sg * (S[moved][w] - al * S[pivot][w]) for w in range(n)]
        hv = sg * hr
        if keep_C: Cv = [sg * (C[moved][k] - al * C[pivot][k]) for k in range(n)]
        mid = range(a + 1, b)
        L = [r for r in mid if P[r][b]]; R = [r for r in mid if not P[r][b]]
        perm = list(range(a)) + L + [a, b] + R + list(range(b + 1, n))
        p = a + len(L)
        if moved == b: perm[p], perm[p + 1] = -1, a
        else: perm[p], perm[p + 1] = b, -1
        # new S
        def sval(i, j):
            if i == -1 and j == -1: return 2
            if i == -1: return Sv[j]
            if j == -1: return Sv[i]
            return S[i][j]
        S = [[sval(perm[x], perm[y]) for y in range(n)] for x in range(n)]
        h = [hv if i == -1 else h[i] for i in perm]
        if keep_C: C = [Cv if i == -1 else C[i] for i in perm]
        mid_id = ident[moved]
        ident = [mid_id if i == -1 else ident[i] for i in perm]
        if kblock is not None and mid_id >= kblock:
            info['last_out'] = step; info['n_out'] += 1
            if info.get('first_out') is None: info['first_out'] = step
        kind = 1 if moved == b else 2
        if tail:
            info['moves'].append((a, b, kind, al, p))
            if len(info['moves']) > tail: info['moves'].pop(0)
        step += 1
    info['steps'] = step
    info['ident'] = ident
    info['S'] = S; info['h'] = h; info['C'] = C if keep_C else None
    info['minh'] = min(h); info['hmax0'] = hmax0
    return info


def ladder(U, s='alg', Ds=(60, 120, 240), cap=4000, start=None, tail=0, psis=None, kblock=None):
    """run at several precisions; returns list of (D, info) and a verdict string."""
    out = []
    for D in Ds:
        if psis is not None: psi = psis[D]
        else:
            psi, err = psi_fixed(U, s, D)
            if psi is None: return [], 'noeig:' + str(err)
        info = run(U, psi, D, cap=cap, start=start, tail=tail, kblock=kblock)
        out.append((D, info))
    st = [(i['status'], i['steps']) for _, i in out]
    if all(x == st[0] for x in st) and st[0][0] != 'cap': verdict = 'halt'
    elif all(x[0] == 'cap' for x in st): verdict = 'CAP'
    else: verdict = 'DIFF'
    return out, verdict


def summarize(out, verdict):
    parts = []
    for D, i in out:
        tr = i['triple'][0] if i['triple'] else '-'
        r1 = i['R1'][0] if i['R1'] else '-'
        z = i['zero'] if i['zero'] is not None else '-'
        parts.append('%d:%s/%d[T%s,R%s,Z%s]' % (D, i['status'], i['steps'], tr, r1, z))
    return verdict + ' ' + ' '.join(parts)


# ---------------------------------------------------------------- exact algebra (sympy)
def coxeter_exact(U):
    import sympy
    Um = sympy.Matrix(U); return -Um.inv() * Um.T


def vdata(U, rho=None):
    """exact V = ker h(c), h = chi_c / lcm(f, f*), f the factor containing rho; dims, A|V data,
    ker B dimension and a mod-2 real-root test for norm-2 vectors in V (when A|V pos. definite)."""
    import sympy
    from mpmath import polyroots
    X = sympy.Symbol('x'); m = len(U); Um = sympy.Matrix(U); c = -Um.inv() * Um.T; A = Um + Um.T
    chp = sympy.Poly(c.charpoly(X).as_expr(), X)
    if rho is None:
        from mpmath import eig, matrix as mpm
        mp.dps = 60
        E, _ = eig(mpm([[float(0) + int(x.p) / int(x.q) if False else mpf(int(x.p)) / int(x.q) for x in c.row(i)] for i in range(m)]))
        rho = max(E, key=abs)
    mp.dps = 50
    f = None
    for fa, _ in sympy.factor_list(chp.as_expr())[1]:
        P = sympy.Poly(fa, X)
        if abs(sum(mpf(int(co)) * rho ** k for k, co in enumerate(reversed(P.all_coeffs())))) < mpf(10) ** -20: f = P
    if f is None: return {'err': 'no factor'}
    fs = sympy.Poly(sympy.expand(X ** f.degree() * f.as_expr().subs(X, 1 / X)), X)
    if fs.LC() != 0: fs = sympy.Poly(fs.as_expr() / fs.LC() * (1 if f.LC() > 0 else 1), X)
    L = sympy.lcm(f, fs); h = sympy.quo(chp, L)
    hc = sympy.zeros(m)
    for co in h.all_coeffs(): hc = hc * c + co * sympy.eye(m)
    V = hc.nullspace()
    B = Um.T - Um
    out = {'chi_c': sympy.factor(chp.as_expr()), 'f': f.as_expr(), 'palin': sympy.expand(f.as_expr() - fs.as_expr()) == 0 or sympy.expand(f.as_expr() + fs.as_expr()) == 0,
           'dimV': len(V), 'dimkerB': len(B.nullspace()), 'V': None, 'AV': None}
    if V:
        Vm = sympy.Matrix.hstack(*V).T
        # integral basis of the lattice V cap Z^n
        Vm = Vm * sympy.lcm([x.q for x in Vm]) if any(x.q != 1 for x in Vm) else Vm
        out['V'] = [list(map(int, Vm.row(i))) for i in range(Vm.shape[0])]
        G = Vm * A * Vm.T
        out['AV'] = G.tolist()
        ev = G.eigenvals() if G.shape[0] <= 3 else None
        out['AVsig'] = signature_sym(G)
    return out


def signature_sym(G):
    import sympy
    from mpmath import eigsy, matrix as mpm
    mp.dps = 30
    ev = eigsy(mpm([[float(x) for x in r] for r in G.tolist()]), eigvals_only=True)
    return (sum(1 for e in ev if e > 1e-9), sum(1 for e in ev if e < -1e-9), sum(1 for e in ev if abs(e) <= 1e-9))


def sig_int(Amat):
    from mpmath import eigsy, matrix as mpm
    mp.dps = 30
    ev = eigsy(mpm(Amat), eigvals_only=True)
    return (sum(1 for e in ev if e > 1e-9), sum(1 for e in ev if e < -1e-9), sum(1 for e in ev if abs(e) <= 1e-9))


def companion(B, order):
    n = len(B); return [[1 if a == b else (-B[order[a]][order[b]] if a < b else 0) for b in range(n)] for a in range(n)]


if __name__ == '__main__':
    import ast, time
    U = ast.literal_eval(sys.argv[1]); s = sys.argv[2] if len(sys.argv) > 2 else 'alg'
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    t0 = time.time()
    out, v = ladder(U, s, cap=cap)
    print(summarize(out, v), '%.1fs' % (time.time() - t0))
