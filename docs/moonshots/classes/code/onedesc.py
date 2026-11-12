"""One descent for all classes of Lambda(B) (moonshot 'classes', parts (b) and (d)).

decide_onedesc(B): exact decision procedure.
  1. Lambda(B) empty -> NO (Cor 7.4).  Otherwise one order lam0 in Lambda(B) and the Pretzel flip class of its
     orientation, with transports T_mu : L_mu -> L_lam0 (products of transvections I + e_x b_x).
  2. Spectral type at lam0 only (all classes have conjugate Coxeter matrices): unit -> finite search, none -> NO.
  3. Descent at lam0 for the grid values of s until one ends obtuse; axis walk through one period from there.
     In every chamber Gamma, for every class mu: certificate test for the transported basis P_mu e_a
     (rows of C_m = Gamma-coordinates of c^m P_mu e_a), with a window computed from lam0's Gelfand constants.
  4. If the walk of one obtuse descent finds nothing -> NO (Theorem 'one descent' in REPORT.md); option all_s=True
     keeps trying the other grid values (as the original code does).
Every YES certificate is re-verified by mutation_acyclic.verify_certificate (order = mu).
"""
import sys, time
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from mutation_acyclic import padd, psub, pscale, pmul, lin, int_inverse, transpose, mat_mul
from transport import find_lambda, flip_class, cycle_targets

def pos_transport(T, lam0, mu):
    n = len(T); return [[T[lam0[a]][mu[b]] for b in range(n)] for a in range(n)]

def window_vecs(od, G, P):
    """like ExactOrder.window, but for the vectors v_a = column a of P (lam0 position coordinates) instead of e_a:
    (m_plus, m_minus) such that the sign patterns of the Gamma-coordinates of c^m v_a are constant beyond them."""
    R = od.R; n = od.n
    Gi = int_inverse(G)
    if Gi is None: return None
    GiT = transpose(Gi); normGiT = max(sum(abs(x) for x in r) for r in GiT)
    cols = [[P[i][a] for i in range(n)] for a in range(n)]
    out = []
    for direction in (1, -1):
        lam, y = (od.lp, od.yp) if direction > 0 else (od.lm, od.ym)
        w = [lin(GiT[i], y) for i in range(n)]
        if any(R.sign(wi) == 0 for wi in w): return None
        lv = [lin(v, lam) for v in cols]
        if any(R.sign(x) == 0 for x in lv): return None
        theta, C, t, Kb = od.gelfand(direction)
        den = []
        for k in range(n): den = padd(den, pmul(lam[k], y[k]))
        den_lo, den_hi = R.abs_lo(den), R.abs_hi(den)
        wmin = min(R.abs_lo(wi) for wi in w); ratio = R.lo() / theta; mdir = 0
        yhi = [R.abs_hi(y[i]) for i in range(n)]
        for a in range(n):
            alo = R.abs_lo(lv[a]) / den_hi; ahi = R.abs_hi(lv[a]) / den_lo
            La = alo * wmin
            ra = max(abs(cols[a][i]) + ahi * yhi[i] for i in range(n) if i != t)
            Ua = normGiT * Kb * C * ra; m = 0; val = La
            while val <= Ua: val *= ratio; m += 1
            mdir = max(mdir, m)
        out.append(mdir)
    return tuple(out)

def certify_vecs(od, G, P, Umu, win, Gi=None):
    """search m in the window with C_m = (c^m P)^T G^{-1} sign-coherent and st_ok(Umu, eps) up to global sign."""
    if Gi is None: Gi = int_inverse(G)
    mp, mm_ = win
    ms = [0] + [s * m for m in range(1, max(mp, mm_) + 1) for s in (1, -1) if (s > 0 and m <= mp) or (s < 0 and m <= mm_)]
    for m in ms:
        C = mat_mul(transpose(mat_mul(od.power(m), P)), Gi); eps = []
        for r in C:
            if all(x >= 0 for x in r) and any(r): eps.append(1)
            elif all(x <= 0 for x in r) and any(r): eps.append(-1)
            else: eps = None; break
        if eps is None: continue
        if M.st_ok(Umu, eps): return m, C, eps
        neg = [-x for x in eps]
        if M.st_ok(Umu, neg): return m, [[-x for x in r] for r in C], neg
    return None

def walk_all(od, G, s, classes, B, stats, first_only=False):
    """axis walk through one period from the chamber G (lam0 coordinates); in each chamber test all classes.
    Returns (cert, chambers) or (None, chambers); if first_only, return at first success."""
    R = od.R; n = od.n; a, b = s.numerator, s.denominator; found = []
    for step in range(n + 1):
        aq = M.acyclic_from_gamma(od.U, G)
        if aq is None: stats['walk_nontri'] += 1; return None
        B0, pi = aq
        if not M.is_connected(B0): stats['walk_disconn'] += 1; return None
        stats['chambers'] += 1; Gi = int_inverse(G)
        for cl in classes:
            win = window_vecs(od, G, cl['P'])
            if win is None: stats['win_none'] += 1; continue
            stats['tests'] += 1; stats['mtests'] += 1 + win[0] + win[1]
            ce = certify_vecs(od, G, cl['P'], cl['U'], win, Gi)
            if ce:
                m, C, eps = ce
                V = [[C[k][pi[x]] for x in range(n)] for k in range(n)]
                cert = dict(kind='c-vectors', order=tuple(cl['lam']), acyclic=B0, c_vectors=V, m=m, signs=eps,
                            gamma=G, pi=list(pi), s=str(s), chamber=step)
                return cert
        A = [lin(g, od.lp) for g in G]; Bv = [lin(g, od.lm) for g in G]; best = None
        for i in range(n):
            if R.sign(A[i]) < 0:
                if best is None or R.sign(psub(pmul(Bv[best], A[i]), pmul(Bv[i], A[best]))) < 0: best = i
        if best is None: return None
        if R.sign(padd(pscale(Bv[best], b * b), pscale([0, 0] + A[best], a * a))) >= 0: return None
        G = M.reflect_basis(od.U, G, best)
    return None

def decide_connected(B, all_s=False, verify=True):
    n = len(B); t0 = time.time()
    stats = dict(classes=0, descents=0, obtuse=0, chambers=0, tests=0, mtests=0, win_none=0, walk_nontri=0,
                 walk_disconn=0, t_classes=0.0, t_spectral=0.0, t_descent=0.0, t_walk=0.0)
    if M.is_acyclic(B): return 'YES', 'acyclic', None, stats
    lam0 = find_lambda(B)
    if lam0 is None: stats['t_classes'] = time.time() - t0; return 'NO', 'Lambda(B) empty', None, stats
    cls = flip_class(B, lam0); stats['classes'] = len(cls)
    lam_ref = cls[0]['lam']
    for c in cls:
        c['P'] = pos_transport(c['T'], lam_ref, c['lam']); c['U'] = M.companion(B, c['lam'])
    t1 = time.time(); stats['t_classes'] = t1 - t0
    od = M.ExactOrder(B, lam_ref); t2 = time.time(); stats['t_spectral'] = t2 - t1
    beta = max(abs(x) for r in B for x in r)
    if od.type == 'unit':
        if beta <= 2:
            fs = M.finite_search(B)
            if fs: return 'YES', 'finite search', dict(kind='mutation-path', path=fs[0], acyclic=fs[1]), stats
        return 'NO', 'unit type, no acyclic quiver in finite search', None, stats
    if od.type != 'wild': return 'NO', 'spectral type none at lam0 (hence at every class)', None, stats
    N_cap, E_cap = M.uniform_caps(n, beta)
    for s in od.grid():
        ta = time.time()
        kind, G = M.descent(od, s, N_cap, E_cap); stats['descents'] += 1
        stats['t_descent'] += time.time() - ta
        if kind != 'obtuse': continue
        stats['obtuse'] += 1; tb = time.time()
        cert = walk_all(od, G, s, cls, B, stats)
        stats['t_walk'] += time.time() - tb
        if cert:
            cert['path'], cert['path_end'] = M.mutation_path(B, cert)
            if verify:
                ok, msg = M.verify_certificate(B, cert); assert ok, msg
            return 'YES', 'certificate at class order %s, chamber %d, m = %d' % (cert['order'], cert['chamber'], cert['m']), cert, stats
        if not all_s:
            return 'NO', 'one obtuse descent + full period walk, no class certifies', None, stats
    return 'NO', 'no obtuse descent certifies', None, stats

def decide_onedesc(B, all_s=False):
    res = []; st_all = []
    for comp in M.components(B):
        Bc = [[B[i][j] for j in comp] for i in comp]
        a, why, cert, st = decide_connected(Bc, all_s=all_s)
        res.append(a); st_all.append((why, st))
    return ('NO' if 'NO' in res else 'YES'), st_all

if __name__ == '__main__':
    import ast
    B = ast.literal_eval(sys.argv[1])
    t = time.time(); print(decide_onedesc(B), round(time.time() - t, 2))
