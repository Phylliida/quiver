"""E19' decision procedure for mutation-acyclicity (clean version).
For each linear order sigma of the vertices: U' = companion(B, sigma), c' = -U'^{-1}U'^T.
  spectral type: 'wild' (spectral radius rho>1 is a simple, strictly dominant, positive real eigenvalue), 'unit' (rho = 1), 'other'.
  wild: axis functionals a = l^+/|l^+|, b = l^-/|l^-|; canonical relative sign rel with q(x) > 0 for phi = s a + rel b / s  (x = U'^{-T} phi);
        sign test (Speyer-Thomas conditions on the asymptotic sign patterns); height descent from phi -> tri(class) / obt / stuck / timeout.
YES (mutation-acyclic, acyclic representative = class) iff some order passes the sign test and the descent ends in a triangular obtuse basis.
'unit' orders are handled by a finite-type fallback (mutation-finite BFS)."""
import sys, itertools, time
sys.path.insert(0, 'src')
from e19_axis import *
import qm

TINY = mpf(10)**(-40)
TRIES = (mpf('1.37'), mpf('0.613'), mpf('2.91'))

def _pdiv(p, d):
    """exact division of integer polynomial p (highest first) by monic d; -> (quotient, remainder_is_zero)"""
    p = list(p); q = []
    while len(p) >= len(d):
        c = p[0]; q.append(c)
        for i in range(len(d)): p[i] -= c*d[i]
        p.pop(0)
    return q, all(x == 0 for x in p)

_CYC = {}
def cyclotomic(d):
    if d not in _CYC:
        p = [1] + [0]*(d-1) + [-1]
        for e in range(1, d):
            if d % e == 0: p, ok = _pdiv(p, cyclotomic(e)); assert ok
        _CYC[d] = p
    return _CYC[d]

def strip_cyclotomic(cp):
    """remove all cyclotomic factors from the integer polynomial cp (highest first)."""
    g = list(cp); n = len(cp) - 1
    for d in range(1, 6*n*n + 20):          # phi(d) <= n implies d small; generous bound
        c = cyclotomic(d)
        if len(c) - 1 > n: continue
        while len(g) >= len(c):
            q, ok = _pdiv(g, c)
            if not ok: break
            g = q
    return g

def spectral(U):
    """-> ('wild', rho, a, b, rel) | ('unit',) | ('other',) | ('fail',)"""
    n = len(U); c = coxeter(U); cp = charpoly(c)
    g = strip_cyclotomic(cp)
    if len(g) <= 1: return ('unit',)
    try: roots = polyroots(g, maxsteps=4000, extraprec=600)
    except Exception: return ('fail',)
    roots = sorted(roots, key=lambda z: -abs(z))
    r0 = roots[0]
    if abs(r0) <= 1 + mpf(10)**(-20): return ('fail',)
    if abs(r0.imag) > TINY or r0.real < 0: return ('other',)
    if len(roots) > 1 and abs(abs(roots[1]) - abs(r0)) < TINY: return ('other',)
    rho = r0.real
    Um = mpm(U); Ut = Um.T
    def left(mu):   # l = y^T U with (U^T + mu^{-1} U) y = 0
        y = kernel_vec(Ut + Um/mu)
        return [sum(y[i]*Um[i, j] for i in range(n)) for j in range(n)]
    lp, lm = left(rho), left(1/rho)
    cm = mpm(c)
    for l, mu in ((lp, rho), (lm, 1/rho)):
        res = max(abs(sum(l[i]*cm[i, j] for i in range(n)) - mu*l[j]) for j in range(n))
        if res > mpf(10)**(-50) * max(abs(x) for x in l): return ('fail',)
    sp, sm = max(abs(x) for x in lp), max(abs(x) for x in lm)
    a = [x/sp for x in lp]; b = [x/sm for x in lm]
    Ui = inv_unitri(U)
    ph = [a[k] + b[k] for k in range(n)]
    x = [sum(Ui[j][k]*ph[j] for j in range(n)) for k in range(n)]
    q = 2*sum(ph[k]*x[k] for k in range(n))
    if abs(q) < TINY: return ('fail',)
    return ('wild', rho, a, b, (1 if q > 0 else -1))

def patterns(U, a, b):
    out = []
    for name, l in (('+', a), ('-', b)):
        e = [sgn(x) for x in l]
        for g in (1, -1):
            if st_ok(U, [g*x for x in e]): out.append((name, g, tuple(g*x for x in e)))
    return out

def descent2(U, phi, maxsteps=5000, maxcoef=10**45):
    """greedy height descent. -> (kind, G, steps), kind in obt/stuck/timeout/diverged."""
    n = len(U); S = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    G = [[int(i == j) for i in range(n)] for j in range(n)]
    def ht(v): return sum(phi[k]*v[k] for k in range(n))
    h = [ht(v) for v in G]; sg = [1]*n
    for i in range(n):
        if h[i] < 0: G[i] = [-x for x in G[i]]; h[i] = -h[i]; sg[i] = -1
    Gs = [[sg[i]*sg[j]*S[i][j] for j in range(n)] for i in range(n)]
    steps = 0; one = 1 - mpf(10)**(-30)
    while steps < maxsteps:
        best = None
        for i in range(n):
            for j in range(n):
                a = Gs[i][j]
                if i == j or a <= 0: continue
                nh = abs(h[i] - a*h[j])
                if nh < h[i]*one and (best is None or h[i] - nh > best[0]): best = (h[i] - nh, i, j, a)
        if best is None:
            acute = any(Gs[i][j] > 0 for i in range(n) for j in range(i+1, n))
            return ('stuck' if acute else 'obt', G, steps)
        _, i, j, a = best
        v = [G[i][k] - a*G[j][k] for k in range(n)]; hv = ht(v); e = 1
        if hv < 0: v = [-x for x in v]; hv = -hv; e = -1
        G[i] = v; h[i] = hv
        for k in range(n):
            if k != i:
                Gs[i][k] = e*(Gs[i][k] - a*Gs[j][k]); Gs[k][i] = Gs[i][k]
        steps += 1
        if max(abs(x) for x in v) > maxcoef: return ('diverged', G, steps)
    return ('timeout', G, steps)

def quiver_of(U, G):
    """if Gram of G w.r.t. U is unitriangular in some order: the acyclic quiver, else None."""
    n = len(U); Gm = gram(U, G); pi = tri_order(Gm)
    if pi is None: return None
    B = [[0]*n for _ in range(n)]
    for x in range(n):
        for y in range(x+1, n):
            i, j = pi[x], pi[y]; B[i][j] = -Gm[i][j]; B[j][i] = Gm[i][j]
            if B[i][j] < 0: return None
    return B

def int_inverse(G):
    """exact inverse of an integer matrix with det +-1 (Fraction Gauss-Jordan); None if not unimodular."""
    from fractions import Fraction
    n = len(G); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(G)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return None
        A[c], A[p] = A[p], A[c]
        d = A[c][c]; A[c] = [x/d for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f*y for x, y in zip(A[r], A[c])]
    X = [r[n:] for r in A]
    if any(x.denominator != 1 for r in X for x in r): return None
    return [[int(x) for x in r] for r in X]

def certify(U, G, mmax=40):
    """EXACT YES certificate for the order underlying U.  G = obtuse basis (rows, in e-coordinates) with unitriangular Gram matrix
    (acyclic quiver Q_G).  Looks for m with C_m = (coordinates of c'^m e_k in the basis G)_k sign-coherent and satisfying the
    Speyer-Thomas sign conditions.  Then (Speyer-Thomas Thm 1.4) C_m is the c-vector matrix of a seed of the cluster algebra of Q_G
    whose exchange matrix is B.  -> (m, C_m, signs) or None."""
    n = len(U); Gi = int_inverse(G)
    if Gi is None: return None
    c = coxeter(U); Ui = inv_unitri(U)
    ci = [[-x for x in r] for r in mul(tr(Ui), U)]          # c^{-1} = -U^{-T} U
    def test(P):                                             # P = c^m (columns = c^m e_k)
        C = mul(tr(P), Gi); eps = []
        for r in C:
            if all(x >= 0 for x in r) and any(r): eps.append(1)
            elif all(x <= 0 for x in r): eps.append(-1)
            else: return None
        if st_ok(U, eps): return (C, eps)
        # global sign: (K_0, chi) has the isometry -1 and the descent determines Gamma only up to sign
        if st_ok(U, [-x for x in eps]): return ([[-x for x in r] for r in C], [-x for x in eps])
        return None
    Pp = ident(n); Pm = ident(n)
    for m in range(mmax + 1):
        for sgn_m, P in ((1, Pp), (-1, Pm)):
            if m == 0 and sgn_m == -1: continue
            t = test(P)
            if t: return (sgn_m*m, t[0], t[1])
        Pp = mul(c, Pp); Pm = mul(ci, Pm)
    return None

EXTRA = tuple(mpf(k) for k in range(1, 9)) + tuple(1/mpf(k) for k in range(2, 9))

def analyse_order(B, o, tries=TRIES, maxsteps=5000, always_descend=False):
    """per-order analysis. A 'stuck' or obtuse-non-triangular outcome for ANY s > 0 rejects the order rigorously (for an order coming
    from a seed, every axis functional phi_s, s > 0, lies in the Tits cone, and in an open chamber when the descent ends with positive
    heights; such chambers are slice chambers).  If the first tries are all timeouts/divergences, extra values of s are tried."""
    U = companion(B, list(o)); sp = spectral(U)
    if sp[0] != 'wild': return dict(type=sp[0])
    _, rho, a, b, rel = sp; n = len(U)
    pats = patterns(U, a, b)
    res = dict(type='wild', rho=rho, sign=pats, out=[], cert=None)
    def run(s):
        phi = [s*a[k] + rel*b[k]/s for k in range(n)]
        kind, G, steps = descent2(U, phi, maxsteps)
        if kind == 'obt':
            Q = quiver_of(U, G)
            if Q is not None:
                res['out'].append(('tri', refl_class(Q), steps))
                if res['cert'] is None:
                    ce = certify(U, G)
                    if ce: res['cert'] = (ce[0], ce[1], ce[2], G, Q)
                return
        res['out'].append((kind, None, steps))
    if pats or always_descend:
        for s in tries: run(s)
        if pats and not any(x[0] in ('tri', 'stuck', 'obt') for x in res['out']):
            for s in EXTRA:
                run(s)
                if res['out'][-1][0] in ('tri', 'stuck', 'obt'): break
    return res

def finite_fallback(B, limit=5000):
    """mutation-finite check for n>=3 (all entries <= 2 throughout the class). -> 'Y' (finite class containing an acyclic quiver),
    'N' (infinite class or no acyclic quiver), '?'"""
    n = len(B); q0 = qm.canon(tuple_from_mat(B), n)
    if n <= 2: return 'Y'
    seen = {q0}; st = [q0]; acyc = False
    while st:
        q = st.pop()
        if max(abs(x) for x in q) > 2: return 'N'
        if qm.is_acyclic(q, n): acyc = True
        for k in range(n):
            r = qm.canon(qm.mutate(q, k, n), n)
            if r not in seen:
                seen.add(r); st.append(r)
                if len(seen) > limit: return '?'
    return 'Y' if acyc else 'N'

def decide(B, tries=TRIES, maxsteps=5000, always_descend=False, orders=None):
    """-> (answer 'Y'/'N'/'?', classes dict {acyclic reflection class: [orders]}, stats).
    YES answers carry an exact certificate (stats['cert'] = (order, m, C, signs, G, Q)); stats['nocert'] counts orders that pass the
    asymptotic sign test and reach a triangular obtuse basis but have no exact certificate (should not happen)."""
    n = len(B); classes = {}
    stats = dict(wild=0, unit=0, other=0, fail=0, sign=0, both=0, unknown=0, mixed=0, nocert=0, certnosign=0, cert=None, pat={}, certorders=[])
    for o in (orders if orders is not None else itertools.permutations(range(n))):
        r = analyse_order(B, o, tries, maxsteps, always_descend)
        stats[r['type']] += 1
        if r['type'] != 'wild': continue
        kinds = {x[0] for x in r['out']}
        if len(kinds) > 1 or len({x[1] for x in r['out']}) > 1: stats['mixed'] += 1
        tri = [x for x in r['out'] if x[0] == 'tri']
        if r['cert'] and not r['sign']: stats['certnosign'] += 1
        if r['cert']: stats['certorders'].append(o)
        if r['sign']:
            stats['sign'] += 1
            if tri:
                stats['both'] += 1
                if r['cert']:
                    for x in tri: classes.setdefault(x[1], []).append(o)
                    if stats['cert'] is None: stats['cert'] = (o,) + r['cert']
                    k = tuple(sorted((p[0], p[1]) for p in r['sign'])); stats['pat'][k] = stats['pat'].get(k, 0) + 1
                else: stats['nocert'] += 1
            elif kinds & {'timeout', 'diverged'} and not kinds & {'stuck', 'obt'}: stats['unknown'] += 1
    if classes: return 'Y', classes, stats
    if stats['unit']:
        f = finite_fallback(B); stats['fallback'] = f
        if f != 'N': return f, classes, stats
    if stats['unknown'] or stats['fail'] or stats['nocert']: return '?', classes, stats
    return 'N', classes, stats

def proper_rotations(B):
    """all linearisations (rotations) of the proper cyclic orders (Fomin-Neville) of B."""
    import coq
    n = len(B); q = tuple_from_mat(B); rot = []; seen = set()
    for p in coq.proper_orders(q, n):
        for r in range(n):
            o = tuple(p[r:] + p[:r])
            if o not in seen: seen.add(o); rot.append(o)
    return rot

def decide_proper(B, **kw):
    """decide() restricted to the rotations of proper cyclic orders; a quiver without a proper cyclic order is not mutation-acyclic
    (Neville: mutation-acyclic => totally proper).  Completeness of the restriction rests on Conjecture P (tested, not proved)."""
    rot = proper_rotations(B)
    if not rot: return 'N', {}, dict(noproper=True)
    return decide(B, orders=rot, **kw)

def components(B):
    n = len(B); seen = set(); comps = []
    for s0 in range(n):
        if s0 in seen: continue
        comp = [s0]; seen.add(s0); st = [s0]
        while st:
            i = st.pop()
            for j in range(n):
                if B[i][j] and j not in seen: seen.add(j); comp.append(j); st.append(j)
        comps.append(sorted(comp))
    return comps

def decide_any(B, proper=False, **kw):
    """mutation-acyclicity of an arbitrary (possibly disconnected) quiver: -> (answer, sorted list of acyclic classes of the components)."""
    out = []; ans = 'Y'
    for comp in components(B):
        Bc = [[B[i][j] for j in comp] for i in comp]
        if len(comp) <= 2: out.append(refl_class(Bc)); continue
        a, cl, st = (decide_proper if proper else decide)(Bc, **kw)
        if a == 'N': return 'N', None
        if a == '?': ans = '?'; continue
        if cl: out.append(min(cl))
        else:                                   # finite fallback: find an acyclic representative by BFS
            n = len(Bc); q0 = qm.canon(tuple_from_mat(Bc), n); seen = {q0}; st2 = [q0]; found = None
            while st2 and found is None:
                q = st2.pop()
                if qm.is_acyclic(q, n): found = q; break
                for k in range(n):
                    r = qm.canon(qm.mutate(q, k, n), n)
                    if r not in seen: seen.add(r); st2.append(r)
            out.append(refl_class(mat_from_tuple(found, n)))
    return ans, (sorted(out) if ans == 'Y' else None)

def equivalent(B1, B2, **kw):
    """mutation equivalence when at least one of the quivers is mutation-acyclic: 'Y'/'N'; 'cyclic' if both are mutation-cyclic; '?'."""
    a1, c1 = decide_any(B1, **kw); a2, c2 = decide_any(B2, **kw)
    if '?' in (a1, a2): return '?'
    if a1 == 'N' and a2 == 'N': return 'cyclic'
    if a1 != a2: return 'N'
    return 'Y' if c1 == c2 else 'N'

def truth(q, n, limit=20000):
    """ground truth via forkless BFS (Warkentin): 'Y' (acyclic quiver found), 'N' (finite forkless part, no acyclic quiver), '?'"""
    from collections import deque
    q0 = tuple(q)
    if qm.is_acyclic(q0, n): return 'Y'
    seen = {qm.canon(q0, n)}; dq = deque([q0])
    while dq:
        q = dq.popleft()
        for k in range(n):
            r = qm.mutate(q, k, n)
            if k in qm.fork_points(r, n): continue
            cr = qm.canon(r, n)
            if cr not in seen:
                if qm.is_acyclic(r, n): return 'Y'
                seen.add(cr); dq.append(r)
                if len(seen) > limit: return '?'
    return 'N'

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'fn':
        for name, q in (("FN Q ", (1,2,-2,0,-2,2)), ("FN Q'", (-1,2,0,0,-2,-2))):
            t0 = time.time(); ans, cl, stt = decide(mat_from_tuple(q, 4), always_descend=True)
            print(name, q, 'truth', truth(q, 4), 'decide', ans, {k: len(v) for k, v in cl.items()}, stt, round(time.time()-t0, 1), 's')
    if mode == 'rank3':
        R = int(sys.argv[2]); bad = 0; tot = 0; summary = {}
        for x in range(1, R+1):
            for y in range(x, R+1):
                for z in range(y, R+1):
                    for q in ((x, -z, y), (x, -y, z)):       # two cyclic arrangements (opposite orientations agree; kept as a check)
                        C = x*x + y*y + z*z - x*y*z
                        tr_ = 'N' if (x >= 2 and C <= 4) else 'Y'
                        ans, cl, stt = decide(mat_from_tuple(q, 3), always_descend=True)
                        tot += 1; key = (tr_, ans, stt['wild'] > 0, stt.get('fallback')); summary[key] = summary.get(key, 0) + 1
                        if ans != tr_: bad += 1; print('MISMATCH', q, 'C', C, 'truth', tr_, 'decide', ans, stt)
                        if stt['mixed']: print('MIXED', q, stt)
        print('rank3 R', R, 'total', tot, 'mismatches', bad, summary)
