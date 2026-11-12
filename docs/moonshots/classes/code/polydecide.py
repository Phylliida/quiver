"""(c)+(d) decide via SIGNPASS selection, without enumerating Lambda(B)/~ (fallback: onedesc v2).
 1. lam0 in Lambda(B) (DFS), O0 its class.  Spectral data at lam0.
 2. selectF iteration (from O0, both lam_+ and lam_-) -> a sign-passing class O* (exact sign check in Q(rho)).
 3. Descents at lin_ext(O*) over the grid: obtuse -> certify O* in that chamber with its window (Lemma certexists:
    must succeed if the chamber is triangular with Q_Gamma connected) -> YES;  >= n+1 stuck/zero -> NO (R2);
    obtuse with non-triangular Gram or disconnected Q_Gamma -> NO (R1').
 4. If no sign-passing class is found: fall back to decide_connected_v2.
"""
import sys, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from transport import find_lambda, orient, lin_ext, vcomp
from signpass import zvectors, signs
from selectF import iterate, potential
from onedesc import decide_connected_v2

def exact_signpass(B, od_star):
    """exact sign test at the order of od_star (both lam_+ and lam_-). -> 'lp'/'lm'/None"""
    R = od_star.R; n = len(B); U = od_star.U
    for name, lam in (('lp', od_star.lp), ('lm', od_star.lm)):
        sg = [R.sign(p) for p in lam]
        if 0 in sg: continue
        if M.st_ok(U, sg) or M.st_ok(U, [-x for x in sg]): return name
    return None

def decide_connected_poly(B, cap0=200, cap_max=800):
    n = len(B); t0 = time.time(); st = dict(path=None)
    if M.is_acyclic(B): return 'YES', 'acyclic', st
    lam0 = find_lambda(B)
    if lam0 is None: return 'NO', 'Lambda empty', st
    O0 = orient(B, lam0); lam_ref = lin_ext(n, O0)
    od0 = M.ExactOrder(B, lam_ref)
    if od0.type != 'wild':
        a, why, cert, s2 = decide_connected_v2(B); st['path'] = 'v2(non-wild)'; return a, why, st
    Z = zvectors(B, lam_ref, od0)
    Ostar = None
    for tag in '+-':
        O, it, why = iterate(B, O0, O0, *Z[tag])
        st['iter' + tag] = (why, it)
        if why == 'fixed':
            od_s = M.ExactOrder(B, lin_ext(n, O))
            if exact_signpass(B, od_s): Ostar, od = O, od_s; break
    st['t_select'] = time.time() - t0
    if Ostar is None:
        a, why, cert, s2 = decide_connected_v2(B); st['path'] = 'v2(no signpass found)'; return a, why, st
    beta = max(abs(x) for r in B for x in r); N_cap, E_cap = M.uniform_caps(n, beta)
    grid = od.grid(); status = {}; cap = cap0
    while True:
        for j, s in enumerate(grid):
            if j in status: continue
            kind, G = M.descent(od, s, min(cap, N_cap), E_cap)
            if kind in ('stuck', 'zero'):
                status[j] = kind
                if len(status) >= n + 1: st['path'] = 'R2'; return 'NO', 'R2 at the sign-passing class', st
                continue
            if kind == 'cap': continue
            aq = M.acyclic_from_gamma(od.U, G)
            if aq is None or not M.is_connected(aq[0]): st['path'] = "R1'"; return 'NO', 'obtuse chamber not a connected slice chamber', st
            win = od.window(G)
            ce = M.certify(od, G, win) if win else None
            if ce:
                cert = M.package(od, G, aq[0], aq[1], ce, s)
                cert['path'], cert['path_end'] = M.mutation_path(B, cert)
                ok, msg = M.verify_certificate(B, cert); assert ok, msg
                st['path'] = 'signpass'; st['m'] = ce[0]; st['t'] = time.time() - t0
                return 'YES', 'certificate at sign-passing class %s, m = %d' % (od.order, ce[0]), st
            raise RuntimeError('Lemma certexists violated?! %s' % (M.upper(B),))
        if cap >= N_cap: return 'NO', 'caps exhausted', st
        cap *= 4
        if cap > cap_max:   # undecided at O*: fall back to the dovetailed all-class search (R1/R2 at any class)
            a, why, cert, s2 = decide_connected_v2(B); st['path'] = 'v2(undecided at O*)'; return a, why, st

def decide_poly(B):
    res = []; sts = []
    for comp in M.components(B):
        Bc = [[B[i][j] for j in comp] for i in comp]
        a, why, st = decide_connected_poly(Bc); res.append(a); sts.append((why, st))
    return ('NO' if 'NO' in res else 'YES'), sts

if __name__ == '__main__':
    import ast
    from compare import tail_quiver
    for t in (2, 4, 6, 8):
        B = tail_quiver((1, 2, 2), t, (0,) * t); tt = time.time(); r = decide_poly(B); print('tail', t, r[0], r[1][0][0], r[1][0][1].get('path'), round(time.time() - tt, 2), flush=True)
