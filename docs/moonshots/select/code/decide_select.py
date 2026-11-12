"""Decision procedure with Perron selection (moonshot 'select'): one class instead of all classes of Lambda(B).

decide_connected_select(B):
  0. acyclic -> YES.  Cheap filters of the solver (vortex, 3-vertex subquivers) -> NO.
  1. lam0 = order with the prescribed winding numbers on a chordless cycle basis (None -> NO: Lambda(B) empty).
  2. ExactOrder at lam0: 'none' -> NO; 'unit' -> finite search (beta <= 2) as in the solver, else NO.
  3. wild: Perron rule for + and -. Any failure (zero coordinate / not in the flip class / sign test fails) -> NO
     (Theorem U' of select/NOTES.md: impossible if B is mutation-acyclic).
  4. Descents at O^+ over the grid (dovetailed, caps x4): obtuse non-triangular/disconnected -> NO (R1' = classes
     Thm 3(ii) + audit gap 1); n+1 stuck/zero -> NO (writeup Cor R2); obtuse triangular -> certify at O^+ with the
     smallest m such that s^2 rho^(2m) lies in the tail of G(O^+) (Lemma gset; Lemma certexists) -> YES.
Every YES is verified with M.verify_certificate.  NO answers rest on: Cor Lambda, Theorem U', Cor R2, classes Thm 3.
"""
import sys, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from select_lib import *

def certify_tail(od, G, s, m_max=400):
    """certify at the class of od (which passes the lambda_+ test) in the obtuse chamber G found at s: try m = 0, 1, ...
    (Lemma gset: success iff s^2 rho^(2m) in G(sigma); the tail (theta_max, inf) is in G)."""
    Gi = M.int_inverse(G)
    if Gi is None: return None
    for m in range(0, m_max + 1):
        C = M.mat_mul(M.transpose(od.power(m)), Gi); eps = []
        for r in C:
            if all(x >= 0 for x in r) and any(r): eps.append(1)
            elif all(x <= 0 for x in r) and any(r): eps.append(-1)
            else: eps = None; break
        if eps is None: continue
        if M.st_ok(od.U, eps): return m, C, eps
        neg = [-x for x in eps]
        if M.st_ok(od.U, neg): return m, [[-x for x in r] for r in C], neg
    return None

def decide_connected_select(B, cap0=200, cap_max=10 ** 6, filters=True):
    n = len(B); t0 = time.time(); st = dict()
    def done(a, why): st['t'] = round(time.time() - t0, 4); return a, why, st
    if M.is_acyclic(B): return done('YES', 'acyclic')
    if filters:
        v = M.vortex_filter(B)
        if v is not None: return done('NO', 'vortex')
        if n >= 4 and M.subquiver_filter(B, (3,)): return done('NO', 'subquiver3')
    lam0 = lambda_from_basis(B)
    if lam0 is None: return done('NO', 'Lambda empty (cycle basis)')
    sel = select(B, lam0); st['t_select'] = round(time.time() - t0, 4)
    if sel['type'] == 'none': return done('NO', 'spectral type none')
    if sel['type'] == 'unit':
        beta = max(abs(x) for r in B for x in r)
        if beta <= 2 and M.finite_search(B): return done('YES', 'finite search')
        return done('NO', 'unit type, not finite-acyclic')
    for tag in '+-':
        if sel[tag]['status'] != 'pass': return done('NO', 'Perron rule %s: %s' % (tag, sel[tag]['status']))
    od = sel['+']['od']; st['Oplus'] = od.order
    beta = max(abs(x) for r in B for x in r); N_cap, E_cap = M.uniform_caps(n, beta)
    grid = od.grid(); status = {}; cap = cap0; gens = {}
    while True:
        for j, s in enumerate(grid):
            if j in status: continue
            kind, G = M.descent(od, s, min(cap, N_cap), E_cap)
            if kind in ('stuck', 'zero'):
                status[j] = kind
                if sum(1 for v in status.values() if v in ('stuck', 'zero')) >= n + 1: return done('NO', 'R2 at O^+')
                continue
            if kind == 'cap': continue
            aq = M.acyclic_from_gamma(od.U, G)
            if aq is None or not M.is_connected(aq[0]): return done('NO', "R1' (obtuse, not a connected slice chamber)")
            ce = certify_tail(od, G, s)
            if ce is None: raise RuntimeError('Lemma certexists violated? %s' % (M.upper(B),))
            cert = M.package(od, G, aq[0], aq[1], ce, s)
            cert['path'], cert['path_end'] = M.mutation_path(B, cert)
            ok, msg = M.verify_certificate(B, cert); assert ok, msg
            st['m'] = ce[0]; st['s'] = str(s); st['cap'] = cap
            return done('YES', 'certificate at O^+ = %s, m = %d' % (od.order, ce[0]))
        if cap >= min(N_cap, cap_max): return done('UNDECIDED', 'caps reached (%d)' % cap)
        cap *= 4

def decide_select(B, **kw):
    res = []; sts = []
    for comp in M.components(B):
        if len(comp) <= 2: res.append('YES'); continue
        Bc = [[B[i][j] for j in comp] for i in comp]
        a, why, st = decide_connected_select(Bc, **kw); res.append(a); sts.append((why, st))
    ans = 'NO' if 'NO' in res else ('UNDECIDED' if 'UNDECIDED' in res else 'YES')
    return ans, sts

if __name__ == '__main__':
    import ast
    B = ast.literal_eval(sys.argv[1]); B = M.from_upper(tuple(B)) if isinstance(B[0], int) else B
    print(decide_select(B))
