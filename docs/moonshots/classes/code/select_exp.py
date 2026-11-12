"""(c) experiments on YES quivers: which (class, chamber, m) certify after ONE descent; structure in the potentials.
For each quiver: one descent at lam0, walk one full period (no early stop); in every chamber and for every class mu,
all m in [-Mx, Mx] (Mx >= window): sign vector of the roots c^m P_mu e_a in Gamma-coordinates and StOk.
Records:
  - autocoh: every row sign-coherent (predicted: always, in an obtuse chamber)
  - cert: set of (chamber, class, m) with StOk
  - signpass+/-: classes passing the sign test with lam_+ / lam_- (transported)
  - lattice: is the set of certifying classes closed under meet/join of potentials normalised by k(v0) = 0 ?
  - helix-signs: is eps(x) a function of (x, m + k(x)) [resp. m - k(x)] up to (-1)^k(x) ?  (sign-level helix model)
"""
import sys, json, random, itertools, time, signal
ARGS = sys.argv[1:]
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from mutation_acyclic import lin, int_inverse, transpose, mat_mul, padd, psub, pscale, pmul
from transport import find_lambda, flip_class
from onedesc import pos_transport, window_vecs
from compare import tail_quiver, rand_yes
from multiprocessing import Pool

def chambers_of_period(od, G, s):
    R = od.R; n = od.n; a, b = s.numerator, s.denominator; out = []
    for _ in range(n + 1):
        if M.acyclic_from_gamma(od.U, G) is None: return out, 'nontri'
        out.append(G)
        A = [lin(g, od.lp) for g in G]; Bv = [lin(g, od.lm) for g in G]; best = None
        for i in range(n):
            if R.sign(A[i]) < 0:
                if best is None or R.sign(psub(pmul(Bv[best], A[i]), pmul(Bv[i], A[best]))) < 0: best = i
        if best is None: return out, 'nobest'
        if R.sign(padd(pscale(Bv[best], b * b), pscale([0, 0] + A[best], a * a))) >= 0: return out, 'period'
        G = M.reflect_basis(od.U, G, best)
    return out, 'n+1'

def analyse(B, Mx=None):
    n = len(B); lam0 = find_lambda(B)
    if lam0 is None: return dict(empty=True)
    cls = flip_class(B, lam0); lam_ref = cls[0]['lam']
    v0 = 0
    for c in cls:
        c['P'] = pos_transport(c['T'], lam_ref, c['lam']); c['U'] = M.companion(B, c['lam'])
        c['kn'] = tuple(x - c['k'][v0] for x in c['k'])
    od = M.ExactOrder(B, lam_ref)
    if od.type != 'wild': return dict(type=od.type)
    beta = max(abs(x) for r in B for x in r); N_cap, E_cap = M.uniform_caps(n, beta)
    for s in od.grid():
        kind, G = M.descent(od, s, N_cap, E_cap)
        if kind == 'obtuse': break
    else: return dict(nodesc=True)
    chs, why = chambers_of_period(od, G, s)
    R = od.R
    # sign test per class (transported eigenfunctionals)
    sp = {}
    for ci, c in enumerate(cls):
        res = []
        for lam in (od.lp, od.lm):
            sg = [R.sign(lin([c['P'][i][a] for i in range(n)], lam)) for a in range(n)]
            ok = (0 not in sg) and (M.st_ok(c['U'], sg) or M.st_ok(c['U'], [-x for x in sg]))
            res.append(ok)
        sp[ci] = res
    autocoh = True; cert = set(); wins = []
    helix = {+1: {}, -1: {}}; helix_ok = {+1: True, -1: True}
    for j, G in enumerate(chs):
        Gi = int_inverse(G)
        for ci, c in enumerate(cls):
            win = window_vecs(od, G, c['P'])
            if win is None: continue
            mx = max(win) + 2 if Mx is None else Mx; wins.append(max(win))
            for m in range(-mx, mx + 1):
                C = mat_mul(transpose(mat_mul(od.power(m), c['P'])), Gi); eps = []
                for r in C:
                    if all(x >= 0 for x in r) and any(r): eps.append(1)
                    elif all(x <= 0 for x in r) and any(r): eps.append(-1)
                    else: eps.append(0)
                if 0 in eps: autocoh = False; continue
                if M.st_ok(c['U'], eps) or M.st_ok(c['U'], [-x for x in eps]): cert.add((j, ci, m))
                for a in range(n):
                    x = c['lam'][a]; kx = c['kn'][x]
                    for sgn in (1, -1):
                        key = (j, x, m + sgn * kx); val = eps[a] * (-1) ** kx
                        d = helix[sgn]
                        if key in d and d[key] != val: helix_ok[sgn] = False
                        d.setdefault(key, val)
    cc = sorted({ci for _, ci, _ in cert})
    pots = [cls[ci]['kn'] for ci in cc]; potset = set(pots)
    allpots = {c['kn'] for c in cls}
    meet_join = all(tuple(map(min, p, q)) in potset and tuple(map(max, p, q)) in potset for p in pots for q in pots)
    # interval: every class between min and max certifying potentials?
    if pots:
        lo = tuple(map(min, *pots)) if len(pots) > 1 else pots[0]; hi = tuple(map(max, *pots)) if len(pots) > 1 else pots[0]
        interval = all((p in potset) for p in allpots if all(l <= x <= h for l, x, h in zip(lo, p, hi)))
    else: interval = None
    spp = [ci for ci in range(len(cls)) if sp[ci][0]]; spm = [ci for ci in range(len(cls)) if sp[ci][1]]
    per_ch = [len({ci for jj, ci, _ in cert if jj == j}) for j in range(len(chs))]
    ms = sorted({m for _, _, m in cert})
    return dict(n=n, classes=len(cls), chambers=len(chs), walk_end=why, autocoh=autocoh, cert_classes=len(cc),
                per_chamber=per_ch, signpass_plus=len(spp), signpass_minus=len(spm),
                sp_plus_subset_cert=set(spp) <= set(cc), sp_minus_subset_cert=set(spm) <= set(cc),
                cert_subset_sp=set(cc) <= set(spp) | set(spm),
                sublattice=meet_join, interval=interval, helix_plus=helix_ok[1], helix_minus=helix_ok[-1],
                ms=ms[:3] + ms[-3:] if len(ms) > 6 else ms, maxwin=max(wins) if wins else None)

def work(args):
    name, B = args
    def h(*a): raise TimeoutError()
    signal.signal(signal.SIGALRM, h); signal.alarm(600)
    try: r = analyse(B)
    except TimeoutError: r = dict(timeout=True)
    except Exception as e: r = dict(error=repr(e)[:200])
    signal.alarm(0)
    r['name'] = name; r['u'] = M.upper(B); return r

if __name__ == '__main__':
    D = '/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/'
    jobs = []
    for S in ('selftest', 'r4b2', 'r4b3'):
        for l in open(D + 'py_%s.jsonl' % S):
            r = json.loads(l); B = M.from_upper(tuple(r['u']))
            if r['answer'] == 'YES' and M.is_connected(B) and not M.is_acyclic(B): jobs.append((S, B))
    for tri in [(1, 2, 2), (1, 3, 3), (2, 2, 1), (1, 2, 3)]:
        for t in range(1, 5):
            for o in itertools.product((0, 1), repeat=t):
                if t >= 4 and o not in [(0,) * t, (1,) * t]: continue
                jobs.append(('tail%d' % t, tail_quiver(tri, t, o)))
    for n in (5, 6):
        for i in range({5: 30, 6: 15}[n]): jobs.append(('rand%d' % n, rand_yes(n, 2, n + 2, 7000 * n + i)))
    if ARGS and ARGS[0] == 'quick': jobs = jobs[::10]
    agg = {}
    with Pool(8) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            print(json.dumps(r, default=str), flush=True)
            if 'classes' not in r or 'cert_classes' not in r: continue
            a = agg.setdefault(r['name'], dict(cases=0, autocoh=0, nocert=0, all_cert=0, sp_plus_any=0, sp_minus_any=0, sp_sub=0, cert_sub_sp=0, sublattice=0, interval=0, helix_p=0, helix_m=0))
            a['cases'] += 1; a['autocoh'] += r['autocoh']; a['nocert'] += (r['cert_classes'] == 0)
            a['all_cert'] += (r['cert_classes'] == r['classes']); a['sp_plus_any'] += (r['signpass_plus'] > 0)
            a['sp_minus_any'] += (r['signpass_minus'] > 0); a['sp_sub'] += (r['sp_plus_subset_cert'] and r['sp_minus_subset_cert'])
            a['cert_sub_sp'] += r['cert_subset_sp']; a['sublattice'] += r['sublattice']; a['interval'] += bool(r['interval'])
            a['helix_p'] += r['helix_plus']; a['helix_m'] += r['helix_minus']
    for k, a in sorted(agg.items()): print('AGG', k, a, flush=True)
