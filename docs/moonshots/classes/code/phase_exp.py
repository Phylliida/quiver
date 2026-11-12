"""(c) the eigenvector z of X_O + rho X_O^T (lam_+ = X_O^T z) transforms diagonally under flips: z_x -> -rho z_x.
Checks this, the local formula lam_+^O(e_y) = z_y - sum_{x ->_O y} b_xy z_x, and compares the sign-passing classes
with the cuts of the 'Perron phase' cyclic order (vertices sorted by log|z_x| / log rho mod 1)."""
import sys, json, itertools, signal
ARGS = sys.argv[1:]
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
import mpmath as mp
from transport import find_lambda, flip_class, orient, in_lambda, lin_ext
from onedesc import pos_transport
from compare import tail_quiver, rand_yes
from multiprocessing import Pool
mp.mp.dps = 60

def evalp(p, r): return sum(mp.mpf(c) * r ** i for i, c in enumerate(p))

def sgn(x, tol=mp.mpf(10) ** -40): return 0 if abs(x) < tol else (1 if x > 0 else -1)

def analyse(B):
    n = len(B); lam0 = find_lambda(B)
    if lam0 is None: return dict(empty=True)
    cls = flip_class(B, lam0); lam_ref = cls[0]['lam']
    od = M.ExactOrder(B, lam_ref)
    if od.type != 'wild': return dict(type=od.type)
    od.R.refine_to(200); rho = (mp.mpf(od.R.lo().numerator) / od.R.lo().denominator)
    U = od.U; UiT = M.transpose(M.inv_unitri(U))
    out = dict(n=n, classes=len(cls))
    res = {}
    for tag, lam, r in (('+', od.lp, rho), ('-', od.lm, 1 / rho)):
        lv = [evalp(p, rho) for p in lam]                      # position coords at lam_ref
        zpos = [sum(UiT[a][b] * lv[b] for b in range(n)) for a in range(n)]
        z0 = [None] * n
        for a in range(n): z0[lam_ref[a]] = zpos[a]
        lam_v = [None] * n
        for a in range(n): lam_v[lam_ref[a]] = lv[a]
        ok_formula = True; signs = {}
        for ci, c in enumerate(cls):
            k = c['k']; O = c['O']
            zk = [(-r) ** k[x] * z0[x] for x in range(n)]
            pred = [zk[y] - sum(B[x][y] * zk[x] for x in range(n) if (x, y) in O) for y in range(n)]
            act = [sum(lam_v[x] * c['T'][x][y] for x in range(n)) for y in range(n)]
            ratio = [act[y] / pred[y] for y in range(n) if abs(pred[y]) > 1e-30]
            if any(abs(q - ratio[0]) > 1e-25 * abs(ratio[0]) for q in ratio) or len(ratio) < n: ok_formula = False
            eps = [sgn(p) for p in pred]
            Ucl = M.companion(B, c['lam'])
            eps_pos = [eps[c['lam'][a]] for a in range(n)]
            signs[ci] = (0 not in eps_pos) and (M.st_ok(Ucl, eps_pos) or M.st_ok(Ucl, [-e for e in eps_pos]))
        ph = [(mp.log(abs(z0[x])) / mp.log(rho)) % 1 for x in range(n)]
        cyc = sorted(range(n), key=lambda x: ph[x])
        gaps = sorted((ph[cyc[(i + 1) % n]] - ph[cyc[i]]) % 1 for i in range(n))
        cuts = [tuple(cyc[i:] + cyc[:i]) for i in range(n)]
        cut_keys = {orient(B, o) for o in cuts}
        sp = {cls[ci]['O'] for ci in signs if signs[ci]}
        hh = [mp.log(abs(z0[x])) / mp.log(rho) for x in range(n)]
        incH = decH = 0; spreads = []
        for ci in signs:
            if not signs[ci]: continue
            k = cls[ci]['k']; H = [hh[x] + (k[x] if tag == '+' else -k[x]) for x in range(n)]
            O = cls[ci]['O']
            incH += all(H[a] < H[b] for a, b in O); decH += all(H[a] > H[b] for a, b in O)
            spreads.append(float(max(H) - min(H)))
        res[tag] = dict(formula=ok_formula, signpass=len(sp), phase_in_Lambda=in_lambda(B, cyc),
                        cuts_classes=len(cut_keys), signpass_cut=len(sp & cut_keys),
                        signpass_subset_cuts=sp <= cut_keys, mingap=float(gaps[0]), sp_incH=incH, sp_decH=decH, spreads=spreads)
    out.update(res); return out

def work(args):
    name, B = args
    def h(*a): raise TimeoutError()
    signal.signal(signal.SIGALRM, h); signal.alarm(300)
    try: r = analyse(B)
    except TimeoutError: r = dict(timeout=True)
    except Exception as e: r = dict(error=repr(e)[:300])
    signal.alarm(0); r['name'] = name; r['u'] = M.upper(B); return r

if __name__ == '__main__':
    D = '/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/'
    jobs = []
    for S in ('selftest', 'r4b2', 'r4b3'):
        for l in open(D + 'py_%s.jsonl' % S):
            r = json.loads(l); B = M.from_upper(tuple(r['u']))
            if M.is_connected(B) and not M.is_acyclic(B): jobs.append((S + '_' + r['answer'], B))
    for tri in [(1, 2, 2), (1, 3, 3), (2, 2, 1), (1, 2, 3)]:
        for t in range(1, 5):
            for o in itertools.product((0, 1), repeat=t):
                if t >= 4 and o not in [(0,) * t, (1,) * t]: continue
                jobs.append(('tail%d' % t, tail_quiver(tri, t, o)))
    for n in (5, 6):
        for i in range({5: 30, 6: 15}[n]): jobs.append(('rand%d_YES' % n, rand_yes(n, 2, n + 2, 7000 * n + i)))
    if ARGS and ARGS[0] == 'quick': jobs = jobs[::10]
    agg = {}
    nproc = int(ARGS[1]) if len(ARGS) > 1 else 4
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            print(json.dumps(r, default=str), flush=True)
            if '+' not in r: continue
            a = agg.setdefault(r['name'], {})
            for tag in '+-':
                d = r[tag]
                for key in ('formula', 'phase_in_Lambda', 'signpass_subset_cuts'):
                    a[tag + key] = a.get(tag + key, 0) + bool(d[key])
                a[tag + 'any_sp'] = a.get(tag + 'any_sp', 0) + (d['signpass'] > 0)
                a[tag + 'any_sp_cut'] = a.get(tag + 'any_sp_cut', 0) + (d['signpass_cut'] > 0)
                a[tag + 'sp_all_incH'] = a.get(tag + 'sp_all_incH', 0) + (d['signpass'] > 0 and d['sp_incH'] == d['signpass'])
                a[tag + 'sp_all_decH'] = a.get(tag + 'sp_all_decH', 0) + (d['signpass'] > 0 and d['sp_decH'] == d['signpass'])
            a['cases'] = a.get('cases', 0) + 1
    for k, a in sorted(agg.items()): print('AGG', k, a, flush=True)
