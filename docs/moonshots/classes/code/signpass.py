"""(c) SIGNPASS: classes of Lambda(B) passing the sign test, via the local eigenvector formula.
z^O = diag((-r)^{k_O}) z^{O0}  (r = rho for lam_+, r = 1/rho for lam_-),  lam^O(e_y) ~ z_y - sum_{x ->_O y} b_xy z_x.
Sign test at O: StOk(O, +-eps), i.e. for every edge x ->_O y:  (eps_x, eps_y) != (-, +)  and  eps_x = eps_y => b_xy > 0
(resp. the same with eps replaced by -eps).
 - exhaustive count of sign-passing classes (uniqueness check, Conjecture U)
 - greedy local search on the number of violated edges, from every class (or a sample)
"""
import sys, json, itertools, random, signal
ARGS = sys.argv[1:]
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
import mpmath as mp
from transport import find_lambda, flip_class, sources, sinks, flip
from compare import tail_quiver, rand_yes
from multiprocessing import Pool
mp.mp.dps = 80

def evalp(p, r): return sum(mp.mpf(c) * r ** i for i, c in enumerate(p))

def zvectors(B, lam_ref, od):
    n = len(B); od.R.refine_to(260)
    rho = mp.mpf(od.R.lo().numerator) / od.R.lo().denominator
    UiT = M.transpose(M.inv_unitri(od.U)); out = {}
    for tag, lam, r in (('+', od.lp, rho), ('-', od.lm, 1 / rho)):
        lv = [evalp(p, rho) for p in lam]
        zpos = [sum(UiT[a][b] * lv[b] for b in range(n)) for a in range(n)]
        z0 = [None] * n
        for a in range(n): z0[lam_ref[a]] = zpos[a]
        out[tag] = (z0, r)
    return out

TOL = mp.mpf(10) ** -50

def signs(B, O, k, z0, r):
    n = len(B); z = [(-r) ** k[x] * z0[x] for x in range(n)]
    a = [z[y] - sum(B[x][y] * z[x] for x in range(n) if (x, y) in O) for y in range(n)]
    return [0 if abs(v) < TOL * (1 + abs(z[i])) else (1 if v > 0 else -1) for i, v in enumerate(a)]

def violations(B, O, eps):
    if 0 in eps: return 10 ** 6
    best = None
    for g in (1, -1):
        v = 0
        for x, y in O:
            ex, ey = g * eps[x], g * eps[y]
            if (ex, ey) == (-1, 1) or (ex == ey and B[x][y] < 0): v += 1
        best = v if best is None else min(best, v)
    return best

def analyse(B, greedy_starts=200):
    n = len(B); lam0 = find_lambda(B)
    if lam0 is None: return dict(empty=True)
    cls = flip_class(B, lam0); lam_ref = cls[0]['lam']
    od = M.ExactOrder(B, lam_ref)
    if od.type != 'wild': return dict(type=od.type)
    Z = zvectors(B, lam_ref, od)
    idx = {c['O']: i for i, c in enumerate(cls)}
    nbrs = []
    for c in cls:
        O = c['O']; nb = [idx[flip(O, x)] for x in sources(n, O) + sinks(n, O)]
        nbrs.append(nb)
    out = dict(n=n, classes=len(cls))
    rnd = random.Random(0)
    for tag in '+-':
        z0, r = Z[tag]
        viol = [violations(B, c['O'], signs(B, c['O'], c['k'], z0, r)) for c in cls]
        sp = [i for i, v in enumerate(viol) if v == 0]
        starts = range(len(cls)) if len(cls) <= greedy_starts else rnd.sample(range(len(cls)), greedy_starts)
        succ = 0; steps = []
        for st in starts:
            cur = st; s = 0
            while viol[cur] > 0:
                bn = min(nbrs[cur], key=lambda j: viol[j])
                if viol[bn] >= viol[cur]: break
                cur = bn; s += 1
            if viol[cur] == 0: succ += 1; steps.append(s)
        # distance (flip-graph BFS) between the sign-passing classes of + and -
        out[tag] = dict(signpass=len(sp), sp_ids=sp, greedy_success=succ, greedy_starts=len(starts),
                        max_steps=max(steps) if steps else None, local_minima=sum(1 for i in range(len(cls)) if viol[i] > 0 and all(viol[j] >= viol[i] for j in nbrs[i])))
    # intrinsic candidates: spreads of the heights H+ = log|z+|/log rho, H- = log|z-|/log rho over the class
    lr = mp.log(1 / Z['-'][1])
    hp = [mp.log(abs(v)) / lr for v in Z['+'][0]]; hm = [mp.log(abs(v)) / lr for v in Z['-'][0]]
    spr = []
    for c in cls:
        Hp = [hp[x] + c['k'][x] for x in range(n)]; Hm = [hm[x] - c['k'][x] for x in range(n)]
        spr.append((float(max(Hp) - min(Hp)), float(max(Hm) - min(Hm))))
    for tag in '+-':
        if out[tag]['signpass'] == 1:
            i0 = out[tag]['sp_ids'][0]
            for name, f in (('sp+', lambda t: t[0]), ('sp-', lambda t: t[1]), ('sum', lambda t: t[0] + t[1]), ('max', lambda t: max(t))):
                out[tag]['rank_' + name] = sum(1 for t in spr if f(t) < f(spr[i0]) - 1e-12)
    if out['+']['signpass'] == 1 and out['-']['signpass'] == 1:
        a, b = out['+']['sp_ids'][0], out['-']['sp_ids'][0]
        dist = {a: 0}; q = [a]
        while q:
            u = q.pop(0)
            for v in nbrs[u]:
                if v not in dist: dist[v] = dist[u] + 1; q.append(v)
        out['dist_plus_minus'] = dist[b]
        ka, kb = cls[a]['k'], cls[b]['k']; d = [x - y for x, y in zip(ka, kb)]
        out['pot_diff_range'] = max(d) - min(d)
    return out

def work(args):
    name, B = args
    def h(*a): raise TimeoutError()
    signal.signal(signal.SIGALRM, h); signal.alarm(900)
    try: r = analyse(B)
    except TimeoutError: r = dict(timeout=True)
    except Exception as e: r = dict(error=repr(e)[:300])
    signal.alarm(0); r['name'] = name; r['u'] = M.upper(B); return r

def jobs_all():
    D = '/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/'
    jobs = []
    for S in ('selftest', 'r4b2', 'r4b3'):
        for l in open(D + 'py_%s.jsonl' % S):
            r = json.loads(l); B = M.from_upper(tuple(r['u']))
            if M.is_connected(B) and not M.is_acyclic(B): jobs.append((S + '_' + r['answer'], B))
    for tri in [(1, 2, 2), (1, 3, 3), (2, 2, 1), (1, 2, 3), (2, 3, 3)]:
        for t in range(1, 7):
            for o in itertools.product((0, 1), repeat=t):
                if t >= 3 and o not in [(0,) * t, (1,) * t, tuple(i % 2 for i in range(t))]: continue
                jobs.append(('tail%d_YES?' % t, tail_quiver(tri, t, o)))
    for n in (5, 6, 7):
        for i in range({5: 40, 6: 25, 7: 10}[n]): jobs.append(('rand%d_YES' % n, rand_yes(n, 2, n + 2, 9000 * n + i)))
    return jobs

if __name__ == '__main__':
    jobs = jobs_all()
    nproc = int(ARGS[0]) if ARGS else 4
    agg = {}
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            print(json.dumps(r, default=str), flush=True)
            if '+' not in r: continue
            key = r['name']
            a = agg.setdefault(key, dict(cases=0, uniq_plus=0, uniq_minus=0, none_plus=0, none_minus=0, greedy_all=0, max_classes=0))
            a['cases'] += 1; a['uniq_plus'] += r['+']['signpass'] == 1; a['uniq_minus'] += r['-']['signpass'] == 1
            a['none_plus'] += r['+']['signpass'] == 0; a['none_minus'] += r['-']['signpass'] == 0
            a['greedy_all'] += all(r[t]['greedy_success'] == r[t]['greedy_starts'] for t in '+-')
            a['max_classes'] = max(a['max_classes'], r['classes'])
            a['same_pm'] = a.get('same_pm', 0) + (r.get('dist_plus_minus') == 0)
            for nm in ('sp+', 'sp-', 'sum', 'max'):
                a['r0_' + nm] = a.get('r0_' + nm, 0) + (r['+'].get('rank_' + nm) == 0)
    for k, a in sorted(agg.items()): print('AGG', k, a, flush=True)
