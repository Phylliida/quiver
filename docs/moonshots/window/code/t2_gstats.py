"""T2: structure of the good set G(sigma) on YES inputs, minimal |m| on the solver's grid, and m = 0 certification by a
single descent at theta inside G.
usage: python3 t2_gstats.py OUT (file FILE | rand SEED NTASKS)"""
import sys, json, time, random, itertools
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/descent/code')
import tp_classes
sys.argv = argv
from fractions import Fraction
from multiprocessing import Pool
import mutation_acyclic as M
import mpmath as mp
from gset import ExactG, FloatG, exact_Cm_certifies
import dlib

def frac_sqrt_exp(x, L):
    """rational s with s^2 ~ exp(x L) (x in period units)."""
    v = mp.sqrt(mp.e ** (x * L))
    return Fraction(int(mp.nint(v * 2 ** 40)), 2 ** 40)

def targets(fg):
    """one target x per good interval: midpoint (bounded) or extreme breakpoint +- 0.5 (tails)."""
    out = []
    for lo, hi in fg.intervals:
        if lo == -mp.inf and hi == mp.inf: out.append(mp.mpf('0.37'))
        elif lo == -mp.inf: out.append(hi - mp.mpf(0.5))
        elif hi == mp.inf: out.append(lo + mp.mpf(0.5))
        else: out.append((lo + hi) / 2)
    return out

def analyze(B, true_sigma=None, cap=3000, descents=True):
    n = len(B); recs = []
    cls = [tuple(o) for o in tp_classes.classes(B)]
    tkey = None
    if true_sigma is not None:
        pos = {v: i for i, v in enumerate(true_sigma)}
        tkey = tuple(sorted((v, w) for v in range(n) for w in range(n) if B[v][w] and pos[v] < pos[w]))
    for o in cls:
        pos = {v: i for i, v in enumerate(o)}
        key = tuple(sorted((v, w) for v in range(n) for w in range(n) if B[v][w] and pos[v] < pos[w]))
        od = M.ExactOrder(B, o); r = dict(order=o, type=od.type, true=(key == tkey))
        if od.type != 'wild': recs.append(r); continue
        fg = FloatG(od)
        if fg.degenerate: r['deg'] = True; recs.append(r); continue
        r['G'] = bool(fg.intervals); r['nbp'] = len(fg.bpx)
        r['bpx'] = [float(x) for x in fg.bpx]
        r['iv'] = [(float(a), float(b)) for a, b in fg.intervals]
        r['tail_minus'] = fg.good[0]; r['tail_plus'] = fg.good[-1]
        r['rho'] = float(fg.rho)
        grid = od.grid(); r['minm'] = [fg.min_abs_m(s * s) for s in grid]
        if descents and fg.intervals:
            outs = []
            for x in targets(fg):
                s = frac_sqrt_exp(x, fg.L)
                kind, G = M.descent(od, s, cap, 10 ** 60)
                tri = kind == 'obtuse' and M.acyclic_from_gamma(od.U, G) is not None
                c0 = exact_Cm_certifies(od, G, 0) if tri else None
                outs.append(dict(x=float(x), kind=kind, tri=tri, cert0=c0))
            r['desc'] = outs
        recs.append(r)
    return recs

def task_file(u):
    B = M.from_upper(tuple(u)); t = time.time()
    mp.mp.dps = 60
    return dict(u=u, n=len(B), recs=analyze(B), sec=round(time.time() - t, 2))

def task_rand(args):
    n, W, L, seed = args[:4]; pe = args[4] if len(args) > 4 else 0.8
    rng = random.Random(seed)
    B0 = dlib.rand_acyclic(n, W, rng, p=pe); B, C, path = dlib.random_seed(B0, L, rng)
    if not M.is_connected(B) or M.is_acyclic(B): return dict(seed=seed, skip=True)
    if len(str(max(abs(x) for r in B for x in r))) > 15: return dict(seed=seed, skip=True)
    dlib.set_precision(B, C); mp.mp.dps = max(mp.mp.dps, 60)
    sig = dlib.seed_order(B0, B, C); t = time.time()
    try:
        recs = analyze(B, sig)
    except Exception as e:
        return dict(seed=seed, err=repr(e)[:200])
    return dict(seed=seed, n=n, W=W, L=L, u=M.upper(B), B0=M.upper(B0), sigma=sig, recs=recs, sec=round(time.time() - t, 2))

if __name__ == '__main__':
    out = sys.argv[1]
    if sys.argv[2] == 'file':
        us = []
        for l in open(sys.argv[3]):
            rec = json.loads(l)
            if rec.get('answer') != 'YES': continue
            B = M.from_upper(tuple(rec['u']))
            if len(M.components(B)) > 1 or M.is_acyclic(B): continue
            us.append(rec['u'])
        tasks, fn = us, task_file
    elif sys.argv[2] == 'rands':
        seed0, nt = int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed0); tasks = []
        for t in range(nt):
            n = rng.choice([5, 6, 7]); W = rng.choice([1, 2]); L = rng.choice([4, 6, 8, 10, 12])
            tasks.append((n, W, L, seed0 * 100000 + t, 0.35))
        fn = task_rand
    else:
        seed0, nt = int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed0); tasks = []
        for t in range(nt):
            n = rng.choice([3, 4, 4, 5, 5, 6]); W = rng.choice([1, 2, 3]); L = rng.choice([2, 4, 6, 8, 10, 12, 15])
            tasks.append((n, W, L, seed0 * 100000 + t))
        fn = task_rand
    with Pool(int(__import__('os').environ.get('NPROC', '6'))) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(fn, tasks, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
