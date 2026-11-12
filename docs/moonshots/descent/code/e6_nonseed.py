"""E6: descents at all orders (one per Lambda(B) class, and all n! orders for n<=4) of YES instances: steps at
certifying vs non-certifying orders, cap-outs, Lorentzian signature. usage: python3 e6_nonseed.py OUT SEED NTASKS"""
import sys, json, random, time, itertools
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
import tp_classes
sys.argv = argv
from multiprocessing import Pool
import dlib, acc
import mutation_acyclic as M
mp = dlib.mp

def neg_eigs(U):
    S = M.sym(U); E = mp.eigsy(mp.matrix(S), eigvals_only=True)
    return sum(1 for x in E if x < 0)

def run_order(B, o, cap):
    sp = dlib.Spec(B, o)
    if sp.type != 'wild': return dict(order=o, type=sp.type)
    rec = dict(order=o, type='wild', neg=neg_eigs(sp.U), runs=[])
    for s in sp.grid[1:]:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < mp.mpf(10) ** -30: continue
        st, G, H = dlib.descent_f(sp.U, Phi, N_cap=cap, E_cap=10 ** 40)
        tri = dlib.analyse_end(sp.U, G)['tri'] if st['kind'] == 'obtuse' else None
        m = dlib.certify_small(sp.od, G, 3) if tri else None
        a = {}
        ka, Ga, Ha = acc.acc_descent(sp.U, Phi, N_cap=cap, stats=a)
        rec['runs'].append(dict(steps=st['steps'], kind=st['kind'], tri=tri, m=m, acc_it=a['iterations'], acc_kind=ka))
    return rec

def task(args):
    n, W, L, seed, cap = args
    rng = random.Random(seed)
    B0 = dlib.rand_acyclic(n, W, rng); B, C, path = dlib.random_seed(B0, L, rng)
    if not M.is_connected(B) or M.is_acyclic(B): return dict(seed=seed, skip=True)
    if len(str(max(abs(x) for r in B for x in r))) > 12: return dict(seed=seed, skip=True)
    dlib.set_precision(B, C); mp.mp.dps = max(mp.mp.dps, 60)
    sig = dlib.seed_order(B0, B, C)
    ords = [tuple(o) for o in tp_classes.classes(B)] if n >= 5 else list(itertools.permutations(range(n)))
    out = dict(seed=seed, n=n, W=W, L=L, B=M.upper(B), sigma=sig, beta=max(abs(x) for r in B for x in r),
               nclasses=len(tp_classes.classes(B)), orders=[])
    for o in ords:
        r = run_order(B, list(o), cap); r['inLambda'] = tp_classes.prescribed_ok(B, o)
        out['orders'].append(r)
    return out

if __name__ == '__main__':
    out, seed0, ntasks = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed0); tasks = []
    for t in range(ntasks):
        n = rng.choice([4, 4, 5]); W = rng.choice([1, 2, 3]); L = rng.choice([2, 3, 4, 6, 8])
        tasks.append((n, W, L, seed0 * 100000 + t, 3000))
    with Pool(8) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, tasks, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
