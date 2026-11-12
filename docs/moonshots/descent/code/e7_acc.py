"""E7: accelerated vs greedy descent at seed orders of random YES instances and of 'mixed' families
(affine translation k times, then random mutations). usage: python3 e7_acc.py OUT SEED NTASKS"""
import sys, json, random, time, math
from multiprocessing import Pool
import dlib, acc
import mutation_acyclic as M
mp = dlib.mp

AFF = [((2, 1, 1), (0, 1)), ((2, 1, 0, 1, 1, 1), (0, 1)), ((1, 1, 1, 1, 0, 1), (0, 1, 2)), ((1, 1, 2, 1, 0, 0), (0, 1, 2)),
       ((1, 0, 1, 1, 1, 0, 0, 1, 0, 1), (0, 1, 2, 3))]

def task(args):
    kind, seed = args
    rng = random.Random(seed)
    if kind == 'random':
        n = rng.choice([3, 4, 5, 6]); W = rng.choice([1, 2, 3, 5]); L = rng.choice([2, 4, 6, 8, 10, 12, 15, 20, 25])
        B0 = dlib.rand_acyclic(n, W, rng); B, C, path = dlib.random_seed(B0, L, rng); k = 0
    else:
        up, S = rng.choice(AFF); B0 = M.from_upper(list(up)); n = len(B0)
        k = rng.choice([5, 20, 80, 320]); L = rng.choice([0, 2, 4, 6])
        path = list(S) * k
        prev = None
        for _ in range(L):
            v = rng.choice([x for x in range(n) if x != prev]); prev = v; path.append(v)
        B, C = dlib.run_path(B0, path)
    beta = max(abs(x) for r in B for x in r); maxC = max(abs(x) for r in C for x in r)
    rec = dict(kind=kind, seed=seed, n=n, L=L, k=k, logbeta=beta.bit_length() * 0.30103, logC=maxC.bit_length() * 0.30103)
    if beta.bit_length() > 200 or maxC.bit_length() > 200 or not M.is_connected(B): rec['skip'] = 1; return rec
    rec['B'] = M.upper(B); rec['beta'] = beta
    dlib.set_precision(B, C)
    sig = dlib.seed_order(B0, B, C); sp = dlib.Spec(B, sig)
    if sp.type != 'wild': rec['skip'] = 2; return rec
    runs = []
    for s in sp.grid[1:]:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < mp.mpf(10) ** -30: continue
        st, G, H = dlib.descent_f(sp.U, Phi, N_cap=10 ** 5)
        a = {}; ka, Ga, Ha = acc.acc_descent(sp.U, Phi, N_cap=10 ** 5, stats=a)
        same = sorted(map(tuple, G)) == sorted(map(tuple, Ga))
        runs.append(dict(steps=st['steps'], kind=st['kind'], acc_kind=ka, acc_it=a['iterations'], jumps=a['jumps'], same=same))
    rec['runs'] = runs
    return rec

if __name__ == '__main__':
    out, seed0, ntasks = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    tasks = [('random' if t % 2 == 0 else 'mixed', seed0 * 100000 + t) for t in range(ntasks)]
    with Pool(7) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, tasks, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
