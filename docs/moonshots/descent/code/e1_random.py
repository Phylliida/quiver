"""E1: descent length at seed orders of random YES instances (random mutation sequences from acyclic quivers).
usage: python3 e1_random.py OUT.jsonl SEED NTASKS"""
import sys, json, random, time, math
from multiprocessing import Pool
import dlib
import mutation_acyclic as M

def task(args):
    n, W, L, seed = args
    rng = random.Random(seed)
    B0 = dlib.rand_acyclic(n, W, rng)
    B, C, path = dlib.random_seed(B0, L, rng)
    rec = dict(n=n, W=W, L=L, seed=seed, B0=M.upper(B0), B=M.upper(B), path=path,
               beta=max(abs(x) for r in B for x in r), maxC=max(abs(x) for r in C for x in r),
               sumC=sum(abs(x) for r in C for x in r))
    if not M.is_connected(B): rec['skip'] = 'disconnected'; return rec
    sig = dlib.seed_order(B0, B, C); rec['sigma'] = sig
    t0 = time.time()
    sp = dlib.Spec(B, sig)
    rec['type'] = sp.type
    if sp.type != 'wild': return rec
    rec['rho'] = float(sp.rho)
    th = sp.theta(); rec['theta'] = [float(x) for x in th]
    runs = []
    for s in sp.grid[1:]:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < mp_eps(): runs.append(dict(kind='zero')); continue
        st, G, H = dlib.descent_f(sp.U, Phi, N_cap=200000)
        a = dlib.analyse_end(sp.U, G) if st['kind'] == 'obtuse' else {}
        m = dlib.certify_small(sp.od, G, 3) if a.get('tri') else None
        runs.append(dict(s=float(s), steps=st['steps'], kind=st['kind'], case1=st['case1'], case2=st['case2'],
                         alphas=st['alphas'], maxent=st['maxent'], H0max=st['H0max'], H0sum=st['H0sum'],
                         hmin=st['hmin'], tri=a.get('tri'), coherent=a.get('coherent'), cert0=a.get('cert0'),
                         ht0=a.get('ht0'), maxC0=a.get('maxC0'), maxG=a.get('maxG'), m=m))
    rec['runs'] = runs; rec['secs'] = time.time() - t0
    return rec

def mp_eps():
    return dlib.mp.mpf(10) ** (-40)

if __name__ == '__main__':
    out, seed0, ntasks = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed0); tasks = []
    for t in range(ntasks):
        n = rng.choice([3, 4, 4, 5, 5, 6]); W = rng.choice([1, 2, 3, 5]); L = rng.choice([0, 1, 2, 3, 4, 6, 8, 10, 12, 15, 20])
        tasks.append((n, W, L, seed0 * 100000 + t))
    with Pool(8) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, tasks, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
