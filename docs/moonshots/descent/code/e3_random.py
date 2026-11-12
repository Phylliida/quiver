"""E3: random YES instances with adaptive precision; records steps, ht0 = ||G_fin^-1||_1, maxC0, beta, L, and
ell = number of walls between Q0's fundamental chamber and the target chamber (|Inv| of transported phi).
usage: python3 e3_random.py OUT SEED NTASKS"""
import sys, json, random, time, math
from multiprocessing import Pool
import dlib
import mutation_acyclic as M

def inv_count(B0, f, cap=10 ** 5):
    n = len(B0); S0 = M.sym(M.companion(B0, list(range(n)))); f = list(f); cnt = 0
    while True:
        k = next((k for k in range(n) if f[k] < 0), None)
        if k is None: return cnt
        fk = f[k]; f = [f[j] - S0[k][j] * fk for j in range(n)]; cnt += 1
        if cnt > cap: return None

def task(args):
    n, W, L, seed = args
    rng = random.Random(seed)
    B0 = dlib.rand_acyclic(n, W, rng)
    B, C, path = dlib.random_seed(B0, L, rng)
    rec = dict(n=n, W=W, L=L, seed=seed, B0=M.upper(B0), B=M.upper(B), path=path,
               beta=max(abs(x) for r in B for x in r), maxC=max(abs(x) for r in C for x in r))
    if len(str(rec['beta'])) > 40 or len(str(rec['maxC'])) > 40: rec['skip'] = 'big'; return rec
    if not M.is_connected(B): rec['skip'] = 'disconnected'; return rec
    dlib.set_precision(B, C)
    sig = dlib.seed_order(B0, B, C); rec['sigma'] = sig
    t0 = time.time(); sp = dlib.Spec(B, sig); rec['type'] = sp.type
    if sp.type != 'wild': return rec
    rec['rho'] = float(sp.rho)
    # transport matrix L (columns = c-vectors in sigma order) and its inverse
    Lm = [[C[i][sig[a]] for a in range(n)] for i in range(n)]
    Li = M.int_inverse(Lm)
    runs = []
    for s in sp.grid[1:]:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < dlib.mp.mpf(10) ** -30: runs.append(dict(kind='zero')); continue
        st, G, H = dlib.descent_f(sp.U, Phi, N_cap=200000)
        a = dlib.analyse_end(sp.U, G) if st['kind'] == 'obtuse' else {}
        m = dlib.certify_small(sp.od, G, 3) if a.get('tri') else None
        f = [sum(Li[a_][k] * Phi[a_] for a_ in range(n)) for k in range(n)]   # phi(L^-1 e_k)
        ell = inv_count(B0, f)
        if ell is None: ell = inv_count(B0, [-x for x in f]); sgn = -1
        else: sgn = 1
        runs.append(dict(s=float(s), steps=st['steps'], kind=st['kind'], case1=st['case1'], case2=st['case2'],
                         alphas=st['alphas'], maxent=st['maxent'], tri=a.get('tri'), m=m, ht0=a.get('ht0'),
                         maxC0=a.get('maxC0'), maxG=a.get('maxG'), ell=ell, sgn=sgn))
    rec['runs'] = runs; rec['secs'] = time.time() - t0
    return rec

if __name__ == '__main__':
    out, seed0, ntasks = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed0); tasks = []
    for t in range(ntasks):
        n = rng.choice([3, 4, 5, 6]); W = rng.choice([1, 2, 3, 5]); L = rng.choice([0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15])
        tasks.append((n, W, L, seed0 * 100000 + t))
    with Pool(8) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, tasks, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
