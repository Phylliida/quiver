"""E11: steps at seed orders for n = 7, 8 (small weights), greedy and accelerated."""
import sys, json, random
from multiprocessing import Pool
import dlib, acc
import mutation_acyclic as M
mp = dlib.mp
def task(seed):
    rng = random.Random(seed); n = rng.choice([7, 8]); W = rng.choice([1, 2]); L = rng.choice([0, 2, 4, 6, 8, 10])
    B0 = dlib.rand_acyclic(n, W, rng, p=0.5); B, C, path = dlib.random_seed(B0, L, rng)
    if not M.is_connected(B) or max(abs(x) for r in B for x in r).bit_length() > 100: return None
    dlib.set_precision(B, C); sig = dlib.seed_order(B0, B, C); sp = dlib.Spec(B, sig)
    if sp.type != 'wild': return None
    out = []
    for s in sp.grid[1:]:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < mp.mpf(10) ** -30: continue
        st = dlib.descent_f(sp.U, Phi)[0]; a = {}; acc.acc_descent(sp.U, Phi, stats=a)
        out.append((st['steps'], a['iterations']))
    return dict(n=n, W=W, L=L, runs=out)
if __name__ == '__main__':
    with Pool(8) as pool, open(sys.argv[1], 'w') as f:
        for r in pool.imap_unordered(task, range(int(sys.argv[2])), chunksize=1):
            if r: f.write(json.dumps(r) + '\n'); f.flush()
