"""E6: slow-growth quivers (minimal hyperbolic trees T_{p,q,r} with rho near Lehmer's number, single arrows),
random mutation paths; ALGn vs acc (float exploration). usage: e6_slow.py OUT SEED0 NTASKS"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import alib, algn, e4_algn
import mutation_acyclic as M
import mpmath as mp

def tree(p, q, r, rng):
    """T_{p,q,r}: three arms of lengths p-1, q-1, r-1 from a centre; random orientation; topological labels."""
    edges = []; nxt = 1
    for L in (p, q, r):
        prev = 0
        for _ in range(L - 1): edges.append((prev, nxt)); prev = nxt; nxt += 1
    n = nxt; B = [[0] * n for _ in range(n)]
    for (a, b) in edges:
        if rng.random() < 0.5: a, b = b, a
        B[a][b] = 1; B[b][a] = -1
    # relabel topologically
    rem = set(range(n)); order = []
    while rem:
        v = min(x for x in rem if all(B[w][x] <= 0 for w in rem)); order.append(v); rem.discard(v)
    return [[B[order[a]][order[b]] for b in range(n)] for a in range(n)]

TREES = [(2, 3, 7), (2, 4, 5), (3, 3, 4), (2, 3, 8), (2, 3, 9), (2, 5, 5)]

def task(seed):
    rng = random.Random(seed)
    pqr = rng.choice(TREES); B0 = tree(*pqr, rng); n = len(B0)
    path = alib.random_path(n, rng.choice([10, 20, 40, 80, 120]), rng)
    B, C = alib.run_path(B0, path)
    b = alib.beta(B); rec = dict(seed=seed, tree=pqr, n=n, L=len(path), log10beta=round(b.bit_length() * 0.30103, 1))
    if rec['log10beta'] > 40 or M.is_acyclic(B): rec['skip'] = 1; return rec
    inst = alib.instance(B0, path); sp = inst['sp']
    if sp.type != 'wild': rec['skip'] = 'type'; return rec
    runs = []
    for s, Phi in alib.phis(sp)[::3]:
        r = algn.algn_f(sp.U, Phi, trace=True, N_cap=50000); a = alib.acc_f(sp.U, Phi, N_cap=50000)
        g = alib.greedy_f(sp.U, Phi, N_cap=50000)
        ph = e4_algn.phases(r['trace'])
        runs.append(dict(greedy=g['steps'], acc=a['it'], it=r['it'], thick=r['thick'], thin=r['thin'], jumps=r['jumps'],
                         maxphase=max(ph) if ph else 0, kind=r['kind'],
                         same=sorted(map(tuple, r['G'])) == sorted(map(tuple, a['G']))))
    rec['rho'] = float(sp.rho); rec['runs'] = runs
    return rec

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(56) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
