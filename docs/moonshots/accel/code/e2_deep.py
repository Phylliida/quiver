"""E2: deep-cusp sweep of the accelerated descent (float exploration). usage: e2_deep.py OUT SEED NTASKS"""
import sys, json, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import alib
import mutation_acyclic as M

def translate(B, rng, kmin, kmax):
    opts = [('k', p) for p in alib.kron_pairs(B)] + [('c', c) for c in alib.affine_cycles(B)]
    if not opts: return B, []
    t, S = rng.choice(opts); k = rng.randint(kmin, kmax); seq = []; X = [r[:] for r in B]
    if t == 'k':
        i, j = S
        if rng.random() < 0.5: i, j = j, i
        seq = [i, j] * (k // 2) + ([i] if k % 2 else [])
        for v in seq: X = M.mutate(X, v)
    else:
        for _ in range(max(1, k // len(S))):
            w = alib.subquiver_coxeter_word(X, S)
            for v in w: X = M.mutate(X, v)
            seq += w
    return X, seq

def make(rng):
    while True:
        n = rng.choice([3, 4, 5, 6, 7, 8, 9, 10]); W = rng.choice([1, 2, 2, 3])
        B0 = alib.rand_acyclic(n, W, rng, p=rng.choice([0.4, 0.6, 0.8]))
        if alib.kron_pairs(B0) or alib.affine_cycles(B0): break
    B = [r[:] for r in B0]; path = []
    pre = alib.random_path(n, rng.choice([0, 0, 2, 4]), rng)
    for v in pre: B = M.mutate(B, v)
    path += pre
    levels = rng.choice([1, 1, 2, 3])
    for lev in range(levels):
        B, seq = translate(B, rng, *(rng.choice([(100, 400), (400, 2000), (2000, 6000)]) if lev == 0 else (5, 300)))
        path += seq
        suf = alib.random_path(n, rng.choice([0, 1, 3, 6]), rng, prev=path[-1] if path else None)
        for v in suf: B = M.mutate(B, v)
        path += suf
    return n, B0, path

def task(seed):
    rng = random.Random(seed)
    n, B0, path = make(rng)
    B, C = alib.run_path(B0, path)
    b = alib.beta(B); rec = dict(seed=seed, n=n, L=len(path), log10beta=round(b.bit_length() * 0.30103, 1))
    if rec['log10beta'] > 50 or not M.is_connected(B) or M.is_acyclic(B): rec['skip'] = 1; return rec
    rec['B'] = M.upper(B); t0 = time.time()
    try: inst = alib.instance(B0, path)
    except Exception as ex: rec['skip'] = 'inst:' + repr(ex)[:80]; return rec
    out = {}
    for tag in ('seed', 'sel'):
        if tag == 'seed': sp = inst['sp']
        else:
            sp, why = alib.select_spec(B, C)
            if sp is None: out[tag] = dict(fail=why); continue
        if sp.type != 'wild': out[tag] = dict(type=sp.type); continue
        runs = []
        for s, Phi in alib.phis(sp):
            a = alib.acc_f(sp.U, Phi, N_cap=5000)
            runs.append([a['it'], a['jumps'], a['kind'], a['jumped'], a['single']])
        out[tag] = dict(order=list(sp.od.order), runs=runs)
    rec['res'] = out; rec['sec'] = round(time.time() - t0, 2)
    return rec

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(56) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
