"""E1: adversarial sweep of the accelerated descent (float exploration). usage: e1_adv.py OUT SEED NTASKS"""
import sys, json, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import alib
import mutation_acyclic as M

def make(rng):
    kind = rng.choice(['random', 'nkron', 'naff', 'naff_mix'])
    n = rng.choice([3, 4, 4, 5, 5, 6, 6, 7, 8, 9])
    W = rng.choice([1, 1, 2, 2, 3])
    B0 = alib.rand_acyclic(n, W, rng, p=rng.choice([0.4, 0.6, 0.8]))
    if kind == 'random':
        path = alib.random_path(n, rng.choice([5, 10, 15, 20, 30, 40]), rng)
    elif kind == 'nkron':
        path = alib.nested_kronecker(B0, rng.choice([2, 4, 8, 12]), rng.choice([5, 20, 60]), rng, mix=0.2)
    elif kind == 'naff':
        path = alib.nested_affine(B0, rng.choice([2, 4, 8, 12]), rng.choice([5, 20, 60]), rng, mix=0.2)
    else:
        path = alib.nested_affine(B0, rng.choice([4, 8, 16]), rng.choice([3, 10, 30]), rng, mix=0.5)
    return kind, n, B0, path

def task(seed):
    rng = random.Random(seed)
    kind, n, B0, path = make(rng)
    B, C = alib.run_path(B0, path)
    b = alib.beta(B); rec = dict(seed=seed, kind=kind, n=n, L=len(path), log10beta=round(b.bit_length() * 0.30103, 1))
    if rec['log10beta'] > 60 or not M.is_connected(B) or M.is_acyclic(B): rec['skip'] = 1; return rec
    rec['B'] = M.upper(B)
    t0 = time.time()
    try:
        inst = alib.instance(B0, path)
    except Exception as ex:
        rec['skip'] = 'inst:' + repr(ex)[:80]; return rec
    out = {}
    for tag in ('seed', 'sel'):
        if tag == 'seed': sp = inst['sp']
        else:
            sp, why = alib.select_spec(B, C)
            if sp is None: out[tag] = dict(fail=why); continue
        if sp.type != 'wild': out[tag] = dict(type=sp.type); continue
        runs = []
        for s, Phi in alib.phis(sp):
            a = alib.acc_f(sp.U, Phi, N_cap=20000)
            g = alib.greedy_f(sp.U, Phi, N_cap=20000)
            same = None
            if g['kind'] == 'obtuse' and a['kind'] == 'obtuse':
                same = sorted(map(tuple, g['G'])) == sorted(map(tuple, a['G']))
            runs.append([g['steps'] if g['kind'] != 'cap' else -1, a['it'], a['jumps'], a['kind'], same, a['jumped']])
        out[tag] = dict(order=list(sp.U and sp.od.order), runs=runs)
    rec['res'] = out; rec['sec'] = round(time.time() - t0, 2)
    return rec

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(48) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
