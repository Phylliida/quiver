"""E5 (exact): ACCEL in rank 3 at the selected class O+ for all grid values; end checked (obtuse, triangular,
certificate by certify_tail), macro-step counts vs log beta and vs the Theorem R3 bound.
usage: e5_rank3.py OUT SEED0 NTASKS"""
import sys, json, random, time, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import alib, xalgn
import mutation_acyclic as M

def make(rng):
    kind = rng.choice(['random', 'random', 'nkron', 'deep'])
    while True:
        B0 = alib.rand_acyclic(3, rng.choice([2, 3, 4, 6]), rng, p=1.0)
        if alib.kron_pairs(B0) or kind == 'random': break
    if kind == 'random':
        path = alib.random_path(3, rng.choice([5, 8, 12, 16, 20, 25, 30]), rng)
    elif kind == 'nkron':
        path = alib.nested_kronecker(B0, rng.choice([4, 8, 16, 32]), rng.choice([5, 50, 500]), rng, mix=0.3)
    else:
        path = alib.nested_kronecker(B0, rng.choice([1, 2, 3]), rng.choice([10 ** 3, 10 ** 4, 10 ** 5]), rng, mix=0.0)
    return kind, B0, path

def task(seed):
    rng = random.Random(seed)
    kind, B0, path = make(rng)
    B = [r[:] for r in B0]
    for v in path:
        B = M.mutate(B, v)
        if alib.beta(B).bit_length() > 3000: return dict(seed=seed, kind=kind, L=len(path), skip='big')
    b = alib.beta(B); rec = dict(seed=seed, kind=kind, L=len(path), log2beta=b.bit_length())
    if rec['log2beta'] > 3000 or M.is_acyclic(B) or not M.is_connected(B): rec['skip'] = 1; return rec
    t0 = time.time()
    od, why = alib.select_od(B)
    if od is None: rec['skip'] = 'select:' + why; return rec
    runs = []
    for s in od.grid()[1:]:
        r = xalgn.accel(od, s)
        ok = None; X = None
        if r['kind'] == 'obtuse':
            aq = M.acyclic_from_gamma(od.U, r['G'])
            ce = M.certify_tail(od, r['G']) if aq else None
            ok = bool(aq) and ce is not None
            st = xalgn.XState(od, s); H0 = max(st.log2(h) for h in st.H)
            st2 = xalgn.XState(od, s, r['G']); hmin = min(st2.log2(h) for h in st2.H)
            X = H0 - hmin
        runs.append(dict(kind=r['kind'], it=r['it'], thick=r['thick'], thin=r['thin'], jump=r['jump'],
                         pairred=r['pairred'], equiv=r['equiv'], ok=ok, X=round(X, 2) if X is not None else None))
    rec['B'] = M.upper(B); rec['runs'] = runs; rec['sec'] = round(time.time() - t0, 2)
    return rec

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(56) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
