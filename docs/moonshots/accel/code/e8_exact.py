"""E8 (exact): xalgn.accel at O+ on a sample of E1/E2 instances (all n); end checked (obtuse, triangular,
certified by certify_tail). usage: e8_exact.py OUT GEN SEED0 NTASKS"""
import sys, json, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import alib, xalgn, e1_adv, e2_deep
import mutation_acyclic as M
GEN = None
def init(g):
    global GEN; GEN = g
def task(seed):
    rng = random.Random(seed)
    if GEN == 'e1': kind, n, B0, path = e1_adv.make(rng)
    else: n, B0, path = e2_deep.make(rng); kind = 'deep'
    B = [r[:] for r in B0]
    for v in path:
        B = M.mutate(B, v)
        if alib.beta(B).bit_length() > 200: return dict(seed=seed, skip='big')
    if M.is_acyclic(B) or not M.is_connected(B): return dict(seed=seed, skip=1)
    rec = dict(seed=seed, kind=kind, n=n, L=len(path), log2beta=alib.beta(B).bit_length()); t0 = time.time()
    od, why = alib.select_od(B)
    if od is None: rec['skip'] = 'select:' + why; return rec
    runs = []
    for s in od.grid()[1:]:
        r = xalgn.accel(od, s)
        ok = None
        if r['kind'] == 'obtuse':
            aq = M.acyclic_from_gamma(od.U, r['G']); ok = bool(aq) and M.certify_tail(od, r['G']) is not None
        runs.append([r['kind'], r['it'], r['thick'], r['thin'], r['jump'], r['equiv'], ok])
    rec['runs'] = runs; rec['sec'] = round(time.time() - t0, 1)
    return rec
if __name__ == '__main__':
    out, gen, seed0, nt = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    with Pool(56, initializer=init, initargs=(gen,)) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
