"""V2: deep-cusp YES inputs (E2 generator, log10 beta <= 30): decide() with plain descents vs ACCEL descents,
spectral path forced (comb, vortex, sub3 skipped). Per-instance timeout. usage: v2_deep.py OUT NTASKS TIMEOUT"""
import sys, json, time, random, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import mutation_acyclic as M
import accel_solver, alib, e2_deep
from multiprocessing import Pool
ORIG = M.descent_gen
def setup():
    M.combinatorial_yes = lambda B, budget=400: None; M.vortex_filter = lambda B: None
    _sqf = M.subquiver_filter
    M.subquiver_filter = lambda B, sizes=(3,): None if tuple(sizes) == (3,) else _sqf(B, sizes)
class TO(Exception): pass
def handler(sig, frm): raise TO()
def run(B, mode, tmo):
    M.descent_gen = accel_solver.accel_gen if mode == 'accel' else ORIG
    signal.signal(signal.SIGALRM, handler); signal.alarm(tmo); t = time.time()
    try:
        r = M.decide(B); signal.alarm(0); return r.answer, round(time.time() - t, 2), r.reason[:60]
    except TO:
        return 'TIMEOUT', tmo, ''
def work(args):
    seed, tmo = args
    rng = random.Random(seed); n, B0, path = e2_deep.make(rng)
    B = [r[:] for r in B0]
    for v in path:
        B = M.mutate(B, v)
        if alib.beta(B).bit_length() > 100: return dict(seed=seed, skip=1)
    if M.is_acyclic(B) or not M.is_connected(B): return dict(seed=seed, skip=1)
    a = run(B, 'accel', tmo); p = run(B, 'plain', tmo)
    return dict(seed=seed, n=n, L=len(path), log2beta=alib.beta(B).bit_length(), accel=a, plain=p)
if __name__ == '__main__':
    out, nt, tmo = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(48, initializer=setup) as pool, open(out, 'w') as f:
        for res in pool.imap_unordered(work, [(9000000 + t, tmo) for t in range(nt)], chunksize=1):
            f.write(json.dumps(res) + '\n'); f.flush()
