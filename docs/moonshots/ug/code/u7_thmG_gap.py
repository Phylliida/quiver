"""u7: audit of fact (d) of Theorem G (accel REPORT item 4): 'two episodes of one call are separated by a thick
step'. Float ACCEL-R at O+ on E1/E2 instances (n = 4..8). For every call ACCEL-R(I) we record the event sequence
and the longest run of consecutive episodes with no thick step in between; also the total #episodes per level vs
the bound E_l <= T + 1 used in Theorem G. usage: u7_thmG_gap.py OUT SEED0 NTASKS"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from multiprocessing import Pool
import alib, algn, e1_adv, e2_deep, accelr
import mutation_acyclic as M

def run(U, Phi, n):
    st = algn.State(U, Phi); thr = 2
    stats = dict(T=0, E=[0] * n, maxrun=0, calls=0, bad_calls=0)
    def rec(I, depth):
        stats['calls'] += 1; run_ep = 0; bad = False
        while True:
            if not any(st.Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I))): break
            bt = accelr.best_thick(st, I, thr)
            if bt is not None:
                stats['T'] += 1; run_ep = 0
                if bt[1] == 'pair':
                    _, _, x, y, (b1, h1, b2, h2, k) = bt; st.set_row(x, b1, h1); st.set_row(y, b2, h2)
                else: st.move(bt[2], bt[3])
                continue
            y = max(I, key=lambda i: st.H[i]); low = [i for i in I if i != y]
            rec(low, depth + 1)
            accelr.reduce_top(st, y, low, {}, 2 * n)
            stats['E'][depth] += 1; run_ep += 1
            if run_ep >= 2: bad = True
            stats['maxrun'] = max(stats['maxrun'], run_ep)
        if bad: stats['bad_calls'] += 1
    rec(list(range(n)), 0)
    return stats

def task(seed):
    rng = random.Random(seed)
    if rng.random() < 0.5: kind, n, B0, path = e1_adv.make(rng)
    else: n, B0, path = e2_deep.make(rng)
    B, C = alib.run_path(B0, path)
    if not M.is_connected(B) or M.is_acyclic(B) or alib.beta(B).bit_length() > 150: return dict(seed=seed, skip=1)
    try: sp, why = alib.select_spec(B, C)
    except Exception: return dict(seed=seed, skip='spec')
    if sp is None or sp.type != 'wild': return dict(seed=seed, skip='notwild')
    out = []
    for s, Phi in alib.phis(sp):
        try:
            r = run(sp.U, Phi, n)
            out.append(dict(T=r['T'], E=r['E'], maxrun=r['maxrun'], calls=r['calls'], bad=r['bad_calls'],
                            Gviol=any(e > r['T'] + 1 for e in r['E'])))
        except Exception as ex: out.append(dict(err=str(ex)[:60]))
    return dict(seed=seed, n=n, runs=out)

if __name__ == '__main__':
    out, s0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(48) as pool, open(out, 'w') as f:
        for r in pool.imap_unordered(task, range(s0, s0 + nt), chunksize=1):
            f.write(json.dumps(r) + '\n'); f.flush()
