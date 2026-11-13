"""E4: ALGn vs acc on the E1/E2 instance generators (float exploration). usage: e4_algn.py OUT GEN SEED0 NTASKS
GEN in {e1, e2}; same seeds as E1/E2 reproduce the same instances."""
import sys, json, random, time, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import alib, algn, e1_adv, e2_deep
import mutation_acyclic as M
import mpmath as mp

GEN = None

def phases(trace):
    """thin streaks between thick moves: list of lengths (thin single moves + jumps)."""
    out = []; cur = 0
    for t in trace:
        if t[0] in ('thick', 'pair'):
            if cur: out.append(cur)
            cur = 0
        else: cur += 1
    if cur: out.append(cur)
    return out

def task(seed):
    rng = random.Random(seed)
    if GEN == 'e1': kind, n, B0, path = e1_adv.make(rng)
    else: n, B0, path = e2_deep.make(rng); kind = 'deep'
    B, C = alib.run_path(B0, path)
    b = alib.beta(B); rec = dict(seed=seed, kind=kind, n=n, L=len(path), log10beta=round(b.bit_length() * 0.30103, 1))
    lim = 60 if GEN == 'e1' else 50
    if rec['log10beta'] > lim or not M.is_connected(B) or M.is_acyclic(B): rec['skip'] = 1; return rec
    try: inst = alib.instance(B0, path)
    except Exception as ex: rec['skip'] = 'inst'; return rec
    out = {}
    for tag in ('seed', 'sel'):
        if tag == 'seed': sp = inst['sp']
        else:
            sp, why = alib.select_spec(B, C)
            if sp is None: out[tag] = dict(fail=why); continue
        if sp.type != 'wild': out[tag] = dict(type=sp.type); continue
        runs = []
        for s, Phi in alib.phis(sp):
            r = algn.algn_f(sp.U, Phi, trace=True, N_cap=20000)
            a = alib.acc_f(sp.U, Phi, N_cap=20000)
            same = r['kind'] == a['kind'] == 'obtuse' and sorted(map(tuple, r['G'])) == sorted(map(tuple, a['G']))
            hmin = min(r['H']); psi0 = float(sum(mp.log(abs(x) / hmin) for x in Phi))
            ph = phases(r['trace'])
            runs.append(dict(acc=a['it'], it=r['it'], thick=r['thick'], thin=r['thin'], jumps=r['jumps'],
                             pairred=r['pairred'], kind=r['kind'], same=same, psi0=round(psi0, 2),
                             nphase=len(ph), maxphase=max(ph) if ph else 0, equiv=r['moves_equiv']))
        out[tag] = runs
    rec['res'] = out
    return rec

def init(g):
    global GEN; GEN = g

if __name__ == '__main__':
    out, gen, seed0, nt = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    with Pool(56, initializer=init, initargs=(gen,)) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
