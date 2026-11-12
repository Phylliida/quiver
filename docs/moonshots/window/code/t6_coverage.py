"""T6 (part c): coverage of cheap rigorous NO filters, each evaluated independently, plus the decision.
Datasets: jsonl with 'u' and 'answer' (use NO records), or generated: r4b3all (all connected non-acyclic rank-4 quivers
with max|b| = 3 up to relabelling), r5b1all (rank 5, max|b| = 1), r5b2rand (1000 random rank-5, max|b| = 2, seed 7).
usage: python3 t6_coverage.py OUT DATASET [procs]"""
import sys, json, time, itertools, random
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code')
import wdecide, t5_nocaps
sys.argv = argv
from multiprocessing import Pool
import mutation_acyclic as M
import mpmath as mp

def sub_decide(Bs):
    if M.is_acyclic(Bs): return 'YES'
    cls = wdecide.class_data(Bs)
    if not cls: return 'NO'
    if wdecide.bad_triangle(Bs): return 'NO'
    return M._decide_connected(Bs, cls).answer

def task(u):
    mp.mp.dps = 50
    B = M.from_upper(tuple(u)); n = len(B); t0 = time.time(); rec = dict(u=u, n=n)
    try:
        fl, cls = wdecide.filters(B, sub_decide=sub_decide)
        rec['filters'] = {k: v for k, v in fl.items() if k in ('lam', 'sub3', 'subn1', 'spec', 'markov', 'det', 'cox', 'G', 'M', 'ncand')}
        rec['types'] = sorted(set(fl.get('types', [])))
        rec['nclasses'] = len(cls)
        a = wdecide.decide_w(B)
        rec['dw'] = [a[0], a[1]]
        if a[0] == 'UNKNOWN' or (a[0] == 'NO' and a[1] == 'rule'):
            r5, info = t5_nocaps.run(tuple(u), hard=3 * 10 ** 5, verbose=False)
            rec['caps'] = r5; rec['caps_sec'] = info.get('sec')
            rec['caps_max'] = max((row[1] for c in info.get('classes', []) for row in c['rows'] if isinstance(row[1], int)), default=None)
            rec['caps_out'] = sorted(set(row[2] for c in info.get('classes', []) for row in c['rows']))
        if a[0] == 'UNIT':
            beta = max(abs(x) for r in B for x in r)
            fs = M.finite_search(B) if beta <= 2 else None
            rec['finite'] = 'YES' if fs else 'NO'
    except Exception as e:
        rec['err'] = repr(e)[:300]
    rec['sec'] = round(time.time() - t0, 2)
    return rec

def gen(name):
    if name == 'r4b3all': n, W, mode = 4, 3, 'all'
    elif name == 'r5b1all': n, W, mode = 5, 1, 'all'
    elif name == 'r5b2rand': n, W, mode = 5, 2, 'rand'
    m = n * (n - 1) // 2; qs = set()
    if mode == 'all':
        for q in itertools.product(range(-W, W + 1), repeat=m):
            if max(abs(x) for x in q) != W: continue
            B = M.from_upper(q)
            if M.is_connected(B) and not M.is_acyclic(B): qs.add(M.canonical(B))
    else:
        rng = random.Random(7)
        while len(qs) < 1000:
            q = tuple(rng.randint(-W, W) for _ in range(m))
            if max(abs(x) for x in q) != W: continue
            B = M.from_upper(q)
            if M.is_connected(B) and not M.is_acyclic(B): qs.add(M.canonical(B))
    return sorted(qs)

if __name__ == '__main__':
    out, ds = sys.argv[1], sys.argv[2]; procs = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    if ds.endswith('.jsonl'):
        us = []
        for l in open(ds):
            r = json.loads(l); u = r['u'] if isinstance(r, dict) else r
            if isinstance(r, dict) and r.get('answer') == 'YES': continue
            B = M.from_upper(tuple(u))
            if len(M.components(B)) > 1 or M.is_acyclic(B): continue
            us.append(list(u))
    else:
        us = [list(q) for q in gen(ds)]
    print('inputs', len(us), flush=True)
    with Pool(procs) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, us, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
