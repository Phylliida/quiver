"""T8: hard inputs = random quivers passing every cheap filter (lam, sub3, markov, det, spec, cox); then decide_w
(m=0 descents in G) and the provable per-input caps rule (t5). usage: python3 t8_hard.py OUT SEED NSAMPLES n W"""
import sys, json, time, random
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code')
import wdecide, t5_nocaps
sys.argv = argv
from multiprocessing import Pool
import mutation_acyclic as M
import mpmath as mp
HARD = 10 ** 6

def task(args):
    u, = args; mp.mp.dps = 50
    B = M.from_upper(tuple(u)); t0 = time.time(); rec = dict(u=list(u), n=len(B))
    try:
        fl, cls = wdecide.filters(B)
        rec['filters'] = {k: fl.get(k) for k in ('lam', 'sub3', 'markov', 'det', 'spec', 'cox', 'G', 'M', 'ncand')}
        if any(fl.get(k) for k in ('lam', 'sub3', 'markov', 'det', 'spec', 'cox')) or 'unit' in fl.get('types', []):
            rec['cheap'] = True; return rec
        a = wdecide.decide_w(B); rec['dw'] = [a[0], a[1]]
        if a[0] == 'YES': rec['cert'] = a[2].get('cert'); rec['sec'] = round(time.time() - t0, 2); return rec
        t1 = time.time(); r5, info = t5_nocaps.run(tuple(u), hard=HARD, verbose=False)
        rec['caps'] = r5; rec['caps_sec'] = round(time.time() - t1, 2); rec['nrefl'] = info.get('nrefl')
        rec['classes'] = [dict(order=c['order'], G=c['G'], bad=c['bad'], rej=c['rej'],
                               rows=[(round(r[0], 3), r[1], r[2]) for r in c['rows']]) for c in info.get('classes', [])]
        rec['sub3_free'] = True
    except Exception as e:
        rec['err'] = repr(e)[:300]
    rec['sec'] = round(time.time() - t0, 2)
    return rec

if __name__ == '__main__':
    out, seed, N, n, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    if len(sys.argv) > 6: HARD = int(sys.argv[6])
    rng = random.Random(seed); qs = set(); m = n * (n - 1) // 2
    while len(qs) < N:
        q = tuple(rng.randint(-W, W) if rng.random() < 0.85 else 0 for _ in range(m))
        B = M.from_upper(q)
        if M.is_connected(B) and not M.is_acyclic(B): qs.add(M.canonical(B))
    with Pool(6) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [(q,) for q in sorted(qs)], chunksize=1):
            if rec.get('cheap'): continue
            f.write(json.dumps(rec) + '\n'); f.flush()
