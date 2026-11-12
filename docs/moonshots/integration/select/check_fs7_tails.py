"""SELECT inside decide() (auto): (1) the 1755 rank-7 |b| <= 1 inputs of ../fs7 against the Rust answers;
(2) triangle-with-tail quivers, n = 6..18, all tail orientations for t <= 6, sampled beyond, timed, with the old class
search (SELECT disabled) as reference for n <= 12.   Usage: python3 check_fs7_tails.py [fs7|tails]"""
import sys, json, time, random, os
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from multiprocessing import Pool
_skip = os.environ.get('MA_AUTO_SKIP', '').split(',')
if 'comb' in _skip: M.combinatorial_yes = lambda B, budget=400: None
def fs7(rec):
    t = time.time(); r = M.decide(M.from_upper(tuple(rec['u']))); dt = time.time() - t
    rs = [x for _, x in r.components] if r.components else [r]
    return rec['u'], rec['answer'], r.answer, dt, any(x.stats.get('select') == 0 for x in rs)
def tail(tri, t, bits):
    n = 3 + t; B = [[0] * n for _ in range(n)]; a, b, c = tri
    B[0][1], B[1][0] = a, -a; B[1][2], B[2][1] = b, -b; B[2][0], B[0][2] = c, -c
    for i in range(t):
        x, y = (3 + i, 2 + i) if bits[i] else (2 + i, 3 + i); B[x][y], B[y][x] = 1, -1
    return B
def tails(item):
    tri, t, bits = item; B = tail(tri, t, bits); t0 = time.time(); r = M.decide(B); dt = time.time() - t0; ref = None; dto = None
    if 3 + t <= 11:
        sel = M._select; M._select = lambda *a, **k: None; t1 = time.time()
        try: ref = M.decide(B).answer
        finally: M._select = sel
        dto = time.time() - t1
    return tri, t, bits, r.answer, ref, dt, dto, r.stats.get('select'), r.reason[:50]
if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'fs7'
    if what == 'fs7':
        recs = [json.loads(l) for l in open('../fs7/rust_new.jsonl')]; bad = fb = 0; tm = ts = 0
        with Pool(6) as p:
            for u, ref, a, dt, f in p.imap_unordered(fs7, recs, chunksize=8):
                ts += dt; tm = max(tm, dt); fb += f
                if ref != a: bad += 1; print('DISAGREE', u, ref, a, flush=True)
        print('FS7 SUMMARY', len(recs), 'disagreements', bad, 'fallbacks', fb, 'tsum %.1f tmax %.2f' % (ts, tm))
    else:
        rnd = random.Random(1); items = []
        for tri in ((1, 2, 2), (1, 3, 3), (2, 2, 1), (2, 3, 2), (1, 2, 3)):
            for t in range(3, 16):
                allb = [tuple((k >> i) & 1 for i in range(t)) for k in range(2 ** t)]
                items += [(tri, t, b) for b in (allb if t <= 4 else rnd.sample(allb, 4))]
        bad = 0; by = {}
        with Pool(6) as p:
            for tri, t, bits, a, ref, dt, dto, sel, why in p.imap_unordered(tails, items):
                k = 3 + t; d = by.setdefault(k, [0, 0.0, 0.0, 0, {}]); d[0] += 1; d[1] = max(d[1], dt); d[2] = max(d[2], dto or 0)
                d[4][a] = d[4].get(a, 0) + 1
                if sel == 0: d[3] += 1
                if ref is not None and ref != a: bad += 1; print('DISAGREE', tri, bits, a, ref, flush=True)
        for k in sorted(by): print('n=%2d  count %3d  tmax select %.2fs  tmax old %.2fs  fallbacks %d  %s' % (k, by[k][0], by[k][1], by[k][2], by[k][3], by[k][4]))
        print('TAILS SUMMARY disagreements', bad)
