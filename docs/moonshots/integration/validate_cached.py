"""Re-validate decide() (default 'auto') against the reference answers saved by validate_auto.py."""
import sys, json, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M, os
from multiprocessing import Pool
_skip = os.environ.get('MA_AUTO_SKIP', '').split(',')     # same test knobs as rust/tests/run_py_auto.py
if 'comb' in _skip: M.combinatorial_yes = lambda B, budget=400: None
if 'vortex' in _skip: M.vortex_filter = lambda B: None
if 'sub3' in _skip:
    _sqf = M.subquiver_filter
    M.subquiver_filter = lambda B, sizes=(3,): None if tuple(sizes) == (3,) else _sqf(B, sizes)
def work(rec):
    B = M.from_upper(tuple(rec['u'])); t = time.time(); r = M.decide(B); dt = time.time() - t
    rs = [x for _, x in r.components] if r.components else [r]
    sel = 'fallback' if any(x.stats.get('select') == 0 for x in rs) else 'select'
    return rec['u'], rec['ref'], r.answer, round(dt, 3), (r.reason if not r.components else 'components'), sel
if __name__ == '__main__':
    recs = [json.loads(l) for l in open('validate_auto_results.jsonl')]
    recs.append(dict(u=[-1, 2, 0, 0, 1, 2, 0, 0, -1, -1, -1, -1, 1, 1, 2, 0, 0, 0, 0, -2, 1], ref='TIMEOUT'))
    bad = 0; tsum = 0; tmax = 0; why = {}; t0 = time.time()
    with Pool(6) as pool:
        for u, ref, a, dt, w, sel in pool.imap_unordered(work, recs, chunksize=4):
            why[sel] = why.get(sel, 0) + 1
            if sel == 'fallback': print('FALLBACK', u, a, w, flush=True)
            tsum += dt; tmax = max(tmax, dt); k = w.split('(')[0].split(':')[0][:34]; why[k] = why.get(k, 0) + 1
            if ref not in ('TIMEOUT', a): bad += 1; print('DISAGREE', u, ref, a, w, flush=True)
            if dt > 5: print('slow', u, a, dt, w, flush=True)
    print('SUMMARY', len(recs), 'disagreements', bad, 'tsum %.1f tmax %.2f wall %.0f' % (tsum, tmax, time.time() - t0), flush=True)
    for k, v in sorted(why.items(), key=lambda x: -x[1]): print('  ', v, k)
