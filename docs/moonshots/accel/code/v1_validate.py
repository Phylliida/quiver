"""V1: decide() with the descents replaced by ACCEL (accel_solver.patch()) on the 619 cached validation quivers
(+ optional knobs MA_AUTO_SKIP=comb,vortex,sub3 to force the spectral path), against the reference answers.
usage: v1_validate.py OUT [skip]"""
import sys, json, time, os
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import mutation_acyclic as M
import accel_solver
from multiprocessing import Pool
SKIP = sys.argv[2].split(',') if len(sys.argv) > 2 else []
def setup():
    accel_solver.patch()
    if 'comb' in SKIP: M.combinatorial_yes = lambda B, budget=400: None
    if 'vortex' in SKIP: M.vortex_filter = lambda B: None
    if 'sub3' in SKIP:
        _sqf = M.subquiver_filter
        M.subquiver_filter = lambda B, sizes=(3,): None if tuple(sizes) == (3,) else _sqf(B, sizes)
def work(rec):
    B = M.from_upper(tuple(rec['u'])); t = time.time(); r = M.decide(B); dt = time.time() - t
    rs = [x for _, x in r.components] if r.components else [r]
    sel = 'fallback' if any(x.stats.get('select') == 0 for x in rs) else 'select'
    return dict(u=rec['u'], ref=rec['ref'], ans=r.answer, sec=round(dt, 3), why=(r.reason if not r.components else 'components'), sel=sel)
if __name__ == '__main__':
    recs = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/docs/moonshots/integration/validate_auto_results.jsonl')]
    bad = 0
    with Pool(48, initializer=setup) as pool, open(sys.argv[1], 'w') as f:
        for res in pool.imap_unordered(work, recs, chunksize=2):
            f.write(json.dumps(res) + '\n')
            if res['ref'] != res['ans']: bad += 1; print('DISAGREE', res, flush=True)
    print('SUMMARY', len(recs), 'disagreements', bad, flush=True)
