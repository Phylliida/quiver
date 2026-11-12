"""decide restricted to the n rotations of one linear order with the winding numbers of a totally proper ordering."""
ARGS = __import__("sys").argv[1:]
import sys, json, time, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
import mutation_acyclic as M
from conjP_check import chordless_cycles, prescribed_ok
from multiprocessing import Pool

def tp_candidate(B):
    n = len(B)
    for rest in itertools.permutations(range(1, n)):
        o = (0,) + rest
        if prescribed_ok(B, o): return o
    return None

def decide_tp_rot(B):
    res = []
    for comp in M.components(B):
        Bc = [[B[i][j] for j in comp] for i in comp]
        if M.is_acyclic(Bc): res.append('YES'); continue
        o = tp_candidate(Bc)
        if o is None: res.append('NO'); continue
        n = len(Bc); rots = [o[r:] + o[:r] for r in range(n)]
        r = M._decide_connected(Bc, rots)
        if r.answer == 'YES': ok, msg = M.verify_certificate(Bc, r.certificate); assert ok, msg
        res.append(r.answer)
    return 'NO' if 'NO' in res else 'YES'

def work(rec):
    B = M.from_upper(tuple(rec['u'])); t = time.time()
    try: a = decide_tp(B)
    except Exception as e: a = 'ERR ' + repr(e)[:100]
    return rec['u'], rec['answer'], a, round(time.time() - t, 2), rec['seconds']


from tp_classes import classes
def decide_tp(B):
    res = []
    for comp in M.components(B):
        Bc = [[B[i][j] for j in comp] for i in comp]
        if M.is_acyclic(Bc): res.append('YES'); continue
        cl = classes(Bc)
        if not cl: res.append('NO'); continue
        r = M._decide_connected(Bc, cl)
        if r.answer == 'YES': ok, msg = M.verify_certificate(Bc, r.certificate); assert ok, msg
        res.append(r.answer)
    return 'NO' if 'NO' in res else 'YES'

if __name__ == '__main__':
    for f in ARGS:
        recs = [json.loads(l) for l in open(f)]; bad = 0; ts = te = 0; tmax = 0
        with Pool(12) as pool:
            for u, ae, at, dt, de in pool.imap_unordered(work, recs, chunksize=1):
                ts += dt; te += de; tmax = max(tmax, dt)
                if ae != at: bad += 1; print('BAD', u, 'all-orders', ae, 'tp', at, flush=True)
        print('DONE', f.split('/')[-1], len(recs), 'disagreements', bad, 'tp tsum', round(ts, 1), 'tp tmax', tmax, 'all-orders tsum', round(te, 1), flush=True)
