"""Exceptional extension certificates, orders 7..10 (F4 search)."""
import sys, pickle, random, time
from multiprocessing import Pool
sys.path.insert(0, '.')
from certlib import *
from exceptional import Q as OFF
D = pickle.load(open('enum_data2.pkl', 'rb'))
reps7 = {t[1]: D['reps'][7][i] for i, t in enumerate(D['tags'][7]) if t[0] == 'exc'}
ORD = {'E7': 7, 'tE6': 7, 'X7': 7, 'E8': 8, 'tE7': 8, 'E6_11': 8, 'tE8': 9, 'E7_11': 9, 'E8_11': 10}
chosen = dict(reps7)
random.seed(1)
for nm in ['E8', 'tE7', 'E6_11', 'tE8', 'E7_11', 'E8_11']:
    t = time.time()
    mem = list(mclass(OFF[nm]))
    sample = mem if len(mem) <= 400 else random.sample(mem, 400)
    best = min(sample, key=lambda M: (len(survivors4(M)), M))
    chosen[nm] = best
    print(nm, len(mem), len(survivors4(best)), '%.0fs' % (time.time() - t), flush=True)
for nm in ['E7', 'tE6', 'X7']:
    print(nm, len(survivors4(chosen[nm])), flush=True)
pickle.dump(chosen, open('ext_chosen.pkl', 'wb'))
TG = {}
def work(args):
    k, nm, col = args
    R = chosen[nm]
    return (col, cert_for2(ext(R, col), TG[k + 1]))
names_by = {k: [nm for nm in ORD if ORD[nm] == k] for k in range(7, 12)}
for k in range(8, 12):
    TG[k] = [Target(chosen[nm]) for nm in names_by.get(k, [])]
certs = {}
with Pool(48) as pool:
    for k in range(7, 11):
        for nm in names_by[k]:
            t = time.time()
            cols = survivors4(chosen[nm])
            import os
            if os.path.exists('ext_certs_%s.pkl' % nm):
                certs[nm] = pickle.load(open('ext_certs_%s.pkl' % nm, 'rb')); print('cached', nm, flush=True); continue
            res = pool.map(work, [(k, nm, c) for c in cols], chunksize=8)
            certs[nm] = res
            pickle.dump(res, open('ext_certs_%s.pkl' % nm, 'wb'))
            ninf = sum(1 for _, c in res if c[0] == 'inf')
            print('certs', nm, len(res), 'inf', ninf, 'maxlen', max([len(c[1]) for _, c in res] + [0]),
                  'avglen %.2f' % (sum(len(c[1]) for _, c in res) / max(1, len(res))), '%.0fs' % (time.time() - t), flush=True)
pickle.dump({'chosen': chosen, 'certs': certs, 'names_by': names_by, 'ORD': ORD}, open('ext_data.pkl', 'wb'))
